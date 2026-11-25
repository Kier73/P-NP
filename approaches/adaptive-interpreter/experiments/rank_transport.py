"""SG-025: authenticated local rank transport for a binary path Ground."""
import hashlib
import hmac
import json
import multiprocessing as mp
import secrets
import socket
import sqlite3
import tempfile
import time
from pathlib import Path


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':')).encode()


def digest(x):
    return hashlib.sha256(canonical(x)).hexdigest()


def sign(key, body):
    return {'body': body, 'mac': hmac.new(key, canonical(body), 'sha256').hexdigest()}


def authenticate(key, packet):
    if not hmac.compare_digest(sign(key, packet['body'])['mac'], packet['mac']):
        raise ValueError('authentication')
    return packet['body']


def ground(n):
    # Path CNF: x_i OR x_(i+1). Suffix counts indexed by previous bit.
    rows = [[1, 1]]
    for _ in range(n):
        a, b = rows[-1]
        rows.append([b, a + b])
    return {'schema': 'rank.path.v1', 'n': n, 'revision': 1,
            'rows': [[str(a), str(b)] for a, b in rows], 'count': str(rows[-1][1])}


def admit(g):
    if type(g['n']) is not int or not 1 <= g['n'] <= 4096 or g != ground(g['n']):
        raise ValueError('ground')
    return [[int(a), int(b)] for a, b in g['rows']]


def unrank(rows, n, k):
    if not 0 <= k < rows[n][1]:
        raise ValueError('rank')
    prev, out = 1, []
    for rem in range(n - 1, -1, -1):
        z = rows[rem][0] if prev else 0
        bit = int(k >= z)
        if bit:
            k -= z
        out.append(bit)
        prev = bit
    return out


def inverse(rows, w):
    if len(w) != len(rows) - 1 or any(type(b) is not int or b not in (0, 1) for b in w):
        raise ValueError('witness')
    k, prev = 0, 1
    for i, b in enumerate(w):
        if not (prev or b):
            raise ValueError('clause')
        if b and prev:
            k += rows[len(w) - i - 1][0]
        prev = b
    return k


def send(sock, packet):
    data = canonical(packet) + b'\n'
    sock.sendall(data)
    return len(data)


def receive(sock):
    with sock.makefile('rb') as f:
        data = f.readline(4_000_001)
    if not data.endswith(b'\n') or len(data) > 4_000_000:
        raise ValueError('frame')
    return json.loads(data), len(data)


def worker(key, ready, name):
    with socket.socket() as server:
        server.bind(('127.0.0.1', 0))
        server.listen()
        ready.send(server.getsockname()[1])
        ready.close()
        cache = {}
        while True:
            conn, _ = server.accept()
            with conn:
                conn.settimeout(5)
                try:
                    packet, _ = receive(conn)
                    q = authenticate(key, packet)
                    if q['op'] == 'admit':
                        g = q['ground']
                        rows = admit(g)
                        state = digest(g)
                        cache[state] = (g, rows)
                        body = {'op': 'admitted', 'state': state, 'host': name, 'nonce': q['nonce']}
                    elif q['op'] == 'rank':
                        g, rows = cache[q['state']]
                        if q['revision'] != g['revision'] or q['host'] != name:
                            raise ValueError('identity')
                        k = int(q['rank'])
                        if not int(q['start']) <= k < int(q['end']):
                            raise ValueError('interval')
                        body = {'op': 'result', 'request': digest(q), 'witness': unrank(rows, g['n'], k)}
                    else:
                        raise ValueError('operation')
                    send(conn, sign(key, body))
                except (ValueError, KeyError, TypeError, OSError):
                    pass


def rpc(port, key, body):
    with socket.create_connection(('127.0.0.1', port), timeout=5) as sock:
        n = send(sock, sign(key, body))
        packet, m = receive(sock)
    return authenticate(key, packet), n + m


class Ledger:
    def __init__(self, path, g, lanes):
        self.g, self.rows, self.state = g, admit(g), digest(g)
        self.lanes = lanes
        self.db = sqlite3.connect(path, isolation_level=None)
        self.db.execute('PRAGMA journal_mode=WAL')
        self.db.execute('PRAGMA synchronous=FULL')
        self.db.execute('CREATE TABLE IF NOT EXISTS meta (state TEXT, lanes INTEGER)')
        self.db.execute('CREATE TABLE IF NOT EXISTS jobs (lane INTEGER PRIMARY KEY, epoch INTEGER, request TEXT, result TEXT)')
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            meta = self.db.execute('SELECT * FROM meta').fetchone()
            if meta is None:
                self.db.execute('INSERT INTO meta VALUES (?,?)', (self.state, lanes))
            elif meta != (self.state, lanes):
                raise ValueError('ledger context')

    def assign(self, lane, host):
        if not 0 <= lane < self.lanes:
            raise ValueError('lane')
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            old = self.db.execute('SELECT epoch,result FROM jobs WHERE lane=?', (lane,)).fetchone()
            if old and old[1] is not None:
                return None
            epoch = old[0] + 1 if old else 1
            n = int(self.g['count'])
            start, end = n * lane // self.lanes, n * (lane + 1) // self.lanes
            q = {'op': 'rank', 'state': self.state, 'revision': self.g['revision'], 'lane': lane,
                 'epoch': epoch, 'host': host, 'start': str(start), 'end': str(end), 'rank': str(start)}
            self.db.execute('INSERT OR REPLACE INTO jobs VALUES (?,?,?,NULL)', (lane, epoch, canonical(q).decode()))
            return q

    def commit(self, q, r):
        try:
            if r['op'] != 'result' or r['request'] != digest(q) or inverse(self.rows, r['witness']) != int(q['rank']):
                return False
            with self.db:
                self.db.execute('BEGIN IMMEDIATE')
                changed = self.db.execute('UPDATE jobs SET result=? WHERE lane=? AND epoch=? AND request=? AND result IS NULL',
                                          (canonical(r).decode(), q['lane'], q['epoch'], canonical(q).decode())).rowcount
            return changed == 1
        except (KeyError, ValueError, TypeError):
            return False


def campaign(n=255, lanes=64):
    ctx = mp.get_context('spawn')
    workers = []
    g = ground(n)
    if lanes > int(g['count']):
        raise ValueError('empty lanes')
    traffic = 0
    def start(name):
        key = secrets.token_bytes(32)
        r, w = ctx.Pipe(False)
        p = ctx.Process(target=worker, args=(key, w, name))
        p.start()
        w.close()
        if not r.poll(10):
            p.kill(); p.join(); raise RuntimeError('startup')
        port = r.recv(); r.close()
        workers.append(p)
        return name, key, port, p
    def call(h, q):
        nonlocal traffic
        r, count = rpc(h[2], h[1], q)
        traffic += count
        return r
    def load(h):
        nonce = secrets.token_hex(16)
        r = call(h, {'op': 'admit', 'ground': g, 'nonce': nonce})
        assert r == {'op': 'admitted', 'state': digest(g), 'host': h[0], 'nonce': nonce}
    try:
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'jobs.db'
            L = Ledger(path, g, lanes)
            a, b = start('A'), start('B')
            t = time.perf_counter(); load(a); load(b); admission_ms = (time.perf_counter()-t)*1000
            t = time.perf_counter()
            for i in range(lanes):
                h = a if i % 2 == 0 else b
                q = L.assign(i, h[0]); r = call(h, q)
                if i == lanes // 2:
                    # Lose the worker after realization, before accepting the result.
                    h[3].kill(); h[3].join()
                    L.db.close(); L = Ledger(path, g, lanes)
                    other = b if h is a else a
                    q2 = L.assign(i, other[0]); r2 = call(other, q2)
                    assert not L.commit(q, r) and L.commit(q2, r2)
                    assert not L.commit(q2, r2)
                    if h is a: a = other
                    else: b = other
                else:
                    assert L.commit(q, r)
                assert L.assign(i, h[0]) is None
            elapsed_ms = (time.perf_counter()-t)*1000
            rows = L.db.execute('SELECT result FROM jobs ORDER BY lane').fetchall()
            assert len(rows) == lanes and all(r[0] for r in rows)
            assert len({tuple(json.loads(r[0])['witness']) for r in rows}) == lanes
            L.db.close()
            return {'variables': n, 'lanes': lanes, 'count': g['count'], 'committed': len(rows),
                    'killed_workers': 1, 'stale_rejected': True, 'duplicate_rejected': True,
                    'coordinator_reopened': True, 'successful_rpc_bytes': traffic,
                    'admission_ms': admission_ms, 'dispatch_ms': elapsed_ms}
    finally:
        for p in workers:
            if p.is_alive(): p.terminate()
            p.join()


if __name__ == '__main__':
    print(json.dumps(campaign(), indent=2))
