import json
from rank_transport import campaign, ground, admit, inverse, unrank, sign, authenticate
if __name__ == '__main__':
    for n in range(1, 13):
        rows=admit(ground(n))
        valid=[[(i>>(n-1-j))&1 for j in range(n)] for i in range(2**n) if '00' not in f'{i:0{n}b}']
        assert len(valid)==rows[n][1]
        for i,w in enumerate(valid):
            assert unrank(rows,n,i)==w and inverse(rows,w)==i
    key=b'test-key'; packet=sign(key,{'rank':'1'}); packet['body']['rank']='2'
    try: authenticate(key,packet)
    except ValueError: pass
    else: raise AssertionError('tamper')
    print(json.dumps({'exhaustive_n':12,'hmac_tamper_rejected':True,'runs':[campaign(255,64),campaign(255,256)]},indent=2))
