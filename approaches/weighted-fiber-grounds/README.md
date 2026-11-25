# DGN-002 — Weighted interface Grounds

[Mathematical development](papers/DGN-002.md) · [Implementation](src/weighted_fiber.js) · [Experiment](experiments/fiber_campaign.js) · [Evidence](evidence/DGN-002.json)

Run from repository root: `node approaches/weighted-fiber-grounds/experiments/fiber_campaign.js`.

API: `prepare(source, sortedInterface, options)` emits an exact source-bound weighted Ground or UNKNOWN. `verify(source, receipt, limit)` independently replays local counts and checks ownership. `admit(source, receipt)` snapshots verified data and exposes `observe(bits, options)` and `total(options)`. Counts are decimal strings; positive observations include original-source witnesses. These are in-process admitted operations, not standalone portable query certificates. The source receipt can be replayed before a new observation.

[DGN-007 persistent regional Grounds](papers/DGN-007.md): `require('./src/persistent_regions.js').bank().run(source, interface)` prepares a source-bound reusable bank of exact boundary tables; `verify(source, receipt)` independently checks composition. Run `node approaches/weighted-fiber-grounds/experiments/persistent_campaign.js`.
