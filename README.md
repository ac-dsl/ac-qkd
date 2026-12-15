# ac-qkd

Reusable **QKD building blocks** on top of [`ac-std`](../ac-std) and [`ac-quantum`](../ac-quantum),
extracted from BB84 so future QKD protocols (such as E91) can import them directly without
re-specifying or re-proving shared post-processing components.

**Status: v0.1.0.** Standard axioms only; no `sorry`.

## What is here

| Module | Contents |
|---|---|
| [`ACQKD/Hashing.lean`](ACQKD/Hashing.lean) | `bitsAddCommGroup` (GF(2)^ℓ XOR group on `Bits ℓ`), Toeplitz / linear-shift universal₂ hash family (`Seed`, `hash`, `hash_offset_injective`, `hash_collisions`, `hash_universal2`) |
| [`ACQKD/Sifting.lean`](ACQKD/Sifting.lean) | Basis sifting (`sift`, `rawKey`, `testBits`), test-set sampling (`TestSet`), honest abort probability (`honestAbort`) |
| [`ACQKD/Resources.lean`](ACQKD/Resources.lean) | `QCHAN n` (insecure n-qubit quantum channel) + benign blocker `forward` |
| [`ACQKD/PrivacyAmp.lean`](ACQKD/PrivacyAmp.lean) | Privacy amplification & parameter estimation error terms (`epsPA`, `epsPE`, `two_pow_neg_le_epsPE`) and single-shot trace-distance bound (`pa_traceDist_le`) |
| [`ACQKD/KeyConfirm.lean`](ACQKD/KeyConfirm.lean) | Universal₂ key-confirmation tag collision bound (`tag_collision_prob_eq`) |

## Building

```
./build.sh        # fetches Mathlib & Physlib caches on first run, shows only diagnostics
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first — `physlib` (via `ac-quantum`) imports `Mathlib` in full, so without the
cache Lake will compile all of Mathlib from source.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
