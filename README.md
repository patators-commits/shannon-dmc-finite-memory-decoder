# Discrete Memoryless Channel Decoding Under Finite-State Decoder Memory: Operational BSC Resonators, Coalescence Zero-Rate Floors, and Capacity Recovery

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of operational Discrete Memoryless Channel (`DMC`) decoding with time-invariant finite-state machines (`FSMDecoder Y S M`), proving exact operational `BSC(p)` decoding error dynamics of 2-state reflection resonators, the unconditional all-blocklength `p^{C(S, 2)} / 2` error floor and zero-rate converse for pair-coalescing `S`-state decoders, and `|Y|^n` shift-register capacity recovery ([`10.5281/zenodo.25430047`](https://doi.org/10.5281/zenodo.25430047)).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430047`](https://doi.org/10.5281/zenodo.25430047)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ShannonDmcDecoder.time_invariant_two_state_bsc_resonator_exact_error`** — exact operational `BSC(p)^(2m)` average decoding error probability `codeAvgError = twoRec p m = twoClosed p m → twoLimit p = resonance 2 (alpha p) < 1 / (alpha p + 1) = p` of `twoStateResonator u₀` on `resonatorCode m`, general `S`-state resonator improvement, and `k`-step synchronizing reset convergence.
2. **`ShannonDmcDecoder.finite_state_dmc_coalescence_error_floor_and_zero_rate`** — unordered-pair coalescence diameter `C(|U|, 2)`, unconditional all-blocklength decoding error floor `p^{C(S, 2)} / 2 ≤ codeAvgError W c D` for `M ≥ 2` on `p`-positive DMCs, and Shannon zero-rate collapse (`M = 1`, `rate M n = 0`) whenever `ε < p^{C(S, 2)} / 2`.
3. **`ShannonDmcDecoder.growing_memory_simulation_rate_converse_and_capacity_recovery`** — initial-state-independent `|Y|^n`-state `shiftRegisterFSM` simulation (`codeAvgError = blockAvgError`), deterministic decoding rate upper bound, monotone recovery `C(S) → C` as `S → ∞`, and small-noise exponent sharpness.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
