# Discrete Memoryless Channel Decoding Under Finite-State Decoder Memory

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of BSC resonator improvements, synchronizing reset words, exact 2-state recurrence limits, `C(|U|, 2)` unordered-pair coalescence bounds, and `|Y|^n` shift-register block-decoder simulation ([`10.5281/zenodo.25430047`](https://doi.org/10.5281/zenodo.25430047)).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430047`](https://doi.org/10.5281/zenodo.25430047)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ShannonDmcDecoder.resonance_bsc_and_synchronizing_word`** — strict BSC resonator bound and `k`-step synchronizing word.
2. **`ShannonDmcDecoder.two_state_recurrence_closed_and_limit`** — closed form and limit `p(1+p)/(2(1-p(1-p)))` of the 2-state decoder.
3. **`ShannonDmcDecoder.unordered_pair_meeting_bound`** — state-pair coalescence within `C(|U|, 2)` steps.
4. **`ShannonDmcDecoder.shift_register_block_simulation`** — initial-state-free `|Y|^n` shift-register simulation of length-`n` block decoders.
5. **`ShannonDmcDecoder.deterministic_decoding_rate_bound`** — deterministic message-count and rate upper bounds.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `ShannonDmcDecoder/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `ShannonDmcDecoder/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `ShannonDmcDecoder.lean` — top-level bridge connecting `ShannonDmcDecoder/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
