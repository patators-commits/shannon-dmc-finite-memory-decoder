# Operational Two-State BSC Reflection Resonator and Path-Confluence Error Floor for Finite-State Discrete Memoryless Channel Decoding

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of operational Discrete Memoryless Channel (`DMC`) decoding with deterministic time-invariant finite-state machines (`FSMDecoder Y S M`), adapting Section 4 (Theorems 3 and 4) of [`10.5281/zenodo.25430047`](https://doi.org/10.5281/zenodo.25430047) toward the open finite-state DMC decoding problem posed in Section VIII of Berg, Ordentlich, and Shayevitz (*IEEE JSAIT*, Vol. 5, pp. 623–644, 2024).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430047`](https://doi.org/10.5281/zenodo.25430047) (*Section 4, adapted as detailed below*)
- **Companion Palomar Entries:** [`PALOMAR-2026-12-21-000016`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000016&version=1) (passive finite-memory hypothesis testing) · [`PALOMAR-2026-12-22-000071`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000071&version=1) (finite-memory two-armed bandit)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Scope and Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ShannonDmcDecoder.time_invariant_two_state_bsc_resonator_exact_error`** — Operational `2`-state reflection resonator on `BSC(p)` (`0 < p < 1 / 2`):
   - For **every** initial state `u₀ : Fin 2` and **every** pair count `m : ℕ`, decoding the blocklength-`2m` anti-phase code `resonatorCode m` with the explicit `2`-state time-invariant reflection machine `twoStateResonator u₀` yields exact equiprobable average decoding error probability
     $$\operatorname{codeAvgError}(W, \mathrm{resonatorCode}_m, \mathrm{twoStateResonator}_{u_0}) = \mathrm{twoRec}(p, m) = \frac{p(1+p) + (1-2p)(p(1-p))^m}{2(1 - p(1-p))},$$
     strictly exceeding `twoLimit p` for every `m`, strictly beating `p = 1 / (alpha p + 1)` at every finite `m ≥ 2`, and converging monotonically as `m → ∞` to `twoLimit p = resonance 2 (alpha p) < 1 / (alpha p + 1) = p` (improving upon the single-letter Hellman–Cover `2`-state benchmark).
   - Also proves at the closed-form scalar and deterministic transition level that `resonance S (alpha p) < 1 / ((alpha p)^(S - 1) + 1)` holds for all `S ≥ 2` and that `k` alternating reflection pairs reset every `u ≤ k` to `0` (`resetIter k k u = 0`). *(Operational `codeAvgError` evaluation for general `S ≥ 3` resonators is outside `Challenge.lean`.)*
2. **`ShannonDmcDecoder.finite_state_dmc_coalescence_error_floor_and_zero_rate`** — Unordered-pair path-confluence diameter and all-blocklength `p^{C(S, 2)} / 2` error floor:
   - In any finite deterministic transition function `g : U → Y → U`, any state pair `x : U × U` admitting equal-length path confluence (`∃ k, Meet g k x`, meaning `x.1` and `x.2` admit `k`-step transition paths to a common state `v`, possibly under distinct channel-output words) meets in at most $\binom{|U|}{2}$ steps.
   - For **every** `p`-positive DMC `W : DMC X Y` (`Positive W p`), **every** `S`-state time-invariant decoder `D : FSMDecoder Y S M` whose state pairs satisfy equal-length path confluence (`∀ u₁ u₂ : Fin S, ∃ k, Meet D.step k (u₁, u₂)`), **every** blocklength `n > 0`, and **every** open-loop `M`-message block code `c : Fin M → Fin n → X`: whenever `M ≥ 2`,
     $$\frac{p^{\binom{S}{2}}}{2} \;\le\; \operatorname{codeAvgError}(W, c, D),$$
     and consequently any open-loop block code achieving `codeAvgError W c D ≤ ε < p^{C(S, 2)} / 2` (`0 < M`) has `M = 1` and zero rate `rate M n = 0` at every blocklength `n > 0`. *(Adapts Theorem 4 of `doi:10.5281/zenodo.25430047` from general periodic SCCs / feedback encoders with exponent `S^3 + S - 1` to open-loop block codes and pairwise path-confluent decoders with sharper exponent `C(S, 2)` and prefactor `1/2`; large-`S` capacity/dispersion asymptotics from Sections 2–3 of the preprint are outside this package.)*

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
