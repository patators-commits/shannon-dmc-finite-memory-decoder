module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-!
# Operational Two-State BSC Reflection Resonator and Coalescence Error Floor for Finite-State Discrete Memoryless Channel Decoding

Standalone statement surface formalizing operational Discrete Memoryless Channel (`DMC`) decoding
with time-invariant finite-state machines (`FSMDecoder Y S M`), adapting Section 4 (Theorems 3
and 4) of `doi:10.5281/zenodo.25430047` toward the finite-state DMC decoding problem posed in
Section VIII of Berg, Ordentlich, and Shayevitz (*IEEE JSAIT*, 2024):
1. Exact finite-blocklength operational error probability
   `codeAvgError (BSC p ...) (resonatorCode m) (twoStateResonator u₀) = twoRec p m = twoClosed p m`
   for **every** initial state `u₀ : Fin 2` and **every** pair count `m : ℕ` on `BSC(p)^(2m)`,
   strictly beating `p = 1 / (alpha p + 1)` for every `m ≥ 2` and converging monotonically from
   above to `twoLimit p = resonance 2 (alpha p) < 1 / (alpha p + 1) = p`, paired with the scalar
   inequality `resonance S (alpha p) < 1 / ((alpha p)^(S - 1) + 1)` (`S ≥ 2`) and `k`-step
   alternating reflection synchronization (`resetIter k k u = 0` for `u ≤ k`); and
2. Unordered-pair path-confluence diameter `k ≤ C(|U|, 2)` and the unconditional all-blocklength
   decoding error floor `p ^ C(S, 2) / 2 ≤ codeAvgError W c D` (with zero-rate collapse `M = 1 ∧
   rate M n = 0` whenever `codeAvgError W c D ≤ ε < p ^ C(S, 2) / 2`) for open-loop block codes
   `c : Fin M → Fin n → X` decoded by any `S`-state time-invariant decoder satisfying pairwise
   equal-length path confluence (`∀ u₁ u₂ : Fin S, ∃ k, Meet D.step k (u₁, u₂)`) on any
   `p`-positive DMC `W`.
-/

namespace ShannonDmcDecoder

open Filter
open scoped Topology BigOperators Classical

structure DMC (X Y : Type) [Fintype Y] where
  W : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ W x y
  normalized : ∀ x, ∑ y, W x y = 1

def Positive {X Y : Type} [Fintype Y] (W : DMC X Y) (p : ℝ) : Prop :=
  0 < p ∧ ∀ x y, p ≤ W.W x y

noncomputable def BSC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : DMC Bool Bool where
  W := fun x y => if y = x then 1 - p else p
  nonneg := fun x y => by by_cases h : y = x <;> simp [h] <;> linarith
  normalized := fun x => by cases x <;> simp

structure FSMDecoder (Y : Type) (S M : ℕ) where
  initial : Fin S
  step : Fin S → Y → Fin S
  output : Fin S → Fin M

def fsmRun {Y : Type} {S : ℕ} (g : Fin S → Y → Fin S) : ∀ {n : ℕ}, Fin S → (Fin n → Y) → Fin S
  | 0, u, _ => u
  | n + 1, u, y => g (fsmRun g u (fun i : Fin n => y i.castSucc)) (y (Fin.last n))

noncomputable def dmcWordProb {X Y : Type} [Fintype Y] (W : DMC X Y) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ t : Fin n, W.W (x t) (y t)

noncomputable def avgError {M : ℕ} (e : Fin M → ℝ) : ℝ := (∑ i, e i) / (M : ℝ)
noncomputable def rate (M n : ℕ) : ℝ := Real.log (M : ℝ) / ((n : ℝ) * Real.log 2)

noncomputable def msgError {X Y : Type} [Fintype Y] (W : DMC X Y) {n S M : ℕ}
    (c : Fin M → Fin n → X) (D : FSMDecoder Y S M) (i : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if D.output (fsmRun D.step D.initial y) ≠ i then dmcWordProb W (c i) y else 0

noncomputable def codeAvgError {X Y : Type} [Fintype Y] (W : DMC X Y) {n S M : ℕ}
    (c : Fin M → Fin n → X) (D : FSMDecoder Y S M) : ℝ :=
  avgError (msgError W c D)

noncomputable def alpha (p : ℝ) : ℝ := (1 - p) / p

noncomputable def resonance (S : ℕ) (a : ℝ) : ℝ :=
  (a ^ (S - 1) * (a + 1) - 2) / (2 * (a ^ (2 * S - 1) - 1))

def reflect (k : ℕ) (b : Bool) (u : ℕ) : ℕ := if b then k - u else k - 1 - u
def resetPair (k u : ℕ) : ℕ := reflect k false (reflect k true u)

def resetIter (k : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | n + 1, u => resetPair k (resetIter k n u)

def twoStateResonator (u₀ : Fin 2) : FSMDecoder Bool 2 2 where
  initial := u₀
  step := fun u b =>
    ⟨reflect 1 b u.val,
      Nat.lt_succ_of_le (Bool.rec ((Nat.sub_le 0 u.val).trans (Nat.zero_le 1)) (Nat.sub_le 1 u.val) b)⟩
  output := fun u => u

def resonatorCode (m : ℕ) : Fin 2 → Fin (2 * m) → Bool :=
  fun i t => if i = 0 then decide (t.val % 2 = 0) else decide (t.val % 2 = 1)

noncomputable def twoLimit (p : ℝ) : ℝ := p * (1 + p) / (2 * (1 - p * (1 - p)))

noncomputable def twoClosed (p : ℝ) (m : ℕ) : ℝ :=
  (p * (1 + p) + (1 - 2 * p) * (p * (1 - p)) ^ m) / (2 * (1 - p * (1 - p)))

noncomputable def twoRec (p : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | m + 1 => twoRec p m - (1 - 2 * p) * (p * (1 - p)) ^ m / 2

def Walk {U Y : Type} (g : U → Y → U) : ℕ → U → U → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ y, Walk g n (g u y) v

def Meet {U Y : Type} (g : U → Y → U) (n : ℕ) (x : U × U) : Prop :=
  ∃ v, Walk g n x.1 v ∧ Walk g n x.2 v

noncomputable def errorFloor (S : ℕ) (p : ℝ) : ℝ := p ^ Nat.choose S 2 / 2


/-- **Operational 2-State Time-Invariant BSC Resonator Decoder, Scalar Resonator Comparison &
Synchronizing Reset**:
on the Binary Symmetric Channel `BSC p` (`0 < p < 1/2`), for **every** initial state `u₀ : Fin 2`
and **every** pair count `m : ℕ`:
(1) the explicit 2-state time-invariant reflection decoder `twoStateResonator u₀` decoding the
blocklength-`2m` alternating code `resonatorCode m` has **exact** operational average error
probability `codeAvgError (BSC p ...) (resonatorCode m) (twoStateResonator u₀) = twoRec p m =
twoClosed p m`, strictly above `twoLimit p` for every `m` and strictly below `p` for every `m ≥ 2`;
(2) as `m → ∞`, this operational decoding error converges monotonically from above to
`twoLimit p = resonance 2 (alpha p) < 1 / (alpha p + 1) = p` (strictly improving upon the single-letter
Hellman–Cover benchmark `1 / (α + 1)` at `S = 2`); and
(3) at the closed-form scalar and transition level, `resonance S (alpha p) < 1 / ((alpha p)^(S - 1) + 1)`
holds for every `S ≥ 2`, while `k` iterations of `resetPair k` deterministically reset every
`u ≤ k` to `0` (`resetIter k k u = 0`). -/
theorem time_invariant_two_state_bsc_resonator_exact_error
    (p : ℝ) (hp : 0 < p) (hh : p < 1 / 2) (u₀ : Fin 2) :
    let W := BSC p hp.le (le_trans hh.le (div_le_self zero_le_one one_le_two))
    (∀ (m : ℕ) (x : Fin (2 * m) → Bool), ∑ y : Fin (2 * m) → Bool, dmcWordProb W x y = 1) ∧
    (∀ m : ℕ,
      codeAvgError W (resonatorCode m) (twoStateResonator u₀) = twoRec p m ∧
      twoRec p m = twoClosed p m ∧
      twoLimit p < codeAvgError W (resonatorCode m) (twoStateResonator u₀)) ∧
    Tendsto (fun m => codeAvgError W (resonatorCode m) (twoStateResonator u₀))
      atTop (𝓝 (twoLimit p)) ∧
    twoLimit p = resonance 2 (alpha p) ∧
    resonance 2 (alpha p) < 1 / (alpha p + 1) ∧
    1 / (alpha p + 1) = p ∧
    (∀ m : ℕ, 2 ≤ m → codeAvgError W (resonatorCode m) (twoStateResonator u₀) < p) ∧
    (∀ S : ℕ, 2 ≤ S → resonance S (alpha p) < 1 / ((alpha p) ^ (S - 1) + 1)) ∧
    (∀ k u : ℕ, u ≤ k → resetIter k k u = 0) := by
  sorry

/-- **Finite-State DMC Path-Confluence Error Floor `p^{C(S, 2)} / 2` & All-Blocklength Zero-Rate
Converse**:
(1) in any finite deterministic transition function `g : U → Y → U`, any state pair `x : U × U`
admitting equal-length path confluence (`∃ k, Meet g k x`, i.e., `k`-step transition paths from
`x.1` and `x.2` to a common state `v`, possibly under distinct symbol sequences) meets in at most
`C(|U|, 2)` steps; and
(2) for **every** `p`-positive DMC `W : DMC X Y` (`Positive W p`), **every** `S`-state
time-invariant decoder `D : FSMDecoder Y S M` whose state pairs satisfy equal-length path
confluence (`∀ u₁ u₂ : Fin S, ∃ k, Meet D.step k (u₁, u₂)`), **every** blocklength `n > 0`, and
**every** open-loop `M`-message block code `c : Fin M → Fin n → X`:
if `2 ≤ M`, then `errorFloor S p = p ^ C(S, 2) / 2 ≤ codeAvgError W c D`; consequently, for any
target error `ε < errorFloor S p`, every `ε`-reliable open-loop block code (`0 < M`,
`codeAvgError W c D ≤ ε`) satisfies `M = 1` and `rate M n = 0` at every blocklength `n > 0`. -/
theorem finite_state_dmc_coalescence_error_floor_and_zero_rate :
    (∀ {U Y : Type} [Fintype U] (g : U → Y → U) (x : U × U),
      (∃ k, Meet g k x) → ∃ k ≤ Nat.choose (Fintype.card U) 2, Meet g k x) ∧
    (∀ {X Y : Type} [Fintype Y] (W : DMC X Y) (p : ℝ) (S M n : ℕ)
      (c : Fin M → Fin n → X) (D : FSMDecoder Y S M),
      0 < n →
      Positive W p →
      (∀ u₁ u₂ : Fin S, ∃ k, Meet D.step k (u₁, u₂)) →
      (2 ≤ M → errorFloor S p ≤ codeAvgError W c D) ∧
      (∀ ε : ℝ, ε < errorFloor S p → 0 < M → codeAvgError W c D ≤ ε →
        M = 1 ∧ rate M n = 0)) := by
  sorry

end ShannonDmcDecoder
