module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Discrete Memoryless Channel Decoding Under Finite-State Decoder Memory

Standalone statement surface formalizing resonator error bounds, synchronizing reset words,
exact two-state recurrence dynamics, unordered-pair meeting diameter `C(S, 2)`, shift-register
block-decoder simulation, and deterministic counting rate bounds for finite-memory DMC decoders
(companion preprint `doi:10.5281/zenodo.25430047`).
-/

namespace ShannonDmcDecoder

open Filter
open scoped Topology BigOperators

noncomputable def alpha (p : ℝ) : ℝ := (1 - p) / p

noncomputable def resonance (S : ℕ) (a : ℝ) : ℝ :=
  (a ^ (S - 1) * (a + 1) - 2) / (2 * (a ^ (2 * S - 1) - 1))

def reflect (k : ℕ) (b : Bool) (u : ℕ) : ℕ :=
  if b then k - u else k - 1 - u

def resetPair (k u : ℕ) : ℕ :=
  reflect k false (reflect k true u)

def resetIter (k : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | n + 1, u => resetPair k (resetIter k n u)

noncomputable def twoLimit (p : ℝ) : ℝ :=
  p * (1 + p) / (2 * (1 - p * (1 - p)))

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

def shiftRegister {Y : Type} {n : ℕ} (u : Fin n → Y) (y : Y) : Fin n → Y :=
  fun i => if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ else y

def registerRun {Y : Type} {n : ℕ} (u : Fin n → Y) (w : ℕ → Y) : ℕ → Fin n → Y
  | 0 => u
  | t + 1 => shiftRegister (registerRun u w t) (w t)

noncomputable def avgError {M : ℕ} (e : Fin M → ℝ) : ℝ :=
  (∑ i, e i) / (M : ℝ)

noncomputable def rate (M n : ℕ) : ℝ :=
  Real.log (M : ℝ) / ((n : ℝ) * Real.log 2)


/-- Strict BSC finite-state resonator improvement over the passive `1 / (α^(S-1) + 1)` benchmark
for all `S ≥ 2` and `0 < p < 1/2`, paired with exact `k`-step synchronizing reset convergence. -/
theorem resonance_bsc_and_synchronizing_word (S : ℕ) (hS : 2 ≤ S)
    (p : ℝ) (hp : 0 < p) (hh : p < 1 / 2) :
    resonance S (alpha p) < 1 / ((alpha p) ^ (S - 1) + 1) ∧
    (∀ k u : ℕ, u ≤ k → resetIter k k u = 0) := by
  sorry

/-- Exact closed form and asymptotic limit `p(1 + p) / (2(1 - p(1 - p)))` of the two-state
finite-memory decoder recurrence across `0 < p < 1/2`. -/
theorem two_state_recurrence_closed_and_limit (p : ℝ) (hp : 0 < p) (hh : p < 1 / 2) :
    (∀ m : ℕ, twoRec p m = twoClosed p m) ∧
    Tendsto (twoRec p) atTop (𝓝 (twoLimit p)) := by
  sorry

/-- Unordered-pair state-coalescence diameter: every reachable pair of states in a finite
deterministic decoder transition graph `g : U → Y → U` meets in at most `C(|U|, 2)` steps. -/
theorem unordered_pair_meeting_bound {U Y : Type} [Fintype U]
    (g : U → Y → U) (x : U × U) (hreach : ∃ n, Meet g n x) :
    ∃ n ≤ Nat.choose (Fintype.card U) 2, Meet g n x := by
  sorry

/-- Exact `n`-step shift-register simulation of any blocklength-`n` decoder `D : (Fin n → Y) → M`
within `|Y|^n` states, independent of initial register contents `u`. -/
theorem shift_register_block_simulation {Y M : Type} [Fintype Y] (n : ℕ)
    (u : Fin n → Y) (w : ℕ → Y) (D : (Fin n → Y) → M) :
    D (registerRun u w n) = D (fun i => w i.val) ∧
    Fintype.card (Fin n → Y) = Fintype.card Y ^ n := by
  sorry

/-- Deterministic finite-alphabet block-decoding message-count and rate upper bound. -/
theorem deterministic_decoding_rate_bound {Z : Type} [Fintype Z]
    (M n : ℕ) (hM : 0 < M) (hn : 0 < n) (hZ : 0 < Fintype.card Z)
    (P : Fin M → Z → ℝ) (D : Z → Fin M) (hP : ∀ i z, P i z ≤ 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (herr : avgError (fun i => 1 - ∑ z, if D z = i then P i z else 0) ≤ ε) :
    (M : ℝ) * (1 - ε) ≤ (Fintype.card Z : ℝ) ∧
    ((Fintype.card Z : ℝ) ≤ (Fintype.card Z : ℝ) ^ n →
      (M : ℝ) * (1 - ε) ≤ ((Fintype.card Z : ℝ)) ^ n →
      rate M n ≤ (Real.log (Fintype.card Z : ℝ) - Real.log (1 - ε)) / Real.log 2) := by
  sorry

end ShannonDmcDecoder
