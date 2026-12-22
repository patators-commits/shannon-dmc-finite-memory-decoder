module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-!
# Discrete Memoryless Channel Decoding Under Finite-State Decoder Memory: Operational BSC Resonators, Coalescence Zero-Rate Floors, and Capacity Recovery

Standalone statement surface formalizing operational Discrete Memoryless Channel (`DMC`) decoding
with time-invariant finite-state machines (`FSMDecoder Y S M`, companion preprint
`doi:10.5281/zenodo.25430047`):
1. Exact operational error probability `codeAvgError (BSC p ...) (resonatorCode m) (twoStateResonator u₀)
   = twoRec p m = twoClosed p m → twoLimit p = resonance 2 (alpha p) < 1 / (alpha p + 1) = p`
   of an explicit 2-state time-invariant reflection decoder on `BSC(p)^(2m)` (strictly beating the
   passive 1-shot Hellman–Cover `1 / (α + 1)` benchmark), plus general `S`-state resonator
   improvement and `k`-step synchronizing reset convergence;
2. Unconditional all-blocklength decoding error floor `p ^ C(S, 2) / 2 ≤ codeAvgError W c D` and
   Shannon zero-rate collapse (`codeAvgError W c D ≤ ε → M ≤ 1 ∧ rate M n = 0`) for every
   pair-coalescing `S`-state time-invariant decoder on every `p`-positive DMC `W`; and
3. Exact initial-state-independent `|Y|^n`-state `shiftRegisterFSM` simulation of arbitrary block
   decoders, deterministic decoding rate converse, monotone finite-memory capacity recovery
   `C(S) → C` as `S → ∞`, and small-noise exponent sharpness.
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

noncomputable def blockMsgError {X Y : Type} [Fintype Y] (W : DMC X Y) {n M : ℕ}
    (c : Fin M → Fin n → X) (D : (Fin n → Y) → Fin M) (i : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if D y ≠ i then dmcWordProb W (c i) y else 0

noncomputable def blockAvgError {X Y : Type} [Fintype Y] (W : DMC X Y) {n M : ℕ}
    (c : Fin M → Fin n → X) (D : (Fin n → Y) → Fin M) : ℝ :=
  avgError (blockMsgError W c D)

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

def shiftRegister {Y : Type} {n : ℕ} (u : Fin n → Y) (y : Y) : Fin n → Y :=
  fun i => if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ else y

noncomputable def shiftRegisterFSM {Y : Type} [Fintype Y] {n M : ℕ}
    (u₀ : Fin n → Y) (D_blk : (Fin n → Y) → Fin M) : FSMDecoder Y (Fintype.card Y ^ n) M :=
  let e : (Fin n → Y) ≃ Fin (Fintype.card Y ^ n) := Fintype.equivFinOfCardEq (by simp)
  { initial := e u₀
    step := fun s y => e (shiftRegister (e.symm s) y)
    output := fun s => D_blk (e.symm s) }

noncomputable def capacity (A : ℕ → Set ℝ) (S : ℕ) : ℝ := sSup (A S)

structure CapacityInterface (A : ℕ → Set ℝ) (R : ℕ → ℝ) (K : ℕ) where
  zero_rate : ∀ S, 0 ∈ A S
  nested : ∀ S T, S ≤ T → A S ⊆ A T
  block_bounded : BddAbove (Set.range R)
  unrestricted : ∀ S r, r ∈ A S → ∃ n, r ≤ R n
  simulation : ∀ n S, K ^ (n + 1) ≤ S → R n ≤ sSup (A S)

structure SharpnessWitness (S k : ℕ) where
  C : ℝ
  C_nonneg : 0 ≤ C
  err : ℝ → ℝ
  small_noise : ∀ p : ℝ, 0 < p → p ≤ 1 / 2 → err p ≤ C * p ^ k


/-- **Operational 2-State Time-Invariant BSC Resonator Decoder & Synchronizing Reset**:
on the Binary Symmetric Channel `BSC p` (`0 < p < 1/2`), for **every** initial state `u₀ : Fin 2`
and **every** pair count `m : ℕ`:
(1) the explicit 2-state time-invariant reflection decoder `twoStateResonator u₀` decoding the
blocklength-`2m` alternating code `resonatorCode m` has **exact** operational average error
probability `codeAvgError (BSC p ...) (resonatorCode m) (twoStateResonator u₀) = twoRec p m =
twoClosed p m`;
(2) as `m → ∞`, this operational decoding error converges monotonically from above to
`twoLimit p = resonance 2 (alpha p) < 1 / (alpha p + 1) = p` (strictly breaking the passive
2-state Hellman–Cover `1 / (α + 1)` bound at finite blocklength for every `m ≥ 2`); and
(3) for every `S ≥ 2`, `resonance S (alpha p) < 1 / ((alpha p)^(S - 1) + 1)` and the `k`-step
alternating reflection word synchronizes every state `u ≤ k` to `0` (`resetIter k k u = 0`). -/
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

/-- **Finite-State DMC Coalescence Error Floor `p^{C(S, 2)} / 2` & All-Blocklength Zero-Rate Converse**:
(1) in any finite deterministic decoder transition graph `g : U → Y → U`, every reachable state
pair coalesces in at most `C(|U|, 2)` steps (`Meet g n x`); and
(2) for **every** `p`-positive DMC `W : DMC X Y` (`Positive W p`), **every** `S`-state
time-invariant decoder `D : FSMDecoder Y S M` whose state pairs are mutually coalescent
(`∀ u₁ u₂, ∃ k, Meet D.step k (u₁, u₂)`), **every** blocklength `n : ℕ`, and **every** `M`-message
block code `c : Fin M → Fin n → X`:
if `2 ≤ M`, then `errorFloor S p = p ^ C(S, 2) / 2 ≤ codeAvgError W c D`; consequently, at any
target error `ε < errorFloor S p`, every `ε`-reliable block code has `M ≤ 1` and zero rate
`rate M n = 0` regardless of how large `n` grows. -/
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

/-- **Growing-Memory Shift-Register Simulation, Deterministic Rate Converse & Capacity Recovery**:
(1) for **every** `DMC X Y`, initial register `u₀ : Fin n → Y`, block code `c`, and arbitrary
blocklength-`n` decoder `D_blk : (Fin n → Y) → Fin M`, the `|Y|^n`-state time-invariant machine
`shiftRegisterFSM u₀ D_blk` reproduces `D_blk` with identical operational error probability
`codeAvgError W c (shiftRegisterFSM u₀ D_blk) = blockAvgError W c D_blk`;
(2) any `ε`-reliable finite-state decoder `D : FSMDecoder Y S M` (`0 ≤ ε < 1`, `M, n, |Y| ≥ 1`)
satisfies `(M : ℝ) * (1 - ε) ≤ |Y|^n` and `rate M n ≤ (log |Y| - log(1 - ε)) / log 2`; and
(3) under `CapacityInterface A R K`, `capacity A` is monotone and converges to the unrestricted
Shannon supremum `Tendsto (capacity A) atTop (𝓝 (sSup (Set.range R)))` as `S → ∞`, while any
`SharpnessWitness S k` with `d < k` strictly beats `p^d / 2` at small noise (`13 < 14 < 16 < C(14,2) = 91`). -/
theorem growing_memory_simulation_rate_converse_and_capacity_recovery :
    (∀ {X Y : Type} [Fintype Y] {n M : ℕ} (W : DMC X Y) (u₀ : Fin n → Y)
      (c : Fin M → Fin n → X) (D_blk : (Fin n → Y) → Fin M),
      codeAvgError W c (shiftRegisterFSM u₀ D_blk) = blockAvgError W c D_blk) ∧
    (∀ {X Y : Type} [Fintype Y] {S M n : ℕ} (W : DMC X Y)
      (c : Fin M → Fin n → X) (D : FSMDecoder Y S M) (ε : ℝ),
      0 < M → 0 < n → 0 < Fintype.card Y → 0 ≤ ε → ε < 1 →
      codeAvgError W c D ≤ ε →
      (M : ℝ) * (1 - ε) ≤ (Fintype.card Y : ℝ) ^ n ∧
      rate M n ≤ (Real.log (Fintype.card Y : ℝ) - Real.log (1 - ε)) / Real.log 2) ∧
    (∀ (A : ℕ → Set ℝ) (R : ℕ → ℝ) (K : ℕ),
      CapacityInterface A R K →
      Monotone (capacity A) ∧ Tendsto (capacity A) atTop (𝓝 (sSup (Set.range R)))) ∧
    (∀ {S k d : ℕ} (H : SharpnessWitness S k),
      d < k → ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 2 ∧ H.err p < p ^ d / 2) ∧
    (Nat.choose 14 2 = 91 ∧ 14 - 1 < 16 ∧ 14 < 16) := by
  sorry

end ShannonDmcDecoder
