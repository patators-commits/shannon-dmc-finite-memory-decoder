module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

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

end ShannonDmcDecoder
