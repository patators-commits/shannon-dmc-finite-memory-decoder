module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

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

end ShannonDmcDecoder
