module

public import Mathlib

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace ShannonDmcDecoder.Core
/-!
  Challenge.lean
  Finite-state decoding of discrete memoryless channels.
-/

/- ============================================================
   0. Basic objects
   ============================================================ -/

structure DMC (X Y : Type) [Fintype Y] where
  W : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ W x y
  normalized : ∀ x, ∑ y, W x y = 1

def Positive {X Y : Type} [Fintype Y]
    (W : DMC X Y) (p : ℝ) : Prop :=
  0 < p ∧ ∀ x y, p ≤ W.W x y

structure FSMDecoder (Y : Type) (S M : ℕ) where
  initial : Fin S
  step : Fin S → Y → Fin S
  output : Fin S → Fin M

abbrev BlockCode (X : Type) (n M : ℕ) :=
  Fin M → Fin n → X

abbrev CausalCode (X Y : Type) (n M : ℕ) :=
  (t : Fin n) → Fin M → (Fin t.val → Y) → X

def toCausal {X Y : Type} {n M : ℕ}
    (c : BlockCode X n M) : CausalCode X Y n M :=
  fun t m _ => c m t

def avgError {M : ℕ} (e : Fin M → ℝ) : ℝ :=
  (∑ i, e i) / (M : ℝ)

def rate (M n : ℕ) : ℝ :=
  Real.log (M : ℝ) / ((n : ℝ) * Real.log 2)

theorem rate_one (n : ℕ) : rate 1 n = 0 := by
  simp [rate]

theorem rate_two_pos {n : ℕ} (hn : 0 < n) :
    0 < rate 2 n := by
  have hl : 0 < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast hn
  unfold rate
  apply div_pos
  · exact Real.log_pos (by norm_num)
  · exact mul_pos hn' hl

theorem dmc_entry_le_one
    {X Y : Type} [Fintype Y]
    (W : DMC X Y) (x : X) (y : Y) :
    W.W x y ≤ 1 := by
  classical
  have h :
      W.W x y ≤ ∑ z, W.W x z :=
    Finset.single_le_sum
      (f := fun z => W.W x z)
      (fun z _ => W.nonneg x z)
      (Finset.mem_univ y)
  exact h.trans_eq (W.normalized x)

/- ============================================================
   1. Resonator algebra
   ============================================================ -/

def alpha (p : ℝ) : ℝ := (1 - p) / p

def resonance (S : ℕ) (a : ℝ) : ℝ :=
  (a ^ (S - 1) * (a + 1) - 2) /
    (2 * (a ^ (2 * S - 1) - 1))

def resonanceCore (a t : ℝ) : ℝ :=
  (t * (a + 1) - 2) / (2 * (a * t ^ 2 - 1))

theorem alpha_gt_one {p : ℝ}
    (hp : 0 < p) (hh : p < 1 / 2) :
    1 < alpha p := by
  unfold alpha
  apply (lt_div_iff₀ hp).2
  linarith

theorem resonance_identity (a t : ℝ) :
    2 * (a * t ^ 2 - 1) -
        (t * (a + 1) - 2) * (t + 1)
      = t * (a - 1) * (t - 1) := by
  ring

theorem resonance_core_strict
    {a t : ℝ} (ha : 1 < a) (ht : 1 < t) :
    resonanceCore a t < 1 / (t + 1) := by
  have ht0 : 0 < t := by
    linarith
  have hsq : 1 < t ^ 2 :=
    one_lt_pow₀ ht (by norm_num)
  have hprod : 1 < a * t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha)
      (show 0 < t ^ 2 by positivity)]
  have hd : 0 < 2 * (a * t ^ 2 - 1) := by
    linarith
  have he : 0 < t + 1 := by
    linarith
  have hgap :
      0 < t * (a - 1) * (t - 1) :=
    mul_pos
      (mul_pos ht0 (sub_pos.mpr ha))
      (sub_pos.mpr ht)
  unfold resonanceCore
  apply (div_lt_div_iff₀ hd he).2
  linarith [resonance_identity a t]

theorem resonance_eq_core
    {S : ℕ} (hS : 2 ≤ S) (a : ℝ) :
    resonance S a =
      resonanceCore a (a ^ (S - 1)) := by
  have he :
      2 * S - 1 = 1 + (S - 1) * 2 := by
    omega
  unfold resonance resonanceCore
  rw [he, pow_add, pow_mul, pow_one]

theorem resonance_strict
    {S : ℕ} (hS : 2 ≤ S)
    {a : ℝ} (ha : 1 < a) :
    resonance S a < 1 / (a ^ (S - 1) + 1) := by
  rw [resonance_eq_core hS]
  apply resonance_core_strict ha
  exact one_lt_pow₀ ha (by omega)

theorem resonance_bsc_strict
    {S : ℕ} (hS : 2 ≤ S)
    {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) :
    resonance S (alpha p) <
      1 / ((alpha p) ^ (S - 1) + 1) :=
  resonance_strict hS (alpha_gt_one hp hh)

theorem likelihood_overlap
    {a x y : ℝ}
    (_ha : 0 ≤ a)
    (hx : x ≤ a * y)
    (hy : y ≤ a * x) :
    x + y ≤ (1 + a) * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith only [hy]
  · rw [min_eq_right h]
    linarith only [hx]

theorem overlap_sum
    {I : Type} [Fintype I]
    (x y : I → ℝ) {a : ℝ}
    (ha : 0 ≤ a)
    (hx : ∀ i, x i ≤ a * y i)
    (hy : ∀ i, y i ≤ a * x i)
    (sx : ∑ i, x i = 1)
    (sy : ∑ i, y i = 1) :
    1 / (1 + a) ≤ (∑ i, min (x i) (y i)) / 2 := by
  have h :=
    Finset.sum_le_sum
      (s := Finset.univ)
      (fun i _ => likelihood_overlap ha (hx i) (hy i))
  rw [Finset.sum_add_distrib, sx, sy,
    ← Finset.mul_sum] at h
  apply (div_le_div_iff₀
    (show 0 < 1 + a by linarith)
    (show (0 : ℝ) < 2 by norm_num)).2
  nlinarith

theorem resonance_window
    {S n : ℕ} (hS : 2 ≤ S) (hn : n ≤ S - 1)
    {a P : ℝ} (ha : 1 < a)
    (hP : 1 / (1 + a ^ n) ≤ P) :
    resonance S a < P := by
  have hpow : a ^ n ≤ a ^ (S - 1) :=
    pow_le_pow_right₀ ha.le hn
  have ha0 : 0 < a := by
    linarith
  have hden :
      1 / (a ^ (S - 1) + 1) ≤ 1 / (1 + a ^ n) := by
    apply one_div_le_one_div_of_le
    · positivity
    · linarith
  exact lt_of_lt_of_le (resonance_strict hS ha)
    (hden.trans hP)

/- ============================================================
   2. Stationary reflection rule and reset word
   ============================================================ -/

def reflect (k : ℕ) (b : Bool) (u : ℕ) : ℕ :=
  if b then k - u else k - 1 - u

theorem reflect_le (k u : ℕ) (b : Bool) :
    reflect k b u ≤ k := by
  cases b with
  | false =>
      exact (Nat.sub_le (k - 1) u).trans (Nat.sub_le k 1)
  | true =>
      exact Nat.sub_le k u

def reflectFin (k : ℕ) (u : Fin (k + 1))
    (b : Bool) : Fin (k + 1) :=
  ⟨reflect k b u.val, Nat.lt_succ_of_le
    (reflect_le k u.val b)⟩

def resetPair (k u : ℕ) : ℕ :=
  reflect k false (reflect k true u)

theorem reset_pair_eq
    {k u : ℕ} (hu : u ≤ k) :
    resetPair k u = u - 1 := by
  simp [resetPair, reflect]
  omega

def resetIter (k : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | n + 1, u => resetPair k (resetIter k n u)

theorem reset_iter_eq
    {k u : ℕ} (hu : u ≤ k) (n : ℕ) :
    resetIter k n u = u - n := by
  induction n with
  | zero => simp [resetIter]
  | succ n ih =>
      have hsub : u - n ≤ k :=
        (Nat.sub_le u n).trans hu
      rw [resetIter, ih, reset_pair_eq hsub]
      omega

theorem synchronizing_word
    {k u : ℕ} (hu : u ≤ k) :
    resetIter k k u = 0 := by
  rw [reset_iter_eq hu]
  exact Nat.sub_eq_zero_of_le hu

/- ============================================================
   3. Corrected two-state recurrence
   ============================================================ -/

def twoLimit (p : ℝ) : ℝ :=
  p * (1 + p) / (2 * (1 - p * (1 - p)))

def twoClosed (p : ℝ) (m : ℕ) : ℝ :=
  (p * (1 + p) +
    (1 - 2 * p) * (p * (1 - p)) ^ m) /
      (2 * (1 - p * (1 - p)))

def twoRec (p : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | m + 1 =>
      twoRec p m -
        (1 - 2 * p) * (p * (1 - p)) ^ m / 2

theorem two_den_pos (p : ℝ) :
    0 < 1 - p * (1 - p) := by
  nlinarith [sq_nonneg (p - 1 / 2)]

theorem two_initial (p : ℝ) :
    twoClosed p 0 = 1 / 2 := by
  have hd := (two_den_pos p).ne'
  unfold twoClosed
  rw [pow_zero]
  field_simp
  ring

theorem two_step (p : ℝ) (m : ℕ) :
    twoClosed p (m + 1) =
      twoClosed p m -
        (1 - 2 * p) * (p * (1 - p)) ^ m / 2 := by
  have hd := (two_den_pos p).ne'
  unfold twoClosed
  rw [pow_succ]
  field_simp
  ring

theorem two_rec_closed (p : ℝ) (m : ℕ) :
    twoRec p m = twoClosed p m := by
  induction m with
  | zero =>
      exact (two_initial p).symm
  | succ m ih =>
      rw [twoRec, ih, two_step]

theorem two_rec_first (p : ℝ) :
    twoRec p 1 = p := by
  rw [twoRec, twoRec, pow_zero]
  ring

theorem two_rec_tendsto
    {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) :
    Tendsto (twoRec p) atTop (𝓝 (twoLimit p)) := by
  have hq : 0 ≤ p * (1 - p) :=
    mul_nonneg hp.le (by linarith)
  have hr : p * (1 - p) < 1 := by
    linarith [two_den_pos p]
  have ht :
      Tendsto (fun m : ℕ => (p * (1 - p)) ^ m)
        atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq hr
  have hc :
      Tendsto (fun _ : ℕ => p * (1 + p))
        atTop (𝓝 (p * (1 + p))) :=
    tendsto_const_nhds
  have hm := ht.const_mul (1 - 2 * p)
  have h :=
    (hc.add hm).div_const (2 * (1 - p * (1 - p)))
  have he : twoRec p = twoClosed p :=
    funext (two_rec_closed p)
  rw [he]
  change Tendsto
    (fun m : ℕ =>
      (p * (1 + p) +
        (1 - 2 * p) * (p * (1 - p)) ^ m) /
          (2 * (1 - p * (1 - p))))
    atTop
    (𝓝 (p * (1 + p) / (2 * (1 - p * (1 - p)))))
  simpa only [mul_zero, add_zero] using h

theorem two_strict_above_limit
    {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2)
    (m : ℕ) :
    twoLimit p < twoRec p m := by
  rw [two_rec_closed]
  unfold twoClosed twoLimit
  have hd : 0 < 2 * (1 - p * (1 - p)) :=
    mul_pos (by norm_num) (two_den_pos p)
  apply (div_lt_div_iff_of_pos_right hd).2
  have hq : 0 < 1 - p := by
    linarith
  have hcoef : 0 < 1 - 2 * p := by
    linarith
  exact lt_add_of_pos_right _
    (mul_pos hcoef (pow_pos (mul_pos hp hq) m))

/- Exact rational certificates. -/

theorem certificate_alpha :
    alpha (1 / 10) = 9 := by
  norm_num [alpha]

theorem certificate_S2 :
    resonance 2 9 = 11 / 182 := by
  norm_num [resonance]

theorem certificate_S3 :
    resonance 3 9 = 101 / 14762 := by
  norm_num [resonance]

theorem certificate_S4 :
    resonance 4 9 = 911 / 1195742 := by
  norm_num [resonance]

theorem certificate_two_limit :
    twoLimit (1 / 10) = 11 / 182 := by
  norm_num [twoLimit]

theorem certificate_two_n2 :
    twoRec (1 / 10) 1 = 1 / 10 := by
  exact two_rec_first _

theorem certificate_two_n4 :
    twoRec (1 / 10) 2 = 8 / 125 := by
  norm_num [twoRec]

theorem certificate_breakthrough :
    twoRec (1 / 10) 2 < 2 / 25 ∧
    (2 / 25 : ℝ) < 1 / 10 := by
  norm_num [twoRec]

theorem counterexample_missing_half :
    twoRec (1 / 10) 1 ≠ 1 / 5 := by
  norm_num [twoRec]

theorem counterexample_missing_factor :
    (1 / 10 : ℝ) /
        (2 * (1 - (1 / 10) * (9 / 10))) ≠
      twoLimit (1 / 10) := by
  norm_num [twoLimit]

theorem counterexample_max_error :
    (1 / 10 : ℝ) < 10 / 91 := by
  norm_num

theorem burnside_S3 :
    (729 + 3 * 9 + 2 * 9 : ℕ) / 6 = 129 := by
  norm_num

theorem counterexample_orbits :
    (729 + 3 * 9 + 2 * 9 : ℕ) / 6 ≠ 139 := by
  norm_num

theorem counterexample_single_output :
    (1 / 2 : ℝ) * (1 / 2) <
      (1 / 2 : ℝ) * 1 ^ (2 - 1 : ℕ) := by
  norm_num

/- ============================================================
   4. Bellman tail certificate
   ============================================================ -/

section Bellman

variable {U : Type}

def Bellman (p : ℝ) (a b : U → U)
    (v : U → ℝ) (u : U) : ℝ :=
  (1 - p) * min (v (a u)) (v (b u)) +
    p * max (v (a u)) (v (b u))

theorem bellman_lower
    {p c : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (a b : U → U) (v : U → ℝ)
    (hv : ∀ u, c ≤ v u) (u : U) :
    c ≤ Bellman p a b v u := by
  have hmin : c ≤ min (v (a u)) (v (b u)) :=
    le_min (hv _) (hv _)
  have hmax : c ≤ max (v (a u)) (v (b u)) :=
    (hv _).trans (le_max_left _ _)
  unfold Bellman
  nlinarith [
    mul_le_mul_of_nonneg_left hmin
      (show 0 ≤ 1 - p by linarith),
    mul_le_mul_of_nonneg_left hmax hp]

theorem bellman_tail
    {p c : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (a b : U → U) (v : U → ℝ)
    (hv : ∀ u, c ≤ v u)
    (n : ℕ) (u : U) :
    c ≤ (Bellman p a b)^[n] v u := by
  induction n generalizing u with
  | zero =>
      exact hv u
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact bellman_lower hp hq a b _ ih u

theorem bellman_pair_tail
    {p c d : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (a b : U → U) (e f : U → ℝ)
    (he : ∀ u, c ≤ e u)
    (hf : ∀ u, d ≤ f u)
    (n : ℕ) (u : U) :
    c + d ≤
      (Bellman p a b)^[n] e u +
      (Bellman p a b)^[n] f u :=
  add_le_add
    (bellman_tail hp hq a b e he n u)
    (bellman_tail hp hq a b f hf n u)

theorem bellman_deterministic
    (p : ℝ) (g : U → U) (v : U → ℝ) :
    Bellman p g g v = fun u => v (g u) := by
  funext u
  simp [Bellman]
  ring

theorem bellman_identity
    (p : ℝ) (v : U → ℝ) :
    Bellman p id id v = v := by
  exact bellman_deterministic p id v

theorem bellman_identity_iter
    (p : ℝ) (v : U → ℝ) (n : ℕ) :
    (Bellman p id id)^[n] v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih,
        bellman_identity]

end Bellman

def spanWitness (u : Fin 3) : ℝ :=
  if u.val = 0 then 1 else 0

theorem counterexample_span (p : ℝ) (n : ℕ) :
    (Bellman p id id)^[n] spanWitness 0 -
      (Bellman p id id)^[n] spanWitness 1 = 1 := by
  rw [bellman_identity_iter]
  norm_num [spanWitness]

/- ============================================================
   5. A finite shortest-path bound
   ============================================================ -/

section Distance

variable {A B : Type}

def FirstAt (P : ℕ → A → Prop) (n : ℕ) (x : A) : Prop :=
  P n x ∧ ∀ m, m < n → ¬ P m x

theorem firstAt_unique
    {P : ℕ → A → Prop} {x : A} {m n : ℕ}
    (hm : FirstAt P m x) (hn : FirstAt P n x) :
    m = n := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hn.2 m hlt hm.1
  · exact hm.2 n hgt hn.1

theorem distance_count
    (P : ℕ → A → Prop) (label : A → B)
    (s : Finset B)
    (compatible : ∀ x y, label x = label y →
      ∀ n, P n x ↔ P n y)
    (down : ∀ n x, FirstAt P (n + 1) x →
      label x ∈ s ∧ ∃ y, FirstAt P n y)
    {n : ℕ} {x : A} (hx : FirstAt P n x) :
    n ≤ s.card := by
  classical
  have build :
      ∀ k : ℕ, ∀ z : A, FirstAt P k z →
        ∃ t : Finset B,
          t ⊆ s ∧ t.card = k ∧
          ∀ b ∈ t, ∃ j ≤ k, ∃ w : A,
            FirstAt P j w ∧ label w = b := by
    intro k
    induction k with
    | zero =>
        intro z _
        exact ⟨∅, Finset.empty_subset _, by simp,
          by simp⟩
    | succ k ih =>
        intro z hz
        obtain ⟨hzs, w, hw⟩ := down k z hz
        obtain ⟨t, hts, hcard, hlevels⟩ := ih w hw
        have hnew : label z ∉ t := by
          intro hmem
          obtain ⟨j, hj, v, hv, heq⟩ :=
            hlevels (label z) hmem
          have hp : P j z :=
            (compatible v z heq j).mp hv.1
          exact hz.2 j (by omega) hp
        refine ⟨insert (label z) t, ?_, ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_insert.mp hb with h | h
          · exact h ▸ hzs
          · exact hts h
        · rw [Finset.card_insert_of_notMem hnew, hcard]
        · intro b hb
          rcases Finset.mem_insert.mp hb with h | h
          · subst b
            exact ⟨k + 1, le_rfl, z, hz, rfl⟩
          · obtain ⟨j, hj, v, hv, heq⟩ :=
              hlevels b h
            exact ⟨j, by omega, v, hv, heq⟩
  obtain ⟨t, ht, hc, _⟩ := build n x hx
  rw [← hc]
  exact Finset.card_le_card ht

theorem shortest_exists
    (P : ℕ → A → Prop) (x : A)
    (h : ∃ n, P n x) :
    ∃ n, FirstAt P n x := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h,
    fun m hm => Nat.find_min h hm⟩

end Distance

/- ============================================================
   6. Walks and the unordered-pair meeting lemma
   ============================================================ -/

section Meeting

variable {U Y : Type}

def Walk (g : U → Y → U) : ℕ → U → U → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ y, Walk g n (g u y) v

theorem walk_zero (g : U → Y → U) (u : U) :
    Walk g 0 u u := rfl

theorem walk_append
    (g : U → Y → U)
    {m n : ℕ} {u v w : U}
    (h₁ : Walk g m u v)
    (h₂ : Walk g n v w) :
    Walk g (m + n) u w := by
  induction m generalizing u with
  | zero =>
      change u = v at h₁
      subst u
      simpa using h₂
  | succ m ih =>
      obtain ⟨y, hy⟩ := h₁
      rw [Nat.succ_add]
      exact ⟨y, ih hy⟩

theorem walk_any [Nonempty Y]
    (g : U → Y → U) (n : ℕ) (u : U) :
    ∃ v, Walk g n u v := by
  induction n generalizing u with
  | zero => exact ⟨u, rfl⟩
  | succ n ih =>
      let y := Classical.choice (inferInstance : Nonempty Y)
      obtain ⟨v, hv⟩ := ih (g u y)
      exact ⟨v, y, hv⟩

def Meet (g : U → Y → U) (n : ℕ) (x : U × U) : Prop :=
  ∃ v, Walk g n x.1 v ∧ Walk g n x.2 v

theorem meet_swap
    (g : U → Y → U) (n : ℕ) (a b : U) :
    Meet g n (a, b) ↔ Meet g n (b, a) := by
  constructor
  · rintro ⟨v, ha, hb⟩
    exact ⟨v, hb, ha⟩
  · rintro ⟨v, hb, ha⟩
    exact ⟨v, ha, hb⟩

theorem meet_zero_iff
    (g : U → Y → U) (x : U × U) :
    Meet g 0 x ↔ x.1 = x.2 := by
  constructor
  · rintro ⟨v, ha, hb⟩
    change x.1 = v at ha
    change x.2 = v at hb
    exact ha.trans hb.symm
  · intro h
    exact ⟨x.2, h, rfl⟩

theorem meet_from_common_start
    (g : U → Y → U)
    {a b v : U} {l h k : ℕ}
    (hva : Walk g l v a)
    (hvb : Walk g l v b)
    (hav : Walk g h a v)
    (hbv : Walk g k b v) :
    ∃ n, Meet g n (a, b) := by
  have ha := walk_append g
    (walk_append g hav hvb) hbv
  have hb := walk_append g
    (walk_append g hbv hva) hav
  have he : k + l + h = h + l + k := by
    omega
  rw [he] at hb
  exact ⟨h + l + k, v, ha, hb⟩

def pairLabel [DecidableEq U] (x : U × U) : Finset U :=
  {x.1, x.2}

theorem pairLabel_cases [DecidableEq U] {x y : U × U}
    (h : pairLabel x = pairLabel y) :
    (x.1 = y.1 ∧ x.2 = y.2) ∨
    (x.1 = y.2 ∧ x.2 = y.1) := by
  have h₁ : x.1 ∈ pairLabel y := by
    rw [← h]
    simp [pairLabel]
  have h₂ : x.2 ∈ pairLabel y := by
    rw [← h]
    simp [pairLabel]
  have h₃ : y.1 ∈ pairLabel x := by
    rw [h]
    simp [pairLabel]
  have h₄ : y.2 ∈ pairLabel x := by
    rw [h]
    simp [pairLabel]
  simp [pairLabel] at h₁ h₂ h₃ h₄
  rcases h₁ with h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ <;>
    rcases h₄ with h₄ | h₄ <;>
    grind

theorem meeting_bound [Fintype U]
    (g : U → Y → U) (x : U × U)
    (reachable : ∃ n, Meet g n x) :
    ∃ n ≤ Nat.choose (Fintype.card U) 2,
      Meet g n x := by
  classical
  let s : Finset (Finset U) :=
    Finset.univ.powersetCard 2
  have compat :
      ∀ x y : U × U, pairLabel x = pairLabel y →
        ∀ n, Meet g n x ↔ Meet g n y := by
    intro x y he n
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    have hh :
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
      pairLabel_cases he
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact meet_swap g n _ _
  have down :
      ∀ n (x : U × U), FirstAt (Meet g) (n + 1) x →
        pairLabel x ∈ s ∧
        ∃ y, FirstAt (Meet g) n y := by
    intro n x hx
    have hne : x.1 ≠ x.2 := by
      intro he
      exact hx.2 0 (Nat.zero_lt_succ n)
        ((meet_zero_iff g x).2 he)
    have hmem : pairLabel x ∈ s := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · exact Finset.subset_univ _
      · simp [pairLabel, hne]
    obtain ⟨v, ha, hb⟩ := hx.1
    obtain ⟨ya, hya⟩ := ha
    obtain ⟨yb, hyb⟩ := hb
    refine ⟨hmem, (g x.1 ya, g x.2 yb), ?_⟩
    constructor
    · exact ⟨v, hya, hyb⟩
    · intro m hm hmeet
      obtain ⟨w, hwa, hwb⟩ := hmeet
      exact hx.2 (m + 1) (by omega)
        ⟨w, ⟨ya, hwa⟩, ⟨yb, hwb⟩⟩
  obtain ⟨n, hn⟩ :=
    shortest_exists (Meet g) x reachable
  have hc := distance_count
    (Meet g) pairLabel s compat down hn
  have he : s.card = Nat.choose (Fintype.card U) 2 := by
    simp [s]
  rw [he] at hc
  exact ⟨n, hc, hn.1⟩

theorem synchronized_meeting [Fintype U]
    (g : U → Y → U)
    {a b v : U} {l h k : ℕ}
    (hva : Walk g l v a)
    (hvb : Walk g l v b)
    (hav : Walk g h a v)
    (hbv : Walk g k b v) :
    ∃ n ≤ Nat.choose (Fintype.card U) 2,
      Meet g n (a, b) :=
  meeting_bound g (a, b)
    (meet_from_common_start g hva hvb hav hbv)

theorem meeting_pad [Nonempty Y]
    (g : U → Y → U)
    {x : U × U} {n B : ℕ}
    (hn : n ≤ B) (hm : Meet g n x) :
    Meet g B x := by
  obtain ⟨v, ha, hb⟩ := hm
  obtain ⟨w, hw⟩ := walk_any g (B - n) v
  have h₁ := walk_append g ha hw
  have h₂ := walk_append g hb hw
  rw [Nat.add_sub_of_le hn] at h₁ h₂
  exact ⟨w, h₁, h₂⟩

end Meeting

/- ============================================================
   7. Exponent arithmetic
   ============================================================ -/

def Phi (S : ℕ) : ℕ := Nat.choose S 2

theorem phi_zero : Phi 0 = 0 := by
  decide

theorem phi_one : Phi 1 = 0 := by
  decide

theorem phi_succ (S : ℕ) :
    Phi (S + 1) = Phi S + S := by
  change Nat.choose (S + 1) (1 + 1) =
    Nat.choose S 2 + S
  rw [Nat.choose_succ_succ]
  simp [Nat.add_comm]

theorem phi_mono_step {S : ℕ} (hS : 1 ≤ S) :
    Phi S + 1 ≤ Phi (S + 1) := by
  rw [phi_succ]
  omega

theorem phi_add_bound (r d : ℕ) (hr : 1 ≤ r) :
    Phi r + d ≤ Phi (r + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hs : 1 ≤ r + d := by
        omega
      calc
        Phi r + Nat.succ d = (Phi r + d) + 1 := by
          omega
        _ ≤ Phi (r + d) + 1 :=
          Nat.add_le_add_right ih 1
        _ ≤ Phi ((r + d) + 1) :=
          phi_mono_step hs
        _ = Phi (r + Nat.succ d) := rfl

theorem phi_monotone : Monotone Phi := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      rw [phi_succ]
      exact ih.trans (Nat.le_add_right _ _)

theorem exponent_budget
    {S r d B : ℕ}
    (hr : 1 ≤ r)
    (hd : d + r ≤ S)
    (hB : B ≤ Phi r) :
    d + B ≤ Phi S := by
  calc
    d + B ≤ Phi r + d := by omega
    _ ≤ Phi (r + d) := phi_add_bound r d hr
    _ ≤ Phi S := phi_monotone (by omega)

theorem phi_le_square (S : ℕ) :
    Phi S ≤ S ^ 2 := by
  induction S with
  | zero =>
      rw [phi_zero]
      norm_num
  | succ S ih =>
      rw [phi_succ]
      nlinarith

theorem phi_le_old (S : ℕ) (hS : 1 ≤ S) :
    Phi S ≤ S ^ 3 + S - 1 := by
  have h₁ := phi_le_square S
  have h₂ : S ^ 2 ≤ S ^ 3 := by
    calc
      S ^ 2 = S ^ 2 * 1 := by ring
      _ ≤ S ^ 2 * S :=
        Nat.mul_le_mul_left _ hS
      _ = S ^ 3 := by ring
  omega

theorem power_budget
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {a b : ℕ} (hab : a ≤ b) :
    p ^ b ≤ p ^ a :=
  pow_le_pow_of_le_one hp hq hab

theorem component_power_budget
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {S r d B : ℕ}
    (hr : 1 ≤ r)
    (hd : d + r ≤ S)
    (hB : B ≤ Phi r) :
    p ^ Phi S ≤ p ^ d * p ^ B := by
  rw [← pow_add]
  exact power_budget hp hq
    (exponent_budget hr hd hB)

/- ============================================================
   8. Probability kernels for the overlap argument
   ============================================================ -/

section Overlap

variable {U : Type} [Fintype U]

def overlap (μ ν : U → ℝ) : ℝ :=
  ∑ u, min (μ u) (ν u)

theorem overlap_single
    (μ ν : U → ℝ)
    (hμ : ∀ u, 0 ≤ μ u)
    (hν : ∀ u, 0 ≤ ν u)
    (u : U) {c : ℝ}
    (ha : c ≤ μ u) (hb : c ≤ ν u) :
    c ≤ overlap μ ν := by
  classical
  unfold overlap
  exact (le_min ha hb).trans
    (Finset.single_le_sum
      (f := fun v => min (μ v) (ν v))
      (fun v _ => le_min (hμ v) (hν v))
      (Finset.mem_univ u))

theorem overlap_error
    (μ ν : U → ℝ)
    (e f : U → ℝ)
    (hμ : ∀ u, 0 ≤ μ u)
    (hν : ∀ u, 0 ≤ ν u)
    (he : ∀ u, 0 ≤ e u)
    (hf : ∀ u, 0 ≤ f u)
    (hpair : ∀ u, 1 ≤ e u + f u) :
    overlap μ ν ≤
      (∑ u, μ u * e u) + (∑ u, ν u * f u) := by
  unfold overlap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  have hm : 0 ≤ min (μ u) (ν u) :=
    le_min (hμ u) (hν u)
  calc
    min (μ u) (ν u)
        = min (μ u) (ν u) * 1 := by ring
    _ ≤ min (μ u) (ν u) * (e u + f u) :=
      mul_le_mul_of_nonneg_left (hpair u) hm
    _ = min (μ u) (ν u) * e u +
          min (μ u) (ν u) * f u := by ring
    _ ≤ μ u * e u + ν u * f u :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (min_le_left _ _) (he u))
        (mul_le_mul_of_nonneg_right
          (min_le_right _ _) (hf u))

theorem overlap_mixture
    {I : Type} [Fintype I]
    (w : I → ℝ)
    (μ ν : I → U → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * overlap (μ i) (ν i)) ≤
      overlap
        (fun u => ∑ i, w i * μ i u)
        (fun u => ∑ i, w i * ν i u) := by
  unfold overlap
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  apply le_min
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (min_le_left _ _) (hw i)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (min_le_right _ _) (hw i)

theorem overlap_mixture_floor
    {I : Type} [Fintype I]
    (w : I → ℝ)
    (μ ν : I → U → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1)
    {c : ℝ}
    (hc : ∀ i, c ≤ overlap (μ i) (ν i)) :
    c ≤ overlap
      (fun u => ∑ i, w i * μ i u)
      (fun u => ∑ i, w i * ν i u) := by
  calc
    c = ∑ i, w i * c := by
      rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i, w i * overlap (μ i) (ν i) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hc i) (hw i)
    _ ≤ _ := overlap_mixture w μ ν hw

end Overlap

/- ============================================================
   9. Universal pair averaging
   ============================================================ -/

theorem pair_average
    {M : ℕ} (hM : 2 ≤ M)
    (e : Fin M → ℝ) {c : ℝ}
    (hpair : ∀ i j, i ≠ j → c ≤ e i + e j) :
    c / 2 ≤ avgError e := by
  classical
  have hMreal : (2 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by
    linarith
  have row (i : Fin M) :
      (M : ℝ) * c ≤
        (M : ℝ) * e i + (∑ j, e j) +
          (c - 2 * e i) := by
    have h :
        ∑ _j : Fin M, c ≤
          ∑ j : Fin M,
            (e i + e j +
              if j = i then c - 2 * e i else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : j = i
      · subst j
        simp
        linarith
      · simpa [hij] using hpair i j (Ne.symm hij)
    simpa [Finset.sum_add_distrib,
      nsmul_eq_mul] using h
  have total :=
    Finset.sum_le_sum
      (s := Finset.univ)
      (fun i _ => row i)
  simp only [
    Finset.sum_add_distrib,
    Finset.sum_sub_distrib,
    ← Finset.mul_sum,
    Finset.sum_const,
    Finset.card_univ,
    Fintype.card_fin,
    nsmul_eq_mul] at total
  have haux :
      (M : ℝ) * c ≤ 2 * ∑ i, e i := by
    by_contra h
    have hlt :
        2 * ∑ i, e i < (M : ℝ) * c :=
      lt_of_not_ge h
    have hprod :=
      mul_pos
        (show 0 < (M : ℝ) - 1 by linarith)
        (sub_pos.mpr hlt)
    nlinarith
  unfold avgError
  apply (div_le_div_iff₀
    (show (0 : ℝ) < 2 by norm_num) hMpos).2
  nlinarith

def errorFloor (S : ℕ) (p : ℝ) : ℝ :=
  p ^ Phi S / 2

theorem errorFloor_pos
    (S : ℕ) {p : ℝ} (hp : 0 < p) :
    0 < errorFloor S p := by
  unfold errorFloor
  positivity

theorem errorFloor_old_bound
    {S : ℕ} (hS : 1 ≤ S)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    p ^ (S ^ 3 + S - 1) / 2 ≤ errorFloor S p := by
  unfold errorFloor
  exact div_le_div_of_nonneg_right
    (power_budget hp hq (phi_le_old S hS))
    (by norm_num)

/- ============================================================
   10. Explicit probabilistic interface
   ============================================================ -/

structure MeetingWitness
    (U : Type) [Fintype U]
    (S : ℕ) (p ei ej : ℝ) where
  r : ℕ
  d : ℕ
  B : ℕ
  component_nonempty : 1 ≤ r
  entry_budget : d + r ≤ S
  meeting_budget : B ≤ Phi r
  μ : U → ℝ
  ν : U → ℝ
  μ_nonneg : ∀ u, 0 ≤ μ u
  ν_nonneg : ∀ u, 0 ≤ ν u
  suffix_overlap : p ^ B ≤ overlap μ ν
  prefix_transfer : p ^ d * overlap μ ν ≤ ei + ej

theorem meeting_witness_floor
    {U : Type} [Fintype U]
    {S : ℕ} {p ei ej : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1)
    (w : MeetingWitness U S p ei ej) :
    p ^ Phi S ≤ ei + ej := by
  calc
    p ^ Phi S ≤ p ^ w.d * p ^ w.B :=
      component_power_budget hp hq
        w.component_nonempty w.entry_budget
        w.meeting_budget
    _ ≤ p ^ w.d * overlap w.μ w.ν :=
      mul_le_mul_of_nonneg_left
        w.suffix_overlap (pow_nonneg hp _)
    _ ≤ ei + ej := w.prefix_transfer

theorem T2_from_meeting
    {S M : ℕ} {p : ℝ}
    (hp : 0 < p) (hq : p ≤ 1)
    (hM : 2 ≤ M)
    (e : Fin M → ℝ)
    (w : ∀ i j, i ≠ j →
      Nonempty (MeetingWitness (Fin S) S p (e i) (e j))) :
    errorFloor S p ≤ avgError e := by
  unfold errorFloor
  apply pair_average hM e
  intro i j hij
  obtain ⟨witness⟩ := w i j hij
  exact meeting_witness_floor hp.le hq witness

theorem short_horizon_floor
    {S n : ℕ} {p ei ej : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1)
    (hn : n ≤ Phi S)
    (hcommon : p ^ n ≤ ei + ej) :
    p ^ Phi S ≤ ei + ej :=
  (power_budget hp hq hn).trans hcommon

theorem T2_exclusion
    {S M : ℕ} {p ε : ℝ}
    (hp : 0 < p) (hq : p ≤ 1)
    (hM : 2 ≤ M)
    (e : Fin M → ℝ)
    (w : ∀ i j, i ≠ j →
      Nonempty (MeetingWitness (Fin S) S p (e i) (e j)))
    (hε : ε < errorFloor S p) :
    ¬ avgError e ≤ ε := by
  intro he
  exact (not_lt_of_ge
    ((T2_from_meeting hp hq hM e w).trans he)) hε

/- ============================================================
   11. Real suprema and zero capacity
   ============================================================ -/

def capacity (A : ℕ → Set ℝ) (S : ℕ) : ℝ :=
  sSup (A S)

theorem capacity_nonneg
    (A : ℕ → Set ℝ) (S : ℕ)
    (hzero : 0 ∈ A S)
    (hbound : BddAbove (A S)) :
    0 ≤ capacity A S :=
  le_csSup hbound hzero

theorem capacity_zero
    (A : ℕ → Set ℝ) (S : ℕ)
    (hzero : 0 ∈ A S)
    (honly : ∀ r ∈ A S, r = 0) :
    capacity A S = 0 := by
  have he : A S = {0} := by
    ext r
    constructor
    · intro hr
      exact Set.mem_singleton_iff.mpr (honly r hr)
    · intro hr
      rw [Set.mem_singleton_iff.mp hr]
      exact hzero
  unfold capacity
  rw [he]
  simp

theorem capacity_positive
    (A : ℕ → Set ℝ) (S n : ℕ)
    (hn : 0 < n)
    (hbound : BddAbove (A S))
    (hcode : rate 2 n ∈ A S) :
    0 < capacity A S :=
  lt_of_lt_of_le (rate_two_pos hn)
    (le_csSup hbound hcode)

/- ============================================================
   12. Eventual finite breakthrough
   ============================================================ -/

theorem eventual_finite_block
    {E : ℕ → ℝ} {L ε : ℝ}
    (hlim : Tendsto E atTop (𝓝 L))
    (hε : L < ε) (N : ℕ) :
    ∃ m : ℕ, N < 2 * m ∧ E m < ε := by
  have h₁ : ∀ᶠ m in atTop, E m < ε :=
    hlim.eventually (gt_mem_nhds hε)
  have h₂ : ∀ᶠ m : ℕ in atTop, N + 1 ≤ m :=
    eventually_ge_atTop (N + 1)
  obtain ⟨m, hm, he⟩ := (h₂.and h₁).exists
  exact ⟨m, by omega, he⟩

structure ResonatorInterface
    (S N : ℕ) (a ε : ℝ)
    (A : ℕ → Set ℝ) (Rshort : ℝ) where
  E : ℕ → ℝ
  binaryOpt : ℝ
  convergence :
    Tendsto E atTop (𝓝 (resonance S a))
  admissible :
    ∀ m, N < 2 * m → E m < ε →
      rate 2 (2 * m) ∈ A S
  short_exclusion :
    ε < binaryOpt → Rshort = 0
  bounded : BddAbove (A S)

theorem T1_window
    {S N : ℕ} {a ε Rshort : ℝ}
    {A : ℕ → Set ℝ}
    (H : ResonatorInterface S N a ε A Rshort)
    (hleft : resonance S a < ε)
    (hright : ε < H.binaryOpt) :
    Rshort = 0 ∧
      0 < capacity A S ∧
      ∃ m, N < 2 * m ∧ H.E m < ε := by
  obtain ⟨m, hn, he⟩ :=
    eventual_finite_block H.convergence hleft N
  have hrate := H.admissible m hn he
  exact ⟨H.short_exclusion hright,
    capacity_positive A S (2 * m)
      (by omega) H.bounded hrate,
    m, hn, he⟩

theorem T1_two_state_finite
    {p ε : ℝ} (hp : 0 < p) (hh : p < 1 / 2)
    (hε : twoLimit p < ε) (N : ℕ) :
    ∃ m, N < 2 * m ∧ twoRec p m < ε :=
  eventual_finite_block
    (two_rec_tendsto hp hh) hε N

/- ============================================================
   13. Shift register on exactly |Y|^n states
   ============================================================ -/

section Register

variable {Y : Type}

def shiftRegister {n : ℕ}
    (u : Fin n → Y) (y : Y) : Fin n → Y :=
  fun i =>
    if h : i.val + 1 < n then
      u ⟨i.val + 1, h⟩
    else y

def registerRun {n : ℕ}
    (u : Fin n → Y) (w : ℕ → Y) :
    ℕ → Fin n → Y
  | 0 => u
  | t + 1 => shiftRegister (registerRun u w t) (w t)

theorem register_coordinate
    {n : ℕ} (u : Fin n → Y) (w : ℕ → Y)
    (t : ℕ) (ht : t ≤ n)
    (i : Fin n) (hi : n ≤ i.val + t) :
    registerRun u w t i = w (i.val + t - n) := by
  induction t generalizing i with
  | zero =>
      have := i.isLt
      omega
  | succ t ih =>
      rw [registerRun]
      unfold shiftRegister
      split
      next h =>
        let j : Fin n := ⟨i.val + 1, h⟩
        have hj : n ≤ j.val + t := by
          dsimp [j]
          omega
        have he := ih (by omega) j hj
        have heq :
            j.val + t - n = i.val + (t + 1) - n := by
          dsimp [j]
          omega
        rw [heq] at he
        exact he
      next h =>
        have hi' := i.isLt
        have heq : i.val + (t + 1) - n = t := by
          omega
        rw [heq]

theorem register_exact
    {n : ℕ} (u : Fin n → Y) (w : ℕ → Y) :
    registerRun u w n = fun i => w i.val := by
  funext i
  rw [register_coordinate u w n le_rfl i (by omega)]
  congr 1
  omega

theorem register_decoder_exact
    {n : ℕ} {M : Type}
    (u : Fin n → Y) (w : ℕ → Y)
    (D : (Fin n → Y) → M) :
    D (registerRun u w n) =
      D (fun i => w i.val) := by
  rw [register_exact]

theorem register_card [Fintype Y] (n : ℕ) :
    Fintype.card (Fin n → Y) =
      Fintype.card Y ^ n := by
  simp

end Register

/- ============================================================
   14. Counting bound for deterministic block decoding
   ============================================================ -/

theorem success_count
    {M : ℕ} {Z : Type} [Fintype Z]
    (P : Fin M → Z → ℝ)
    (D : Z → Fin M)
    (hP : ∀ i z, P i z ≤ 1) :
    (∑ i, ∑ z, if D z = i then P i z else 0)
      ≤ (Fintype.card Z : ℝ) := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ z, ∑ i, if D z = i then P i z else 0)
        = ∑ z, P (D z) z := by
          apply Finset.sum_congr rfl
          intro z _
          simp
    _ ≤ ∑ _z : Z, (1 : ℝ) := by
          exact Finset.sum_le_sum
            (fun z _ => hP (D z) z)
    _ = (Fintype.card Z : ℝ) := by simp

theorem message_count
    {M : ℕ} {Z : Type} [Fintype Z]
    (hM : 0 < M)
    (P : Fin M → Z → ℝ)
    (D : Z → Fin M)
    (hP : ∀ i z, P i z ≤ 1)
    {ε : ℝ}
    (herr :
      avgError
        (fun i => 1 -
          ∑ z, if D z = i then P i z else 0) ≤ ε) :
    (M : ℝ) * (1 - ε) ≤ (Fintype.card Z : ℝ) := by
  have hpos : (0 : ℝ) < M := by
    exact_mod_cast hM
  unfold avgError at herr
  have h := (div_le_iff₀ hpos).mp herr
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hs := success_count P D hP
  nlinarith

theorem real_rate_bound
    {M n K : ℕ} {ε : ℝ}
    (hM : 0 < M) (hn : 0 < n) (hK : 0 < K)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hc : (M : ℝ) * (1 - ε) ≤ (K : ℝ) ^ n) :
    rate M n ≤
      (Real.log (K : ℝ) - Real.log (1 - ε)) /
        Real.log 2 := by
  have hm : (0 : ℝ) < M := by
    exact_mod_cast hM
  have hk : (0 : ℝ) < K := by
    exact_mod_cast hK
  have hn' : (1 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by
    linarith
  have he : 0 < 1 - ε := by
    linarith
  have hl : 0 < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hlog :=
    Real.log_le_log (mul_pos hm he) hc
  rw [Real.log_mul hm.ne' he.ne',
    Real.log_pow] at hlog
  have hneg : Real.log (1 - ε) ≤ 0 :=
    Real.log_nonpos he.le (by linarith)
  have haux :
      Real.log (M : ℝ) ≤
        (n : ℝ) *
          (Real.log (K : ℝ) - Real.log (1 - ε)) := by
    nlinarith only [hlog, hk,
      mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hn') hneg]
  unfold rate
  apply (div_le_div_iff₀ (mul_pos hn0 hl) hl).2
  calc
    Real.log (M : ℝ) * Real.log 2
        ≤ ((n : ℝ) *
            (Real.log (K : ℝ) - Real.log (1 - ε))) *
            Real.log 2 :=
      mul_le_mul_of_nonneg_right haux hl.le
    _ = (Real.log (K : ℝ) - Real.log (1 - ε)) *
          ((n : ℝ) * Real.log 2) := by
      ring

/- ============================================================
   15. T3. Monotone recovery of the unrestricted supremum
   ============================================================ -/

structure CapacityInterface
    (A : ℕ → Set ℝ)
    (R : ℕ → ℝ) (K : ℕ) where
  zero_rate : ∀ S, 0 ∈ A S
  nested : ∀ S T, S ≤ T → A S ⊆ A T
  block_bounded : BddAbove (Set.range R)
  unrestricted :
    ∀ S r, r ∈ A S → ∃ n, r ≤ R n
  simulation :
    ∀ n S, K ^ (n + 1) ≤ S →
      R n ≤ sSup (A S)

theorem unrestricted_nonempty (R : ℕ → ℝ) :
    (Set.range R).Nonempty :=
  ⟨R 0, 0, rfl⟩

theorem achievable_bounded
    {A : ℕ → Set ℝ} {R : ℕ → ℝ} {K : ℕ}
    (H : CapacityInterface A R K) (S : ℕ) :
    BddAbove (A S) := by
  refine ⟨sSup (Set.range R), ?_⟩
  intro r hr
  obtain ⟨n, hn⟩ := H.unrestricted S r hr
  exact hn.trans
    (le_csSup H.block_bounded
      (show R n ∈ Set.range R from ⟨n, rfl⟩))

theorem capacity_mono
    {A : ℕ → Set ℝ} {R : ℕ → ℝ} {K : ℕ}
    (H : CapacityInterface A R K) :
    Monotone (capacity A) := by
  intro S T hST
  unfold capacity
  apply csSup_le
  · exact ⟨0, H.zero_rate S⟩
  · intro r hr
    exact le_csSup
      (achievable_bounded H T)
      (H.nested S T hST hr)

theorem capacity_upper
    {A : ℕ → Set ℝ} {R : ℕ → ℝ} {K : ℕ}
    (H : CapacityInterface A R K) (S : ℕ) :
    capacity A S ≤ sSup (Set.range R) := by
  unfold capacity
  apply csSup_le
  · exact ⟨0, H.zero_rate S⟩
  · intro r hr
    obtain ⟨n, hn⟩ := H.unrestricted S r hr
    exact hn.trans
      (le_csSup H.block_bounded
        (show R n ∈ Set.range R from ⟨n, rfl⟩))

theorem T3_recovery
    {A : ℕ → Set ℝ} {R : ℕ → ℝ} {K : ℕ}
    (H : CapacityInterface A R K) :
    Tendsto (capacity A) atTop
      (𝓝 (sSup (Set.range R))) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have hex : ∃ n, b < R n := by
      by_contra! h
      have hsup : sSup (Set.range R) ≤ b := by
        apply csSup_le (unrestricted_nonempty R)
        rintro r ⟨n, rfl⟩
        exact h n
      exact (not_lt_of_ge hsup) hb
    obtain ⟨n, hn⟩ := hex
    filter_upwards [eventually_ge_atTop (K ^ (n + 1))]
      with S hS
    exact lt_of_lt_of_le hn (H.simulation n S hS)
  · intro b hb
    exact Filter.Eventually.of_forall
      (fun S => lt_of_le_of_lt (capacity_upper H S) hb)

/- ============================================================
   16. Sharpness frontier
   ============================================================ -/

theorem power_separation
    {k d : ℕ} (hdk : d < k)
    {p C : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hC : 0 ≤ C)
    (hsmall : 2 * C * p < 1) :
    C * p ^ k < p ^ d / 2 := by
  have hpow : p ^ k ≤ p ^ (d + 1) :=
    power_budget hp.le hp1 (by omega)
  have hmul :=
    mul_le_mul_of_nonneg_left hpow hC
  have hpos := pow_pos hp d
  have hstrict :=
    mul_lt_mul_of_pos_right hsmall hpos
  rw [pow_succ] at hmul
  nlinarith

structure SharpnessWitness (S k : ℕ) where
  C : ℝ
  C_nonneg : 0 ≤ C
  err : ℝ → ℝ
  small_noise :
    ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
      err p ≤ C * p ^ k

theorem sharpness_excludes_smaller
    {S k d : ℕ}
    (H : SharpnessWitness S k)
    (hdk : d < k) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 2 ∧
      H.err p < p ^ d / 2 := by
  let p : ℝ := 1 / (4 * (H.C + 1))
  have hd : 0 < 4 * (H.C + 1) := by
    linarith [H.C_nonneg]
  have hp : 0 < p := by
    unfold p
    exact one_div_pos.mpr hd
  have hp2 : p ≤ 1 / 2 := by
    unfold p
    apply (div_le_div_iff₀ hd
      (show (0 : ℝ) < 2 by norm_num)).2
    linarith [H.C_nonneg]
  have hs : 2 * H.C * p < 1 := by
    unfold p
    rw [← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ hd).2
    linarith [H.C_nonneg]
  refine ⟨p, hp, hp2, ?_⟩
  exact lt_of_le_of_lt (H.small_noise p hp hp2)
    (power_separation hdk hp
      (by linarith) H.C_nonneg hs)

theorem fourteen_exponents :
    (14 : ℕ) - 1 < 16 ∧ (14 : ℕ) < 16 ∧
      Phi 14 = 91 := by
  decide

theorem fourteen_conditional
    (H : SharpnessWitness 14 16) :
    (∃ p : ℝ, 0 < p ∧ p ≤ 1 / 2 ∧
      H.err p < p ^ 13 / 2) ∧
    (∃ p : ℝ, 0 < p ∧ p ≤ 1 / 2 ∧
      H.err p < p ^ 14 / 2) := by
  constructor
  · exact sharpness_excludes_smaller H (by norm_num)
  · exact sharpness_excludes_smaller H (by norm_num)

end ShannonDmcDecoder.Core
