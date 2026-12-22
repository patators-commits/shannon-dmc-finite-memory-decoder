module

public import ShannonDmcDecoder.Defs
public import ShannonDmcDecoder.Core

@[expose] public section

namespace ShannonDmcDecoder

open Filter
open scoped Topology BigOperators Classical

/-! ### 1. Sequence Splitting & Operational DMC Word-Probability Lemmas -/

private def snocEquiv (n : ℕ) (α : Type) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := (Fin.snoc p.1 p.2 : Fin (n + 1) → α)
  invFun f := (fun i : Fin n => f i.castSucc, f (Fin.last n))
  left_inv := by
    intro ⟨f, a⟩
    apply Prod.ext
    · ext i; simp
    · simp
  right_inv := by
    intro f
    ext i
    cases i using Fin.lastCases <;> simp

private lemma snocEquiv_apply (n : ℕ) (α : Type) (y : Fin n → α) (a : α) :
    snocEquiv n α (y, a) = (Fin.snoc y a : Fin (n + 1) → α) := rfl

private lemma fsmRun_snoc {Y : Type} {S n : ℕ} (g : Fin S → Y → Fin S)
    (u : Fin S) (y : Fin n → Y) (y_last : Y) :
    fsmRun g u (Fin.snoc y y_last : Fin (n + 1) → Y) = g (fsmRun g u y) y_last := by
  dsimp [fsmRun]
  have hinit : (fun i : Fin n => (Fin.snoc y y_last : Fin (n + 1) → Y) i.castSucc) = y := by
    ext i; simp
  have hlast : (Fin.snoc y y_last : Fin (n + 1) → Y) (Fin.last n) = y_last := by
    simp
  rw [hinit, hlast]

private lemma dmcWordProb_nonneg {X Y : Type} [Fintype Y] (W : DMC X Y) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ dmcWordProb W x y :=
  Finset.prod_nonneg (fun t _ => W.nonneg (x t) (y t))

private lemma dmcWordProb_snoc {X Y : Type} [Fintype Y] (W : DMC X Y) {n : ℕ}
    (x : Fin (n + 1) → X) (y : Fin n → Y) (y_last : Y) :
    dmcWordProb W x (Fin.snoc y y_last : Fin (n + 1) → Y) =
      dmcWordProb W (fun i => x i.castSucc) y * W.W (x (Fin.last n)) y_last := by
  unfold dmcWordProb
  rw [Fin.prod_univ_castSucc]
  simp

private lemma dmcWordProb_sum_one {X Y : Type} [Fintype Y] (W : DMC X Y) :
    ∀ {n : ℕ} (x : Fin n → X), (∑ y : Fin n → Y, dmcWordProb W x y) = 1
  | 0, _ => by simp [dmcWordProb]
  | n + 1, x => by
      rw [← Equiv.sum_comp (snocEquiv n Y), Fintype.sum_prod_type]
      have hrow : ∀ y : Fin n → Y,
          (∑ y_last : Y, dmcWordProb W x (snocEquiv n Y (y, y_last))) =
            dmcWordProb W (fun i => x i.castSucc) y := by
        intro y
        simp_rw [snocEquiv_apply, dmcWordProb_snoc, ← Finset.mul_sum,
          W.normalized (x (Fin.last n)), mul_one]
      simp_rw [hrow]
      exact dmcWordProb_sum_one W (fun i => x i.castSucc)

private lemma dmcWordProb_le_one {X Y : Type} [Fintype Y] (W : DMC X Y) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) :
    dmcWordProb W x y ≤ 1 := by
  have hle := Finset.single_le_sum (f := fun z => dmcWordProb W x z)
    (fun z _ => dmcWordProb_nonneg W x z) (Finset.mem_univ y)
  exact hle.trans_eq (dmcWordProb_sum_one W x)

private lemma msgError_nonneg {X Y : Type} [Fintype Y] (W : DMC X Y) {n S M : ℕ}
    (c : Fin M → Fin n → X) (D : FSMDecoder Y S M) (i : Fin M) :
    0 ≤ msgError W c D i := by
  unfold msgError
  apply Finset.sum_nonneg
  intro y _
  by_cases h : D.output (fsmRun D.step D.initial y) ≠ i
  · simp [h, dmcWordProb_nonneg W (c i) y]
  · simp [h]

/-! ### 2. Theorem 1: Operational 2-State BSC Resonator Exact Error Probability -/

private lemma alpha_eq_core (p : ℝ) : alpha p = Core.alpha p := rfl
private lemma resonance_eq_core_def (S : ℕ) (a : ℝ) : resonance S a = Core.resonance S a := rfl

private lemma resetIter_eq_core (k n u : ℕ) : resetIter k n u = Core.resetIter k n u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [resetIter, Core.resetIter, resetPair, Core.resetPair, reflect, Core.reflect, ih]

private lemma twoRec_eq_core (p : ℝ) (m : ℕ) : twoRec p m = Core.twoRec p m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [twoRec, Core.twoRec, ih]

private lemma resonator_msgError_step (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u₀ : Fin 2) (m : ℕ) :
    let W := BSC p hp0 hp1
    let D := twoStateResonator u₀
    msgError W (resonatorCode (m + 1)) D 0 =
      p ^ 2 + p * (1 - p) * msgError W (resonatorCode m) D 0 ∧
    msgError W (resonatorCode (m + 1)) D 1 =
      p + p * (1 - p) * msgError W (resonatorCode m) D 1 := by
  dsimp only
  let W := BSC p hp0 hp1
  let D := twoStateResonator u₀
  have hcode_init : ∀ (i : Fin 2) (t : Fin (2 * m)),
      resonatorCode (m + 1) i t.castSucc.castSucc = resonatorCode m i t := fun _ _ => rfl
  have hcode_0_2m : resonatorCode (m + 1) 0 (Fin.last (2 * m)).castSucc = true := by
    simp [resonatorCode]
  have hcode_0_2m1 : resonatorCode (m + 1) 0 (Fin.last (2 * m + 1)) = false := by
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp [resonatorCode, hmod]
  have hcode_1_2m : resonatorCode (m + 1) 1 (Fin.last (2 * m)).castSucc = false := by
    simp [resonatorCode]
  have hcode_1_2m1 : resonatorCode (m + 1) 1 (Fin.last (2 * m + 1)) = true := by
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp [resonatorCode, hmod]
  have hpeel : ∀ (i : Fin 2),
      msgError W (resonatorCode (m + 1)) D i =
        ∑ y₀ : Fin (2 * m) → Bool,
          dmcWordProb W (resonatorCode m i) y₀ *
            (∑ y₁ : Bool, ∑ y₂ : Bool,
              if D.output (D.step (D.step (fsmRun D.step u₀ y₀) y₁) y₂) ≠ i then
                W.W (resonatorCode (m + 1) i (Fin.last (2 * m)).castSucc) y₁ *
                  W.W (resonatorCode (m + 1) i (Fin.last (2 * m + 1))) y₂
              else 0) := by
    intro i
    change (∑ y : Fin ((2 * m + 1) + 1) → Bool,
        if D.output (fsmRun D.step u₀ y) ≠ i then
          dmcWordProb W (resonatorCode (m + 1) i) y else 0) = _
    rw [← Equiv.sum_comp (snocEquiv (2 * m + 1) Bool), Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (snocEquiv (2 * m) Bool), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y₀ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y₂ _
    rw [snocEquiv_apply, snocEquiv_apply, fsmRun_snoc, fsmRun_snoc, dmcWordProb_snoc, dmcWordProb_snoc]
    have hpre : (fun t : Fin (2 * m) => resonatorCode (m + 1) i t.castSucc.castSucc) =
        resonatorCode m i := by
      ext t; exact hcode_init i t
    erw [hpre]
    by_cases hne : D.output (D.step (D.step (fsmRun D.step u₀ y₀) y₁) y₂) ≠ i
    · simp [hne, mul_assoc]
    · simp [hne]
  have hinner0 : ∀ u : Fin 2,
      (∑ y₁ : Bool, ∑ y₂ : Bool,
        if D.output (D.step (D.step u y₁) y₂) ≠ 0 then
          W.W true y₁ * W.W false y₂ else 0) =
      p ^ 2 + p * (1 - p) * (if D.output u ≠ 0 then 1 else 0) := by
    intro u
    fin_cases u <;> simp [D, twoStateResonator, reflect, W, BSC] <;> ring
  have hinner1 : ∀ u : Fin 2,
      (∑ y₁ : Bool, ∑ y₂ : Bool,
        if D.output (D.step (D.step u y₁) y₂) ≠ 1 then
          W.W false y₁ * W.W true y₂ else 0) =
      p + p * (1 - p) * (if D.output u ≠ 1 then 1 else 0) := by
    intro u
    fin_cases u <;> simp [D, twoStateResonator, reflect, W, BSC] <;> ring
  have hinit_D : D.initial = u₀ := rfl
  refine ⟨?_, ?_⟩
  · rw [hpeel 0, hcode_0_2m, hcode_0_2m1]
    simp_rw [hinner0]
    have hlin :
        (∑ y₀ : Fin (2 * m) → Bool,
          dmcWordProb W (resonatorCode m 0) y₀ *
            (p ^ 2 + p * (1 - p) * (if D.output (fsmRun D.step u₀ y₀) ≠ 0 then 1 else 0))) =
        p ^ 2 * (∑ y₀ : Fin (2 * m) → Bool, dmcWordProb W (resonatorCode m 0) y₀) +
          p * (1 - p) * msgError W (resonatorCode m) D 0 := by
      unfold msgError
      rw [hinit_D]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y₀ _
      by_cases h : D.output (fsmRun D.step u₀ y₀) ≠ 0 <;> simp [h] <;> ring
    rw [hlin, dmcWordProb_sum_one W (resonatorCode m 0), mul_one]
  · rw [hpeel 1, hcode_1_2m, hcode_1_2m1]
    simp_rw [hinner1]
    have hlin :
        (∑ y₀ : Fin (2 * m) → Bool,
          dmcWordProb W (resonatorCode m 1) y₀ *
            (p + p * (1 - p) * (if D.output (fsmRun D.step u₀ y₀) ≠ 1 then 1 else 0))) =
        p * (∑ y₀ : Fin (2 * m) → Bool, dmcWordProb W (resonatorCode m 1) y₀) +
          p * (1 - p) * msgError W (resonatorCode m) D 1 := by
      unfold msgError
      rw [hinit_D]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y₀ _
      by_cases h : D.output (fsmRun D.step u₀ y₀) ≠ 1 <;> simp [h] <;> ring
    rw [hlin, dmcWordProb_sum_one W (resonatorCode m 1), mul_one]

private lemma resonator_avgError_eq_twoClosed (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u₀ : Fin 2) :
    ∀ m : ℕ, codeAvgError (BSC p hp0 hp1) (resonatorCode m) (twoStateResonator u₀) =
      twoClosed p m
  | 0 => by
      have h0 : twoClosed p 0 = 1 / 2 := Core.two_initial p
      rw [h0]
      fin_cases u₀ <;>
        simp [codeAvgError, avgError, msgError, Fin.sum_univ_two, dmcWordProb,
          twoStateResonator, fsmRun]
  | m + 1 => by
      let W := BSC p hp0 hp1
      let D := twoStateResonator u₀
      obtain ⟨he0, he1⟩ := resonator_msgError_step p hp0 hp1 u₀ m
      have havg :
          codeAvgError W (resonatorCode (m + 1)) D =
            p * (1 + p) / 2 + p * (1 - p) * codeAvgError W (resonatorCode m) D := by
        unfold codeAvgError avgError
        rw [Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
        norm_num
        ring
      have hclosed_step :
          twoClosed p (m + 1) = p * (1 + p) / 2 + p * (1 - p) * twoClosed p m := by
        have hd := (Core.two_den_pos p).ne'
        unfold twoClosed
        rw [pow_succ]
        field_simp
        ring
      rw [havg, resonator_avgError_eq_twoClosed p hp0 hp1 u₀ m, hclosed_step]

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
  dsimp only
  let W := BSC p hp.le (le_trans hh.le (div_le_self zero_le_one one_le_two))
  have hrec_closed : ∀ m : ℕ, twoRec p m = twoClosed p m := by
    intro m
    rw [twoRec_eq_core]
    exact Core.two_rec_closed p m
  have hcode_eq : ∀ m : ℕ,
      codeAvgError W (resonatorCode m) (twoStateResonator u₀) = twoRec p m := by
    intro m
    rw [resonator_avgError_eq_twoClosed, hrec_closed]
  have htend :
      Tendsto (fun m => codeAvgError W (resonatorCode m) (twoStateResonator u₀))
        atTop (𝓝 (twoLimit p)) :=
    (Core.two_rec_tendsto hp hh).congr (fun m => by rw [← twoRec_eq_core, hcode_eq])
  have hlim_eq_res : twoLimit p = resonance 2 (alpha p) := by
    have hd1 : 2 * (1 - p * (1 - p)) ≠ 0 := by linarith [Core.two_den_pos p]
    have ha1 : 1 < alpha p := by rw [alpha_eq_core]; exact Core.alpha_gt_one hp hh
    have ha3 : 1 < (alpha p) ^ 3 := one_lt_pow₀ ha1 (by decide)
    have hd2 : 2 * ((alpha p) ^ 3 - 1) ≠ 0 := by linarith
    have hpne : p ≠ 0 := hp.ne'
    change p * (1 + p) / (2 * (1 - p * (1 - p))) =
      ((alpha p) ^ 1 * (alpha p + 1) - 2) / (2 * ((alpha p) ^ 3 - 1))
    rw [div_eq_div_iff hd1 hd2]
    unfold alpha
    field_simp
    ring
  have hres2_lt : resonance 2 (alpha p) < 1 / (alpha p + 1) := by
    have hcore := Core.resonance_bsc_strict (by decide : 2 ≤ 2) hp hh
    simpa [resonance_eq_core_def, alpha_eq_core] using hcore
  have halpha_inv : 1 / (alpha p + 1) = p := by
    have hpne : p ≠ 0 := hp.ne'
    unfold alpha
    field_simp
    ring
  have hrec_dec : ∀ k : ℕ, twoRec p (k + 1) < twoRec p k := by
    intro k
    change twoRec p k - (1 - 2 * p) * (p * (1 - p)) ^ k / 2 < twoRec p k
    have h1 : 0 < 1 - 2 * p := by linarith
    have h2 : 0 < (p * (1 - p)) ^ k := pow_pos (mul_pos hp (by linarith)) k
    linarith [mul_pos h1 h2]
  have hlt_p : ∀ m : ℕ, 2 ≤ m → codeAvgError W (resonatorCode m) (twoStateResonator u₀) < p := by
    intro m hm
    rw [hcode_eq]
    have hp1_eq : twoRec p 1 = p := by
      rw [twoRec_eq_core]
      exact Core.two_rec_first p
    suffices hlt1 : twoRec p m < twoRec p 1 by linarith [hp1_eq]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => exact hrec_dec 1
    | succ d ih =>
        have hidx : 2 + (d + 1) = (2 + d) + 1 := by omega
        rw [hidx]
        exact (hrec_dec (2 + d)).trans ih
  refine ⟨fun m x => dmcWordProb_sum_one W x,
    fun m => ⟨hcode_eq m, hrec_closed m, ?_⟩,
    htend, hlim_eq_res, hres2_lt, halpha_inv, hlt_p,
    fun S hS => by
      rw [resonance_eq_core_def, alpha_eq_core]
      exact Core.resonance_bsc_strict hS hp hh,
    fun k u hu => by rw [resetIter_eq_core]; exact Core.synchronizing_word hu⟩
  rw [hcode_eq, twoRec_eq_core]
  exact Core.two_strict_above_limit hp hh m

/-! ### 3. Theorem 2: Coalescence Error Floor `p^{C(S, 2)} / 2` & Zero-Rate Converse -/

private lemma walk_iff_core {U Y : Type} (g : U → Y → U) (n : ℕ) (u v : U) :
    Walk g n u v ↔ Core.Walk g n u v := by
  induction n generalizing u with
  | zero => exact Iff.rfl
  | succ n ih =>
      constructor
      · rintro ⟨y, hy⟩; exact ⟨y, (ih (g u y)).mp hy⟩
      · rintro ⟨y, hy⟩; exact ⟨y, (ih (g u y)).mpr hy⟩

private lemma fsmRun_cons {Y : Type} {S : ℕ} (g : Fin S → Y → Fin S) :
    ∀ {n : ℕ} (u : Fin S) (y₀ : Y) (y' : Fin n → Y),
      fsmRun g u (Fin.cons y₀ y' : Fin (n + 1) → Y) = fsmRun g (g u y₀) y'
  | 0, u, y₀, _ => rfl
  | n + 1, u, y₀, y' => by
      change g (fsmRun g u (fun i : Fin (n + 1) => (Fin.cons y₀ y' : Fin (n + 2) → Y) i.castSucc))
          ((Fin.cons y₀ y' : Fin (n + 2) → Y) (Fin.last (n + 1))) =
        g (fsmRun g (g u y₀) (fun i : Fin n => y' i.castSucc)) (y' (Fin.last n))
      have hinit : (fun i : Fin (n + 1) => (Fin.cons y₀ y' : Fin (n + 2) → Y) i.castSucc) =
          (Fin.cons y₀ (fun i : Fin n => y' i.castSucc) : Fin (n + 1) → Y) := by
        ext i
        cases i using Fin.cases <;> rfl
      have hlast : (Fin.cons y₀ y' : Fin (n + 2) → Y) (Fin.last (n + 1)) = y' (Fin.last n) := rfl
      rw [hinit, hlast, fsmRun_cons g u y₀ (fun i : Fin n => y' i.castSucc)]

private lemma walk_iff_fsmRun {Y : Type} {S : ℕ} (g : Fin S → Y → Fin S) :
    ∀ (n : ℕ) (u v : Fin S), Core.Walk g n u v ↔ ∃ y : Fin n → Y, fsmRun g u y = v
  | 0, u, v =>
      ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | n + 1, u, v => by
      constructor
      · rintro ⟨y₀, hw⟩
        obtain ⟨y', hy'⟩ := (walk_iff_fsmRun g n (g u y₀) v).mp hw
        exact ⟨(Fin.cons y₀ y' : Fin (n + 1) → Y), (fsmRun_cons g u y₀ y').trans hy'⟩
      · rintro ⟨y, hy⟩
        refine ⟨y 0, (walk_iff_fsmRun g n (g u (y 0)) v).mpr ⟨fun i => y i.succ, ?_⟩⟩
        have hcons : (Fin.cons (y 0) (fun i : Fin n => y i.succ) : Fin (n + 1) → Y) = y := by
          ext i
          cases i using Fin.cases <;> rfl
        rw [← fsmRun_cons g u (y 0) (fun i => y i.succ), hcons]
        exact hy

private def splitEquiv (k : ℕ) : ∀ (B : ℕ) (α : Type), (Fin k → α) × (Fin B → α) ≃ (Fin (k + B) → α)
  | 0, α =>
      { toFun := fun p => p.1
        invFun := fun f => (f, Fin.elim0)
        left_inv := by
          intro ⟨_, g⟩
          apply Prod.ext
          · rfl
          · ext i; exact Fin.elim0 i
        right_inv := fun _ => rfl }
  | B + 1, α =>
      ((Equiv.prodCongr (Equiv.refl (Fin k → α)) (snocEquiv B α).symm).trans
        (Equiv.prodAssoc (Fin k → α) (Fin B → α) α).symm).trans
        ((Equiv.prodCongr (splitEquiv k B α) (Equiv.refl α)).trans (snocEquiv (k + B) α))

private lemma splitEquiv_zero (k : ℕ) (α : Type) (y_pre : Fin k → α) (y_suf : Fin 0 → α) :
    splitEquiv k 0 α (y_pre, y_suf) = y_pre := rfl

private lemma splitEquiv_succ (k B : ℕ) (α : Type) (y_pre : Fin k → α) (y_suf : Fin (B + 1) → α) :
    splitEquiv k (B + 1) α (y_pre, y_suf) =
      (Fin.snoc (splitEquiv k B α (y_pre, fun i : Fin B => y_suf i.castSucc))
        (y_suf (Fin.last B)) : Fin (k + B + 1) → α) := rfl

private def preWord {α : Type} (k : ℕ) : ∀ {B : ℕ}, (Fin (k + B) → α) → (Fin k → α)
  | 0, f => f
  | _ + 1, f => preWord k (fun i => f i.castSucc)

private def sufWord {α : Type} (k : ℕ) : ∀ {B : ℕ}, (Fin (k + B) → α) → (Fin B → α)
  | 0, _ => Fin.elim0
  | B + 1, f =>
      (Fin.snoc (sufWord k (B := B) (fun i => f i.castSucc))
        (f (Fin.last (k + B))) : Fin (B + 1) → α)

private lemma fsmRun_split {Y : Type} {S : ℕ} (g : Fin S → Y → Fin S) (k : ℕ) :
    ∀ (B : ℕ) (u : Fin S) (y_pre : Fin k → Y) (y_suf : Fin B → Y),
      fsmRun g u (splitEquiv k B Y (y_pre, y_suf)) = fsmRun g (fsmRun g u y_pre) y_suf
  | 0, _, _, _ => rfl
  | B + 1, u, y_pre, y_suf => by
      rw [splitEquiv_succ, fsmRun_snoc, fsmRun_split g k B u y_pre (fun i : Fin B => y_suf i.castSucc)]
      rfl

private lemma dmcWordProb_split {X Y : Type} [Fintype Y] (W : DMC X Y) (k : ℕ) :
    ∀ (B : ℕ) (x : Fin (k + B) → X) (y_pre : Fin k → Y) (y_suf : Fin B → Y),
      dmcWordProb W x (splitEquiv k B Y (y_pre, y_suf)) =
        dmcWordProb W (preWord k x) y_pre * dmcWordProb W (sufWord k x) y_suf
  | 0, x, y_pre, y_suf => by
      rw [splitEquiv_zero]
      dsimp [preWord, sufWord, dmcWordProb]
      simp
  | B + 1, x, y_pre, y_suf => by
      rw [splitEquiv_succ, dmcWordProb_snoc]
      erw [dmcWordProb_split W k B (fun i => x i.castSucc) y_pre (fun i : Fin B => y_suf i.castSucc)]
      dsimp [preWord, sufWord]
      have hy : y_suf = (Fin.snoc (fun i : Fin B => y_suf i.castSucc) (y_suf (Fin.last B)) : Fin (B + 1) → Y) := by
        ext i; cases i using Fin.lastCases <;> simp
      conv_rhs => rw [hy]
      rw [dmcWordProb_snoc]
      have hx_init : (fun i : Fin B =>
          (Fin.snoc (sufWord k (B := B) (fun j => x j.castSucc)) (x (Fin.last (k + B))) : Fin (B + 1) → X) i.castSucc) =
          sufWord k (B := B) (fun j => x j.castSucc) := by
        ext i; simp
      have hx_last :
          (Fin.snoc (sufWord k (B := B) (fun j => x j.castSucc)) (x (Fin.last (k + B))) : Fin (B + 1) → X) (Fin.last B) =
          x (Fin.last (k + B)) := by
        simp
      rw [hx_init, hx_last, mul_assoc]

private lemma dmcWordProb_lower {X Y : Type} [Fintype Y] (W : DMC X Y) {p : ℝ}
    (hpos : Positive W p) :
    ∀ {n : ℕ} (x : Fin n → X) (y : Fin n → Y), p ^ n ≤ dmcWordProb W x y
  | 0, _, _ => by simp [dmcWordProb]
  | n + 1, x, y => by
      have hy : y = (Fin.snoc (fun i : Fin n => y i.castSucc) (y (Fin.last n)) : Fin (n + 1) → Y) := by
        ext i; cases i using Fin.lastCases <;> simp
      rw [hy, dmcWordProb_snoc, pow_succ]
      exact mul_le_mul
        (dmcWordProb_lower W hpos (fun i => x i.castSucc) (fun i => y i.castSucc))
        (hpos.2 (x (Fin.last n)) (y (Fin.last n)))
        hpos.1.le
        (dmcWordProb_nonneg W (fun i => x i.castSucc) (fun i => y i.castSucc))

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
  refine ⟨?_, ?_⟩
  · intro U Y _ g x hreach
    have hr : ∃ k, Core.Meet g k x := by
      obtain ⟨k, v, h1, h2⟩ := hreach
      exact ⟨k, v, (walk_iff_core g k x.1 v).mp h1, (walk_iff_core g k x.2 v).mp h2⟩
    obtain ⟨k, hk, v, h1, h2⟩ := Core.meeting_bound g x hr
    exact ⟨k, hk, v, (walk_iff_core g k x.1 v).mpr h1, (walk_iff_core g k x.2 v).mpr h2⟩
  · intro X Y _ W p S M n
    have hmain : ∀ (c : Fin M → Fin n → X) (D : FSMDecoder Y S M),
        0 < n → Positive W p →
        (∀ u₁ u₂ : Fin S, ∃ k, Meet D.step k (u₁, u₂)) →
        2 ≤ M → errorFloor S p ≤ codeAvgError W c D := by
      let B := Nat.choose S 2
      rcases le_or_gt n B with hnB | hBn
      · intro c D hn hpos _ hM
        have x₀ : X := c ⟨0, by omega⟩ ⟨0, hn⟩
        have hYne : Nonempty Y := by
          by_contra hem
          rw [not_nonempty_iff] at hem
          have hz : (∑ y : Y, W.W x₀ y) = 0 := by simp
          linarith [W.normalized x₀]
        let y₀ : Y := Classical.choice hYne
        have hp1 : p ≤ 1 := by
          have hle := Finset.single_le_sum (f := fun z => W.W x₀ z)
            (fun z _ => W.nonneg x₀ z) (Finset.mem_univ y₀)
          exact (hpos.2 x₀ y₀).trans (hle.trans_eq (W.normalized x₀))
        apply Core.pair_average hM (msgError W c D) (c := p ^ B)
        intro i j hij
        let y_const : Fin n → Y := fun _ => y₀
        have hpow_le : p ^ B ≤ p ^ n := Core.power_budget hpos.1.le hp1 hnB
        by_cases hout : D.output (fsmRun D.step D.initial y_const) ≠ i
        · have hsingle : dmcWordProb W (c i) y_const ≤ msgError W c D i := by
            unfold msgError
            have h := Finset.single_le_sum
              (f := fun y => if D.output (fsmRun D.step D.initial y) ≠ i then
                dmcWordProb W (c i) y else 0)
              (fun y _ => by
                by_cases h' : D.output (fsmRun D.step D.initial y) ≠ i
                · simp [h', dmcWordProb_nonneg W (c i) y]
                · simp [h'])
              (Finset.mem_univ y_const)
            simpa [hout] using h
          have hj_nn := msgError_nonneg W c D j
          have hlow := dmcWordProb_lower W hpos (c i) y_const
          linarith
        · push Not at hout
          have hout_j : D.output (fsmRun D.step D.initial y_const) ≠ j := by
            rw [hout]; exact hij
          have hsingle : dmcWordProb W (c j) y_const ≤ msgError W c D j := by
            unfold msgError
            have h := Finset.single_le_sum
              (f := fun y => if D.output (fsmRun D.step D.initial y) ≠ j then
                dmcWordProb W (c j) y else 0)
              (fun y _ => by
                by_cases h' : D.output (fsmRun D.step D.initial y) ≠ j
                · simp [h', dmcWordProb_nonneg W (c j) y]
                · simp [h'])
              (Finset.mem_univ y_const)
            simpa [hout_j] using h
          have hi_nn := msgError_nonneg W c D i
          have hlow := dmcWordProb_lower W hpos (c j) y_const
          linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hBn.le
        intro c D hn hpos hcoal hM
        have x₀ : X := c ⟨0, by omega⟩ ⟨0, hn⟩
        have hYne : Nonempty Y := by
          by_contra hem
          rw [not_nonempty_iff] at hem
          have hz : (∑ y : Y, W.W x₀ y) = 0 := by simp
          linarith [W.normalized x₀]
        apply Core.pair_average hM (msgError W c D) (c := p ^ B)
        intro i j hij
        let μ : Fin M → Fin S → ℝ := fun m_idx u =>
          ∑ y_pre : Fin k → Y,
            if fsmRun D.step D.initial y_pre = u then
              dmcWordProb W (preWord k (c m_idx)) y_pre else 0
        let sufErr : Fin M → Fin S → ℝ := fun m_idx u =>
          ∑ y_suf : Fin B → Y,
            if D.output (fsmRun D.step u y_suf) ≠ m_idx then
              dmcWordProb W (sufWord k (c m_idx)) y_suf else 0
        have hμ_nn : ∀ m_idx u, 0 ≤ μ m_idx u := by
          intro m_idx u
          apply Finset.sum_nonneg
          intro y_pre _
          by_cases h : fsmRun D.step D.initial y_pre = u
          · simp [h, dmcWordProb_nonneg]
          · simp [h]
        have hμ_sum : ∀ m_idx, (∑ u : Fin S, μ m_idx u) = 1 := by
          intro m_idx
          dsimp [μ]
          rw [Finset.sum_comm]
          have h1 : ∀ y_pre : Fin k → Y,
              (∑ u : Fin S, if fsmRun D.step D.initial y_pre = u then
                dmcWordProb W (preWord k (c m_idx)) y_pre else 0) =
              dmcWordProb W (preWord k (c m_idx)) y_pre := by
            intro y_pre
            simp
          simp_rw [h1]
          exact dmcWordProb_sum_one W (preWord k (c m_idx))
        have hdecomp : ∀ m_idx : Fin M,
            msgError W c D m_idx = ∑ u : Fin S, μ m_idx u * sufErr m_idx u := by
          intro m_idx
          unfold msgError
          rw [← Equiv.sum_comp (splitEquiv k B Y), Fintype.sum_prod_type]
          simp_rw [fsmRun_split, dmcWordProb_split]
          dsimp [μ, sufErr]
          simp_rw [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y_pre _
          have hcollapse :
              (∑ u : Fin S,
                (if fsmRun D.step D.initial y_pre = u then
                  dmcWordProb W (preWord k (c m_idx)) y_pre else 0) *
                (∑ y_suf : Fin B → Y,
                  if D.output (fsmRun D.step u y_suf) ≠ m_idx then
                    dmcWordProb W (sufWord k (c m_idx)) y_suf else 0)) =
              dmcWordProb W (preWord k (c m_idx)) y_pre *
                (∑ y_suf : Fin B → Y,
                  if D.output (fsmRun D.step (fsmRun D.step D.initial y_pre) y_suf) ≠ m_idx then
                    dmcWordProb W (sufWord k (c m_idx)) y_suf else 0) := by
            simp
          rw [hcollapse, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y_suf _
          by_cases h : D.output (fsmRun D.step (fsmRun D.step D.initial y_pre) y_suf) ≠ m_idx <;>
            simp [h, mul_comm]
        have hsuf_pair : ∀ u v : Fin S, p ^ B ≤ sufErr i u + sufErr j v := by
          intro u v
          have hr : ∃ t, Core.Meet D.step t (u, v) := by
            obtain ⟨t, w, h1, h2⟩ := hcoal u v
            exact ⟨t, w, (walk_iff_core D.step t u w).mp h1, (walk_iff_core D.step t v w).mp h2⟩
          obtain ⟨t, htB, hmt⟩ := Core.meeting_bound D.step (u, v) hr
          have htB' : t ≤ B := by simpa [B] using htB
          obtain ⟨w_meet, hw_u, hw_v⟩ := Core.meeting_pad D.step htB' hmt
          obtain ⟨y_u, hy_u⟩ := (walk_iff_fsmRun D.step B u w_meet).mp hw_u
          obtain ⟨y_v, hy_v⟩ := (walk_iff_fsmRun D.step B v w_meet).mp hw_v
          have hsuf_nn : ∀ m_idx s_st, 0 ≤ sufErr m_idx s_st := by
            intro m_idx s_st
            apply Finset.sum_nonneg
            intro y_suf _
            by_cases h : D.output (fsmRun D.step s_st y_suf) ≠ m_idx
            · simp [h, dmcWordProb_nonneg]
            · simp [h]
          by_cases hout : D.output w_meet ≠ i
          · have hsingle : dmcWordProb W (sufWord k (c i)) y_u ≤ sufErr i u := by
              dsimp [sufErr]
              have h := Finset.single_le_sum
                (f := fun y_suf => if D.output (fsmRun D.step u y_suf) ≠ i then
                  dmcWordProb W (sufWord k (c i)) y_suf else 0)
                (fun y_suf _ => by
                  by_cases h' : D.output (fsmRun D.step u y_suf) ≠ i
                  · simp [h', dmcWordProb_nonneg]
                  · simp [h'])
                (Finset.mem_univ y_u)
              simpa [hy_u, hout] using h
            linarith [dmcWordProb_lower W hpos (sufWord k (c i)) y_u, hsuf_nn j v]
          · push Not at hout
            have hout_j : D.output w_meet ≠ j := by rw [hout]; exact hij
            have hsingle : dmcWordProb W (sufWord k (c j)) y_v ≤ sufErr j v := by
              dsimp [sufErr]
              have h := Finset.single_le_sum
                (f := fun y_suf => if D.output (fsmRun D.step v y_suf) ≠ j then
                  dmcWordProb W (sufWord k (c j)) y_suf else 0)
                (fun y_suf _ => by
                  by_cases h' : D.output (fsmRun D.step v y_suf) ≠ j
                  · simp [h', dmcWordProb_nonneg]
                  · simp [h'])
                (Finset.mem_univ y_v)
              simpa [hy_v, hout_j] using h
            linarith [dmcWordProb_lower W hpos (sufWord k (c j)) y_v, hsuf_nn i u]
        calc
          p ^ B = (∑ u : Fin S, μ i u) * ((∑ v : Fin S, μ j v) * p ^ B) := by
            rw [hμ_sum i, hμ_sum j]; ring
          _ = ∑ u : Fin S, ∑ v : Fin S, (μ i u * μ j v) * p ^ B := by
            rw [Finset.sum_mul (s := Finset.univ) (f := fun u => μ i u)]
            apply Finset.sum_congr rfl
            intro u _
            rw [← mul_assoc, Finset.mul_sum (s := Finset.univ) (f := fun v => μ j v) (a := μ i u),
              Finset.sum_mul (s := Finset.univ) (f := fun v => μ i u * μ j v)]
          _ ≤ ∑ u : Fin S, ∑ v : Fin S, (μ i u * μ j v) * (sufErr i u + sufErr j v) := by
            apply Finset.sum_le_sum
            intro u _
            apply Finset.sum_le_sum
            intro v _
            exact mul_le_mul_of_nonneg_left (hsuf_pair u v) (mul_nonneg (hμ_nn i u) (hμ_nn j v))
          _ = (∑ u : Fin S, μ i u * sufErr i u) * (∑ v : Fin S, μ j v) +
                (∑ u : Fin S, μ i u) * (∑ v : Fin S, μ j v * sufErr j v) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_mul (s := Finset.univ) (f := fun u => μ i u * sufErr i u)]
              apply Finset.sum_congr rfl
              intro u _
              calc
                (∑ v : Fin S, μ i u * μ j v * sufErr i u)
                    = ∑ v : Fin S, (μ i u * sufErr i u) * μ j v := by
                      apply Finset.sum_congr rfl; intro v _; ring
                _ = (μ i u * sufErr i u) * ∑ v : Fin S, μ j v := by
                      rw [← Finset.mul_sum (s := Finset.univ) (f := fun v => μ j v) (a := μ i u * sufErr i u)]
            · rw [Finset.sum_mul (s := Finset.univ) (f := fun u => μ i u)]
              apply Finset.sum_congr rfl
              intro u _
              rw [Finset.mul_sum (s := Finset.univ) (f := fun v => μ j v * sufErr j v) (a := μ i u)]
              apply Finset.sum_congr rfl
              intro v _
              ring
          _ = msgError W c D i + msgError W c D j := by
            rw [hμ_sum i, hμ_sum j, mul_one, one_mul, ← hdecomp i, ← hdecomp j]
    intro c D hn hpos hcoal
    refine ⟨hmain c D hn hpos hcoal, ?_⟩
    intro ε hε hMpos herr
    have hM1 : M = 1 := by
      by_contra hne1
      have hM2 : 2 ≤ M := by omega
      have hfl := hmain c D hn hpos hcoal hM2
      linarith
    subst hM1
    exact ⟨rfl, Core.rate_one n⟩

/-! ### 4. Theorem 3: Shift-Register FSM Simulation, Rate Converse & Capacity Recovery -/

private lemma shiftRegister_eq_core {Y : Type} {n : ℕ} (u : Fin n → Y) (y : Y) :
    shiftRegister u y = Core.shiftRegister u y := rfl

private lemma fsmRun_shiftRegister_aux {Y : Type} [Fintype Y] {n : ℕ} (u₀ : Fin n → Y) (w : ℕ → Y) :
    ∀ (t : ℕ),
      fsmRun (S := Fintype.card Y ^ n)
        (fun s y => (Fintype.equivFinOfCardEq (α := Fin n → Y) (by simp))
          (shiftRegister ((Fintype.equivFinOfCardEq (α := Fin n → Y) (by simp)).symm s) y))
        ((Fintype.equivFinOfCardEq (α := Fin n → Y) (by simp)) u₀)
        (fun i : Fin t => w i.val) =
      (Fintype.equivFinOfCardEq (α := Fin n → Y) (by simp)) (Core.registerRun u₀ w t)
  | 0 => rfl
  | t + 1 => by
      dsimp [fsmRun]
      have ih := fsmRun_shiftRegister_aux u₀ w t
      rw [ih, Equiv.symm_apply_apply, shiftRegister_eq_core]
      rfl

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y _ n M W u₀ c D_blk
    unfold codeAvgError blockAvgError
    congr 1
    funext i
    unfold msgError blockMsgError
    apply Finset.sum_congr rfl
    intro y _
    by_cases hn0 : n = 0
    · subst hn0
      have hfsm0 : (shiftRegisterFSM u₀ D_blk).output
          (fsmRun (shiftRegisterFSM u₀ D_blk).step (shiftRegisterFSM u₀ D_blk).initial y) = D_blk y := by
        unfold shiftRegisterFSM
        dsimp only [fsmRun]
        rw [Equiv.symm_apply_apply]
        exact congrArg D_blk (Subsingleton.elim u₀ y)
      rw [hfsm0]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let w' : ℕ → Y := fun k => if hk : k < n then y ⟨k, hk⟩ else y ⟨0, hn_pos⟩
      have hy_eq : y = (fun j : Fin n => w' j.val) := by
        ext j
        simp [w', j.isLt]
      have hrun := fsmRun_shiftRegister_aux (Y := Y) u₀ w' n
      rw [← hy_eq] at hrun
      have hfsm : (shiftRegisterFSM u₀ D_blk).output
          (fsmRun (shiftRegisterFSM u₀ D_blk).step (shiftRegisterFSM u₀ D_blk).initial y) = D_blk y := by
        unfold shiftRegisterFSM
        dsimp only
        rw [hrun, Equiv.symm_apply_apply, Core.register_exact u₀ w', ← hy_eq]
      rw [hfsm]
  · intro X Y _ S M n W c D ε hM hn hY hε0 hε1 herr
    let P : Fin M → (Fin n → Y) → ℝ := fun i y => dmcWordProb W (c i) y
    let Dec : (Fin n → Y) → Fin M := fun y => D.output (fsmRun D.step D.initial y)
    have hP : ∀ i y, P i y ≤ 1 := fun i y => dmcWordProb_le_one W (c i) y
    have hmsg_eq : msgError W c D = (fun i => 1 - ∑ y : Fin n → Y, if Dec y = i then P i y else 0) := by
      funext i
      unfold msgError
      have h1 : (1 : ℝ) = ∑ y : Fin n → Y, P i y := (dmcWordProb_sum_one W (c i)).symm
      rw [h1, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      dsimp [P, Dec]
      by_cases h : D.output (fsmRun D.step D.initial y) = i <;> simp [h]
    unfold codeAvgError at herr
    rw [hmsg_eq] at herr
    have hmc := Core.message_count hM P Dec hP herr
    have hcard : (Fintype.card (Fin n → Y) : ℝ) = (Fintype.card Y : ℝ) ^ n := by
      simp
    rw [hcard] at hmc
    exact ⟨hmc, Core.real_rate_bound hM hn hY hε0 hε1 hmc⟩
  · intro A R K H
    let Hc : Core.CapacityInterface A R K :=
      ⟨H.zero_rate, H.nested, H.block_bounded, H.unrestricted, H.simulation⟩
    exact ⟨Core.capacity_mono Hc, Core.T3_recovery Hc⟩
  · intro S k d H hdk
    let Hc : Core.SharpnessWitness S k := ⟨H.C, H.C_nonneg, H.err, H.small_noise⟩
    exact Core.sharpness_excludes_smaller Hc hdk
  · exact ⟨Core.fourteen_exponents.2.2, Core.fourteen_exponents.1, Core.fourteen_exponents.2.1⟩

end ShannonDmcDecoder
