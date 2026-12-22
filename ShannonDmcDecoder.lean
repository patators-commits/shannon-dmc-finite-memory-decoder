module

public import ShannonDmcDecoder.Defs
public import ShannonDmcDecoder.Core

@[expose] public section

namespace ShannonDmcDecoder

open Filter
open scoped Topology BigOperators

private lemma resetIter_eq_core (k n u : ℕ) : resetIter k n u = Core.resetIter k n u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [resetIter, Core.resetIter, resetPair, Core.resetPair, reflect, Core.reflect, ih]

private lemma twoRec_eq_core (p : ℝ) (m : ℕ) : twoRec p m = Core.twoRec p m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [twoRec, Core.twoRec, ih]

private lemma walk_iff_core {U Y : Type} (g : U → Y → U) (n : ℕ) (u v : U) :
    Walk g n u v ↔ Core.Walk g n u v := by
  induction n generalizing u with
  | zero => exact Iff.rfl
  | succ n ih =>
      constructor
      · rintro ⟨y, hy⟩; exact ⟨y, (ih (g u y)).mp hy⟩
      · rintro ⟨y, hy⟩; exact ⟨y, (ih (g u y)).mpr hy⟩

private lemma registerRun_eq_core {Y : Type} {n : ℕ} (u : Fin n → Y) (w : ℕ → Y) (t : ℕ) :
    registerRun u w t = Core.registerRun u w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext i
      simp only [registerRun, Core.registerRun, shiftRegister, Core.shiftRegister, ih]

theorem resonance_bsc_and_synchronizing_word (S : ℕ) (hS : 2 ≤ S)
    (p : ℝ) (hp : 0 < p) (hh : p < 1 / 2) :
    resonance S (alpha p) < 1 / ((alpha p) ^ (S - 1) + 1) ∧
    (∀ k u : ℕ, u ≤ k → resetIter k k u = 0) := by
  refine ⟨Core.resonance_bsc_strict hS hp hh, ?_⟩
  intro k u hu
  rw [resetIter_eq_core]
  exact Core.synchronizing_word hu

theorem two_state_recurrence_closed_and_limit (p : ℝ) (hp : 0 < p) (hh : p < 1 / 2) :
    (∀ m : ℕ, twoRec p m = twoClosed p m) ∧
    Tendsto (twoRec p) atTop (𝓝 (twoLimit p)) := by
  refine ⟨fun m => by rw [twoRec_eq_core]; exact Core.two_rec_closed p m, ?_⟩
  have ht := Core.two_rec_tendsto hp hh
  exact ht.congr (fun m => (twoRec_eq_core p m).symm)

theorem unordered_pair_meeting_bound {U Y : Type} [Fintype U]
    (g : U → Y → U) (x : U × U) (hreach : ∃ n, Meet g n x) :
    ∃ n ≤ Nat.choose (Fintype.card U) 2, Meet g n x := by
  have hr : ∃ n, Core.Meet g n x := by
    obtain ⟨n, v, h1, h2⟩ := hreach
    exact ⟨n, v, (walk_iff_core g n x.1 v).mp h1, (walk_iff_core g n x.2 v).mp h2⟩
  obtain ⟨n, hn, v, h1, h2⟩ := Core.meeting_bound g x hr
  exact ⟨n, hn, v, (walk_iff_core g n x.1 v).mpr h1, (walk_iff_core g n x.2 v).mpr h2⟩

theorem shift_register_block_simulation {Y M : Type} [Fintype Y] (n : ℕ)
    (u : Fin n → Y) (w : ℕ → Y) (D : (Fin n → Y) → M) :
    D (registerRun u w n) = D (fun i => w i.val) ∧
    Fintype.card (Fin n → Y) = Fintype.card Y ^ n := by
  rw [registerRun_eq_core]
  exact ⟨Core.register_decoder_exact u w D, Core.register_card n⟩

theorem deterministic_decoding_rate_bound {Z : Type} [Fintype Z]
    (M n : ℕ) (hM : 0 < M) (hn : 0 < n) (hZ : 0 < Fintype.card Z)
    (P : Fin M → Z → ℝ) (D : Z → Fin M) (hP : ∀ i z, P i z ≤ 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (herr : avgError (fun i => 1 - ∑ z, if D z = i then P i z else 0) ≤ ε) :
    (M : ℝ) * (1 - ε) ≤ (Fintype.card Z : ℝ) ∧
    ((Fintype.card Z : ℝ) ≤ (Fintype.card Z : ℝ) ^ n →
      (M : ℝ) * (1 - ε) ≤ ((Fintype.card Z : ℝ)) ^ n →
      rate M n ≤ (Real.log (Fintype.card Z : ℝ) - Real.log (1 - ε)) / Real.log 2) := by
  have hmc := Core.message_count hM P D hP herr
  exact ⟨hmc, fun _ hpow => Core.real_rate_bound hM hn hZ hε0 hε1 hpow⟩

end ShannonDmcDecoder
