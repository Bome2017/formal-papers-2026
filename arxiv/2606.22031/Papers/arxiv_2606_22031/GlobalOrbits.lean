module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.ReflectedOrbits

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Brake Orbits, Limit Sets, and the Regular-Value Dichotomy

Section 3.3 of `Piero-Renan_2026_.tex`: periodic brake-orbit
continuation, unified properties of `entireConnectingOrbit`, α- and ω-limit
set inclusions, regular-value dichotomy, and an active periodic brake-orbit witness.

## Main declarations

* `Papers.arxiv_2606_22031.IsCConnection.brake_properties`.
* `Papers.arxiv_2606_22031.IsCConnection.entireConnectingOrbit_properties`,
  `Papers.arxiv_2606_22031.IsCConnection.alphaLimitSet_properties`,
  `Papers.arxiv_2606_22031.IsCConnection.omegaLimitSet_properties`,
  `Papers.arxiv_2606_22031.IsCConnection.limitSet_subset_critical_level`.
* `Papers.arxiv_2606_22031.IsCConnection.isBrake_of_regularValue`,
  `Papers.arxiv_2606_22031.exists_entire_brakeOrbit_of_regularValue`.
* `Papers.arxiv_2606_22031.quartic_regular_level_brakeOrbit_witness`.

## Source correspondence

* `\label{p:brake}`, `\label{R:cregular}`: Section 3.3.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Section 3.3c: Periodic brake-orbit continuation -/

section BrakeOrbits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

omit [ProperSpace E] in
private lemma contDiffAt_add_zsmul {f : ℝ → E} {T : ℝ} (hper : Function.Periodic f T)
    {t₀ : ℝ} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f t₀) (k : ℤ) :
    ContDiffAt ℝ n f (t₀ + (k : ℝ) * T) := by
  have hsub : (f ∘ fun x : ℝ ↦ id x - (k : ℝ) * T) = f := funext fun x ↦ by
    simpa [zsmul_eq_mul, sub_eq_add_neg] using hper.int_mul (-k) x
  rw [show t₀ = (t₀ + (k : ℝ) * T) - (k : ℝ) * T by ring] at h
  have hcomp := h.comp (t₀ + (k : ℝ) * T) (contDiffAt_id.sub contDiffAt_const)
  rwa [hsub] at hcomp

omit [ProperSpace E] in
private lemma deriv_add_zsmul {f : ℝ → E} {T : ℝ} (hper : Function.Periodic f T)
    (t : ℝ) (k : ℤ) : deriv f (t + (k : ℝ) * T) = deriv f t := by
  have hfun : (fun s ↦ f (s + (k : ℝ) * T)) = f := funext fun s ↦ by
    simpa [zsmul_eq_mul, add_comm] using hper.int_mul k s
  rw [← deriv_comp_add_const f ((k : ℝ) * T) t, hfun]

private lemma brakeOrbit_shift_step {ϕ : ℝ → ℝ} {V : E → ℝ} {q_c r : ℝ → E} {T lo hi : ℝ}
    (hper : Function.Periodic q_c T)
    (hp_cont : Continuous (fun t ↦ momentumField ϕ (deriv q_c t)))
    (hg_cont : Continuous (fun t ↦ gradient V (q_c t)))
    (hr_eq : ∀ s ∈ Ioo lo hi, q_c s = r s)
    (hcd2_r : ContDiffOn ℝ 2 r (Ioo lo hi))
    (hEL_r : ∀ s ∈ Ioo lo hi,
      HasDerivAt (fun u ↦ momentumField ϕ (deriv r u)) (gradient V (r s)) s)
    (j : ℤ) :
    ContDiffOn ℝ 2 q_c (Ioo (lo + (j : ℝ) * T) (hi + (j : ℝ) * T)) ∧
      (∀ t ∈ Ioo (lo + (j : ℝ) * T) (hi + (j : ℝ) * T),
        HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t) ∧
      IsWeakEulerLagrangeOn ϕ V
        ⟨Ioo (lo + (j : ℝ) * T) (hi + (j : ℝ) * T), isOpen_Ioo⟩ q_c (deriv q_c) := by
  have hcd2_k : ContDiffOn ℝ 2 q_c (Ioo (lo + (j : ℝ) * T) (hi + (j : ℝ) * T)) := fun t ht ↦ by
    have ht₀ : t - (j : ℝ) * T ∈ Ioo lo hi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq_cd2 : ContDiffAt ℝ 2 q_c (t - (j : ℝ) * T) :=
      (hcd2_r.contDiffAt (isOpen_Ioo.mem_nhds ht₀)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₀) hr_eq)
    simpa [sub_add_cancel] using (contDiffAt_add_zsmul hper hq_cd2 j).contDiffWithinAt
  have hEL_k : ∀ t ∈ Ioo (lo + (j : ℝ) * T) (hi + (j : ℝ) * T),
      HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t := by
    intro t ht
    let t₀ := t - (j : ℝ) * T
    have ht₀ : t₀ ∈ Ioo lo hi := ⟨by dsimp [t₀]; linarith [ht.1], by dsimp [t₀]; linarith [ht.2]⟩
    have hev_r : (fun s ↦ momentumField ϕ (deriv q_c s)) =ᶠ[𝓝 t₀]
        fun s ↦ momentumField ϕ (deriv r s) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₀) fun s hs ↦ by
        have hev_q : q_c =ᶠ[𝓝 s] r := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) hr_eq
        dsimp only; rw [hev_q.deriv_eq]
    have hd_t₀ := ((hEL_r t₀ ht₀).congr_deriv
      (congrArg (gradient V) (hr_eq t₀ ht₀).symm)).congr_of_eventuallyEq hev_r
    have hev_t : (fun s ↦ momentumField ϕ (deriv q_c s)) =ᶠ[𝓝 t]
        (fun s ↦ momentumField ϕ (deriv q_c s)) ∘ (fun x : ℝ ↦ id x - (j : ℝ) * T) :=
      Eventually.of_forall fun s ↦ by
        dsimp [Function.comp_def]
        have hd := deriv_add_zsmul hper (s - (j : ℝ) * T) j
        rw [sub_add_cancel] at hd
        exact congrArg (momentumField ϕ) hd
    have hgrad : q_c t₀ = q_c t := by
      have hp := hper.int_mul j t₀
      dsimp [t₀] at hp ⊢
      rw [sub_add_cancel] at hp
      exact hp.symm
    rw [hgrad, show t₀ = t - (j : ℝ) * T from rfl] at hd_t₀
    exact ((hd_t₀.scomp t ((hasDerivAt_id t).sub_const ((j : ℝ) * T))).congr_deriv
      (by simp)).congr_of_eventuallyEq hev_t
  exact ⟨hcd2_k, hEL_k, IsWeakEulerLagrangeOn.of_classical hp_cont.continuousOn
    hg_cont.continuousOn hEL_k⟩

private lemma brakeOrbit_halfPeriod_step {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {a b : ℝ} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus (a : EReal) (b : EReal) q)
    (hcd1 : ContDiff ℝ 1 (brakeOrbit a b q)) (k : ℤ) :
    let q_c := brakeOrbit a b q
    let cut : ℤ → ℝ := fun n ↦ a + (n : ℝ) * (b - a)
    ContDiffOn ℝ 2 q_c (Ioo (cut k) (cut (k + 1))) ∧
      (∀ t ∈ Ioo (cut k) (cut (k + 1)),
        HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t) ∧
      IsWeakEulerLagrangeOn ϕ V ⟨Ioo (cut k) (cut (k + 1)), isOpen_Ioo⟩ q_c (deriv q_c) := by
  intro q_c cut
  have hab : a < b := EReal.coe_lt_coe_iff.1 hc.lt
  have hper : Function.Periodic q_c (2 * (b - a)) := brakeOrbit_periodic a b q
  have hp_cont : Continuous (fun t ↦ momentumField ϕ (deriv q_c t)) :=
    hϕ.continuous_momentumField.comp (hcd1.continuous_deriv le_rfl)
  have hg_cont : Continuous (fun t ↦ gradient V (q_c t)) :=
    (continuous_gradient_of_contDiff hV).comp hcd1.continuous
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hc1 : cut (j + j) = a + (j : ℝ) * (2 * (b - a)) := by dsimp [cut]; push_cast; ring
    have hc2 : cut (j + j + 1) = b + (j : ℝ) * (2 * (b - a)) := by dsimp [cut]; push_cast; ring
    rw [hc1, hc2]
    have hIoo : Ioo a b = openInterval (a : EReal) (b : EReal) := (openInterval_coe_coe a b).symm
    exact brakeOrbit_shift_step hper hp_cont hg_cont
      (fun s hs ↦ brakeOrbit_eq_on_Icc hab q (Ioo_subset_Icc_self hs))
      (hIoo ▸ hc.contDiffOn_two) (fun s hs ↦ hc.hasDerivAt_momentumField s (hIoo ▸ hs)) j
  · have hc1 : cut (2 * j + 1) = b + (j : ℝ) * (2 * (b - a)) := by dsimp [cut]; push_cast; ring
    have hc2 : cut (2 * j + 1 + 1) = 2 * b - a + (j : ℝ) * (2 * (b - a)) := by
      dsimp [cut]; push_cast; ring
    rw [hc1, hc2]
    obtain ⟨hcd2_R, hEL_diff_R, _⟩ := hc.reflectRight_properties hϕ hV hsep
    have hsub : Ioo b (2 * b - a) ⊆ openInterval (a : EReal) (reflectRightUpper (a : EReal) b) \
        {b} := by
      intro s hs
      have hI_R : openInterval (a : EReal) (reflectRightUpper (a : EReal) b) =
          Ioo a (2 * b - a) := by
        rw [reflectRightUpper_coe, openInterval_coe_coe]
      rw [hI_R]
      exact ⟨⟨hab.trans hs.1, hs.2⟩, hs.1.ne'⟩
    exact brakeOrbit_shift_step hper hp_cont hg_cont
      (fun s hs ↦ brakeOrbit_eq_reflectRight_on_Icc hab q ⟨hab.le.trans hs.1.le, hs.2.le⟩)
      (hcd2_R.mono hsub) (fun s hs ↦ hEL_diff_R s (hsub hs)) j

/-- Brake-type periodic properties when both contact times `α = (a : EReal)` and `ω = (b : EReal)`
are finite. -/
theorem IsCConnection.brake_properties {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {a b : ℝ} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus (a : EReal) (b : EReal) q) :
    let q_c := brakeOrbit a b q
    let T := 2 * (b - a)
    a < b ∧
      Function.Periodic q_c T ∧
      ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      ContDiffOn ℝ 2 q_c {t : ℝ | ∀ k : ℤ, t ≠ a + (k : ℝ) * (b - a)} ∧
      (∀ t, (∀ k : ℤ, t ≠ a + (k : ℝ) * (b - a)) →
        HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t) ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      (∀ t ∈ Icc a b, q_c t = q t) ∧
      (V (q_c a) = c ∧ V (q_c b) = c ∧ ∀ t ∈ Ioo a b, c < V (q_c t)) ∧
      (q_c a ∈ VcMinus ∧ q_c b ∈ VcPlus ∧ deriv q_c a = 0 ∧ deriv q_c b = 0) ∧
      ((∀ t : ℝ, q_c (a - t) = q_c (a + t)) ∧ (∀ t : ℝ, q_c (b - t) = q_c (b + t))) := by
  intro q_c T
  have hab : a < b := EReal.coe_lt_coe_iff.1 hc.lt
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hper : Function.Periodic q_c T := brakeOrbit_periodic a b q
  obtain ⟨_, _, hcd1_L, hda_L, hqa_mem, hVqa, _, _, _, _, _, _, hen_L⟩ :=
    hc.reflectLeft_properties hϕ hV hsep
  obtain ⟨_, _, hcd1_R, hdb_R, hqb_mem, hVqb, _, _, _, _, _, _, hen_R⟩ :=
    hc.reflectRight_properties hϕ hV hsep
  have hI_L : openInterval (reflectLeftLower a (b : EReal)) (b : EReal) = Ioo (2 * a - b) b := by
    rw [reflectLeftLower_coe, openInterval_coe_coe]
  have hI_R : openInterval (a : EReal) (reflectRightUpper (a : EReal) b) = Ioo a (2 * b - a) := by
    rw [reflectRightUpper_coe, openInterval_coe_coe]
  rw [hI_L] at hcd1_L hen_L
  rw [hI_R] at hcd1_R hen_R
  have hq_cd1_UL : ContDiffOn ℝ 1 q_c (Ioo (2 * a - b) b) :=
    hcd1_L.congr fun t ht ↦ brakeOrbit_eq_reflectLeft_on_Ioo hab q ht
  have hq_cd1_UR : ContDiffOn ℝ 1 q_c (Ioo a (2 * b - a)) :=
    hcd1_R.congr fun t ht ↦ brakeOrbit_eq_reflectRight_on_Icc hab q (Ioo_subset_Icc_self ht)
  have hcd1 : ContDiff ℝ 1 q_c := by
    rw [contDiff_iff_contDiffAt]; intro t
    let k : ℤ := ⌊(t - a) / T⌋
    let t₀ : ℝ := t - (k : ℝ) * T
    have ht₀_lo : a ≤ t₀ := by
      dsimp [t₀, k]; linarith [(le_div_iff₀ hT_pos).1 (Int.floor_le ((t - a) / T))]
    have ht₀_hi : t₀ < 2 * b - a := by
      dsimp [t₀, k]
      have h1 := (div_lt_iff₀ hT_pos).1 (Int.lt_floor_add_one ((t - a) / T))
      dsimp [T] at h1 ⊢; linarith
    rw [show t = t₀ + (k : ℝ) * T by dsimp [t₀]; ring]
    rcases eq_or_lt_of_le ht₀_lo with hta | ht₀_gt
    · rw [← hta]
      exact contDiffAt_add_zsmul hper
        (hq_cd1_UL.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hab⟩)) k
    · exact contDiffAt_add_zsmul hper
        (hq_cd1_UR.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht₀_gt, ht₀_hi⟩)) k
  let cut : ℤ → ℝ := fun k ↦ a + (k : ℝ) * (b - a)
  have hEL_glue : ∀ (m : ℕ) (k : ℤ),
      IsWeakEulerLagrangeOn ϕ V ⟨Ioo (cut k) (cut (k + (m : ℤ) + 1)), isOpen_Ioo⟩
        q_c (deriv q_c) := fun m ↦ by
    induction m with
    | zero =>
      intro k
      dsimp only [q_c, cut]
      rw [Nat.cast_zero, add_zero]
      exact (brakeOrbit_halfPeriod_step hϕ hV hsep hc hcd1 k).2.2
    | succ m ih =>
      intro k
      have h1 : cut k < cut (k + (m : ℤ) + 1) := by
        dsimp [cut]; push_cast; nlinarith [show (0 : ℝ) < b - a by linarith, m.cast_nonneg (α := ℝ)]
      have h2 : cut (k + (m : ℤ) + 1) < cut (k + ((m + 1 : ℕ) : ℤ) + 1) := by
        dsimp [cut]; push_cast; linarith
      have hid : k + (m : ℤ) + 1 + 1 = k + ((m + 1 : ℕ) : ℤ) + 1 := by omega
      have hR' : IsWeakEulerLagrangeOn ϕ V
          ⟨Ioo (cut (k + (m : ℤ) + 1)) (cut (k + ((m + 1 : ℕ) : ℤ) + 1)), isOpen_Ioo⟩
          q_c (deriv q_c) := by
        rw [← hid]
        exact (brakeOrbit_halfPeriod_step hϕ hV hsep hc hcd1 (k + (m : ℤ) + 1)).2.2
      exact isWeakEulerLagrangeOn_glue_Ioo h1 h2
        ((hϕ.continuous_momentumField.comp (hcd1.continuous_deriv le_rfl)).continuousOn)
        (((continuous_gradient_of_contDiff hV).comp hcd1.continuous).continuousOn) (ih k) hR'
  have hEL_top : IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) := by
    let U : ℕ → Opens ℝ := fun m ↦ ⟨Ioo (cut (-(m + 1 : ℤ))) (cut ((m + 1 : ℤ))), isOpen_Ioo⟩
    have hU_sup : (⨆ m, U m) = ⊤ := by
      apply SetLike.coe_injective; rw [Opens.coe_iSup, Opens.coe_top, eq_univ_iff_forall]
      intro t; obtain ⟨m, hm⟩ := exists_nat_gt (|t - a| / (b - a))
      have hba : 0 < b - a := by linarith
      have habs := abs_lt.1 ((div_lt_iff₀ hba).1 (hm.trans (lt_add_one _)))
      refine mem_iUnion.2 ⟨m, ?_, ?_⟩ <;> dsimp [U, cut] <;> push_cast <;> linarith
    rw [← hU_sup]
    refine (TauCeti.hasWeakLineDerivOn_iSup_iff U).2 fun m ↦ ?_
    have heq : (-(m + 1 : ℤ)) + ((2 * m + 1 : ℕ) : ℤ) + 1 = (m + 1 : ℤ) := by omega
    dsimp only [U]
    have hU_eq : (⟨Ioo (cut (-(m + 1 : ℤ))) (cut (-(m + 1 : ℤ) + ((2 * m + 1 : ℕ) : ℤ) + 1)),
          isOpen_Ioo⟩ : Opens ℝ) =
        ⟨Ioo (cut (-(m + 1 : ℤ))) (cut (m + 1 : ℤ)), isOpen_Ioo⟩ :=
      SetLike.coe_injective (by rw [heq])
    rw [← hU_eq]
    exact hEL_glue (2 * m + 1) (-(m + 1 : ℤ))
  have hloc_cell : ∀ t : ℝ, (∀ k : ℤ, t ≠ cut k) →
      ∃ k : ℤ, t ∈ Ioo (cut k) (cut (k + 1)) := fun t ht ↦ by
    have hba : 0 < b - a := by linarith
    let k : ℤ := ⌊(t - a) / (b - a)⌋
    have hlo : cut k ≤ t := by
      dsimp [cut, k]; linarith [(le_div_iff₀ hba).1 (Int.floor_le ((t - a) / (b - a)))]
    have hhi : t < cut (k + 1) := by
      dsimp [cut, k]; push_cast
      linarith [(div_lt_iff₀ hba).1 (Int.lt_floor_add_one ((t - a) / (b - a)))]
    exact ⟨k, lt_of_le_of_ne hlo (Ne.symm (ht k)), hhi⟩
  have hcd2_out : ContDiffOn ℝ 2 q_c {t : ℝ | ∀ k : ℤ, t ≠ cut k} := fun t ht ↦ by
    obtain ⟨k, htk⟩ := hloc_cell t ht
    exact ((brakeOrbit_halfPeriod_step hϕ hV hsep hc hcd1 k).1.contDiffAt
      (isOpen_Ioo.mem_nhds htk)).contDiffWithinAt
  have hEL_out : ∀ t, (∀ k : ℤ, t ≠ cut k) →
      HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t := fun t ht ↦ by
    obtain ⟨k, htk⟩ := hloc_cell t ht
    exact (brakeOrbit_halfPeriod_step hϕ hV hsep hc hcd1 k).2.1 t htk
  have hen : ∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c := fun t ↦ by
    let k : ℤ := ⌊(t - a) / T⌋
    let t₀ : ℝ := t - (k : ℝ) * T
    have ht₀_lo : a ≤ t₀ := by
      dsimp [t₀, k]; linarith [(le_div_iff₀ hT_pos).1 (Int.floor_le ((t - a) / T))]
    have ht₀_hi : t₀ < 2 * b - a := by
      dsimp [t₀, k]
      have h1 := (div_lt_iff₀ hT_pos).1 (Int.lt_floor_add_one ((t - a) / T))
      dsimp [T] at h1 ⊢; linarith
    have hper_q : q_c t = q_c t₀ := by
      dsimp only [q_c]
      rw [show t = t₀ + (k : ℝ) * (2 * (b - a)) by dsimp [t₀, T]; ring]
      exact brakeOrbit_add_zsmul a b q t₀ k
    have hper_d : deriv q_c t = deriv q_c t₀ := by
      simpa [t₀, sub_add_cancel] using deriv_add_zsmul hper t₀ k
    rw [energy_apply, hper_q, hper_d]
    rcases eq_or_lt_of_le ht₀_lo with hta | ht₀_gt
    · have ht₀_L : t₀ ∈ Ioo (2 * a - b) b := ⟨by linarith, by linarith⟩
      have hev : q_c =ᶠ[𝓝 t₀] reflectLeft a q :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₀_L) fun s hs ↦
          brakeOrbit_eq_reflectLeft_on_Ioo hab q hs
      rw [hev.deriv_eq, hev.eq_of_nhds]
      simpa [energy_apply] using hen_L t₀ ht₀_L
    · have ht₀_R : t₀ ∈ Ioo a (2 * b - a) := ⟨ht₀_gt, ht₀_hi⟩
      have hev : q_c =ᶠ[𝓝 t₀] reflectRight b q :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₀_R) fun s hs ↦
          brakeOrbit_eq_reflectRight_on_Icc hab q (Ioo_subset_Icc_self hs)
      rw [hev.deriv_eq, hev.eq_of_nhds]
      simpa [energy_apply] using hen_R t₀ ht₀_R
  have hqa_eq : q_c a = reflectLeft a q a :=
    brakeOrbit_eq_reflectLeft_on_Icc hab q ⟨by linarith, hab.le⟩
  have hqb_eq : q_c b = reflectRight b q b :=
    brakeOrbit_eq_reflectRight_on_Icc hab q ⟨hab.le, by linarith⟩
  have hda : deriv q_c a = 0 := by
    have hev : q_c =ᶠ[𝓝 a] reflectLeft a q :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (⟨by linarith, hab⟩ : a ∈ Ioo (2 * a - b) b))
        fun s hs ↦ brakeOrbit_eq_reflectLeft_on_Ioo hab q hs
    rw [hev.deriv_eq, hda_L]
  have hdb : deriv q_c b = 0 := by
    have hev : q_c =ᶠ[𝓝 b] reflectRight b q :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (⟨hab, by linarith⟩ : b ∈ Ioo a (2 * b - a)))
        fun s hs ↦ brakeOrbit_eq_reflectRight_on_Icc hab q (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, hdb_R]
  refine ⟨hab, hper, hcd1, isW1PhiCurve_of_contDiff_one hϕ.isNFunction hcd1,
    hcd2_out, hEL_out, hEL_top, hen, fun t ht ↦ brakeOrbit_eq_on_Icc hab q ht,
    ⟨hqa_eq ▸ hVqa, hqb_eq ▸ hVqb, fun t ht ↦ by
      dsimp only [q_c]
      rw [brakeOrbit_eq_on_Icc hab q (Ioo_subset_Icc_self ht)]
      exact hc.lt_potential t (mem_openInterval_iff.2
        ⟨EReal.coe_lt_coe_iff.2 ht.1, EReal.coe_lt_coe_iff.2 ht.2⟩)⟩,
    ⟨hqa_eq ▸ hqa_mem, hqb_eq ▸ hqb_mem, hda, hdb⟩,
    ⟨brakeOrbit_symm_left hab q, brakeOrbit_symm_right hab q⟩⟩

end BrakeOrbits

/-! ### Section 3.3d: Unified entire orbits, limit sets, and regular-value dichotomy -/

section LimitSetsAndRegularValues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Unified global properties of `entireConnectingOrbit α ω q` for any `c`-connection `q` on
`(α, ω)`. -/
theorem IsCConnection.entireConnectingOrbit_properties {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    let q_c := entireConnectingOrbit α ω q
    ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      (∀ t : ℝ, c ≤ V (q_c t)) ∧
      (∀ {M : ℝ}, (∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) → ∀ t : ℝ, ‖q_c t‖ ≤ M) ∧
      (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c t) VcMinus < ε) ∧
      (∀ ε > 0, ∃ t : ℝ, Metric.infDist (q_c t) VcPlus < ε) := by
  intro q_c
  have hM_prop : ∀ {M : ℝ}, (∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) → ∀ t : ℝ, ‖q_c t‖ ≤ M := by
    intro M hM t
    have hmem : q_c t ∈ Set.range q_c := ⟨t, rfl⟩
    rw [range_entireConnectingOrbit hc.lt q] at hmem
    rcases hmem with ⟨s, hs, hsq⟩
    rw [← hsq]
    exact bounded_on_closedInterval_of_bounded hc.lt hc.contDiffOn_one.continuousOn hM s hs
  cases α using EReal.rec with
  | top => exact absurd hc.lt not_top_lt
  | bot =>
    cases ω using EReal.rec with
    | bot => exact absurd hc.lt (lt_irrefl _)
    | top =>
      obtain ⟨hcd2, hW, hEL, _, hen, hpot, hdm, hdp, _, _⟩ :=
        hc.heteroclinic_properties hϕ hV hsep
      exact ⟨hcd2.of_le (by norm_num), hW, hEL, hen, fun t ↦ (hpot t).le, hM_prop,
        fun ε hε ↦ (hdm.eventually (Iio_mem_nhds hε)).exists,
        fun ε hε ↦ (hdp.eventually (Iio_mem_nhds hε)).exists⟩
    | coe b =>
      obtain ⟨hcd1, hW, _, hEL, _, hen, _, hqb, hVqb, hpot, _, _, _, _, hdm⟩ :=
        hc.homoclinic_right hϕ hV hsep
      refine ⟨hcd1, hW, hEL, hen, fun t ↦ ?_, hM_prop,
        fun ε hε ↦ (hdm.eventually (Iio_mem_nhds hε)).exists,
        fun ε hε ↦ ⟨b, by
          rw [show q_c b = entireConnectingOrbit ⊥ (b : EReal) q b from rfl,
            Metric.infDist_zero_of_mem hqb]
          exact hε⟩⟩
      by_cases htb : t = b
      · subst htb; exact hVqb.ge
      · exact (hpot t htb).le
  | coe a =>
    cases ω using EReal.rec with
    | bot => exact absurd hc.lt not_lt_bot
    | top =>
      obtain ⟨hcd1, hW, _, hEL, _, hen, _, hqa, hVqa, hpot, _, _, _, _, hdp⟩ :=
        hc.homoclinic_left hϕ hV hsep
      refine ⟨hcd1, hW, hEL, hen, fun t ↦ ?_, hM_prop,
        fun ε hε ↦ ⟨a, by
          rw [show q_c a = entireConnectingOrbit (a : EReal) ⊤ q a from rfl,
            Metric.infDist_zero_of_mem hqa]
          exact hε⟩,
        fun ε hε ↦ (hdp.eventually (Iio_mem_nhds hε)).exists⟩
      by_cases hta : t = a
      · subst hta; exact hVqa.ge
      · exact (hpot t hta).le
    | coe b =>
      obtain ⟨_, _, hcd1, hW, _, _, hEL, hen, _, _, ⟨hqa, hqb, _, _⟩, _⟩ :=
        hc.brake_properties hϕ hV hsep
      refine ⟨hcd1, hW, hEL, hen, fun t ↦ ?_, hM_prop,
        fun ε hε ↦ ⟨a, by dsimp only [q_c]; rw [entireConnectingOrbit_coe_coe,
          Metric.infDist_zero_of_mem hqa]; exact hε⟩,
        fun ε hε ↦ ⟨b, by dsimp only [q_c]; rw [entireConnectingOrbit_coe_coe,
          Metric.infDist_zero_of_mem hqb]; exact hε⟩⟩
      have hnn := hϕ.energyDensity_nonneg ‖deriv q_c t‖
      have hen_t : energy ϕ V q_c (deriv q_c) t = -c := hen t
      linarith [hen_t, energy_apply ϕ V q_c (deriv q_c) t]

private lemma entireConnectingOrbit_asymptotics_of_inf {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q)
    (hinf : α = ⊥ ∨ ω = ⊤) :
    let q_c := entireConnectingOrbit α ω q
    Tendsto (deriv q_c) atBot (𝓝 0) ∧
      Tendsto (deriv q_c) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) (sublevel V c)) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) (sublevel V c)) atTop (𝓝 0) := by
  intro q_c
  have hsub_M : ∀ x : E, Metric.infDist x (sublevel V c) ≤ Metric.infDist x VcMinus := fun x ↦
    Metric.infDist_le_infDist_of_subset hsep.subset_sublevel_left hsep.nonempty_left
  have hsub_P : ∀ x : E, Metric.infDist x (sublevel V c) ≤ Metric.infDist x VcPlus := fun x ↦
    Metric.infDist_le_infDist_of_subset hsep.subset_sublevel_right hsep.nonempty_right
  cases α using EReal.rec with
  | top => exact absurd hc.lt not_top_lt
  | bot =>
    cases ω using EReal.rec with
    | bot => exact absurd hc.lt (lt_irrefl _)
    | top =>
      obtain ⟨_, _, _, _, _, _, hdm, hdp, hlimB, hlimT⟩ := hc.heteroclinic_properties hϕ hV hsep
      exact ⟨hlimB, hlimT,
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ hsub_M (q_c t)) hdm,
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ hsub_P (q_c t)) hdp⟩
    | coe b =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlimB, hlimT, hdmB, hdmT⟩ :=
        hc.homoclinic_right hϕ hV hsep
      exact ⟨hlimB, hlimT,
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ hsub_M (q_c t)) hdmB,
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ hsub_M (q_c t)) hdmT⟩
  | coe a =>
    cases ω using EReal.rec with
    | bot => exact absurd hc.lt not_lt_bot
    | top =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlimB, hlimT, hdpB, hdpT⟩ :=
        hc.homoclinic_left hϕ hV hsep
      exact ⟨hlimB, hlimT,
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ hsub_P (q_c t)) hdpB,
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ hsub_P (q_c t)) hdpT⟩
    | coe b => rcases hinf with h | h <;> simp at h

/-- Properties of the α-limit set of `entireConnectingOrbit α ω q`. -/
theorem IsCConnection.alphaLimitSet_properties {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    let q_c := entireConnectingOrbit α ω q
    (alphaLimitSet q_c).Nonempty ∧
      IsClosed (alphaLimitSet q_c) ∧
      IsCompact (alphaLimitSet q_c) ∧
      IsConnected (alphaLimitSet q_c) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) (alphaLimitSet q_c)) atBot (𝓝 0) := by
  intro q_c
  obtain ⟨M, hM⟩ := hc.bounded
  have hprop := hc.entireConnectingOrbit_properties hϕ hV hsep
  have hbdd_univ : Bornology.IsBounded (q_c '' Iic (-(0 : ℝ))) :=
    (Metric.isBounded_iff_subset_closedBall 0).2 ⟨M, fun x ⟨t, _, hx⟩ ↦ by
      rw [← hx, Metric.mem_closedBall, dist_zero_right]; exact hprop.2.2.2.2.2.1 hM t⟩
  exact ⟨nonempty_alphaLimitSet_of_isBounded hbdd_univ, isClosed_alphaLimitSet q_c,
    isCompact_alphaLimitSet_of_isBounded hbdd_univ,
    isConnected_alphaLimitSet_of_isBounded hprop.1.continuous.continuousOn hbdd_univ,
    tendsto_infDist_alphaLimitSet_zero_of_isBounded hbdd_univ⟩

/-- Properties of the ω-limit set of `entireConnectingOrbit α ω q`. -/
theorem IsCConnection.omegaLimitSet_properties {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    let q_c := entireConnectingOrbit α ω q
    (ODE.omegaLimitSet q_c).Nonempty ∧
      IsClosed (ODE.omegaLimitSet q_c) ∧
      IsCompact (ODE.omegaLimitSet q_c) ∧
      IsConnected (ODE.omegaLimitSet q_c) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) (ODE.omegaLimitSet q_c)) atTop (𝓝 0) := by
  intro q_c
  obtain ⟨M, hM⟩ := hc.bounded
  have hprop := hc.entireConnectingOrbit_properties hϕ hV hsep
  have hbdd_univ : Bornology.IsBounded (q_c '' Ici 0) :=
    (Metric.isBounded_iff_subset_closedBall 0).2 ⟨M, fun x ⟨t, _, hx⟩ ↦ by
      rw [← hx, Metric.mem_closedBall, dist_zero_right]; exact hprop.2.2.2.2.2.1 hM t⟩
  exact ⟨ODE.nonempty_omegaLimitSet_of_isBounded hbdd_univ, ODE.isClosed_omegaLimitSet q_c,
    ODE.isCompact_omegaLimitSet_of_isBounded hbdd_univ,
    ODE.isConnected_omegaLimitSet_of_isBounded hprop.1.continuous.continuousOn hbdd_univ,
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd_univ⟩

private lemma omegaLimitSet_subset_critical_level {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q)
    (hinf : α = ⊥ ∨ ω = ⊤) {M : ℝ} (hM : ∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) :
    ∀ ξ ∈ ODE.omegaLimitSet (entireConnectingOrbit α ω q),
      ‖ξ‖ ≤ M ∧ V ξ = c ∧ gradient V ξ = 0 := by
  intro ξ hξ
  let q_c := entireConnectingOrbit α ω q
  have hprop := hc.entireConnectingOrbit_properties hϕ hV hsep
  obtain ⟨_, hlimT, _, hdistT⟩ := entireConnectingOrbit_asymptotics_of_inf hϕ hV hsep hc hinf
  obtain ⟨t, ht_lim, hqt_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.1 hξ
  have hnorm : ‖ξ‖ ≤ M :=
    le_of_tendsto hqt_lim.norm (Eventually.of_forall fun k ↦ hprop.2.2.2.2.2.1 hM (t k))
  have hVc : V ξ = c := by
    have hle : c ≤ V ξ := ge_of_tendsto ((hV.continuous.tendsto ξ).comp hqt_lim)
      (Eventually.of_forall fun k ↦ hprop.2.2.2.2.1 (t k))
    have hinf0 : Metric.infDist ξ (sublevel V c) = 0 := tendsto_nhds_unique
      (((Metric.continuous_infDist_pt (sublevel V c)).tendsto ξ).comp hqt_lim) (hdistT.comp ht_lim)
    have hmem : ξ ∈ sublevel V c :=
      ((isClosed_sublevel hV.continuous c).mem_iff_infDist_zero hsep.nonempty_sublevel).2 hinf0
    exact le_antisymm hmem hle
  have hgrad : gradient V ξ = 0 := by
    have hEL := hprop.2.2.1
    have hcd1 := hprop.1
    have hgrad_cont : Continuous (gradient V) := continuous_gradient_of_contDiff hV
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (max M 0)).exists_bound_of_continuousOn
      hgrad_cont.continuousOn
    have hq_shift_lim : ∀ s ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun k : ℕ ↦ q_c (t k + s)) atTop (𝓝 ξ) := fun s hs ↦ by
      have hdiff_lim : Tendsto (fun k : ℕ ↦ q_c (t k + s) - q_c (t k)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
        obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 hlimT (ε / 2) (by positivity)
        obtain ⟨K, hK⟩ := eventually_atTop.1 (ht_lim.eventually (eventually_ge_atTop R₀))
        refine ⟨K, fun k hk ↦ ?_⟩
        have hftc := integral_deriv_eq_sub (fun u _ ↦ hcd1.differentiable one_ne_zero u)
          ((hcd1.continuous_deriv le_rfl).intervalIntegrable (t k) (t k + s))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← hftc]
        have hi : ‖∫ u in (t k)..(t k + s), deriv q_c u‖ ≤ ∫ _ in (t k)..(t k + s), ε / 2 := by
          refine (intervalIntegral.norm_integral_le_integral_norm
            (by linarith [hs.1] : t k ≤ t k + s)).trans ?_
          refine intervalIntegral.integral_mono_on (by linarith [hs.1] : t k ≤ t k + s)
            ((hcd1.continuous_deriv le_rfl).norm.intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const fun u hu ↦ ?_
          simpa [Real.dist_eq] using (hR₀ u ((hK k hk).trans hu.1)).le
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hi
        exact hi.trans_lt (by nlinarith [hs.1, hs.2])
      simpa using (hqt_lim.add hdiff_lim).congr fun k ↦ by dsimp [Function.comp_def, q_c]; abel
    have hLHS_lim : Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..1, gradient V (q_c (t k + s)))
        atTop (𝓝 (gradient V ξ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ ∫ s in Ioc (0 : ℝ) 1, gradient V (q_c (t k + s)))
          atTop (𝓝 (∫ _ in Ioc (0 : ℝ) 1, gradient V ξ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) ?_
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · exact fun k ↦ (hgrad_cont.comp (hcd1.continuous.comp
            (continuous_const.add continuous_id))).aestronglyMeasurable.restrict
        · exact fun k ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ hC (q_c (t k + s)) (by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              (hprop.2.2.2.2.2.1 hM (t k + s)).trans (le_max_left M 0))
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            (hgrad_cont.tendsto ξ).comp (hq_shift_lim s hs)
      simpa [intervalIntegral.integral_of_le zero_le_one, setIntegral_const] using h1
    have hLHS_eq_RHS : ∀ k : ℕ, ∫ s in (0 : ℝ)..1, gradient V (q_c (t k + s)) =
        momentumField ϕ (deriv q_c (t k + 1)) - momentumField ϕ (deriv q_c (t k)) := fun k ↦ by
      have hcomp : (∫ s in (0 : ℝ)..1, gradient V (q_c (t k + s))) =
          ∫ u in (t k)..(t k + 1), gradient V (q_c u) := by
        simpa [add_comm] using
          intervalIntegral.integral_comp_add_right (fun u ↦ gradient V (q_c u)) (t k)
            (a := (0 : ℝ)) (b := 1)
      rw [hcomp]
      exact (hEL.mono (U' := ⟨Ioo (t k - 1) (t k + 2), isOpen_Ioo⟩) le_top).integral_gradient_eq_sub
        (hϕ.continuous_momentumField.comp (hcd1.continuous_deriv le_rfl)).continuousOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hRHS_lim : Tendsto
        (fun k : ℕ ↦ momentumField ϕ (deriv q_c (t k + 1)) - momentumField ϕ (deriv q_c (t k)))
        atTop (𝓝 0) := by
      have h0 : momentumField ϕ (0 : E) - momentumField ϕ 0 = 0 := by simp
      rw [← h0]
      exact ((hϕ.continuous_momentumField.tendsto 0).comp
        (hlimT.comp (tendsto_atTop_add_const_right atTop 1 ht_lim))).sub
        ((hϕ.continuous_momentumField.tendsto 0).comp (hlimT.comp ht_lim))
    exact tendsto_nhds_unique (hLHS_lim.congr fun k ↦ hLHS_eq_RHS k) hRHS_lim
  exact ⟨hnorm, hVc, hgrad⟩

/-- When `q` has at most one finite contact time (`α = ⊥ ∨ ω = ⊤`), every point of
`alphaLimitSet (entireConnectingOrbit α ω q) ∪ ODE.omegaLimitSet (entireConnectingOrbit α ω q)`
is a critical point of `V` at level `c`. -/
theorem IsCConnection.limitSet_subset_critical_level {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q)
    (hinf : α = ⊥ ∨ ω = ⊤) {M : ℝ} (hM : ∀ t ∈ openInterval α ω, ‖q t‖ ≤ M) :
    ∀ ξ ∈ alphaLimitSet (entireConnectingOrbit α ω q) ∪
        ODE.omegaLimitSet (entireConnectingOrbit α ω q),
      ‖ξ‖ ≤ M ∧ V ξ = c ∧ gradient V ξ = 0 := by
  rintro ξ (hα | hω)
  · have hinf' : -ω = ⊥ ∨ -α = ⊤ := hinf.elim (fun h ↦ Or.inr (by simp [h]))
      (fun h ↦ Or.inl (by simp [h]))
    have hM' : ∀ t ∈ openInterval (-ω) (-α), ‖q (-t)‖ ≤ M := fun t ht ↦
      hM (-t) (mem_openInterval_neg_iff.1 ht)
    have hξ' : ξ ∈ ODE.omegaLimitSet (entireConnectingOrbit (-ω) (-α) (fun u ↦ q (-u))) := by
      have heq : (fun t ↦ entireConnectingOrbit α ω q (-t)) =
          entireConnectingOrbit (-ω) (-α) (fun u ↦ q (-u)) := funext fun t ↦ by
        simpa using (entireConnectingOrbit_neg_comp hc.lt q (-t)).symm
      rwa [mem_alphaLimitSet_iff, heq] at hα
    exact omegaLimitSet_subset_critical_level hϕ hV hsep.symm hc.neg_comp hinf' hM' ξ hξ'
  · exact omegaLimitSet_subset_critical_level hϕ hV hsep hc hinf hM ξ hω

/-- Regular-value dichotomy: if `c` is a regular value of `V`, then every
`c`-connection has finite contact times `α = (a : EReal)` and `ω = (b : EReal)` with `a < b`. -/
theorem IsCConnection.isBrake_of_regularValue {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q)
    (hreg : ∀ x : E, V x = c → gradient V x ≠ 0) :
    ∃ a b : ℝ, a < b ∧ α = (a : EReal) ∧ ω = (b : EReal) := by
  have hnot_bot : α ≠ ⊥ := fun hbot ↦ by
    obtain ⟨M, hM⟩ := hc.bounded
    obtain ⟨ξ, hξ⟩ := (hc.omegaLimitSet_properties hϕ hV hsep).1
    obtain ⟨_, hVc, hgrad⟩ := hc.limitSet_subset_critical_level hϕ hV hsep (Or.inl hbot) hM
      ξ (Or.inr hξ)
    exact hreg ξ hVc hgrad
  have hnot_top : ω ≠ ⊤ := fun htop ↦ by
    obtain ⟨M, hM⟩ := hc.bounded
    obtain ⟨ξ, hξ⟩ := (hc.omegaLimitSet_properties hϕ hV hsep).1
    obtain ⟨_, hVc, hgrad⟩ := hc.limitSet_subset_critical_level hϕ hV hsep (Or.inr htop) hM
      ξ (Or.inr hξ)
    exact hreg ξ hVc hgrad
  cases hα : α using EReal.rec with
  | bot => exact absurd hα hnot_bot
  | top => exact absurd (hα ▸ hc.lt) not_top_lt
  | coe a =>
    cases hω : ω using EReal.rec with
    | bot => exact absurd (hω ▸ hc.lt) not_lt_bot
    | top => exact absurd hω hnot_top
    | coe b => exact ⟨a, b, EReal.coe_lt_coe_iff.1 (by rw [← hα, ← hω]; exact hc.lt), rfl, rfl⟩

end LimitSetsAndRegularValues

/-- Existence of a bounded periodic brake-orbit entire weak solution at any regular energy value `c`
under `(V_c)` and `(J_c)`. -/
theorem exists_entire_brakeOrbit_of_regularValue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {c R : ℝ} {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    (hJ : HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R)
    (hreg : ∀ x : E, V x = c → gradient V x ≠ 0) :
    ∃ a b : ℝ, ∃ q_c : ℝ → E, a < b ∧
      Function.Periodic q_c (2 * (b - a)) ∧
      ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      (∀ t : ℝ, ‖q_c t‖ ≤ R) ∧
      q_c a ∈ VcMinus ∧
      q_c b ∈ VcPlus ∧
      deriv q_c a = 0 ∧
      deriv q_c b = 0 ∧
      (∀ t : ℝ, q_c (a - t) = q_c (a + t)) ∧
      (∀ t : ℝ, q_c (b - t) = q_c (b + t)) := by
  obtain ⟨α, ω, q, hmin, hbdd⟩ := exists_minimalCConnection_bounded hϕ hV hsep hJ
  obtain ⟨a, b, hab, rfl, rfl⟩ := hmin.1.isBrake_of_regularValue hϕ hV hsep hreg
  obtain ⟨_, hper, hcd1, hW, _, _, hEL, hen, _, _, ⟨hqa, hqb, hda, hdb⟩, hsym_L, hsym_R⟩ :=
    hmin.1.brake_properties hϕ hV hsep
  refine ⟨a, b, brakeOrbit a b q, hab, hper, hcd1, hW, hEL, hen, fun t ↦ ?_, hqa, hqb, hda, hdb,
    hsym_L, hsym_R⟩
  have hmem : brakeOrbit a b q t ∈ Set.range (brakeOrbit a b q) := ⟨t, rfl⟩
  rw [range_brakeOrbit hab q] at hmem
  rcases hmem with ⟨s, hs, hsq⟩
  rw [← hsq]
  exact hbdd s (by simpa using hs)

/-! ### Active regular-value brake-orbit witness -/

section Witnesses

/-- Active witness: at the regular level `c = 1 / 4` of `V(x) = ‖x - e₀‖² ‖x + e₀‖²` on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), `c = 1 / 4` satisfies `(V_c)`, `(J_c)`, and regularity,
yielding an entire periodic brake-orbit solution via `exists_entire_brakeOrbit_of_regularValue`. -/
theorem quartic_regular_level_brakeOrbit_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    let VcMinus := sublevel V (1 / 4) ∩ Metric.ball (-e₀) 1
    let VcPlus := sublevel V (1 / 4) ∩ Metric.ball e₀ 1
    (∀ x, V x = (1 / 4 : ℝ) → gradient V x ≠ 0) ∧
      IsSublevelSeparated V (1 / 4) VcMinus VcPlus ∧
      ∃ a b : ℝ, ∃ q_c : ℝ → EuclideanSpace ℝ (Fin d), a < b ∧
        Function.Periodic q_c (2 * (b - a)) ∧ ContDiff ℝ 1 q_c ∧
        IsWeakEulerLagrangeOn (fun _ ↦ 2) V ⊤ q_c (deriv q_c) ∧
        (∀ t : ℝ, energy (fun _ ↦ 2) V q_c (deriv q_c) t = -(1 / 4)) ∧
        q_c a ∈ VcMinus ∧ q_c b ∈ VcPlus := by
  intro e₀ V VcMinus VcPlus
  have hn : ‖e₀‖ = 1 := by simp [e₀]
  have hV_cd : ContDiff ℝ 1 V :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const))).of_le le_top
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d), gradient V x =
      (2 * ‖x + e₀‖ ^ 2) • (x - e₀) + (2 * ‖x - e₀‖ ^ 2) • (x + e₀) := fun x ↦ by
    have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - e₀‖ ^ 2)
        (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x - e₀))) x := by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - e₀)
          (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const e₀
      refine ((hasStrictFDerivAt_norm_sq (x - e₀)).hasFDerivAt.comp x hsub).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y + e₀‖ ^ 2)
        (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x + e₀))) x := by
      have hadd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y + e₀)
          (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).add_const e₀
      refine ((hasStrictFDerivAt_norm_sq (x + e₀)).hasFDerivAt.comp x hadd).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    have hdual : HasFDerivAt V (InnerProductSpace.toDual ℝ _
        ((2 * ‖x + e₀‖ ^ 2) • (x - e₀) + (2 * ‖x - e₀‖ ^ 2) • (x + e₀))) x := by
      refine (hf1.mul hf2).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
        inner_add_left, real_inner_smul_left]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.2 hdual).gradient
  have hreg : ∀ x : EuclideanSpace ℝ (Fin d), V x = (1 / 4 : ℝ) → gradient V x ≠ 0 := by
    intro x hVx hg0
    rw [hgrad x] at hg0
    set a : ℝ := ‖x - e₀‖ ^ 2
    set b : ℝ := ‖x + e₀‖ ^ 2
    have ha_nn : 0 ≤ a := sq_nonneg _
    have hb_nn : 0 ≤ b := sq_nonneg _
    have hsum_pos : 0 < a + b := by nlinarith [sq_nonneg (a - b), show a * b = 1 / 4 from hVx]
    have hcomb : (2 * (a + b)) • x + (2 * (a - b)) • e₀ = 0 := by
      rw [← hg0]; module
    let t : ℝ := (b - a) / (a + b)
    have hx_eq : x = t • e₀ := by
      have h2 : (2 * (a + b)) • x = (2 * (b - a)) • e₀ := by
        rw [eq_neg_of_add_eq_zero_left hcomb, ← neg_smul]; congr 1; ring
      have h2ab : (2 * (a + b)) ≠ 0 := by positivity
      calc x = (2 * (a + b))⁻¹ • ((2 * (a + b)) • x) := by
            rw [smul_smul, inv_mul_cancel₀ h2ab, one_smul]
        _ = (2 * (a + b))⁻¹ • ((2 * (b - a)) • e₀) := by rw [h2]
        _ = t • e₀ := by rw [smul_smul]; congr 1; dsimp [t]; field_simp [hsum_pos.ne']
    have ha_eq : a = (t - 1) ^ 2 := by
      rw [show a = ‖x - e₀‖ ^ 2 from rfl, hx_eq, show t • e₀ - e₀ = (t - 1) • e₀ by module,
        norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
    have hb_eq : b = (t + 1) ^ 2 := by
      rw [show b = ‖x + e₀‖ ^ 2 from rfl, hx_eq, show t • e₀ + e₀ = (t + 1) • e₀ by module,
        norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
    have ht_eq : (a + b) * t = b - a := by dsimp [t]; field_simp [hsum_pos.ne']
    change a * b = 1 / 4 at hVx
    rw [ha_eq, hb_eq] at ht_eq hVx
    have hfac : t * (t ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with ht0 | ht1
    · rw [ht0] at hVx; norm_num at hVx
    · have hsq : t ^ 2 = 1 := sub_eq_zero.1 ht1
      have hV1 : (t - 1) ^ 2 * (t + 1) ^ 2 = (t ^ 2 - 1) ^ 2 := by ring
      rw [hV1, hsq] at hVx; norm_num at hVx
  have hV_sub_lt : ∀ x : EuclideanSpace ℝ (Fin d), V x ≤ 1 / 4 →
      x ∈ Metric.ball (-e₀) 1 ∪ Metric.ball e₀ 1 := fun x hx ↦ by
    by_contra hnot; rw [mem_union, not_or] at hnot
    have h1 : 1 ≤ ‖x + e₀‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hnot.1
    have h2 : 1 ≤ ‖x - e₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hnot.2
    have hVx_ge : 1 ≤ V x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) (one_le_pow₀ h1)
    linarith [show V x ≤ 1 / 4 from hx]
  have hdisj : Disjoint VcMinus VcPlus := disjoint_left.2 fun x hx1 hx2 ↦ by
    have htri := dist_triangle (-e₀) x e₀; rw [dist_comm (-e₀) x] at htri
    linarith [Metric.mem_ball.1 hx1.2, Metric.mem_ball.1 hx2.2, show dist (-e₀) e₀ = 2 by
      rw [dist_eq_norm, show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs, hn]
      norm_num]
  have hcl_M : IsCompact VcMinus := by
    have heq : VcMinus = sublevel V (1 / 4) ∩ (Metric.ball e₀ 1)ᶜ := by
      ext x; exact ⟨fun ⟨hV1, hB⟩ ↦ ⟨hV1, fun hB2 ↦ hdisj.notMem_of_mem_left ⟨hV1, hB⟩ ⟨hV1, hB2⟩⟩,
        fun ⟨hV1, hB⟩ ↦ ⟨hV1, (hV_sub_lt x hV1).resolve_right hB⟩⟩
    exact (isCompact_closedBall (-e₀) 1).of_isClosed_subset
      (heq ▸ (isClosed_sublevel hV_cd.continuous _).inter Metric.isOpen_ball.isClosed_compl)
      (inter_subset_right.trans Metric.ball_subset_closedBall)
  have hcl_P : IsCompact VcPlus := by
    have heq : VcPlus = sublevel V (1 / 4) ∩ (Metric.ball (-e₀) 1)ᶜ := by
      ext x; exact ⟨fun ⟨hV1, hB⟩ ↦ ⟨hV1, fun hB2 ↦ hdisj.notMem_of_mem_right ⟨hV1, hB⟩ ⟨hV1, hB2⟩⟩,
        fun ⟨hV1, hB⟩ ↦ ⟨hV1, (hV_sub_lt x hV1).resolve_left hB⟩⟩
    exact (isCompact_closedBall e₀ 1).of_isClosed_subset
      (heq ▸ (isClosed_sublevel hV_cd.continuous _).inter Metric.isOpen_ball.isClosed_compl)
      (inter_subset_right.trans Metric.ball_subset_closedBall)
  have hm_ne : VcMinus.Nonempty := ⟨-e₀, by simp [V], Metric.mem_ball_self zero_lt_one⟩
  have hp_ne : VcPlus.Nonempty := ⟨e₀, by simp [V], Metric.mem_ball_self zero_lt_one⟩
  have hsep : IsSublevelSeparated V (1 / 4) VcMinus VcPlus := by
    obtain ⟨x₀, hx₀, hmin⟩ :=
      hcl_M.exists_isMinOn hm_ne (Metric.continuous_infDist_pt _).continuousOn
    have hinf_pos : 0 < Metric.infDist x₀ VcPlus :=
      (hcl_P.isClosed.notMem_iff_infDist_pos hp_ne).1 (hdisj.notMem_of_mem_left hx₀)
    refine ⟨hcl_M.isClosed, hcl_P.isClosed, hm_ne, hp_ne, ?_,
      lt_of_lt_of_le hinf_pos ((le_setDist_iff hm_ne hp_ne).2 fun x hx y hy ↦
        (isMinOn_iff.1 hmin x hx).trans (Metric.infDist_le_dist_of_mem hy))⟩
    rw [← inter_union_distrib_left]; exact inter_eq_left.2 hV_sub_lt
  have hϕ2 : IsQuasilinearProfile (fun _ : ℝ ↦ 2) 2 2 := by
    refine IsQuasilinearProfile.mk_of_bounds contDiffOn_const (fun _ _ ↦ zero_lt_two)
      one_lt_two le_rfl fun s _ ↦ ?_
    have hd : HasDerivAt (fun r : ℝ ↦ (2 : ℝ) * r) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    rw [hd.deriv, div_self two_ne_zero]; norm_num
  have hΦ2 : ∀ s : ℝ, nFunctionOfDensity (fun _ : ℝ ↦ (2 : ℝ)) s = s ^ 2 := fun s ↦ by
    have hhd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2) (x * 2) x := fun x ↦ by
      simpa [mul_comm] using hasDerivAt_pow 2 x
    rw [nFunctionOfDensity_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hhd x)
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)]; simp
  have hV_path : ∀ t : ℝ, V (t • e₀) = (t ^ 2 - 1) ^ 2 := fun t ↦ by
    have h1 : ‖t • e₀ - e₀‖ ^ 2 = (t - 1) ^ 2 := by
      rw [show t • e₀ - e₀ = (t - 1) • e₀ by module, norm_smul, Real.norm_eq_abs, hn, mul_one,
        sq_abs]
    have h2 : ‖t • e₀ + e₀‖ ^ 2 = (t + 1) ^ 2 := by
      rw [show t • e₀ + e₀ = (t + 1) • e₀ by module, norm_smul, Real.norm_eq_abs, hn, mul_one,
        sq_abs]
    dsimp [V]; rw [h1, h2]; ring
  obtain ⟨σ, σ₂, hσ_neg, hσσ₂, hσ₂_le, hVσ, _, _⟩ :=
    exists_crossing_up_Icc (by norm_num : (-1 : ℝ) ≤ 0)
      (hV_cd.continuous.comp (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • e₀)
        ).continuousOn
      (by change V ((-1 : ℝ) • e₀) ≤ 1 / 4; rw [hV_path]; norm_num)
      (by change (1 / 4 : ℝ) + 1 / 4 ≤ V ((0 : ℝ) • e₀); rw [hV_path]; norm_num)
      (by norm_num : (1 / 4 : ℝ) < 1 / 4 + 1 / 4)
  change V (σ • e₀) = 1 / 4 at hVσ
  have hσ_lt0 : σ < 0 := hσσ₂.trans_le hσ₂_le
  have hV_gt_sym : ∀ t ∈ Ioo σ (-σ), (1 / 4 : ℝ) < V (t • e₀) := fun t ht ↦ by
    rw [hV_path]
    have hσ_eq : (σ ^ 2 - 1) ^ 2 = 1 / 4 := by rwa [← hV_path]
    have hσ2_le : σ ^ 2 ≤ 1 := by nlinarith
    have ht2_lt : t ^ 2 < σ ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [sub_pos.2 ht2_lt]
  let τ := -σ
  have hστ : σ < τ := by dsimp [τ]; linarith
  let q₀ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ if t ≤ σ then σ • e₀ else if t ≤ τ then t • e₀ else τ • e₀
  have hq₀_curve : IsW1PhiCurve (fun _ ↦ 2) q₀ := by
    have hseg : IsW1PhiCurve (fun _ ↦ 2) (fun t : ℝ ↦ t • e₀) := by
      have heq : (fun t : ℝ ↦ (1 - t) • (0 : EuclideanSpace ℝ (Fin d)) + t • e₀) =
          fun t : ℝ ↦ t • e₀ := by ext t; simp
      exact heq ▸ isW1PhiCurve_segment hϕ2 0 e₀
    have heq : (fun t ↦ if t ≤ σ then (if σ ≤ τ then σ • e₀ else τ • e₀)
        else if t ≤ τ then t • e₀ else τ • e₀) = q₀ := by
      ext t; by_cases h1 : t ≤ σ <;> by_cases h2 : t ≤ τ <;> simp [q₀, h1, h2, hστ.le]
    exact heq ▸ (hseg.clampRight hϕ2 τ).clampLeft hϕ2 σ
  have hVτ : V (τ • e₀) = 1 / 4 := by
    dsimp [τ]; rw [hV_path, neg_sq]; rwa [← hV_path]
  have hq₀_mem : q₀ ∈ admissibleSet (fun _ ↦ 2) V (1 / 4) VcMinus VcPlus := by
    refine admissibleSet_tendsto ⟨hq₀_curve, fun t ↦ ?_⟩
      (tendsto_const_nhds.congr' <| Eventually.mono (Iic_mem_atBot σ) fun t (ht : t ≤ σ) ↦ by
        have hmem : σ • e₀ ∈ VcMinus := ⟨hVσ.le, by
          rw [Metric.mem_ball, dist_eq_norm, show σ • e₀ - (-e₀) = (σ + 1) • e₀ by module,
            norm_smul, Real.norm_eq_abs, hn, mul_one, abs_lt]
          exact ⟨by linarith, by linarith⟩⟩
        simp [q₀, ht, Metric.infDist_zero_of_mem hmem])
      (tendsto_const_nhds.congr' <| Eventually.mono (Ioi_mem_atTop τ) fun t (ht : τ < t) ↦ by
        have hmem : τ • e₀ ∈ VcPlus := ⟨hVτ.le, by
          rw [Metric.mem_ball, dist_eq_norm, show τ • e₀ - e₀ = (τ - 1) • e₀ by module,
            norm_smul, Real.norm_eq_abs, hn, mul_one, abs_lt]
          dsimp [τ]; exact ⟨by linarith, by linarith⟩⟩
        simp [q₀, (by linarith : ¬ t ≤ σ), not_le.2 ht, Metric.infDist_zero_of_mem hmem])
    dsimp [q₀]; split_ifs with h1 h2
    · exact hVσ.ge
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact hVτ.ge
      · exact (hV_gt_sym t ⟨lt_of_not_ge h1, hlt⟩).le
    · exact hVτ.ge
  have hq₀_act : actionFun (fun _ ↦ 2) V (1 / 4) q₀ ≤ 4 := by
    rw [actionFun_def, actionOn_def, Measure.restrict_univ]
    refine (lintegral_mono_ae (g := Set.indicator (Ioo σ τ) (fun _ ↦ (2 : ℝ≥0∞))) ?_).trans ?_
    · filter_upwards [Measure.ae_ne volume σ, Measure.ae_ne volume τ] with t htσ htτ
      rcases lt_or_gt_of_ne htσ with ht_l | ht_g
      · have hev : q₀ =ᶠ[𝓝 t] fun _ ↦ σ • e₀ :=
          Eventually.mono (Iio_mem_nhds ht_l) fun s (hs : s < σ) ↦ by simp [q₀, hs.le]
        rw [hev.deriv_eq, deriv_const', norm_zero, hΦ2, zero_pow two_ne_zero, hev.eq_of_nhds, hVσ]
        simp
      · rcases lt_or_gt_of_ne htτ with ht_lt | ht_gt
        · have hev : q₀ =ᶠ[𝓝 t] fun s ↦ s • e₀ :=
            Eventually.mono (Ioo_mem_nhds ht_g ht_lt) fun s hs ↦ by
              simp [q₀, not_le.2 hs.1, hs.2.le]
          have hd : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
            simpa using (hasDerivAt_id t).smul_const e₀
          have hVt : V (q₀ t) ≤ 1 := by
            rw [hev.eq_of_nhds, hV_path]
            have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith, by dsimp [τ] at ht_lt; linarith⟩
            have htsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t]
            nlinarith [sq_nonneg t]
          rw [hev.deriv_eq, hd.deriv, hn, hΦ2, one_pow,
            Set.indicator_of_mem (show t ∈ Ioo σ τ from ⟨ht_g, ht_lt⟩)]
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (by norm_num : ENNReal.ofReal 2 ≤ 2)
        · have hev : q₀ =ᶠ[𝓝 t] fun _ ↦ τ • e₀ :=
            Eventually.mono (Ioi_mem_nhds ht_gt) fun s (hs : τ < s) ↦ by
              simp [q₀, (by linarith : ¬ s ≤ σ), not_le.2 hs]
          rw [hev.deriv_eq, deriv_const', norm_zero, hΦ2, zero_pow two_ne_zero, hev.eq_of_nhds, hVτ]
          simp
    · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      calc (2 : ℝ≥0∞) * ENNReal.ofReal (τ - σ) ≤ 2 * 2 := by
            refine mul_le_mul_of_nonneg_left
              ((ENNReal.ofReal_le_ofReal (by dsimp [τ]; linarith)).trans
                (by norm_num : ENNReal.ofReal 2 ≤ 2))
              zero_le_two
        _ = 4 := by norm_num
  have hJ : HasBoundedMinimization (actionFun (fun _ ↦ 2) V (1 / 4))
      (admissibleSet (fun _ ↦ 2) V (1 / 4) VcMinus VcPlus) 9 := by
    rw [hasBoundedMinimization_iff_forall_lt]; refine ⟨by norm_num, fun S hS ↦ ?_⟩
    have hS' : minAction (fun _ ↦ 2) V (1 / 4) VcMinus VcPlus < min S 5 := lt_min hS
      (((iInf₂_le q₀ hq₀_mem : minAction _ _ _ _ _ ≤ _).trans hq₀_act).trans_lt (by norm_num))
    simp_rw [minAction_def, iInf_lt_iff] at hS'; obtain ⟨p, hp_mem, hp_act⟩ := hS'
    refine ⟨p, hp_mem, fun t₀ ↦ ?_, hp_act.trans_le (min_le_left _ _)⟩
    by_contra hgt; push Not at hgt
    obtain ⟨s, _, hs_dist⟩ := frequently_atBot.1
      ((mem_admissibleSet_iff_frequently.1 hp_mem).2.1 1 zero_lt_one) (t₀ - 1)
    obtain ⟨y, hyM, hy_dist⟩ := (Metric.infDist_lt_iff hm_ne).1 hs_dist
    have hps_norm : ‖p s‖ < 3 := by
      have hy_ball : ‖y + e₀‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hyM.2
      calc ‖p s‖ = ‖(p s - y) + (y + e₀) - e₀‖ := by congr 1; abel
        _ ≤ ‖(p s - y) + (y + e₀)‖ + ‖e₀‖ := norm_sub_le _ _
        _ ≤ ‖p s - y‖ + ‖y + e₀‖ + ‖e₀‖ := add_le_add (norm_add_le _ _) le_rfl
        _ < 1 + 1 + 1 := add_lt_add_of_lt_of_le
            (add_lt_add (by simpa [dist_eq_norm] using hy_dist) hy_ball) hn.le
        _ = 3 := by norm_num
    obtain ⟨σ₁, τ₁, _, hστ₁, _, hσ_eq, hτ_eq, hmid⟩ := exists_crossing_up_Icc (by linarith : s ≤ t₀)
      hp_mem.1.1.continuous.norm.continuousOn hps_norm.le hgt.le (by norm_num : (3 : ℝ) < 9)
    have hpot : ∀ t ∈ Ioo σ₁ τ₁, (15 : ℝ) ≤ V (p t) - 1 / 4 := fun t ht ↦ by
      have h3 := (hmid t ht).1
      have h1 : 2 ≤ ‖p t - e₀‖ := by linarith [norm_sub_norm_le (p t) e₀]
      have h2 : 2 ≤ ‖p t + e₀‖ := by
        have := norm_sub_norm_le (p t) (-e₀); rw [sub_neg_eq_add, norm_neg, hn] at this; linarith
      have hVp : 16 ≤ V (p t) := by
        dsimp [V]
        exact (by norm_num : (16 : ℝ) = 2 ^ 2 * 2 ^ 2) ▸ mul_le_mul
          (pow_le_pow_left₀ (by norm_num) h1 2) (pow_le_pow_left₀ (by norm_num) h2 2)
          (by norm_num) (sq_nonneg _)
      linarith
    have hc1 := (actionOn_Ioo_ge_of_sub_potential_ge hϕ2 hp_mem.1.1 hστ₁
      (by norm_num : (0 : ℝ) < 15) hpot).2
    have hdisp : (6 : ℝ) ≤ ‖p τ₁ - p σ₁‖ := by
      linarith [norm_sub_norm_le (p τ₁) (p σ₁), hτ_eq, hσ_eq]
    have hcoeff : 3 ≤ actionCoercivityCoeff 2 2 15 := by
      rw [actionCoercivityCoeff_def, min_self, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
      have h3 : (3 : ℝ) = √9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact h3 ▸ Real.sqrt_le_sqrt (by norm_num)
    have hfunc : actionCoercivityFunc (fun _ ↦ 2) 2 2 ‖p τ₁ - p σ₁‖ = ‖p τ₁ - p σ₁‖ := by
      rw [actionCoercivityFunc_def, min_self, hΦ2,
        ← Real.rpow_natCast ‖p τ₁ - p σ₁‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [hfunc] at hc1
    have hbad : (18 : ℝ≥0∞) < 5 := by
      refine (lt_of_le_of_lt ?_ (hp_act.trans_le (min_le_right _ _)))
      exact (show (18 : ℝ≥0∞) = ENNReal.ofReal (3 * 6) by norm_num) ▸
        ((ENNReal.ofReal_le_ofReal (mul_le_mul hcoeff hdisp (by norm_num)
          ((by norm_num : (0 : ℝ) ≤ 3).trans hcoeff))).trans hc1).trans
          (actionOn_le_actionFun _ _)
    norm_num at hbad
  obtain ⟨a, b, q_c, hab, hper, hcd1, _, hEL, hen, _, hqa, hqb, _⟩ :=
    exists_entire_brakeOrbit_of_regularValue hϕ2 hV_cd hsep hJ hreg
  exact ⟨hreg, hsep, a, b, q_c, hab, hper, hcd1, hEL, hen, hqa, hqb⟩

end Witnesses

end Papers.arxiv_2606_22031
