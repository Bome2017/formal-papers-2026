module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.WeakEulerBalance
public import PaperLib.Analysis.CompressibleEuler.RadialEquations

import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strong `C¹` Compressible Euler Closure (Theorem 1.1) and `(1.13c)` Erratum

Completion of Section 1.2 (Theorem 1.1, `(1.13a)`–`(1.13c)`, lines 355–378) of *Morrey's
Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612v1`)
under standard Lean axioms. The monatomic ideal-gas witness (`Φ = 0`, `γ = 5 / 3`) follows in
`IdealGasWitness.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».strong_conservation_law_of_weak`:
  Deduces the pointwise `C¹` conservation law `∂_t F + ∑ α, ∂_α J_α = 0` on `(0, ∞) × ℝ³` from
  a weak formulation against compactly supported `C¹` spatial test functions `φ`.
* `Papers.«arxiv-2608.10612».localEquilibrium_strong_euler`,
  `Papers.«arxiv-2608.10612».theorem_1_1_euler_closure`:
  Pointwise `C¹` compressible Euler closure (`CompressibleEuler.multiDMassResidual = 0` for
  repaired `(1.13a)`, `multiDMomentumResidual = 0` + advective `(1.13b)`,
  `multiDEnergyResidual = 0`, and repaired internal-energy `(1.13c)`).
* `Papers.«arxiv-2608.10612».errata_1_13c_counterexample`:
  Explicit `C^∞` Euler solution with genuine `γ = 5 / 3` ideal-gas EOS refuting printed `(1.13c)`
  on total energy `e` (missing `-⟪u, ∇P_eq⟫`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 355–378):
  - Theorem 1.1 (`(1.13a)`–`(1.13c)`): `localEquilibrium_strong_euler`,
    `theorem_1_1_euler_closure`.

## Formalization notes

* Equation `(1.13a)` (line 365) writes `-∇·(ρ v)` instead of `-∇·(ρ u)`.
* Equation `(1.13c)` (lines 368–370) is written for total energy density `e` (missing
  `-⟪u, ∇P_eq⟫`), whereas conservative energy balance holds for `e` (`multiDEnergyResidual = 0`)
  and the stated right-hand side holds for internal energy density `e_int = e - (1 / 2) ρ ‖u‖²`.
  See `errata_1_13c_counterexample` and `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Bornology CompressibleEuler Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Passage from Weak to Strong `C¹` Conservation Laws -/

private lemma exists_radius_zero_out_ecw {φ : Space3 → ℝ} (hφc : HasCompactSupport φ) :
    ∃ R > 0, ∀ x : Space3, R ≤ ‖x‖ → φ x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball (0 : Space3)
  refine ⟨max 1 R₀, by positivity, fun x hx ↦ ?_⟩
  by_contra hne
  have hmem := hR₀ (subset_tsupport φ hne)
  rw [Metric.mem_ball, dist_zero_right] at hmem; linarith [le_max_right (1 : ℝ) R₀]

private lemma hasDerivAt_time_of_contDiffOn {G : ℝ → Space3 → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Space3) :
    HasDerivAt (fun τ : ℝ ↦ G τ x) (fderiv ℝ (Function.uncurry G) (t, x) (1, 0)) t := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hd := (hG.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space3) from ⟨ht, mem_univ x⟩))
  rw [hasDerivAt_iff_hasFDerivAt]
  have hp := (hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt
  refine (hd.hasFDerivAt.comp t hp).congr_fderiv ?_
  ext; simp [Function.uncurry_def]

private lemma hasDerivAt_space_of_contDiffOn {G : ℝ → Space3 → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Space3) (α : Fin 3) :
    HasDerivAt (fun r : ℝ ↦ G t (x + r • EuclideanSpace.single α (1 : ℝ)))
      (fderiv ℝ (Function.uncurry G) (t, x) (0, EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Space3)) := isOpen_Ioi.prod isOpen_univ
  have hd := (hG.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space3) from ⟨ht, mem_univ x⟩))
  rw [hasDerivAt_iff_hasFDerivAt]
  have hd' : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (t, x))
      (t, x + (0 : ℝ) • EuclideanSpace.single α (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have hsp : HasDerivAt (fun r : ℝ ↦ x + r • EuclideanSpace.single α (1 : ℝ))
      (0 + (1 : ℝ) • EuclideanSpace.single α (1 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ)))
  have hp := (hasDerivAt_const (0 : ℝ) t).hasFDerivAt.prodMk hsp.hasFDerivAt
  refine (hd'.comp (0 : ℝ) hp).congr_fderiv ?_
  ext; simp [Function.uncurry_def]

private lemma contDiffOn_sum3 {E : Type*} [TopologicalSpace E]
    {U : Set E} {f : Fin 3 → E → ℝ} (hf : ∀ α : Fin 3, ContinuousOn (f α) U) :
    ContinuousOn (fun x ↦ ∑ α : Fin 3, f α x) U := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma continuous_sum3 {E : Type*} [TopologicalSpace E] {f : Fin 3 → E → ℝ}
    (hf : ∀ α : Fin 3, Continuous (f α)) : Continuous (fun x ↦ ∑ α : Fin 3, f α x) := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma strong_conservation_ibp {J Jx : Fin 3 → ℝ → Space3 → ℝ}
    (hJ : ∀ α : Fin 3, ContDiffOn ℝ 1 (Function.uncurry (J α)) (Ioi (0 : ℝ) ×ˢ univ))
    (hJx_cont : ∀ α : Fin 3, ContinuousOn (Function.uncurry (Jx α)) (Ioi (0 : ℝ) ×ˢ univ))
    (hJx_def : ∀ α s y, 0 < s → HasDerivAt
      (fun r : ℝ ↦ J α s (y + r • EuclideanSpace.single α (1 : ℝ))) (Jx α s y) (0 : ℝ))
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ)
    {s : ℝ} (hs : 0 < s) :
    (∫ y : Space3, ∑ α : Fin 3,
      fderiv ℝ φ y (EuclideanSpace.single α 1) * J α s y) =
    -∫ y : Space3, φ y * ∑ α : Fin 3, Jx α s y := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hJ_cont (α : Fin 3) : Continuous fun y : Space3 ↦ J α s y :=
    (hJ α).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hs, mem_univ y⟩
  have hJx_c (α : Fin 3) : Continuous fun y : Space3 ↦ Jx α s y :=
    (hJx_cont α).comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hs, mem_univ y⟩
  have hdφ_c (α : Fin 3) : Continuous fun y : Space3 ↦
      fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))).continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)
  have hdφ_supp (α : Fin 3) : HasCompactSupport fun y : Space3 ↦
      fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ)) :=
    (hφc.fderiv ℝ).comp_left
      (g := fun f : Space3 →L[ℝ] ℝ ↦ f (EuclideanSpace.single α (1 : ℝ))) rfl
  have hi12 (α : Fin 3) : Integrable (fun y ↦ φ y * J α s y) volume :=
    (hφ.continuous.mul (hJ_cont α)).integrable_of_hasCompactSupport hφc.mul_right
  have hig12 (α : Fin 3) : Integrable (fun y ↦
      fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ)) * J α s y) volume :=
    ((hdφ_c α).mul (hJ_cont α)).integrable_of_hasCompactSupport (hdφ_supp α).mul_right
  have hif1g2 (α : Fin 3) : Integrable (fun y ↦ φ y * Jx α s y) volume :=
    (hφ.continuous.mul (hJx_c α)).integrable_of_hasCompactSupport hφc.mul_right
  have hibp (α : Fin 3) :
      (∫ y : Space3, fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ)) * J α s y) =
      -∫ y : Space3, φ y * Jx α s y :=
    (neg_eq_iff_eq_neg.mpr (MeasureTheory.integral_mul_partial_eq_neg α (hi12 α) (hig12 α)
      (hif1g2 α)
      (fun y ↦ ((hφ1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
        ).comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) y).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single α (1 : ℝ)))) |>.congr_deriv
            (by simp))
      (fun y ↦ hJx_def α s y hs))).symm
  rw [integral_finsetSum _ fun α _ ↦ hig12 α,
    Finset.sum_congr rfl fun α _ ↦ hibp α, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun α _ ↦ hif1g2 α]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
  dsimp only; rw [Finset.mul_sum]

private lemma exists_compact_mul_bound {G : ℝ → Space3 → ℝ} {φ : Space3 → ℝ}
    {c d R_φ : ℝ} (hc : 0 < c) (_ : c ≤ d) (_ : 0 < R_φ)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ x : Space3, R_φ ≤ ‖x‖ → φ x = 0)
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ)) :
    ∃ M : ℝ, Integrable ((closedBall (0 : Space3) R_φ).indicator (fun _ ↦ M)) volume ∧
      ∀ s ∈ Icc c d, ∀ y : Space3,
        ‖φ y * G s y‖ ≤ (closedBall (0 : Space3) R_φ).indicator (fun _ ↦ M) y := by
  have hK_cpct : IsCompact (closedBall (0 : Space3) R_φ) := isCompact_closedBall _ _
  have hsub : Icc c d ×ˢ closedBall (0 : Space3) R_φ ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    prod_mono (fun s hs ↦ mem_Ioi.mpr (hc.trans_le hs.1)) (subset_univ _)
  have hcG : ContinuousOn (fun p : ℝ × Space3 ↦ φ p.2 * G p.1 p.2)
      (Icc c d ×ˢ closedBall (0 : Space3) R_φ) :=
    (hφ_cont.comp continuous_snd).continuousOn.mul (hG_cont.mono hsub)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := c) (b := d)).prod hK_cpct).bddAbove_image hcG.norm
  have hM' : ∀ s ∈ Icc c d, ∀ y ∈ closedBall (0 : Space3) R_φ, ‖φ y * G s y‖ ≤ M :=
    fun s hs y hy ↦ hM ⟨(s, y), ⟨hs, hy⟩, rfl⟩
  have hlt : volume (closedBall (0 : Space3) R_φ) ≠ ⊤ := hK_cpct.measure_lt_top.ne
  have h_on : IntegrableOn (fun _ : Space3 ↦ M) (closedBall (0 : Space3) R_φ) volume :=
    integrableOn_const hlt eNorm_ne_top
  refine ⟨M, h_on.integrable_indicator measurableSet_closedBall, fun s hs y ↦ ?_⟩
  by_cases hy : y ∈ closedBall (0 : Space3) R_φ
  · rw [indicator_of_mem hy]; exact hM' s hs y hy
  · have hyR : R_φ ≤ ‖y‖ := not_lt.mp fun hlt ↦
      hy (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hlt.le))
    rw [indicator_of_notMem hy, hφ_supp y hyR, zero_mul, norm_zero]

private lemma continuousOn_integral_mul_Icc {G : ℝ → Space3 → ℝ} {φ : Space3 → ℝ}
    {a b R_φ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hRφ : 0 < R_φ)
    (hφ_cont : Continuous φ) (hφ_supp : ∀ x : Space3, R_φ ≤ ‖x‖ → φ x = 0)
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ)) :
    ContinuousOn (fun s ↦ ∫ y : Space3, φ y * G s y) (Icc a b) := by
  obtain ⟨M, hb_int, hbd⟩ := exists_compact_mul_bound ha hab hRφ hφ_cont hφ_supp hG_cont
  exact MeasureTheory.continuousOn_of_dominated
    (fun s hs ↦ (hφ_cont.mul (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨ha.trans_le hs.1, mem_univ y⟩)).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun y ↦ hbd s hs y) hb_int
    (Eventually.of_forall fun y ↦ continuousOn_const.mul
      (hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨ha.trans_le hs.1, mem_univ y⟩))

private lemma strong_conservation_int_eq_zero {F Ft R : ℝ → Space3 → ℝ}
    {J Jx : Fin 3 → ℝ → Space3 → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ univ))
    (hJ : ∀ α : Fin 3, ContDiffOn ℝ 1 (Function.uncurry (J α)) (Ioi (0 : ℝ) ×ˢ univ))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Ioi (0 : ℝ) ×ˢ univ))
    (hJx_cont : ∀ α : Fin 3, ContinuousOn (Function.uncurry (Jx α)) (Ioi (0 : ℝ) ×ˢ univ))
    (hR_cont : ContinuousOn (Function.uncurry R) (Ioi (0 : ℝ) ×ˢ univ))
    (hFt_def : ∀ s y, 0 < s → HasDerivAt (fun τ : ℝ ↦ F τ y) (Ft s y) s)
    (hJx_def : ∀ α s y, 0 < s → HasDerivAt
      (fun r : ℝ ↦ J α s (y + r • EuclideanSpace.single α (1 : ℝ))) (Jx α s y) (0 : ℝ))
    (hR_eq : ∀ s y, R s y = Ft s y + ∑ α : Fin 3, Jx α s y)
    (hweak : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ → ∀ φ : Space3 → ℝ, ContDiff ℝ 1 φ →
      HasCompactSupport φ →
      (∫ x : Space3, φ x * F t₂ x) - ∫ x : Space3, φ x * F t₁ x =
        ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
          fderiv ℝ φ x (EuclideanSpace.single α 1) * J α s x)
    {t : ℝ} (ht : 0 < t) {φ : Space3 → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ) :
    ∫ y : Space3, φ y • R t y = 0 := by
  obtain ⟨R_φ, hRφ, hφ_supp⟩ := exists_radius_zero_out_ecw hφc
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := half_pos ht
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have ht_oo : t ∈ Ioo a b := ⟨half_lt_self ht, by dsimp only [b]; linarith⟩
  have hF_slice_int (s : ℝ) (hs : 0 < s) : Integrable (fun y ↦ φ y * F s y) volume :=
    (hφ.continuous.mul (hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hs, mem_univ y⟩)).integrable_of_hasCompactSupport hφc.mul_right
  have hFt_slice_cont (s : ℝ) (hs : 0 < s) : Continuous (fun y ↦ φ y * Ft s y) :=
    hφ.continuous.mul (hFt_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hs, mem_univ y⟩)
  obtain ⟨M_F, hboundF_int, hFt_bd⟩ := exists_compact_mul_bound (c := a / 2) (d := b + a / 2)
    (half_pos ha) (by dsimp only [a, b]; linarith) hRφ hφ.continuous hφ_supp hFt_cont
  have hdiff_I : ∀ s ∈ Icc a b,
      HasDerivAt (fun τ : ℝ ↦ ∫ y : Space3, φ y * F τ y) (∫ y : Space3, φ y * Ft s y) s := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hs_ball : Metric.ball s (a / 2) ∈ 𝓝 s := Metric.ball_mem_nhds s (half_pos ha)
    have h_sub : ∀ τ ∈ Metric.ball s (a / 2), τ ∈ Icc (a / 2) (b + a / 2) := fun τ hτ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun τ y ↦ φ y * F τ y)
      (F' := fun τ y ↦ φ y * Ft τ y) hs_ball ?_ (hF_slice_int s hs0)
      ((hFt_slice_cont s hs0).aestronglyMeasurable) ?_ hboundF_int ?_).2
    · filter_upwards [hs_ball] with τ hτ
      exact (hF_slice_int τ ((half_pos ha).trans_le (h_sub τ hτ).1)).aestronglyMeasurable
    · exact Eventually.of_forall fun y τ hτ ↦ hFt_bd τ (h_sub τ hτ) y
    · exact Eventually.of_forall fun y τ hτ ↦
        (hFt_def τ y ((half_pos ha).trans_le (h_sub τ hτ).1)).const_mul (φ y)
  have hFt_cont_I := continuousOn_integral_mul_Icc ha hab hRφ hφ.continuous hφ_supp hFt_cont
  have hcJ := continuousOn_integral_mul_Icc ha hab hRφ hφ.continuous hφ_supp
    (G := fun s y ↦ ∑ α : Fin 3, Jx α s y)
    (contDiffOn_sum3 (f := fun α (p : ℝ × Space3) ↦ Jx α p.1 p.2) hJx_cont)
  have hR_cont_I := continuousOn_integral_mul_Icc ha hab hRφ hφ.continuous hφ_supp hR_cont
  have hR_int_zero : ∀ u ∈ Icc a b, ∫ s in a..u, (∫ y : Space3, φ y * R s y) = 0 := by
    intro u hu
    have h_ftc : (∫ y : Space3, φ y * F u y) - ∫ y : Space3, φ y * F a y =
        ∫ s in a..u, ∫ y : Space3, φ y * Ft s y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by
          rw [uIcc_of_le hu.1] at hs; exact hdiff_I s ⟨hs.1, hs.2.trans hu.2⟩)
        ((hFt_cont_I.mono (by
          rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable)).symm
    have hw := hweak ha hu.1 φ (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hφc
    have hw' : ∫ s in a..u, ∫ y : Space3, φ y * Ft s y =
        ∫ s in a..u, -∫ y : Space3, φ y * ∑ α : Fin 3, Jx α s y := by
      rw [← h_ftc, hw]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu.1] at hs
        exact strong_conservation_ibp hJ hJx_cont hJx_def hφ hφc (ha.trans_le hs.1)
    have hR_slice (s : ℝ) (hs : 0 < s) : (∫ y : Space3, φ y * R s y) =
        (∫ y : Space3, φ y * Ft s y) + ∫ y : Space3, φ y * ∑ α : Fin 3, Jx α s y := by
      have h1 : Integrable (fun y ↦ φ y * Ft s y) volume :=
        (hFt_slice_cont s hs).integrable_of_hasCompactSupport hφc.mul_right
      have h2 : Integrable (fun y ↦ φ y * ∑ α : Fin 3, Jx α s y) volume :=
        (hφ.continuous.mul (continuous_sum3 (f := fun α y ↦ Jx α s y) fun α ↦
          (hJx_cont α).comp_continuous (continuous_const.prodMk continuous_id)
            fun y ↦ ⟨hs, mem_univ y⟩)).integrable_of_hasCompactSupport hφc.mul_right
      rw [← integral_add h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [hR_eq s y]; ring
    have hsum_int : IntervalIntegrable (fun s ↦ ∫ y : Space3, φ y * ∑ α : Fin 3, Jx α s y)
        volume a u :=
      (hcJ.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable
    have hFt_iu : IntervalIntegrable (fun s ↦ ∫ y : Space3, φ y * Ft s y) volume a u :=
      (hFt_cont_I.mono (by
        rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable
    have h_eq : (∫ s in a..u, ∫ y : Space3, φ y * R s y) =
        ∫ s in a..u, (∫ y : Space3, φ y * Ft s y) +
          (∫ y : Space3, φ y * ∑ α : Fin 3, Jx α s y) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu.1] at hs; exact hR_slice s (ha.trans_le hs.1)
    rw [h_eq, intervalIntegral.integral_add hFt_iu hsum_int, hw', intervalIntegral.integral_neg,
      neg_add_cancel]
  have h_deriv_R := intervalIntegral.integral_hasDerivAt_right
    ((hR_cont_I.mono (by
      rw [uIcc_of_le ht_oo.1.le]; exact Icc_subset_Icc_right ht_oo.2.le)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hR_cont_I.mono Ioo_subset_Icc_self)
      (μ := volume) t ht_oo)
    (hR_cont_I.continuousAt (Icc_mem_nhds ht_oo.1 ht_oo.2))
  have h_deriv_zero : HasDerivAt (fun u ↦ ∫ s in a..u, (∫ y : Space3, φ y * R s y)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds ht_oo.1 ht_oo.2) fun u hu ↦
        hR_int_zero u (Ioo_subset_Icc_self hu))
  simpa [smul_eq_mul] using h_deriv_R.unique h_deriv_zero

/-- Deduce the pointwise `C¹` conservation law `∂_t F + ∑ α, ∂_α J_α = 0` on `(0, ∞) × ℝ³` from
a weak balance identity against every compactly supported `C¹` test function `φ`. -/
theorem strong_conservation_law_of_weak {F : ℝ → Space3 → ℝ} {J : Fin 3 → ℝ → Space3 → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ univ))
    (hJ : ∀ α : Fin 3, ContDiffOn ℝ 1 (Function.uncurry (J α)) (Ioi (0 : ℝ) ×ˢ univ))
    (hweak : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ → ∀ φ : Space3 → ℝ, ContDiff ℝ 1 φ →
      HasCompactSupport φ →
      (∫ x : Space3, φ x * F t₂ x) - ∫ x : Space3, φ x * F t₁ x =
        ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
          fderiv ℝ φ x (EuclideanSpace.single α 1) * J α s x)
    {t : ℝ} (ht : 0 < t) (x : Space3) :
    fderiv ℝ (Function.uncurry F) (t, x) (1, 0) +
      ∑ α : Fin 3, fderiv ℝ (Function.uncurry (J α)) (t, x)
        (0, EuclideanSpace.single α 1) = 0 := by
  let U : Set (ℝ × Space3) := Ioi (0 : ℝ) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  let Ft : ℝ → Space3 → ℝ := fun s y ↦ fderiv ℝ (Function.uncurry F) (s, y) (1, 0)
  let Jx : Fin 3 → ℝ → Space3 → ℝ := fun α s y ↦
    fderiv ℝ (Function.uncurry (J α)) (s, y) (0, EuclideanSpace.single α 1)
  have hFt_cont : ContinuousOn (Function.uncurry Ft) U :=
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).congr
      fun ⟨_, _⟩ _ ↦ rfl
  have hJx_cont : ∀ α : Fin 3, ContinuousOn (Function.uncurry (Jx α)) U := fun α ↦
    (((hJ α).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).congr
      fun ⟨_, _⟩ _ ↦ rfl
  let R : ℝ → Space3 → ℝ := fun s y ↦ Ft s y + ∑ α : Fin 3, Jx α s y
  have hR_cont : ContinuousOn (Function.uncurry R) U :=
    hFt_cont.add (contDiffOn_sum3 (f := fun α (p : ℝ × Space3) ↦ Jx α p.1 p.2) hJx_cont)
  have hRt_c : Continuous (R t) :=
    hR_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨ht, mem_univ y⟩
  have hae : R t =ᵐ[volume] 0 := by
    have h := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hRt_c.locallyIntegrable.locallyIntegrableOn univ) fun g hg hgc _ ↦
        strong_conservation_int_eq_zero hF hJ hFt_cont hJx_cont hR_cont
          (fun _ _ hs ↦ hasDerivAt_time_of_contDiffOn hF hs _)
          (fun α _ _ hs ↦ hasDerivAt_space_of_contDiffOn (hJ α) hs _ α)
          (fun _ _ ↦ rfl) hweak ht hg hgc
    exact h.mono fun _ hy ↦ hy (mem_univ _)
  have hzero : R t = 0 := Measure.eq_of_ae_eq hae hRt_c continuous_zero
  exact congrFun hzero x

/-! ### 2. Strong `C¹` Compressible Euler Closure (Theorem 1.1) -/

/-- **Theorem 1.1 (Strong Compressible Euler Equations)** under `IsLocalEquilibrium`: for any
`C¹` local-equilibrium solution `(ρ, u, e)` on `(0, ∞) × ℝ³` with `C¹` thermodynamic pressure
`P_eq(ρ, u, e)`, the conservative mass `(1.13a)`, conservative and advective momentum `(1.13b)`,
conservative total-energy, and repaired internal-energy `(1.13c)` equations hold pointwise. -/
theorem localEquilibrium_strong_euler {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom)
    {μ : ℝ → Measure PhaseConfig} {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hΩ : ∀ s x, 0 ≤ s → Ω_dom (ρ s x, u s x, e s x))
    (hLE : IsLocalEquilibrium μ T (fun _ ↦ phaseConfigLiouville Φ') (fun _ ↦ phaseConfigShift)
      ν_eq IsSmoothLocalObservable ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    (hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ))
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ))
    (he_c1 : ContDiffOn ℝ 1 (Function.uncurry e) (Ioi (0 : ℝ) ×ˢ univ))
    (hP_c1 : ContDiffOn ℝ 1 (fun p : ℝ × Space3 ↦ P_eq (ρ p.1 p.2) (u p.1 p.2) (e p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : Space3) :
    let ρt := deriv (fun τ : ℝ ↦ ρ τ x) t
    let gradRho : Fin 3 → ℝ := fun α ↦
      deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
    let uFn : Fin 3 → ℝ := fun α ↦ u t x α
    let ut : Fin 3 → ℝ := fun β ↦ deriv (fun τ : ℝ ↦ u τ x β) t
    let du : Fin 3 → Fin 3 → ℝ := fun β α ↦
      deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)
    let gradP : Fin 3 → ℝ := fun α ↦
      deriv (fun r : ℝ ↦ P_eq (ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
        (u t (x + r • EuclideanSpace.single α (1 : ℝ)))
        (e t (x + r • EuclideanSpace.single α (1 : ℝ)))) (0 : ℝ)
    let E : ℝ → Space3 → ℝ := fun s y ↦ e s y / ρ s y
    let Et := deriv (fun τ : ℝ ↦ E τ x) t
    let gradE : Fin 3 → ℝ := fun α ↦
      deriv (fun r : ℝ ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
    let e_int : ℝ → Space3 → ℝ := fun s y ↦ e s y - (1 / 2 : ℝ) * ρ s y * ‖u s y‖ ^ 2
    let e_int_t := deriv (fun τ : ℝ ↦ e_int τ x) t
    let e_int_flux : Fin 3 → ℝ := fun α ↦
      deriv (fun r : ℝ ↦ e_int t (x + r • EuclideanSpace.single α (1 : ℝ)) *
        u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)
    CompressibleEuler.multiDMassResidual (ρ t x) ρt uFn gradRho du = 0 ∧
    (∀ β : Fin 3, CompressibleEuler.multiDMomentumResidual (ρ t x) ρt uFn ut gradRho gradP du
      β = 0) ∧
    (∀ β : Fin 3, ut β + (∑ α : Fin 3, uFn α * du β α) + gradP β / ρ t x = 0) ∧
    CompressibleEuler.multiDEnergyResidual (ρ t x) (E t x) (P_eq (ρ t x) (u t x) (e t x))
      ρt Et uFn gradRho gradE gradP du = 0 ∧
    e_int_t + (∑ α : Fin 3, e_int_flux α) +
      P_eq (ρ t x) (u t x) (e t x) * (∑ α : Fin 3, du α α) = 0 := by
  let U : Set (ℝ × Space3) := Ioi (0 : ℝ) ×ˢ univ
  have hρ_pos : ∀ s > 0, ∀ y : Space3, 0 < ρ s y := fun s hs y ↦
    ((isGibbsPhaseMeasure_iff Φ Φ' P_eq ν_eq Ω_dom).mp hGibbs
      (ρ s y) (u s y) (e s y) (hΩ s y hs.le)).1
  have hu_coord (β : Fin 3) : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ u s y β) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β).contDiff.comp_contDiffOn hu_c1
  let P_fn : ℝ → Space3 → ℝ := fun s y ↦ P_eq (ρ s y) (u s y) (e s y)
  have hP_fn : ContDiffOn ℝ 1 (Function.uncurry P_fn) U := hP_c1
  let E : ℝ → Space3 → ℝ := fun s y ↦ e s y / ρ s y
  have hE_c1 : ContDiffOn ℝ 1 (Function.uncurry E) U := by
    change ContDiffOn ℝ 1 (fun p : ℝ × Space3 ↦ Function.uncurry e p / Function.uncurry ρ p) U
    exact he_c1.div hρ_c1 fun p hp ↦ (hρ_pos p.1 (mem_Ioi.mp hp.1) p.2).ne'
  have hdρ_t : HasDerivAt (fun τ : ℝ ↦ ρ τ x) (fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0)) t :=
    hasDerivAt_time_of_contDiffOn hρ_c1 ht x
  have hdρ_x (α : Fin 3) : HasDerivAt (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
      (fderiv ℝ (Function.uncurry ρ) (t, x) (0, EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) :=
    hasDerivAt_space_of_contDiffOn hρ_c1 ht x α
  have hdu_t (β : Fin 3) : HasDerivAt (fun τ : ℝ ↦ u τ x β)
      (fderiv ℝ (Function.uncurry fun s y ↦ u s y β) (t, x) (1, 0)) t :=
    hasDerivAt_time_of_contDiffOn (hu_coord β) ht x
  have hdu_x (β α : Fin 3) :
      HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β)
        (fderiv ℝ (Function.uncurry fun s y ↦ u s y β) (t, x)
          (0, EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) :=
    hasDerivAt_space_of_contDiffOn (hu_coord β) ht x α
  have hde_t : HasDerivAt (fun τ : ℝ ↦ e τ x) (fderiv ℝ (Function.uncurry e) (t, x) (1, 0)) t :=
    hasDerivAt_time_of_contDiffOn he_c1 ht x
  have hde_x (α : Fin 3) : HasDerivAt (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)))
      (fderiv ℝ (Function.uncurry e) (t, x) (0, EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) :=
    hasDerivAt_space_of_contDiffOn he_c1 ht x α
  have hdP_x (α : Fin 3) :
      HasDerivAt (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)))
        (fderiv ℝ (Function.uncurry P_fn) (t, x) (0, EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) :=
    hasDerivAt_space_of_contDiffOn hP_fn ht x α
  have hdE_t : HasDerivAt (fun τ : ℝ ↦ E τ x) (fderiv ℝ (Function.uncurry E) (t, x) (1, 0)) t :=
    hasDerivAt_time_of_contDiffOn hE_c1 ht x
  have hdE_x (α : Fin 3) : HasDerivAt (fun r : ℝ ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ)))
      (fderiv ℝ (Function.uncurry E) (t, x) (0, EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) :=
    hasDerivAt_space_of_contDiffOn hE_c1 ht x α
  -- 1. Strong mass conservation
  have hmass_strong :
      CompressibleEuler.multiDMassResidual (ρ t x) (deriv (fun τ : ℝ ↦ ρ τ x) t)
        (fun α ↦ u t x α)
        (fun α ↦ deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun β α ↦ deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) =
      0 := by
    have hρu_c1 (α : Fin 3) :
        ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y * u s y α) U := by
      change ContDiffOn ℝ 1 (fun p : ℝ × Space3 ↦
        Function.uncurry ρ p * Function.uncurry (fun s y ↦ u s y α) p) U
      exact hρ_c1.mul (hu_coord α)
    have hlaw := strong_conservation_law_of_weak hρ_c1 hρu_c1
      (fun {_ _} ht₁ ht₁₂ φ hφ hφc ↦
        (localEquilibrium_weak_euler hΦ hGibbs hΩ hLE hT_meas
          ht₁.le ht₁₂ hφ hφc).1) ht x
    have hJx (α : Fin 3) :
        fderiv ℝ (Function.uncurry fun s y ↦ ρ s y * u s y α) (t, x)
          (0, EuclideanSpace.single α (1 : ℝ)) =
        deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) * u t x α +
          ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) := by
      have hd := (hdρ_x α).fun_mul (hdu_x α α)
      simp only [zero_smul, add_zero] at hd
      rw [← (hasDerivAt_space_of_contDiffOn (hρu_c1 α) ht x α).deriv, hd.deriv,
        (hdρ_x α).deriv, (hdu_x α α).deriv]
    rw [← hdρ_t.deriv] at hlaw
    rw [CompressibleEuler.multiDMassResidual_def]
    refine Eq.trans (congrArg (deriv (fun τ : ℝ ↦ ρ τ x) t + ·) ?_) hlaw
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hJx α]; ring
  -- 2. Strong conservative momentum conservation
  have hmom_strong (β : Fin 3) :
      CompressibleEuler.multiDMomentumResidual (ρ t x) (deriv (fun τ : ℝ ↦ ρ τ x) t)
        (fun α ↦ u t x α) (fun γ ↦ deriv (fun τ : ℝ ↦ u τ x γ) t)
        (fun α ↦ deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun α ↦ deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun γ α ↦ deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) γ) (0 : ℝ))
        β = 0 := by
    have hρu_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y * u s y β) U := by
      change ContDiffOn ℝ 1 (fun p : ℝ × Space3 ↦
        Function.uncurry ρ p * Function.uncurry (fun s y ↦ u s y β) p) U
      exact hρ_c1.mul (hu_coord β)
    have hflux_c1 (α : Fin 3) : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦
        ρ s y * u s y α * u s y β + (if α = β then P_fn s y else 0)) U := by
      have h0 : ContDiffOn ℝ 1 (fun p : ℝ × Space3 ↦
          Function.uncurry ρ p * Function.uncurry (fun s y ↦ u s y α) p *
            Function.uncurry (fun s y ↦ u s y β) p +
          (if α = β then Function.uncurry P_fn p else 0)) U := by
        have hp := (hρ_c1.mul (hu_coord α)).mul (hu_coord β)
        by_cases hαβ : α = β
        · subst hαβ; simpa only [↓reduceIte] using hp.add hP_fn
        · simpa only [hαβ, ↓reduceIte] using hp.add contDiffOn_const
      exact h0
    have hlaw := strong_conservation_law_of_weak hρu_c1 hflux_c1
      (fun {_ _} ht₁ ht₁₂ φ hφ hφc ↦ by
        have hm := (localEquilibrium_weak_euler hΦ hGibbs hΩ hLE hT_meas
          ht₁.le ht₁₂ hφ hφc).2.1 β
        refine hm.trans (intervalIntegral.integral_congr fun s _ ↦
          integral_congr_ae (Eventually.of_forall fun y ↦
            Finset.sum_congr rfl fun α _ ↦ ?_))
        by_cases hαβ : α = β <;> simp [hαβ, P_fn]) ht x
    have hFt_m : fderiv ℝ (Function.uncurry fun s y ↦ ρ s y * u s y β) (t, x) (1, 0) =
        deriv (fun τ : ℝ ↦ ρ τ x) t * u t x β + ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t := by
      rw [← (hasDerivAt_time_of_contDiffOn hρu_c1 ht x).deriv, (hdρ_t.fun_mul (hdu_t β)).deriv,
        ← hdρ_t.deriv, ← (hdu_t β).deriv]
    have hJx_m (α : Fin 3) :
        fderiv ℝ (Function.uncurry fun s y ↦
            ρ s y * u s y α * u s y β + (if α = β then P_fn s y else 0))
          (t, x) (0, EuclideanSpace.single α (1 : ℝ)) =
        (deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) *
            u t x β * u t x α +
          ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ) *
            u t x α +
          ρ t x * u t x β *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) +
          (if α = β then
            deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
          else 0) := by
      have hd := hasDerivAt_space_of_contDiffOn (hflux_c1 α) ht x α
      have hdd : HasDerivAt (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)) *
            u t (x + r • EuclideanSpace.single α (1 : ℝ)) α *
            u t (x + r • EuclideanSpace.single α (1 : ℝ)) β +
            (if α = β then P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)) else 0))
          ((deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) *
              u t x β * u t x α +
            ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ) *
              u t x α +
            ρ t x * u t x β *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) +
            (if α = β then
              deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
            else 0)) (0 : ℝ) := by
        have hd1 := ((hdρ_x α).fun_mul (hdu_x α α)).fun_mul (hdu_x β α)
        simp only [zero_smul, add_zero] at hd1
        have hdd' : HasDerivAt (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)) *
              u t (x + r • EuclideanSpace.single α (1 : ℝ)) α *
              u t (x + r • EuclideanSpace.single α (1 : ℝ)) β +
              (if α = β then P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)) else 0))
            (((fderiv ℝ (Function.uncurry ρ) (t, x) (0, EuclideanSpace.single α (1 : ℝ)) *
                u t x α +
              ρ t x * fderiv ℝ (Function.uncurry fun s y ↦ u s y α) (t, x)
                (0, EuclideanSpace.single α (1 : ℝ))) * u t x β +
              ρ t x * u t x α * fderiv ℝ (Function.uncurry fun s y ↦ u s y β) (t, x)
                (0, EuclideanSpace.single α (1 : ℝ))) +
              (if α = β then
                fderiv ℝ (Function.uncurry P_fn) (t, x) (0, EuclideanSpace.single α (1 : ℝ))
              else 0)) (0 : ℝ) := by
          by_cases hαβ : α = β
          · subst hαβ; simpa only [↓reduceIte] using hd1.fun_add (hdP_x α)
          · simpa only [hαβ, ↓reduceIte] using hd1.fun_add (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        refine hdd'.congr_deriv ?_
        rw [(hdρ_x α).deriv, (hdu_x α α).deriv, (hdu_x β α).deriv]
        by_cases hαβ : α = β
        · subst hαβ; simp only [↓reduceIte, (hdP_x α).deriv]; ring
        · simp only [hαβ, ↓reduceIte]; ring
      rw [← hd.deriv, hdd.deriv]
    rw [CompressibleEuler.multiDMomentumResidual_def]
    refine Eq.trans ?_ hlaw
    rw [hFt_m]
    simp_rw [hJx_m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [ite_true]
    ring
  -- 3. Advective momentum
  have hmom_adv (β : Fin 3) :
      deriv (fun τ : ℝ ↦ u τ x β) t +
        (∑ α : Fin 3, u t x α *
          deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
        deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ) / ρ t x =
      0 := by
    have hm := hmom_strong β
    rw [CompressibleEuler.multiDMomentumResidual_def] at hm
    have hmass := hmass_strong
    rw [CompressibleEuler.multiDMassResidual_def] at hmass
    have hρ0 : ρ t x ≠ 0 := (hρ_pos t ht x).ne'
    have hcomb : ρ t x * (deriv (fun τ : ℝ ↦ u τ x β) t +
          (∑ α : Fin 3, u t x α *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
          deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ) / ρ t x) =
        (deriv (fun τ : ℝ ↦ ρ τ x) t * u t x β + ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t) +
          (∑ α : Fin 3, (deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) * u t x β * u t x α +
            ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ) *
              u t x α +
            ρ t x * u t x β *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) +
          deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ) -
        u t x β * (deriv (fun τ : ℝ ↦ ρ τ x) t + ∑ α : Fin 3,
          (u t x α * deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
            ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α)
              (0 : ℝ))) := by
      rw [mul_add, mul_add, mul_div_cancel₀ _ hρ0, mul_add (u t x β),
        Finset.mul_sum, Finset.mul_sum]
      have hs : (∑ α : Fin 3, ρ t x * (u t x α *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ))) =
          (∑ α : Fin 3, (deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ) * u t x β * u t x α +
              ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ) *
                u t x α +
              ρ t x * u t x β *
                deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) -
            ∑ α : Fin 3, u t x β * (u t x α *
                deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
              ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α)
                (0 : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    rw [hm, hmass, mul_zero, sub_zero] at hcomb
    exact (mul_eq_zero.mp hcomb).resolve_left hρ0
  -- 4. Strong conservative energy equation
  have henergy_strong :
      CompressibleEuler.multiDEnergyResidual (ρ t x) (E t x) (P_fn t x)
        (deriv (fun τ : ℝ ↦ ρ τ x) t) (deriv (fun τ : ℝ ↦ E τ x) t) (fun α ↦ u t x α)
        (fun α ↦ deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun α ↦ deriv (fun r : ℝ ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun α ↦ deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun β α ↦ deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) =
      0 := by
    have heflux_c1 (α : Fin 3) :
        ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ (e s y + P_fn s y) * u s y α) U := by
      change ContDiffOn ℝ 1 (fun p : ℝ × Space3 ↦
        (Function.uncurry e p + Function.uncurry P_fn p) *
          Function.uncurry (fun s y ↦ u s y α) p) U
      exact (he_c1.add hP_fn).mul (hu_coord α)
    have hlaw := strong_conservation_law_of_weak he_c1 heflux_c1
      (fun {_ _} ht₁ ht₁₂ φ hφ hφc ↦
        (localEquilibrium_weak_euler hΦ hGibbs hΩ hLE hT_meas
          ht₁.le ht₁₂ hφ hφc).2.2) ht x
    have hρE (s : ℝ) (hs : 0 < s) (y : Space3) : ρ s y * E s y = e s y :=
      mul_div_cancel₀ _ (hρ_pos s hs y).ne'
    have hEt_e : deriv (fun τ : ℝ ↦ ρ τ x) t * E t x + ρ t x * deriv (fun τ : ℝ ↦ E τ x) t =
        deriv (fun τ : ℝ ↦ e τ x) t := by
      have h := (hdρ_t.fun_mul hdE_t).deriv
      rw [← hdρ_t.deriv, ← hdE_t.deriv] at h
      rw [← h]
      exact Filter.EventuallyEq.deriv_eq
        (Eventually.mono (Ioi_mem_nhds ht) fun τ hτ ↦ hρE τ hτ x)
    have hEx_e (α : Fin 3) :
        fderiv ℝ (Function.uncurry fun s y ↦ (e s y + P_fn s y) * u s y α) (t, x)
          (0, EuclideanSpace.single α (1 : ℝ)) =
        (deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) * E t x +
          ρ t x * deriv (fun r : ℝ ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
          deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) *
            u t x α +
          (ρ t x * E t x + P_fn t x) *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) := by
      have hd1 := hasDerivAt_space_of_contDiffOn (heflux_c1 α) ht x α
      have hdx0 := (((hdρ_x α).fun_mul (hdE_x α)).fun_add (hdP_x α)).fun_mul (hdu_x α α)
      simp only [zero_smul, add_zero] at hdx0
      have hdx : deriv (fun r : ℝ ↦ (ρ t (x + r • EuclideanSpace.single α (1 : ℝ)) *
            E t (x + r • EuclideanSpace.single α (1 : ℝ)) +
            P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) *
            u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) =
          (deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) * E t x +
              ρ t x * deriv (fun r : ℝ ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
              deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) *
              u t x α +
            (ρ t x * E t x + P_fn t x) *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) := by
        rw [hdx0.deriv, (hdρ_x α).deriv, (hdE_x α).deriv, (hdP_x α).deriv, (hdu_x α α).deriv]
      rw [← hd1.deriv, ← hdx]
      congr 1; ext r; rw [hρE t ht]
    rw [CompressibleEuler.multiDEnergyResidual_def, hEt_e, hde_t.deriv]
    refine Eq.trans (congrArg (fderiv ℝ (Function.uncurry e) (t, x) (1, 0) + ·) ?_) hlaw
    exact Finset.sum_congr rfl fun α _ ↦ (hEx_e α).symm
  -- 5. Repaired internal energy equation (1.13c)
  have hint_strong :
      deriv (fun τ : ℝ ↦ e τ x - (1 / 2 : ℝ) * ρ τ x * ‖u τ x‖ ^ 2) t +
        (∑ α : Fin 3, deriv (fun r : ℝ ↦
          (e t (x + r • EuclideanSpace.single α (1 : ℝ)) -
            (1 / 2 : ℝ) * ρ t (x + r • EuclideanSpace.single α (1 : ℝ)) *
              ‖u t (x + r • EuclideanSpace.single α (1 : ℝ))‖ ^ 2) *
          u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) +
        P_fn t x * (∑ α : Fin 3,
          deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) = 0 := by
    have hnorm_t : HasDerivAt (fun τ : ℝ ↦ ‖u τ x‖ ^ 2)
        (∑ β : Fin 3, 2 * u t x β * deriv (fun τ : ℝ ↦ u τ x β) t) t := by
      have heq : (fun τ : ℝ ↦ ‖u τ x‖ ^ 2) = fun τ ↦ ∑ β : Fin 3, (u τ x β) ^ 2 := by
        ext τ; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [heq]; refine HasDerivAt.fun_sum fun β _ ↦ ?_
      refine ((hdu_t β).fun_pow 2).congr_deriv ?_
      rw [← (hdu_t β).deriv]; ring
    have hnorm_x (α : Fin 3) :
        HasDerivAt (fun r : ℝ ↦ ‖u t (x + r • EuclideanSpace.single α (1 : ℝ))‖ ^ 2)
          (∑ β : Fin 3, 2 * u t x β *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ))
          (0 : ℝ) := by
      have heq : (fun r : ℝ ↦ ‖u t (x + r • EuclideanSpace.single α (1 : ℝ))‖ ^ 2) =
          fun r ↦ ∑ β : Fin 3, (u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) ^ 2 := by
        ext r; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [heq]; refine HasDerivAt.fun_sum fun β _ ↦ ?_
      refine ((hdu_x β α).fun_pow 2).congr_deriv ?_
      rw [← (hdu_x β α).deriv]; simp only [zero_smul, add_zero]; ring
    have hdt_int : HasDerivAt (fun τ : ℝ ↦ e τ x - (1 / 2 : ℝ) * ρ τ x * ‖u τ x‖ ^ 2)
        (deriv (fun τ : ℝ ↦ e τ x) t -
          ((1 / 2 : ℝ) * deriv (fun τ : ℝ ↦ ρ τ x) t * ‖u t x‖ ^ 2 +
            ρ t x * ∑ β : Fin 3, u t x β * deriv (fun τ : ℝ ↦ u τ x β) t)) t := by
      have hd := hde_t.fun_sub ((hdρ_t.const_mul (1 / 2 : ℝ)).fun_mul hnorm_t)
      refine hd.congr_deriv ?_
      rw [← hde_t.deriv, ← hdρ_t.deriv]
      have hs : (1 / 2 : ℝ) * ρ t x *
            (∑ β : Fin 3, 2 * u t x β * deriv (fun τ : ℝ ↦ u τ x β) t) =
          ρ t x * ∑ β : Fin 3, u t x β * deriv (fun τ : ℝ ↦ u τ x β) t := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]
    have hdx_int (α : Fin 3) : HasDerivAt (fun r : ℝ ↦
          (e t (x + r • EuclideanSpace.single α (1 : ℝ)) -
            (1 / 2 : ℝ) * ρ t (x + r • EuclideanSpace.single α (1 : ℝ)) *
              ‖u t (x + r • EuclideanSpace.single α (1 : ℝ))‖ ^ 2) *
          u t (x + r • EuclideanSpace.single α (1 : ℝ)) α)
        ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) -
          ((1 / 2 : ℝ) * deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) * ‖u t x‖ ^ 2 +
            ρ t x * ∑ β : Fin 3, u t x β *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ))) *
            u t x α +
          (e t x - (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2) *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))
        (0 : ℝ) := by
      have hd0 := (((hde_x α).fun_sub
        (((hdρ_x α).const_mul (1 / 2 : ℝ)).fun_mul (hnorm_x α))).fun_mul (hdu_x α α))
      simp only [zero_smul, add_zero] at hd0
      refine hd0.congr_deriv ?_
      rw [← (hde_x α).deriv, ← (hdρ_x α).deriv, ← (hdu_x α α).deriv]
      simp only [sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
      have hs : (∑ x_1 : Fin 3, (1 / 2 : ℝ) * ρ t x * (2 * u t x x_1 *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) x_1) 0) *
            u t x α) =
          ∑ x_1 : Fin 3, ρ t x * u t x α * (u t x x_1 *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) x_1) 0) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    have he_law : deriv (fun τ : ℝ ↦ e τ x) t + ∑ α : Fin 3,
        ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
            deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) *
            u t x α +
          (e t x + P_fn t x) *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) = 0 := by
      have hm := henergy_strong
      rw [CompressibleEuler.multiDEnergyResidual_def, mul_div_cancel₀ _ (hρ_pos t ht x).ne'] at hm
      have hEt : deriv (fun τ : ℝ ↦ ρ τ x) t * E t x +
          ρ t x * deriv (fun τ : ℝ ↦ E τ x) t = deriv (fun τ : ℝ ↦ e τ x) t := by
        have h := (hdρ_t.fun_mul hdE_t).deriv
        rw [← hdρ_t.deriv, ← hdE_t.deriv] at h
        rw [← h]
        exact Filter.EventuallyEq.deriv_eq
          (Eventually.mono (Ioi_mem_nhds ht) fun τ hτ ↦ mul_div_cancel₀ _ (hρ_pos τ hτ x).ne')
      have hEx (α : Fin 3) :
          deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) * E t x +
            ρ t x * deriv (fun r : ℝ ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) =
          deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) := by
        have h := ((hdρ_x α).fun_mul (hdE_x α)).deriv
        simp only [zero_smul, add_zero] at h
        rw [← (hdρ_x α).deriv, ← (hdE_x α).deriv] at h
        rw [← h, show (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)) *
              E t (x + r • EuclideanSpace.single α (1 : ℝ))) = fun r ↦
              e t (x + r • EuclideanSpace.single α (1 : ℝ)) from
            funext fun r ↦ mul_div_cancel₀ _ (hρ_pos t ht _).ne']
      rw [hEt] at hm; simp_rw [hEx] at hm; exact hm
    have hmass_ke : (1 / 2 : ℝ) * ‖u t x‖ ^ 2 *
        (deriv (fun τ : ℝ ↦ ρ τ x) t + ∑ α : Fin 3,
          (u t x α * deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
            ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α)
              (0 : ℝ))) = 0 := by
      have hm := hmass_strong; rw [CompressibleEuler.multiDMassResidual_def] at hm
      rw [hm, mul_zero]
    have hmom_ke : ∑ β : Fin 3, u t x β * (ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t +
        (∑ α : Fin 3, ρ t x * u t x α *
          deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
        deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ by
        have h0 : ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t +
            (∑ α : Fin 3, ρ t x * u t x α *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
            deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ) =
          ρ t x * (deriv (fun τ : ℝ ↦ u τ x β) t +
            (∑ α : Fin 3, u t x α *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
            deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ) /
              ρ t x) := by
          rw [mul_add, mul_add, mul_div_cancel₀ _ (hρ_pos t ht x).ne', Finset.mul_sum]
          congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h0, hmom_adv β, mul_zero, mul_zero]
    rw [hdt_int.deriv]; simp_rw [(hdx_int _).deriv]
    have hsub : deriv (fun τ : ℝ ↦ e τ x) t - ((1 / 2 : ℝ) * deriv (fun τ : ℝ ↦ ρ τ x) t *
          ‖u t x‖ ^ 2 +
          ρ t x * ∑ β : Fin 3, u t x β * deriv (fun τ : ℝ ↦ u τ x β) t) +
        (∑ α : Fin 3, ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) -
            ((1 / 2 : ℝ) * deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ) * ‖u t x‖ ^ 2 +
              ρ t x * ∑ β : Fin 3, u t x β *
                deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ))) *
              u t x α +
            (e t x - (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2) *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) +
        P_fn t x * ∑ α : Fin 3,
          deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) =
      (deriv (fun τ : ℝ ↦ e τ x) t + ∑ α : Fin 3,
        ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
            deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) *
            u t x α +
          (e t x + P_fn t x) *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) -
      (1 / 2 : ℝ) * ‖u t x‖ ^ 2 * (deriv (fun τ : ℝ ↦ ρ τ x) t + ∑ α : Fin 3,
        (u t x α * deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) +
          ρ t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) -
      ∑ β : Fin 3, u t x β * (ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t +
        (∑ α : Fin 3, ρ t x * u t x α *
          deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
        deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ)) := by
      have h_ut : ρ t x * ∑ β : Fin 3, u t x β * deriv (fun τ : ℝ ↦ u τ x β) t =
          ∑ β : Fin 3, u t x β * (ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_swap : (∑ α : Fin 3, (ρ t x * ∑ β : Fin 3, u t x β *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) *
            u t x α) =
          ∑ β : Fin 3, u t x β * ∑ α : Fin 3, ρ t x * u t x α *
            deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_lhs_split :
          (∑ α : Fin 3, ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) - ((1 / 2 : ℝ) * deriv (fun r : ℝ ↦ ρ t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) * ‖u t x‖ ^ 2 +
              ρ t x * ∑ β : Fin 3, u t x β *
                deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ))) *
              u t x α + (e t x - (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2) *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) +
            P_fn t x * ∑ α : Fin 3,
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) =
          (∑ α : Fin 3, (deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) * u t x α - (1 / 2 : ℝ) * deriv (fun r : ℝ ↦ ρ t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) * ‖u t x‖ ^ 2 * u t x α +
              (e t x - (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2) *
                deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) +
              P_fn t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α)
                (0 : ℝ))) -
            ∑ α : Fin 3, (ρ t x * ∑ β : Fin 3, u t x β *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) *
              u t x α := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_rhs_split :
          (∑ α : Fin 3, ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) + deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ)) * u t x α + (e t x + P_fn t x) *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) -
            (1 / 2 : ℝ) * ‖u t x‖ ^ 2 * (deriv (fun τ : ℝ ↦ ρ τ x) t + ∑ α : Fin 3,
              (u t x α * deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ) + ρ t x * deriv (fun r : ℝ ↦ u t
                  (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) -
            ∑ β : Fin 3, u t x β * (ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t +
              (∑ α : Fin 3, ρ t x * u t x α *
                deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
              deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ)) =
          (∑ α : Fin 3, ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) + deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ)) * u t x α + (e t x + P_fn t x) *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) -
              (1 / 2 : ℝ) * ‖u t x‖ ^ 2 * (u t x α * deriv (fun r : ℝ ↦ ρ t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) + ρ t x * deriv (fun r : ℝ ↦
                  u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) -
              u t x α * deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ))) -
            (1 / 2 : ℝ) * ‖u t x‖ ^ 2 * deriv (fun τ : ℝ ↦ ρ τ x) t -
            ∑ β : Fin 3, u t x β * (ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t) -
            ∑ β : Fin 3, u t x β * ∑ α : Fin 3, ρ t x * u t x α *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ) := by
        have h1 : ∑ β : Fin 3, u t x β * (ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t +
              (∑ α : Fin 3, ρ t x * u t x α *
                deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
              deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single β (1 : ℝ))) (0 : ℝ)) =
            (∑ β : Fin 3, u t x β * (ρ t x * deriv (fun τ : ℝ ↦ u τ x β) t)) +
            (∑ β : Fin 3, u t x β * ∑ α : Fin 3, ρ t x * u t x α *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) +
            ∑ α : Fin 3, u t x α *
              deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) := by
          simp only [mul_add, Finset.sum_add_distrib]
        rw [mul_add ((1 / 2 : ℝ) * ‖u t x‖ ^ 2), Finset.mul_sum, h1]
        have h2 : (∑ α : Fin 3, ((deriv (fun r : ℝ ↦ e t
              (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) + deriv (fun r : ℝ ↦ P_fn t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) * u t x α +
              (e t x + P_fn t x) * deriv (fun r : ℝ ↦ u t
                (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) -
            (∑ α : Fin 3, (1 / 2 : ℝ) * ‖u t x‖ ^ 2 * (u t x α * deriv (fun r : ℝ ↦ ρ t
              (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) + ρ t x * deriv (fun r : ℝ ↦
                u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ))) -
            ∑ α : Fin 3, u t x α *
              deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) =
            ∑ α : Fin 3, ((deriv (fun r : ℝ ↦ e t
              (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) + deriv (fun r : ℝ ↦ P_fn t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) * u t x α +
              (e t x + P_fn t x) * deriv (fun r : ℝ ↦ u t
                (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) -
              (1 / 2 : ℝ) * ‖u t x‖ ^ 2 * (u t x α * deriv (fun r : ℝ ↦ ρ t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) + ρ t x * deriv (fun r : ℝ ↦
                  u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) -
              u t x α *
                deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        rw [← h2]; ring
      have h_single_eq :
          (∑ α : Fin 3, (deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) * u t x α - (1 / 2 : ℝ) * deriv (fun r : ℝ ↦ ρ t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) * ‖u t x‖ ^ 2 * u t x α +
              (e t x - (1 / 2 : ℝ) * ρ t x * ‖u t x‖ ^ 2) *
                deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) +
              P_fn t x * deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α)
                (0 : ℝ))) =
          ∑ α : Fin 3, ((deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)))
              (0 : ℝ) + deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ)) * u t x α + (e t x + P_fn t x) *
              deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ) -
              (1 / 2 : ℝ) * ‖u t x‖ ^ 2 * (u t x α * deriv (fun r : ℝ ↦ ρ t
                (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ) + ρ t x * deriv (fun r : ℝ ↦
                  u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) -
              u t x α * deriv (fun r : ℝ ↦ P_fn t (x + r • EuclideanSpace.single α (1 : ℝ)))
                (0 : ℝ)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [add_assoc _ (∑ α : Fin 3, _) _, h_lhs_split, h_ut, h_swap, h_single_eq]
      conv_rhs => rw [add_sub_assoc, add_sub_assoc, h_rhs_split]
      ring
    rw [hsub, he_law, hmass_ke, hmom_ke, sub_zero, sub_zero]
  refine ⟨hmass_strong, hmom_strong, hmom_adv, henergy_strong, ?_⟩
  dsimp only; exact hint_strong

/-- Named alias for Theorem 1.1 (`localEquilibrium_strong_euler`). -/
alias theorem_1_1_euler_closure := localEquilibrium_strong_euler

/-! ### 3. Counterexample to Printed `(1.13c)` on Total Energy `e` -/

/-- Explicit `C^∞` compressible Euler solution (`ρ = 1`, `u = (1 + t, 0, 0)`,
`P_eq = 10 - x₀ + t + t² / 2`, `e = (1 / 2)(1 + t)² + (3 / 2) P_eq`) with genuine `γ = 5 / 3`
ideal-gas EOS: conservative mass, momentum, and total-energy residuals all vanish identically,
yet printed `(1.13c)` on total energy `e` (`∂_t e + ∇·(e u) + P_eq ∇·u`) equals `1 + t ≠ 0`
at `(t, x) = (1, 0)`. -/
theorem errata_1_13c_counterexample :
    let ρ : ℝ → Space3 → ℝ := fun _ _ ↦ 1
    let u : ℝ → Space3 → Space3 := fun t _ ↦ (1 + t) • EuclideanSpace.single 0 (1 : ℝ)
    let P_eq : ℝ → Space3 → ℝ → ℝ :=
      fun ρ₀ u₀ e₀ ↦ (2 / 3 : ℝ) * (e₀ - (1 / 2 : ℝ) * ρ₀ * ‖u₀‖ ^ 2)
    let e : ℝ → Space3 → ℝ := fun t x ↦
      (1 / 2 : ℝ) * (1 + t) ^ 2 + (3 / 2 : ℝ) * (10 - x 0 + t + t ^ 2 / 2)
    (∀ t x, 0 < ρ t x) ∧
    (∀ t x, 0 ≤ t → ‖x‖ < 2 → 0 < P_eq (ρ t x) (u t x) (e t x)) ∧
    (∀ t x,
      CompressibleEuler.multiDMassResidual (ρ t x) (deriv (fun τ : ℝ ↦ ρ τ x) t)
        (fun α ↦ u t x α)
        (fun α ↦ deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun β α ↦ deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)) =
        0) ∧
    (∀ t x (β : Fin 3),
      CompressibleEuler.multiDMomentumResidual (ρ t x) (deriv (fun τ : ℝ ↦ ρ τ x) t)
        (fun α ↦ u t x α) (fun γ ↦ deriv (fun τ : ℝ ↦ u τ x γ) t)
        (fun α ↦ deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun α ↦ deriv (fun r : ℝ ↦ P_eq (ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
          (u t (x + r • EuclideanSpace.single α (1 : ℝ)))
          (e t (x + r • EuclideanSpace.single α (1 : ℝ)))) (0 : ℝ))
        (fun γ α ↦ deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) γ) (0 : ℝ))
        β = 0) ∧
    (∀ t x,
      CompressibleEuler.multiDEnergyResidual (ρ t x) (e t x / ρ t x)
        (P_eq (ρ t x) (u t x) (e t x))
        (deriv (fun τ : ℝ ↦ ρ τ x) t) (deriv (fun τ : ℝ ↦ e τ x / ρ τ x) t) (fun α ↦ u t x α)
        (fun α ↦ deriv (fun r : ℝ ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun α ↦ deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)) /
          ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ))
        (fun α ↦ deriv (fun r : ℝ ↦ P_eq (ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
          (u t (x + r • EuclideanSpace.single α (1 : ℝ)))
          (e t (x + r • EuclideanSpace.single α (1 : ℝ)))) (0 : ℝ))
        (fun γ α ↦ deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) γ) (0 : ℝ)) =
        0) ∧
    (let t : ℝ := 1
     let x : Space3 := 0
     deriv (fun τ : ℝ ↦ e τ x) t +
       (∑ α : Fin 3, deriv (fun r : ℝ ↦ e t (x + r • EuclideanSpace.single α (1 : ℝ)) *
         u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) +
       P_eq (ρ t x) (u t x) (e t x) *
         (∑ α : Fin 3,
           deriv (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)) ≠
       0) := by
  dsimp only
  have hu_norm (t : ℝ) :
      ‖(1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = (1 + t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [PiLp.smul_apply, smul_eq_mul, sq_abs]
  have hP_eval (t : ℝ) (x : Space3) :
      (2 / 3 : ℝ) * (((1 / 2 : ℝ) * (1 + t) ^ 2 + (3 / 2 : ℝ) * (10 - x 0 + t + t ^ 2 / 2)) -
        (1 / 2 : ℝ) * 1 * ‖(1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2) =
      10 - x 0 + t + t ^ 2 / 2 := by
    rw [hu_norm t]; ring
  have hde_t (t : ℝ) (x : Space3) :
      deriv (fun τ : ℝ ↦ (1 / 2 : ℝ) * (1 + τ) ^ 2 +
          (3 / 2 : ℝ) * (10 - x 0 + τ + τ ^ 2 / 2)) t =
        (1 + t) + (3 / 2 : ℝ) * (1 + t) := by
    have heq : (fun τ : ℝ ↦ (1 / 2 : ℝ) * (1 + τ) ^ 2 +
          (3 / 2 : ℝ) * (10 - x 0 + τ + τ ^ 2 / 2)) =
        fun τ : ℝ ↦ 31 / 2 - (3 / 2 : ℝ) * x 0 + (5 / 2 : ℝ) * τ + (5 / 4 : ℝ) * τ ^ 2 := by
      ext τ; ring
    rw [heq]
    have hd : HasDerivAt (fun τ : ℝ ↦ 31 / 2 - (3 / 2 : ℝ) * x 0 + (5 / 2 : ℝ) * τ +
          (5 / 4 : ℝ) * τ ^ 2) ((1 + t) + (3 / 2 : ℝ) * (1 + t)) t := by
      have d1 := ((hasDerivAt_const t (31 / 2 - (3 / 2 : ℝ) * x 0)).fun_add
        ((hasDerivAt_id t).const_mul (5 / 2 : ℝ))).fun_add
        (((hasDerivAt_id t).pow 2).const_mul (5 / 4 : ℝ))
      refine d1.congr_deriv ?_; norm_num; ring
    exact hd.deriv
  have hde_x (t : ℝ) (x : Space3) (α : Fin 3) :
      deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * (1 + t) ^ 2 +
          (3 / 2 : ℝ) * (10 - (x + r • EuclideanSpace.single α (1 : ℝ)) 0 + t + t ^ 2 / 2))
        (0 : ℝ) = if α = 0 then -(3 / 2 : ℝ) else 0 := by
    have heq : (fun r : ℝ ↦ (1 / 2 : ℝ) * (1 + t) ^ 2 +
          (3 / 2 : ℝ) * (10 - (x + r • EuclideanSpace.single α (1 : ℝ)) 0 + t + t ^ 2 / 2)) =
        fun r ↦ ((1 / 2 : ℝ) * (1 + t) ^ 2 + (3 / 2 : ℝ) * (10 - x 0 + t + t ^ 2 / 2)) +
          (if α = 0 then -(3 / 2 : ℝ) else 0) * r := by
      ext r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, eq_comm]
      split_ifs <;> ring
    rw [heq]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul _).const_add _ |>.congr_deriv (mul_one _)).deriv
  have hdP_x (t : ℝ) (x : Space3) (α : Fin 3) :
      deriv (fun r : ℝ ↦ (2 / 3 : ℝ) *
          (((1 / 2 : ℝ) * (1 + t) ^ 2 +
              (3 / 2 : ℝ) * (10 - (x + r • EuclideanSpace.single α (1 : ℝ)) 0 + t + t ^ 2 / 2)) -
            (1 / 2 : ℝ) * 1 * ‖(1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2))
        (0 : ℝ) = if α = 0 then -1 else 0 := by
    simp_rw [hP_eval]
    have heq : (fun r : ℝ ↦ 10 - (x + r • EuclideanSpace.single α (1 : ℝ)) 0 + t + t ^ 2 / 2) =
        fun r ↦ (10 - x 0 + t + t ^ 2 / 2) + (if α = 0 then (-1 : ℝ) else 0) * r := by
      ext r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, eq_comm]
      split_ifs <;> ring
    rw [heq]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul _).const_add _ |>.congr_deriv (mul_one _)).deriv
  have hdu_t (t : ℝ) (γ : Fin 3) :
      deriv (fun τ : ℝ ↦ ((1 + τ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) γ) t =
        if γ = 0 then 1 else 0 := by
    have h0 : (fun τ : ℝ ↦ ((1 + τ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) γ) =
        fun τ ↦ (if γ = 0 then (1 : ℝ) else 0) + (if γ = 0 then 1 else 0) * τ := by
      ext τ; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs <;> ring
    rw [h0]
    exact (((hasDerivAt_id t).const_mul _).const_add _ |>.congr_deriv (mul_one _)).deriv
  refine ⟨fun _ _ ↦ zero_lt_one, fun t x ht hx ↦ ?_, fun t x ↦ ?_, fun t x β ↦ ?_,
    fun t x ↦ ?_, ?_⟩
  · rw [hP_eval t x]
    have hx0 : x 0 < 2 := by
      have h := (PiLp.norm_apply_le x 0).trans_lt hx
      rw [Real.norm_eq_abs] at h; linarith [abs_lt.mp h]
    nlinarith [sq_nonneg t]
  · rw [CompressibleEuler.multiDMassResidual_def]; simp
  · rw [CompressibleEuler.multiDMomentumResidual_def]
    simp_rw [deriv_const, hdu_t, hdP_x, zero_mul, one_mul, zero_add, Fin.sum_univ_three]
    have hu0 : ((1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 + t := by simp
    have hu1 : ((1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = 0 := by simp
    have hu2 : ((1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
    fin_cases β <;> simp [hu0, hu1, hu2]
  · rw [CompressibleEuler.multiDEnergyResidual_def]
    simp only [div_one]
    rw [hP_eval]
    simp_rw [deriv_const, hde_t, hde_x, hdP_x, zero_mul, one_mul, zero_add]
    rw [Fin.sum_univ_three]
    have hu0 : ((1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 + t := by simp
    have hu1 : ((1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = 0 := by simp
    have hu2 : ((1 + t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
    simp [hu0, hu1, hu2]; ring
  · rw [hde_t 1 0, Fin.sum_univ_three]
    have hdu_c : ∀ α : Fin 3,
        deriv (fun r : ℝ ↦ ((1 + (1 : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) α)
          (0 : ℝ) = 0 := fun _ ↦ deriv_const _ _
    simp_rw [hdu_c, Finset.sum_const_zero, mul_zero, add_zero]
    have h0 : deriv (fun r : ℝ ↦ ((1 / 2 : ℝ) * (1 + (1 : ℝ)) ^ 2 +
          (3 / 2 : ℝ) * (10 - (0 + r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 + 1 +
            (1 : ℝ) ^ 2 / 2)) *
        ((1 + (1 : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) (0 : ℝ) = -3 := by
      have ha : (fun r : ℝ ↦ ((1 / 2 : ℝ) * (1 + (1 : ℝ)) ^ 2 +
            (3 / 2 : ℝ) * (10 - (0 + r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 + 1 +
              (1 : ℝ) ^ 2 / 2)) *
          ((1 + (1 : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) =
          fun r ↦ 77 / 2 - 3 * r := by
        ext r; simp [PiLp.smul_apply, smul_eq_mul]; ring
      rw [ha]
      exact ((hasDerivAt_const (0 : ℝ) (77 / 2 : ℝ)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_mul 3) |>.congr_deriv (by ring)).deriv
    have h1 : deriv (fun r : ℝ ↦ ((1 / 2 : ℝ) * (1 + (1 : ℝ)) ^ 2 +
          (3 / 2 : ℝ) * (10 - (0 + r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 + 1 +
            (1 : ℝ) ^ 2 / 2)) *
        ((1 + (1 : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) (0 : ℝ) = 0 := by
      have ha : (fun r : ℝ ↦ ((1 / 2 : ℝ) * (1 + (1 : ℝ)) ^ 2 +
            (3 / 2 : ℝ) * (10 - (0 + r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 + 1 +
              (1 : ℝ) ^ 2 / 2)) *
          ((1 + (1 : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) = fun _ ↦ 0 := by
        ext r; simp
      rw [ha, deriv_const]
    have h2 : deriv (fun r : ℝ ↦ ((1 / 2 : ℝ) * (1 + (1 : ℝ)) ^ 2 +
          (3 / 2 : ℝ) * (10 - (0 + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 + 1 +
            (1 : ℝ) ^ 2 / 2)) *
        ((1 + (1 : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) (0 : ℝ) = 0 := by
      have ha : (fun r : ℝ ↦ ((1 / 2 : ℝ) * (1 + (1 : ℝ)) ^ 2 +
            (3 / 2 : ℝ) * (10 - (0 + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 + 1 +
              (1 : ℝ) ^ 2 / 2)) *
          ((1 + (1 : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) = fun _ ↦ 0 := by
        ext r; simp
      rw [ha, deriv_const]
    rw [h0, h1, h2]; norm_num

end Papers.arxiv_2608_10612
