module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_19688.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Lagrange-d'Alembert Principle and Type-I Generating Functions

Continuous variational foundations for forced Hamiltonian systems on cotangent phase space
`PhaseSpace n` under standard Lean axioms: continuous phase-space action and the continuous
Lagrange-d'Alembert variational principle (`↔`), Type-I generating functions and exact discrete
forces, exact boundary momentum-force equations, and an explicit arbitrary-dimension forced
particle realization.

## Main declarations

- **Continuous Lagrange-d'Alembert principle**: `phaseAction`, `phaseAction_eq_integral_deriv`,
  `IsForcedHamiltonianTrajectory`, `hasDerivAt_phaseAction_variation`,
  `isForcedHamiltonianTrajectory_iff_variational`,
  `isForcedHamiltonianTrajectory_iff_deriv_phaseAction`.
- **Type-I generating function and exact discrete forces**: `typeIGeneratingFun`,
  `exactDiscreteForcePlus`, `exactDiscreteForceMinus`, `inner_exactDiscreteForcePlus`,
  `inner_exactDiscreteForceMinus`, `inner_exactDiscreteForcePlus_of_contDiffOn`,
  `inner_exactDiscreteForceMinus_of_contDiffOn`,
  `eq_neg_gradVec_typeIGeneratingFun_sub_exactDiscreteForceMinus`,
  `eq_gradVec_typeIGeneratingFun_add_exactDiscreteForcePlus`,
  `exists_forcedFreeParticle_typeIGeneratingFun`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`):
- `\label{eq: Phase space action functional}`, `\label{eq: Lagrange-d'Alembert principle}`:
  `phaseAction`, `IsForcedHamiltonianTrajectory`, `hasDerivAt_phaseAction_variation`,
  `isForcedHamiltonianTrajectory_iff_variational`,
  `isForcedHamiltonianTrajectory_iff_deriv_phaseAction`.
- `\label{eq: Generating function and exact discrete forces}`,
  `\label{eq: Lagrange-d'Alembert flow via generating function and forces}`:
  `typeIGeneratingFun`, `exactDiscreteForcePlus`, `exactDiscreteForceMinus`,
  `inner_exactDiscreteForcePlus`, `inner_exactDiscreteForceMinus`,
  `eq_neg_gradVec_typeIGeneratingFun_sub_exactDiscreteForceMinus`,
  `eq_gradVec_typeIGeneratingFun_add_exactDiscreteForcePlus`.

## Formalization Notes

None.
-/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace Interval
namespace Papers.arxiv_2608_19688

section CalculusHelpers
variable {E F G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma hasFDerivAt_prodMk_left (x : E) (y : F) :
    HasFDerivAt (fun x' : E ↦ (x', y)) (ContinuousLinearMap.inl ℝ E F) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)

private lemma hasFDerivAt_prodMk_right (x : E) (y : F) :
    HasFDerivAt (fun y' : F ↦ (x, y')) (ContinuousLinearMap.inr ℝ E F) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)

private lemma hasDerivAt_prod {u : ℝ → E} {v : ℝ → F} {u' : E} {v' : F} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ (u τ, v τ)) (u', v') t := by
  convert (hu.hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt using 1; simp

private lemma hasFDerivAt_comp {g : F → G} {g' : F →L[ℝ] G} {f : E → F} {f' : E →L[ℝ] F}
    {x : E} {y : F} (hg : HasFDerivAt g g' y) (hf : HasFDerivAt f f' x) (hy : y = f x := by rfl) :
    HasFDerivAt (fun x' ↦ g (f x')) (g'.comp f') x := by subst hy; exact hg.comp x hf

private lemma contOn_inner {n : ℕ} {s : Set ℝ} {u v : ℝ → ConfigSpace n}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ ⟪u t, v t⟫_ℝ) s := ContinuousOn.inner (𝕜 := ℝ) hu hv

omit [NormedSpace ℝ E] in
private lemma intervalInt_of_contOn {ta tb : ℝ} (hab : ta ≤ tb) {g : ℝ → E}
    (hg : ContinuousOn g (Set.Icc ta tb)) : IntervalIntegrable g volume ta tb :=
  (hg.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable

private lemma hasFDerivAt_slice_of_contDiffOn {U : Set E} (hU : IsOpen U) {s : Set P}
    {Φ : E × P → F} (hΦ : ContDiffOn ℝ 1 Φ (U ×ˢ s)) {x : E} (hx : x ∈ U) {t : P} (ht : t ∈ s) :
    HasFDerivAt (fun y ↦ Φ (y, t))
      ((fderivWithin ℝ Φ (U ×ˢ s) (x, t)).comp (ContinuousLinearMap.inl ℝ E P)) x :=
  ((hΦ (x, t) ⟨hx, ht⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp_hasFDerivAt
    x (hasFDerivAt_prodMk_left x t)
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ Set.mem_prod.mpr ⟨hy, ht⟩)

private lemma continuousOn_fderiv_slice {U : Set E} (hU : IsOpen U) {ta tb : ℝ} (hab : ta < tb)
    {Φ : E × ℝ → F} (hΦ : ContDiffOn ℝ 1 Φ (U ×ˢ Set.Icc ta tb)) {x : E} (hx : x ∈ U) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ Φ (y, t)) x) (Set.Icc ta tb) := by
  let ι := ContinuousLinearMap.inl ℝ E ℝ
  have hWs : UniqueDiffOn ℝ (U ×ˢ Set.Icc ta tb) := hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  refine (((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip ι).continuous.comp_continuousOn
    ((hΦ.continuousOn_fderivWithin hWs le_rfl).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hx, ht⟩)).congr fun t ht ↦ ?_
  have hsl : fderiv ℝ (fun y ↦ Φ (y, t)) x = _ :=
    (hasFDerivAt_slice_of_contDiffOn hU hΦ hx ht).fderiv
  rw [hsl]; rfl

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + (ε * ε) * c₂) c₁ 0 := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ ε) 1 0 := hasDerivAt_id 0
  convert ((hlin.mul_const c₁).const_add c₀).add ((hlin.mul hlin).mul_const c₂) using 1; ring
end CalculusHelpers

/-! ### 1. Continuous Phase-Space Action & Lagrange-d'Alembert Principle -/

section ContinuousLagrangeDAlembert
/-- Continuous phase-space action functional
$\mathcal{B}[q, p] = \int_{t_a}^{t_b} (\langle p(t), \dot q(t)\rangle - H(q(t), p(t), t))\,dt$. -/
noncomputable def phaseAction {n : ℕ} (H : PhaseSpace n × ℝ → ℝ) (ta tb : ℝ)
    (γ : ℝ → PhaseSpace n) : ℝ :=
  ∫ t in ta..tb, (⟪(γ t).2, derivWithin (Prod.fst ∘ γ) (Set.Icc ta tb) t⟫_ℝ - H (γ t, t))

theorem phaseAction_def {n : ℕ} (H : PhaseSpace n × ℝ → ℝ) (ta tb : ℝ) (γ : ℝ → PhaseSpace n) :
    phaseAction H ta tb γ =
      ∫ t in ta..tb, (⟪(γ t).2, derivWithin (Prod.fst ∘ γ) (Set.Icc ta tb) t⟫_ℝ - H (γ t, t)) :=
  rfl

/-- For `ta ≤ tb`, `phaseAction` equals the interval integral formulated with `deriv`. -/
theorem phaseAction_eq_integral_deriv {n : ℕ} (H : PhaseSpace n × ℝ → ℝ) {ta tb : ℝ}
    (hab : ta ≤ tb) (γ : ℝ → PhaseSpace n) :
    phaseAction H ta tb γ = ∫ t in ta..tb, (⟪(γ t).2, deriv (Prod.fst ∘ γ) t⟫_ℝ - H (γ t, t)) := by
  rcases hab.lt_or_eq with hlt | rfl
  · rw [phaseAction_def]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ tb)] with t hne ht
    rw [Set.uIoc_of_le hlt.le] at ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 hne))]
  · rw [phaseAction_def, intervalIntegral.integral_same, intervalIntegral.integral_same]

/-- Predicate that `γ : ℝ → PhaseSpace n` solves the forced Hamiltonian equations on `[ta, tb]`. -/
def IsForcedHamiltonianTrajectory {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (ta tb : ℝ) (γ : ℝ → PhaseSpace n) : Prop :=
  ∀ t ∈ Set.Icc ta tb, HasDerivWithinAt γ (forcedHamiltonianVecField H f (γ t) t) (Set.Icc ta tb) t

@[simp, grind =] theorem isForcedHamiltonianTrajectory_iff {n : ℕ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} {γ : ℝ → PhaseSpace n} :
    IsForcedHamiltonianTrajectory H f ta tb γ ↔ ∀ t ∈ Set.Icc ta tb,
      HasDerivWithinAt γ (forcedHamiltonianVecField H f (γ t) t) (Set.Icc ta tb) t := Iff.rfl

/-- Every forced Hamiltonian trajectory on `[ta, tb]` is continuous on `[ta, tb]`. -/
theorem IsForcedHamiltonianTrajectory.continuousOn {n : ℕ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} {γ : ℝ → PhaseSpace n}
    (hγ : IsForcedHamiltonianTrajectory H f ta tb γ) : ContinuousOn γ (Set.Icc ta tb) :=
  fun t ht ↦ (hγ t ht).continuousWithinAt

private lemma fderivWithin_H_apply_gradVec {n : ℕ} {H : PhaseSpace n × ℝ → ℝ} {ta tb : ℝ}
    (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb)) {z δz : PhaseSpace n} {t : ℝ}
    (ht : t ∈ Set.Icc ta tb) :
    fderivWithin ℝ H (Set.univ ×ˢ Set.Icc ta tb) (z, t) (δz, 0) =
      ⟪gradVec (fun q ↦ H ((q, z.2), t)) z.1, δz.1⟫_ℝ +
        ⟪gradVec (fun p ↦ H ((z.1, p), t)) z.2, δz.2⟫_ℝ := by
  have hsl := hasFDerivAt_slice_of_contDiffOn isOpen_univ hH (Set.mem_univ z) ht
  have hq := (hasFDerivAt_comp hsl (hasFDerivAt_prodMk_left z.1 z.2)).fderiv
  have hp := (hasFDerivAt_comp hsl (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  rw [inner_gradVec_left, inner_gradVec_left, hq, hp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1; ext <;> simp

private lemma continuousOn_gradVec_H {n : ℕ} {H : PhaseSpace n × ℝ → ℝ} {ta tb : ℝ}
    (hab : ta < tb) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb)) :
    ContinuousOn (fun x : PhaseSpace n × ℝ ↦ gradVec (fun q ↦ H ((q, x.1.2), x.2)) x.1.1)
      (Set.univ ×ˢ Set.Icc ta tb) ∧
    ContinuousOn (fun x : PhaseSpace n × ℝ ↦ gradVec (fun p ↦ H ((x.1.1, p), x.2)) x.1.2)
      (Set.univ ×ˢ Set.Icc ta tb) := by
  have hd := hH.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)) le_rfl
  let dual := (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.toLinearIsometry
    |>.toContinuousLinearMap
  let ιq := (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ).comp
    (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n))
  let ιp := (ContinuousLinearMap.inl ℝ (PhaseSpace n) ℝ).comp
    (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n))
  refine ⟨((dual.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip ιq)).continuous.comp_continuousOn
      hd).congr fun x hx ↦ ext_inner_right ℝ fun v ↦ ?_,
    ((dual.comp ((ContinuousLinearMap.compL ℝ _ _ ℝ).flip ιp)).continuous.comp_continuousOn
      hd).congr fun x hx ↦ ext_inner_right ℝ fun v ↦ ?_⟩
  · simpa [dual, ιq] using (fderivWithin_H_apply_gradVec hH hx.2 (z := x.1) (δz := (v, 0))).symm
  · simpa [dual, ιp] using (fderivWithin_H_apply_gradVec hH hx.2 (z := x.1) (δz := (0, v))).symm

private lemma integral_inner_derivWithin_by_parts {n : ℕ} {ta tb : ℝ} (hab : ta < tb)
    {u v : ℝ → ConfigSpace n} (hu : ContDiffOn ℝ 1 u (Set.Icc ta tb))
    (hv : ContDiffOn ℝ 1 v (Set.Icc ta tb)) :
    (∫ t in ta..tb, ⟪u t, derivWithin v (Set.Icc ta tb) t⟫_ℝ) =
      ⟪u tb, v tb⟫_ℝ - ⟪u ta, v ta⟫_ℝ -
        ∫ t in ta..tb, ⟪derivWithin u (Set.Icc ta tb) t, v t⟫_ℝ := by
  let s := Set.Icc ta tb
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hint₁ := intervalInt_of_contOn hab.le
    (contOn_inner hu.continuousOn (hv.continuousOn_derivWithin hs le_rfl))
  have hint₂ := intervalInt_of_contOn hab.le
    (contOn_inner (hu.continuousOn_derivWithin hs le_rfl) hv.continuousOn)
  have hftc : (∫ t in ta..tb, (⟪u t, derivWithin v s t⟫_ℝ + ⟪derivWithin u s t, v t⟫_ℝ)) =
      ⟪u tb, v tb⟫_ℝ - ⟪u ta, v ta⟫_ℝ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (contOn_inner hu.continuousOn hv.continuousOn) (fun t ht ↦ ?_) (hint₁.add hint₂)
    have hnhds : s ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    exact ((((hu t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt
      one_ne_zero).hasDerivWithinAt).hasDerivAt hnhds).inner ℝ
      ((((hv t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt
      one_ne_zero).hasDerivWithinAt).hasDerivAt hnhds)
  rw [intervalIntegral.integral_add hint₁ hint₂] at hftc; linarith

private lemma continuousOn_eq_zero_of_integral_inner_eq_zero {n : ℕ} {ta tb : ℝ} (hab : ta < tb)
    {g : ℝ → ConfigSpace n} (hg : ContinuousOn g (Set.Icc ta tb))
    (hvar : ∀ δu : ℝ → ConfigSpace n, ContDiffOn ℝ 1 δu (Set.Icc ta tb) →
      δu ta = 0 → δu tb = 0 → (∫ t in ta..tb, ⟪g t, δu t⟫_ℝ) = 0) :
    ∀ t ∈ Set.Icc ta tb, g t = 0 := by
  have hioo : Set.EqOn g 0 (Set.Ioo ta tb) := fun t₀ ht₀ ↦ by
    by_contra hne
    have hc : 0 < ‖g t₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hcont_at : ContinuousAt (fun t ↦ ⟪g t, g t₀⟫_ℝ) t₀ :=
      (contOn_inner hg continuousOn_const).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have hgt : ‖g t₀‖ ^ 2 / 2 < ⟪g t₀, g t₀⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; linarith
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp (hcont_at.eventually (lt_mem_nhds hgt))
    let δ := min δ₁ (min (t₀ - ta) (tb - t₀))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    let φ : ContDiffBump t₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    let δu : ℝ → ConfigSpace n := fun t ↦ φ t • g t₀
    have hta : δu ta = 0 := by
      have hd : φ.rOut ≤ dist ta t₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀.1), neg_sub]
        exact (min_le_right _ _).trans (min_le_left _ _)
      simp [δu, φ.zero_of_le_dist hd]
    have htb : δu tb = 0 := by
      have hd : φ.rOut ≤ dist tb t₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀.2)]
        exact (min_le_right _ _).trans (min_le_right _ _)
      simp [δu, φ.zero_of_le_dist hd]
    have hzero := hvar δu (((φ.contDiff (n := 1)).smul contDiff_const).contDiffOn) hta htb
    let w : ℝ → ℝ := fun t ↦ φ t * ⟪g t, g t₀⟫_ℝ
    have hw_eq : (∫ t in ta..tb, ⟪g t, δu t⟫_ℝ) = ∫ t in ta..tb, w t :=
      intervalIntegral.integral_congr fun _ _ ↦ by simp [δu, w, inner_smul_right]
    have hw_int := intervalInt_of_contOn hab.le
      (φ.continuous.continuousOn.mul (contOn_inner hg (continuousOn_const (c := g t₀))))
    have hw_nonneg : 0 ≤ᵐ[volume.restrict (Ι ta tb)] w := by
      rw [Filter.EventuallyLE, Set.uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t _ ↦ ?_
      by_cases hd : dist t t₀ < δ
      · exact mul_nonneg φ.nonneg
          ((half_pos hc).le.trans (hball (lt_of_lt_of_le hd (min_le_left _ _))).le)
      · rw [not_lt] at hd; simp [w, φ.zero_of_le_dist hd]
    have hw_pos : 0 < ∫ t in ta..tb, w t := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hw_nonneg hw_int]
      refine ⟨hab, ?_⟩
      have hsub : Set.Ioo (t₀ - δ / 2) (t₀ + δ / 2) ⊆ Function.support w ∩ Set.Ioc ta tb := by
        intro t ht
        have hd_half : dist t t₀ ≤ δ / 2 := by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
        have hpos_w : 0 < w t := by
          rw [show w t = φ t * ⟪g t, g t₀⟫_ℝ from rfl,
            φ.one_of_mem_closedBall (Metric.mem_closedBall.mpr hd_half), one_mul]
          exact (half_pos hc).trans
            (hball ((lt_of_le_of_lt hd_half (half_lt_self hδ)).trans_le (min_le_left _ _)))
        have hta_le : δ ≤ t₀ - ta := (min_le_right _ _).trans (min_le_left _ _)
        have htb_le : δ ≤ tb - t₀ := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨Function.mem_support.mpr hpos_w.ne', ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      exact ((Measure.measure_Ioo_pos _).mpr (by linarith)).trans_le (measure_mono hsub)
    linarith [hzero, hw_eq]
  exact hioo.of_subset_closure hg continuousOn_const Set.Ioo_subset_Icc_self
    (closure_Ioo hab.ne).ge

/-- First variation of `phaseAction` along arbitrary $C^1$ perturbations `(δq, δp)` on `[ta, tb]`
(`ta < tb`). -/
theorem hasDerivAt_phaseAction_variation {n : ℕ} {H : PhaseSpace n × ℝ → ℝ} {ta tb : ℝ}
    {γ : ℝ → PhaseSpace n} (hab : ta < tb) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb))
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc ta tb)) {δq δp : ℝ → ConfigSpace n}
    (hδq : ContDiffOn ℝ 1 δq (Set.Icc ta tb)) (hδp : ContDiffOn ℝ 1 δp (Set.Icc ta tb)) :
    HasDerivAt
      (fun ε : ℝ ↦ phaseAction H ta tb (fun t ↦ ((γ t).1 + ε • δq t, (γ t).2 + ε • δp t)))
      (∫ t in ta..tb,
        (⟪(γ t).2, derivWithin δq (Set.Icc ta tb) t⟫_ℝ +
          ⟪δp t, derivWithin (Prod.fst ∘ γ) (Set.Icc ta tb) t⟫_ℝ -
          (⟪gradVec (fun q ↦ H ((q, (γ t).2), t)) (γ t).1, δq t⟫_ℝ +
            ⟪gradVec (fun p ↦ H (((γ t).1, p), t)) (γ t).2, δp t⟫_ℝ))) 0 := by
  let s := Set.Icc ta tb
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hq : ContDiffOn ℝ 1 (Prod.fst ∘ γ) s := contDiff_fst.comp_contDiffOn hγ
  have hp : ContDiffOn ℝ 1 (Prod.snd ∘ γ) s := contDiff_snd.comp_contDiffOn hγ
  let q' := derivWithin (Prod.fst ∘ γ) s; let δq' := derivWithin δq s
  have hq'_c : ContinuousOn q' s := hq.continuousOn_derivWithin hs le_rfl
  have hδq'_c : ContinuousOn δq' s := hδq.continuousOn_derivWithin hs le_rfl
  let g : ℝ → ℝ → ℝ := fun ε t ↦ H (((γ t).1 + ε • δq t, (γ t).2 + ε • δp t), t)
  have hg_s : ContDiffOn ℝ 1 g.uncurry (Set.univ ×ˢ s) := by
    have hqm : ContDiffOn ℝ 1 (fun x : ℝ × ℝ ↦ (γ x.2).1 + x.1 • δq x.2) (Set.univ ×ˢ s) :=
      (hq.comp contDiff_snd.contDiffOn fun _ (hx : _ ∈ Set.univ ×ˢ s) ↦ hx.2).add
        (contDiff_fst.contDiffOn.smul
          (hδq.comp contDiff_snd.contDiffOn fun _ (hx : _ ∈ Set.univ ×ˢ s) ↦ hx.2))
    have hpm : ContDiffOn ℝ 1 (fun x : ℝ × ℝ ↦ (γ x.2).2 + x.1 • δp x.2) (Set.univ ×ˢ s) :=
      (hp.comp contDiff_snd.contDiffOn fun _ (hx : _ ∈ Set.univ ×ˢ s) ↦ hx.2).add
        (contDiff_fst.contDiffOn.smul
          (hδp.comp contDiff_snd.contDiffOn fun _ (hx : _ ∈ Set.univ ×ˢ s) ↦ hx.2))
    exact hH.comp ((hqm.prodMk hpm).prodMk contDiff_snd.contDiffOn)
      fun _ (hx : _ ∈ Set.univ ×ˢ s) ↦ ⟨trivial, hx.2⟩
  have hg_c1 : ContDiffOn ℝ 1 g.uncurry (Set.univ ×ˢ [[ta, tb]]) := by rwa [Set.uIcc_of_le hab.le]
  have hg_fd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ nhds 0) hg_c1).hasDerivAt
  let a₀ : ℝ → ℝ := fun t ↦ ⟪(γ t).2, q' t⟫_ℝ
  let a₁ : ℝ → ℝ := fun t ↦ ⟪(γ t).2, δq' t⟫_ℝ + ⟪δp t, q' t⟫_ℝ
  let a₂ : ℝ → ℝ := fun t ↦ ⟪δp t, δq' t⟫_ℝ
  have ha₀ : IntervalIntegrable a₀ volume ta tb :=
    intervalInt_of_contOn hab.le (contOn_inner hp.continuousOn hq'_c)
  have ha₁ : IntervalIntegrable a₁ volume ta tb := intervalInt_of_contOn hab.le
    ((contOn_inner hp.continuousOn hδq'_c).add (contOn_inner hδp.continuousOn hq'_c))
  have ha₂ : IntervalIntegrable a₂ volume ta tb :=
    intervalInt_of_contOn hab.le (contOn_inner hδp.continuousOn hδq'_c)
  have hact_eq : (fun ε : ℝ ↦
      phaseAction H ta tb (fun t ↦ ((γ t).1 + ε • δq t, (γ t).2 + ε • δp t))) =
      fun ε ↦ ((∫ t in ta..tb, a₀ t) + ε * (∫ t in ta..tb, a₁ t) +
        (ε * ε) * (∫ t in ta..tb, a₂ t)) - ∫ t in ta..tb, g ε t := by
    funext ε; rw [phaseAction_def]
    have hg_int : IntervalIntegrable (g ε) volume ta tb := intervalInt_of_contOn hab.le
      (hg_s.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨trivial, ht⟩)
    have hkin_int := (ha₀.add (ha₁.const_mul ε)).add (ha₂.const_mul (ε * ε))
    have hcongr : (∫ t in ta..tb,
        (⟪(γ t).2 + ε • δp t, derivWithin (fun τ ↦ (γ τ).1 + ε • δq τ) s t⟫_ℝ - g ε t)) =
        ∫ t in ta..tb, ((a₀ t + ε * a₁ t + (ε * ε) * a₂ t) - g ε t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab.le] at ht
      have hd1 := ((hq t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
      have hd2 := ((hδq t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
      have hd_sum : derivWithin (fun τ ↦ (γ τ).1 + ε • δq τ) s t = q' t + ε • δq' t :=
        (hd1.add (hd2.const_smul ε)).derivWithin (hs t ht)
      rw [hd_sum]; dsimp only [a₀, a₁, a₂]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]; ring
    change (∫ t in ta..tb,
        (⟪(γ t).2 + ε • δp t, derivWithin (fun τ ↦ (γ τ).1 + ε • δq τ) s t⟫_ℝ - g ε t)) = _
    rw [hcongr, intervalIntegral.integral_sub hkin_int hg_int,
      intervalIntegral.integral_add (ha₀.add (ha₁.const_mul ε)) (ha₂.const_mul (ε * ε)),
      intervalIntegral.integral_add ha₀ (ha₁.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hact_eq]
  convert (hasDerivAt_quad_zero (∫ t in ta..tb, a₀ t) (∫ t in ta..tb, a₁ t)
    (∫ t in ta..tb, a₂ t)).sub hg_fd using 1
  have hDg_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun ε ↦ g ε t) 0) volume ta tb :=
    intervalInt_of_contOn hab.le (continuousOn_fderiv_slice isOpen_univ hab hg_s (Set.mem_univ 0))
  rw [ContinuousLinearMap.intervalIntegral_apply hDg_int 1]
  have hDg_eval : (∫ t in ta..tb, fderiv ℝ (fun ε ↦ g ε t) 0 1) =
      ∫ t in ta..tb, (⟪gradVec (fun q ↦ H ((q, (γ t).2), t)) (γ t).1, δq t⟫_ℝ +
        ⟪gradVec (fun p ↦ H (((γ t).1, p), t)) (γ t).2, δp t⟫_ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    have hd_q : HasDerivAt (fun ε : ℝ ↦ (γ t).1 + ε • δq t) (δq t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δq t)).const_add (γ t).1
    have hd_p : HasDerivAt (fun ε : ℝ ↦ (γ t).2 + ε • δp t) (δp t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δp t)).const_add (γ t).2
    have hd_g : HasDerivAt (fun ε ↦ g ε t)
        (fderivWithin ℝ H (Set.univ ×ˢ s) (γ t, t) ((δq t, δp t), 0)) 0 := by
      convert (hasFDerivAt_comp (hasFDerivAt_slice_of_contDiffOn isOpen_univ hH
        (Set.mem_univ (γ t)) ht) (hasDerivAt_prod hd_q hd_p).hasFDerivAt (by simp)).hasDerivAt
        using 1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul, ContinuousLinearMap.inl_apply]; rfl
    change deriv (fun ε ↦ g ε t) 0 = _
    rw [hd_g.deriv, fderivWithin_H_apply_gradVec hH ht]
  obtain ⟨hgq, hgp⟩ := continuousOn_gradVec_H hab hH
  have hi_H : IntervalIntegrable (fun t ↦ ⟪gradVec (fun q ↦ H ((q, (γ t).2), t)) (γ t).1, δq t⟫_ℝ +
      ⟪gradVec (fun p ↦ H (((γ t).1, p), t)) (γ t).2, δp t⟫_ℝ) volume ta tb :=
    intervalInt_of_contOn hab.le
      ((contOn_inner (hgq.comp (hγ.continuousOn.prodMk continuousOn_id) fun _ ht ↦ ⟨trivial, ht⟩)
        hδq.continuousOn).add
      (contOn_inner (hgp.comp (hγ.continuousOn.prodMk continuousOn_id) fun _ ht ↦ ⟨trivial, ht⟩)
        hδp.continuousOn))
  rw [hDg_eval, ← intervalIntegral.integral_sub ha₁ hi_H]

/-- **Continuous Lagrange-d'Alembert Principle (`↔`)**: for `ta < tb`, $H \in C^1$, continuous
external force $f$, and $C^1$ curve `γ`, `γ` satisfies the forced Hamiltonian equations on
`[ta, tb]` if and only if for all $C^1$ variations `δq, δp` with `δq ta = 0` and `δq tb = 0`, the
first variation of `phaseAction` equals `-∫ t in ta..tb, ⟪f (γ t, t), δq t⟫_ℝ`. -/
theorem isForcedHamiltonianTrajectory_iff_variational {n : ℕ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} {γ : ℝ → PhaseSpace n}
    (hab : ta < tb) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb))
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc ta tb)) (hγ : ContDiffOn ℝ 1 γ (Set.Icc ta tb)) :
    IsForcedHamiltonianTrajectory H f ta tb γ ↔
      ∀ δq δp : ℝ → ConfigSpace n,
        ContDiffOn ℝ 1 δq (Set.Icc ta tb) → ContDiffOn ℝ 1 δp (Set.Icc ta tb) →
        δq ta = 0 → δq tb = 0 →
        HasDerivAt
          (fun ε : ℝ ↦ phaseAction H ta tb (fun t ↦ ((γ t).1 + ε • δq t, (γ t).2 + ε • δp t)))
          (-∫ t in ta..tb, ⟪f (γ t, t), δq t⟫_ℝ) 0 := by
  let s := Set.Icc ta tb
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hq : ContDiffOn ℝ 1 (Prod.fst ∘ γ) s := contDiff_fst.comp_contDiffOn hγ
  have hp : ContDiffOn ℝ 1 (Prod.snd ∘ γ) s := contDiff_snd.comp_contDiffOn hγ
  let q' := derivWithin (Prod.fst ∘ γ) s; let p' := derivWithin (Prod.snd ∘ γ) s
  have hq'_c : ContinuousOn q' s := hq.continuousOn_derivWithin hs le_rfl
  have hp'_c : ContinuousOn p' s := hp.continuousOn_derivWithin hs le_rfl
  obtain ⟨hgq0, hgp0⟩ := continuousOn_gradVec_H hab hH
  let gq : ℝ → ConfigSpace n := fun t ↦ gradVec (fun q ↦ H ((q, (γ t).2), t)) (γ t).1
  let gp : ℝ → ConfigSpace n := fun t ↦ gradVec (fun p ↦ H (((γ t).1, p), t)) (γ t).2
  have hgq_c : ContinuousOn gq s :=
    hgq0.comp (hγ.continuousOn.prodMk continuousOn_id) fun _ ht ↦ ⟨trivial, ht⟩
  have hgp_c : ContinuousOn gp s :=
    hgp0.comp (hγ.continuousOn.prodMk continuousOn_id) fun _ ht ↦ ⟨trivial, ht⟩
  have hf_c : ContinuousOn (fun t ↦ f (γ t, t)) s :=
    hf.comp (hγ.continuousOn.prodMk continuousOn_id) fun _ ht ↦ ⟨trivial, ht⟩
  have hvar_ibp : ∀ (δq δp : ℝ → ConfigSpace n),
      ContDiffOn ℝ 1 δq s → ContDiffOn ℝ 1 δp s → δq ta = 0 → δq tb = 0 →
      HasDerivAt
        (fun ε : ℝ ↦ phaseAction H ta tb (fun t ↦ ((γ t).1 + ε • δq t, (γ t).2 + ε • δp t)))
        (∫ t in ta..tb, (⟪q' t - gp t, δp t⟫_ℝ + ⟪-p' t - gq t, δq t⟫_ℝ)) 0 := by
    intro δq δp hδq hδp hqa hqb
    have hraw := hasDerivAt_phaseAction_variation hab hH hγ hδq hδp
    have hibp := integral_inner_derivWithin_by_parts hab hp hδq
    change (∫ t in ta..tb, ⟪(γ t).2, derivWithin δq s t⟫_ℝ) =
      ⟪(γ tb).2, δq tb⟫_ℝ - ⟪(γ ta).2, δq ta⟫_ℝ - ∫ t in ta..tb, ⟪p' t, δq t⟫_ℝ at hibp
    rw [hqa, hqb, inner_zero_right, inner_zero_right, sub_zero, zero_sub] at hibp
    have hi1 : IntervalIntegrable (fun t ↦ ⟪(γ t).2, derivWithin δq s t⟫_ℝ) volume ta tb :=
      intervalInt_of_contOn hab.le (contOn_inner hp.continuousOn
        (hδq.continuousOn_derivWithin hs le_rfl))
    have hi2 : IntervalIntegrable
        (fun t ↦ ⟪δp t, q' t⟫_ℝ - (⟪gq t, δq t⟫_ℝ + ⟪gp t, δp t⟫_ℝ)) volume ta tb :=
      intervalInt_of_contOn hab.le ((contOn_inner hδp.continuousOn hq'_c).sub
        ((contOn_inner hgq_c hδq.continuousOn).add (contOn_inner hgp_c hδp.continuousOn)))
    have hi3 : IntervalIntegrable (fun t ↦ -⟪p' t, δq t⟫_ℝ) volume ta tb :=
      intervalInt_of_contOn hab.le (contOn_inner hp'_c hδq.continuousOn).neg
    convert hraw using 1
    have hsplit : (∫ t in ta..tb,
        (⟪(γ t).2, derivWithin δq s t⟫_ℝ + ⟪δp t, q' t⟫_ℝ - (⟪gq t, δq t⟫_ℝ + ⟪gp t, δp t⟫_ℝ))) =
        (∫ t in ta..tb, ⟪(γ t).2, derivWithin δq s t⟫_ℝ) +
          ∫ t in ta..tb, (⟪δp t, q' t⟫_ℝ - (⟪gq t, δq t⟫_ℝ + ⟪gp t, δp t⟫_ℝ)) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hsplit, hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hi3 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left, inner_sub_left, inner_neg_left, real_inner_comm (δp t)]; ring
  constructor
  · intro htraj δq δp hδq hδp hqa hqb
    convert hvar_ibp δq δp hδq hδp hqa hqb using 1
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    have hdq : q' t = gp t := by
      have h1 : HasDerivWithinAt (Prod.fst ∘ γ) (forcedHamiltonianVecField H f (γ t) t).1 s t :=
        (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt
          |>.comp_hasDerivWithinAt t (htraj t ht)
      simpa [q', gp] using h1.derivWithin (hs t ht)
    have hdp : p' t = -gq t + f (γ t, t) := by
      have h2 : HasDerivWithinAt (Prod.snd ∘ γ) (forcedHamiltonianVecField H f (γ t) t).2 s t :=
        (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt
          |>.comp_hasDerivWithinAt t (htraj t ht)
      simpa [p', gq] using h2.derivWithin (hs t ht)
    rw [hdq, hdp, sub_self, inner_zero_left, zero_add]
    have hsimp : -(-gq t + f (γ t, t)) - gq t = -f (γ t, t) := by abel
    rw [hsimp, inner_neg_left]
  · intro hstat
    have hq_eq : ∀ t ∈ s, q' t - gp t = 0 :=
      continuousOn_eq_zero_of_integral_inner_eq_zero hab (hq'_c.sub hgp_c) fun δp hδp _ _ ↦ by
        simpa using (hvar_ibp 0 δp contDiffOn_const hδp rfl rfl).unique
          (hstat 0 δp contDiffOn_const hδp rfl rfl)
    have hp_eq : ∀ t ∈ s, -p' t - gq t + f (γ t, t) = 0 :=
      continuousOn_eq_zero_of_integral_inner_eq_zero hab ((hp'_c.neg.sub hgq_c).add hf_c)
        fun δq hδq hqa hqb ↦ by
          have heq := (hvar_ibp δq 0 hδq contDiffOn_const hqa hqb).unique
            (hstat δq 0 hδq contDiffOn_const hqa hqb)
          have hi1 : IntervalIntegrable (fun t ↦ ⟪-p' t - gq t, δq t⟫_ℝ) volume ta tb :=
            intervalInt_of_contOn hab.le (contOn_inner (hp'_c.neg.sub hgq_c) hδq.continuousOn)
          have hi2 : IntervalIntegrable (fun t ↦ ⟪f (γ t, t), δq t⟫_ℝ) volume ta tb :=
            intervalInt_of_contOn hab.le (contOn_inner hf_c hδq.continuousOn)
          simp only [Pi.zero_apply, inner_zero_right, zero_add] at heq
          have hsum0 : (∫ t in ta..tb, ⟪-p' t - gq t, δq t⟫_ℝ) +
              ∫ t in ta..tb, ⟪f (γ t, t), δq t⟫_ℝ = 0 := by linarith
          rw [← intervalIntegral.integral_add hi1 hi2] at hsum0
          simpa [inner_add_left] using hsum0
    intro t ht
    have hdq : HasDerivWithinAt (Prod.fst ∘ γ) (q' t) s t :=
      ((hq t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have hdp : HasDerivWithinAt (Prod.snd ∘ γ) (p' t) s t :=
      ((hp t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have hq_val : q' t = (forcedHamiltonianVecField H f (γ t) t).1 := sub_eq_zero.mp (hq_eq t ht)
    have hp_val : p' t = (forcedHamiltonianVecField H f (γ t) t).2 := by
      have h0 := hp_eq t ht; rw [forcedHamiltonianVecField_snd]
      apply sub_eq_zero.mp; rw [← neg_zero, ← h0]; abel
    rw [hq_val] at hdq; rw [hp_val] at hdp; exact hdq.prodMk hdp

/-- **Continuous Lagrange-d'Alembert Principle (`deriv` form, `↔`)**: `γ` solves the forced
Hamiltonian system on `[ta, tb]` iff `deriv (ε ↦ phaseAction ...) 0 + ∫ ⟪f, δq⟫ = 0` for all $C^1$
variations `(δq, δp)` with `δq ta = 0` and `δq tb = 0`. -/
theorem isForcedHamiltonianTrajectory_iff_deriv_phaseAction {n : ℕ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} {γ : ℝ → PhaseSpace n}
    (hab : ta < tb) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb))
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc ta tb)) (hγ : ContDiffOn ℝ 1 γ (Set.Icc ta tb)) :
    IsForcedHamiltonianTrajectory H f ta tb γ ↔
      ∀ δq δp : ℝ → ConfigSpace n,
        ContDiffOn ℝ 1 δq (Set.Icc ta tb) → ContDiffOn ℝ 1 δp (Set.Icc ta tb) →
        δq ta = 0 → δq tb = 0 →
        deriv (fun ε : ℝ ↦ phaseAction H ta tb
            (fun t ↦ ((γ t).1 + ε • δq t, (γ t).2 + ε • δp t))) 0 +
          (∫ t in ta..tb, ⟪f (γ t, t), δq t⟫_ℝ) = 0 := by
  rw [isForcedHamiltonianTrajectory_iff_variational hab hH hf hγ]
  refine forall₄_congr fun δq δp hδq hδp ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hex := hasDerivAt_phaseAction_variation hab hH hγ hδq hδp
  refine ⟨fun h ↦ by rw [h.deriv]; ring, fun h ↦ ?_⟩
  have hval : deriv (fun ε : ℝ ↦ phaseAction H ta tb
      (fun t ↦ ((γ t).1 + ε • δq t, (γ t).2 + ε • δp t))) 0 =
      -∫ t in ta..tb, ⟪f (γ t, t), δq t⟫_ℝ := by linarith
  rwa [← hex.deriv, hval] at hex
end ContinuousLagrangeDAlembert

/-! ### 2. Type-I Generating Function & Exact Discrete Forces -/

section GeneratingFunctionAndExactForces
/-- Type-I generating function $S(q_a, q_b; t_a, t_b) = \mathcal{B}[\bar q, \bar p]$ associated
with a boundary-parameterized family `γBar` of phase-space curves on `[ta, tb]`. -/
noncomputable def typeIGeneratingFun {n : ℕ} (H : PhaseSpace n × ℝ → ℝ) (ta tb : ℝ)
    (γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n)
    (qab : ConfigSpace n × ConfigSpace n) : ℝ := phaseAction H ta tb (γBar qab)

theorem typeIGeneratingFun_def {n : ℕ} (H : PhaseSpace n × ℝ → ℝ) (ta tb : ℝ)
    (γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n)
    (qab : ConfigSpace n × ConfigSpace n) :
    typeIGeneratingFun H ta tb γBar qab = phaseAction H ta tb (γBar qab) := rfl

/-- Type-I right exact discrete force
$f^+(q_a, q_b; t_a, t_b) = \int_{t_a}^{t_b} f(\bar q(t), \bar p(t), t) \cdot
\frac{\partial \bar q(t)}{\partial q_b}\,dt$. -/
noncomputable def exactDiscreteForcePlus {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (ta tb : ℝ) (γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n)
    (qa qb : ConfigSpace n) : ConfigSpace n :=
  ∫ t in ta..tb, (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
    ((InnerProductSpace.toDual ℝ (ConfigSpace n) (f (γBar (qa, qb) t, t))).comp
      (fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb))

theorem exactDiscreteForcePlus_def {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n) (ta tb : ℝ)
    (γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n) (qa qb : ConfigSpace n) :
    exactDiscreteForcePlus f ta tb γBar qa qb =
      ∫ t in ta..tb, (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
        ((InnerProductSpace.toDual ℝ (ConfigSpace n) (f (γBar (qa, qb) t, t))).comp
          (fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb)) := rfl

/-- Type-I left exact discrete force
$f^-(q_a, q_b; t_a, t_b) = \int_{t_a}^{t_b} f(\bar q(t), \bar p(t), t) \cdot
\frac{\partial \bar q(t)}{\partial q_a}\,dt$. -/
noncomputable def exactDiscreteForceMinus {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (ta tb : ℝ) (γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n)
    (qa qb : ConfigSpace n) : ConfigSpace n :=
  ∫ t in ta..tb, (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
    ((InnerProductSpace.toDual ℝ (ConfigSpace n) (f (γBar (qa, qb) t, t))).comp
      (fderiv ℝ (fun qa' ↦ (γBar (qa', qb) t).1) qa))

theorem exactDiscreteForceMinus_def {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n) (ta tb : ℝ)
    (γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n) (qa qb : ConfigSpace n) :
    exactDiscreteForceMinus f ta tb γBar qa qb =
      ∫ t in ta..tb, (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
        ((InnerProductSpace.toDual ℝ (ConfigSpace n) (f (γBar (qa, qb) t, t))).comp
          (fderiv ℝ (fun qa' ↦ (γBar (qa', qb) t).1) qa)) := rfl

/-- Inner-product evaluation of `exactDiscreteForcePlus` against any configuration vector `v`. -/
theorem inner_exactDiscreteForcePlus {n : ℕ} {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ}
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hint : IntervalIntegrable
      (fun t ↦ (InnerProductSpace.toDual ℝ (ConfigSpace n) (f (γBar (qa, qb) t, t))).comp
        (fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb)) volume ta tb) (v : ConfigSpace n) :
    ⟪exactDiscreteForcePlus f ta tb γBar qa qb, v⟫_ℝ =
      ∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
        fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb v⟫_ℝ := by
  have hcomm := (InnerProductSpace.toDual ℝ (ConfigSpace n)).toLinearIsometry
    |>.intervalIntegral_comp_comm (a := ta) (b := tb) (μ := volume) fun t ↦
      (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
        ((InnerProductSpace.toDual ℝ (ConfigSpace n) (f (γBar (qa, qb) t, t))).comp
          (fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb))
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    at hcomm
  change InnerProductSpace.toDual ℝ (ConfigSpace n)
    (exactDiscreteForcePlus f ta tb γBar qa qb) v = _
  rw [exactDiscreteForcePlus_def, ← hcomm, ContinuousLinearMap.intervalIntegral_apply hint v]; rfl

/-- Inner-product evaluation of `exactDiscreteForceMinus` against any configuration vector `v`. -/
theorem inner_exactDiscreteForceMinus {n : ℕ} {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ}
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hint : IntervalIntegrable
      (fun t ↦ (InnerProductSpace.toDual ℝ (ConfigSpace n) (f (γBar (qa, qb) t, t))).comp
        (fderiv ℝ (fun qa' ↦ (γBar (qa', qb) t).1) qa)) volume ta tb) (v : ConfigSpace n) :
    ⟪exactDiscreteForceMinus f ta tb γBar qa qb, v⟫_ℝ =
      ∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
        fderiv ℝ (fun qa' ↦ (γBar (qa', qb) t).1) qa v⟫_ℝ :=
  inner_exactDiscreteForcePlus (γBar := fun x ↦ γBar x.swap) (qa := qb) (qb := qa) hint v

/-- Inner-product evaluation of `exactDiscreteForcePlus` under joint $C^1$ regularity of `γBar`. -/
theorem inner_exactDiscreteForcePlus_of_contDiffOn {n : ℕ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    {ta tb : ℝ} (hab : ta < tb) {W : Set (ConfigSpace n × ConfigSpace n)} (hW : IsOpen W)
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hqab : (qa, qb) ∈ W) (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc ta tb))
    (hγBar : ContDiffOn ℝ 1 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
      (W ×ˢ Set.Icc ta tb)) (v : ConfigSpace n) :
    ⟪exactDiscreteForcePlus f ta tb γBar qa qb, v⟫_ℝ =
      ∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
        fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb v⟫_ℝ := by
  apply inner_exactDiscreteForcePlus
  have hWb : IsOpen {q : ConfigSpace n | (qa, q) ∈ W} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have hΦb : ContDiffOn ℝ 1 (fun p : ConfigSpace n × ℝ ↦ (γBar (qa, p.1) p.2).1)
      ({q | (qa, q) ∈ W} ×ˢ Set.Icc ta tb) :=
    (contDiff_fst.comp_contDiffOn hγBar).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp ↦ ⟨hp.1, hp.2⟩
  have hD_c := continuousOn_fderiv_slice hWb hab hΦb hqab
  have hf_c := (InnerProductSpace.toDual ℝ (ConfigSpace n)).continuous.comp_continuousOn
    (hf.comp ((hγBar.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hqab, ht⟩).prodMk continuousOn_id) fun _ ht ↦ ⟨trivial, ht⟩)
  exact intervalInt_of_contOn hab.le (hf_c.clm_comp hD_c)

/-- Inner-product evaluation of `exactDiscreteForceMinus` under joint $C^1$ regularity of `γBar`. -/
theorem inner_exactDiscreteForceMinus_of_contDiffOn {n : ℕ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    {ta tb : ℝ} (hab : ta < tb) {W : Set (ConfigSpace n × ConfigSpace n)} (hW : IsOpen W)
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hqab : (qa, qb) ∈ W) (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc ta tb))
    (hγBar : ContDiffOn ℝ 1 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
      (W ×ˢ Set.Icc ta tb)) (v : ConfigSpace n) :
    ⟪exactDiscreteForceMinus f ta tb γBar qa qb, v⟫_ℝ =
      ∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
        fderiv ℝ (fun qa' ↦ (γBar (qa', qb) t).1) qa v⟫_ℝ := by
  have hswap : ContDiffOn ℝ 1 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1.swap p.2)
      ((Prod.swap ⁻¹' W) ×ˢ Set.Icc ta tb) :=
    hγBar.comp (((contDiff_snd.prodMk contDiff_fst).comp contDiff_fst).prodMk
      contDiff_snd).contDiffOn fun _ hp ↦ Set.mem_prod.mpr ⟨hp.1, hp.2⟩
  exact inner_exactDiscreteForcePlus_of_contDiffOn hab (hW.preimage continuous_swap)
    (γBar := fun x ↦ γBar x.swap) (qa := qb) (qb := qa) hqab hf hswap v

private lemma mixed_partial_γBar_fst {n : ℕ} {W : Set (ConfigSpace n × ConfigSpace n)}
    (hW : IsOpen W) {ta tb : ℝ} {Φ : (ConfigSpace n × ConfigSpace n) × ℝ → ConfigSpace n}
    (hΦ : ContDiffOn ℝ 2 Φ (W ×ˢ Set.Icc ta tb)) {x₀ v : ConfigSpace n × ConfigSpace n}
    (hx₀ : x₀ ∈ W) {t : ℝ} (hioo : t ∈ Set.Ioo ta tb) :
    DifferentiableAt ℝ (fun x ↦ fderivWithin ℝ Φ (W ×ˢ Set.Icc ta tb) (x, t) (0, 1)) x₀ ∧
    fderiv ℝ (fun x ↦ fderivWithin ℝ Φ (W ×ˢ Set.Icc ta tb) (x, t) (0, 1)) x₀ v =
      derivWithin (fun τ ↦ fderivWithin ℝ Φ (W ×ˢ Set.Icc ta tb) (x₀, τ) (v, 0))
        (Set.Icc ta tb) t := by
  have hWs_nhds : ∀ p ∈ W ×ˢ Set.Ioo ta tb, W ×ˢ Set.Icc ta tb ∈ nhds p := fun p hp ↦
    Filter.mem_of_superset ((hW.prod isOpen_Ioo).mem_nhds hp)
      (Set.prod_mono Set.Subset.rfl Set.Ioo_subset_Icc_self)
  have hΦ_at : ContDiffAt ℝ 2 Φ (x₀, t) := hΦ.contDiffAt (hWs_nhds _ ⟨hx₀, hioo⟩)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ Φ) (x₀, t) :=
    (hΦ_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcq'_open : (fun x ↦ fderivWithin ℝ Φ (W ×ˢ Set.Icc ta tb) (x, t) (0, 1)) =ᶠ[nhds x₀]
      fun x ↦ fderiv ℝ Φ (x, t) (0, 1) := by
    filter_upwards [hW.mem_nhds hx₀] with x hx
    rw [fderivWithin_of_mem_nhds (hWs_nhds (x, t) ⟨hx, hioo⟩)]
  have hδq_open : (fun τ ↦ fderivWithin ℝ Φ (W ×ˢ Set.Icc ta tb) (x₀, τ) (v, 0)) =ᶠ[nhds t]
      fun τ ↦ fderiv ℝ Φ (x₀, τ) (v, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hioo] with τ hτ
    rw [fderivWithin_of_mem_nhds (hWs_nhds (x₀, τ) ⟨hx₀, hτ⟩)]
  have h1 := hasFDerivAt_comp
    (hasFDerivAt_comp ((ContinuousLinearMap.apply ℝ (ConfigSpace n)
      ((0, 1) : (ConfigSpace n × ConfigSpace n) × ℝ)).hasFDerivAt) hD2.hasFDerivAt)
    (hasFDerivAt_prodMk_left x₀ t)
  have h1f : fderiv ℝ (fun x ↦ fderiv ℝ Φ (x, t) (0, 1)) x₀ = _ := h1.fderiv
  have h2 : HasDerivAt (fun τ ↦ fderiv ℝ Φ (x₀, τ) (v, 0))
      (fderiv ℝ (fderiv ℝ Φ) (x₀, t) (0, 1) (v, 0)) t :=
    (hasFDerivAt_comp ((ContinuousLinearMap.apply ℝ (ConfigSpace n)
      ((v, 0) : (ConfigSpace n × ConfigSpace n) × ℝ)).hasFDerivAt) hD2.hasFDerivAt)
      |>.comp_hasDerivAt t (hasDerivAt_prod (hasDerivAt_const t x₀) (hasDerivAt_id t))
  refine ⟨hcq'_open.differentiableAt_iff.mpr h1.differentiableAt, ?_⟩
  rw [hcq'_open.fderiv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hioo.1 hioo.2),
    hδq_open.deriv_eq, h1f, h2.deriv]
  exact hΦ_at.isSymmSndFDerivAt (by norm_num) (v, 0) (0, 1)

private lemma hasFDerivAt_typeIGeneratingFun_joint {n : ℕ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} (hab : ta < tb)
    {W : Set (ConfigSpace n × ConfigSpace n)} (hW : IsOpen W)
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hqab : (qa, qb) ∈ W) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb))
    (hγBar : ContDiffOn ℝ 2 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
      (W ×ˢ Set.Icc ta tb))
    (htraj : ∀ x ∈ W, IsForcedHamiltonianTrajectory H f ta tb (γBar x))
    (hbc : ∀ x ∈ W, (γBar x ta).1 = x.1 ∧ (γBar x tb).1 = x.2) :
    ∃ L : (ConfigSpace n × ConfigSpace n) →L[ℝ] ℝ,
      HasFDerivAt (typeIGeneratingFun H ta tb γBar) L (qa, qb) ∧
      ∀ v : ConfigSpace n × ConfigSpace n,
        L v = ⟪(γBar (qa, qb) tb).2, v.2⟫_ℝ - ⟪(γBar (qa, qb) ta).2, v.1⟫_ℝ -
          ∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
            fderiv ℝ (fun x ↦ (γBar x t).1) (qa, qb) v⟫_ℝ := by
  let s := Set.Icc ta tb
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  let Φ : (ConfigSpace n × ConfigSpace n) × ℝ → ConfigSpace n := fun p ↦ (γBar p.1 p.2).1
  have hΦ : ContDiffOn ℝ 2 Φ (W ×ˢ s) := contDiff_fst.comp_contDiffOn hγBar
  let DΦ := fderivWithin ℝ Φ (W ×ˢ s)
  have hDΦ : ContDiffOn ℝ 1 DΦ (W ×ˢ s) := hΦ.fderivWithin (hW.uniqueDiffOn.prod hs) (by norm_num)
  let cq' : (ConfigSpace n × ConfigSpace n) × ℝ → ConfigSpace n := fun p ↦ DΦ p (0, 1)
  have hcq' : ContDiffOn ℝ 1 cq' (W ×ˢ s) :=
    ((ContinuousLinearMap.apply ℝ (ConfigSpace n)
      ((0, 1) : (ConfigSpace n × ConfigSpace n) × ℝ)).contDiff).comp_contDiffOn hDΦ
  let G : (ConfigSpace n × ConfigSpace n) → ℝ → ℝ := fun x t ↦
    ⟪(γBar x t).2, cq' (x, t)⟫_ℝ - H (γBar x t, t)
  have hG_s : ContDiffOn ℝ 1 G.uncurry (W ×ˢ s) :=
    (((contDiff_snd.comp_contDiffOn hγBar).of_le one_le_two).inner ℝ hcq').sub
      (hH.comp ((hγBar.of_le one_le_two).prodMk contDiff_snd.contDiffOn)
        fun _ hp ↦ ⟨trivial, hp.2⟩)
  have hG_c1 : ContDiffOn ℝ 1 G.uncurry (W ×ˢ [[ta, tb]]) := by rwa [Set.uIcc_of_le hab.le]
  have hS_eq : typeIGeneratingFun H ta tb γBar =ᶠ[nhds (qa, qb)]
      fun x ↦ ∫ t in ta..tb, G x t := by
    filter_upwards [hW.mem_nhds hqab] with x hx
    rw [typeIGeneratingFun_def, phaseAction_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    have hd_q : HasDerivWithinAt (Prod.fst ∘ γBar x) (cq' (x, t)) s t :=
      ((hΦ (x, t) ⟨hx, ht⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_const t s x).prodMk (hasDerivWithinAt_id t s))
          fun _ hτ ↦ ⟨hx, hτ⟩
    rw [hd_q.derivWithin (hs t ht)]
  refine ⟨∫ t in ta..tb, fderiv ℝ (fun x ↦ G x t) (qa, qb),
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (hW.mem_nhds hqab) hG_c1)
      |>.congr_of_eventuallyEq hS_eq, fun v ↦ ?_⟩
  have hDG_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun x ↦ G x t) (qa, qb)) volume ta tb :=
    intervalInt_of_contOn hab.le (continuousOn_fderiv_slice hW hab hG_s hqab)
  rw [ContinuousLinearMap.intervalIntegral_apply hDG_int v]
  let δq_v : ℝ → ConfigSpace n := fun t ↦ fderiv ℝ (fun x ↦ (γBar x t).1) (qa, qb) v
  let δp_v : ℝ → ConfigSpace n := fun t ↦ fderiv ℝ (fun x ↦ (γBar x t).2) (qa, qb) v
  have hδq_eq_DΦ : ∀ t ∈ s, δq_v t = DΦ ((qa, qb), t) (v, 0) := fun t ht ↦ by
    change fderiv ℝ (fun x ↦ Φ (x, t)) (qa, qb) v = _
    rw [(hasFDerivAt_slice_of_contDiffOn hW (hΦ.of_le one_le_two) hqab ht).fderiv]; rfl
  have hδq_c1 : ContDiffOn ℝ 1 δq_v s :=
    (((ContinuousLinearMap.apply ℝ (ConfigSpace n)
      ((v, 0) : (ConfigSpace n × ConfigSpace n) × ℝ)).contDiff).comp_contDiffOn
      (hDΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht ↦ ⟨hqab, ht⟩)).congr
      fun t ht ↦ hδq_eq_DΦ t ht
  have hδq_ta : δq_v ta = v.1 := by
    have hev : (fun x ↦ (γBar x ta).1) =ᶠ[nhds (qa, qb)] Prod.fst := by
      filter_upwards [hW.mem_nhds hqab] with x hx using (hbc x hx).1
    change fderiv ℝ (fun x ↦ (γBar x ta).1) (qa, qb) v = v.1
    rw [hev.fderiv_eq, (hasFDerivAt_fst (𝕜 := ℝ) (E := ConfigSpace n) (F := ConfigSpace n)).fderiv]
    rfl
  have hδq_tb : δq_v tb = v.2 := by
    have hev : (fun x ↦ (γBar x tb).1) =ᶠ[nhds (qa, qb)] Prod.snd := by
      filter_upwards [hW.mem_nhds hqab] with x hx using (hbc x hx).2
    change fderiv ℝ (fun x ↦ (γBar x tb).1) (qa, qb) v = v.2
    rw [hev.fderiv_eq, (hasFDerivAt_snd (𝕜 := ℝ) (E := ConfigSpace n) (F := ConfigSpace n)).fderiv]
    rfl
  have hp_traj : ContDiffOn ℝ 1 (fun t ↦ (γBar (qa, qb) t).2) s :=
    ((contDiff_snd.comp_contDiffOn hγBar).of_le one_le_two).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ ht ↦ ⟨hqab, ht⟩
  let gq : ℝ → ConfigSpace n :=
    fun t ↦ gradVec (fun q ↦ H ((q, (γBar (qa, qb) t).2), t)) (γBar (qa, qb) t).1
  have hae_eq : (∫ t in ta..tb, fderiv ℝ (fun x ↦ G x t) (qa, qb) v) =
      ∫ t in ta..tb, (⟪(γBar (qa, qb) t).2, derivWithin δq_v s t⟫_ℝ - ⟪gq t, δq_v t⟫_ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(by simp [ae_iff] : ∀ᵐ t : ℝ ∂volume, t ≠ tb)] with t hne_tb ht
    rw [Set.uIoc_of_le hab.le] at ht
    have hioo : t ∈ Set.Ioo ta tb := ⟨ht.1, lt_of_le_of_ne ht.2 hne_tb⟩
    have hts : t ∈ s := Set.Ioo_subset_Icc_self hioo
    obtain ⟨hd_cq', hsymm_raw⟩ := mixed_partial_γBar_fst hW hΦ hqab hioo (v := v)
    have hsymm : fderiv ℝ (fun x ↦ cq' (x, t)) (qa, qb) v = derivWithin δq_v s t := by
      rw [hsymm_raw]; exact derivWithin_congr (fun τ hτ ↦ (hδq_eq_DΦ τ hτ).symm)
        (hδq_eq_DΦ t hts).symm
    have hγ_sl := hasFDerivAt_slice_of_contDiffOn hW (hγBar.of_le one_le_two) hqab hts
    have hd_p : DifferentiableAt ℝ (fun x ↦ (γBar x t).2) (qa, qb) :=
      (hasFDerivAt_comp (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt
        hγ_sl).differentiableAt
    have hd_H := hasFDerivAt_comp (hasFDerivAt_slice_of_contDiffOn isOpen_univ hH
      (Set.mem_univ (γBar (qa, qb) t)) hts) hγ_sl
    have hfv : (fderivWithin ℝ (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
        (W ×ˢ s) ((qa, qb), t)).comp
        (ContinuousLinearMap.inl ℝ (ConfigSpace n × ConfigSpace n) ℝ) v = (δq_v t, δp_v t) := by
      have hfst : fderiv ℝ (fun x ↦ (γBar x t).1) (qa, qb) = _ :=
        (hasFDerivAt_comp (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt
          hγ_sl).fderiv
      have hsnd : fderiv ℝ (fun x ↦ (γBar x t).2) (qa, qb) = _ :=
        (hasFDerivAt_comp (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt
          hγ_sl).fderiv
      exact Prod.ext (DFunLike.congr_fun hfst.symm v) (DFunLike.congr_fun hsnd.symm v)
    have hd_Hf : fderiv ℝ (fun x ↦ H (γBar x t, t)) (qa, qb) = _ := hd_H.fderiv
    have hH_val : fderiv ℝ (fun x ↦ H (γBar x t, t)) (qa, qb) v = ⟪gq t, δq_v t⟫_ℝ +
        ⟪gradVec (fun p ↦ H (((γBar (qa, qb) t).1, p), t)) (γBar (qa, qb) t).2, δp_v t⟫_ℝ := by
      rw [hd_Hf, ContinuousLinearMap.comp_apply, hfv]; exact fderivWithin_H_apply_gradVec hH hts
    have hcq'_eq : cq' ((qa, qb), t) =
        gradVec (fun p ↦ H (((γBar (qa, qb) t).1, p), t)) (γBar (qa, qb) t).2 := by
      have hd1 : HasDerivWithinAt (Prod.fst ∘ γBar (qa, qb))
          (forcedHamiltonianVecField H f (γBar (qa, qb) t) t).1 s t :=
        (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt
          |>.comp_hasDerivWithinAt t (htraj (qa, qb) hqab t hts)
      have hd2 : HasDerivWithinAt (Prod.fst ∘ γBar (qa, qb)) (cq' ((qa, qb), t)) s t :=
        ((hΦ ((qa, qb), t) ⟨hqab, hts⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
          |>.comp_hasDerivWithinAt t
          ((hasDerivWithinAt_const t s (qa, qb)).prodMk (hasDerivWithinAt_id t s))
          fun _ hτ ↦ ⟨hqab, hτ⟩
      exact (hd2.derivWithin (hs t hts)).symm.trans (hd1.derivWithin (hs t hts))
    have hd_Hd : DifferentiableAt ℝ (fun x ↦ H (γBar x t, t)) (qa, qb) := hd_H.differentiableAt
    change fderiv ℝ (fun x ↦ ⟪(γBar x t).2, cq' (x, t)⟫_ℝ - H (γBar x t, t)) (qa, qb) v = _
    rw [fderiv_fun_sub (hd_p.inner ℝ hd_cq') hd_Hd, sub_apply,
      fderiv_inner_apply ℝ hd_p hd_cq' v, hsymm, hH_val]
    change ⟪(γBar (qa, qb) t).2, derivWithin δq_v s t⟫_ℝ + ⟪δp_v t, cq' ((qa, qb), t)⟫_ℝ - _ = _
    rw [hcq'_eq, real_inner_comm (δp_v t)]; ring
  rw [hae_eq]
  have hibp := integral_inner_derivWithin_by_parts hab hp_traj hδq_c1
  rw [hδq_ta, hδq_tb] at hibp
  have hi1 : IntervalIntegrable (fun t ↦ ⟪(γBar (qa, qb) t).2, derivWithin δq_v s t⟫_ℝ)
      volume ta tb := intervalInt_of_contOn hab.le
    (contOn_inner hp_traj.continuousOn (hδq_c1.continuousOn_derivWithin hs le_rfl))
  have hgq_c : ContinuousOn gq s := (continuousOn_gradVec_H hab hH).1.comp
    ((hγBar.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hqab, ht⟩).prodMk continuousOn_id) fun _ ht ↦ ⟨trivial, ht⟩
  have hi2 : IntervalIntegrable (fun t ↦ ⟪gq t, δq_v t⟫_ℝ) volume ta tb :=
    intervalInt_of_contOn hab.le (contOn_inner hgq_c hδq_c1.continuousOn)
  have hi_p' : IntervalIntegrable
      (fun t ↦ ⟪derivWithin (fun τ ↦ (γBar (qa, qb) τ).2) s t, δq_v t⟫_ℝ) volume ta tb :=
    intervalInt_of_contOn hab.le
      (contOn_inner (hp_traj.continuousOn_derivWithin hs le_rfl) hδq_c1.continuousOn)
  rw [intervalIntegral.integral_sub hi1 hi2, hibp, sub_sub,
    ← intervalIntegral.integral_add hi_p' hi2]
  congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab.le] at ht
  have hp'_eq : derivWithin (fun τ ↦ (γBar (qa, qb) τ).2) s t =
      -gq t + f (γBar (qa, qb) t, t) :=
    (((ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (htraj (qa, qb) hqab t ht)).derivWithin (hs t ht))
  rw [← inner_add_left, hp'_eq]; congr 1; abel

/-- **Left Generating-Function Momentum Relation (Eq. 2.5)**:
$p_a = -\nabla_{q_a} S(q_a, q_b; t_a, t_b) - f^-(q_a, q_b; t_a, t_b)$. -/
theorem eq_neg_gradVec_typeIGeneratingFun_sub_exactDiscreteForceMinus {n : ℕ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} (hab : ta < tb)
    {W : Set (ConfigSpace n × ConfigSpace n)} (hW : IsOpen W)
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hqab : (qa, qb) ∈ W) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb))
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc ta tb))
    (hγBar : ContDiffOn ℝ 2 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
      (W ×ˢ Set.Icc ta tb))
    (htraj : ∀ x ∈ W, IsForcedHamiltonianTrajectory H f ta tb (γBar x))
    (hbc : ∀ x ∈ W, (γBar x ta).1 = x.1 ∧ (γBar x tb).1 = x.2) :
    (γBar (qa, qb) ta).2 =
      -gradVec (fun q ↦ typeIGeneratingFun H ta tb γBar (q, qb)) qa -
        exactDiscreteForceMinus f ta tb γBar qa qb := by
  obtain ⟨L, hL, hL_eval⟩ := hasFDerivAt_typeIGeneratingFun_joint hab hW hqab hH hγBar htraj hbc
  have hL_qa := (hasFDerivAt_comp hL (hasFDerivAt_prodMk_left qa qb)).fderiv
  apply ext_inner_right ℝ; intro w
  rw [inner_sub_left, inner_neg_left, inner_gradVec_left, hL_qa,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hL_eval (w, 0),
    inner_zero_right, zero_sub,
    inner_exactDiscreteForceMinus_of_contDiffOn hab hW hqab hf (hγBar.of_le one_le_two) w]
  have hΦ1 := (contDiff_fst.comp_contDiffOn hγBar).of_le one_le_two
  have hcongr : (∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
      fderiv ℝ (fun x ↦ (γBar x t).1) (qa, qb) (w, 0)⟫_ℝ) =
      ∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
        fderiv ℝ (fun qa' ↦ (γBar (qa', qb) t).1) qa w⟫_ℝ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    have hsl := hasFDerivAt_slice_of_contDiffOn hW hΦ1 hqab ht
    have hsl_f : fderiv ℝ (fun x ↦ (γBar x t).1) (qa, qb) = _ := hsl.fderiv
    have hqa_f : fderiv ℝ (fun qa' ↦ (γBar (qa', qb) t).1) qa = _ :=
      (hasFDerivAt_comp hsl (hasFDerivAt_prodMk_left qa qb)).fderiv
    rw [hsl_f, hqa_f]; rfl
  rw [hcongr]; ring

/-- **Right Generating-Function Momentum Relation (Eq. 2.5)**:
$p_b = \nabla_{q_b} S(q_a, q_b; t_a, t_b) + f^+(q_a, q_b; t_a, t_b)$. -/
theorem eq_gradVec_typeIGeneratingFun_add_exactDiscreteForcePlus {n : ℕ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} (hab : ta < tb)
    {W : Set (ConfigSpace n × ConfigSpace n)} (hW : IsOpen W)
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hqab : (qa, qb) ∈ W) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb))
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc ta tb))
    (hγBar : ContDiffOn ℝ 2 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
      (W ×ˢ Set.Icc ta tb))
    (htraj : ∀ x ∈ W, IsForcedHamiltonianTrajectory H f ta tb (γBar x))
    (hbc : ∀ x ∈ W, (γBar x ta).1 = x.1 ∧ (γBar x tb).1 = x.2) :
    (γBar (qa, qb) tb).2 =
      gradVec (fun q ↦ typeIGeneratingFun H ta tb γBar (qa, q)) qb +
        exactDiscreteForcePlus f ta tb γBar qa qb := by
  obtain ⟨L, hL, hL_eval⟩ := hasFDerivAt_typeIGeneratingFun_joint hab hW hqab hH hγBar htraj hbc
  have hL_qb := (hasFDerivAt_comp hL (hasFDerivAt_prodMk_right qa qb)).fderiv
  apply ext_inner_right ℝ; intro w
  rw [inner_add_left, inner_gradVec_left, hL_qb,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hL_eval (0, w),
    inner_zero_right, sub_zero,
    inner_exactDiscreteForcePlus_of_contDiffOn hab hW hqab hf (hγBar.of_le one_le_two) w]
  have hΦ1 := (contDiff_fst.comp_contDiffOn hγBar).of_le one_le_two
  have hcongr : (∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
      fderiv ℝ (fun x ↦ (γBar x t).1) (qa, qb) (0, w)⟫_ℝ) =
      ∫ t in ta..tb, ⟪f (γBar (qa, qb) t, t),
        fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb w⟫_ℝ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    have hsl := hasFDerivAt_slice_of_contDiffOn hW hΦ1 hqab ht
    have hsl_f : fderiv ℝ (fun x ↦ (γBar x t).1) (qa, qb) = _ := hsl.fderiv
    have hqb_f : fderiv ℝ (fun qb' ↦ (γBar (qa, qb') t).1) qb = _ :=
      (hasFDerivAt_comp hsl (hasFDerivAt_prodMk_right qa qb)).fderiv
    rw [hsl_f, hqb_f]; rfl
  rw [hcongr]; ring
end GeneratingFunctionAndExactForces

/-! ### 3. Concrete Mechanical Realizations -/

section ConcreteRealizations
/-- Concrete arbitrary-dimension inhabitation of all Type-I generating-function hypotheses for the
forced particle $H(q, p, t) = \frac{1}{2}\|p\|^2$, $f(q, p, t) = F_0$ on `[ta, tb]` (`ta < tb`). -/
theorem exists_forcedFreeParticle_typeIGeneratingFun (n : ℕ) {ta tb : ℝ} (hab : ta < tb)
    (F₀ : ConfigSpace n) :
    let H : PhaseSpace n × ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x.1.2‖ ^ 2
    let f : PhaseSpace n × ℝ → ConfigSpace n := fun _ ↦ F₀
    ∃ γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n,
      ContDiffOn ℝ 2 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
        (Set.univ ×ˢ Set.Icc ta tb) ∧
      (∀ x : ConfigSpace n × ConfigSpace n, IsForcedHamiltonianTrajectory H f ta tb (γBar x)) ∧
      (∀ x : ConfigSpace n × ConfigSpace n, (γBar x ta).1 = x.1 ∧ (γBar x tb).1 = x.2) ∧
      (∀ qa qb : ConfigSpace n,
        (γBar (qa, qb) ta).2 =
          -gradVec (fun q ↦ typeIGeneratingFun H ta tb γBar (q, qb)) qa -
            exactDiscreteForceMinus f ta tb γBar qa qb ∧
        (γBar (qa, qb) tb).2 =
          gradVec (fun q ↦ typeIGeneratingFun H ta tb γBar (qa, q)) qb +
            exactDiscreteForcePlus f ta tb γBar qa qb) := by
  intro H f
  let Δt : ℝ := tb - ta
  have hΔt : Δt ≠ 0 := sub_ne_zero.mpr hab.ne'
  let γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n := fun x t ↦
    (x.1 + ((t - ta) / Δt) • (x.2 - x.1) - ((1 / 2 : ℝ) * (t - ta) * (tb - t)) • F₀,
      (Δt⁻¹) • (x.2 - x.1) + (t - (ta + tb) / 2) • F₀)
  have hγBar_c2 : ContDiffOn ℝ 2 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
      (Set.univ ×ˢ Set.Icc ta tb) := by dsimp only [γBar]; fun_prop
  have htraj : ∀ x : ConfigSpace n × ConfigSpace n,
      IsForcedHamiltonianTrajectory H f ta tb (γBar x) := fun x t _ ↦ by
    have hd_q1 : HasDerivAt (fun τ : ℝ ↦ (τ - ta) / Δt) (Δt⁻¹) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const ta).mul_const (Δt⁻¹)
    have hd_q2 : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (τ - ta) * (tb - τ))
        ((ta + tb) / 2 - t) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (τ - ta)) (1 / 2) t := by
        simpa using ((hasDerivAt_id t).sub_const ta).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun τ : ℝ ↦ tb - τ) (0 - 1) t :=
        (hasDerivAt_const t tb).sub (hasDerivAt_id t)
      convert h1.mul h2 using 1; ring
    have hd_q : HasDerivAt (fun τ ↦ (γBar x τ).1) ((γBar x t).2) t := by
      convert (((hasDerivAt_const t x.1).add (hd_q1.smul_const (x.2 - x.1))).sub
        (hd_q2.smul_const F₀)) using 1
      dsimp only [γBar]
      have hneg : -(((ta + tb) / 2 - t) • F₀) = (t - (ta + tb) / 2) • F₀ := by
        rw [← neg_smul]; congr 1; ring
      rw [zero_add, sub_eq_add_neg (_ • _), hneg]
    have hd_p : HasDerivAt (fun τ ↦ (γBar x τ).2) F₀ t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ - (ta + tb) / 2) 1 t := by
        simpa using (hasDerivAt_id t).sub_const ((ta + tb) / 2)
      convert (hasDerivAt_const t ((Δt⁻¹) • (x.2 - x.1))).add (h1.smul_const F₀) using 1; simp
    have hfv : forcedHamiltonianVecField H f (γBar x t) t = ((γBar x t).2, F₀) :=
      Prod.ext (by rw [forcedHamiltonianVecField_fst]; exact gradVec_half_norm_sq _)
        (by simp [forcedHamiltonianVecField_snd, H, f])
    rw [hfv]; exact (hasDerivAt_prod hd_q hd_p).hasDerivWithinAt
  have hbc : ∀ x : ConfigSpace n × ConfigSpace n,
      (γBar x ta).1 = x.1 ∧ (γBar x tb).1 = x.2 := fun x ↦
    ⟨by simp [γBar], by
      dsimp only [γBar, Δt]
      rw [div_self hΔt, one_smul, sub_self, mul_zero, zero_smul, sub_zero, add_sub_cancel]⟩
  have hH_c1 : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb) :=
    ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      (contDiff_snd.comp contDiff_fst))).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  exact ⟨γBar, hγBar_c2, htraj, hbc, fun qa qb ↦
    ⟨eq_neg_gradVec_typeIGeneratingFun_sub_exactDiscreteForceMinus
        hab isOpen_univ (Set.mem_univ (qa, qb)) hH_c1 continuousOn_const hγBar_c2
        (fun x _ ↦ htraj x) (fun x _ ↦ hbc x),
      eq_gradVec_typeIGeneratingFun_add_exactDiscreteForcePlus
        hab isOpen_univ (Set.mem_univ (qa, qb)) hH_c1 continuousOn_const hγBar_c2
        (fun x _ ↦ htraj x) (fun x _ ↦ hbc x)⟩⟩
end ConcreteRealizations

end Papers.arxiv_2608_19688
end
end
