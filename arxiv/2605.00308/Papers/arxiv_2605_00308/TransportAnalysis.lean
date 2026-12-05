module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.RelaxedPoisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Linear Transport Graph-Space Formulation and 1D Well-Posedness

Formalization of the Section 2 linear transport residual formulation directly on the graph space
$L^2_{\boldsymbol{\beta}}(\Omega)$ (`analysis.tex`, lines
105–117, equation (116)) in the non-trapping 1D case $\Omega = (-1, 1)$, $\boldsymbol{\beta} = 1$:

* `unitIntervalBeta`, `unitIntervalOutwardNormal`: unit velocity and outward normal on `(-1, 1)`.
* `inflowBoundary_unitInterval`, `inflowSurfaceMeasure_unitInterval_eq_dirac`: exact identification
  of $\Gamma_- = \{-1\}$ and $|\boldsymbol{\beta} \cdot \mathbf{n}| \sigma_\partial = \delta_{-1}$
  via zero-dimensional Euclidean Hausdorff measure (`TauCeti.hausdorffMeasure_zero_eq_count`).
* `advectionGraph1DEquivW1p`: linear isometric isomorphism
  $L^2_{\boldsymbol{\beta}}((-1, 1)) \simeq_{\ell^2} W^{1,2}((-1, 1))$.
* `inflowTraceGraph1DL`, `transportGraph1DOp`, `residualLoss_transportGraph1DOp_pow_two_div`:
  continuous linear inflow trace and transport residual operator directly on `AdvectionGraphSpace`
  satisfying the exact integral loss identity of equation (116).
* `transportGraph1DOp_bijective`, `exists_isWellPosed_transportGraph1DOp`: bijectivity and
  unconditional Banach well-posedness (`IsWellPosedResidualOp`) for every $\gamma > 0$.

Counterexamples illustrating the necessity of a non-trapping inflow hypothesis and why $H^1(\Omega)$
fails coercivity for higher-dimensional transport live in `TransportCounterexamples.lean`.

## Source correspondence

* `analysis.tex`, Section 2 (`lines 105–117`, equation (116)):
  `unitIntervalBeta`, `unitIntervalOutwardNormal`, `inflowBoundary_unitInterval`,
  `inflowSurfaceMeasure_unitInterval_eq_dirac`, `advectionGraph1DEquivW1p`, `inflowTraceGraph1DL`,
  `transportGraph1DOp`, `residualLoss_transportGraph1DOp_pow_two_div`,
  `transportGraph1DOp_bijective`, `exists_isWellPosed_transportGraph1DOp`.

## Formalization Notes

None (see `TransportCounterexamples.lean` for higher-dimensional boundary-trapping and $H^1$
coercivity counterexamples to `analysis.tex:105–117`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00308

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

section OneDGraphSpace

/-- Constant unit velocity field `β = e₀` on `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalBeta : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ realToFin1LIE 1

theorem unitIntervalBeta_def :
    unitIntervalBeta = fun _ : EuclideanSpace ℝ (Fin 1) ↦ realToFin1LIE 1 := rfl

@[simp, grind =] theorem unitIntervalBeta_apply (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalBeta x = realToFin1LIE 1 := rfl

/-- Outward unit normal field `n(x) = x` on `frontier unitIntervalOpens`. -/
def unitIntervalOutwardNormal : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ x

theorem unitIntervalOutwardNormal_def :
    unitIntervalOutwardNormal = fun x : EuclideanSpace ℝ (Fin 1) ↦ x := rfl

@[simp, grind =] theorem unitIntervalOutwardNormal_apply (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalOutwardNormal x = x := rfl

private lemma realToFin1LIE_preimage_unitInterval :
    realToFin1LIE ⁻¹' (unitIntervalOpens : Set E1) = Ioo (-1 : ℝ) 1 := by
  ext t
  rw [mem_preimage, unitIntervalOpens_def, mem_ball_zero_iff, realToFin1LIE.norm_map,
    Real.norm_eq_abs, abs_lt]
  rfl

private lemma realToFin1LIE_symm_mapsTo_unitInterval :
    MapsTo realToFin1LIE.symm (unitIntervalOpens : Set E1) (Ioo (-1 : ℝ) 1) := fun _ hx ↦ by
  rwa [← realToFin1LIE_preimage_unitInterval, mem_preimage, realToFin1LIE.apply_symm_apply]

theorem isBoundedLipschitzDomain_unitInterval :
    IsBoundedLipschitzDomain (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) :=
  MeasureTheory.isBoundedLipschitzDomain_ball one_pos 0 one_pos

theorem unitIntervalBeta_contDiff :
    ContDiffOn ℝ 1 unitIntervalBeta (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) :=
  contDiffOn_const

theorem unitIntervalBeta_bdd :
    ∃ C : ℝ, ∀ x ∈ (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
      ‖unitIntervalBeta x‖ ≤ C :=
  ⟨1, fun _ _ ↦ by rw [unitIntervalBeta_apply, realToFin1LIE.norm_map, norm_one]⟩

theorem unitIntervalBeta_solenoidal :
    IsSolenoidalOn unitIntervalOpens unitIntervalBeta :=
  isSolenoidalOn_of_trace_fderiv_eq_zero unitIntervalBeta_contDiff fun x _ ↦ by
    have hfd : fderiv ℝ unitIntervalBeta x = 0 := (hasFDerivAt_const (realToFin1LIE 1) x).fderiv
    rw [hfd]; simp

theorem unitIntervalBeta_outward_bdd :
    ∃ C : ℝ, ∀ x ∈ frontier (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
      |⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ| ≤ C :=
  ⟨1, fun x hx ↦ by
    refine (abs_real_inner_le_norm (unitIntervalBeta x) (unitIntervalOutwardNormal x)).trans ?_
    have h1 : ‖unitIntervalBeta x‖ = 1 := by
      rw [unitIntervalBeta_apply, realToFin1LIE.norm_map, norm_one]
    have h2 : ‖unitIntervalOutwardNormal x‖ = 1 :=
      (realToFin1LIE.symm.norm_map x).symm.trans
        ((Real.norm_eq_abs (x 0)).trans (unitInterval_abs_zero_of_mem_frontier hx))
    rw [h1, h2, mul_one]⟩

private lemma unitInterval_frontier_mem_iff (x : E1) :
    x ∈ frontier (unitIntervalOpens : Set E1) ↔
      x = realToFin1LIE (-1) ∨ x = realToFin1LIE 1 := by
  constructor
  · intro hx
    rcases abs_eq zero_le_one |>.mp (unitInterval_abs_zero_of_mem_frontier hx) with h1 | hm1
    · right; ext i; fin_cases i; simp [h1]
    · left; ext i; fin_cases i; simp [hm1]
  · rintro (rfl | rfl) <;>
      rw [unitIntervalOpens_def, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm,
        realToFin1LIE.norm_map, Real.norm_eq_abs] <;> norm_num

/-- Inflow boundary of `(-1, 1)` under `β = 1` is the singleton `{-1}`. -/
theorem inflowBoundary_unitInterval :
    inflowBoundary unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal =
      {realToFin1LIE (-1)} := by
  ext x
  rw [mem_inflowBoundary_iff, unitInterval_frontier_mem_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hlt⟩
    · rfl
    · exfalso
      simp [unitIntervalBeta_apply, unitIntervalOutwardNormal_apply] at hlt
      linarith
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    simp [unitIntervalBeta_apply, unitIntervalOutwardNormal_apply]

/-- Weighted inflow surface measure on `(-1, 1)` under `β = 1` equals `Measure.dirac (-1)`. -/
theorem inflowSurfaceMeasure_unitInterval_eq_dirac :
    inflowSurfaceMeasure unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal =
      Measure.dirac (realToFin1LIE (-1)) := by
  classical
  rw [inflowSurfaceMeasure_def, euclideanSurfaceMeasure_def]
  simp only [Nat.sub_self, Measure.euclideanHausdorffMeasure_zero,
    TauCeti.hausdorffMeasure_zero_eq_count]
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter isClosed_frontier.measurableSet), lintegral_count]
  have hsum : ∑' x : E1, (s ∩ frontier (unitIntervalOpens : Set E1)).indicator
      (fun x ↦ ENNReal.ofReal (if ⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ < 0
        then |⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ| else 0)) x =
      if realToFin1LIE (-1) ∈ s then 1 else 0 := by
    have hpt : ∀ x : E1, (s ∩ frontier (unitIntervalOpens : Set E1)).indicator
        (fun x ↦ ENNReal.ofReal (if ⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ < 0
          then |⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ| else 0)) x =
        if x = realToFin1LIE (-1) then (if realToFin1LIE (-1) ∈ s then 1 else 0) else 0 := by
      intro x
      by_cases hxm : x = realToFin1LIE (-1)
      · subst hxm
        have hfr : realToFin1LIE (-1) ∈ frontier (unitIntervalOpens : Set E1) :=
          (unitInterval_frontier_mem_iff _).mpr (Or.inl rfl)
        have hin : ⟪unitIntervalBeta (realToFin1LIE (-1)),
            unitIntervalOutwardNormal (realToFin1LIE (-1))⟫_ℝ = -1 := by
          rw [unitIntervalBeta_apply, unitIntervalOutwardNormal_apply, PiLp.inner_apply,
            Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, realToFin1LIE_apply,
            realToFin1LIE_apply]
          norm_num
        have hin_lt : ⟪unitIntervalBeta (realToFin1LIE (-1)),
            unitIntervalOutwardNormal (realToFin1LIE (-1))⟫_ℝ < 0 := by linarith only [hin]
        have habs : |⟪unitIntervalBeta (realToFin1LIE (-1)),
            unitIntervalOutwardNormal (realToFin1LIE (-1))⟫_ℝ| = 1 := by
          rw [hin]; norm_num
        by_cases hxs : realToFin1LIE (-1) ∈ s
        · have hmem : realToFin1LIE (-1) ∈ s ∩ frontier (unitIntervalOpens : Set E1) :=
            ⟨hxs, hfr⟩
          rw [indicator_of_mem hmem]
          simp only [hxs, hin_lt, ↓reduceIte, habs, ENNReal.ofReal_one]
        · have hnotmem : realToFin1LIE (-1) ∉ s ∩ frontier (unitIntervalOpens : Set E1) :=
            fun h ↦ hxs h.1
          rw [indicator_of_notMem hnotmem]
          simp only [hxs, ↓reduceIte]
      · simp only [hxm, ↓reduceIte]
        by_cases hxs : x ∈ s ∩ frontier (unitIntervalOpens : Set E1)
        · rcases (unitInterval_frontier_mem_iff x).mp hxs.2 with rfl | rfl
          · exact absurd rfl hxm
          · have hin : ⟪unitIntervalBeta (realToFin1LIE 1),
                unitIntervalOutwardNormal (realToFin1LIE 1)⟫_ℝ = 1 := by
              rw [unitIntervalBeta_apply, unitIntervalOutwardNormal_apply, PiLp.inner_apply,
                Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, realToFin1LIE_apply]
              norm_num
            have hnot_lt : ¬ ⟪unitIntervalBeta (realToFin1LIE 1),
                unitIntervalOutwardNormal (realToFin1LIE 1)⟫_ℝ < 0 := by linarith only [hin]
            rw [indicator_of_mem hxs]
            simp only [hnot_lt, ↓reduceIte, ENNReal.ofReal_zero]
        · rw [indicator_of_notMem hxs]
    simp_rw [hpt]
    exact tsum_ite_eq (realToFin1LIE (-1)) _
  rw [hsum, Measure.dirac_apply' _ hs, Set.indicator_apply]
  split_ifs <;> simp

theorem advectionGraph1D_to_w1p_mem
    (u : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    HasWeakFDerivOn volume unitIntervalOpens
      (advectionValueL unitIntervalOpens unitIntervalBeta u)
      (fun x ↦ innerSL ℝ ((realToFin1LIE.toContinuousLinearMap.compLpL 2
        (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))))
        (advectionDerivativeL unitIntervalOpens unitIntervalBeta u)) x)) := by
  let S := (unitIntervalOpens : Set E1)
  let μ := volume.restrict S
  let vL := advectionValueL unitIntervalOpens unitIntervalBeta u
  let gL := advectionDerivativeL unitIntervalOpens unitIntervalBeta u
  let gradL := realToFin1LIE.toContinuousLinearMap.compLpL 2 μ gL
  have hfin : volume S < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  rw [hasWeakFDerivOn_iff]
  intro v
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance,
    IntegrableOn.locallyIntegrableOn ((Lp.memLp vL).integrable one_le_two),
    ?_, fun φ ↦ ?_⟩
  · have hcomp : (fun x : E1 ↦ innerSL ℝ (gradL x) v) =ᵐ[μ] fun x ↦ (v 0) * gL x := by
      filter_upwards [realToFin1LIE.toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := 2) gL]
        with x hx
      rw [innerSL_apply_apply, hx, real_inner_comm]
      change ⟪v, realToFin1LIE (gL x)⟫_ℝ = v 0 * gL x
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        realToFin1LIE_apply]
      ring
    exact LocallyIntegrableOn.congr hcomp.symm
      (IntegrableOn.locallyIntegrableOn (((Lp.memLp gL).integrable one_le_two).const_mul (v 0)))
  · have hu_id := (mem_advectionGraphSubmodule_iff unitIntervalOpens unitIntervalBeta u.1).mp
      u.2 φ
    have hv_decomp : v = (v 0) • realToFin1LIE 1 := by
      ext i; fin_cases i; simp
    have hLHS : (∫ x, lineDeriv ℝ (φ : E1 → ℝ) x v • vL x) =
        v 0 * ∫ x in S, ⟪∇ (φ : E1 → ℝ) x, unitIntervalBeta x⟫_ℝ * (u.1 : WithLp 2 _).fst x := by
      have hsupp : ∫ x, lineDeriv ℝ (φ : E1 → ℝ) x v • vL x =
          ∫ x in S, lineDeriv ℝ (φ : E1 → ℝ) x v • vL x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hf0 : fderiv ℝ (φ : E1 → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset (tsupport_fderiv_subset
              ℝ h))
          rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, hf0,
            zero_apply, zero_smul]).symm
      rw [hsupp, ← integral_const_mul]
      refine setIntegral_congr_fun unitIntervalOpens.isOpen.measurableSet fun x _ ↦ ?_
      have hline : lineDeriv ℝ (φ : E1 → ℝ) x v =
          v 0 * ⟪∇ (φ : E1 → ℝ) x, unitIntervalBeta x⟫_ℝ := by
        rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
        conv_lhs => rw [hv_decomp]
        rw [map_smul, smul_eq_mul, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
          unitIntervalBeta_apply]
      rw [hline, smul_eq_mul, mul_assoc]
      rfl
    have hRHS : -∫ x, (φ : E1 → ℝ) x • innerSL ℝ (gradL x) v =
        -(v 0 * ∫ x in S, (φ : E1 → ℝ) x * (u.1 : WithLp 2 _).snd x) := by
      have hsupp : ∫ x, (φ : E1 → ℝ) x • innerSL ℝ (gradL x) v =
          ∫ x in S, (φ : E1 → ℝ) x • innerSL ℝ (gradL x) v :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), zero_smul]).symm
      rw [hsupp, ← integral_const_mul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [realToFin1LIE.toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := 2) gL]
        with x hx
      rw [innerSL_apply_apply, hx, real_inner_comm]
      change (φ : E1 → ℝ) x * ⟪v, realToFin1LIE (gL x)⟫_ℝ =
        v 0 * ((φ : E1 → ℝ) x * (u.1 : WithLp 2 _).snd x)
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        realToFin1LIE_apply]
      dsimp only [gL]
      rw [advectionDerivativeL_apply]
      ring
    rw [hLHS, hRHS, hu_id.2]
    ring

/-- Continuous injection `L²_β((-1, 1)) → W^{1,2}((-1, 1))` for unit constant advection
`unitIntervalBeta`. -/
def advectionGraph1DToW1p (u : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    W1p volume unitIntervalOpens 2 :=
  W1p.mk (advectionValueL unitIntervalOpens unitIntervalBeta u)
    (realToFin1LIE.toContinuousLinearMap.compLpL 2
      (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))))
      (advectionDerivativeL unitIntervalOpens unitIntervalBeta u))
    (advectionGraph1D_to_w1p_mem u)

/-- Definitional unfolding of `advectionGraph1DToW1p`. -/
theorem advectionGraph1DToW1p_def (u : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    advectionGraph1DToW1p u = W1p.mk (advectionValueL unitIntervalOpens unitIntervalBeta u)
      (realToFin1LIE.toContinuousLinearMap.compLpL 2
        (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))))
        (advectionDerivativeL unitIntervalOpens unitIntervalBeta u))
      (advectionGraph1D_to_w1p_mem u) := rfl

/-- Value projection of `advectionGraph1DToW1p`. -/
@[simp, grind =] theorem advectionGraph1DToW1p_value
    (u : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    W1p.value (advectionGraph1DToW1p u) =
      advectionValueL unitIntervalOpens unitIntervalBeta u :=
  W1p.value_mk _ _ _

/-- Gradient projection of `advectionGraph1DToW1p`. -/
@[simp, grind =] theorem advectionGraph1DToW1p_gradient
    (u : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    W1p.gradient (advectionGraph1DToW1p u) =
      realToFin1LIE.toContinuousLinearMap.compLpL 2
        (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))))
        (advectionDerivativeL unitIntervalOpens unitIntervalBeta u) :=
  W1p.gradient_mk _ _ _

/-- Linear isometric equivalence `L²_β((-1, 1)) ≃ₗᵢ[ℝ] W^{1,2}((-1, 1))` for unit constant
advection `unitIntervalBeta`. -/
def advectionGraph1DEquivW1p :
    AdvectionGraphSpace unitIntervalOpens unitIntervalBeta ≃ₗᵢ[ℝ]
      W1p volume unitIntervalOpens 2 where
  toFun := advectionGraph1DToW1p
  invFun w := advectionOfW1pL unitIntervalOpens unitIntervalBeta unitIntervalBeta_contDiff
    unitIntervalBeta_bdd unitIntervalBeta_solenoidal w
  map_add' u₁ u₂ := by
    apply W1p.ext
    · exact ((advectionGraph1DToW1p_value (u₁ + u₂)).trans (map_add _ u₁ u₂)).trans
        (((congrArg₂ (· + ·)
            ((advectionGraph1DToW1p_value u₁).symm.trans
              (W1p.valueL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2)
                (advectionGraph1DToW1p u₁)).symm)
            ((advectionGraph1DToW1p_value u₂).symm.trans
              (W1p.valueL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2)
                (advectionGraph1DToW1p u₂)).symm)).trans
          (map_add (W1p.valueL (mu := volume) (Omega := unitIntervalOpens) (p := 2))
            (advectionGraph1DToW1p u₁) (advectionGraph1DToW1p u₂)).symm).trans
          (W1p.valueL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2)
            (advectionGraph1DToW1p u₁ + advectionGraph1DToW1p u₂)))
    · exact ((advectionGraph1DToW1p_gradient (u₁ + u₂)).trans
        ((congrArg (realToFin1LIE.toContinuousLinearMap.compLpL 2 _) (map_add _ u₁ u₂)).trans
          (map_add _ _ _))).trans
        ((congrArg₂ (· + ·) (advectionGraph1DToW1p_gradient u₁).symm
          (advectionGraph1DToW1p_gradient u₂).symm).trans (W1p.gradient_add _ _).symm)
  map_smul' r u := by
    apply W1p.ext
    · exact ((advectionGraph1DToW1p_value (r • u)).trans (map_smul _ r u)).trans
        (((congrArg (r • ·)
            ((advectionGraph1DToW1p_value u).symm.trans
              (W1p.valueL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2)
                (advectionGraph1DToW1p u)).symm)).trans
          (map_smul (W1p.valueL (mu := volume) (Omega := unitIntervalOpens) (p := 2)) r
            (advectionGraph1DToW1p u)).symm).trans
          (W1p.valueL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2)
            (r • advectionGraph1DToW1p u)))
    · exact ((advectionGraph1DToW1p_gradient (r • u)).trans
        ((congrArg (realToFin1LIE.toContinuousLinearMap.compLpL 2 _) (map_smul _ r u)).trans
          (map_smul _ r _))).trans
        (((congrArg (r • ·)
            ((advectionGraph1DToW1p_gradient u).symm.trans
              (W1p.gradientL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2)
                (advectionGraph1DToW1p u)).symm)).trans
          (map_smul (W1p.gradientL (mu := volume) (Omega := unitIntervalOpens) (p := 2)) r
            (advectionGraph1DToW1p u)).symm).trans
          (W1p.gradientL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2)
            (r • advectionGraph1DToW1p u)))
  left_inv u := by
    apply Subtype.ext; apply (WithLp.ext_iff _).mpr; apply Prod.ext
    · change (advectionOfW1pL unitIntervalOpens unitIntervalBeta unitIntervalBeta_contDiff
        unitIntervalBeta_bdd unitIntervalBeta_solenoidal (advectionGraph1DToW1p u)).1.fst = _
      rw [advectionOfW1pL_apply, WithLp.toLp_fst, advectionGraph1DToW1p_value,
        advectionValueL_apply]
      rfl
    · change (advectionOfW1pL unitIntervalOpens unitIntervalBeta unitIntervalBeta_contDiff
        unitIntervalBeta_bdd unitIntervalBeta_solenoidal (advectionGraph1DToW1p u)).1.snd = _
      rw [advectionOfW1pL_apply, WithLp.toLp_snd, advectionGraph1DToW1p_gradient]
      apply Lp.ext
      let μ := volume.restrict (unitIntervalOpens : Set E1)
      let gL := advectionDerivativeL unitIntervalOpens unitIntervalBeta u
      filter_upwards [(memLp_inner_beta_field unitIntervalBeta_contDiff.continuousOn
          unitIntervalBeta_bdd.choose_spec _).coeFn_toLp,
        realToFin1LIE.toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := 2) gL] with x hx1 hx2
      rw [betaDotGradL_apply, hx1, hx2]
      change ⟪unitIntervalBeta x, realToFin1LIE (gL x)⟫_ℝ = (u.1 : WithLp 2 _).snd x
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        unitIntervalBeta_apply, realToFin1LIE_apply, realToFin1LIE_apply, mul_one]
      dsimp only [gL]
      rw [advectionDerivativeL_apply]
  right_inv w := by
    apply W1p.ext
    · change W1p.value (advectionGraph1DToW1p (advectionOfW1pL unitIntervalOpens unitIntervalBeta
        unitIntervalBeta_contDiff unitIntervalBeta_bdd unitIntervalBeta_solenoidal w)) = _
      rw [advectionGraph1DToW1p_value, advectionValueL_apply, advectionOfW1pL_apply,
        WithLp.toLp_fst]
    · change W1p.gradient (advectionGraph1DToW1p (advectionOfW1pL unitIntervalOpens
        unitIntervalBeta unitIntervalBeta_contDiff unitIntervalBeta_bdd
        unitIntervalBeta_solenoidal w)) = _
      rw [advectionGraph1DToW1p_gradient]
      apply Lp.ext
      let μ := volume.restrict (unitIntervalOpens : Set E1)
      filter_upwards [realToFin1LIE.toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := 2)
          (advectionDerivativeL unitIntervalOpens unitIntervalBeta
            (advectionOfW1pL unitIntervalOpens unitIntervalBeta unitIntervalBeta_contDiff
              unitIntervalBeta_bdd unitIntervalBeta_solenoidal w)),
        advectionDerivativeL_advectionOfW1pL_ae unitIntervalOpens unitIntervalBeta
          unitIntervalBeta_contDiff unitIntervalBeta_bdd unitIntervalBeta_solenoidal w]
        with x hx1 hx2
      rw [hx1]
      change realToFin1LIE _ = W1p.gradient w x
      rw [hx2]
      ext i; fin_cases i
      change (realToFin1LIE ⟪unitIntervalBeta x, W1p.gradient w x⟫_ℝ) 0 = W1p.gradient w x 0
      rw [realToFin1LIE_apply, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
        conj_trivial, unitIntervalBeta_apply, realToFin1LIE_apply, mul_one]
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let μ := volume.restrict (unitIntervalOpens : Set E1)
    let gL := advectionDerivativeL unitIntervalOpens unitIntervalBeta u
    have hgrad : ‖realToFin1LIE.toContinuousLinearMap.compLpL 2 μ gL‖ ^ 2 = ‖gL‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (realToFin1LIE.toContinuousLinearMap.compLpL 2 μ gL),
        ← Lp.integral_norm_sq_eq_norm_sq gL]
      refine integral_congr_ae ?_
      filter_upwards [realToFin1LIE.toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := 2) gL]
        with x hx
      rw [hx]
      change ‖realToFin1LIE (gL x)‖ ^ 2 = ‖gL x‖ ^ 2
      rw [realToFin1LIE.norm_map]
    exact ((W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (advectionGraph1DToW1p u)).trans
      (congrArg₂ (· + ·) (congrArg (fun z ↦ ‖z‖ ^ 2) (advectionGraph1DToW1p_value u))
        ((congrArg (fun z ↦ ‖z‖ ^ 2) (advectionGraph1DToW1p_gradient u)).trans hgrad))).trans
      (norm_advectionGraphSpace_sq unitIntervalOpens unitIntervalBeta u).symm

/-- Continuous linear inflow boundary trace on `AdvectionGraphSpace` over `(-1, 1)`. -/
def inflowTraceGraph1DL :
    AdvectionGraphSpace unitIntervalOpens unitIntervalBeta →L[ℝ]
      Lp ℝ 2 (inflowSurfaceMeasure unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal) :=
  (inflowTraceOfW1pL one_pos isBoundedLipschitzDomain_unitInterval unitIntervalBeta
    unitIntervalOutwardNormal unitIntervalBeta_outward_bdd).comp
    advectionGraph1DEquivW1p.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `inflowTraceGraph1DL`. -/
theorem inflowTraceGraph1DL_def :
    inflowTraceGraph1DL =
      (inflowTraceOfW1pL one_pos isBoundedLipschitzDomain_unitInterval unitIntervalBeta
        unitIntervalOutwardNormal unitIntervalBeta_outward_bdd).comp
        advectionGraph1DEquivW1p.toLinearIsometry.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `inflowTraceGraph1DL`. -/
@[simp, grind =] theorem inflowTraceGraph1DL_apply
    (u : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    inflowTraceGraph1DL u =
      inflowTraceOfW1pL one_pos isBoundedLipschitzDomain_unitInterval unitIntervalBeta
        unitIntervalOutwardNormal unitIntervalBeta_outward_bdd (advectionGraph1DEquivW1p u) := rfl

/-- Transport residual operator directly on `AdvectionGraphSpace unitIntervalOpens
unitIntervalBeta`: `v ↦ (β · ∇v, √γ • v|_{Γ_-})`. -/
def transportGraph1DOp (γ : ℝ) :
    AdvectionGraphSpace unitIntervalOpens unitIntervalBeta →L[ℝ]
      WithLp 2 (Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) ×
        Lp ℝ 2 (inflowSurfaceMeasure unitIntervalOpens unitIntervalBeta
          unitIntervalOutwardNormal)) :=
  weightedProdResidualOp (advectionDerivativeL unitIntervalOpens unitIntervalBeta)
    inflowTraceGraph1DL γ

/-- Definitional unfolding of `transportGraph1DOp`. -/
theorem transportGraph1DOp_def (γ : ℝ) :
    transportGraph1DOp γ =
      weightedProdResidualOp (advectionDerivativeL unitIntervalOpens unitIntervalBeta)
        inflowTraceGraph1DL γ := rfl

/-- Pointwise evaluation of `transportGraph1DOp`. -/
@[simp, grind =] theorem transportGraph1DOp_apply (γ : ℝ)
    (v : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    transportGraph1DOp γ v =
      WithLp.toLp 2 (advectionDerivativeL unitIntervalOpens unitIntervalBeta v,
        Real.sqrt γ • inflowTraceGraph1DL v) := rfl

/-- Exact equation (116) integral residual loss identity directly on `AdvectionGraphSpace` over
`(-1, 1)`. -/
theorem residualLoss_transportGraph1DOp_pow_two_div {γ : ℝ} (hγ : 0 ≤ γ)
    (fΩ : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))))
    (g : Lp ℝ 2 (inflowSurfaceMeasure unitIntervalOpens unitIntervalBeta
      unitIntervalOutwardNormal))
    {p : ℝ} (hp : 0 < p) (v : AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :
    residualLoss (transportGraph1DOp γ) (WithLp.toLp 2 (fΩ, Real.sqrt γ • g)) p v ^ (2 / p) =
      (∫ x in (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))),
        (advectionDerivativeL unitIntervalOpens unitIntervalBeta v x - fΩ x) ^ 2) +
        γ * ∫ x in inflowBoundary unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal,
          (inflowTraceGraph1DL v x - g x) ^ 2 *
            |⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ|
            ∂euclideanSurfaceMeasure (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [transportGraph1DOp_def]
  refine (residualLoss_weightedProdResidualOp_pow_two_div
    (advectionDerivativeL unitIntervalOpens unitIntervalBeta) inflowTraceGraph1DL
    hγ fΩ g hp v).trans ?_
  congr 1
  · exact lp_sub_norm_sq_eq_integral _ fΩ EventuallyEq.rfl
  · congr 1
    have hlp : ‖inflowTraceGraph1DL v - g‖ ^ 2 =
        ∫ x, (inflowTraceGraph1DL v x - g x) ^ 2 ∂inflowSurfaceMeasure unitIntervalOpens
          unitIntervalBeta unitIntervalOutwardNormal :=
      lp_sub_norm_sq_eq_integral (inflowTraceGraph1DL v) g EventuallyEq.rfl
    refine hlp.trans ?_
    let σ := euclideanSurfaceMeasure (unitIntervalOpens : Set E1)
    let w : E1 → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (if ⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ < 0
        then |⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ| else 0)
    let φ : E1 → ℝ := fun x ↦ (inflowTraceGraph1DL v x - g x) ^ 2
    have hmeas : MeasurableSet
        (inflowBoundary unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal) :=
      measurableSet_inflowBoundary_of_continuousOn unitIntervalOpens
        (continuous_const : Continuous unitIntervalBeta).continuousOn continuousOn_id
    have hw_meas : Measurable w := by
      have hinner_cont :
          Continuous fun x : E1 ↦ ⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ :=
        (continuous_const : Continuous unitIntervalBeta).inner continuous_id
      exact Measurable.ennreal_ofReal
        (Measurable.ite (measurableSet_lt hinner_cont.measurable measurable_const)
          (continuous_abs.comp hinner_cont).measurable measurable_const)
    have hchange :
        ∫ x, (inflowTraceGraph1DL v x - g x) ^ 2 ∂inflowSurfaceMeasure unitIntervalOpens
          unitIntervalBeta unitIntervalOutwardNormal = ∫ x, φ x ∂(σ.withDensity w) := rfl
    have hwd : ∫ x, φ x ∂(σ.withDensity w) = ∫ x, (w x).toReal • φ x ∂σ :=
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all σ fun _ ↦ ENNReal.ofReal_lt_top) φ
    let F : E1 → ℝ := fun x ↦ (inflowTraceGraph1DL v x - g x) ^ 2 *
      |⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ|
    have hrhs :
        ∫ x, (inflowBoundary unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal).indicator
          F x ∂σ =
        ∫ x in inflowBoundary unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal,
          F x ∂euclideanSurfaceMeasure (unitIntervalOpens : Set E1) :=
      integral_indicator hmeas
    refine hchange.trans (hwd.trans ((integral_congr_ae ?_).trans hrhs))
    filter_upwards [ae_mem_frontier_euclideanSurfaceMeasure unitIntervalOpens] with x hx
    by_cases hlt : ⟪unitIntervalBeta x, unitIntervalOutwardNormal x⟫_ℝ < 0
    · rw [Set.indicator_of_mem ((mem_inflowBoundary_iff _ _ _ _).mpr ⟨hx, hlt⟩)]
      simp only [w, φ, F, hlt, ↓reduceIte, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
        mul_comm]
    · rw [Set.indicator_of_notMem fun h ↦ hlt ((mem_inflowBoundary_iff _ _ _ _).mp h).2]
      simp only [w, hlt, ↓reduceIte, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]

private lemma continuousOn_primitive_Icc_1D {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1 : ℝ) 1) :
    ContinuousOn (fun t ↦ ∫ s in (-1 : ℝ)..t, f s) (Icc (-1 : ℝ) 1) :=
  (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc).mono
    (by rw [uIcc_of_le (by norm_num)])

private lemma hasWeakFDerivOn_Ioo_of_lineDeriv_1D {u u' : ℝ → ℝ}
    (h : HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ u u' 1) :
    HasWeakFDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ u
      (fun t ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (u' t)) :=
  hasWeakFDerivOn_iff.mpr fun v ↦ HasWeakLineDerivOn.congr_ae_deriv
    (by simpa only [smul_eq_mul, mul_one] using h.smul_direction v)
    (EventuallyEq.of_eq (by ext t; simp [ContinuousLinearMap.smulRight_apply]))

private lemma inner_realToFin1LIE_left (t : ℝ) (v : E1) : ⟪realToFin1LIE t, v⟫_ℝ = t * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

private lemma transportGraph1DOp_surj_from_w1p {γ : ℝ}
    (fΩ : Lp ℝ 2 (volume.restrict (unitIntervalOpens : Set E1)))
    (g : Lp ℝ 2 (inflowSurfaceMeasure unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal))
    (f₁ u₁ : ℝ → ℝ) (hu₁_cont : ContinuousOn u₁ (Icc (-1 : ℝ) 1))
    (hf₁_eq : ∀ t ∈ Ioo (-1 : ℝ) 1, f₁ t = fΩ (realToFin1LIE t))
    (hu₁_neg1 : Real.sqrt γ * u₁ (-1) = g (realToFin1LIE (-1)))
    (w : W1p volume unitIntervalOpens 2)
    (hw_val_ae : (W1p.value w : E1 → ℝ) =ᵐ[volume.restrict (unitIntervalOpens : Set E1)]
      (u₁ ∘ realToFin1LIE.symm))
    (hw_grad_ae : (W1p.gradient w : E1 → E1) =ᵐ[volume.restrict (unitIntervalOpens : Set E1)]
      fun x ↦ realToFin1LIE (f₁ (realToFin1LIE.symm x))) :
    transportGraph1DOp γ (advectionGraph1DEquivW1p.symm w) = WithLp.toLp 2 (fΩ, g) := by
  let ν := inflowSurfaceMeasure unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal
  refine (WithLp.ext_iff _).mpr (Prod.ext ?_ ?_)
  · apply Lp.ext
    have hfst : (transportGraph1DOp γ (advectionGraph1DEquivW1p.symm w)).ofLp.fst =
        advectionDerivativeL unitIntervalOpens unitIntervalBeta
          (advectionOfW1pL unitIntervalOpens unitIntervalBeta unitIntervalBeta_contDiff
            unitIntervalBeta_bdd unitIntervalBeta_solenoidal w) := rfl
    rw [hfst]
    filter_upwards [advectionDerivativeL_advectionOfW1pL_ae unitIntervalOpens unitIntervalBeta
        unitIntervalBeta_contDiff unitIntervalBeta_bdd unitIntervalBeta_solenoidal w,
      hw_grad_ae, ae_restrict_mem unitIntervalOpens.isOpen.measurableSet] with x hx1 hxg hxS
    have hinner : ⟪unitIntervalBeta x, (W1p.gradient w : E1 → E1) x⟫_ℝ =
        ⟪unitIntervalBeta x, realToFin1LIE (f₁ (realToFin1LIE.symm x))⟫_ℝ :=
      congrArg (⟪unitIntervalBeta x, ·⟫_ℝ) hxg
    rw [hx1, hinner, unitIntervalBeta_apply, inner_realToFin1LIE_left, one_mul,
      realToFin1LIE_apply, hf₁_eq _ (realToFin1LIE_symm_mapsTo_unitInterval hxS),
      realToFin1LIE.apply_symm_apply]
  · apply Lp.ext
    have hmaps_cl :
        MapsTo realToFin1LIE.symm (closure (unitIntervalOpens : Set E1)) (Icc (-1 : ℝ) 1) :=
      fun x hx ↦ abs_le.mp (le_of_eq_of_le (Real.norm_eq_abs _).symm
        ((realToFin1LIE.symm.norm_map x).trans_le (by
          rwa [unitIntervalOpens_def, closure_ball _ one_ne_zero,
            mem_closedBall_zero_iff] at hx)))
    have hu0_cont :
        ContinuousOn (u₁ ∘ realToFin1LIE.symm) (closure (unitIntervalOpens : Set E1)) :=
      hu₁_cont.comp realToFin1LIE.symm.continuous.continuousOn hmaps_cl
    have hfr := frontierTraceEuclidL_ae_eq_of_continuousOn one_pos
      isBoundedLipschitzDomain_unitInterval hu0_cont hw_val_ae
    have hw_eq : advectionGraph1DEquivW1p (advectionGraph1DEquivW1p.symm w) = w :=
      advectionGraph1DEquivW1p.apply_symm_apply w
    have htr_ae : (inflowTraceGraph1DL (advectionGraph1DEquivW1p.symm w) : E1 → ℝ) =ᵐ[ν]
        (u₁ ∘ realToFin1LIE.symm) := by
      rw [inflowTraceGraph1DL_apply, hw_eq]
      exact (inflowTraceOfW1pL_ae one_pos isBoundedLipschitzDomain_unitInterval unitIntervalBeta
        unitIntervalOutwardNormal unitIntervalBeta_outward_bdd w).trans
        ((withDensity_absolutelyContinuous _ _).ae_eq hfr)
    have hdir : ∀ᵐ x ∂ν, x = realToFin1LIE (-1) := by
      rw [ae_iff]
      dsimp only [ν]
      rw [inflowSurfaceMeasure_unitInterval_eq_dirac,
        show {a : E1 | ¬ a = realToFin1LIE (-1)} = ({realToFin1LIE (-1)} : Set E1)ᶜ from rfl,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    have hsnd : (transportGraph1DOp γ (advectionGraph1DEquivW1p.symm w)).ofLp.snd =
        Real.sqrt γ • inflowTraceGraph1DL (advectionGraph1DEquivW1p.symm w) := rfl
    rw [hsnd]
    filter_upwards [Lp.coeFn_smul (Real.sqrt γ)
        (inflowTraceGraph1DL (advectionGraph1DEquivW1p.symm w)), htr_ae, hdir]
      with x hsm hu hxpt
    rw [hsm, Pi.smul_apply, hu, smul_eq_mul, hxpt, Function.comp_apply,
      realToFin1LIE.symm_apply_apply (-1), hu₁_neg1]

/-- Bijectivity of `transportGraph1DOp γ` directly on `AdvectionGraphSpace unitIntervalOpens
unitIntervalBeta` for `0 < γ`. -/
theorem transportGraph1DOp_bijective {γ : ℝ} (hγ : 0 < γ) :
    Function.Bijective (transportGraph1DOp γ) := by
  let S := (unitIntervalOpens : Set E1)
  let μ := volume.restrict S
  let σ := euclideanSurfaceMeasure S
  let ν := inflowSurfaceMeasure unitIntervalOpens unitIntervalBeta unitIntervalOutwardNormal
  let I : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  let μI := volume.restrict (I : Set ℝ)
  have hI : MeasurableSet (I : Set ℝ) := isOpen_Ioo.measurableSet
  have hmp_res : MeasurePreserving realToFin1LIE μI μ := by
    have h :=
      realToFin1LIE.measurePreserving.restrict_preimage unitIntervalOpens.isOpen.measurableSet
    rwa [realToFin1LIE_preimage_unitInterval] at h
  have hmp_symm : MeasurePreserving realToFin1LIE.symm μ μI := by
    have hpre : realToFin1LIE.symm ⁻¹' (I : Set ℝ) = S := Set.ext fun x ↦ by
      change realToFin1LIE.symm x ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ S
      rw [← realToFin1LIE_preimage_unitInterval, mem_preimage, realToFin1LIE.apply_symm_apply]
    have h := realToFin1LIE.symm.measurePreserving.restrict_preimage hI
    rwa [hpre] at h
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hd0 : advectionDerivativeL unitIntervalOpens unitIntervalBeta v = 0 :=
      congrArg WithLp.fst hv
    have htr0 : inflowTraceGraph1DL v = 0 :=
      (smul_eq_zero.mp (congrArg WithLp.snd hv)).resolve_left (Real.sqrt_pos.mpr hγ).ne'
    let w : W1p volume unitIntervalOpens 2 := advectionGraph1DEquivW1p v
    have hw_grad0 : W1p.gradient w = 0 := by
      change W1p.gradient (advectionGraph1DToW1p v) = 0
      rw [advectionGraph1DToW1p_gradient]
      have heq := congrArg (realToFin1LIE.toContinuousLinearMap.compLpL 2 μ) hd0
      rw [map_zero] at heq
      exact heq
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
      (convex_ball (0 : E1) 1).isPreconnected hw_grad0
    have hfr_c := frontierTraceEuclidL_ae_eq_of_continuousOn one_pos
      isBoundedLipschitzDomain_unitInterval (continuousOn_const : ContinuousOn (fun _ : E1 ↦ c) _)
      hc
    have hin_c : (inflowTraceGraph1DL v : E1 → ℝ) =ᵐ[ν] fun _ ↦ c := by
      rw [inflowTraceGraph1DL_apply]
      exact (inflowTraceOfW1pL_ae one_pos isBoundedLipschitzDomain_unitInterval unitIntervalBeta
        unitIntervalOutwardNormal unitIntervalBeta_outward_bdd w).trans
        ((withDensity_absolutelyContinuous _ _).ae_eq hfr_c)
    have hzero_c : (fun _ : E1 ↦ (0 : ℝ)) =ᵐ[ν] fun _ ↦ c :=
      (Lp.coeFn_zero ℝ 2 ν).symm.trans (htr0 ▸ hin_c)
    have hne_zero : ν ≠ 0 := fun h ↦ by
      have h1 := congrArg (· Set.univ) h
      dsimp only [ν] at h1
      rw [inflowSurfaceMeasure_unitInterval_eq_dirac, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _)] at h1
      simp at h1
    have : (ae ν).NeBot := ae_neBot.mpr hne_zero
    obtain ⟨_, h0c⟩ := hzero_c.exists
    have hc0 : c = 0 := h0c.symm
    have hw_val0 : W1p.value w = W1p.value 0 := by
      rw [← W1p.valueL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2) 0, map_zero]
      exact Lp.ext (by
        filter_upwards [hc, Lp.coeFn_zero ℝ 2 μ] with x hxc hx0
        rw [hxc, hx0, Pi.zero_apply, hc0])
    have hw_grad_eq0 : W1p.gradient w = W1p.gradient 0 := by
      rw [hw_grad0, ← W1p.gradientL_apply (mu := volume) (Omega := unitIntervalOpens) (p := 2) 0,
        map_zero]
    have hw0 : w = 0 := W1p.ext hw_val0 hw_grad_eq0
    exact advectionGraph1DEquivW1p.injective (hw0.trans (map_zero advectionGraph1DEquivW1p).symm)
  · intro y
    let fΩ := y.fst
    let g := y.snd
    let c₀ : ℝ := g (realToFin1LIE (-1)) / Real.sqrt γ
    let f₁ : ℝ → ℝ := fun t ↦ if t ∈ Ioo (-1 : ℝ) 1 then fΩ (realToFin1LIE t) else 0
    have hI_fin : IsFiniteMeasure μI := ⟨by
      rw [Measure.restrict_apply_univ]
      change volume (Ioo (-1 : ℝ) 1) < ⊤
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    have hf₁_memLp : MemLp f₁ 2 μI := ((Lp.memLp fΩ).comp_measurePreserving hmp_res).ae_eq <| by
      filter_upwards [ae_restrict_mem hI] with t (ht : t ∈ Ioo (-1 : ℝ) 1)
      change fΩ (realToFin1LIE t) = if t ∈ Ioo (-1 : ℝ) 1 then fΩ (realToFin1LIE t) else 0
      simp [ht]
    have hf₁_intOn : IntegrableOn f₁ (Ioo (-1 : ℝ) 1) volume := hf₁_memLp.integrable one_le_two
    let u₁ : ℝ → ℝ := fun t ↦ c₀ + ∫ s in (-1 : ℝ)..t, f₁ s
    have hu₁_cont : ContinuousOn u₁ (Icc (-1 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_primitive_Icc_1D
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hf₁_intOn))
    have hu₁_line : HasWeakLineDerivOn volume I u₁ f₁ 1 :=
      ((hasWeakLineDerivOn_const c₀).add
        (hasWeakLineDerivOn_intervalIntegral_left hf₁_intOn)).congr_ae_deriv
        (EventuallyEq.of_eq (funext fun t ↦ zero_add (f₁ t)))
    have hw_u₁ := hasWeakFDerivOn_Ioo_of_lineDeriv_1D hu₁_line
    let u₀ : E1 → ℝ := u₁ ∘ realToFin1LIE.symm
    let g₀ : E1 → E1 := fun x ↦ realToFin1LIE (f₁ (realToFin1LIE.symm x))
    have hu₁_memLp : MemLp u₁ 2 μI := by
      obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hu₁_cont.norm
      refine MemLp.of_bound ((hu₁_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable hI)
        (max C 0) ?_
      filter_upwards [ae_restrict_mem hI] with t ht
      exact (hC ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
    have hu₀_memLp : MemLp u₀ 2 μ := hu₁_memLp.comp_measurePreserving hmp_symm
    have hg₀_memLp : MemLp g₀ 2 μ :=
      realToFin1LIE.toContinuousLinearMap.comp_memLp' (hf₁_memLp.comp_measurePreserving hmp_symm)
    have hw_u₀ : HasWeakFDerivOn volume unitIntervalOpens u₀ fun x ↦ innerSL ℝ (g₀ x) := by
      refine (hw_u₁.comp_continuousLinearEquiv realToFin1LIE.symm.toContinuousLinearEquiv
        realToFin1LIE.symm.measurePreserving realToFin1LIE_symm_mapsTo_unitInterval).congr_ae_deriv
        (ae_of_all _ fun x ↦ ?_)
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, realToFin1LIE_symm_apply, smul_eq_mul, innerSL_apply_apply]
      change v 0 * f₁ (x 0) = ⟪g₀ x, v⟫_ℝ
      rw [inner_realToFin1LIE_left, realToFin1LIE_symm_apply, mul_comm]
    let uL := hu₀_memLp.toLp u₀
    let gL := hg₀_memLp.toLp g₀
    have hw_grad : HasWeakFDerivOn volume unitIntervalOpens uL fun x ↦ innerSL ℝ (gL x) :=
      (hw_u₀.congr_ae hu₀_memLp.coeFn_toLp.symm).congr_ae_deriv <| by
        filter_upwards [hg₀_memLp.coeFn_toLp] with x hx; rw [hx]
    have hf₁_eq : ∀ t ∈ Ioo (-1 : ℝ) 1, f₁ t = fΩ (realToFin1LIE t) := fun t ht ↦ by
      dsimp only [f₁]; simp only [ht, ↓reduceIte]
    have hu₁_neg1 : Real.sqrt γ * u₁ (-1) = g (realToFin1LIE (-1)) := by
      dsimp only [u₁, c₀]
      rw [intervalIntegral.integral_same, add_zero, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hγ).ne']
    let w : W1p volume unitIntervalOpens 2 := W1p.mk uL gL hw_grad
    refine ⟨advectionGraph1DEquivW1p.symm w,
      (transportGraph1DOp_surj_from_w1p fΩ g f₁ u₁ hu₁_cont hf₁_eq hu₁_neg1 w ?_ ?_).trans ?_⟩
    · rw [W1p.value_mk]; exact hu₀_memLp.coeFn_toLp
    · rw [W1p.gradient_mk]; exact hg₀_memLp.coeFn_toLp
    · rfl

/-- Unconditional Banach well-posedness of `transportGraph1DOp γ` (`γ > 0`) on the graph space
`AdvectionGraphSpace unitIntervalOpens unitIntervalBeta` under standard Lean axioms. -/
theorem exists_isWellPosed_transportGraph1DOp {γ : ℝ} (hγ : 0 < γ) :
    ∃ C_T α : ℝ, IsWellPosedResidualOp (transportGraph1DOp γ) C_T α :=
  have : CompleteSpace (AdvectionGraphSpace unitIntervalOpens unitIntervalBeta) :=
    completeSpace_advectionGraphSpace unitIntervalOpens unitIntervalBeta_contDiff.continuousOn
  isWellPosedResidualOp_of_bijective (transportGraph1DOp γ) (transportGraph1DOp_bijective hγ)

end OneDGraphSpace

end Papers.arxiv_2605_00308
