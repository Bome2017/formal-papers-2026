module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Papers.arxiv_2610_25745.HyperbolicDefs

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hyperbolic Angle Variation, Curvature Derivatives, Smoothness, and Calabi Flow

Formalizes the hyperbolic vertex-scaling angle variation formula (`Lem: HVP`, `Eq:VP1`,
`eq:theta_ui`), curvature partial derivative formulas (`remark: hkiujkiui`, `Eq:hvdkdu1`,
`Eq:hvdkdu2`, `Eq:hVCLBF`), the Glickenstein–Thomas hyperbolic area variation formula
(`remark: hdarea`, `eq:ddarea`), uniform curvature and derivative bounds, smoothness (`ContDiffAt`)
of hyperbolic angles, curvatures, and the Calabi flow operator, and `IsHyperCalabiFlowSolution`
(`Def:VCLBF`).

## Main declarations

- `Papers.arxiv_2610_25745.hasDerivWithinAt_hyperConformalScale`,
  `Papers.arxiv_2610_25745.hasDerivAt_hyperConformalScale`.
- `Papers.arxiv_2610_25745.hyperEdgeWeight_two_eq_half_tan`,
  `Papers.arxiv_2610_25745.hasDerivWithinAt_hyperTriAngle_conformalScale`,
  `Papers.arxiv_2610_25745.hasDerivAt_hyperTriAngle_conformalScale`,
  `Papers.arxiv_2610_25745.hasDerivWithinAt_hyperTriArea_conformalScale`,
  `Papers.arxiv_2610_25745.hasDerivAt_hyperTriArea_conformalScale`.
- `Papers.arxiv_2610_25745.hasDerivWithinAt_hyperCurvature_conformalScale`,
  `Papers.arxiv_2610_25745.hasDerivAt_hyperCurvature_conformalScale`,
  `Papers.arxiv_2610_25745.hyperCurvatureDeriv`,
  `Papers.arxiv_2610_25745.hyperCurvatureDeriv_def`,
  `Papers.arxiv_2610_25745.hyperCurvatureDeriv_symm`,
  `Papers.arxiv_2610_25745.hyperCurvatureFlowRHS_eq_neg_sum_deriv`.
- `Papers.arxiv_2610_25745.IsHyperCalabiFlowSolution`,
  `Papers.arxiv_2610_25745.isHyperCalabiFlowSolution_def`,
  `Papers.arxiv_2610_25745.abs_hyperCurvature_le`,
  `Papers.arxiv_2610_25745.hyperCurvature_bounds`,
  `Papers.arxiv_2610_25745.hyperCurvatureDeriv_bounds`.
- `Papers.arxiv_2610_25745.contDiffAt_hyperTriAngle_conformalScale`,
  `Papers.arxiv_2610_25745.contDiffAt_hyperCurvature_conformalScale`,
  `Papers.arxiv_2610_25745.contDiffAt_hyperCurvatureFlowRHS`.

## Source correspondence

Corresponds to Section 1.2 (`Def:VCLBF`) and Section 3.1 (`Lem: HVP`, `remark: hkiujkiui`,
`remark: hdarea`, `Eq:VP1`, `Eq:hvdkdu1`, `Eq:hvdkdu2`, `Eq:hVCLBF`, `eq:ddarea`, `eq:theta_ui`)
and the curvature/first-derivative bounds in Section 3.2 of Yuerong Bian and Xu Xu,
*Combinatorial Calabi Flows on Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set
open scoped ContDiff

section HyperbolicVariationSection

variable {V : Type*}

/-! ### 1. Edge-Length and Angle Variation (`Lem: HVP`, `eq:theta_ui`) -/

/-- Edge-length derivative along hyperbolic vertex scaling:
`d/dt (u(t) * d₀)_{ij} = tanh((u(t₀) * d₀)_{ij} / 2) * (u'_i + u'_j)`. -/
theorem hasDerivWithinAt_hyperConformalScale (d₀ : V → V → ℝ) {i j : V} {u : ℝ → V → ℝ}
    {di dj : ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdi : HasDerivWithinAt (fun t ↦ u t i) di s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) dj s t₀) :
    HasDerivWithinAt (fun t ↦ hyperConformalScale (u t) d₀ i j)
      (Real.tanh (hyperConformalScale (u t₀) d₀ i j / 2) * (di + dj)) s t₀ := by
  let g : ℝ → ℝ := fun t ↦ Real.exp ((u t i + u t j) / 2) * Real.sinh (d₀ i j / 2)
  have hg : HasDerivWithinAt g ((di + dj) / 2 * g t₀) s t₀ := by
    have hexp := ((hdi.add hdj).div_const 2).exp
    simpa [g, mul_comm, mul_assoc] using hexp.mul_const (Real.sinh (d₀ i j / 2))
  have hars := (hg.arsinh).const_mul (2 : ℝ)
  have hfun : (fun t ↦ 2 * Real.arsinh (g t)) = fun t ↦ hyperConformalScale (u t) d₀ i j := by
    ext t; rw [hyperConformalScale_apply]
  rw [hfun] at hars
  refine hars.congr_deriv ?_
  have hsinh : g t₀ = Real.sinh (hyperConformalScale (u t₀) d₀ i j / 2) := by
    rw [sinh_half_hyperConformalScale]
  have hsq : √(1 + g t₀ ^ 2) = Real.cosh (hyperConformalScale (u t₀) d₀ i j / 2) := by
    have h1 : 1 + g t₀ ^ 2 = Real.cosh (hyperConformalScale (u t₀) d₀ i j / 2) ^ 2 := by
      rw [hsinh]; linarith [Real.cosh_sq_sub_sinh_sq (hyperConformalScale (u t₀) d₀ i j / 2)]
    rw [h1, Real.sqrt_sq (Real.cosh_pos _).le]
  rw [smul_eq_mul, hsq, hsinh, Real.tanh_eq_sinh_div_cosh]
  ring

theorem hasDerivAt_hyperConformalScale (d₀ : V → V → ℝ) {i j : V} {u : ℝ → V → ℝ}
    {di dj t₀ : ℝ}
    (hdi : HasDerivAt (fun t ↦ u t i) di t₀) (hdj : HasDerivAt (fun t ↦ u t j) dj t₀) :
    HasDerivAt (fun t ↦ hyperConformalScale (u t) d₀ i j)
      (Real.tanh (hyperConformalScale (u t₀) d₀ i j / 2) * (di + dj)) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_hyperConformalScale d₀ hdi.hasDerivWithinAt
    hdj.hasDerivWithinAt)

/-- Half-angle tangent formula for hyperbolic angle variation (`Lem: HVP`, `Eq:VP1`):
for an admissible hyperbolic triangle `{i, j, k}` with vertex scaling `ε ≡ 0`, the edge weight
`hyperEdgeWeight (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2` equals
`(1 / (2 cosh²(d̃_{ij}/2))) * tan((θ̃_i + θ̃_j - θ̃_k) / 2)`. -/
theorem hyperEdgeWeight_two_eq_half_tan {d : V → V → ℝ} (hd_symm : ∀ a b, d a b = d b a)
    {i j k : V} (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) {u : V → ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    hyperEdgeWeight (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2 =
      (1 / (2 * Real.cosh (hyperConformalScale u d i j / 2) ^ 2)) *
        Real.tan (hyperHalfAngleDiff (hyperConformalScale u d) i j k) := by
  let d' := hyperConformalScale u d
  obtain ⟨h0, h1, h2⟩ :=
    hyperTriAngle_conformalScale_eq_hyperAngle_all hd_symm hij.le hik.le hjk.le hadm
  have hhd_eq : hyperHalfAngleDiff d' i j k =
      (hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0 +
        hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1 -
        hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2) / 2 := by
    rw [hyperHalfAngleDiff_def, ← h0, ← h1, ← h2]
  have hc_all := hyperCoshEdgeLen_vertexScaling d u (i := i) (j := j) (k := k)
  set c0 := hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0
  set c1 := hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1
  set c2 := hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2
  have hc0_gt : 1 < c0 := hadm.2.1 0
  have hc1_gt : 1 < c1 := hadm.2.1 1
  have hc2_gt : 1 < c2 := hadm.2.1 2
  have hG_pos : 0 < hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] :=
    hadm.hyperGramDet_pos
  have hsG : 0 < Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :=
    Real.sqrt_pos.mpr hG_pos
  have hsG_sq : Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) ^ 2 =
      hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] := Real.sq_sqrt hG_pos.le
  have hw_eq : hyperEdgeWeight (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2 =
      (c0 + c1 - c2 - 1) /
        ((c2 + 1) * Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k])) := by
    have hpv : HyperParamValid (fun _ : Fin 3 ↦ (0 : ℝ)) ![u i, u j, u k] :=
      fun _ h1 ↦ absurd h1 zero_ne_one
    rw [hyperEdgeWeight_def, hyperEdgeWeightNum_eq_cosLaw (fun _ ↦ Or.inl rfl) hpv 2,
      triNext_two, triPrev_two]
    simp only [hyperVertexCosh_zero]
    change (1 * (c2 * c0 - c1) + 1 * (c2 * c1 - c0) + 1 * (1 - c2 ^ 2)) /
        ((c2 ^ 2 - 1) * Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k])) = _
    have hc2_ne : c2 - 1 ≠ 0 := by linarith
    have hc2p_ne : c2 + 1 ≠ 0 := by linarith
    have hsG_ne : Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) ≠ 0 :=
      hsG.ne'
    have hnum_id : 1 * (c2 * c0 - c1) + 1 * (c2 * c1 - c0) + 1 * (1 - c2 ^ 2) =
        (c2 - 1) * (c0 + c1 - c2 - 1) := by ring
    have hden_id : c2 ^ 2 - 1 = (c2 - 1) * (c2 + 1) := by ring
    rw [hnum_id, hden_id]
    field_simp
  set a0 := hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 0
  set a1 := hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1
  set a2 := hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2
  have ha0_pos := hyperAngle_pos hadm 0
  have ha1_pos := hyperAngle_pos hadm 1
  have ha2_pos := hyperAngle_pos hadm 2
  have harea := hyperArea_pos hadm
  rw [hyperArea_def, Fin.sum_univ_three] at harea
  have hdiff_bd : -(Real.pi / 2) < (a0 + a1 - a2) / 2 ∧ (a0 + a1 - a2) / 2 < Real.pi / 2 := by
    constructor <;> linarith
  have hcos_half_pos : 0 < Real.cos ((a0 + a1 - a2) / 2) :=
    Real.cos_pos_of_mem_Ioo hdiff_bd
  have htan_id : Real.tan ((a0 + a1 - a2) / 2) =
      Real.sin (a0 + a1 - a2) / (1 + Real.cos (a0 + a1 - a2)) := by
    have hs := Real.sin_two_mul ((a0 + a1 - a2) / 2)
    have hc := Real.cos_two_mul ((a0 + a1 - a2) / 2)
    rw [show 2 * ((a0 + a1 - a2) / 2) = a0 + a1 - a2 by ring] at hs hc
    rw [Real.tan_eq_sin_div_cos, hs, hc]
    have hcos_ne : Real.cos ((a0 + a1 - a2) / 2) ≠ 0 := hcos_half_pos.ne'
    rw [show 1 + (2 * Real.cos ((a0 + a1 - a2) / 2) ^ 2 - 1) =
        2 * Real.cos ((a0 + a1 - a2) / 2) ^ 2 by ring]
    field_simp
  have hd0 : 0 < c0 ^ 2 - 1 := by nlinarith
  have hd1 : 0 < c1 ^ 2 - 1 := by nlinarith
  have hd2 : 0 < c2 ^ 2 - 1 := by nlinarith
  set s0 := Real.sqrt (c0 ^ 2 - 1)
  set s1 := Real.sqrt (c1 ^ 2 - 1)
  set s2 := Real.sqrt (c2 ^ 2 - 1)
  set sG := Real.sqrt (hyperGramDet (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k])
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hd0
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hd1
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hd2
  have hs0_sq : s0 ^ 2 = c0 ^ 2 - 1 := Real.sq_sqrt hd0.le
  have hs1_sq : s1 ^ 2 = c1 ^ 2 - 1 := Real.sq_sqrt hd1.le
  have hs2_sq : s2 ^ 2 = c2 ^ 2 - 1 := Real.sq_sqrt hd2.le
  have hcos0 : Real.cos a0 = (c1 * c2 - c0) / (s1 * s2) := by
    change Real.cos (hyperAngle _ _ _ 0) = _
    rw [hadm.cos_hyperAngle 0, hadm.hyperCosAngle_eq_coshEdge 0, triNext_zero, triPrev_zero]
  have hcos1 : Real.cos a1 = (c2 * c0 - c1) / (s2 * s0) := by
    change Real.cos (hyperAngle _ _ _ 1) = _
    rw [hadm.cos_hyperAngle 1, hadm.hyperCosAngle_eq_coshEdge 1, triNext_one, triPrev_one]
  have hcos2 : Real.cos a2 = (c0 * c1 - c2) / (s0 * s1) := by
    change Real.cos (hyperAngle _ _ _ 2) = _
    rw [hadm.cos_hyperAngle 2, hadm.hyperCosAngle_eq_coshEdge 2, triNext_two, triPrev_two]
  have hsin0 : Real.sin a0 = sG / (s1 * s2) := by
    change Real.sin (hyperAngle _ _ _ 0) = _
    rw [hadm.sin_hyperAngle 0, triNext_zero, triPrev_zero]
  have hsin1 : Real.sin a1 = sG / (s2 * s0) := by
    change Real.sin (hyperAngle _ _ _ 1) = _
    rw [hadm.sin_hyperAngle 1, triNext_one, triPrev_one]
  have hsin2 : Real.sin a2 = sG / (s0 * s1) := by
    change Real.sin (hyperAngle _ _ _ 2) = _
    rw [hadm.sin_hyperAngle 2, triNext_two, triPrev_two]
  have hcosh_half_sq' : 2 * Real.cosh (d' i j / 2) ^ 2 = c2 + 1 := by
    have hch := Real.cosh_two_mul (d' i j / 2)
    have hsq := Real.cosh_sq_sub_sinh_sq (d' i j / 2)
    rw [show 2 * (d' i j / 2) = d' i j by ring, ← hc_all.2.2] at hch
    linarith
  rw [hw_eq, hhd_eq, htan_id, hcosh_half_sq']
  have hcG_def : sG ^ 2 = 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2 := by
    rw [hsG_sq, hyperGramDet_def]
  have hcos_sum : Real.cos (a0 + a1) =
      (c2 - 1) * (1 + c2 + c0 * c1 * c2 - c0 * c1 - c0 ^ 2 - c1 ^ 2) / (s0 * s1 * s2 ^ 2) := by
    rw [Real.cos_add, hcos0, hcos1, hsin0, hsin1]
    have h0ne := hs0_pos.ne'; have h1ne := hs1_pos.ne'; have h2ne := hs2_pos.ne'
    field_simp
    rw [hcG_def]
    ring
  have hsin_sum : Real.sin (a0 + a1) = sG * (c2 - 1) * (c0 + c1) / (s0 * s1 * s2 ^ 2) := by
    rw [Real.sin_add, hsin0, hcos1, hcos0, hsin1]
    have h0ne := hs0_pos.ne'; have h1ne := hs1_pos.ne'; have h2ne := hs2_pos.ne'
    field_simp; ring
  have hsin_num : Real.sin (a0 + a1 - a2) =
      sG * (c2 - 1) * (c0 + 1) * (c1 + 1) * (c0 + c1 - c2 - 1) / ((s0 * s1 * s2) ^ 2) := by
    rw [Real.sin_sub, hsin_sum, hcos_sum, hcos2, hsin2]
    have h0ne := hs0_pos.ne'; have h1ne := hs1_pos.ne'; have h2ne := hs2_pos.ne'
    field_simp; ring
  have hcos_num : 1 + Real.cos (a0 + a1 - a2) =
      sG ^ 2 * (c2 - 1) * (c0 + 1) * (c1 + 1) / ((s0 * s1 * s2) ^ 2) := by
    rw [Real.cos_sub, hcos_sum, hsin_sum, hcos2, hsin2]
    have h0ne := hs0_pos.ne'; have h1ne := hs1_pos.ne'; have h2ne := hs2_pos.ne'
    field_simp; rw [hs0_sq, hs1_sq, hs2_sq, hcG_def]; ring
  have h_pos_den : 0 < 1 + Real.cos (a0 + a1 - a2) := by
    have := Real.cos_two_mul ((a0 + a1 - a2) / 2)
    rw [show 2 * ((a0 + a1 - a2) / 2) = a0 + a1 - a2 by ring] at this
    linarith [sq_pos_of_pos hcos_half_pos]
  rw [hsin_num, hcos_num]
  have h0ne := hs0_pos.ne'; have h1ne := hs1_pos.ne'; have h2ne := hs2_pos.ne'
  have hc0p_ne : c0 + 1 ≠ 0 := by linarith
  have hc1p_ne : c1 + 1 ≠ 0 := by linarith
  have hc2m_ne : c2 - 1 ≠ 0 := by linarith
  have hc2p_ne : c2 + 1 ≠ 0 := by linarith
  have hsG_ne : sG ≠ 0 := hsG.ne'
  field_simp

private lemma hyperEdgeWeight_one_eq_half_tan {d : V → V → ℝ} (hd_symm : ∀ a b, d a b = d b a)
    {i j k : V} (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) {u : V → ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k]) :
    hyperEdgeWeight (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 1 =
      (1 / (2 * Real.cosh (hyperConformalScale u d i k / 2) ^ 2)) *
        Real.tan (hyperHalfAngleDiff (hyperConformalScale u d) i k j) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hperm := hyperEdgeWeight_perm σ (fun _ ↦ 0) (hvsη d i j k) ![u i, u j, u k] 2
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hη : hvsη d i j k ∘ σ = hvsη d i k j := by
    ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2, hvsη_def, hd_symm k j]
  have hu_perm : ![u i, u j, u k] ∘ σ = ![u i, u k, u j] := by
    ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2]
  have hadm' : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i k j) ![u i, u k, u j] := by
    rw [← hη, ← hu_perm]
    exact (isHyperTriAdmissible_perm σ).mpr hadm
  rw [hσ2, hη, hu_perm] at hperm
  rw [← hperm]
  exact hyperEdgeWeight_two_eq_half_tan hd_symm hik hij (hd_symm k j ▸ hjk) hadm'

/-- Single-triangle hyperbolic angle derivative formula along a curve on `s : Set ℝ`
(`Lem: HVP`, `eq:theta_ui`):
`d/dt θ_i^{jk} = (-cosh(d̃_{ij}) ∂θ_j/∂u_i - cosh(d̃_{ik}) ∂θ_k/∂u_i) u'_i`
`+ ∂θ_i/∂u_j u'_j + ∂θ_i/∂u_k u'_k`. -/
theorem hasDerivWithinAt_hyperTriAngle_conformalScale {d : V → V → ℝ}
    (hd_symm : ∀ a b, d a b = d b a) {i j k : V} (hij : 0 < d i j) (hik : 0 < d i k)
    (hjk : 0 < d j k) {u : ℝ → V → ℝ} {di dj dk : ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivWithinAt (fun t ↦ u t i) di s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) dj s t₀)
    (hdk : HasDerivWithinAt (fun t ↦ u t k) dk s t₀) :
    let d' := hyperConformalScale (u t₀) d
    let pij := (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k)
    let pik := (1 / (2 * Real.cosh (d' i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i k j)
    HasDerivWithinAt (fun t ↦ hyperTriAngle (hyperConformalScale (u t) d) i j k)
      ((-Real.cosh (d' i j) * pij - Real.cosh (d' i k) * pik) * di +
        pij * dj + pik * dk) s t₀ := by
  intro d' pij pik
  have hε : ∀ a : Fin 3, (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 := fun _ ↦ Or.inl rfl
  have hw : ContinuousWithinAt (fun t : ℝ ↦ (![u t i, u t j, u t k] : Fin 3 → ℝ)) s t₀ :=
    continuousWithinAt_pi.mpr fun m ↦ by
      fin_cases m <;> [exact hdi.continuousWithinAt; exact hdj.continuousWithinAt;
        exact hdk.continuousWithinAt]
  have heveq : (fun t ↦ hyperTriAngle (hyperConformalScale (u t) d) i j k) =ᶠ[nhdsWithin t₀ s]
      (fun t ↦ hyperAngle (fun _ ↦ 0) (hvsη d i j k) ![u t i, u t j, u t k] 0) := by
    filter_upwards [hw.preimage_mem_nhdsWithin
      ((isOpen_hyperTriAdmissible hε (hvsη d i j k)).mem_nhds hadm)] with t ht
    exact hyperTriAngle_conformalScale_eq_hyperAngle hij.le hik.le hjk.le ht
  let φ : Fin 3 → ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) di,
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dj,
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dk]
  have hcurve : HasFDerivWithinAt (fun t : ℝ ↦ (![u t i, u t j, u t k] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi φ) s t₀ := hasFDerivWithinAt_pi.mpr fun m ↦ by
    fin_cases m <;> [exact hdi.hasFDerivWithinAt; exact hdj.hasFDerivWithinAt;
      exact hdk.hasFDerivWithinAt]
  have hfd :=
    ((hasFDerivAt_hyperAngle hε hadm 0).comp_hasFDerivWithinAt t₀ hcurve).hasDerivWithinAt
  have ht0 := hyperTriAngle_conformalScale_eq_hyperAngle hij.le hik.le hjk.le hadm
  refine (hfd.congr_of_eventuallyEq heveq ht0).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, hyperAngleFDeriv_apply, dotProduct,
    Fin.sum_univ_three, ContinuousLinearMap.pi_apply, φ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  rw [hyperTriJacobian_diag,
    hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    hyperTriJacobian_offDiag _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    triNext_zero, triPrev_zero, show triOther 0 1 = 2 from rfl, show triOther 0 2 = 1 from rfl]
  have hc_all := hyperCoshEdgeLen_vertexScaling d (u t₀) (i := i) (j := j) (k := k)
  have hw2 := hyperEdgeWeight_two_eq_half_tan hd_symm hij hik hjk hadm
  have hw1 := hyperEdgeWeight_one_eq_half_tan hd_symm hij hik hjk hadm
  rw [hc_all.2.1, hc_all.2.2, hw1, hw2]
  dsimp only [pij, pik, d']
  ring

/-- Single-triangle hyperbolic angle derivative formula (`Lem: HVP` and `eq:theta_ui`). -/
theorem hasDerivAt_hyperTriAngle_conformalScale {d : V → V → ℝ} (hd_symm : ∀ a b, d a b = d b a)
    {i j k : V} (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) {u : ℝ → V → ℝ}
    {di dj dk t₀ : ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivAt (fun t ↦ u t i) di t₀) (hdj : HasDerivAt (fun t ↦ u t j) dj t₀)
    (hdk : HasDerivAt (fun t ↦ u t k) dk t₀) :
    let d' := hyperConformalScale (u t₀) d
    let pij := (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k)
    let pik := (1 / (2 * Real.cosh (d' i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i k j)
    HasDerivAt (fun t ↦ hyperTriAngle (hyperConformalScale (u t) d) i j k)
      ((-Real.cosh (d' i j) * pij - Real.cosh (d' i k) * pik) * di +
        pij * dj + pik * dk) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_hyperTriAngle_conformalScale hd_symm hij hik hjk
    hadm hdi.hasDerivWithinAt hdj.hasDerivWithinAt hdk.hasDerivWithinAt)

/-- Single-triangle hyperbolic area derivative formula along a curve on `s : Set ℝ`
(`remark: hdarea`, `eq:ddarea`). -/
theorem hasDerivWithinAt_hyperTriArea_conformalScale {d : V → V → ℝ}
    (hd_symm : ∀ a b, d a b = d b a) {i j k : V} (hij : 0 < d i j) (hik : 0 < d i k)
    (hjk : 0 < d j k) {u : ℝ → V → ℝ} {di dj dk : ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivWithinAt (fun t ↦ u t i) di s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) dj s t₀)
    (hdk : HasDerivWithinAt (fun t ↦ u t k) dk s t₀) :
    let d' := hyperConformalScale (u t₀) d
    let pij := (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k)
    let pik := (1 / (2 * Real.cosh (d' i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i k j)
    let pjk := (1 / (2 * Real.cosh (d' j k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' j k i)
    HasDerivWithinAt (fun t ↦ hyperTriArea (hyperConformalScale (u t) d) i j k)
      (((Real.cosh (d' i j) - 1) * pij + (Real.cosh (d' i k) - 1) * pik) * di +
       ((Real.cosh (d' j k) - 1) * pjk + (Real.cosh (d' j i) - 1) * pij) * dj +
       ((Real.cosh (d' k i) - 1) * pik + (Real.cosh (d' k j) - 1) * pjk) * dk) s t₀ := by
  intro d' pij pik pjk
  have hadm_rot : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d j k i) ![u t₀ j, u t₀ k, u t₀ i] := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have hη : hvsη d i j k ∘ σ = hvsη d j k i := by
      ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2, hvsη_def, hd_symm]
    have hu : ![u t₀ i, u t₀ j, u t₀ k] ∘ σ = ![u t₀ j, u t₀ k, u t₀ i] := by
      ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2]
    rw [← hη, ← hu]; exact (isHyperTriAdmissible_perm σ).mpr hadm
  have hadm_rot' : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d k i j)
      ![u t₀ k, u t₀ i, u t₀ j] := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
    have hσ0 : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 0 := by decide
    have hσ2 : σ 2 = 1 := by decide
    have hη : hvsη d i j k ∘ σ = hvsη d k i j := by
      ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2, hvsη_def, hd_symm]
    have hu : ![u t₀ i, u t₀ j, u t₀ k] ∘ σ = ![u t₀ k, u t₀ i, u t₀ j] := by
      ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2]
    rw [← hη, ← hu]; exact (isHyperTriAdmissible_perm σ).mpr hadm
  have h1 := hasDerivWithinAt_hyperTriAngle_conformalScale hd_symm hij hik hjk hadm hdi hdj hdk
  have h2 := hasDerivWithinAt_hyperTriAngle_conformalScale hd_symm hjk (hd_symm j i ▸ hij)
    (hd_symm k i ▸ hik) hadm_rot hdj hdk hdi
  have h3 := hasDerivWithinAt_hyperTriAngle_conformalScale hd_symm (hd_symm k i ▸ hik)
    (hd_symm k j ▸ hjk) hij hadm_rot' hdk hdi hdj
  have hsub := (hasDerivWithinAt_const t₀ s Real.pi).sub ((h1.add h2).add h3)
  have hfun : (fun t ↦ hyperTriArea (hyperConformalScale (u t) d) i j k) = fun t ↦
      Real.pi - (hyperTriAngle (hyperConformalScale (u t) d) i j k +
        hyperTriAngle (hyperConformalScale (u t) d) j k i +
        hyperTriAngle (hyperConformalScale (u t) d) k i j) := by
    ext t; rw [hyperTriArea_def]
  rw [hfun]
  refine hsub.congr_deriv ?_
  have hs_ji : d' j i = d' i j := hyperConformalScale_symm hd_symm (u t₀) j i
  have hs_ki : d' k i = d' i k := hyperConformalScale_symm hd_symm (u t₀) k i
  have hs_kj : d' k j = d' j k := hyperConformalScale_symm hd_symm (u t₀) k j
  have hha_jik : hyperHalfAngleDiff d' j i k = hyperHalfAngleDiff d' i j k := by
    rw [hyperHalfAngleDiff_def, hyperHalfAngleDiff_def,
      hyperTriAngle_swap hs_ki, hyperTriAngle_swap hs_kj, hyperTriAngle_swap hs_ji]
    ring
  have hha_kij : hyperHalfAngleDiff d' k i j = hyperHalfAngleDiff d' i k j := by
    rw [hyperHalfAngleDiff_def, hyperHalfAngleDiff_def,
      hyperTriAngle_swap hs_kj, hyperTriAngle_swap hs_ji, hyperTriAngle_swap hs_ki]
    ring
  have hha_kji : hyperHalfAngleDiff d' k j i = hyperHalfAngleDiff d' j k i := by
    rw [hyperHalfAngleDiff_def, hyperHalfAngleDiff_def,
      hyperTriAngle_swap hs_ji, hyperTriAngle_swap hs_ki, hyperTriAngle_swap hs_kj]
    ring
  dsimp only [pij, pik, pjk] at *
  rw [hs_ji, hs_ki, hs_kj, hha_jik, hha_kij, hha_kji]
  simp only [hyperConformalScale_symm hd_symm (u t₀)]
  ring

theorem hasDerivAt_hyperTriArea_conformalScale {d : V → V → ℝ} (hd_symm : ∀ a b, d a b = d b a)
    {i j k : V} (hij : 0 < d i j) (hik : 0 < d i k) (hjk : 0 < d j k) {u : ℝ → V → ℝ}
    {di dj dk t₀ : ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivAt (fun t ↦ u t i) di t₀) (hdj : HasDerivAt (fun t ↦ u t j) dj t₀)
    (hdk : HasDerivAt (fun t ↦ u t k) dk t₀) :
    let d' := hyperConformalScale (u t₀) d
    let pij := (1 / (2 * Real.cosh (d' i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i j k)
    let pik := (1 / (2 * Real.cosh (d' i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' i k j)
    let pjk := (1 / (2 * Real.cosh (d' j k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d' j k i)
    HasDerivAt (fun t ↦ hyperTriArea (hyperConformalScale (u t) d) i j k)
      (((Real.cosh (d' i j) - 1) * pij + (Real.cosh (d' i k) - 1) * pik) * di +
       ((Real.cosh (d' j k) - 1) * pjk + (Real.cosh (d' j i) - 1) * pij) * dj +
       ((Real.cosh (d' k i) - 1) * pik + (Real.cosh (d' k j) - 1) * pjk) * dk) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_hyperTriArea_conformalScale hd_symm hij hik hjk
    hadm hdi.hasDerivWithinAt hdj.hasDerivWithinAt hdk.hasDerivWithinAt)

/-! ### 2. Curvature Variation, Partial Derivatives, and Flow Operator -/

private lemma finsum_hyperTriArea_half_eq_sum {T : AbstractSimplicialComplex V}
    {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D) (d : V → V → ℝ) (i : V) :
    (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
      ((Real.cosh (d i p.1.1) - 1) *
          ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) +
        (Real.cosh (d i p.1.2) - 1) *
          ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1))) =
      hyperAreaWeightA T d i := by
  classical
  have hsplit : ∀ j k : V,
      (Real.cosh (d i j) - 1) * (1 / (2 * Real.cosh (d i j / 2) ^ 2)) =
        Real.tanh (d i j / 2) ^ 2 := fun j _ ↦ by
    have hcosh_sub : Real.cosh (d i j) - 1 = 2 * Real.sinh (d i j / 2) ^ 2 := by
      have hc := Real.cosh_two_mul (d i j / 2)
      rw [show 2 * (d i j / 2) = d i j by ring] at hc
      linarith [Real.cosh_sq_sub_sinh_sq (d i j / 2)]
    rw [hcosh_sub, Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc_pos : 0 < Real.cosh (d i j / 2) := Real.cosh_pos _
    field_simp
  have heq : (∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
      ((Real.cosh (d i p.1.1) - 1) *
          ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) +
        (Real.cosh (d i p.1.2) - 1) *
          ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1)))) =
      2 * hyperAreaWeightA T d i := by
    let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
    let _ : Fintype {p : V × V // IsTriangle T i p.1 p.2} := (hT.tri_finite i).fintype
    rw [finsum_eq_sum_of_fintype, hyperAreaWeightA_def, finsum_eq_sum_of_fintype]
    have hsum1 : (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
        ((Real.cosh (d i p.1.1) - 1) *
            ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) +
          (Real.cosh (d i p.1.2) - 1) *
            ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1)))) =
        2 * ∑ p : {p : V × V // IsTriangle T i p.1 p.2},
          Real.tanh (d i p.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) := by
      let eSwap : {p : V × V // IsTriangle T i p.1 p.2} ≃
          {p : V × V // IsTriangle T i p.1 p.2} :=
        ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.swap_23⟩, fun p ↦ ⟨(p.1.2, p.1.1), p.2.swap_23⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hterm : ∀ p : {p : V × V // IsTriangle T i p.1 p.2},
          ((Real.cosh (d i p.1.1) - 1) *
              ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
                Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) +
            (Real.cosh (d i p.1.2) - 1) *
              ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
                Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1))) =
          Real.tanh (d i p.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) +
            Real.tanh (d i p.1.2 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) := by
        intro p
        rw [← mul_assoc, hsplit p.1.1 p.1.2, ← mul_assoc, hsplit p.1.2 p.1.1]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsw : (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
            Real.tanh (d i p.1.2 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1)) =
          ∑ p : {p : V × V // IsTriangle T i p.1 p.2},
            Real.tanh (d i p.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) := by
        rw [← Equiv.sum_comp eSwap]; rfl
      rw [hsw, two_mul]
    rw [hsum1]
    congr 1
    let eSig : {p : V × V // IsTriangle T i p.1 p.2} ≃
        Σ j : {j : V // T.oneSkeleton.Adj i j}, {k : V // IsTriangle T i j.1 k} :=
      ⟨fun p ↦ ⟨⟨p.1.1, p.2.adj_12⟩, ⟨p.1.2, p.2⟩⟩,
       fun q ↦ ⟨(q.1.1, q.2.1), q.2.2⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
    let _ : ∀ j : {j : V // T.oneSkeleton.Adj i j}, Fintype {k : V // IsTriangle T i j.1 k} :=
      fun j ↦ (hT.edge_tri_finite i j.1).fintype
    rw [Fintype.sum_equiv eSig
        (fun p ↦ Real.tanh (d i p.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2))
        (fun q ↦ Real.tanh (d i q.1.1 / 2) ^ 2 * Real.tan (hyperHalfAngleDiff d i q.1.1 q.2.1))
        (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [heq]; ring

private lemma finsum_tri_tangent_eq_adj {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d : V → V → ℝ) (i : V) (v : V → ℝ) :
    (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
      ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) *
          v p.1.1 +
        (1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) *
          v p.1.2) =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1 * v j.1 := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let _ : Fintype {p : V × V // IsTriangle T i p.1 p.2} := (hT.tri_finite i).fintype
  let eSwap : {p : V × V // IsTriangle T i p.1 p.2} ≃
      {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.swap_23⟩, fun p ↦ ⟨(p.1.2, p.1.1), p.2.swap_23⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eSig : {p : V × V // IsTriangle T i p.1 p.2} ≃
      Σ j : {j : V // T.oneSkeleton.Adj i j}, {k : V // IsTriangle T i j.1 k} :=
    ⟨fun p ↦ ⟨⟨p.1.1, p.2.adj_12⟩, ⟨p.1.2, p.2⟩⟩,
     fun q ↦ ⟨(q.1.1, q.2.1), q.2.2⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  let _ : ∀ j : {j : V // T.oneSkeleton.Adj i j}, Fintype {k : V // IsTriangle T i j.1 k} :=
    fun j ↦ (hT.edge_tri_finite i j.1).fintype
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have hsw : (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
        (1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
          Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) * v p.1.2) =
      ∑ p : {p : V × V // IsTriangle T i p.1 p.2},
        (1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
          Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) * v p.1.1 := by
    rw [← Equiv.sum_comp eSwap]; rfl
  rw [hsw, ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
    Fintype.sum_equiv eSig
      (fun p ↦ (1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
        Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) * v p.1.1)
      (fun q ↦ (1 / (2 * Real.cosh (d i q.1.1 / 2) ^ 2)) *
        Real.tan (hyperHalfAngleDiff d i q.1.1 q.2.1) * v q.1.1)
      (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hyperEdgeWeightB_def, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul]

/-- Curvature derivative along a curve on `s : Set ℝ` (`remark: hkiujkiui`,
`Eq:hvdkdu1`, `Eq:hvdkdu2`):
`d/dt K_i(u(t)) = ∑_{j ~ i} (-B_{ij}) u'_j + (∑_{j ~ i} B_{ij} + A_i) u'_i`. -/
theorem hasDerivWithinAt_hyperCurvature_conformalScale {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsHyperStarAdmissible T d₀ i (u t₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    let d := hyperConformalScale (u t₀) d₀
    HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
      ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, (-hyperEdgeWeightB T d i j.1) * u' j.1) +
        ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1) +
          hyperAreaWeightA T d i) * u' i) s t₀ := by
  classical
  intro d
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let _ : Fintype {p : V × V // IsTriangle T i p.1 p.2} := (hT.tri_finite i).fintype
  have hterm : ∀ p : {p : V × V // IsTriangle T i p.1 p.2},
      HasDerivWithinAt (fun t ↦ hyperTriAngle (hyperConformalScale (u t) d₀) i p.1.1 p.1.2)
        ((-Real.cosh (d i p.1.1) *
            ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) -
          Real.cosh (d i p.1.2) *
            ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1))) * u' i +
          (1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) * u' p.1.1 +
          (1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) * u' p.1.2) s t₀ := fun p ↦ by
    obtain ⟨h1, h2, h3, hadm_p⟩ := (isHyperStarAdmissible_iff.mp hadm) p.1.1 p.1.2 p.2
    exact hasDerivWithinAt_hyperTriAngle_conformalScale hd₀.symm h1 h2 h3 hadm_p hdi
      (hdj p.1.1 p.2.adj_12) (hdj p.1.2 p.2.adj_13)
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun p _ ↦ hterm p
  have hsub := ((hasDerivWithinAt_const t₀ s (2 * Real.pi)).sub (hsum.const_mul (1 / 2 : ℝ)))
  have hfun_eq : (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i) =
      (fun _ ↦ 2 * Real.pi) - fun y ↦ (1 / 2 : ℝ) *
        (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
          fun t ↦ hyperTriAngle (hyperConformalScale (u t) d₀) i p.1.1 p.1.2) y := by
    ext t
    simp only [Pi.sub_apply, Finset.sum_apply]
    rw [hyperCurvature_def, finsum_eq_sum_of_fintype]
  rw [hfun_eq]
  refine hsub.congr_deriv ?_
  have hsplit : (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
        ((-Real.cosh (d i p.1.1) *
            ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) -
          Real.cosh (d i p.1.2) *
            ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1))) * u' i +
          (1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) * u' p.1.1 +
          (1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
            Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) * u' p.1.2)) =
      -(∑ p : {p : V × V // IsTriangle T i p.1 p.2},
          ((Real.cosh (d i p.1.1) - 1) *
              ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
                Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2)) +
            (Real.cosh (d i p.1.2) - 1) *
              ((1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
                Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1)))) * u' i -
        (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
          ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) * u' i +
            (1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) * u' i)) +
        (∑ p : {p : V × V // IsTriangle T i p.1 p.2},
          ((1 / (2 * Real.cosh (d i p.1.1 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.1 p.1.2) * u' p.1.1 +
            (1 / (2 * Real.cosh (d i p.1.2 / 2) ^ 2)) *
              Real.tan (hyperHalfAngleDiff d i p.1.2 p.1.1) * u' p.1.2)) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsplit]
  have harea := finsum_hyperTriArea_half_eq_sum hT d i
  have hB1 := finsum_tri_tangent_eq_adj hT d i (fun _ ↦ u' i)
  have hB2 := finsum_tri_tangent_eq_adj hT d i u'
  simp_rw [finsum_eq_sum_of_fintype] at harea hB1 hB2
  have hsum_neg : (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (-hyperEdgeWeightB T d i j.1) * u' j.1) =
      -(∑ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1 * u' j.1) := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_i : (∑ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1 * u' i) =
      (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1) * u' i := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [zero_sub, add_mul, hsum_neg, ← hsum_i, ← hB1, ← hB2]
  rw [neg_mul, mul_add, mul_sub, mul_neg, ← mul_assoc, harea]
  ring

theorem hasDerivAt_hyperCurvature_conformalScale {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ} {t₀ : ℝ} (hadm : IsHyperStarAdmissible T d₀ i (u t₀))
    (hdi : HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivAt (fun t ↦ u t j) (u' j) t₀) :
    let d := hyperConformalScale (u t₀) d₀
    HasDerivAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
      ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, (-hyperEdgeWeightB T d i j.1) * u' j.1) +
        ((∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, hyperEdgeWeightB T d i j.1) +
          hyperAreaWeightA T d i) * u' i) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_hyperCurvature_conformalScale hT hd₀ hadm
    hdi.hasDerivWithinAt fun j hij ↦ (hdj j hij).hasDerivWithinAt)

/-- Partial derivative coefficient of `hyperCurvature T (hyperConformalScale u d₀) i` with respect
to `u j`, equal to `-B_{ij}` for `j ~ i`, `∑_{k ~ i} B_{ik} + A_i` for `j = i`, and `0` otherwise
(`Eq:hvdkdu1`, `Eq:hvdkdu2`). -/
noncomputable def hyperCurvatureDeriv (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i j : V) : ℝ := by
  classical
  exact let d := hyperConformalScale u d₀
    if j = i then (∑ᶠ k : {k : V // T.oneSkeleton.Adj i k}, hyperEdgeWeightB T d i k.1) +
        hyperAreaWeightA T d i
    else if T.oneSkeleton.Adj i j then -hyperEdgeWeightB T d i j
    else 0

theorem hyperCurvatureDeriv_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i j : V) :
    hyperCurvatureDeriv T d₀ u i j = by
      classical
      exact if j = i then
          (∑ᶠ k : {k : V // T.oneSkeleton.Adj i k},
            hyperEdgeWeightB T (hyperConformalScale u d₀) i k.1) +
            hyperAreaWeightA T (hyperConformalScale u d₀) i
        else if T.oneSkeleton.Adj i j then -hyperEdgeWeightB T (hyperConformalScale u d₀) i j
        else 0 := by rfl

theorem hyperCurvatureDeriv_diag (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) (i : V) :
    hyperCurvatureDeriv T d₀ u i i =
      (∑ᶠ k : {k : V // T.oneSkeleton.Adj i k},
          hyperEdgeWeightB T (hyperConformalScale u d₀) i k.1) +
        hyperAreaWeightA T (hyperConformalScale u d₀) i := by
  classical
  simp only [hyperCurvatureDeriv_def, ↓reduceIte]

theorem hyperCurvatureDeriv_offDiag (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) {i j : V} (hij : T.oneSkeleton.Adj i j) :
    hyperCurvatureDeriv T d₀ u i j = -hyperEdgeWeightB T (hyperConformalScale u d₀) i j := by
  classical
  simp only [hyperCurvatureDeriv_def, hij.ne.symm, ↓reduceIte, hij]

theorem hyperCurvatureDeriv_eq_zero_of_ne_not_adj (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : V → ℝ) {i j : V} (hne : j ≠ i) (hnadj : ¬ T.oneSkeleton.Adj i j) :
    hyperCurvatureDeriv T d₀ u i j = 0 := by
  classical
  simp only [hyperCurvatureDeriv_def, hne, ↓reduceIte, hnadj]

/-- Symmetry `∂K_i/∂u_j = ∂K_j/∂u_i` whenever `d₀` is symmetric (`Eq:hvdkdu1`). -/
theorem hyperCurvatureDeriv_symm (T : AbstractSimplicialComplex V) {d₀ : V → V → ℝ}
    (hd₀ : ∀ a b, d₀ a b = d₀ b a) (u : V → ℝ) (i j : V) :
    hyperCurvatureDeriv T d₀ u i j = hyperCurvatureDeriv T d₀ u j i := by
  by_cases heq : j = i
  · subst heq; rfl
  · by_cases hadj : T.oneSkeleton.Adj i j
    · rw [hyperCurvatureDeriv_offDiag T d₀ u hadj,
        hyperCurvatureDeriv_offDiag T d₀ u hadj.symm,
        hyperEdgeWeightB_symm T (hyperConformalScale_symm hd₀ u) i j]
    · rw [hyperCurvatureDeriv_eq_zero_of_ne_not_adj T d₀ u heq hadj,
        hyperCurvatureDeriv_eq_zero_of_ne_not_adj T d₀ u (Ne.symm heq) (fun h ↦ hadj h.symm)]

/-- Rewrites `hyperCurvatureFlowRHS T d₀ u i` as `-∑_{j ∈ V} (∂K_i/∂u_j) K_j` (`Eq:hVCLBF`). -/
theorem hyperCurvatureFlowRHS_eq_neg_sum_deriv {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) (u : V → ℝ) (i : V) :
    let d := hyperConformalScale u d₀
    hyperCurvatureFlowRHS T d₀ u i =
      -hyperCurvatureDeriv T d₀ u i i * hyperCurvature T d i -
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperCurvatureDeriv T d₀ u i j.1 * hyperCurvature T d j.1 := by
  classical
  intro d
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  rw [hyperCurvatureFlowRHS_def, hyperCurvatureDeriv_diag,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hsum : (∑ j : {j : V // T.oneSkeleton.Adj i j},
        hyperCurvatureDeriv T d₀ u i j.1 * hyperCurvature T d j.1) =
      -∑ j : {j : V // T.oneSkeleton.Adj i j},
        hyperEdgeWeightB T d i j.1 * hyperCurvature T d j.1 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hyperCurvatureDeriv_offDiag T d₀ u j.2]; ring
  rw [hsum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem hasDerivWithinAt_hyperCurvature_conformalScale' {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsHyperStarAdmissible T d₀ i (u t₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
      (hyperCurvatureDeriv T d₀ (u t₀) i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperCurvatureDeriv T d₀ (u t₀) i j.1 * u' j.1) s t₀ := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  refine (hasDerivWithinAt_hyperCurvature_conformalScale hT hd₀ hadm hdi hdj).congr_deriv ?_
  rw [hyperCurvatureDeriv_diag, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  have hsum : (∑ j : {j : V // T.oneSkeleton.Adj i j},
        hyperCurvatureDeriv T d₀ (u t₀) i j.1 * u' j.1) =
      ∑ j : {j : V // T.oneSkeleton.Adj i j},
        (-hyperEdgeWeightB T (hyperConformalScale (u t₀) d₀) i j.1) * u' j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hyperCurvatureDeriv_offDiag T d₀ (u t₀) j.2]
  rw [hsum, add_comm]

/-- Directional derivative `d/dt K_i(u(t)) = ∑_j (∂K_i/∂u_j) u'_j` along a curve `u`. -/
theorem hasDerivAt_hyperCurvature_conformalScale' {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ} {t₀ : ℝ} (hadm : IsHyperStarAdmissible T d₀ i (u t₀))
    (hdi : HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivAt (fun t ↦ u t j) (u' j) t₀) :
    HasDerivAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
      (hyperCurvatureDeriv T d₀ (u t₀) i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperCurvatureDeriv T d₀ (u t₀) i j.1 * u' j.1) t₀ :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_hyperCurvature_conformalScale' hT hd₀ hadm
    hdi.hasDerivWithinAt fun j hij ↦ (hdj j hij).hasDerivWithinAt)

/-! ### 3. Hyperbolic Combinatorial Calabi Flow Solution (`Def:VCLBF`) -/

/-- A solution `u : ℝ → V → ℝ` of the hyperbolic combinatorial Calabi flow on `[0, T_end]`
starting from initial PH metric `d₀`:
- `u_i ∈ C^∞([0, T_end])` for each `i ∈ V`,
- `u_i(0) = 0` for each `i ∈ V`,
- `u(t) * d₀` is a PH metric for all `t ∈ [0, T_end]`, and
- `du_i/dt = (Δ K)_i(u(t))` on `[0, T_end]` (`Def:VCLBF`, `Eq:VCLBF`, `Eq:hVCLBF`). -/
def IsHyperCalabiFlowSolution (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : ℝ → V → ℝ) (T_end : ℝ) : Prop :=
  (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
    (∀ i : V, u 0 i = 0) ∧
    (∀ t ∈ Icc 0 T_end, IsPHMetric T (hyperConformalScale (u t) d₀)) ∧
    (∀ t ∈ Icc 0 T_end, ∀ i : V,
      HasDerivWithinAt (fun s ↦ u s i) (hyperCurvatureFlowRHS T d₀ (u t) i) (Icc 0 T_end) t)

theorem isHyperCalabiFlowSolution_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u : ℝ → V → ℝ) (T_end : ℝ) :
    IsHyperCalabiFlowSolution T d₀ u T_end =
      ((∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
        (∀ i : V, u 0 i = 0) ∧
        (∀ t ∈ Icc 0 T_end, IsPHMetric T (hyperConformalScale (u t) d₀)) ∧
        (∀ t ∈ Icc 0 T_end, ∀ i : V,
          HasDerivWithinAt (fun s ↦ u s i) (hyperCurvatureFlowRHS T d₀ (u t) i)
            (Icc 0 T_end) t)) := by rfl

@[simp, grind =]
theorem isHyperCalabiFlowSolution_iff {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} :
    IsHyperCalabiFlowSolution T d₀ u T_end ↔
      (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end)) ∧
        (∀ i : V, u 0 i = 0) ∧
        (∀ t ∈ Icc 0 T_end, IsPHMetric T (hyperConformalScale (u t) d₀)) ∧
        (∀ t ∈ Icc 0 T_end, ∀ i : V,
          HasDerivWithinAt (fun s ↦ u s i) (hyperCurvatureFlowRHS T d₀ (u t) i)
            (Icc 0 T_end) t) := Iff.rfl

theorem IsHyperCalabiFlowSolution.contDiffOn {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsHyperCalabiFlowSolution T d₀ u T_end) (i : V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end) := hu.1 i

theorem IsHyperCalabiFlowSolution.continuousOn {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsHyperCalabiFlowSolution T d₀ u T_end) (i : V) :
    ContinuousOn (fun t ↦ u t i) (Icc 0 T_end) := (hu.contDiffOn i).continuousOn

theorem IsHyperCalabiFlowSolution.init {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsHyperCalabiFlowSolution T d₀ u T_end) (i : V) :
    u 0 i = 0 := hu.2.1 i

theorem IsHyperCalabiFlowSolution.isPHMetric {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : ℝ → V → ℝ} {T_end : ℝ} (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    {t : ℝ} (ht : t ∈ Icc 0 T_end) : IsPHMetric T (hyperConformalScale (u t) d₀) := hu.2.2.1 t ht

theorem IsHyperCalabiFlowSolution.hasDerivWithinAt {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} {u : ℝ → V → ℝ} {T_end : ℝ}
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end) {t : ℝ} (ht : t ∈ Icc 0 T_end) (i : V) :
    HasDerivWithinAt (fun s ↦ u s i) (hyperCurvatureFlowRHS T d₀ (u t) i) (Icc 0 T_end) t :=
  hu.2.2.2 t ht i

theorem IsHyperCalabiFlowSolution.isHyperStarAdmissible {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} {u : ℝ → V → ℝ} {T_end : ℝ} (hd₀ : IsPHMetric T d₀)
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end) {t : ℝ} (ht : t ∈ Icc 0 T_end) (i : V) :
    IsHyperStarAdmissible T d₀ i (u t) :=
  isHyperStarAdmissible_of_isPHMetric hd₀ (hu.isPHMetric ht) i

/-! ### 4. Curvature Bounds and First-Order Derivative Bounds -/

private lemma hyperCurvature_half_sum_bounds {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d : V → V → ℝ} (hd : IsPHMetric T d) (i : V) :
    0 ≤ (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        hyperTriAngle d i p.1.1 p.1.2 ∧
      (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        hyperTriAngle d i p.1.1 p.1.2 ≤ (D : ℝ) * Real.pi := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, _, _⟩ :=
    exists_cyclic_enum_triangles (hT.linkCycle i)
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  let eFin : Fin m ⊕ Fin m ≃ {p : V × V // IsTriangle T i p.1 p.2} := by
    have htri_fwd : ∀ r : Fin m, IsTriangle T i (c r) (c (nxt r)) := fun r ↦
      vertexLink_oneSkeleton_adj_iff_isTriangle.mp
        ((hadj_cyc r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl)))
    have hmem : ∀ p : {p : V × V // IsTriangle T i p.1 p.2},
        (∃ r : Fin m, p.1 = (c r, c (nxt r))) ∨ (∃ r : Fin m, p.1 = (c (nxt r), c r)) := by
      intro p
      have hp := vertexLink_oneSkeleton_adj_iff_isTriangle.mpr p.2
      obtain ⟨r, hr⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp.symm
      obtain ⟨s, hs⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp
      rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj_cyc r s).mp (hr ▸ hs ▸ hp)) with
          rfl | rfl
      · exact Or.inl ⟨r, Prod.ext hr.symm hs.symm⟩
      · exact Or.inr ⟨cycPrev hm0 r, Prod.ext (by dsimp only [nxt]; rw [cycNext_cycPrev, hr])
          hs.symm⟩
    have hdisj : ∀ r s : Fin m, (c r, c (nxt r)) = (c (nxt s), c s) → False := by
      intro r s heq
      exact cycPrev_ne_cycNext hm s <| by
        have h1 := hc_inj (congrArg Prod.fst heq)
        have h2 := hc_inj (congrArg Prod.snd heq)
        dsimp only [nxt] at h1 h2
        rw [← h1, ← h2, cycPrev_cycNext]
    exact ⟨Sum.elim (fun r ↦ ⟨(c r, c (nxt r)), htri_fwd r⟩)
        (fun r ↦ ⟨(c (nxt r), c r), (htri_fwd r).swap_23⟩),
      fun p ↦ if h : ∃ r : Fin m, p.1 = (c r, c (nxt r)) then Sum.inl h.choose
        else Sum.inr ((hmem p).resolve_left h).choose,
      fun x ↦ by
        rcases x with r | r <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hex
        · exact congrArg Sum.inl (hc_inj (congrArg Prod.fst hex.choose_spec).symm)
        · exact absurd ⟨r, rfl⟩ hex
        · exact absurd hex.choose_spec.symm (hdisj _ r)
        · exact congrArg Sum.inr (hc_inj (congrArg Prod.snd ((hmem ⟨(c (nxt r), c r),
            (htri_fwd r).swap_23⟩).resolve_left hex).choose_spec).symm),
      fun p ↦ Subtype.ext <| by
        dsimp only; split_ifs with h
        · exact h.choose_spec.symm
        · exact ((hmem p).resolve_left h).choose_spec.symm⟩
  have hm_eq : m = (T.vertexLink i).vertices.ncard := by
    rw [hverts, Set.ncard_range_of_injective hc_inj]
    exact (Nat.card_fin m).symm
  have hm_le : m ≤ D := hm_eq ▸ hT.degree_le i
  have hsum_eq : (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        hyperTriAngle d i p.1.1 p.1.2 =
      ∑ r : Fin m, hyperTriAngle d i (c r) (c (nxt r)) := by
    rw [← finsum_comp_equiv eFin, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, eFin]
    rw [show (∑ r : Fin m, hyperTriAngle d i (c (nxt r)) (c r)) =
        ∑ r : Fin m, hyperTriAngle d i (c r) (c (nxt r)) from
      Finset.sum_congr rfl fun r _ ↦ hyperTriAngle_swap (hd.symm _ _)]
    ring
  rw [hsum_eq]
  refine ⟨Finset.sum_nonneg fun r _ ↦ (hyperTriAngle_pos hd
      (vertexLink_oneSkeleton_adj_iff_isTriangle.mp
        ((hadj_cyc r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl))))).le, ?_⟩
  calc ∑ r : Fin m, hyperTriAngle d i (c r) (c (nxt r))
      ≤ ∑ _r : Fin m, Real.pi := Finset.sum_le_sum fun r _ ↦
          (hyperTriAngle_lt_pi hd (vertexLink_oneSkeleton_adj_iff_isTriangle.mp
            ((hadj_cyc r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (Or.inl rfl))))).le
    _ = (m : ℝ) * Real.pi := by simp
    _ ≤ (D : ℝ) * Real.pi := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) Real.pi_pos.le

/-- Uniform curvature bound `|K_i| ≤ (D + 2) π` for any PH metric on an infinite triangulated
surface of bounded degree `D`. -/
theorem abs_hyperCurvature_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d : V → V → ℝ} (hd : IsPHMetric T d) (i : V) :
    |hyperCurvature T d i| ≤ ((D : ℝ) + 2) * Real.pi := by
  obtain ⟨_, hle⟩ := hyperCurvature_half_sum_bounds hT hd i
  rw [hyperCurvature_def, abs_le]
  constructor <;> linarith [Real.pi_pos, ‹_›]

/-- Uniform curvature bounds `2π - Dπ ≤ K_i ≤ 2π` and `|K_j - K_i| ≤ π D` for PH metrics. -/
theorem hyperCurvature_bounds {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d : V → V → ℝ} (hd : IsPHMetric T d) (i j : V) :
    2 * Real.pi - (D : ℝ) * Real.pi ≤ hyperCurvature T d i ∧
      hyperCurvature T d i ≤ 2 * Real.pi ∧
      |hyperCurvature T d j - hyperCurvature T d i| ≤ Real.pi * (D : ℝ) := by
  obtain ⟨h0i, hli⟩ := hyperCurvature_half_sum_bounds hT hd i
  obtain ⟨h0j, hlj⟩ := hyperCurvature_half_sum_bounds hT hd j
  rw [hyperCurvature_def, hyperCurvature_def]
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Uniform bounds on `|B_{ij}|`, `|A_i|`, `|∂K_i/∂u_i|`, and `∑_j |∂K_i/∂u_j| ≤ 4 D cot ε`
for an `ε`-uniformly nondegenerate PH metric (`eq:hukiuj`). -/
theorem hyperCurvatureDeriv_bounds {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (_ : IsPHMetric T d₀)
    {u : V → ℝ} (hdu : IsPHMetric T (hyperConformalScale u d₀)) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε) :
    let d := hyperConformalScale u d₀
    (∀ i j : V, T.oneSkeleton.Adj i j → |hyperEdgeWeightB T d i j| ≤ Real.cot ε) ∧
      (∀ i : V, |hyperAreaWeightA T d i| ≤ 2 * (D : ℝ) * Real.cot ε) ∧
      (∀ i : V, |hyperCurvatureDeriv T d₀ u i i| ≤ 3 * (D : ℝ) * Real.cot ε) ∧
      (∀ i : V, |hyperCurvatureDeriv T d₀ u i i| +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |hyperCurvatureDeriv T d₀ u i j.1| ≤
        4 * (D : ℝ) * Real.cot ε) := by
  classical
  intro d
  obtain ⟨hε, hnd_ang⟩ := isPHUniformlyNondegenerate_iff.mp hnd
  have hB : ∀ i j : V, T.oneSkeleton.Adj i j → |hyperEdgeWeightB T d i j| ≤ Real.cot ε := by
    intro i j hij
    obtain ⟨k₁, k₂, hne, hopp⟩ := hT.exists_two_opp hij
    rw [hyperEdgeWeightB_eq_of_two_opp T d hne hopp, abs_mul,
      abs_of_pos (one_div_pos.mpr (by positivity : 0 < 2 * Real.cosh (d i j / 2) ^ 2))]
    have htri1 := (hopp k₁).mpr (Or.inl rfl)
    have htri2 := (hopp k₂).mpr (Or.inr rfl)
    have ht1 : |Real.tan (hyperHalfAngleDiff d i j k₁)| ≤ Real.cot ε :=
      abs_tan_hyperHalfAngleDiff_le_cot hdu htri1 hε
        (hnd_ang _ _ _ htri1) (hnd_ang _ _ _ htri1.rot) (hnd_ang _ _ _ htri1.rot')
    have ht2 : |Real.tan (hyperHalfAngleDiff d i j k₂)| ≤ Real.cot ε :=
      abs_tan_hyperHalfAngleDiff_le_cot hdu htri2 hε
        (hnd_ang _ _ _ htri2) (hnd_ang _ _ _ htri2.rot) (hnd_ang _ _ _ htri2.rot')
    have hcot_nn : 0 ≤ Real.cot ε := (abs_nonneg _).trans ht1
    have hcosh_ge : 1 ≤ Real.cosh (d i j / 2) := Real.one_le_cosh _
    have hcosh_inv : 1 / (2 * Real.cosh (d i j / 2) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc (1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
          |Real.tan (hyperHalfAngleDiff d i j k₁) + Real.tan (hyperHalfAngleDiff d i j k₂)|
        ≤ (1 / 2) * (Real.cot ε + Real.cot ε) :=
          mul_le_mul hcosh_inv ((abs_add_le _ _).trans (add_le_add ht1 ht2))
            (abs_nonneg _) (by positivity)
      _ = Real.cot ε := by ring
  have hε_cot_nn : 0 ≤ Real.cot ε := by
    obtain ⟨i₀⟩ := hT.nonempty
    obtain ⟨m, hm, c, _, _, _, hc_adj, _⟩ := exists_cyclic_enum_triangles (hT.linkCycle i₀)
    have hadj0 : T.oneSkeleton.Adj i₀ (c ⟨0, by omega⟩) := hc_adj ⟨0, by omega⟩
    exact (abs_nonneg _).trans (hB i₀ _ hadj0)
  have hA : ∀ i : V, |hyperAreaWeightA T d i| ≤ 2 * (D : ℝ) * Real.cot ε := by
    intro i
    rw [hyperAreaWeightA_def]
    refine (hT.abs_finsum_adj_le i (fun j ↦ Real.tanh (d i j / 2) ^ 2 *
        ∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1))
      (mul_nonneg zero_le_two hε_cot_nn) fun j hij ↦ ?_).trans_eq (by ring)
    obtain ⟨k₁, k₂, hne, hopp⟩ := hT.exists_two_opp hij
    let _ : Fintype {k : V // IsTriangle T i j k} := (hT.edge_tri_finite i j).fintype
    let e2 : Fin 2 ≃ {k : V // IsTriangle T i j k} :=
      ⟨fun m ↦ if m = 0 then ⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩ else ⟨k₂, (hopp k₂).mpr (Or.inr rfl)⟩,
       fun k ↦ if k.1 = k₁ then 0 else 1, fun m ↦ by fin_cases m <;> simp [hne.symm],
       fun k ↦ Subtype.ext <| by rcases (hopp k.1).mp k.2 with h | h <;> simp [h, hne.symm]⟩
    rw [← finsum_comp_equiv e2, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    dsimp only [e2]
    simp only [abs_mul]
    have htri1 := (hopp k₁).mpr (Or.inl rfl)
    have htri2 := (hopp k₂).mpr (Or.inr rfl)
    have ht1 := abs_tan_hyperHalfAngleDiff_le_cot hdu htri1 hε
      (hnd_ang _ _ _ htri1) (hnd_ang _ _ _ htri1.rot) (hnd_ang _ _ _ htri1.rot')
    have ht2 := abs_tan_hyperHalfAngleDiff_le_cot hdu htri2 hε
      (hnd_ang _ _ _ htri2) (hnd_ang _ _ _ htri2.rot) (hnd_ang _ _ _ htri2.rot')
    have htanh_lt : |Real.tanh (d i j / 2)| < 1 := by
      rw [abs_lt]
      have hs := Real.sinh_lt_cosh (d i j / 2)
      have hsn := Real.sinh_lt_cosh (-(d i j / 2))
      rw [Real.sinh_neg, Real.cosh_neg] at hsn
      rw [Real.tanh_eq_sinh_div_cosh]
      exact ⟨(lt_div_iff₀ (Real.cosh_pos _)).mpr (by linarith),
        (div_lt_one (Real.cosh_pos _)).mpr hs⟩
    have htanh_sq : |Real.tanh (d i j / 2) ^ 2| ≤ 1 := by
      rw [abs_pow]
      nlinarith [abs_nonneg (Real.tanh (d i j / 2))]
    calc |Real.tanh (d i j / 2) ^ 2| *
          |Real.tan (hyperHalfAngleDiff d i j k₁) + Real.tan (hyperHalfAngleDiff d i j k₂)|
        ≤ 1 * (Real.cot ε + Real.cot ε) :=
          mul_le_mul htanh_sq ((abs_add_le _ _).trans (add_le_add ht1 ht2))
            (abs_nonneg _) zero_le_one
      _ = 2 * Real.cot ε := by ring
  have hdiag : ∀ i : V, |hyperCurvatureDeriv T d₀ u i i| ≤ 3 * (D : ℝ) * Real.cot ε := by
    intro i
    rw [hyperCurvatureDeriv_diag]
    have h1 : |∑ᶠ k : {k : V // T.oneSkeleton.Adj i k}, hyperEdgeWeightB T d i k.1| ≤
        (D : ℝ) * Real.cot ε := hT.abs_finsum_adj_le i _ hε_cot_nn (fun j hij ↦ hB i j hij)
    have h2 : |hyperAreaWeightA T d i| ≤ 2 * (D : ℝ) * Real.cot ε := hA i
    calc |∑ᶠ k : {k : V // T.oneSkeleton.Adj i k}, hyperEdgeWeightB T d i k.1 +
          hyperAreaWeightA T d i|
        ≤ |∑ᶠ k : {k : V // T.oneSkeleton.Adj i k}, hyperEdgeWeightB T d i k.1| +
          |hyperAreaWeightA T d i| := abs_add_le _ _
      _ ≤ (D : ℝ) * Real.cot ε + 2 * (D : ℝ) * Real.cot ε := add_le_add h1 h2
      _ = 3 * (D : ℝ) * Real.cot ε := by ring
  refine ⟨hB, hA, hdiag, fun i ↦ ?_⟩
  have hsum_adj : |(∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |hyperCurvatureDeriv T d₀ u i j.1|)| ≤
      (D : ℝ) * Real.cot ε :=
    hT.abs_finsum_adj_le i (fun j ↦ |hyperCurvatureDeriv T d₀ u i j|) hε_cot_nn fun j hij ↦ by
      rw [abs_abs, hyperCurvatureDeriv_offDiag T d₀ u hij, abs_neg]
      exact hB i j hij
  have hsum_nn : 0 ≤ ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
      |hyperCurvatureDeriv T d₀ u i j.1| := finsum_nonneg fun _ ↦ abs_nonneg _
  rw [abs_of_nonneg hsum_nn] at hsum_adj
  linarith [hdiag i]

/-! ### 5. Smoothness (`ContDiffAt ℝ n`) of Angles, Curvatures, and Flow RHS -/

/-- Smoothness (`ContDiffAt ℝ n`) of `hyperTriAngle (hyperConformalScale (extend w) d₀) a b c`
on `S → ℝ` when `a, b, c ∈ S` and `{a, b, c}` is admissible at `w₀`. -/
theorem contDiffAt_hyperTriAngle_conformalScale (d₀ : V → V → ℝ) {a b c : V} {S : Finset V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) {w₀ : S → ℝ}
    (h1 : 0 < d₀ a b) (h2 : 0 < d₀ a c) (h3 : 0 < d₀ b c)
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d₀ a b c)
      ![Function.extend Subtype.val w₀ 0 a,
        Function.extend Subtype.val w₀ 0 b,
        Function.extend Subtype.val w₀ 0 c])
    {n : ℕ∞ω} :
    ContDiffAt ℝ n
      (fun w : S → ℝ ↦
        hyperTriAngle (hyperConformalScale (Function.extend Subtype.val w 0) d₀) a b c) w₀ := by
  have hext (w : S → ℝ) (v : V) (hv : v ∈ S) : Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
  have hε : ∀ q : Fin 3, (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 := fun _ ↦ Or.inl rfl
  let η : Fin 3 → ℝ := hvsη d₀ a b c
  let proj : (S → ℝ) → (Fin 3 → ℝ) := fun w ↦ ![w ⟨a, ha⟩, w ⟨b, hb⟩, w ⟨c, hc⟩]
  have hproj_cd {k : ℕ∞ω} : ContDiff ℝ k proj :=
    contDiff_pi.mpr fun m ↦ by fin_cases m <;> exact contDiff_apply ℝ (fun _ : S ↦ ℝ) _
  have hadm0 : IsHyperTriAdmissible (fun _ ↦ 0) η (proj w₀) := by
    rwa [hext w₀ a ha, hext w₀ b hb, hext w₀ c hc] at hadm
  have heveq : (fun w : S → ℝ ↦ hyperAngle (fun _ ↦ 0) η (proj w) 0) =ᶠ[nhds w₀]
      fun w : S → ℝ ↦
        hyperTriAngle (hyperConformalScale (Function.extend Subtype.val w 0) d₀) a b c := by
    filter_upwards [(hproj_cd (k := 0)).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_hyperTriAdmissible hε η).mem_nhds hadm0)] with w hw
    have hwa : IsHyperTriAdmissible (fun _ ↦ 0) η
        ![Function.extend Subtype.val w 0 a, Function.extend Subtype.val w 0 b,
          Function.extend Subtype.val w 0 c] := by
      rw [hext w a ha, hext w b hb, hext w c hc]; exact hw
    rw [hyperTriAngle_conformalScale_eq_hyperAngle h1.le h2.le h3.le hwa,
      hext w a ha, hext w b hb, hext w c hc]
  have hcd_ang : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ hyperAngle (fun _ ↦ 0) η v 0) (proj w₀) := by
    have hopen := isOpen_hyperTriAdmissible hε η
    have h01 : 0 < hyperCoshEdgeLen (fun _ ↦ 0) η (proj w₀) 1 ^ 2 - 1 := by
      nlinarith [hadm0.2.1 1]
    have h02 : 0 < hyperCoshEdgeLen (fun _ ↦ 0) η (proj w₀) 2 ^ 2 - 1 := by
      nlinarith [hadm0.2.1 2]
    have hc_cd : ∀ m : Fin 3, ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦
        hyperCoshEdgeLen (fun _ ↦ 0) η v m) (proj w₀) := fun m ↦ by
      have hcoord : ∀ q : Fin 3, ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ v q) (proj w₀) := fun q ↦
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) q).contDiffAt
      simp only [hyperCoshEdgeLen_def, hyperVertexCosh_zero, hyperVertexSinh_zero, one_mul]
      exact contDiffAt_const.add ((contDiffAt_const.mul (hcoord (triNext m)).exp).mul
        (hcoord (triPrev m)).exp)
    have hcos_cd : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ hyperCosAngle (fun _ ↦ 0) η v 0)
        (proj w₀) :=
      ((((hc_cd 1).mul (hc_cd 2)).sub (hc_cd 0)).div
        ((((hc_cd 1).pow 2 |>.sub contDiffAt_const).sqrt h01.ne').mul
          (((hc_cd 2).pow 2 |>.sub contDiffAt_const).sqrt h02.ne'))
        (mul_pos (Real.sqrt_pos.mpr h01) (Real.sqrt_pos.mpr h02)).ne').congr_of_eventuallyEq (by
          filter_upwards [hopen.mem_nhds hadm0] with v hv
          exact hv.hyperCosAngle_eq_coshEdge 0)
    have habs := abs_lt.mp (hadm0.abs_hyperCosAngle_lt_one 0)
    exact (Real.contDiffAt_arccos habs.1.ne' habs.2.ne).comp (proj w₀) hcos_cd
  exact (hcd_ang.comp w₀ hproj_cd.contDiffAt).congr_of_eventuallyEq heveq.symm

/-- Smoothness (`ContDiffAt ℝ n`) of `hyperCurvature T (hyperConformalScale (extend w) d₀) i` on
`S → ℝ` when `i` and all neighbors of `i` belong to `S`. -/
theorem contDiffAt_hyperCurvature_conformalScale {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ)
    {i : V} {S : Finset V} (hi : i ∈ S) (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S)
    {w₀ : S → ℝ} (hadm : IsHyperStarAdmissible T d₀ i (Function.extend Subtype.val w₀ 0))
    {n : ℕ∞ω} :
    ContDiffAt ℝ n
      (fun w : S → ℝ ↦
        hyperCurvature T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i)
      w₀ := by
  classical
  let _ : Fintype {p : V × V // IsTriangle T i p.1 p.2} := (hT.tri_finite i).fintype
  have heveq : (fun w : S → ℝ ↦ 2 * Real.pi - (1 / 2 : ℝ) *
        ∑ p : {p : V × V // IsTriangle T i p.1 p.2},
          hyperTriAngle (hyperConformalScale (Function.extend Subtype.val w 0) d₀)
            i p.1.1 p.1.2) =
      fun w : S → ℝ ↦
        hyperCurvature T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i := by
    ext w; rw [hyperCurvature_def, finsum_eq_sum_of_fintype]
  rw [← heveq]
  refine ContDiffAt.sub contDiffAt_const (contDiffAt_const.mul (ContDiffAt.sum fun p _ ↦ ?_))
  obtain ⟨h1, h2, h3, hadm_p⟩ := (isHyperStarAdmissible_iff.mp hadm) p.1.1 p.1.2 p.2
  exact contDiffAt_hyperTriAngle_conformalScale d₀ hi (hS p.1.1 p.2.adj_12) (hS p.1.2 p.2.adj_13)
    h1 h2 h3 hadm_p

/-- Smoothness (`ContDiffAt ℝ n`) of `hyperCurvatureFlowRHS` on `S → ℝ` when `i` and its $2$-ball
belong to `S`. -/
theorem contDiffAt_hyperCurvatureFlowRHS {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {S : Finset V} (hi : i ∈ S)
    (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S ∧ ∀ k : V, T.oneSkeleton.Adj j k → k ∈ S)
    {w₀ : S → ℝ}
    (hadm_i : IsHyperStarAdmissible T d₀ i (Function.extend Subtype.val w₀ 0))
    (hadm_j : ∀ j : V, T.oneSkeleton.Adj i j →
      IsHyperStarAdmissible T d₀ j (Function.extend Subtype.val w₀ 0))
    {n : ℕ∞ω} :
    ContDiffAt ℝ n
      (fun w : S → ℝ ↦
        hyperCurvatureFlowRHS T d₀ (Function.extend Subtype.val w 0) i) w₀ := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let _ : ∀ j : {j : V // T.oneSkeleton.Adj i j}, Fintype {k : V // IsTriangle T i j.1 k} :=
    fun j ↦ (hT.edge_tri_finite i j.1).fintype
  have hext (w : S → ℝ) (v : V) (hv : v ∈ S) : Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
  have hhalf_cd : ∀ {j k : V} (htri : IsTriangle T i j k),
      ContDiffAt ℝ n (fun w : S → ℝ ↦
        Real.tan (hyperHalfAngleDiff (hyperConformalScale (Function.extend Subtype.val w 0) d₀)
          i j k)) w₀ := by
    intro j k htri
    have hjS := (hS j htri.adj_12).1
    have hkS := (hS k htri.adj_13).1
    obtain ⟨h1, h2, h3, hadm_tri⟩ := (isHyperStarAdmissible_iff.mp hadm_i) j k htri
    obtain ⟨h21, h22, h23, hadm_rot⟩ :=
      (isHyperStarAdmissible_iff.mp (hadm_j j htri.adj_12)) k i htri.rot
    obtain ⟨h31, h32, h33, hadm_rot'⟩ :=
      (isHyperStarAdmissible_iff.mp (hadm_j k htri.adj_13)) i j htri.rot'
    have hA1 := contDiffAt_hyperTriAngle_conformalScale d₀ hi hjS hkS h1 h2 h3 hadm_tri (n := n)
    have hA2 := contDiffAt_hyperTriAngle_conformalScale d₀ hjS hkS hi h21 h22 h23 hadm_rot (n := n)
    have hA3 := contDiffAt_hyperTriAngle_conformalScale d₀ hkS hi hjS h31 h32 h33 hadm_rot'
      (n := n)
    have hsum : ContDiffAt ℝ n (fun w : S → ℝ ↦
        hyperHalfAngleDiff (hyperConformalScale (Function.extend Subtype.val w 0) d₀)
          i j k) w₀ := by
      have heq_ha : (fun w : S → ℝ ↦
          hyperHalfAngleDiff (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j k) =
          fun w : S → ℝ ↦
            (hyperTriAngle (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j k +
              hyperTriAngle (hyperConformalScale (Function.extend Subtype.val w 0) d₀) j k i -
              hyperTriAngle (hyperConformalScale (Function.extend Subtype.val w 0) d₀) k i j) /
              2 := funext fun w ↦ hyperHalfAngleDiff_def _ _ _ _
      rw [heq_ha]
      exact ((hA1.add hA2).sub hA3).div_const 2
    obtain ⟨ha0, ha1, ha2⟩ := hyperTriAngle_conformalScale_eq_hyperAngle_all hd₀.symm
      h1.le h2.le h3.le hadm_tri
    have harea := hyperArea_pos hadm_tri
    rw [hyperArea_def, Fin.sum_univ_three] at harea
    have hpi_lt : -(Real.pi / 2) <
        hyperHalfAngleDiff (hyperConformalScale (Function.extend Subtype.val w₀ 0) d₀) i j k ∧
        hyperHalfAngleDiff (hyperConformalScale (Function.extend Subtype.val w₀ 0) d₀) i j k <
          Real.pi / 2 := by
      have hp0 := hyperAngle_pos hadm_tri 0
      have hp1 := hyperAngle_pos hadm_tri 1
      have hp2 := hyperAngle_pos hadm_tri 2
      rw [hyperHalfAngleDiff_def, ha0, ha1, ha2]
      constructor <;> linarith
    have hcos_ne : Real.cos (hyperHalfAngleDiff
        (hyperConformalScale (Function.extend Subtype.val w₀ 0) d₀) i j k) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo hpi_lt).ne'
    have htan_eq : (fun w : S → ℝ ↦
        Real.tan (hyperHalfAngleDiff
          (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j k)) =
        fun w : S → ℝ ↦
          Real.sin (hyperHalfAngleDiff
            (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j k) /
          Real.cos (hyperHalfAngleDiff
            (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j k) :=
      funext fun _ ↦ Real.tan_eq_sin_div_cos _
    rw [htan_eq]
    exact hsum.sin.div hsum.cos hcos_ne
  have hlen_cd : ∀ j : V, T.oneSkeleton.Adj i j →
      ContDiffAt ℝ n (fun w : S → ℝ ↦
        hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j / 2) w₀ := by
    intro j hij
    have hjS := (hS j hij).1
    have hcoord_i : ContDiffAt ℝ n (fun w : S → ℝ ↦ w ⟨i, hi⟩) w₀ :=
      (contDiff_apply ℝ (fun _ : S ↦ ℝ) ⟨i, hi⟩).contDiffAt
    have hcoord_j : ContDiffAt ℝ n (fun w : S → ℝ ↦ w ⟨j, hjS⟩) w₀ :=
      (contDiff_apply ℝ (fun _ : S ↦ ℝ) ⟨j, hjS⟩).contDiffAt
    have harg_cd : ContDiffAt ℝ n (fun w : S → ℝ ↦
        Real.exp ((w ⟨i, hi⟩ + w ⟨j, hjS⟩) / 2) * Real.sinh (d₀ i j / 2)) w₀ :=
      (((hcoord_i.add hcoord_j).div_const 2).exp).mul contDiffAt_const
    have hcd_arsinh : ContDiffAt ℝ n Real.arsinh
        (Real.exp ((w₀ ⟨i, hi⟩ + w₀ ⟨j, hjS⟩) / 2) * Real.sinh (d₀ i j / 2)) :=
      Real.contDiff_arsinh.contDiffAt
    have heq_len : (fun w : S → ℝ ↦
        hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j / 2) =
        Real.arsinh ∘ fun w : S → ℝ ↦
          Real.exp ((w ⟨i, hi⟩ + w ⟨j, hjS⟩) / 2) * Real.sinh (d₀ i j / 2) := by
      ext w
      simp only [Function.comp_apply, hyperConformalScale_apply, hext w i hi, hext w j hjS]
      ring
    rw [heq_len]
    exact hcd_arsinh.comp w₀ harg_cd
  have hB_cd : ∀ j : {j : V // T.oneSkeleton.Adj i j},
      ContDiffAt ℝ n (fun w : S → ℝ ↦
        hyperEdgeWeightB T
          (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j.1) w₀ := by
    intro j
    have hsum_cd : ContDiffAt ℝ n (fun w : S → ℝ ↦
        ∑ k : {k : V // IsTriangle T i j.1 k},
          Real.tan (hyperHalfAngleDiff (hyperConformalScale (Function.extend Subtype.val w 0) d₀)
            i j.1 k.1)) w₀ :=
      ContDiffAt.sum fun k _ ↦ hhalf_cd k.2
    have hcosh_cd : ContDiffAt ℝ n (fun w : S → ℝ ↦
        1 / (2 * Real.cosh
          (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2) ^ 2)) w₀ :=
      contDiffAt_const.div (contDiffAt_const.mul ((Real.contDiff_cosh.contDiffAt.comp w₀
        (hlen_cd j.1 j.2)).pow 2)) (by positivity)
    have heq_B : (fun w : S → ℝ ↦
        hyperEdgeWeightB T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j.1) =
        fun w : S → ℝ ↦
          1 / (2 * Real.cosh
            (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2) ^ 2) *
            ∑ k : {k : V // IsTriangle T i j.1 k},
              Real.tan (hyperHalfAngleDiff
                (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j.1 k.1) := by
      ext w; rw [hyperEdgeWeightB_def, finsum_eq_sum_of_fintype]
    rw [heq_B]
    exact hcosh_cd.mul hsum_cd
  have hA_cd : ContDiffAt ℝ n (fun w : S → ℝ ↦
      hyperAreaWeightA T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i) w₀ := by
    have hterm_cd : ∀ j : {j : V // T.oneSkeleton.Adj i j},
        ContDiffAt ℝ n (fun w : S → ℝ ↦
          Real.tanh (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2) ^ 2 *
            ∑ k : {k : V // IsTriangle T i j.1 k},
              Real.tan (hyperHalfAngleDiff
                (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j.1 k.1)) w₀ := by
      intro j
      have htanh_eq : (fun w : S → ℝ ↦
          Real.tanh (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2)) =
          fun w : S → ℝ ↦
            Real.sinh (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2) /
            Real.cosh (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2) :=
        funext fun _ ↦ Real.tanh_eq_sinh_div_cosh _
      have htanh_cd : ContDiffAt ℝ n (fun w : S → ℝ ↦
          Real.tanh (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2))
          w₀ := by
        rw [htanh_eq]
        exact (Real.contDiff_sinh.contDiffAt.comp w₀ (hlen_cd j.1 j.2)).div
          (Real.contDiff_cosh.contDiffAt.comp w₀ (hlen_cd j.1 j.2)) (Real.cosh_pos _).ne'
      exact (htanh_cd.pow 2).mul
        (ContDiffAt.sum fun (k : {k : V // IsTriangle T i j.1 k}) _ ↦ hhalf_cd k.2)
    have heq_A : (fun w : S → ℝ ↦
        hyperAreaWeightA T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i) =
        fun w : S → ℝ ↦ ∑ j : {j : V // T.oneSkeleton.Adj i j},
          Real.tanh (hyperConformalScale (Function.extend Subtype.val w 0) d₀ i j.1 / 2) ^ 2 *
            ∑ k : {k : V // IsTriangle T i j.1 k},
              Real.tan (hyperHalfAngleDiff
                (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j.1 k.1) := by
      ext w
      rw [hyperAreaWeightA_def, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [finsum_eq_sum_of_fintype]
    rw [heq_A]
    exact ContDiffAt.sum fun j _ ↦ hterm_cd j
  have hKi := contDiffAt_hyperCurvature_conformalScale hT d₀ hi (fun j hj ↦ (hS j hj).1) hadm_i
    (n := n)
  have hKj (j : {j : V // T.oneSkeleton.Adj i j}) :=
    contDiffAt_hyperCurvature_conformalScale hT d₀ (hS j.1 j.2).1 (hS j.1 j.2).2 (hadm_j j.1 j.2)
      (n := n)
  have heq_main : (fun w : S → ℝ ↦
      hyperCurvatureFlowRHS T d₀ (Function.extend Subtype.val w 0) i) =
      fun w : S → ℝ ↦
        (∑ j : {j : V // T.oneSkeleton.Adj i j},
          hyperEdgeWeightB T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i j.1 *
            (hyperCurvature T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) j.1 -
              hyperCurvature T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i)) -
          hyperAreaWeightA T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i *
            hyperCurvature T (hyperConformalScale (Function.extend Subtype.val w 0) d₀) i := by
    ext w; rw [hyperCurvatureFlowRHS_def, finsum_eq_sum_of_fintype]
  rw [heq_main]
  exact (ContDiffAt.sum fun j _ ↦ (hB_cd j).mul ((hKj j).sub hKi)).sub (hA_cd.mul hKi)

end HyperbolicVariationSection

end Papers.arxiv_2610_25745
