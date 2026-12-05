module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.SphericalRepresentation

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2610_39502.RadialTransforms
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Bochner Spherical-Cap Representations of `R_α` and Geodesic X-Ray Formula on `ℍ^2`

This module completes Section 7 of Datta, Deshmukh, and Kumar (`arXiv:2610.39502v1`), proving in
Lean with standard Lean axioms:

1. **Bochner spherical-cap representation on `Q • stdXiKAt`** (Theorem 7.2, Eq. `(7.4)`):
   `isWeightedKPlaneIntegrableAt_orthAct_stdXiKAt_iff_cap` and
   `weightedKPlaneTransform_orthAct_stdXiKAt_eq_cap` for any real normed space `E`.
2. **Coordinate-free subspace spherical-cap representation** (Theorem 7.2, Eq. `(7.3)`):
   `xiKCapSubspace`, `xiKCapSphereEmbed`, `eWeightedKPlaneTransform_eq_subspace_cap`,
   `isWeightedKPlaneIntegrableAt_iff_subspace_cap`, and
   `weightedKPlaneTransform_eq_subspace_cap`.
3. **Geodesic X-ray formula on `ℍ^2`** (Theorem 7.1, Eq. `(7.2)`): `geodesicH2`,
   `eWeightedKPlaneTransform_geodesicH2_eq_cap`,
   `isWeightedKPlaneIntegrableAt_geodesicH2_iff_cap`,
   `xrayTransformH2_eq_cap`, and Poincaré-ball form `xrayTransformH2_poincare_eq_cap`.
4. **Erratum 4 counterexamples**: `erratum4_xrayH2_half_artanh_false` (`ℝ`-valued) and
   `erratum4_xrayH2_half_artanh_false_complex` (`ℂ`-valued) showing that for
   `f(x) = cosh⁻⁴ d(0, x)` on `ℍ^2` at `h = 1`, `R f(ω̄, 1)` is strictly smaller than the
   printed Eq. `(7.2)` right-hand side containing the extraneous factor `1 / 2` in `artanh`.

## Main declarations

* `Papers.arxiv_2610_39502.isWeightedKPlaneIntegrableAt_orthAct_stdXiKAt_iff_cap`,
  `Papers.arxiv_2610_39502.weightedKPlaneTransform_orthAct_stdXiKAt_eq_cap`.
* `Papers.arxiv_2610_39502.xiKCapSubspace`, `Papers.arxiv_2610_39502.xiKCapSphereEmbed`,
  `Papers.arxiv_2610_39502.eWeightedKPlaneTransform_eq_subspace_cap`,
  `Papers.arxiv_2610_39502.isWeightedKPlaneIntegrableAt_iff_subspace_cap`,
  `Papers.arxiv_2610_39502.weightedKPlaneTransform_eq_subspace_cap`.
* `Papers.arxiv_2610_39502.geodesicH2`,
  `Papers.arxiv_2610_39502.eWeightedKPlaneTransform_geodesicH2_eq_cap`,
  `Papers.arxiv_2610_39502.isWeightedKPlaneIntegrableAt_geodesicH2_iff_cap`,
  `Papers.arxiv_2610_39502.xrayTransformH2_eq_cap`,
  `Papers.arxiv_2610_39502.xrayTransformH2_poincare_eq_cap`.
* `Papers.arxiv_2610_39502.erratum4_xrayH2_half_artanh_false`,
  `Papers.arxiv_2610_39502.erratum4_xrayH2_half_artanh_false_complex`.

## Source correspondence

* Section 7 (`\label{LPLPBoundednessSection}`, lines 1367–1419):
  * Theorem 7.1 (`\label{XRayH2Formula}`, Eq. `(7.2)`): `geodesicH2`, `xrayTransformH2_eq_cap`,
    `xrayTransformH2_poincare_eq_cap`.
  * Theorem 7.2 (`\label{FormulaGeneralFunctions}`, Eqs. `(7.3)`–`(7.4)`):
    `eWeightedKPlaneTransform_eq_subspace_cap`, `weightedKPlaneTransform_eq_subspace_cap`,
    `weightedKPlaneTransform_orthAct_stdXiKAt_eq_cap`.

## Formalization Notes

* **Erratum 4 (Theorem 7.1 `\label{XRayH2Formula}`, Eq. `(7.2)`, and Theorem 7.2
  Eqs. `(7.3)`–`(7.4)`)**:
  Under the paper's geodesic polar convention `f(ω, t) = f(exp_0(t ω))` from Proposition 2.1,
  Eq. `(7.2)` prints an extraneous `1 / 2` inside `f(ω, (1 / 2) tanh⁻¹(tanh h / ⟪ω, ω̄⟫))`;
  we prove the corrected formula `xrayTransformH2_eq_cap` (and its Poincaré ball equivalent
  `xrayTransformH2_poincare_eq_cap`, where Poincaré radius is `tanh((1 / 2) artanh(...))` while
  hyperbolic distance is `artanh(...)`) and formalize `ℝ`- and `ℂ`-valued counterexamples
  `erratum4_xrayH2_half_artanh_false` and `erratum4_xrayH2_half_artanh_false_complex` with
  `f(x) = cosh⁻⁴ d(0, x)` at `h = 1`. In Eq. `(7.3)` the vector `u ∈ ξ^⊥` is the normal tangent
  vector `xiKNormalVec ξ` with `‖u‖ = d(0, ξ)`, and in Eq. `(7.4)` the printed differential
  `dh` stands for `dω`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Bochner Spherical-Cap Formula on `Q • stdXiKAt` (Theorem 7.2, Eq. `(7.4)`) -/

private def stdCapSet (k : ℕ) (h : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  {ω | Real.tanh h < (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)}

private lemma measurableSet_stdCapSet' (k : ℕ) (h : ℝ) : MeasurableSet (stdCapSet k h) :=
  (isOpen_lt continuous_const
    ((EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val)).measurableSet

private def stdCapKernel (k : ℕ) (α h : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : ℝ :=
  (((Real.tanh h)⁻¹ ^ 2 *
      ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2 - 1) ^ (-((α + 1) / 2)) *
    (1 - ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2) ^ ((α - (k : ℝ)) / 2)) /
    Real.sinh h

private def stdCapHypMap (m k : ℕ) (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (h : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : HypSpace m :=
  hypPolarOrigin
    (Real.artanh (Real.tanh h / (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)))
    (orthSphereAct Q (stdCapSphereEmbed m k hk ω))

private lemma measurable_artanh' : Measurable Real.artanh := by
  change Measurable (fun x : ℝ ↦ Real.log (Real.sqrt ((1 + x) / (1 - x))))
  exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
    ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))

private lemma measurable_stdCapHypMap {m k : ℕ} (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (h : ℝ) :
    Measurable (stdCapHypMap m k hk Q h) := by
  have hc_last : Continuous (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) :=
    (EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val
  have hm_pol : Measurable (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      hypPolarOrigin p.1 p.2) := by
    simpa only [hypPolarAt_hypOrigin] using
      (contMDiff_hypPolarAt (hypOrigin m)).continuous.measurable
  exact hm_pol.comp ((measurable_artanh'.comp (measurable_const.div hc_last.measurable)).prodMk
    (((continuous_orthSphereAct (m + 1)).comp (continuous_const.prodMk continuous_id)).comp
      (continuous_stdCapSphereEmbed m k hk)).measurable)

private lemma measurable_stdCapKernel' {k : ℕ} (α h : ℝ) : Measurable (stdCapKernel k α h) := by
  have hm_c : Measurable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) :=
    ((EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val).measurable
  exact ((((measurable_const.mul (hm_c.pow_const 2)).sub measurable_const).pow_const _).mul
    ((measurable_const.sub (hm_c.pow_const 2)).pow_const _)).div measurable_const

private lemma sq_coord_le_one_of_mem_sphere {d : ℕ}
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin d) :
    ((ω : EuclideanSpace ℝ (Fin d)) i) ^ 2 ≤ 1 := by
  have hle := PiLp.norm_apply_le (p := 2) (ω : EuclideanSpace ℝ (Fin d)) i
  rw [Real.norm_eq_abs, norm_eq_of_mem_sphere ω] at hle
  nlinarith [abs_nonneg ((ω : EuclideanSpace ℝ (Fin d)) i),
    sq_abs ((ω : EuclideanSpace ℝ (Fin d)) i)]

private lemma tanh_pos_of_pos {h : ℝ} (hh : 0 < h) : 0 < Real.tanh h :=
  Real.tanh_eq_sinh_div_cosh h ▸ div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)

private lemma stdCap_factor_pos {k : ℕ} {h : ℝ} (hh : 0 < h)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (hω : ω ∈ stdCapSet k h) :
    0 < (Real.tanh h)⁻¹ ^ 2 * ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2 - 1 := by
  have hgt : 1 < (Real.tanh h)⁻¹ * (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := by
    rw [inv_mul_eq_div, one_lt_div (tanh_pos_of_pos hh)]; exact hω
  nlinarith [mul_pow (Real.tanh h)⁻¹ ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) 2]

private lemma stdCapKernel_natCast_pos {k : ℕ} {h : ℝ} (hh : 0 < h)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (hω : ω ∈ stdCapSet k h) :
    0 < stdCapKernel k (k : ℝ) h ω := by
  dsimp only [stdCapKernel]; rw [sub_self, zero_div, Real.rpow_zero, mul_one]
  exact div_pos (Real.rpow_pos_of_pos (stdCap_factor_pos hh hω) _) (Real.sinh_pos_iff.mpr hh)

private lemma artanh_tanh_div_pos {h c : ℝ} (hh : 0 < h) (hc1 : Real.tanh h < c) :
    0 < Real.artanh (Real.tanh h / c) :=
  Real.artanh_pos
    ⟨div_pos (tanh_pos_of_pos hh) (lt_trans (tanh_pos_of_pos hh) hc1),
     (div_lt_one (lt_trans (tanh_pos_of_pos hh) hc1)).mpr hc1⟩

private lemma sinh_mul_eq_cosh_mul_tanh {h c : ℝ} (hh : 0 < h) (hc : Real.tanh h < c) :
    Real.sinh (Real.artanh (Real.tanh h / c)) * c =
      Real.cosh (Real.artanh (Real.tanh h / c)) * Real.tanh h := by
  have hth := tanh_pos_of_pos hh; have hc_pos := lt_trans hth hc
  have hdiv : Real.sinh (Real.artanh (Real.tanh h / c)) /
      Real.cosh (Real.artanh (Real.tanh h / c)) = Real.tanh h / c := by
    rw [← Real.tanh_eq_sinh_div_cosh]
    exact Real.tanh_artanh ⟨by linarith [div_pos hth hc_pos], (div_lt_one hc_pos).mpr hc⟩
  exact ((div_eq_div_iff (Real.cosh_pos _).ne' hc_pos.ne').mp hdiv).trans (mul_comm _ _)

private lemma hypTime_stdXiKAt_foot {m k : ℕ} (hk : k ≤ m) (h : ℝ) :
    hypTime (originFoot (stdXiKAt m k hk h)).ofWithMetric = Real.cosh h := by
  rw [originFoot_stdXiKAt_ofWithMetric, hypTime_def, norm_smul, stdNormalDir_norm, mul_one,
    Real.norm_eq_abs, sq_abs, show 1 + Real.sinh h ^ 2 = Real.cosh h ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq h], Real.sqrt_sq (Real.cosh_pos h).le]

private lemma sinh_hypDist_stdCapHypMap_sq {m k : ℕ} (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (hω : ω ∈ stdCapSet k h) :
    Real.sinh (hypDist (stdCapHypMap m k hk Q h ω)
        (originFoot (orthActXiK Q (stdXiKAt m k hk h)))) ^ 2 =
      (1 - ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2) /
        ((Real.tanh h)⁻¹ ^ 2 * ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2 - 1) := by
  set c := (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
  have hth_pos := tanh_pos_of_pos hh; have hc_pos := lt_trans hth_pos hω
  set t := Real.artanh (Real.tanh h / c)
  let eLast : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨stdNormalDir m k hk, by rw [mem_sphere_zero_iff_norm, stdNormalDir_norm]⟩
  have hfoot : originFoot (orthActXiK Q (stdXiKAt m k hk h)) =
      hypPolarOrigin h (orthSphereAct Q eLast) :=
    WithMetric.ofWithMetric_injective <| by
      rw [originFoot_orthActXiK, LorentzGroup.ofOrthogonal_smul, originFoot_stdXiKAt_ofWithMetric,
        ofWithMetric_hypPolarOrigin, coe_orthSphereAct, map_smul]
  have hdist : hypDist (stdCapHypMap m k hk Q h ω)
      (originFoot (orthActXiK Q (stdXiKAt m k hk h))) =
      hypDist (hypPolarOrigin t (stdCapSphereEmbed m k hk ω)) (hypPolarOrigin h eLast) := by
    rw [stdCapHypMap, hfoot, ← ofOrthogonal_smul_hypPolarOrigin,
      ← ofOrthogonal_smul_hypPolarOrigin, hypDist_smul]
  have hst0 := sinh_mul_eq_cosh_mul_tanh hh hω
  have hst := hst0.trans (congrArg _ (Real.tanh_eq_sinh_div_cosh h))
  have hch2 : Real.cosh h ^ 2 = 1 + Real.sinh h ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq h]
  have hcosh_d : Real.cosh (hypDist (stdCapHypMap m k hk Q h ω)
      (originFoot (orthActXiK Q (stdXiKAt m k hk h)))) = Real.cosh t / Real.cosh h := by
    rw [hdist, cosh_hypDist_eq, hypTime_hypPolarOrigin, hypTime_hypPolarOrigin,
      ofWithMetric_hypPolarOrigin, ofWithMetric_hypPolarOrigin, inner_smul_left, inner_smul_right,
      conj_trivial, inner_stdCapSphereEmbed_stdNormalDir]
    change Real.cosh t * Real.cosh h - Real.sinh t * (Real.sinh h * c) = Real.cosh t / Real.cosh h
    rw [show Real.sinh t * (Real.sinh h * c) = (Real.sinh t * c) * Real.sinh h by ring, hst]
    field_simp [(Real.cosh_pos h).ne']; rw [hch2]; ring
  have hcs_ne : c ^ 2 - Real.tanh h ^ 2 ≠ 0 :=
    by rw [sq_sub_sq]; exact (mul_pos (add_pos hc_pos hth_pos) (sub_pos.mpr hω)).ne'
  have h1t_ne : 1 - Real.tanh h ^ 2 ≠ 0 :=
    (show 0 < 1 - Real.tanh h ^ 2 by nlinarith [Real.tanh_lt_one h, hth_pos]).ne'
  have hct_val : Real.cosh t ^ 2 = c ^ 2 / (c ^ 2 - Real.tanh h ^ 2) := by
    apply eq_div_of_mul_eq hcs_ne
    have hsq_eq : (Real.sinh t * c) ^ 2 = (Real.tanh h * Real.cosh t) ^ 2 := by rw [hst0]; ring
    linear_combination hsq_eq + c ^ 2 * Real.cosh_sq_sub_sinh_sq t
  have hch_val : Real.cosh h ^ 2 = 1 / (1 - Real.tanh h ^ 2) := by
    apply eq_div_of_mul_eq h1t_ne
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos h).ne']; linarith [hch2]
  have hsh_sq : Real.sinh (hypDist (stdCapHypMap m k hk Q h ω)
      (originFoot (orthActXiK Q (stdXiKAt m k hk h)))) ^ 2 =
      (Real.cosh t / Real.cosh h) ^ 2 - 1 := by
    rw [← hcosh_d]; linarith [Real.cosh_sq_sub_sinh_sq
      (hypDist (stdCapHypMap m k hk Q h ω) (originFoot (orthActXiK Q (stdXiKAt m k hk h))))]
  rw [hsh_sq, div_pow, hct_val, hch_val]
  field_simp [(stdCap_factor_pos hh hω).ne', hcs_ne, h1t_ne, hth_pos.ne']; ring

private lemma sinh_hypDist_stdCapHypMap_rpow_mul {m k : ℕ} (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (α : ℝ) {h : ℝ} (hh : 0 < h)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (hω : ω ∈ stdCapSet k h) :
    Real.sinh (hypDist (stdCapHypMap m k hk Q h ω)
        (originFoot (orthActXiK Q (stdXiKAt m k hk h)))) ^ (α - (k : ℝ)) *
        stdCapKernel k (k : ℝ) h ω =
      stdCapKernel k α h ω := by
  set c := (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
  set A := (Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1
  set B := 1 - c ^ 2
  have hA_pos := stdCap_factor_pos hh hω
  have hB_nn : 0 ≤ B := by linarith [sq_coord_le_one_of_mem_sphere ω (Fin.last k)]
  have hsh_eq : Real.sinh (hypDist (stdCapHypMap m k hk Q h ω)
      (originFoot (orthActXiK Q (stdXiKAt m k hk h)))) = (B / A) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact ((Real.sqrt_eq_iff_eq_sq (div_nonneg hB_nn hA_pos.le)
      (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _))).mpr
      (sinh_hypDist_stdCapHypMap_sq hk Q hh hω).symm).symm
  have hrpow : Real.sinh (hypDist (stdCapHypMap m k hk Q h ω)
      (originFoot (orthActXiK Q (stdXiKAt m k hk h)))) ^ (α - (k : ℝ)) =
      A ^ (-((α - (k : ℝ)) / 2)) * B ^ ((α - (k : ℝ)) / 2) := by
    rw [hsh_eq, ← Real.rpow_mul (div_nonneg hB_nn hA_pos.le), Real.div_rpow hB_nn hA_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hA_pos.le, mul_comm]; congr 2 <;> ring
  rw [hrpow]; dsimp only [stdCapKernel]; rw [sub_self, zero_div, Real.rpow_zero, mul_one]
  rw [show A ^ (-((α - (k : ℝ)) / 2)) * B ^ ((α - (k : ℝ)) / 2) *
      (A ^ (-(((k : ℝ) + 1) / 2)) / Real.sinh h) =
      (A ^ (-((α - (k : ℝ)) / 2)) * A ^ (-(((k : ℝ) + 1) / 2)) *
        B ^ ((α - (k : ℝ)) / 2)) / Real.sinh h by ring, ← Real.rpow_add hA_pos]
  congr 4; ring

private lemma range_stdCapEmbed (m k : ℕ) (hk : k ≤ m) :
    LinearMap.range (stdCapEmbed m k hk).toLinearMap =
      stdSubspace m k hk ⊔ (ℝ ∙ stdNormalDir m k hk) := by
  refine Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨v, rfl⟩; exact stdCapEmbed_mem_sup m k hk v) ?_
  have hdisj : Disjoint (stdSubspace m k hk) (ℝ ∙ stdNormalDir m k hk) :=
    Submodule.disjoint_def.mpr fun _ hw1 hw2 ↦ by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw2
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' (stdSubspace m k hk) _).mp
        ((stdSubspace m k hk)ᗮ.smul_mem r (stdNormalDir_mem_orth m k hk)) _ hw1)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (stdSubspace m k hk) (ℝ ∙ stdNormalDir m k hk)
  have hne : stdNormalDir m k hk ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [stdNormalDir_norm]; exact one_ne_zero)
  rw [hdisj.eq_bot, finrank_bot, add_zero, MeasureTheory.finrank_stdCoordSubspace,
    finrank_span_singleton hne] at hsup
  rw [LinearMap.finrank_range_of_inj (stdCapEmbed m k hk).injective, finrank_euclideanSpace_fin,
    hsup]

private lemma image_stdCapHypMap {m k : ℕ} (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h) :
    stdCapHypMap m k hk Q h '' stdCapSet k h = xiKSet (orthActXiK Q (stdXiKAt m k hk h)) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  let KQ := LorentzGroup.ofOrthogonal U
  have hch_cs := Real.cosh_sq_sub_sinh_sq h
  have hch2 : Real.cosh h ^ 2 = 1 + Real.sinh h ^ 2 := by linarith [hch_cs]
  ext x; constructor
  · rintro ⟨ω, hω, rfl⟩
    rw [stdCapHypMap, ← ofOrthogonal_smul_hypPolarOrigin, orthActXiK_def, mem_xiKSet_lorentzActXiK,
      inv_smul_smul, mem_xiKSet_iff, xiK_eq_span_originFoot_sup_slice, xiKSlice_stdXiKAt]
    set c := (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
    set t := Real.artanh (Real.tanh h / c)
    have hmem_sup : (hypPolarOrigin t (stdCapSphereEmbed m k hk ω)).ofWithMetric ∈
        stdSubspace m k hk ⊔ (ℝ ∙ stdNormalDir m k hk) := by
      rw [ofWithMetric_hypPolarOrigin, coe_stdCapSphereEmbed, ← map_smul]
      exact stdCapEmbed_mem_sup m k hk _
    obtain ⟨z, hz, w, hw, hsum⟩ := Submodule.mem_sup.mp hmem_sup
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hz_orth' : ⟪stdNormalDir m k hk, z⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' (stdSubspace m k hk) _).mp (stdNormalDir_mem_orth m k hk) z hz
    have hz_orth : ⟪z, stdNormalDir m k hk⟫_ℝ = 0 := by rw [real_inner_comm, hz_orth']
    have hr : r = Real.sinh t * c := by
      have hin := congrArg (fun v ↦ ⟪v, stdNormalDir m k hk⟫_ℝ) hsum
      rwa [ofWithMetric_hypPolarOrigin, coe_stdCapSphereEmbed, ← map_smul,
        inner_stdCapEmbed_stdNormalDir, PiLp.smul_apply, smul_eq_mul, inner_add_left,
        hz_orth, zero_add, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        stdNormalDir_norm, one_pow, mul_one] at hin
    subst hr
    have hsc : Real.sinh t * c = Real.cosh t * (Real.sinh h / Real.cosh h) :=
      (sinh_mul_eq_cosh_mul_tanh hh hω).trans (congrArg _ (Real.tanh_eq_sinh_div_cosh h))
    have htime_z : hypTime z = Real.cosh t / Real.cosh h := by
      have hsq := hypTime_sq (hypPolarOrigin t (stdCapSphereEmbed m k hk ω)).ofWithMetric
      rw [hypTime_hypPolarOrigin, ← hsum, ← real_inner_self_eq_norm_sq] at hsq
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hz_orth, hz_orth', mul_zero, add_zero, zero_add,
        real_inner_self_eq_norm_sq, stdNormalDir_norm, one_pow, mul_one] at hsq
      rw [hsc] at hsq; field_simp [(Real.cosh_pos h).ne'] at hsq; rw [hch2] at hsq
      rw [hypTime_def, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow]
      exact (eq_div_iff (pow_ne_zero 2 (Real.cosh_pos h).ne')).mpr
        (by rw [hch2]; linear_combination -hsq)
    have hlift : hypLift (hypPolarOrigin t (stdCapSphereEmbed m k hk ω)).ofWithMetric =
        hypTime z • hypLift (originFoot (stdXiKAt m k hk h)).ofWithMetric + ((0 : ℝ), z) := by
      refine Prod.ext ?_ ?_
      · rw [hypLift_fst, hypTime_hypPolarOrigin, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          hypLift_fst, hypTime_stdXiKAt_foot hk h, add_zero, htime_z,
          div_mul_cancel₀ _ (Real.cosh_pos h).ne']
      · have hcoeff : Real.sinh t * c = hypTime z * Real.sinh h := by
          rw [hsc, htime_z]; ring
        rw [hypLift_snd, ← hsum, Prod.snd_add, Prod.smul_snd, hypLift_snd,
          originFoot_stdXiKAt_ofWithMetric, smul_smul, hcoeff, add_comm z]
    rw [hlift]
    exact Submodule.add_mem _ (Submodule.mem_sup_left
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ⟨z, hz, rfl⟩)
  · intro hx
    have hx' : KQ⁻¹ • x ∈ xiKSet (stdXiKAt m k hk h) := by
      rwa [orthActXiK_def, mem_xiKSet_lorentzActXiK] at hx
    rw [mem_xiKSet_iff, xiK_eq_span_originFoot_sup_slice, xiKSlice_stdXiKAt] at hx'
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁; obtain ⟨z, hz, rfl⟩ := hw₂
    have hfst : hypTime (KQ⁻¹ • x).ofWithMetric = a * Real.cosh h := by
      have h1 := congrArg Prod.fst hsum
      rw [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hypLift_fst, hypTime_stdXiKAt_foot hk h,
        hypLift_fst] at h1
      change a * Real.cosh h + 0 = hypTime (KQ⁻¹ • x).ofWithMetric at h1; linarith
    have ha_pos : 0 < a := pos_of_mul_pos_left (hfst ▸ hypTime_pos _) (Real.cosh_pos h).le
    have hsnd : (KQ⁻¹ • x).ofWithMetric = z + (a * Real.sinh h) • stdNormalDir m k hk := by
      have h1 := congrArg Prod.snd hsum
      rw [Prod.snd_add, Prod.smul_snd, hypLift_snd, hypLift_snd,
        originFoot_stdXiKAt_ofWithMetric, smul_smul] at h1
      exact h1.symm.trans (add_comm _ z)
    obtain ⟨v, hv⟩ : (KQ⁻¹ • x).ofWithMetric ∈
        LinearMap.range (stdCapEmbed m k hk).toLinearMap := by
      rw [range_stdCapEmbed, hsnd]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hz)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    change stdCapEmbed m k hk v = (KQ⁻¹ • x).ofWithMetric at hv
    have hz_orth' : ⟪stdNormalDir m k hk, z⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' (stdSubspace m k hk) _).mp (stdNormalDir_mem_orth m k hk) z hz
    have hz_orth : ⟪z, stdNormalDir m k hk⟫_ℝ = 0 := by rw [real_inner_comm, hz_orth']
    have hv_last : v (Fin.last k) = a * Real.sinh h := by
      rw [← inner_stdCapEmbed_stdNormalDir m k hk v, hv, hsnd, inner_add_left, hz_orth, zero_add,
        inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, stdNormalDir_norm, one_pow,
        mul_one]
    have hv_norm_sq : ‖v‖ ^ 2 = (a * Real.cosh h) ^ 2 - 1 := by
      rw [← (stdCapEmbed m k hk).norm_map, hv]
      have htsq := hypTime_sq (KQ⁻¹ • x).ofWithMetric; rw [hfst] at htsq; linarith
    have ha_ge : 1 ≤ a := by
      have hnorm_x : ‖(KQ⁻¹ • x).ofWithMetric‖ ^ 2 = ‖z‖ ^ 2 + (a * Real.sinh h) ^ 2 := by
        rw [hsnd, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, hz_orth, hz_orth', mul_zero, add_zero, zero_add,
          real_inner_self_eq_norm_sq, stdNormalDir_norm, one_pow, mul_one]; ring
      have htsq := hypTime_sq (KQ⁻¹ • x).ofWithMetric; rw [hfst, hnorm_x] at htsq
      have ha2 : a ^ 2 = 1 + ‖z‖ ^ 2 := by linear_combination htsq - a ^ 2 * hch_cs
      nlinarith [sq_nonneg ‖z‖, ha_pos]
    have hv_pos : 0 < ‖v‖ := by
      have := Real.one_lt_cosh.mpr hh.ne'
      nlinarith [norm_nonneg v, hv_norm_sq, show 1 < a * Real.cosh h by nlinarith]
    have hv_lt : ‖v‖ < a * Real.cosh h := by
      nlinarith [norm_nonneg v, hv_norm_sq, mul_pos ha_pos (Real.cosh_pos h)]
    let ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
      ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
    have hω_last : (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = a * Real.sinh h / ‖v‖ := by
      change ‖v‖⁻¹ * v (Fin.last k) = _; rw [hv_last, inv_mul_eq_div]
    have hω_mem : ω ∈ stdCapSet k h := by
      change Real.tanh h < (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
      rw [hω_last, Real.tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (Real.cosh_pos h) hv_pos]
      nlinarith [Real.sinh_pos_iff.mpr hh]
    have hsinh_artanh : Real.sinh (Real.artanh (Real.tanh h /
        (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k))) = ‖v‖ := by
      rw [hω_last, show Real.tanh h / (a * Real.sinh h / ‖v‖) = ‖v‖ / (a * Real.cosh h) by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.cosh_pos h).ne', (Real.sinh_pos_iff.mpr hh).ne', ha_pos.ne']]
      set t := Real.artanh (‖v‖ / (a * Real.cosh h))
      have htanh_t : Real.tanh t = ‖v‖ / (a * Real.cosh h) := Real.tanh_artanh
        ⟨by linarith [div_pos hv_pos (mul_pos ha_pos (Real.cosh_pos h))],
         (div_lt_one (mul_pos ha_pos (Real.cosh_pos h))).mpr hv_lt⟩
      have hrel : Real.sinh t * (a * Real.cosh h) = ‖v‖ * Real.cosh t :=
        (div_eq_div_iff (Real.cosh_pos t).ne' (mul_pos ha_pos (Real.cosh_pos h)).ne').mp
          (by rw [← Real.tanh_eq_sinh_div_cosh, htanh_t])
      have hct_eq : Real.cosh t = a * Real.cosh h := by
        have hsq := congrArg (· ^ 2) hrel
        nlinarith [Real.cosh_pos t, mul_pos ha_pos (Real.cosh_pos h),
          Real.cosh_sq_sub_sinh_sq t, hv_norm_sq]
      rw [hct_eq] at hrel; exact mul_right_cancel₀ (mul_pos ha_pos (Real.cosh_pos h)).ne' hrel
    refine ⟨ω, hω_mem, WithMetric.ofWithMetric_injective ?_⟩
    rw [stdCapHypMap, ofWithMetric_hypPolarOrigin, hsinh_artanh, coe_orthSphereAct,
      coe_stdCapSphereEmbed, map_smul, map_smul]
    change ‖v‖ • (‖v‖⁻¹ • U (stdCapEmbed m k hk v)) = x.ofWithMetric
    rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul, hv, ← LorentzGroup.ofOrthogonal_smul U]
    change (KQ • (KQ⁻¹ • x)).ofWithMetric = x.ofWithMetric; rw [smul_inv_smul]

private lemma stdCapHypMap_leftInv {m k : ℕ} (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ψ : HypSpace m → EuclideanSpace ℝ (Fin (k + 1)), Measurable ψ ∧
      ∀ ω ∈ stdCapSet k h,
        ψ (stdCapHypMap m k hk Q h ω) = (ω : EuclideanSpace ℝ (Fin (k + 1))) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  let L := U.toContinuousLinearMap.comp (stdCapEmbed m k hk).toContinuousLinearMap
  let ψVec : HypSpace m → EuclideanSpace ℝ (Fin (k + 1)) := fun x ↦ L.adjoint x.ofWithMetric
  have hm_vec : Measurable ψVec :=
    (L.adjoint.continuous.comp WithMetric.continuous_ofWithMetric).measurable
  refine ⟨fun x ↦ ‖ψVec x‖⁻¹ • ψVec x, hm_vec.norm.inv.smul hm_vec, fun ω hω ↦ ?_⟩
  have hadj_L : ∀ v, L.adjoint (L v) = v := fun v ↦ ext_inner_left ℝ fun w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪U (stdCapEmbed m k hk w), U (stdCapEmbed m k hk v)⟫_ℝ = ⟪w, v⟫_ℝ
    rw [U.inner_map_map, (stdCapEmbed m k hk).inner_map_map]
  have hsh_pos := Real.sinh_pos_iff.mpr (artanh_tanh_div_pos hh hω)
  have hvec : ψVec (stdCapHypMap m k hk Q h ω) = Real.sinh (Real.artanh (Real.tanh h /
      (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k))) •
      (ω : EuclideanSpace ℝ (Fin (k + 1))) := by
    dsimp only [ψVec, stdCapHypMap]
    rw [ofWithMetric_hypPolarOrigin, coe_orthSphereAct, coe_stdCapSphereEmbed, map_smul]
    exact congrArg (_ • ·) (hadj_L ω.1)
  dsimp only
  rw [hvec, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos hsh_pos,
    smul_smul, inv_mul_cancel₀ hsh_pos.ne', one_smul]

private lemma measurableEmbedding_stdCapHypMap {m k : ℕ} (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h) :
    MeasurableEmbedding (fun ω : stdCapSet k h ↦ stdCapHypMap m k hk Q h ω.1) := by
  let e : stdCapSet k h → HypSpace m := fun ω ↦ stdCapHypMap m k hk Q h ω.1
  obtain ⟨ψ, hψ_meas, hψ_inv⟩ := stdCapHypMap_leftInv hk Q hh
  refine ⟨fun ω₁ ω₂ heq ↦ Subtype.ext (Subtype.ext
      ((hψ_inv ω₁.1 ω₁.2).symm.trans ((congrArg ψ heq).trans (hψ_inv ω₂.1 ω₂.2)))),
    (measurable_stdCapHypMap hk Q h).comp measurable_subtype_coe, fun s hs ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → _) '' (Subtype.val '' s)
  have hs_amb : MeasurableSet S :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr
      ((MeasurableEmbedding.subtype_coe (measurableSet_stdCapSet' k h)).measurableSet_image.mpr hs)
  have himg : e '' s = xiKSet (orthActXiK Q (stdXiKAt m k hk h)) ∩ ψ ⁻¹' S := by
    ext x; constructor
    · rintro ⟨ω, hω, rfl⟩
      refine ⟨by rw [← image_stdCapHypMap hk Q hh]; exact ⟨ω.1, ω.2, rfl⟩, ?_⟩
      simp only [mem_preimage, e, hψ_inv ω.1 ω.2]; exact ⟨ω.1, ⟨ω, hω, rfl⟩, rfl⟩
    · rintro ⟨hx_xi, hx_pre⟩
      rw [← image_stdCapHypMap hk Q hh] at hx_xi; obtain ⟨ω, hω, rfl⟩ := hx_xi
      rw [mem_preimage, hψ_inv ω hω] at hx_pre; obtain ⟨ω₁, ⟨ω', hω', hω'_eq⟩, hcoe⟩ := hx_pre
      exact ⟨ω', hω', by dsimp only [e]; rw [show ω'.1 = ω from Subtype.ext (by rw [hω'_eq, hcoe])]⟩
  rw [himg]; exact (isClosed_xiKSet _).measurableSet.inter (hψ_meas hs_amb)

private lemma stdCap_map_comap {k : ℕ} (h : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.comap
        (Subtype.val : stdCapSet k h → _)).map Subtype.val =
      ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere).restrict (stdCapSet k h) :=
  ((MeasurableEmbedding.subtype_coe (measurableSet_stdCapSet' k h)).map_comap _).trans (by simp)

private lemma measurable_stdCapKernel_sub {k : ℕ} (h : ℝ) :
    Measurable (fun ω : stdCapSet k h ↦ ENNReal.ofReal (stdCapKernel k (k : ℝ) h ω.1)) :=
  ((measurable_stdCapKernel' (k : ℝ) h).comp measurable_subtype_coe).ennreal_ofReal

private lemma ae_lt_top_stdCapKernel_sub {k : ℕ} (h : ℝ) :
    ∀ᵐ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.comap
      (Subtype.val : stdCapSet k h → _)), ENNReal.ofReal (stdCapKernel k (k : ℝ) h ω.1) < ⊤ :=
  Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

private lemma map_stdCapHypMap_eq_xiKSubmanifoldMeasure {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h) :
    Measure.map (fun ω : stdCapSet k h ↦ stdCapHypMap m k hk Q h ω.1)
      (((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.comap
          (Subtype.val : stdCapSet k h → _)).withDensity
        (fun ω ↦ ENNReal.ofReal (stdCapKernel k (k : ℝ) h ω.1))) =
      xiKSubmanifoldMeasure hk1 (orthActXiK Q (stdXiKAt m k hk h)) := by
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere
  have he_meas : Measurable (fun ω : stdCapSet k h ↦ stdCapHypMap m k hk Q h ω.1) :=
    (measurable_stdCapHypMap hk Q h).comp measurable_subtype_coe
  have hcoe_emb : MeasurableEmbedding (Subtype.val : stdCapSet k h →
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    MeasurableEmbedding.subtype_coe (measurableSet_stdCapSet' k h)
  ext s hs
  have hs_ind := eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap hk1 hk (k : ℝ)
    (measurable_one.indicator hs) Q hh
  rw [eWeightedKPlaneTransform_natCast_self, lintegral_indicator_one hs] at hs_ind
  rw [Measure.map_apply he_meas hs, ← lintegral_indicator_one (he_meas hs),
    lintegral_withDensity_eq_lintegral_mul₀' (measurable_stdCapKernel_sub h).aemeasurable
      (measurable_one.indicator (he_meas hs)).aemeasurable, hs_ind]
  let g : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ≥0∞ := fun ω' ↦
    ENNReal.ofReal (stdCapKernel k (k : ℝ) h ω') *
      (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (stdCapHypMap m k hk Q h ω')
  change ∫⁻ ω : stdCapSet k h, g ω.1 ∂(σ.comap Subtype.val) =
    ∫⁻ ω in stdCapSet k h, (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (stdCapHypMap m k hk Q h ω) *
        ENNReal.ofReal (stdCapKernel k (k : ℝ) h ω) ∂σ
  rw [← hcoe_emb.lintegral_map g, stdCap_map_comap h]
  exact setLIntegral_congr_fun (measurableSet_stdCapSet' k h) fun ω _ ↦ mul_comm _ _

/-- Characterization of pointwise `xiKSubmanifoldMeasure`-integrability along
`orthActXiK Q (stdXiKAt m k hk h)` via the `(k + 1)`-spherical cap integral. -/
theorem isWeightedKPlaneIntegrableAt_orthAct_stdXiKAt_iff_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ) (f : HypSpace m → E)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h) :
    IsWeightedKPlaneIntegrableAt hk1 α f (orthActXiK Q (stdXiKAt m k hk h)) ↔
      IntegrableOn
        (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
          ((((Real.tanh h)⁻¹ ^ 2 *
              ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2 - 1) ^
            (-((α + 1) / 2)) *
            (1 - ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2) ^
              ((α - (k : ℝ)) / 2)) / Real.sinh h) •
            f (hypPolarOrigin
              (Real.artanh (Real.tanh h /
                (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)))
              (orthSphereAct Q (stdCapSphereEmbed m k hk ω))))
        {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
          Real.tanh h < (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)}
        (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere := by
  rw [isWeightedKPlaneIntegrableAt_def, ← map_stdCapHypMap_eq_xiKSubmanifoldMeasure hk1 hk Q hh,
    (measurableEmbedding_stdCapHypMap hk Q hh).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' (measurable_stdCapKernel_sub h)
      (ae_lt_top_stdCapKernel_sub h)]
  change _ ↔ IntegrableOn (fun ω ↦ stdCapKernel k α h ω • f (stdCapHypMap m k hk Q h ω))
    (stdCapSet k h) (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere
  rw [IntegrableOn, ← stdCap_map_comap h,
    (MeasurableEmbedding.subtype_coe (measurableSet_stdCapSet' k h)).integrable_map_iff]
  refine integrable_congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (stdCapKernel_natCast_pos hh ω.2).le, smul_smul,
    mul_comm (stdCapKernel k (k : ℝ) h ω.1), sinh_hypDist_stdCapHypMap_rpow_mul hk Q α hh ω.2]

/-- Bochner spherical-cap representation on `Q • stdXiKAt`: for any function `f : HypSpace m → E`
into a real normed space `E`, `1 ≤ k ≤ m`, `Q ∈ O(m + 1)`, and `h > 0`,
`R_α f(Q • stdXiKAt h)` equals the integral over the spherical cap `{ω ∈ S^k | tanh h < ω_k}`
against `(volume : Measure ℝ^{k+1}).toSphere`. -/
theorem weightedKPlaneTransform_orthAct_stdXiKAt_eq_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ) (f : HypSpace m → E)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h) :
    weightedKPlaneTransform hk1 α f (orthActXiK Q (stdXiKAt m k hk h)) =
      ∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
          Real.tanh h < (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)},
        ((((Real.tanh h)⁻¹ ^ 2 *
            ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2 - 1) ^
          (-((α + 1) / 2)) *
          (1 - ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2) ^
            ((α - (k : ℝ)) / 2)) / Real.sinh h) •
          f (hypPolarOrigin
            (Real.artanh (Real.tanh h /
              (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)))
            (orthSphereAct Q (stdCapSphereEmbed m k hk ω)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere := by
  rw [weightedKPlaneTransform_def, ← map_stdCapHypMap_eq_xiKSubmanifoldMeasure hk1 hk Q hh,
    (measurableEmbedding_stdCapHypMap hk Q hh).integral_map,
    integral_withDensity_eq_integral_toReal_smul (measurable_stdCapKernel_sub h)
      (ae_lt_top_stdCapKernel_sub h)]
  symm
  change ∫ ω in stdCapSet k h, stdCapKernel k α h ω • f (stdCapHypMap m k hk Q h ω)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere = _
  rw [← stdCap_map_comap h,
    (MeasurableEmbedding.subtype_coe (measurableSet_stdCapSet' k h)).integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stdCapKernel_natCast_pos hh ω.2).le, smul_smul,
    mul_comm (stdCapKernel k (k : ℝ) h ω.1), sinh_hypDist_stdCapHypMap_rpow_mul hk Q α hh ω.2]

/-! ### 2. Coordinate-Free Subspace Cap Representation (Theorem 7.2, Eq. `(7.3)`) -/

/-- The `(k + 1)`-dimensional linear subspace `ξ ⊕ u = xiKSlice ξ ⊔ (ℝ ∙ originFoot ξ)` of
`ℝ^{m+1}` spanned by the horizontal slice of `ξ` and its normal foot vector when
`hypOrigin m ∉ xiKSet ξ`. -/
def xiKCapSubspace {m k : ℕ} (ξ : XiK m k) : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
  xiKSlice ξ ⊔ (ℝ ∙ (originFoot ξ).ofWithMetric)

theorem xiKCapSubspace_def {m k : ℕ} (ξ : XiK m k) :
    xiKCapSubspace ξ = xiKSlice ξ ⊔ (ℝ ∙ (originFoot ξ).ofWithMetric) := by rfl

theorem xiKSlice_le_xiKCapSubspace {m k : ℕ} (ξ : XiK m k) :
    xiKSlice ξ ≤ xiKCapSubspace ξ := le_sup_left

theorem originFoot_ofWithMetric_mem_xiKCapSubspace {m k : ℕ} (ξ : XiK m k) :
    (originFoot ξ).ofWithMetric ∈ xiKCapSubspace ξ :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

private lemma xiKNormalVec_eq_zero_of_originFoot {m k : ℕ} (ξ : XiK m k)
    (hy : (originFoot ξ).ofWithMetric = 0) : xiKNormalVec ξ = 0 := by
  rw [← norm_eq_zero, norm_xiKNormalVec, distOriginXiK_def, hypDist_hypOrigin, hy, norm_zero,
    Real.arsinh_zero]

private lemma xiKNormalVec_eq_smul_originFoot {m k : ℕ} (ξ : XiK m k)
    (hy : (originFoot ξ).ofWithMetric ≠ 0) :
    xiKNormalVec ξ =
      (distOriginXiK ξ / ‖(originFoot ξ).ofWithMetric‖) • (originFoot ξ).ofWithMetric := by
  set y := (originFoot ξ).ofWithMetric
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hd : 0 < distOriginXiK ξ := by
    rw [distOriginXiK_def, hypDist_hypOrigin]; exact Real.arsinh_pos_iff.mpr hy_pos
  have hu_ne : xiKNormalVec ξ ≠ 0 := by rw [← norm_ne_zero_iff, norm_xiKNormalVec]; exact hd.ne'
  have hsinh := sinh_smul_xiKNormalVec ξ
  rw [ite_eq_right hu_ne, show Real.sinh ‖xiKNormalVec ξ‖ = ‖y‖ by
    rw [norm_xiKNormalVec, distOriginXiK_def, hypDist_hypOrigin, Real.sinh_arsinh]] at hsinh
  have key := congrArg (fun v ↦ (distOriginXiK ξ / ‖y‖) • v) hsinh.symm
  have hc : distOriginXiK ξ / ‖y‖ * (‖y‖ / ‖xiKNormalVec ξ‖) = 1 := by
    rw [norm_xiKNormalVec]; field_simp [hy_pos.ne', hd.ne']
  rw [smul_smul, hc, one_smul] at key; exact key.symm

theorem xiKNormalVec_mem_xiKCapSubspace {m k : ℕ} (ξ : XiK m k) :
    xiKNormalVec ξ ∈ xiKCapSubspace ξ := by
  by_cases hy : (originFoot ξ).ofWithMetric = 0
  · rw [xiKNormalVec_eq_zero_of_originFoot ξ hy]; exact Submodule.zero_mem _
  · rw [xiKNormalVec_eq_smul_originFoot ξ hy]
    exact (xiKCapSubspace ξ).smul_mem _ (originFoot_ofWithMetric_mem_xiKCapSubspace ξ)

theorem xiKCapSubspace_eq_sup_xiKNormalVec {m k : ℕ} (ξ : XiK m k) :
    xiKCapSubspace ξ = xiKSlice ξ ⊔ (ℝ ∙ xiKNormalVec ξ) := by
  rw [xiKCapSubspace_def]; congr 1
  by_cases hy : (originFoot ξ).ofWithMetric = 0
  · rw [hy, xiKNormalVec_eq_zero_of_originFoot ξ hy]
  · have hy_pos := norm_pos_iff.mpr hy
    have hd : 0 < distOriginXiK ξ := by
      rw [distOriginXiK_def, hypDist_hypOrigin]; exact Real.arsinh_pos_iff.mpr hy_pos
    rw [xiKNormalVec_eq_smul_originFoot ξ hy,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (div_pos hd hy_pos).ne')]

theorem distOriginXiK_pos_iff_notMem {m k : ℕ} {ξ : XiK m k} :
    0 < distOriginXiK ξ ↔ hypOrigin m ∉ xiKSet ξ := by
  rw [← distOriginXiK_eq_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (distOriginXiK_nonneg ξ) (Ne.symm h)⟩

theorem normalize_xiKNormalVec_eq_originFoot {m k : ℕ} {ξ : XiK m k}
    (h0 : hypOrigin m ∉ xiKSet ξ) :
    ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ =
      ‖(originFoot ξ).ofWithMetric‖⁻¹ • (originFoot ξ).ofWithMetric := by
  have hd := distOriginXiK_pos_iff_notMem.mpr h0
  have hy_pos : 0 < ‖(originFoot ξ).ofWithMetric‖ := by
    rw [show ‖(originFoot ξ).ofWithMetric‖ = Real.sinh (distOriginXiK ξ) by
      rw [distOriginXiK_def, hypDist_hypOrigin, Real.sinh_arsinh]]; exact Real.sinh_pos_iff.mpr hd
  rw [norm_xiKNormalVec, xiKNormalVec_eq_smul_originFoot ξ (norm_ne_zero_iff.mp hy_pos.ne'),
    smul_smul, show (distOriginXiK ξ)⁻¹ * (distOriginXiK ξ / ‖(originFoot ξ).ofWithMetric‖) =
      ‖(originFoot ξ).ofWithMetric‖⁻¹ by field_simp [hy_pos.ne', hd.ne']]

theorem finrank_xiKCapSubspace {m k : ℕ} {ξ : XiK m k} (h0 : hypOrigin m ∉ xiKSet ξ) :
    Module.finrank ℝ (xiKCapSubspace ξ) = k + 1 := by
  have hy_ne : (originFoot ξ).ofWithMetric ≠ 0 := fun h0' ↦
    (distOriginXiK_pos_iff_notMem.mpr h0).ne' <| by
      rw [distOriginXiK_def, hypDist_hypOrigin, h0', norm_zero, Real.arsinh_zero]
  have hdisj : Disjoint (xiKSlice ξ) (ℝ ∙ (originFoot ξ).ofWithMetric) :=
    Submodule.disjoint_def.mpr fun _ hw1 hw2 ↦ by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw2
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
        ((xiKSlice ξ)ᗮ.smul_mem r (originFoot_ofWithMetric_mem_slice_orth ξ)) _ hw1)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (xiKSlice ξ) (ℝ ∙ (originFoot ξ).ofWithMetric)
  rwa [hdisj.eq_bot, finrank_bot, add_zero, finrank_xiKSlice ξ,
    finrank_span_singleton hy_ne] at hsup

/-- Canonical sphere inclusion `S^k_{ξ ⊕ u} ↪ S^m` sending a unit vector in `xiKCapSubspace ξ`
to the ambient unit sphere `sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`. -/
def xiKCapSphereEmbed {m k : ℕ} (ξ : XiK m k)
    (ω : sphere (0 : xiKCapSubspace ξ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨((ω : xiKCapSubspace ξ) : EuclideanSpace ℝ (Fin (m + 1))), by
    rw [mem_sphere_zero_iff_norm]; exact mem_sphere_zero_iff_norm.mp ω.2⟩

@[simp]
theorem coe_xiKCapSphereEmbed {m k : ℕ} (ξ : XiK m k)
    (ω : sphere (0 : xiKCapSubspace ξ) 1) :
    (xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))) = (ω : xiKCapSubspace ξ) := by rfl

@[continuity, fun_prop]
theorem continuous_xiKCapSphereEmbed {m k : ℕ} (ξ : XiK m k) :
    Continuous (xiKCapSphereEmbed ξ) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[fun_prop]
theorem measurable_xiKCapSphereEmbed {m k : ℕ} (ξ : XiK m k) :
    Measurable (xiKCapSphereEmbed ξ) :=
  (continuous_xiKCapSphereEmbed ξ).measurable

theorem injective_xiKCapSphereEmbed {m k : ℕ} (ξ : XiK m k) :
    Function.Injective (xiKCapSphereEmbed ξ) := fun _ _ h ↦
  Subtype.ext (Subtype.ext (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
    (x : EuclideanSpace ℝ (Fin (m + 1)))) h))

private lemma exists_piecewiseONB {m k : ℕ} (hk : k ≤ m)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1)))) (hV : Module.finrank ℝ V = k)
    (u : EuclideanSpace ℝ (Fin (m + 1))) (hu_norm : ‖u‖ = 1) (hu_orth : u ∈ Vᗮ) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      (∀ i : Fin (m + 1), i.1 < k → b i ∈ V) ∧
      (∀ i : Fin (m + 1), i.1 = k → b i = u) ∧
      (∀ i : Fin (m + 1), ¬ i.1 < k → b i ∈ Vᗮ) := by
  let W := V ⊔ (ℝ ∙ u)
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hdisj : Disjoint V (ℝ ∙ u) := Submodule.disjoint_def.mpr fun _ hw1 hw2 ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw2
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' V _).mp (Vᗮ.smul_mem r hu_orth) _ hw1)
  have hdim_W : Module.finrank ℝ W = k + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ u)
    rwa [hdisj.eq_bot, finrank_bot, add_zero, hV, finrank_span_singleton hne] at h
  have hdim_O : Module.finrank ℝ Wᗮ = m - k := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, hdim_W] at h; omega
  let bV := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let bO := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hdim_O)
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i ↦
    if h1 : i.1 < k then (bV ⟨i.1, h1⟩ : EuclideanSpace ℝ (Fin (m + 1)))
    else if _ : i.1 = k then u
    else (bO ⟨i.1 - (k + 1), by omega⟩ : EuclideanSpace ℝ (Fin (m + 1)))
  have hv_V : ∀ (i : Fin (m + 1)) (hi : i.1 < k), v i = bV ⟨i.1, hi⟩ :=
    fun i hi ↦ by dsimp only [v]; rw [dite_eq_left hi]
  have hv_u : ∀ (i : Fin (m + 1)), i.1 = k → v i = u :=
    fun i hi ↦ by dsimp only [v]; rw [dite_eq_right (by omega), dite_eq_left hi]
  have hv_O : ∀ (i : Fin (m + 1)) (hi : k < i.1),
      v i = bO ⟨i.1 - (k + 1), by have := i.2; omega⟩ :=
    fun i hi ↦ by dsimp only [v]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hv_ortho : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      rcases lt_trichotomy i.1 k with hi1 | hi2 | hi3
      · rw [hv_V i hi1]; change ‖bV ⟨i.1, hi1⟩‖ ^ 2 = 1
        rw [bV.orthonormal.1 ⟨i.1, hi1⟩, one_pow]
      · rw [hv_u i hi2, hu_norm, one_pow]
      · rw [hv_O i hi3]; change ‖bO ⟨i.1 - (k + 1), _⟩‖ ^ 2 = 1; rw [bO.orthonormal.1 _, one_pow]
    · rw [ite_eq_right hij]
      have hne_val := Fin.val_ne_of_ne hij
      wlog hlt : i.1 < j.1 generalizing i j
      · rw [real_inner_comm]; exact this j i (Ne.symm hij) hne_val.symm (by omega)
      rcases lt_trichotomy j.1 k with hj1 | hj2 | hj3
      · have hi1 := lt_trans hlt hj1
        rw [hv_V i hi1, hv_V j hj1]; exact bV.orthonormal.2 (Fin.ne_of_val_ne (by omega))
      · have hi1 : i.1 < k := by omega
        rw [hv_u j hj2, real_inner_comm, hv_V i hi1]
        exact (Submodule.mem_orthogonal' V u).mp hu_orth _ (bV ⟨i.1, hi1⟩).2
      · have hjO : v j ∈ Wᗮ := by rw [hv_O j hj3]; exact (bO ⟨j.1 - (k + 1), _⟩).2
        rcases lt_trichotomy i.1 k with hi1 | hi2 | hi3
        · exact (Submodule.mem_orthogonal W _).mp hjO _
            (Submodule.mem_sup_left (hv_V i hi1 ▸ (bV ⟨i.1, hi1⟩).2))
        · rw [hv_u i hi2]
          exact (Submodule.mem_orthogonal W _).mp hjO _
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
        · rw [hv_O i hi3, hv_O j hj3]
          exact bO.orthonormal.2
            (Fin.ne_of_val_ne (show i.1 - (k + 1) ≠ j.1 - (k + 1) by omega))
  let b := (basisOfOrthonormalOfCardEqFinrank hv_ortho (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv_ortho)
  have hb_eq : ∀ i, b i = v i := fun i ↦ by
    change ((basisOfOrthonormalOfCardEqFinrank hv_ortho (by simp)).toOrthonormalBasis _ : _) i = v i
    rw [_root_.Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  refine ⟨b, fun i hi ↦ by rw [hb_eq, hv_V i hi]; exact (bV ⟨i.1, hi⟩).2,
    fun i hi ↦ by rw [hb_eq, hv_u i hi], fun i hi ↦ ?_⟩
  rw [hb_eq]
  by_cases hik : i.1 = k
  · rw [hv_u i hik]; exact hu_orth
  · refine Submodule.orthogonal_le (le_sup_left : V ≤ W) ?_
    rw [hv_O i (by omega)]; exact (bO ⟨i.1 - (k + 1), by have := i.2; omega⟩).2

/-- For any `k`-plane `ξ : XiK m k` (`k ≤ m`) not passing through `hypOrigin m`, there exist
`Q ∈ O(m + 1)` and a linear isometric equivalence `L : ℝ^{k+1} ≃ₗᵢ[ℝ] xiKCapSubspace ξ`
aligning `orthActXiK Q (stdXiKAt m k hk (distOriginXiK ξ))` with `ξ` and `stdCapEmbed m k hk` with
`xiKCapSubspace ξ` while sending `e_k` to `‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ`. -/
theorem exists_orthActXiK_stdXiKAt_eq_and_capIso {m k : ℕ} (hk : k ≤ m) {ξ : XiK m k}
    (h0 : hypOrigin m ∉ xiKSet ξ) :
    ∃ (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
      (L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] xiKCapSubspace ξ),
      orthActXiK Q (stdXiKAt m k hk (distOriginXiK ξ)) = ξ ∧
      (∀ v : EuclideanSpace ℝ (Fin (k + 1)),
        ((L v : xiKCapSubspace ξ) : EuclideanSpace ℝ (Fin (m + 1))) =
          MeasureTheory.orthToLinearIsometryEquiv Q (stdCapEmbed m k hk v)) ∧
      ((L (EuclideanSpace.single (Fin.last k) (1 : ℝ)) : xiKCapSubspace ξ) :
        EuclideanSpace ℝ (Fin (m + 1))) =
        ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ := by
  set y := (originFoot ξ).ofWithMetric
  have hd := distOriginXiK_pos_iff_notMem.mpr h0
  have hy_norm : ‖y‖ = Real.sinh (distOriginXiK ξ) := by
    rw [distOriginXiK_def, hypDist_hypOrigin, Real.sinh_arsinh]
  have hy_pos : 0 < ‖y‖ := hy_norm ▸ Real.sinh_pos_iff.mpr hd
  let u : EuclideanSpace ℝ (Fin (m + 1)) := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
  obtain ⟨b₁, _, hb₁u, hb₁orth⟩ := exists_piecewiseONB hk (stdSubspace m k hk)
    (MeasureTheory.finrank_stdCoordSubspace (m + 1) k (Nat.le_succ_of_le hk))
    (stdNormalDir m k hk) (stdNormalDir_norm m k hk) (stdNormalDir_mem_orth m k hk)
  obtain ⟨b₂, hb₂V, hb₂u, _⟩ := exists_piecewiseONB hk (xiKSlice ξ) (finrank_xiKSlice ξ) u hu_norm
    ((xiKSlice ξ)ᗮ.smul_mem _ (originFoot_ofWithMetric_mem_slice_orth ξ))
  let U := b₁.repr.trans b₂.repr.symm
  have hUb₁ : ∀ i, U (b₁ i) = b₂ i := fun i ↦ by
    dsimp only [U, LinearIsometryEquiv.trans_apply]; rw [b₁.repr_self, b₂.repr_symm_single]
  have hU_normal : U (stdNormalDir m k hk) = u := by
    rw [← hb₁u ⟨k, Nat.lt_succ_of_le hk⟩ rfl, hUb₁]; exact hb₂u ⟨k, Nat.lt_succ_of_le hk⟩ rfl
  have hle : (stdSubspace m k hk).map U.toLinearMap ≤ xiKSlice ξ := by
    rintro _ ⟨w, hw, rfl⟩
    have hUw : U w = ∑ i : Fin (m + 1), ⟪b₁ i, w⟫_ℝ • b₂ i := by
      conv_lhs => rw [← b₁.sum_repr' w]; simp [map_sum, map_smul, hUb₁]
    change U w ∈ xiKSlice ξ; rw [hUw]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.1 < k
    · exact (xiKSlice ξ).smul_mem _ (hb₂V i hi)
    · rw [(Submodule.mem_orthogonal' (stdSubspace m k hk) _).mp (hb₁orth i hi) w hw, zero_smul]
      exact (xiKSlice ξ).zero_mem
  have hslice_eq : (stdSubspace m k hk).map U.toLinearMap = xiKSlice ξ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← (Submodule.equivMapOfInjective U.toLinearMap U.injective (stdSubspace m k hk)).finrank_eq,
      MeasureTheory.finrank_stdCoordSubspace, finrank_xiKSlice]
  obtain ⟨Q, hQ⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective (m + 1) U
  have hxi_eq : orthActXiK Q (stdXiKAt m k hk (distOriginXiK ξ)) = ξ := by
    refine eq_of_xiKSlice_eq_of_originFoot_eq
      (by rw [xiKSlice_orthActXiK, xiKSlice_stdXiKAt, hQ]; exact hslice_eq)
      (WithMetric.ofWithMetric_injective ?_)
    rw [originFoot_orthActXiK, LorentzGroup.ofOrthogonal_smul, hQ,
      originFoot_stdXiKAt_ofWithMetric, map_smul, hU_normal]
    dsimp only [u]; rw [← hy_norm, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hmem_cap : ∀ v, U (stdCapEmbed m k hk v) ∈ xiKCapSubspace ξ := fun v ↦ by
    obtain ⟨z, hz, w, hw, hsum⟩ := Submodule.mem_sup.mp (stdCapEmbed_mem_sup m k hk v)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [← hsum, map_add, map_smul, hU_normal]
    exact (xiKCapSubspace ξ).add_mem (xiKSlice_le_xiKCapSubspace ξ (hslice_eq ▸ ⟨z, hz, rfl⟩))
      ((xiKCapSubspace ξ).smul_mem r
        ((xiKCapSubspace ξ).smul_mem _ (originFoot_ofWithMetric_mem_xiKCapSubspace ξ)))
  let Tlin : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] xiKCapSubspace ξ :=
    { toFun := fun v ↦ ⟨U (stdCapEmbed m k hk v), hmem_cap v⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
  have hT_inj : Function.Injective Tlin := fun _ _ hxy ↦
    (stdCapEmbed m k hk).injective (U.injective (congrArg Subtype.val hxy))
  have hT_range : LinearMap.range Tlin = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [LinearMap.finrank_range_of_inj hT_inj, finrank_euclideanSpace_fin,
      finrank_xiKCapSubspace h0]
  let L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] xiKCapSubspace ξ :=
    { toLinearEquiv := LinearEquiv.ofBijective Tlin ⟨hT_inj, LinearMap.range_eq_top.mp hT_range⟩
      norm_map' := fun v ↦ by
        change ‖U (stdCapEmbed m k hk v)‖ = ‖v‖; rw [U.norm_map, (stdCapEmbed m k hk).norm_map] }
  refine ⟨Q, L, hxi_eq, fun v ↦ by change U (stdCapEmbed m k hk v) = _; rw [hQ], ?_⟩
  change U (stdCapEmbed m k hk (EuclideanSpace.single (Fin.last k) (1 : ℝ))) = _
  rw [stdCapEmbed_single_last, hU_normal]
  exact (normalize_xiKNormalVec_eq_originFoot h0).symm

private def sphereHomeomorphOfEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] (L : E₁ ≃ₗᵢ[ℝ] E₂) :
    sphere (0 : E₁) 1 ≃ₜ sphere (0 : E₂) 1 where
  toFun ω := ⟨L ω, by
    rw [mem_sphere_zero_iff_norm, L.norm_map]; exact mem_sphere_zero_iff_norm.mp ω.2⟩
  invFun ω' := ⟨L.symm ω', by
    rw [mem_sphere_zero_iff_norm, L.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp ω'.2⟩
  left_inv ω := Subtype.ext (L.symm_apply_apply ω.1)
  right_inv ω' := Subtype.ext (L.apply_symm_apply ω'.1)
  continuous_toFun := continuous_induced_rng.mpr (L.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (L.symm.continuous.comp continuous_subtype_val)

private lemma subspaceCap_align {m k : ℕ} (hk : k ≤ m) {ξ : XiK m k}
    (h0 : hypOrigin m ∉ xiKSet ξ) :
    ∃ (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
      (gSph : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ sphere (0 : xiKCapSubspace ξ) 1),
      orthActXiK Q (stdXiKAt m k hk (distOriginXiK ξ)) = ξ ∧
      ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere).map gSph =
        (volume : Measure (xiKCapSubspace ξ)).toSphere ∧
      (∀ ω, xiKCapSphereEmbed ξ (gSph ω) = orthSphereAct Q (stdCapSphereEmbed m k hk ω)) ∧
      (∀ ω, ⟪(xiKCapSphereEmbed ξ (gSph ω) : EuclideanSpace ℝ (Fin (m + 1))),
          ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ =
        (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ∧
      gSph ⁻¹' {ω : sphere (0 : xiKCapSubspace ξ) 1 | Real.tanh (distOriginXiK ξ) <
          ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
            ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ} = stdCapSet k (distOriginXiK ξ) := by
  obtain ⟨Q, L, hxi, hL_coe, hL_last⟩ := exists_orthActXiK_stdXiKAt_eq_and_capIso hk h0
  let gSph := sphereHomeomorphOfEquiv L
  have hinner : ∀ ω, ⟪(xiKCapSphereEmbed ξ (gSph ω) : EuclideanSpace ℝ (Fin (m + 1))),
      ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ =
      (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := fun ω ↦ by
    change ⟪((L ω.1 : xiKCapSubspace ξ) : EuclideanSpace ℝ (Fin (m + 1))),
        ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ = _; rw [← hL_last]
    change ⟪L ω.1, L (EuclideanSpace.single (Fin.last k) (1 : ℝ))⟫_ℝ = _
    rw [L.inner_map_map, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  refine ⟨Q, gSph, hxi, ?_, fun ω ↦ Subtype.ext (by
      rw [coe_xiKCapSphereEmbed, coe_orthSphereAct, coe_stdCapSphereEmbed]; exact hL_coe ω.1),
      hinner, by ext ω; simp only [mem_preimage, mem_ofPred_eq, hinner]; rfl⟩
  change ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere).map
      (Subtype.map L fun x hx ↦ by simpa using hx) = _
  rw [L.map_toSphere, L.measurePreserving.map_eq]

/-- Coordinate-free extended spherical-cap representation of `R_α`: for `ξ ∈ Ξ_k(ℍ^{m+1})` not
passing through `hypOrigin m`, `eWeightedKPlaneTransform hk1 α F ξ` equals the integral over the
`(k + 1)`-subspace spherical cap `{ω ∈ S^k_{ξ ⊕ u} | tanh d(0, ξ) < ⟪ω, u / ‖u‖⟫}` against
`(volume : Measure (xiKCapSubspace ξ)).toSphere`. -/
theorem eWeightedKPlaneTransform_eq_subspace_cap {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) {ξ : XiK m k}
    (h0 : hypOrigin m ∉ xiKSet ξ) :
    eWeightedKPlaneTransform hk1 α F ξ =
      ∫⁻ ω in {ω : sphere (0 : xiKCapSubspace ξ) 1 |
          Real.tanh (distOriginXiK ξ) <
            ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
              ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ},
        F (hypPolarOrigin
            (Real.artanh (Real.tanh (distOriginXiK ξ) /
              ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
                ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ))
            (xiKCapSphereEmbed ξ ω)) *
          ENNReal.ofReal
            ((((Real.tanh (distOriginXiK ξ))⁻¹ ^ 2 *
                ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
                  ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ ^ 2 - 1) ^
              (-((α + 1) / 2)) *
              (1 - ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
                ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ ^ 2) ^
                ((α - (k : ℝ)) / 2)) / Real.sinh (distOriginXiK ξ))
        ∂(volume : Measure (xiKCapSubspace ξ)).toSphere := by
  obtain ⟨Q, gSph, hxi, hmap, hpt_eq, hinner_eq, hpre⟩ := subspaceCap_align hk h0
  conv_lhs => rw [← hxi, eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap hk1 hk α hF Q
    (distOriginXiK_pos_iff_notMem.mpr h0)]
  conv_rhs => rw [← hmap, gSph.measurableEmbedding.restrict_map, hpre]
  rw [gSph.measurableEmbedding.lintegral_map]
  exact setLIntegral_congr_fun (measurableSet_stdCapSet' k _) fun ω _ ↦ by
    dsimp only; rw [hinner_eq ω, hpt_eq ω]

/-- Coordinate-free characterization of `IsWeightedKPlaneIntegrableAt` along any off-origin
`k`-plane `ξ` via the subspace spherical cap `{ω ∈ S^k_{ξ ⊕ u} | tanh d(0, ξ) < ⟪ω, u / ‖u‖⟫}`. -/
theorem isWeightedKPlaneIntegrableAt_iff_subspace_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ) (f : HypSpace m → E)
    {ξ : XiK m k} (h0 : hypOrigin m ∉ xiKSet ξ) :
    IsWeightedKPlaneIntegrableAt hk1 α f ξ ↔
      IntegrableOn
        (fun ω : sphere (0 : xiKCapSubspace ξ) 1 ↦
          ((((Real.tanh (distOriginXiK ξ))⁻¹ ^ 2 *
              ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
                ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ ^ 2 - 1) ^
            (-((α + 1) / 2)) *
            (1 - ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
              ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ ^ 2) ^
              ((α - (k : ℝ)) / 2)) / Real.sinh (distOriginXiK ξ)) •
            f (hypPolarOrigin
              (Real.artanh (Real.tanh (distOriginXiK ξ) /
                ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
                  ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ))
              (xiKCapSphereEmbed ξ ω)))
        {ω : sphere (0 : xiKCapSubspace ξ) 1 |
          Real.tanh (distOriginXiK ξ) <
            ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
              ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ}
        (volume : Measure (xiKCapSubspace ξ)).toSphere := by
  obtain ⟨Q, gSph, hxi, hmap, hpt_eq, hinner_eq, hpre⟩ := subspaceCap_align hk h0
  conv_lhs => rw [← hxi, isWeightedKPlaneIntegrableAt_orthAct_stdXiKAt_iff_cap hk1 hk α f Q
    (distOriginXiK_pos_iff_notMem.mpr h0)]
  dsimp only [IntegrableOn]; conv_rhs => rw [← hmap, gSph.measurableEmbedding.restrict_map, hpre]
  rw [gSph.measurableEmbedding.integrable_map_iff]
  exact integrable_congr (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [Function.comp_apply]; rw [hinner_eq ω, hpt_eq ω])

/-- Coordinate-free Bochner spherical-cap representation of `R_α`: for any function
`f : HypSpace m → E` into a real normed space `E` and any off-origin `k`-plane `ξ : XiK m k`
(`1 ≤ k ≤ m`), `R_α f(ξ)` equals the subspace spherical-cap Bochner integral over `S^k_{ξ ⊕ u}`
against `(volume : Measure (xiKCapSubspace ξ)).toSphere`. -/
theorem weightedKPlaneTransform_eq_subspace_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ) (f : HypSpace m → E)
    {ξ : XiK m k} (h0 : hypOrigin m ∉ xiKSet ξ) :
    weightedKPlaneTransform hk1 α f ξ =
      ∫ ω in {ω : sphere (0 : xiKCapSubspace ξ) 1 |
          Real.tanh (distOriginXiK ξ) <
            ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
              ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ},
        ((((Real.tanh (distOriginXiK ξ))⁻¹ ^ 2 *
            ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
              ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ ^ 2 - 1) ^
          (-((α + 1) / 2)) *
          (1 - ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
            ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ ^ 2) ^
            ((α - (k : ℝ)) / 2)) / Real.sinh (distOriginXiK ξ)) •
          f (hypPolarOrigin
            (Real.artanh (Real.tanh (distOriginXiK ξ) /
              ⟪(xiKCapSphereEmbed ξ ω : EuclideanSpace ℝ (Fin (m + 1))),
                ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ))
            (xiKCapSphereEmbed ξ ω))
        ∂(volume : Measure (xiKCapSubspace ξ)).toSphere := by
  obtain ⟨Q, gSph, hxi, hmap, hpt_eq, hinner_eq, hpre⟩ := subspaceCap_align hk h0
  conv_lhs => rw [← hxi, weightedKPlaneTransform_orthAct_stdXiKAt_eq_cap hk1 hk α f Q
    (distOriginXiK_pos_iff_notMem.mpr h0)]
  conv_rhs => rw [← hmap, gSph.measurableEmbedding.restrict_map, hpre]
  rw [gSph.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [hinner_eq ω, hpt_eq ω])

/-! ### 3. Geodesic X-Ray Formula on `ℍ²` (Theorem 7.1, Eq. `(7.2)`) -/

/-- The oriented geodesic `geodesicH2 ωbar h : XiK 1 1` in `ℍ²` with normal vector `h • ωbar`
in unit direction `ωbar ∈ S¹` and horizontal slice `ωbar^⊥` (at hyperbolic distance `h` from
`hypOrigin 1` with origin foot `hypPolarOrigin h ωbar` when `h > 0`). -/
def geodesicH2 (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (h : ℝ) :
    XiK 1 1 :=
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := (ℝ ∙ (ωbar : EuclideanSpace ℝ (Fin 2)))ᗮ
  have hne : (ωbar : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere]; exact one_ne_zero)
  have hdim : Module.finrank ℝ V = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ωbar : EuclideanSpace ℝ (Fin 2)))
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hne] at hadd; dsimp only [V]; omega
  (xiKNormalBundleEquiv 1 1).symm
    ⟨(⟨V.starProjection, MeasureTheory.starProjection_mem_projectionGrassmannian_iff.mpr hdim⟩,
      h • (ωbar : EuclideanSpace ℝ (Fin 2))), by
      change V.starProjection (h • (ωbar : EuclideanSpace ℝ (Fin 2))) = 0
      rw [map_smul, Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem V)
        fun w hw ↦ by
          rw [sub_zero]
          exact (Submodule.mem_orthogonal (ℝ ∙ (ωbar : EuclideanSpace ℝ (Fin 2))) w).mp
            hw _ (Submodule.mem_span_singleton_self _), smul_zero]⟩

@[simp]
theorem xiKNormalVec_geodesicH2 (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (h : ℝ) :
    xiKNormalVec (geodesicH2 ωbar h) = h • (ωbar : EuclideanSpace ℝ (Fin 2)) := by
  rw [← xiKNormalBundleEquiv_apply_snd]; dsimp only [geodesicH2]
  exact congrArg (fun p : XiKNormalBundle 1 1 ↦ p.1.2)
    ((xiKNormalBundleEquiv 1 1).apply_symm_apply _)

@[simp]
theorem xiKSlice_geodesicH2 (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (h : ℝ) :
    xiKSlice (geodesicH2 ωbar h) = (ℝ ∙ (ωbar : EuclideanSpace ℝ (Fin 2)))ᗮ := by
  have heq : (xiKNormalBundleEquiv 1 1 (geodesicH2 ωbar h)).1.1.1 =
      (ℝ ∙ (ωbar : EuclideanSpace ℝ (Fin 2)))ᗮ.starProjection :=
    congrArg (fun p : XiKNormalBundle 1 1 ↦ p.1.1.1)
      ((xiKNormalBundleEquiv 1 1).apply_symm_apply _)
  rw [xiKNormalBundleEquiv_apply_fst] at heq
  simpa [Submodule.range_starProjection] using congrArg
    (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      LinearMap.range T.toLinearMap) heq

@[simp]
theorem distOriginXiK_geodesicH2 (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {h : ℝ} (hh : 0 < h) :
    distOriginXiK (geodesicH2 ωbar h) = h := by
  rw [← norm_xiKNormalVec, xiKNormalVec_geodesicH2, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
    norm_eq_of_mem_sphere, mul_one]

theorem hypOrigin_notMem_geodesicH2 (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {h : ℝ} (hh : 0 < h) :
    hypOrigin 1 ∉ xiKSet (geodesicH2 ωbar h) := by
  rw [← distOriginXiK_pos_iff_notMem, distOriginXiK_geodesicH2 ωbar hh]; exact hh

@[simp]
theorem originFoot_geodesicH2 (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {h : ℝ} (hh : 0 < h) :
    originFoot (geodesicH2 ωbar h) = hypPolarOrigin h ωbar := by
  apply WithMetric.ofWithMetric_injective
  have hnorm : ‖h • (ωbar : EuclideanSpace ℝ (Fin 2))‖ = h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, norm_eq_of_mem_sphere, mul_one]
  rw [ofWithMetric_hypPolarOrigin, ← sinh_smul_xiKNormalVec, xiKNormalVec_geodesicH2,
    ite_eq_right (norm_ne_zero_iff.mp (by rw [hnorm]; exact hh.ne')), hnorm, smul_smul,
    div_mul_cancel₀ _ hh.ne']

private lemma normalize_xiKNormalVec_geodesicH2
    (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {h : ℝ} (hh : 0 < h) :
    ‖xiKNormalVec (geodesicH2 ωbar h)‖⁻¹ • xiKNormalVec (geodesicH2 ωbar h) =
      (ωbar : EuclideanSpace ℝ (Fin 2)) := by
  rw [norm_xiKNormalVec, distOriginXiK_geodesicH2 ωbar hh, xiKNormalVec_geodesicH2, smul_smul,
    inv_mul_cancel₀ hh.ne', one_smul]

private lemma geodesicH2_capEquiv (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {h : ℝ} (hh : 0 < h) :
    ∃ gSph : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        sphere (0 : xiKCapSubspace (geodesicH2 ωbar h)) 1,
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere).map gSph =
        (volume : Measure (xiKCapSubspace (geodesicH2 ωbar h))).toSphere ∧
      (∀ ω, xiKCapSphereEmbed (geodesicH2 ωbar h) (gSph ω) = ω) ∧
      (∀ ω, ⟪(xiKCapSphereEmbed (geodesicH2 ωbar h) (gSph ω) : EuclideanSpace ℝ (Fin 2)),
          ‖xiKNormalVec (geodesicH2 ωbar h)‖⁻¹ • xiKNormalVec (geodesicH2 ωbar h)⟫_ℝ =
        ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ) ∧
      gSph ⁻¹' {ω : sphere (0 : xiKCapSubspace (geodesicH2 ωbar h)) 1 |
        Real.tanh (distOriginXiK (geodesicH2 ωbar h)) <
          ⟪(xiKCapSphereEmbed (geodesicH2 ωbar h) ω : EuclideanSpace ℝ (Fin 2)),
            ‖xiKNormalVec (geodesicH2 ωbar h)‖⁻¹ • xiKNormalVec (geodesicH2 ωbar h)⟫_ℝ} =
        {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ} := by
  set ξ := geodesicH2 ωbar h
  have htop : xiKCapSubspace ξ = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_xiKCapSubspace (hypOrigin_notMem_geodesicH2 ωbar hh),
      finrank_euclideanSpace_fin])
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] xiKCapSubspace ξ :=
    { toFun := fun v ↦ ⟨v, htop ▸ Submodule.mem_top⟩, invFun := Subtype.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl
      norm_map' := fun _ ↦ rfl }
  let gSph := sphereHomeomorphOfEquiv L
  have hinner : ∀ ω, ⟪(xiKCapSphereEmbed ξ (gSph ω) : EuclideanSpace ℝ (Fin 2)),
      ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ = ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ :=
    fun ω ↦ by
      change ⟪(ω : EuclideanSpace ℝ (Fin 2)), ‖xiKNormalVec ξ‖⁻¹ • xiKNormalVec ξ⟫_ℝ = _
      rw [normalize_xiKNormalVec_geodesicH2 ωbar hh]
  refine ⟨gSph, ?_, fun ω ↦ Subtype.ext rfl, hinner, ?_⟩
  · change ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere).map
        (Subtype.map L fun x hx ↦ by simpa using hx) = _
    rw [L.map_toSphere, L.measurePreserving.map_eq]
  · ext ω; simp only [mem_preimage, mem_ofPred_eq, hinner ω]; dsimp only [ξ]
    rw [distOriginXiK_geodesicH2 ωbar hh]

private lemma h2_kernel_eq (h c : ℝ) :
    ((((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((1 + 1 : ℝ) / 2)) *
      (1 - c ^ 2) ^ (((1 : ℝ) - ((1 : ℕ) : ℝ)) / 2)) / Real.sinh h) =
      ((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1)⁻¹ / Real.sinh h := by
  rw [show -((1 + 1 : ℝ) / 2) = (-1 : ℝ) by norm_num,
    show ((1 : ℝ) - ((1 : ℕ) : ℝ)) / 2 = 0 by norm_num,
    Real.rpow_neg_one, Real.rpow_zero, mul_one]

private lemma measurableSet_h2Cap (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (h : ℝ) :
    MeasurableSet {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ} :=
  (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet

/-- Extended nonnegative geodesic X-ray spherical-cap formula on `ℍ²`. -/
theorem eWeightedKPlaneTransform_geodesicH2_eq_cap
    {F : HypSpace 1 → ℝ≥0∞} (hF : Measurable F)
    (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {h : ℝ} (hh : 0 < h) :
    eWeightedKPlaneTransform le_rfl (1 : ℝ) F (geodesicH2 ωbar h) =
      ∫⁻ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ},
        F (hypPolarOrigin
            (Real.artanh (Real.tanh h / ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ)) ω) *
          ENNReal.ofReal
            (((Real.tanh h)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
              Real.sinh h)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  obtain ⟨gSph, hmap, hpt, hinner, hpre⟩ := geodesicH2_capEquiv ωbar hh
  rw [eWeightedKPlaneTransform_eq_subspace_cap le_rfl le_rfl 1 hF
    (hypOrigin_notMem_geodesicH2 ωbar hh)]
  conv_lhs => rw [← hmap, gSph.measurableEmbedding.restrict_map, hpre]
  rw [gSph.measurableEmbedding.lintegral_map]
  exact setLIntegral_congr_fun (measurableSet_h2Cap ωbar h) fun ω _ ↦ by
    rw [distOriginXiK_geodesicH2 ωbar hh, hinner ω, hpt ω, h2_kernel_eq]

/-- Integrability characterization along `geodesicH2 ωbar h` in `ℍ²` via the spherical cap
`{ω ∈ S¹ | tanh h < ⟪ω, ω̄⟫}`. -/
theorem isWeightedKPlaneIntegrableAt_geodesicH2_iff_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : HypSpace 1 → E)
    (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {h : ℝ} (hh : 0 < h) :
    IsWeightedKPlaneIntegrableAt le_rfl (1 : ℝ) f (geodesicH2 ωbar h) ↔
      IntegrableOn
        (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (((Real.tanh h)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
              Real.sinh h) •
            f (hypPolarOrigin
              (Real.artanh (Real.tanh h / ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ)) ω))
        {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ}
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  obtain ⟨gSph, hmap, hpt, hinner, hpre⟩ := geodesicH2_capEquiv ωbar hh
  rw [isWeightedKPlaneIntegrableAt_iff_subspace_cap le_rfl le_rfl 1 f
    (hypOrigin_notMem_geodesicH2 ωbar hh)]
  dsimp only [IntegrableOn]; conv_lhs => rw [← hmap, gSph.measurableEmbedding.restrict_map, hpre]
  rw [gSph.measurableEmbedding.integrable_map_iff]
  exact integrable_congr (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [Function.comp_apply]
    rw [distOriginXiK_geodesicH2 ωbar hh, hinner ω, hpt ω, h2_kernel_eq])

/-- Geodesic X-ray spherical-cap formula on `ℍ²`: for any `f : HypSpace 1 → E`, `ω̄ ∈ S¹`, and
`h > 0`, `R_1 f(geodesicH2 ωbar h)` equals the spherical-cap integral over
`{ω ∈ S¹ | tanh h < ⟪ω, ω̄⟫}` with geodesic radius `artanh (tanh h / ⟪ω, ω̄⟫)`. -/
theorem xrayTransformH2_eq_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : HypSpace 1 → E)
    (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {h : ℝ} (hh : 0 < h) :
    weightedKPlaneTransform le_rfl (1 : ℝ) f (geodesicH2 ωbar h) =
      ∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ},
        (((Real.tanh h)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
            Real.sinh h) •
          f (hypPolarOrigin
            (Real.artanh (Real.tanh h / ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ)) ω)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  obtain ⟨gSph, hmap, hpt, hinner, hpre⟩ := geodesicH2_capEquiv ωbar hh
  rw [weightedKPlaneTransform_eq_subspace_cap le_rfl le_rfl 1 f
    (hypOrigin_notMem_geodesicH2 ωbar hh)]
  conv_lhs => rw [← hmap, gSph.measurableEmbedding.restrict_map, hpre]
  rw [gSph.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [distOriginXiK_geodesicH2 ωbar hh, hinner ω, hpt ω, h2_kernel_eq])

/-- Poincaré-ball coordinate evaluation of `hypPolarOrigin r ω`: its Euclidean radius is
`tanh (r / 2)`. -/
@[simp]
theorem poincareBallHomeomorph_hypPolarOrigin {m : ℕ} (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    poincareBallHomeomorph m (hypPolarOrigin r ω) =
      ⟨Real.tanh (r / 2) • (ω : EuclideanSpace ℝ (Fin (m + 1))), by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
        exact Real.abs_tanh_lt_one (r / 2)⟩ := by
  apply Subtype.ext
  rw [coe_poincareBallHomeomorph_apply, hypTime_hypPolarOrigin, ofWithMetric_hypPolarOrigin,
    smul_smul]
  dsimp only; congr 1
  have hs : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sinh_two_mul]
  have hc : 1 + Real.cosh r = 2 * Real.cosh (r / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (r / 2); have := Real.cosh_sq_sub_sinh_sq (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h2; linarith
  rw [hs, hc, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (r / 2)).ne']

/-- Poincaré-ball model form of the geodesic X-ray spherical-cap formula on `ℍ²`: for
`f : B(0, 1) → E` on the Poincaré disk, the Poincaré point along direction `ω` has radius
`tanh ((1 / 2) * artanh(tanh h / ⟪ω, ω̄⟫))`, corresponding to hyperbolic distance
`artanh(tanh h / ⟪ω, ω̄⟫)`. -/
theorem xrayTransformH2_poincare_eq_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → E)
    (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {h : ℝ} (hh : 0 < h) :
    weightedKPlaneTransform le_rfl (1 : ℝ) (fun x ↦ f (poincareBallHomeomorph 1 x))
        (geodesicH2 ωbar h) =
      ∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ},
        (((Real.tanh h)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
            Real.sinh h) •
          f ⟨Real.tanh (Real.artanh (Real.tanh h /
                ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ) / 2) •
              (ω : EuclideanSpace ℝ (Fin 2)), by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
            exact Real.abs_tanh_lt_one _⟩
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  rw [xrayTransformH2_eq_cap (fun x ↦ f (poincareBallHomeomorph 1 x)) ωbar hh]
  simp only [poincareBallHomeomorph_hypPolarOrigin]

/-! ### 4. Erratum 4 Counterexamples: Extraneous `1 / 2` in Eq. `(7.2)` -/

private def erratum4ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

private def erratum4Cap : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {ω | Real.tanh 1 < ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ}

private def erratum4Integrand (q : ℝ) (ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  Real.cosh (q * Real.artanh (Real.tanh 1 / ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ)) ^
    (-4 : ℝ) *
    (((Real.tanh 1)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
      Real.sinh 1)

private lemma erratum4_continuous :
    Continuous (fun x : HypSpace 1 ↦ Real.cosh (hypDist (hypOrigin 1) x) ^ (-4 : ℝ)) :=
  (Real.continuous_cosh.comp (continuous_hypDist_right (hypOrigin 1))).rpow_const
    fun _ ↦ Or.inl (Real.cosh_pos _).ne'

private lemma erratum4_integrable :
    ∀ ξ : XiK 1 1, IsWeightedKPlaneIntegrableAt le_rfl (1 : ℝ)
      (fun x : HypSpace 1 ↦ Real.cosh (hypDist (hypOrigin 1) x) ^ (-4 : ℝ)) ξ := by
  intro ξ
  have heq : (fun x : HypSpace 1 ↦ Real.cosh (hypDist (hypOrigin 1) x) ^ (-4 : ℝ)) =
      radialHypOf 1 (fun t : ℝ ↦ t ^ (-4 : ℝ)) :=
    funext fun x ↦ (radialHypOf_apply 1 (fun t : ℝ ↦ t ^ (-4 : ℝ)) x).symm
  have hf0 : StronglyMeasurable (fun t : ℝ ↦ t ^ (-4 : ℝ)) :=
    ((measurable_id' : Measurable fun t : ℝ ↦ t).pow_const _).stronglyMeasurable
  rw [heq, isWeightedKPlaneIntegrableAt_radialHypOf_r_iff le_rfl 1 hf0 ξ]
  refine ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 4)).const_mul 16).mono'
    ((Real.continuous_sinh.measurable.pow_const _).smul
      ((continuous_const.mul Real.continuous_cosh).measurable.pow_const
        _)).stronglyMeasurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun r _ ↦ ?_)
  rw [sub_self, Real.rpow_zero, one_smul]
  have hexp_pos : 0 < Real.exp r / 2 := by positivity
  have hprod : Real.exp r / 2 ≤ Real.cosh (distOriginXiK ξ) * Real.cosh r := le_trans
    (by rw [Real.cosh_eq]; linarith [Real.exp_pos (-r)])
    (le_mul_of_one_le_left (Real.cosh_pos r).le (Real.one_le_cosh _))
  have hpos := lt_of_lt_of_le hexp_pos hprod
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.rpow_neg hpos.le,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc ((Real.cosh (distOriginXiK ξ) * Real.cosh r) ^ 4)⁻¹
      ≤ ((Real.exp r / 2) ^ 4)⁻¹ :=
        inv_anti₀ (pow_pos hexp_pos 4) (pow_le_pow_left₀ hexp_pos.le hprod 4)
    _ = 16 * Real.exp (-4 * r) := by
        rw [div_pow, inv_div, show (-4 : ℝ) * r = -(((4 : ℕ) : ℝ) * r) by ring, Real.exp_neg,
          Real.exp_nat_mul]; ring

private lemma erratum4_cap_bound {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hcap : ω ∈ erratum4Cap) :
    0 < erratum4Integrand 1 ω ∧ erratum4Integrand 1 ω < erratum4Integrand (1 / 2) ω ∧
      erratum4Integrand (1 / 2) ω ≤ 4 / Real.sinh 1 := by
  dsimp only [erratum4Integrand, erratum4Cap] at hcap ⊢; rw [one_mul]
  set c := ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ
  set t := Real.artanh (Real.tanh 1 / c)
  set K := ((Real.tanh 1)⁻¹ ^ 2 * c ^ 2 - 1)⁻¹ / Real.sinh 1
  have hth_pos := tanh_pos_of_pos one_pos; have hc_pos : 0 < c := lt_trans hth_pos hcap
  have ht_pos := artanh_tanh_div_pos one_pos hcap
  have hfac_pos : 0 < (Real.tanh 1)⁻¹ ^ 2 * c ^ 2 - 1 := by
    have h1 : 1 < (Real.tanh 1)⁻¹ * c := by rw [inv_mul_eq_div, one_lt_div hth_pos]; exact hcap
    nlinarith [mul_pow (Real.tanh 1)⁻¹ c 2]
  have hsh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hK_pos : 0 < K := div_pos (inv_pos.mpr hfac_pos) hsh_pos
  have hct_pos := Real.cosh_pos t; have hcu_pos := Real.cosh_pos ((1 / 2 : ℝ) * t)
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have hpow_t : Real.cosh t ^ (-4 : ℝ) = (Real.cosh t ^ 4)⁻¹ := by
    rw [Real.rpow_neg hct_pos.le, h4, Real.rpow_natCast]
  have hpow_u : Real.cosh ((1 / 2 : ℝ) * t) ^ (-4 : ℝ) =
      (Real.cosh ((1 / 2 : ℝ) * t) ^ 4)⁻¹ := by
    rw [Real.rpow_neg hcu_pos.le, h4, Real.rpow_natCast]
  refine ⟨by rw [hpow_t]; exact mul_pos (inv_pos.mpr (pow_pos hct_pos 4)) hK_pos, ?_, ?_⟩
  · rw [hpow_t, hpow_u]
    exact mul_lt_mul_of_pos_right (inv_strictAnti₀ (pow_pos hcu_pos 4) (pow_lt_pow_left₀
      (Real.cosh_strictMonoOn (mul_nonneg (by norm_num) ht_pos.le) ht_pos.le (by linarith))
      hcu_pos.le (by norm_num))) hK_pos
  · rw [hpow_u]
    have ht_eq : Real.tanh t = Real.tanh 1 / c :=
      Real.tanh_artanh ⟨by linarith [div_pos hth_pos hc_pos], (div_lt_one hc_pos).mpr hcap⟩
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have htanh_sq : Real.cosh t ^ 2 * (1 - (Real.tanh 1 / c) ^ 2) = 1 := by
      rw [← ht_eq, Real.tanh_eq_sinh_div_cosh]; field_simp [hct_pos.ne']; linarith
    have h2 := Real.cosh_two_mul ((1 / 2 : ℝ) * t)
    have hcs2 := Real.cosh_sq_sub_sinh_sq ((1 / 2 : ℝ) * t)
    rw [show 2 * ((1 / 2 : ℝ) * t) = t by ring] at h2
    have hinv_le : (Real.cosh ((1 / 2 : ℝ) * t) ^ 4)⁻¹ ≤ 4 * (Real.cosh t ^ 2)⁻¹ := by
      have h1 := inv_anti₀ (pow_pos hct_pos 2) (show Real.cosh t ^ 2 ≤
        4 * Real.cosh ((1 / 2 : ℝ) * t) ^ 4 by nlinarith)
      rw [mul_inv] at h1; linarith
    have hct_inv : (Real.cosh t ^ 2)⁻¹ =
        (Real.tanh 1 / c) ^ 2 * ((Real.tanh 1)⁻¹ ^ 2 * c ^ 2 - 1) := by
      rw [inv_eq_of_mul_eq_one_right htanh_sq]; field_simp [hth_pos.ne', hc_pos.ne']
    have hratio : (Real.tanh 1 / c) ^ 2 ≤ 1 := by
      have := (div_lt_one hc_pos).mpr hcap; have := div_pos hth_pos hc_pos; nlinarith
    have hcu_bound : (Real.cosh ((1 / 2 : ℝ) * t) ^ 4)⁻¹ ≤
        4 * ((Real.tanh 1)⁻¹ ^ 2 * c ^ 2 - 1) := by rw [hct_inv] at hinv_le; nlinarith [hfac_pos]
    calc (Real.cosh ((1 / 2 : ℝ) * t) ^ 4)⁻¹ * K
        ≤ 4 * ((Real.tanh 1)⁻¹ ^ 2 * c ^ 2 - 1) * K :=
          mul_le_mul_of_nonneg_right hcu_bound hK_pos.le
      _ = 4 / Real.sinh 1 := by
          dsimp only [K]
          rw [mul_div_assoc', mul_assoc 4, mul_inv_cancel₀ hfac_pos.ne', mul_one]

private lemma erratum4_strict_lt_aux :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    IntegrableOn (erratum4Integrand 1) erratum4Cap σ ∧
      IntegrableOn (erratum4Integrand (1 / 2)) erratum4Cap σ ∧
      ∫ ω in erratum4Cap, erratum4Integrand 1 ω ∂σ <
        ∫ ω in erratum4Cap, erratum4Integrand (1 / 2) ω ∂σ := by
  intro σ
  have hcap_open : IsOpen erratum4Cap :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hm_c : Measurable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ) :=
    (continuous_subtype_val.inner continuous_const).measurable
  have hm_g : ∀ q : ℝ, Measurable (erratum4Integrand q) := fun q ↦
    ((Real.continuous_cosh.measurable.comp (measurable_const.mul
      (measurable_artanh'.comp (measurable_const.div hm_c)))).pow_const _).mul
      ((((measurable_const.mul (hm_c.pow_const 2)).sub measurable_const).inv).div measurable_const)
  have hg1 : IntegrableOn (erratum4Integrand 1) erratum4Cap σ := Integrable.of_bound
    (hm_g 1).stronglyMeasurable.aestronglyMeasurable (4 / Real.sinh 1)
    ((ae_restrict_mem hcap_open.measurableSet).mono fun ω hω ↦ by
      obtain ⟨h0, hlt, hle⟩ := erratum4_cap_bound hω
      rw [Real.norm_of_nonneg h0.le]; exact le_trans hlt.le hle)
  have hg2 : IntegrableOn (erratum4Integrand (1 / 2)) erratum4Cap σ := Integrable.of_bound
    (hm_g (1 / 2)).stronglyMeasurable.aestronglyMeasurable (4 / Real.sinh 1)
    ((ae_restrict_mem hcap_open.measurableSet).mono fun ω hω ↦ by
      obtain ⟨h0, hlt, hle⟩ := erratum4_cap_bound hω
      rw [Real.norm_of_nonneg (lt_trans h0 hlt).le]; exact hle)
  have hpos_int : 0 < ∫ ω in erratum4Cap,
      (erratum4Integrand (1 / 2) ω - erratum4Integrand 1 ω) ∂σ := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hcap_open.measurableSet).mono fun ω hω ↦
        sub_nonneg.mpr (erratum4_cap_bound hω).2.1.le) (hg2.sub hg1),
      inter_eq_right.mpr (fun ω hω ↦ (sub_pos.mpr (erratum4_cap_bound hω).2.1).ne')]
    refine hcap_open.measure_pos σ ⟨erratum4ωbar, ?_⟩
    change Real.tanh 1 < ⟪(erratum4ωbar : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]; exact Real.tanh_lt_one 1
  rw [integral_sub hg2 hg1] at hpos_int
  exact ⟨hg1, hg2, sub_pos.mp hpos_int⟩

/-- Real-valued counterexample showing the spurious `1 / 2` factor inside `artanh` in the
geodesic polar `ℍ²` X-ray formula fails: for `f(x) = cosh⁻⁴ d(0, x)` on `ℍ²`, `f` is continuous
and `R_1`-integrable along every geodesic `ξ ∈ Ξ₁(ℍ²)`, yet at `h = 1` and `ω̄ = e₀ ∈ S¹`,
`R_1 f(geodesicH2 ωbar 1)` is strictly smaller than (and unequal to) the half-`artanh` integral. -/
theorem erratum4_xrayH2_half_artanh_false :
    ∃ (f : HypSpace 1 → ℝ) (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (h : ℝ), 0 < h ∧
      Continuous f ∧ (∀ ξ : XiK 1 1, IsWeightedKPlaneIntegrableAt le_rfl (1 : ℝ) f ξ) ∧
        weightedKPlaneTransform le_rfl (1 : ℝ) f (geodesicH2 ωbar h) <
          (∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
              Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ},
            f (hypPolarOrigin
                ((1 / 2 : ℝ) * Real.artanh (Real.tanh h /
                  ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ)) ω) *
              (((Real.tanh h)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
                Real.sinh h)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) ∧
        weightedKPlaneTransform le_rfl (1 : ℝ) f (geodesicH2 ωbar h) ≠
          (∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
              Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ},
            f (hypPolarOrigin
                ((1 / 2 : ℝ) * Real.artanh (Real.tanh h /
                  ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ)) ω) *
              (((Real.tanh h)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
                Real.sinh h)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) := by
  let f : HypSpace 1 → ℝ := fun x ↦ Real.cosh (hypDist (hypOrigin 1) x) ^ (-4 : ℝ)
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  obtain ⟨_, _, hlt⟩ := erratum4_strict_lt_aux
  have hL : weightedKPlaneTransform le_rfl (1 : ℝ) f (geodesicH2 erratum4ωbar 1) =
      ∫ ω in erratum4Cap, erratum4Integrand 1 ω ∂σ := by
    rw [xrayTransformH2_eq_cap f erratum4ωbar one_pos]
    exact setIntegral_congr_fun (measurableSet_h2Cap erratum4ωbar 1) fun ω hω ↦ by
      dsimp only [f, erratum4Integrand]
      rw [hypDist_hypOrigin_hypPolarOrigin (artanh_tanh_div_pos one_pos hω).le, one_mul,
        smul_eq_mul, mul_comm]
  have hR : (∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          Real.tanh 1 < ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ},
        f (hypPolarOrigin ((1 / 2 : ℝ) * Real.artanh (Real.tanh 1 /
          ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ)) ω) *
        (((Real.tanh 1)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
          Real.sinh 1) ∂σ) = ∫ ω in erratum4Cap, erratum4Integrand (1 / 2) ω ∂σ :=
    setIntegral_congr_fun (measurableSet_h2Cap erratum4ωbar 1) fun ω hω ↦ by
      dsimp only [f, erratum4Integrand]
      rw [hypDist_hypOrigin_hypPolarOrigin
        (mul_nonneg (by positivity) (artanh_tanh_div_pos one_pos hω).le)]
  exact ⟨f, erratum4ωbar, 1, one_pos, erratum4_continuous, erratum4_integrable,
    by rw [hL, hR]; exact hlt, ne_of_lt (by rw [hL, hR]; exact hlt)⟩

/-- Complex-valued counterexample showing the spurious `1 / 2` factor inside `artanh` in the
geodesic polar `ℍ²` X-ray formula fails: `f(x) = (cosh⁻⁴ d(0, x) : ℂ)` is continuous and
`R_1`-integrable along every geodesic in `ℍ²`, yet `R_1 f(geodesicH2 ωbar 1)` is unequal to the
half-`artanh` integral. -/
theorem erratum4_xrayH2_half_artanh_false_complex :
    ∃ (f : HypSpace 1 → ℂ) (ωbar : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (h : ℝ), 0 < h ∧
      Continuous f ∧ (∀ ξ : XiK 1 1, IsWeightedKPlaneIntegrableAt le_rfl (1 : ℝ) f ξ) ∧
        weightedKPlaneTransform le_rfl (1 : ℝ) f (geodesicH2 ωbar h) ≠
          (∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
              Real.tanh h < ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ},
            f (hypPolarOrigin
                ((1 / 2 : ℝ) * Real.artanh (Real.tanh h /
                  ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ)) ω) *
              ((((Real.tanh h)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
                Real.sinh h : ℝ) : ℂ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) := by
  let fR : HypSpace 1 → ℝ := fun x ↦ Real.cosh (hypDist (hypOrigin 1) x) ^ (-4 : ℝ)
  let f : HypSpace 1 → ℂ := fun x ↦ (fR x : ℂ)
  have hf_int : ∀ ξ : XiK 1 1, IsWeightedKPlaneIntegrableAt le_rfl (1 : ℝ) f ξ := fun ξ ↦ by
    have hint := erratum4_integrable ξ; rw [isWeightedKPlaneIntegrableAt_def] at hint ⊢
    refine (Complex.ofRealCLM.integrable_comp hint).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply, f, fR]
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  obtain ⟨hg1, hg2, hlt⟩ := erratum4_strict_lt_aux
  refine ⟨f, erratum4ωbar, 1, one_pos, Complex.continuous_ofReal.comp erratum4_continuous,
    hf_int, ?_⟩
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hL : weightedKPlaneTransform le_rfl (1 : ℝ) f (geodesicH2 erratum4ωbar 1) =
      ((∫ ω in erratum4Cap, erratum4Integrand 1 ω ∂σ : ℝ) : ℂ) := by
    rw [xrayTransformH2_eq_cap f erratum4ωbar one_pos, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm hg1]
    exact setIntegral_congr_fun (measurableSet_h2Cap erratum4ωbar 1) fun ω hω ↦ by
      dsimp only [f, fR, Complex.ofRealCLM_apply, erratum4Integrand]
      rw [hypDist_hypOrigin_hypPolarOrigin (artanh_tanh_div_pos one_pos hω).le, one_mul,
        Complex.real_smul, Complex.ofReal_mul, mul_comm]
  have hR : (∫ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
            Real.tanh 1 < ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ},
          f (hypPolarOrigin ((1 / 2 : ℝ) * Real.artanh (Real.tanh 1 /
            ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ)) ω) *
          ((((Real.tanh 1)⁻¹ ^ 2 * ⟪(ω : EuclideanSpace ℝ (Fin 2)), erratum4ωbar⟫_ℝ ^ 2 - 1)⁻¹ /
            Real.sinh 1 : ℝ) : ℂ) ∂σ) =
      ((∫ ω in erratum4Cap, erratum4Integrand (1 / 2) ω ∂σ : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hg2]
    exact setIntegral_congr_fun (measurableSet_h2Cap erratum4ωbar 1) fun ω hω ↦ by
      dsimp only [f, fR, Complex.ofRealCLM_apply, erratum4Integrand]
      rw [hypDist_hypOrigin_hypPolarOrigin
        (mul_nonneg (by positivity) (artanh_tanh_div_pos one_pos hω).le), Complex.ofReal_mul]
  rw [hL, hR]; exact fun h ↦ hlt.ne (Complex.ofReal_inj.mp h)

end Papers.arxiv_2610_39502

end
