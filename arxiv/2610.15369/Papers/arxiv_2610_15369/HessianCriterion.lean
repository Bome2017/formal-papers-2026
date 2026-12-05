module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.VariationalReduction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar Hessian Minimum Criterion, 2D Simplex Chart, and Two-Minimum Branch Example

Second-order scalar minimum criterion along coordinate inverse branches on the open two-simplex
$\mathcal{P}$, two-dimensional chart reduction `simplexGradMap`, and acute-triangle realization of
two distinct strict minima on the same upper branch for Rintaro Okahara and Kei Kobayashi, *Three
Homoscedastic Gaussian Components Have at Most Four Modes* (`arXiv:2610.15369`,
`Four_Modes_arXiv_HTMLfix.tex`):

* **Two-dimensional simplex chart**: `coordHessianDiag`, `constrainedHessianQuad`,
  `openSimplex2`, `simplexChart2`, `openSimplex2Homeomorph`, `simplexGradMap`, field-equation
  stationarity equivalence, and regular-value determinant criterion.
* **Scalar minimum criterion (Lemma 8)**: cubic Taylor remainder for $(1 + u) \log(1 + u)$,
  coordinate branch identification (`coordLower` vs `coordUpper` and `coordSlopeLower` vs
  `coordSlopeUpper`), and all three sign regimes (`+ + +`, two `-`, and unique `-` with
  $\sum_{r=0}^2 h_r(p)^{-1} < 0$).
* **Two minima on the same upper branch (Proposition 11)**: explicit acute-triangle planar Gaussian
  mixture `(twoOnOneMeans, twoOnOneWeights)` with two nondegenerate strict local minima on
  `openSimplex3` sharing branch-sign pattern $(-, +, +)$ and yielding two distinct Euclidean modes.

## Main declarations

* `Papers.arxiv_2610_15369.coordHessianDiag`, `Papers.arxiv_2610_15369.constrainedHessianQuad`,
  `Papers.arxiv_2610_15369.openSimplex2`, `Papers.arxiv_2610_15369.simplexChart2`,
  `Papers.arxiv_2610_15369.openSimplex2Homeomorph`, `Papers.arxiv_2610_15369.simplexGradMap`,
  `Papers.arxiv_2610_15369.isLocalMinOn_openSimplex3_simplexChart2_iff`,
  `Papers.arxiv_2610_15369.isSimplexStationary_separableFreeEnergy_simplexChart2_iff`,
  `Papers.arxiv_2610_15369.surjective_fderiv_simplexGradMap_iff`.
* `Papers.arxiv_2610_15369.isLocalMinOn_separableFreeEnergy_of_coordHessianDiag_pos`,
  `Papers.arxiv_2610_15369.not_isLocalMinOn_separableFreeEnergy_of_two_coordHessianDiag_neg`,
  `Papers.arxiv_2610_15369.coordUpper_and_coordLower_of_unique_coordHessianDiag_neg`,
  `Papers.arxiv_2610_15369.posDef_constrainedHessianQuad_iff_sum_inv_neg`,
  `Papers.arxiv_2610_15369.isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_neg`,
  `Papers.arxiv_2610_15369.not_isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_pos`.
* `Papers.arxiv_2610_15369.twoOnOneMeans`, `Papers.arxiv_2610_15369.twoOnOneWeights`,
  `Papers.arxiv_2610_15369.twoOnOneWeights_pos`, `Papers.arxiv_2610_15369.sum_twoOnOneWeights`,
  `Papers.arxiv_2610_15369.vertexCoeff_twoOnOneMeans`,
  `Papers.arxiv_2610_15369.isAcuteTriangle_twoOnOneMeans`,
  `Papers.arxiv_2610_15369.exists_two_minima_same_upper_branch`.

## Source correspondence

* Appendix A `\label{lem:appendix-minimum}`, `\label{eq:appendix-hessian-determinant}` (lines
  1098–1141) and Appendix B (lines 1184–1199): `coordHessianDiag`, `constrainedHessianQuad`,
  `openSimplex2`, `simplexChart2`, `simplexGradMap`, and the scalar minimum criterion.
* Appendix F `\label{app:two-on-one}`,
  `\label{counter:eq:mixture}` (lines 1900–1988): `twoOnOneMeans`, `twoOnOneWeights`,
  `isAcuteTriangle_twoOnOneMeans`, `exists_two_minima_same_upper_branch`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

open ProbabilityTheory

namespace Papers.arxiv_2610_15369

/-! ### 1. Two-Dimensional Simplex Chart and Gradient Regularity -/

/-- Coordinate Hessian diagonal entry $h_i(p) = p_i^{-1} - a_i$. -/
noncomputable def coordHessianDiag (a p : Fin 3 → ℝ) (i : Fin 3) : ℝ := (p i)⁻¹ - a i
theorem coordHessianDiag_def (a p : Fin 3 → ℝ) (i : Fin 3) :
    coordHessianDiag a p i = (p i)⁻¹ - a i := rfl

/-- Constrained Hessian quadratic form $Q(v) = \sum_{i=0}^2 h_i(p) v_i^2$. -/
noncomputable def constrainedHessianQuad (a p v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, coordHessianDiag a p i * v i ^ 2
theorem constrainedHessianQuad_def (a p v : Fin 3 → ℝ) :
    constrainedHessianQuad a p v = ∑ i : Fin 3, coordHessianDiag a p i * v i ^ 2 := rfl

/-- Planar open simplex domain $\Omega = \{ (q_1, q_2) \in \mathbb{R}^2 : q_1 > 0, q_2 > 0,
q_1 + q_2 < 1 \}$. -/
def openSimplex2 : Set (ℝ × ℝ) := { q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 }
theorem openSimplex2_def : openSimplex2 = { q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 } := rfl
@[simp, grind =] theorem mem_openSimplex2_iff {q : ℝ × ℝ} :
    q ∈ openSimplex2 ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 := Iff.rfl

/-- The coordinate domain `openSimplex2` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_openSimplex2 : IsOpen openSimplex2 :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

/-- Affine chart $(q_1, q_2) \mapsto (q_1, q_2, 1 - q_1 - q_2)$ onto $\{ p : \sum_i p_i = 1 \}$. -/
def simplexChart2 (q : ℝ × ℝ) : Fin 3 → ℝ := ![q.1, q.2, 1 - q.1 - q.2]
theorem simplexChart2_def (q : ℝ × ℝ) : simplexChart2 q = ![q.1, q.2, 1 - q.1 - q.2] := rfl
@[simp, grind =] theorem simplexChart2_zero (q : ℝ × ℝ) : simplexChart2 q 0 = q.1 := rfl
@[simp, grind =] theorem simplexChart2_one (q : ℝ × ℝ) : simplexChart2 q 1 = q.2 := rfl
@[simp, grind =] theorem simplexChart2_two (q : ℝ × ℝ) : simplexChart2 q 2 = 1 - q.1 - q.2 := rfl

/-- Coordinates of `simplexChart2 q` always sum to $1$. -/
theorem sum_simplexChart2 (q : ℝ × ℝ) : ∑ i, simplexChart2 q i = 1 := by
  rw [Fin.sum_univ_three]; simp

/-- Continuity of `simplexChart2`. -/
@[fun_prop] theorem continuous_simplexChart2 : Continuous simplexChart2 := by
  rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp [simplexChart2] <;> fun_prop

/-- `simplexChart2 q` lies in `openSimplex3` if and only if `q` lies in `openSimplex2`. -/
@[grind =] theorem simplexChart2_mem_openSimplex3_iff {q : ℝ × ℝ} :
    simplexChart2 q ∈ openSimplex3 ↔ q ∈ openSimplex2 := by
  rw [mem_openSimplex3_iff, mem_openSimplex2_iff, sum_simplexChart2]
  refine ⟨fun h ↦ ⟨h.1 0, h.1 1, by linarith [show 0 < 1 - q.1 - q.2 from h.1 2]⟩, ?_⟩
  rintro ⟨hq1, hq2, hq12⟩; refine ⟨fun i ↦ ?_, rfl⟩; fin_cases i <;> simp <;> linarith

/-- Homeomorphism between `openSimplex2` and `openSimplex3` induced by `simplexChart2`. -/
def openSimplex2Homeomorph : openSimplex2 ≃ₜ openSimplex3 where
  toFun q := ⟨simplexChart2 q.1, simplexChart2_mem_openSimplex3_iff.mpr q.2⟩
  invFun p := ⟨(p.1 0, p.1 1), by
    have hsum := p.2.2; rw [Fin.sum_univ_three] at hsum
    exact ⟨p.2.1 0, p.2.1 1, by linarith [p.2.1 2]⟩⟩
  left_inv q := Subtype.ext (by ext <;> simp)
  right_inv p := Subtype.ext (by
    have hsum := p.2.2; rw [Fin.sum_univ_three] at hsum
    ext i; fin_cases i <;> [rfl; rfl; (dsimp; linarith)])
  continuous_toFun := (continuous_simplexChart2.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := Continuous.subtype_mk
    (((continuous_apply 0).comp continuous_subtype_val).prodMk
      ((continuous_apply 1).comp continuous_subtype_val))
    (fun p ↦ by
      have hsum := p.2.2; rw [Fin.sum_univ_three] at hsum
      exact ⟨p.2.1 0, p.2.1 1, by dsimp; linarith [p.2.1 2]⟩)
@[simp] theorem openSimplex2Homeomorph_apply (q : openSimplex2) :
    (openSimplex2Homeomorph q : Fin 3 → ℝ) = simplexChart2 q.1 := rfl
@[simp] theorem openSimplex2Homeomorph_symm_apply (p : openSimplex3) :
    (openSimplex2Homeomorph.symm p : ℝ × ℝ) = (p.1 0, p.1 1) := rfl

/-- On `openSimplex2`, constrained local minimality on `openSimplex3` equals unconstrained local
minimality of `G ∘ simplexChart2`. -/
theorem isLocalMinOn_openSimplex3_simplexChart2_iff (G : (Fin 3 → ℝ) → ℝ) {q : ℝ × ℝ}
    (hq : q ∈ openSimplex2) :
    IsLocalMinOn G openSimplex3 (simplexChart2 q) ↔ IsLocalMin (G ∘ simplexChart2) q := by
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ ?_⟩
  · have hmem : ∀ᶠ r in 𝓝 q, simplexChart2 r ∈ openSimplex3 :=
      Filter.eventually_of_mem (isOpen_openSimplex2.mem_nhds hq)
        fun r hr ↦ simplexChart2_mem_openSimplex3_iff.mpr hr
    exact (tendsto_nhdsWithin_iff.mpr ⟨continuous_simplexChart2.tendsto q, hmem⟩).eventually hmin
  · let π : (Fin 3 → ℝ) → ℝ × ℝ := fun p ↦ (p 0, p 1)
    have hπ : Continuous π := (continuous_apply 0).prodMk (continuous_apply 1)
    have hπq : π (simplexChart2 q) = q := by ext <;> simp [π]
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [(hπq ▸ hπ.tendsto (simplexChart2 q)).eventually hmin] with p hp hp_mem
    have hsum := hp_mem.2; rw [Fin.sum_univ_three] at hsum
    have hchart : simplexChart2 (π p) = p := by
      ext i; fin_cases i <;> [rfl; rfl; (dsimp [π]; linarith)]
    simpa only [Function.comp_apply, hchart] using hp

/-- Reduced planar gradient map $\nabla F_a(q_1, q_2)$ on `openSimplex2`. -/
noncomputable def simplexGradMap (a : Fin 3 → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Real.log q.1 - a 0 * q.1 - (Real.log (1 - q.1 - q.2) - a 2 * (1 - q.1 - q.2)),
   Real.log q.2 - a 1 * q.2 - (Real.log (1 - q.1 - q.2) - a 2 * (1 - q.1 - q.2)))
theorem simplexGradMap_def (a : Fin 3 → ℝ) (q : ℝ × ℝ) :
    simplexGradMap a q =
      (Real.log q.1 - a 0 * q.1 - (Real.log (1 - q.1 - q.2) - a 2 * (1 - q.1 - q.2)),
       Real.log q.2 - a 1 * q.2 - (Real.log (1 - q.1 - q.2) - a 2 * (1 - q.1 - q.2))) := rfl

/-- On `openSimplex2`, constrained stationarity of `separableFreeEnergy a w` is equivalent to the
field equation `simplexGradMap a q = (b_0 - b_2, b_1 - b_2)` with $b_i = \log w_i - a_i / 2$. -/
theorem isSimplexStationary_separableFreeEnergy_simplexChart2_iff {a w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) {q : ℝ × ℝ} (hq : q ∈ openSimplex2) :
    IsSimplexStationary (separableFreeEnergy a w) (simplexChart2 q) ↔
      simplexGradMap a q =
        (Real.log (w 0) - a 0 / 2 - (Real.log (w 2) - a 2 / 2),
         Real.log (w 1) - a 1 / 2 - (Real.log (w 2) - a 2 / 2)) := by
  have hp := simplexChart2_mem_openSimplex3_iff.mpr hq
  rw [isSimplexStationary_separableFreeEnergy_iff hw, and_iff_right hp, simplexGradMap_def,
    Prod.ext_iff]
  have hlog0 := Real.log_div (hp.1 0).ne' (hw 0).ne'
  have hlog1 := Real.log_div (hp.1 1).ne' (hw 1).ne'
  have hlog2 := Real.log_div (hp.1 2).ne' (hw 2).ne'
  simp only [simplexChart2_zero, simplexChart2_one, simplexChart2_two] at hlog0 hlog1 hlog2
  refine ⟨fun ⟨lam, hlam⟩ ↦ ?_, fun ⟨heq0, heq1⟩ ↦ ?_⟩
  · have h0 := hlam 0; have h1 := hlam 1; have h2 := hlam 2
    simp only [simplexChart2_zero, simplexChart2_one, simplexChart2_two] at h0 h1 h2
    exact ⟨by linarith, by linarith⟩
  · refine ⟨Real.log ((1 - q.1 - q.2) / w 2) - a 2 * (1 - q.1 - q.2) + a 2 / 2, fun i ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, simplexChart2_zero,
      simplexChart2_one, simplexChart2_two] <;> linarith

private lemma hasFDerivAt_simplexGradMap (a : Fin 3 → ℝ) {q : ℝ × ℝ} (hq : q ∈ openSimplex2) :
    let p := simplexChart2 q; let h0 := coordHessianDiag a p 0
    let h1 := coordHessianDiag a p 1; let h2 := coordHessianDiag a p 2
    let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
    HasFDerivAt (simplexGradMap a)
      (((h0 + h2) • fstL + h2 • sndL).prod (h2 • fstL + (h1 + h2) • sndL)) q := by
  intro p h0 h1 h2 fstL sndL; have hq3 : 0 < 1 - q.1 - q.2 := by linarith [hq.2.2]
  have hd_lin : ∀ c t : ℝ, t ≠ 0 → HasDerivAt (fun s : ℝ ↦ Real.log s - c * s) (t⁻¹ - c) t :=
    fun c t ht ↦ (Real.hasDerivAt_log ht).sub
      (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c))
  have hd0 : HasFDerivAt (fun r : ℝ × ℝ ↦ Real.log r.1 - a 0 * r.1) (h0 • fstL) q :=
    ((hd_lin (a 0) q.1 hq.1.ne').comp_hasFDerivAt q fstL.hasFDerivAt).congr_fderiv (by
      apply ContinuousLinearMap.ext; rintro ⟨u1, u2⟩
      simp [h0, p, coordHessianDiag_def, fstL, mul_comm])
  have hd1 : HasFDerivAt (fun r : ℝ × ℝ ↦ Real.log r.2 - a 1 * r.2) (h1 • sndL) q :=
    ((hd_lin (a 1) q.2 hq.2.1.ne').comp_hasFDerivAt q sndL.hasFDerivAt).congr_fderiv (by
      apply ContinuousLinearMap.ext; rintro ⟨u1, u2⟩
      simp [h1, p, coordHessianDiag_def, sndL, mul_comm])
  have hsub : HasFDerivAt (fun r : ℝ × ℝ ↦ 1 - r.1 - r.2) (-fstL - sndL) q :=
    (((hasFDerivAt_const (1 : ℝ) q).sub fstL.hasFDerivAt).sub sndL.hasFDerivAt).congr_fderiv (by
      apply ContinuousLinearMap.ext; rintro ⟨u1, u2⟩; simp [fstL, sndL])
  have hd2 : HasFDerivAt (fun r : ℝ × ℝ ↦ Real.log (1 - r.1 - r.2) - a 2 * (1 - r.1 - r.2))
      ((-h2) • fstL + (-h2) • sndL) q := by
    refine ((hd_lin (a 2) (1 - q.1 - q.2) hq3.ne').comp_hasFDerivAt q hsub).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨u1, u2⟩
    simp [h2, p, coordHessianDiag_def, fstL, sndL]; ring
  rw [funext (simplexGradMap_def a)]
  refine ((hd0.sub hd2).prodMk (hd1.sub hd2)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨u1, u2⟩; ext <;> simp [fstL, sndL] <;> ring

/-- Regularity criterion for `simplexGradMap a` on `openSimplex2`: its Fréchet derivative at `q`
is surjective if and only if $h_0 h_1 + h_1 h_2 + h_2 h_0 \ne 0$. -/
theorem surjective_fderiv_simplexGradMap_iff (a : Fin 3 → ℝ) {q : ℝ × ℝ}
    (hq : q ∈ openSimplex2) :
    Function.Surjective (fderiv ℝ (simplexGradMap a) q) ↔
      coordHessianDiag a (simplexChart2 q) 0 * coordHessianDiag a (simplexChart2 q) 1 +
        coordHessianDiag a (simplexChart2 q) 1 * coordHessianDiag a (simplexChart2 q) 2 +
        coordHessianDiag a (simplexChart2 q) 2 * coordHessianDiag a (simplexChart2 q) 0 ≠ 0 := by
  rw [(hasFDerivAt_simplexGradMap a hq).fderiv]
  set h0 := coordHessianDiag a (simplexChart2 q) 0
  set h1 := coordHessianDiag a (simplexChart2 q) 1
  set h2 := coordHessianDiag a (simplexChart2 q) 2
  let D : ℝ := h0 * h1 + h1 * h2 + h2 * h0
  change Function.Surjective
    (((h0 + h2) • ContinuousLinearMap.fst ℝ ℝ ℝ + h2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (h2 • ContinuousLinearMap.fst ℝ ℝ ℝ + (h1 + h2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) ↔ D ≠ 0
  refine ⟨fun hsurj hD0 ↦ ?_, fun hD ⟨y1, y2⟩ ↦ ?_⟩
  · obtain ⟨⟨u1, u2⟩, hu⟩ := hsurj (1, 0); obtain ⟨⟨v1, v2⟩, hv⟩ := hsurj (0, 1)
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk.injEq] at hu hv
    have hdet : ((h0 + h2) * u1 + h2 * u2) * (h2 * v1 + (h1 + h2) * v2) -
        (h2 * u1 + (h1 + h2) * u2) * ((h0 + h2) * v1 + h2 * v2) = D * (u1 * v2 - u2 * v1) := by
      dsimp only [D]; ring
    rw [hu.1, hu.2, hv.1, hv.2, hD0, zero_mul] at hdet; norm_num at hdet
  · refine ⟨(((h1 + h2) * y1 - h2 * y2) / D, (-h2 * y1 + (h0 + h2) * y2) / D), ?_⟩
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq]
    have hD' : h0 * h1 + h1 * h2 + h2 * h0 ≠ 0 := hD; constructor <;> (field_simp [hD']; ring)

/-! ### 2. Cubic Taylor Remainder and Scalar Minimum Criterion (Lemma 8) -/

private lemma abs_one_add_mul_log_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - u - u ^ 2 / 2| ≤ |u| ^ 3 := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
  let η : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / 2
  have hη_der : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt η (Real.log (1 + x) - x) x := by
    intro x hx; have hx1 : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x :=
      ((hasDerivAt_id x).const_add 1).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + x)⁻¹ x :=
      ((Real.hasDerivAt_log hx1.ne').comp x h1).congr_deriv (mul_one _)
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s)) (Real.log (1 + x) + 1) x :=
      (h1.fun_mul hlog).congr_deriv (by rw [one_mul, mul_inv_cancel₀ hx1.ne'])
    exact ((hmul.sub (hasDerivAt_id x)).sub
      (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))).congr_deriv (by ring)
  have hη_anti : AntitoneOn η (Icc (-1 / 2) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hη_der x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hη_der x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [(hη_der x (interior_subset hx)).deriv]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith [(interior_subset hx).1])]
  let g : ℝ → ℝ := fun x ↦ η x + x ^ 3
  have hg_der : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (Real.log (1 + x) - x + 3 * x ^ 2) x := fun x hx ↦
    ((hη_der x hx).add (hasDerivAt_pow 3 x)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Icc (-1 / 2) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hg_der x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_der x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [(hg_der x (interior_subset hx)).deriv]
    have hx_lo : -1 / 2 ≤ x := (interior_subset hx).1; have hxpos : 0 < 1 + x := by linarith
    have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos); rw [Real.log_inv] at hinv_le
    have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hxpos.ne']; ring
    have h1 : x / (1 + x) ≤ Real.log (1 + x) := by linarith
    have h2 : x - 2 * x ^ 2 ≤ x / (1 + x) := by rw [le_div_iff₀ hxpos]; nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x]
  have h0_mem : (0 : ℝ) ∈ Icc (-1 / 2) (1 / 2) := by norm_num
  have hu_mem : u ∈ Icc (-1 / 2) (1 / 2) := ⟨by linarith, hu_hi⟩
  have hη0 : η 0 = 0 := by simp [η]
  have hg0 : g 0 = 0 := by simp [g, η]
  rcases le_total 0 u with hu0 | hu0
  · have hle0 := hη0 ▸ hη_anti h0_mem hu_mem hu0
    have hge := hg0 ▸ hg_mono h0_mem hu_mem hu0
    have hle0' : η u ≤ 0 := hle0; have hge' : 0 ≤ η u + u ^ 3 := hge
    rw [abs_of_nonpos hle0', abs_of_nonneg hu0]; linarith
  · have hge0 := hη0 ▸ hη_anti hu_mem h0_mem hu0; have hle := hg0 ▸ hg_mono hu_mem h0_mem hu0
    have hge0' : 0 ≤ η u := hge0; have hle' : η u + u ^ 3 ≤ 0 := hle
    rw [abs_of_nonneg hge0', abs_of_nonpos hu0]; linarith [show (-u) ^ 3 = -(u ^ 3) by ring]

private lemma abs_separableFreeEnergy_sub_quad_le {a w p q : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hp : p ∈ openSimplex3) (hq : q ∈ openSimplex3) {lam : ℝ}
    (hlam : ∀ i, Real.log (p i / w i) - a i * p i + a i / 2 = lam)
    (hclose : ∀ i, |q i - p i| ≤ p i / 2) :
    |separableFreeEnergy a w q - separableFreeEnergy a w p -
      (1 / 2) * constrainedHessianQuad a p (q - p)| ≤
        ∑ i : Fin 3, |q i - p i| ^ 3 / p i ^ 2 := by
  let v : Fin 3 → ℝ := q - p
  have hv_sum : ∑ i : Fin 3, v i = 0 := by simp [v, Finset.sum_sub_distrib, hq.2, hp.2]
  have hterm : ∀ i : Fin 3,
      (q i * Real.log (q i / w i) + a i / 2 * q i * (1 - q i)) -
        (p i * Real.log (p i / w i) + a i / 2 * p i * (1 - p i)) -
        (lam + 1) * v i - (1 / 2) * (coordHessianDiag a p i * v i ^ 2) =
      p i * ((1 + v i / p i) * Real.log (1 + v i / p i) - v i / p i - (v i / p i) ^ 2 / 2) := by
    intro i; have hpi := hp.1 i; have hqi := hq.1 i
    have h1u : 1 + v i / p i = q i / p i := by
      dsimp only [v, Pi.sub_apply]; field_simp [hpi.ne']; ring
    have hlog : Real.log (q i / w i) = Real.log (p i / w i) + Real.log (1 + v i / p i) := by
      rw [h1u, Real.log_div hqi.ne' (hw i).ne', Real.log_div hpi.ne' (hw i).ne',
        Real.log_div hqi.ne' hpi.ne']; ring
    have hli : Real.log (p i / w i) = lam + a i * p i - a i / 2 := by linarith [hlam i]
    have hqi_sub : q i = p i + v i := by dsimp only [v, Pi.sub_apply]; ring
    rw [hlog, hli, coordHessianDiag_def, h1u, Real.log_div hqi.ne' hpi.ne', hqi_sub]
    field_simp [hpi.ne']; ring
  have hlin_zero : ∑ i : Fin 3, (lam + 1) * v i = 0 := by rw [← Finset.mul_sum, hv_sum, mul_zero]
  have hsum_eq : separableFreeEnergy a w q - separableFreeEnergy a w p -
      (1 / 2) * constrainedHessianQuad a p v =
      ∑ i : Fin 3, p i * ((1 + v i / p i) * Real.log (1 + v i / p i) -
        v i / p i - (v i / p i) ^ 2 / 2) := by
    rw [separableFreeEnergy_def, separableFreeEnergy_def, constrainedHessianQuad_def,
      Finset.mul_sum, ← Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [Finset.sum_sub_distrib, hlin_zero, sub_zero]
  rw [hsum_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hpi := hp.1 i
  have hu : |v i / p i| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hpi, div_le_div_iff₀ hpi zero_lt_two]
    have hc := hclose i; dsimp only [v, Pi.sub_apply]; linarith
  have hbound := mul_le_mul_of_nonneg_left (abs_one_add_mul_log_sub_quad_le hu) hpi.le
  rw [abs_mul, abs_of_pos hpi]; refine hbound.trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hpi, div_pow]; dsimp only [v, Pi.sub_apply]; field_simp [hpi.ne']

private lemma strictLocalMinOn_of_coercive_hessian {a w p : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hp : IsSimplexStationary (separableFreeEnergy a w) p) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : Fin 3 → ℝ, (∑ r, v r = 0) → c * ∑ r, v r ^ 2 ≤ constrainedHessianQuad a p v) :
    IsLocalMinOn (separableFreeEnergy a w) openSimplex3 p ∧
      ∀ᶠ q in 𝓝[openSimplex3 \ {p}] p,
        separableFreeEnergy a w p < separableFreeEnergy a w q := by
  obtain ⟨hpmem, lam, hlam⟩ := (isSimplexStationary_separableFreeEnergy_iff hw).mp hp
  let M : ℝ := ∑ r : Fin 3, (p r ^ 2)⁻¹
  have hM : 0 < M := Finset.sum_pos (fun r _ ↦ inv_pos.mpr (sq_pos_of_pos (hpmem.1 r)))
    Finset.univ_nonempty
  have hstrict : ∀ᶠ q in 𝓝[openSimplex3 \ {p}] p,
      separableFreeEnergy a w p < separableFreeEnergy a w q := by
    rw [eventually_nhdsWithin_iff]
    have hclose : ∀ r : Fin 3, ∀ᶠ q in 𝓝 p, |q r - p r| < min (p r / 2) (c / (4 * M)) := fun r ↦
      (((continuous_apply r).sub continuous_const).abs).continuousAt.eventually_mem
        (Iio_mem_nhds (by simpa using lt_min (half_pos (hpmem.1 r)) (div_pos hc (by positivity))))
    filter_upwards [Filter.eventually_all.mpr hclose] with q hq ⟨hqmem, hqp⟩
    have hrem := abs_separableFreeEnergy_sub_quad_le hw hpmem hqmem hlam
      fun r ↦ (lt_of_lt_of_le (hq r) (min_le_left _ _)).le
    let δ : ℝ := c / (4 * M)
    have hδ : ∀ r : Fin 3, |q r - p r| ≤ δ := fun r ↦ (lt_of_lt_of_le (hq r) (min_le_right _ _)).le
    have hsum_v2_pos : 0 < ∑ r : Fin 3, (q r - p r) ^ 2 := by
      by_contra hle; push Not at hle
      exact hqp (funext fun r ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (q j - p j)) (Finset.mem_univ r)).trans hle)
        (sq_nonneg _))))
    have hcub : ∑ r : Fin 3, |q r - p r| ^ 3 / p r ^ 2 ≤
        (c / 4) * ∑ r : Fin 3, (q r - p r) ^ 2 := by
      calc ∑ r : Fin 3, |q r - p r| ^ 3 / p r ^ 2
          ≤ ∑ r : Fin 3, (δ * (p r ^ 2)⁻¹) * ∑ j : Fin 3, (q j - p j) ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hv2 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (q j - p j)) (Finset.mem_univ r)
            have hpow3 : |q r - p r| ^ 3 ≤ δ * (q r - p r) ^ 2 := by
              rw [pow_succ', ← sq_abs (q r - p r)]
              exact mul_le_mul_of_nonneg_right (hδ r) (sq_nonneg _)
            rw [div_eq_mul_inv]
            calc |q r - p r| ^ 3 * (p r ^ 2)⁻¹
                ≤ (δ * (q r - p r) ^ 2) * (p r ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right hpow3 (inv_nonneg.mpr (sq_nonneg _))
              _ = (δ * (p r ^ 2)⁻¹) * (q r - p r) ^ 2 := by ring
              _ ≤ (δ * (p r ^ 2)⁻¹) * ∑ j : Fin 3, (q j - p j) ^ 2 :=
                  mul_le_mul_of_nonneg_left hv2 (by positivity)
        _ = (c / 4) * ∑ j : Fin 3, (q j - p j) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            change δ * M * ∑ j : Fin 3, (q j - p j) ^ 2 = (c / 4) * ∑ j : Fin 3, (q j - p j) ^ 2
            dsimp only [δ]; field_simp [hM.ne']
    have hquad' : c * ∑ r, (q r - p r) ^ 2 ≤ constrainedHessianQuad a p (q - p) :=
      hcoerc (q - p) (by simp [Finset.sum_sub_distrib, hqmem.2, hpmem.2])
    have hlow' : -∑ i, |q i - p i| ^ 3 / p i ^ 2 ≤
        separableFreeEnergy a w q - separableFreeEnergy a w p -
          1 / 2 * constrainedHessianQuad a p (q - p) := (abs_le.mp hrem).1
    have hc4 : 0 < c / 4 * ∑ r, (q r - p r) ^ 2 := mul_pos (div_pos hc (by norm_num)) hsum_v2_pos
    linarith
  refine ⟨?_, hstrict⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  rw [eventually_nhdsWithin_iff] at hstrict
  filter_upwards [hstrict] with q hq hqmem
  by_cases hqp : q = p <;> [exact hqp ▸ le_rfl; exact (hq ⟨hqmem, hqp⟩).le]

private lemma not_isLocalMinOn_of_exists_hessian_neg {a w p : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hp : IsSimplexStationary (separableFreeEnergy a w) p) {v : Fin 3 → ℝ}
    (hv_sum : ∑ r, v r = 0) (hv_neg : constrainedHessianQuad a p v < 0) :
    ¬ IsLocalMinOn (separableFreeEnergy a w) openSimplex3 p := by
  intro hmin; obtain ⟨hpmem, lam, hlam⟩ := (isSimplexStationary_separableFreeEnergy_iff hw).mp hp
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ p + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = p := by simp [γ]
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  have hpull := (hγ0 ▸ hγ_cont.tendsto 0).eventually hmin
  have hclose : ∀ r : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ), |t * v r| ≤ p r / 2 := fun r ↦
    (((continuous_id.mul continuous_const).abs).continuousAt.eventually_mem
      (Iio_mem_nhds (by simpa using half_pos (hpmem.1 r)))).mono fun _ ↦ le_of_lt
  let R : ℝ := ∑ r : Fin 3, |v r| ^ 3 / p r ^ 2
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * R < -(constrainedHessianQuad a p v) / 4 := by
    have hpos : 0 < -(constrainedHessianQuad a p v) / 4 :=
      div_pos (neg_pos.mpr hv_neg) (by norm_num)
    exact (continuous_abs.mul continuous_const).continuousAt.eventually_mem
      (Iio_mem_nhds (by simpa using hpos))
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hpull.and ((Filter.eventually_all.mpr hclose).and hsmall))
  let t : ℝ := ε / 2; have ht_pos : 0 < t := half_pos hε
  obtain ⟨hmin_t, hclose_t, hsmall_t⟩ :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hε)
  have hγt_mem : γ t ∈ openSimplex3 := by
    refine ⟨fun r ↦ ?_, by simp [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hpmem.2, hv_sum]⟩
    have hc := (abs_le.mp (hclose_t r)).1
    dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hpmem.1 r]
  have hquad_scale :
      constrainedHessianQuad a p (γ t - p) = t ^ 2 * constrainedHessianQuad a p v := by
    rw [show γ t - p = t • v by ext r; simp [γ], constrainedHessianQuad_def,
      constrainedHessianQuad_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [smul_eq_mul]; ring
  have hrem := abs_separableFreeEnergy_sub_quad_le hw hpmem hγt_mem hlam fun r ↦ by
    simpa [γ] using hclose_t r
  have hcub_scale : ∑ r : Fin 3, |γ t r - p r| ^ 3 / p r ^ 2 = t ^ 2 * (|t| * R) := by
    dsimp only [R, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_sub_cancel_left, abs_mul, mul_pow, abs_of_pos ht_pos]; ring
  rw [hquad_scale, hcub_scale] at hrem
  have hup := (abs_le.mp hrem).2; have hle := hmin_t hγt_mem
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos; nlinarith

private lemma coordLower_and_slope_of_hessian_pos {a₀ w₀ lam p₀ : ℝ} (hw : 0 < w₀) (hp : 0 < p₀)
    (heq : Real.log (p₀ / w₀) - a₀ * p₀ + a₀ / 2 = lam) (hh : 0 < p₀⁻¹ - a₀) :
    (0 < a₀ → lam < coordBarrier a₀ w₀) ∧
      p₀ = coordLower a₀ w₀ lam ∧ (p₀⁻¹ - a₀)⁻¹ = coordSlopeLower a₀ w₀ lam := by
  have hap : a₀ * p₀ < 1 := by
    have hmul := mul_lt_mul_of_pos_right hh hp
    rw [zero_mul, sub_mul, inv_mul_cancel₀ hp.ne'] at hmul; linarith
  have hbar_and_eq : (0 < a₀ → lam < coordBarrier a₀ w₀) ∧ p₀ = coordLower a₀ w₀ lam := by
    rcases lt_or_ge 0 a₀ with ha | ha
    · have hle := le_of_not_gt fun hgt ↦ not_coord_eq_of_pos_of_gt ha hw hgt hp heq
      have hlt : lam < coordBarrier a₀ w₀ := hle.lt_of_ne fun h_eq ↦ by
        rw [h_eq] at heq; rw [(coord_eq_iff_of_pos_of_eq ha hw).mp ⟨hp, heq⟩,
          mul_inv_cancel₀ ha.ne'] at hap; exact lt_irrefl 1 hap
      refine ⟨fun _ ↦ hlt, ?_⟩
      rcases (coord_eq_iff_of_pos_of_lt ha hw hlt).mp ⟨hp, heq⟩ with hl | hu
      · exact hl
      · exfalso; have hmul := mul_lt_mul_of_pos_left (hu ▸ inv_lt_coordUpper ha (w := w₀) hlt) ha
        rw [mul_inv_cancel₀ ha.ne'] at hmul; linarith
    · exact ⟨fun hpos ↦ (ha.not_gt hpos).elim, (coord_eq_iff_of_nonpos ha hw).mp ⟨hp, heq⟩⟩
  refine ⟨hbar_and_eq.1, hbar_and_eq.2, ?_⟩
  have h1 : 1 - a₀ * p₀ ≠ 0 := by linarith
  rw [coordSlopeLower_def, coordZLower_def, ← hbar_and_eq.2]; field_simp [hp.ne', h1, hh.ne']

private lemma coordUpper_and_slope_of_hessian_neg {a₀ w₀ lam p₀ : ℝ} (hw : 0 < w₀) (hp : 0 < p₀)
    (heq : Real.log (p₀ / w₀) - a₀ * p₀ + a₀ / 2 = lam) (hh : p₀⁻¹ - a₀ < 0) :
    0 < a₀ ∧ lam < coordBarrier a₀ w₀ ∧
      p₀ = coordUpper a₀ w₀ lam ∧ (p₀⁻¹ - a₀)⁻¹ = coordSlopeUpper a₀ w₀ lam := by
  have ha : 0 < a₀ := lt_trans (inv_pos.mpr hp) (sub_neg.mp hh)
  have hap : 1 < a₀ * p₀ := by
    have hmul := mul_lt_mul_of_pos_right hh hp
    rw [zero_mul, sub_mul, inv_mul_cancel₀ hp.ne'] at hmul; linarith
  have hle := le_of_not_gt fun hgt ↦ not_coord_eq_of_pos_of_gt ha hw hgt hp heq
  have hlt : lam < coordBarrier a₀ w₀ := hle.lt_of_ne fun h_eq ↦ by
    rw [h_eq] at heq; rw [(coord_eq_iff_of_pos_of_eq ha hw).mp ⟨hp, heq⟩,
      mul_inv_cancel₀ ha.ne'] at hap; exact lt_irrefl 1 hap
  have hu : p₀ = coordUpper a₀ w₀ lam := by
    rcases (coord_eq_iff_of_pos_of_lt ha hw hlt).mp ⟨hp, heq⟩ with hl | hu
    · exfalso; have hmul := mul_lt_mul_of_pos_left (hl ▸ coordLower_lt_inv ha (w := w₀) hlt) ha
      rw [mul_inv_cancel₀ ha.ne'] at hmul; linarith
    · exact hu
  have h1 : 1 - a₀ * p₀ ≠ 0 := by linarith
  refine ⟨ha, hlt, hu, ?_⟩
  rw [coordSlopeUpper_def, coordZUpper_def, ← hu]; field_simp [hp.ne', h1, hh.ne']

/-- **Scalar minimum criterion (all-lower regime)**: if $h_i(p) > 0$ for every $i$, then every
coordinate lies on `coordLower`, `constrainedHessianQuad` is positive definite on
$\{ v : \sum_r v_r = 0 \}$, and `p` is a strict local minimum of `separableFreeEnergy a w` on
`openSimplex3`. -/
theorem isLocalMinOn_separableFreeEnergy_of_coordHessianDiag_pos {a w p : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (hp : p ∈ openSimplex3) {lam : ℝ}
    (hlam : ∀ i, Real.log (p i / w i) - a i * p i + a i / 2 = lam)
    (hpos : ∀ i, 0 < coordHessianDiag a p i) :
    (∀ i, p i = coordLower (a i) (w i) lam) ∧
      (∀ i, (coordHessianDiag a p i)⁻¹ = coordSlopeLower (a i) (w i) lam) ∧
      (∀ v : Fin 3 → ℝ, (∑ r, v r = 0) → v ≠ 0 → 0 < constrainedHessianQuad a p v) ∧
      IsLocalMinOn (separableFreeEnergy a w) openSimplex3 p ∧
      ∀ᶠ q in 𝓝[openSimplex3 \ {p}] p,
        separableFreeEnergy a w p < separableFreeEnergy a w q := by
  have hbr := fun i ↦ coordLower_and_slope_of_hessian_pos (hw i) (hp.1 i) (hlam i) (hpos i)
  let c : ℝ := min (coordHessianDiag a p 0) (min (coordHessianDiag a p 1) (coordHessianDiag a p 2))
  have hc : 0 < c := lt_min (hpos 0) (lt_min (hpos 1) (hpos 2))
  have hcle : ∀ r : Fin 3, c ≤ coordHessianDiag a p r := fun r ↦ by
    fin_cases r <;> [exact min_le_left _ _; exact (min_le_right _ _).trans (min_le_left _ _);
      exact (min_le_right _ _).trans (min_le_right _ _)]
  have hcoerc : ∀ v : Fin 3 → ℝ, (∑ r, v r = 0) →
      c * ∑ r, v r ^ 2 ≤ constrainedHessianQuad a p v := fun v _ ↦ by
    rw [constrainedHessianQuad_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hcle r) (sq_nonneg _)
  have hstat := (isSimplexStationary_separableFreeEnergy_iff hw).mpr ⟨hp, lam, hlam⟩
  have hpd : ∀ v : Fin 3 → ℝ, (∑ r, v r = 0) → v ≠ 0 → 0 < constrainedHessianQuad a p v := by
    intro v hv_sum hv_ne; obtain ⟨r, hr⟩ := not_forall.mp fun hall ↦ hv_ne (funext hall)
    exact lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le (sq_pos_of_ne_zero hr)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ r)))) (hcoerc v hv_sum)
  exact ⟨fun i ↦ (hbr i).2.1, fun i ↦ (hbr i).2.2, hpd,
    strictLocalMinOn_of_coercive_hessian hw hstat hc hcoerc⟩

/-- **Scalar minimum criterion (two-negative regime)**: if $h_i(p) < 0$ and $h_j(p) < 0$ for two
distinct indices $i \ne j$, then `p` is not a local minimum of `separableFreeEnergy a w` on
`openSimplex3`. -/
theorem not_isLocalMinOn_separableFreeEnergy_of_two_coordHessianDiag_neg {a w p : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (hp : IsSimplexStationary (separableFreeEnergy a w) p)
    (hneg : ∃ i j : Fin 3, i ≠ j ∧ coordHessianDiag a p i < 0 ∧ coordHessianDiag a p j < 0) :
    ¬ IsLocalMinOn (separableFreeEnergy a w) openSimplex3 p := by
  obtain ⟨i, j, hij, hi, hj⟩ := hneg
  let v : Fin 3 → ℝ := fun r ↦ (if r = i then 1 else 0) - (if r = j then 1 else 0)
  have hv_neg : constrainedHessianQuad a p v < 0 := by
    have hval : constrainedHessianQuad a p v = coordHessianDiag a p i + coordHessianDiag a p j := by
      rw [constrainedHessianQuad_def, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;> (dsimp [v]; ring)
    linarith
  exact not_isLocalMinOn_of_exists_hessian_neg hw hp (by simp [v, Finset.sum_sub_distrib]) hv_neg

/-- **Branch identification in the unique-negative regime**: if $h_i(p) < 0$ and $h_j(p) > 0$ for
all $j \ne i$, then $a_i > 0$, $\lambda < \eta_i$, coordinate $i$ lies on `coordUpper` with slope
`coordSlopeUpper`, and every coordinate $j \ne i$ lies on `coordLower` with slope
`coordSlopeLower`. -/
theorem coordUpper_and_coordLower_of_unique_coordHessianDiag_neg {a w p : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (hp : p ∈ openSimplex3) {lam : ℝ}
    (hlam : ∀ r, Real.log (p r / w r) - a r * p r + a r / 2 = lam) {i : Fin 3}
    (hi : coordHessianDiag a p i < 0) (hj : ∀ j, j ≠ i → 0 < coordHessianDiag a p j) :
    0 < a i ∧ lam < coordBarrier (a i) (w i) ∧ p i = coordUpper (a i) (w i) lam ∧
      (∀ j, j ≠ i → (0 < a j → lam < coordBarrier (a j) (w j)) ∧
        p j = coordLower (a j) (w j) lam) ∧
      (coordHessianDiag a p i)⁻¹ = coordSlopeUpper (a i) (w i) lam ∧
      ∀ j, j ≠ i → (coordHessianDiag a p j)⁻¹ = coordSlopeLower (a j) (w j) lam := by
  obtain ⟨hai, hlami, hpi, hsl_i⟩ :=
    coordUpper_and_slope_of_hessian_neg (hw i) (hp.1 i) (hlam i) hi
  have hj_all := fun j (hji : j ≠ i) ↦
    coordLower_and_slope_of_hessian_pos (hw j) (hp.1 j) (hlam j) (hj j hji)
  exact ⟨hai, hlami, hpi, fun j hji ↦ ⟨(hj_all j hji).1, (hj_all j hji).2.1⟩, hsl_i,
    fun j hji ↦ (hj_all j hji).2.2⟩

private lemma otherIndices_ne (i : Fin 3) :
    i ≠ (otherIndices i).1 ∧ i ≠ (otherIndices i).2 ∧ (otherIndices i).1 ≠ (otherIndices i).2 := by
  fin_cases i <;> decide
private lemma sum_fin3_perm (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : ∑ r : Fin 3, f r = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
private lemma quad_2d_perm {h : Fin 3 → ℝ} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {v : Fin 3 → ℝ} (hv : ∑ r, v r = 0) :
    ∑ r, h r * v r ^ 2 =
      (h i + h j) * v j ^ 2 + 2 * h i * v j * v k + (h i + h k) * v k ^ 2 := by
  rw [sum_fin3_perm (fun r ↦ h r * v r ^ 2) hij hik hjk]
  have hsum : v i + v j + v k = 0 := by rw [← sum_fin3_perm v hij hik hjk]; exact hv
  rw [show v i = -(v j + v k) by linarith]; ring
private lemma sum_inv_mul_prod_perm {h : Fin 3 → ℝ} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : h i ≠ 0) (hj : h j ≠ 0) (hk : h k ≠ 0) :
    h i * h j + h j * h k + h k * h i = (h i * h j * h k) * ∑ r : Fin 3, (h r)⁻¹ := by
  rw [sum_fin3_perm (fun r ↦ (h r)⁻¹) hij hik hjk]; field_simp [hi, hj, hk]; ring
private lemma quad_eval_perm {h : Fin 3 → ℝ} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (vi vj vk : ℝ) :
    let v : Fin 3 → ℝ := fun r ↦ if r = i then vi else if r = j then vj else vk
    ∑ r, h r * v r ^ 2 = h i * vi ^ 2 + h j * vj ^ 2 + h k * vk ^ 2 := by
  intro v; rw [sum_fin3_perm (fun r ↦ h r * v r ^ 2) hij hik hjk]
  simp [v, hij.symm, hik.symm, hjk.symm]
private lemma sum_eval_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (vi vj vk : ℝ) :
    ∑ r : Fin 3, (if r = i then vi else if r = j then vj else vk) = vi + vj + vk := by
  rw [sum_fin3_perm (fun r ↦ if r = i then vi else if r = j then vj else vk) hij hik hjk]
  simp [hij.symm, hik.symm, hjk.symm]

private lemma coercive_of_unique_neg_of_sum_inv_neg {a p : Fin 3 → ℝ} {i : Fin 3}
    (hi : coordHessianDiag a p i < 0) (hj_pos : ∀ j, j ≠ i → 0 < coordHessianDiag a p j)
    (hsum_neg : ∑ r : Fin 3, (coordHessianDiag a p r)⁻¹ < 0) :
    ∃ c > 0, ∀ v : Fin 3 → ℝ, (∑ r, v r = 0) →
      c * ∑ r, v r ^ 2 ≤ constrainedHessianQuad a p v := by
  obtain ⟨hij, hik, hjk⟩ := otherIndices_ne i
  set j := (otherIndices i).1; set k := (otherIndices i).2; set h := coordHessianDiag a p
  have hj := hj_pos j hij.symm; have hk := hj_pos k hik.symm
  have hD : 0 < h i * h j + h j * h k + h k * h i := by
    rw [sum_inv_mul_prod_perm hij hik hjk hi.ne hj.ne' hk.ne']
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hi hj) hk) hsum_neg
  let D : ℝ := h i * h j + h j * h k + h k * h i; let T : ℝ := (h i + h j) + (h i + h k)
  have hT : 0 < T := add_pos (by nlinarith [mul_neg_of_neg_of_pos hi hj])
    (by nlinarith [mul_neg_of_neg_of_pos hi hk])
  let ε : ℝ := D / (2 * T); have hε : 0 < ε := div_pos hD (by positivity)
  have hdet_ε : (h i + h j - ε) * (h i + h k - ε) - h i ^ 2 = D / 2 + ε ^ 2 := by
    have hmul : 2 * T * ε = D := by dsimp only [ε]; field_simp [hT.ne']
    dsimp only [D, T] at hmul ⊢; nlinarith
  have ha_ε : 0 < h i + h j - ε := by
    by_contra hle; push Not at hle
    have hprod_pos : 0 < (h i + h j - ε) * (h i + h k - ε) := by
      nlinarith [sq_nonneg (h i), sq_nonneg ε]
    have hb_neg : h i + h k - ε < 0 := by nlinarith
    have hDT : D < T ^ 2 := by
      dsimp only [D, T]; nlinarith [sq_pos_of_neg hi, sq_nonneg (h j - h k)]
    have h2ε : 2 * ε < T := by
      dsimp only [ε]; rw [show 2 * (D / (2 * T)) = D / T by field_simp [hT.ne'], div_lt_iff₀ hT]
      nlinarith
    dsimp only [T] at h2ε; linarith
  refine ⟨ε / 3, by positivity, fun v hv ↦ ?_⟩
  have hq : constrainedHessianQuad a p v - ε * (v j ^ 2 + v k ^ 2) =
      ((h i + h j - ε) * v j + h i * v k) ^ 2 / (h i + h j - ε) +
        (D / 2 + ε ^ 2) / (h i + h j - ε) * v k ^ 2 := by
    rw [constrainedHessianQuad_def, quad_2d_perm hij hik hjk hv, ← hdet_ε]
    field_simp [ha_ε.ne']; ring
  have hq_nn : 0 ≤ constrainedHessianQuad a p v - ε * (v j ^ 2 + v k ^ 2) := by rw [hq]; positivity
  have hv_sum : v i + v j + v k = 0 := by rw [← sum_fin3_perm v hij hik hjk]; exact hv
  have hsum_v2 : ∑ r : Fin 3, v r ^ 2 = v i ^ 2 + v j ^ 2 + v k ^ 2 :=
    sum_fin3_perm (fun r ↦ v r ^ 2) hij hik hjk
  have hv_eq : v i = -(v j + v k) := by linarith
  have h3 : ∑ r : Fin 3, v r ^ 2 ≤ 3 * (v j ^ 2 + v k ^ 2) := by
    rw [hsum_v2, hv_eq]; nlinarith [sq_nonneg (v j - v k)]
  nlinarith

/-- **Scalar minimum criterion (unique-negative Hessian equivalence)**: when $h_i(p) < 0$ and
$h_j(p) > 0$ for all $j \ne i$, `constrainedHessianQuad a p` is positive definite on
$\{ v : \sum_r v_r = 0 \}$ if and only if $\sum_{r=0}^2 h_r(p)^{-1} < 0$. -/
theorem posDef_constrainedHessianQuad_iff_sum_inv_neg {a p : Fin 3 → ℝ} {i : Fin 3}
    (hi : coordHessianDiag a p i < 0) (hj_pos : ∀ j, j ≠ i → 0 < coordHessianDiag a p j) :
    (∀ v : Fin 3 → ℝ, (∑ r, v r = 0) → v ≠ 0 → 0 < constrainedHessianQuad a p v) ↔
      ∑ r : Fin 3, (coordHessianDiag a p r)⁻¹ < 0 := by
  refine ⟨fun hpd ↦ ?_, fun hsum_neg ↦ ?_⟩
  · by_contra hge; push Not at hge
    obtain ⟨hij, hik, hjk⟩ := otherIndices_ne i
    set j := (otherIndices i).1; set k := (otherIndices i).2; set h := coordHessianDiag a p
    have hj := hj_pos j hij.symm; have hk := hj_pos k hik.symm
    have hD_le : h i * h j + h j * h k + h k * h i ≤ 0 := by
      rw [sum_inv_mul_prod_perm hij hik hjk hi.ne hj.ne' hk.ne']
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hi hj) hk).le hge
    by_cases hik_le : h i + h k ≤ 0
    · let v : Fin 3 → ℝ := fun r ↦ if r = i then -1 else if r = j then 0 else 1
      have hqv : constrainedHessianQuad a p v = h i + h k := by
        rw [constrainedHessianQuad_def, quad_eval_perm hij hik hjk]; ring
      linarith [hpd v (by rw [sum_eval_perm hij hik hjk]; ring)
        (fun hv0 ↦ by have := congrFun hv0 i; simp [v] at this)]
    · push Not at hik_le
      let v : Fin 3 → ℝ := fun r ↦ if r = i then -h k else if r = j then h i + h k else -h i
      have hqv : constrainedHessianQuad a p v =
          (h i + h k) * (h i * h j + h j * h k + h k * h i) := by
        rw [constrainedHessianQuad_def, quad_eval_perm hij hik hjk]; ring
      have hle0 := mul_nonpos_of_nonneg_of_nonpos hik_le.le hD_le
      linarith [hpd v (by rw [sum_eval_perm hij hik hjk]; ring)
        (fun hv0 ↦ by have := congrFun hv0 i; simp [v] at this; linarith)]
  · obtain ⟨c, hc, hcoerc⟩ := coercive_of_unique_neg_of_sum_inv_neg hi hj_pos hsum_neg
    intro v hv_sum hv_ne; obtain ⟨r, hr⟩ := not_forall.mp fun hall ↦ hv_ne (funext hall)
    exact lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le (sq_pos_of_ne_zero hr)
      (Finset.single_le_sum (fun s _ ↦ sq_nonneg _) (Finset.mem_univ r)))) (hcoerc v hv_sum)

/-- **Scalar minimum criterion (unique-negative sufficient condition)**: at a constrained-stationary
point `p` with $h_i(p) < 0$, $h_j(p) > 0$ ($j \ne i$), and $\sum_{r=0}^2 h_r(p)^{-1} < 0$, `p` is
a strict local minimum of `separableFreeEnergy a w` on `openSimplex3`. -/
theorem isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_neg {a w p : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (hp : IsSimplexStationary (separableFreeEnergy a w) p) {i : Fin 3}
    (hi : coordHessianDiag a p i < 0) (hj_pos : ∀ j, j ≠ i → 0 < coordHessianDiag a p j)
    (hsum_neg : ∑ r : Fin 3, (coordHessianDiag a p r)⁻¹ < 0) :
    IsLocalMinOn (separableFreeEnergy a w) openSimplex3 p ∧
      ∀ᶠ q in 𝓝[openSimplex3 \ {p}] p,
        separableFreeEnergy a w p < separableFreeEnergy a w q := by
  obtain ⟨c, hc, hcoerc⟩ := coercive_of_unique_neg_of_sum_inv_neg hi hj_pos hsum_neg
  exact strictLocalMinOn_of_coercive_hessian hw hp hc hcoerc

/-- **Scalar minimum criterion (unique-negative saddle condition)**: at a constrained-stationary
point `p` with $h_i(p) < 0$, $h_j(p) > 0$ ($j \ne i$), and $0 < \sum_{r=0}^2 h_r(p)^{-1}$, `p` is
not a local minimum of `separableFreeEnergy a w` on `openSimplex3`. -/
theorem not_isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_pos {a w p : Fin 3 → ℝ}
    (hw : ∀ r, 0 < w r) (hp : IsSimplexStationary (separableFreeEnergy a w) p) {i : Fin 3}
    (hi : coordHessianDiag a p i < 0) (hj_pos : ∀ j, j ≠ i → 0 < coordHessianDiag a p j)
    (hsum_pos : 0 < ∑ r : Fin 3, (coordHessianDiag a p r)⁻¹) :
    ¬ IsLocalMinOn (separableFreeEnergy a w) openSimplex3 p := by
  obtain ⟨hij, hik, hjk⟩ := otherIndices_ne i
  set j := (otherIndices i).1; set k := (otherIndices i).2; set h := coordHessianDiag a p
  have hj := hj_pos j hij.symm; have hk := hj_pos k hik.symm
  have hD_neg : h i * h j + h j * h k + h k * h i < 0 := by
    rw [sum_inv_mul_prod_perm hij hik hjk hi.ne hj.ne' hk.ne']
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hi hj) hk) hsum_pos
  rcases lt_trichotomy (h i + h k) 0 with hik_neg | hik_zero | hik_pos
  · let v : Fin 3 → ℝ := fun r ↦ if r = i then -1 else if r = j then 0 else 1
    have hqv : constrainedHessianQuad a p v = h i + h k := by
      rw [constrainedHessianQuad_def, quad_eval_perm hij hik hjk (-1 : ℝ) 0 1]; ring
    exact not_isLocalMinOn_of_exists_hessian_neg hw hp
      (by rw [sum_eval_perm hij hik hjk (-1 : ℝ) 0 1]; ring) (hqv ▸ hik_neg)
  · let t : ℝ := (h i + h j + 1) / (-2 * h i)
    let v : Fin 3 → ℝ := fun r ↦ if r = i then -(1 + t) else if r = j then 1 else t
    have hqv : constrainedHessianQuad a p v = (h i + h j) + 2 * h i * t + (h i + h k) * t ^ 2 := by
      rw [constrainedHessianQuad_def, quad_eval_perm hij hik hjk (-(1 + t)) 1 t]; ring
    have ht_eq : 2 * h i * t = -(h i + h j + 1) := by dsimp only [t]; field_simp [hi.ne]
    exact not_isLocalMinOn_of_exists_hessian_neg hw hp
      (by rw [sum_eval_perm hij hik hjk (-(1 + t)) 1 t]; ring)
      (by rw [hqv, hik_zero, zero_mul, add_zero, ht_eq]; linarith)
  · let v : Fin 3 → ℝ := fun r ↦ if r = i then -h k else if r = j then h i + h k else -h i
    have hqv : constrainedHessianQuad a p v =
        (h i + h k) * (h i * h j + h j * h k + h k * h i) := by
      rw [constrainedHessianQuad_def, quad_eval_perm hij hik hjk (-h k) (h i + h k) (-h i)]; ring
    exact not_isLocalMinOn_of_exists_hessian_neg hw hp
      (by rw [sum_eval_perm hij hik hjk (-h k) (h i + h k) (-h i)]; ring)
      (hqv ▸ mul_neg_of_pos_of_neg hik_pos hD_neg)

/-! ### 3. Two Strict Minima on the Same Upper Branch (Proposition 11) -/

/-- Planar component means $\mu_0 = (\sqrt{6 \log 2}, 0)$, $\mu_1 = (0, \sqrt{\log 2})$, and
$\mu_2 = (0, -\sqrt{\log 2})$ realizing two strict minima on the same upper branch. -/
noncomputable def twoOnOneMeans : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[√(6 * Real.log 2), 0]
  | 1 => !₂[0, √(Real.log 2)]
  | 2 => !₂[0, -√(Real.log 2)]
@[simp, grind =] theorem twoOnOneMeans_zero : twoOnOneMeans 0 = !₂[√(6 * Real.log 2), 0] := rfl
@[simp, grind =] theorem twoOnOneMeans_one : twoOnOneMeans 1 = !₂[0, √(Real.log 2)] := rfl
@[simp, grind =] theorem twoOnOneMeans_two : twoOnOneMeans 2 = !₂[0, -√(Real.log 2)] := rfl

/-- Mixture weights $(w_0, w_1, w_2) = (\sqrt{2}, 1, 1) / (2 + \sqrt{2})$. -/
noncomputable def twoOnOneWeights : Fin 3 → ℝ :=
  ![√2 / (2 + √2), 1 / (2 + √2), 1 / (2 + √2)]
theorem twoOnOneWeights_def :
    twoOnOneWeights = ![√2 / (2 + √2), 1 / (2 + √2), 1 / (2 + √2)] := rfl
@[simp, grind =] theorem twoOnOneWeights_zero : twoOnOneWeights 0 = √2 / (2 + √2) := rfl
@[simp, grind =] theorem twoOnOneWeights_one : twoOnOneWeights 1 = 1 / (2 + √2) := rfl
@[simp, grind =] theorem twoOnOneWeights_two : twoOnOneWeights 2 = 1 / (2 + √2) := rfl

/-- All three entries of `twoOnOneWeights` are strictly positive. -/
theorem twoOnOneWeights_pos : ∀ i, 0 < twoOnOneWeights i := fun i ↦ by
  fin_cases i <;> [exact div_pos (Real.sqrt_pos.mpr zero_lt_two) (by positivity);
    exact div_pos zero_lt_one (by positivity); exact div_pos zero_lt_one (by positivity)]

/-- The entries of `twoOnOneWeights` sum to $1$. -/
theorem sum_twoOnOneWeights : ∑ i, twoOnOneWeights i = 1 := by
  have hden : (2 : ℝ) + √2 ≠ 0 := by positivity
  rw [Fin.sum_univ_three]; simp; field_simp [hden]; ring

private lemma inner_fin2_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Separable vertex coefficients of `twoOnOneMeans`:
$(a_0, a_1, a_2) = (5 \log 2, 2 \log 2, 2 \log 2)$. -/
theorem vertexCoeff_twoOnOneMeans :
    vertexCoeff twoOnOneMeans = ![5 * Real.log 2, 2 * Real.log 2, 2 * Real.log 2] := by
  have hsq6 : √(6 * Real.log 2) * √(6 * Real.log 2) = 6 * Real.log 2 :=
    Real.mul_self_sqrt (by positivity)
  have hsq1 : √(Real.log 2) * √(Real.log 2) = Real.log 2 :=
    Real.mul_self_sqrt (Real.log_nonneg (by norm_num))
  have h0 : vertexCoeff twoOnOneMeans 0 = 5 * Real.log 2 := by
    rw [vertexCoeff_eq_inner twoOnOneMeans (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2), inner_fin2_apply]
    simp only [PiLp.sub_apply, twoOnOneMeans_zero, twoOnOneMeans_one, twoOnOneMeans_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination hsq6 - hsq1
  have h1 : vertexCoeff twoOnOneMeans 1 = 2 * Real.log 2 := by
    rw [vertexCoeff_eq_inner twoOnOneMeans (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0), inner_fin2_apply]
    simp only [PiLp.sub_apply, twoOnOneMeans_zero, twoOnOneMeans_one, twoOnOneMeans_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination 2 * hsq1
  have h2 : vertexCoeff twoOnOneMeans 2 = 2 * Real.log 2 := by
    rw [vertexCoeff_eq_inner twoOnOneMeans (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1), inner_fin2_apply]
    simp only [PiLp.sub_apply, twoOnOneMeans_zero, twoOnOneMeans_one, twoOnOneMeans_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination 2 * hsq1
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

/-- The means `twoOnOneMeans` form an acute Euclidean triangle. -/
theorem isAcuteTriangle_twoOnOneMeans : IsAcuteTriangle twoOnOneMeans := by
  rw [isAcuteTriangle_iff_vertexCoeff, vertexCoeff_twoOnOneMeans]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro i; fin_cases i <;> exact mul_pos (by norm_num) hlog

private lemma strict_min_twoOnOne_at {p : Fin 3 → ℝ} (hp : p ∈ openSimplex3)
    (hstat : IsSimplexStationary
      (separableFreeEnergy (vertexCoeff twoOnOneMeans) twoOnOneWeights) p)
    (hh0 : coordHessianDiag (vertexCoeff twoOnOneMeans) p 0 < 0)
    (hh1 : 0 < coordHessianDiag (vertexCoeff twoOnOneMeans) p 1)
    (hh2 : 0 < coordHessianDiag (vertexCoeff twoOnOneMeans) p 2)
    (hdet : 0 < coordHessianDiag (vertexCoeff twoOnOneMeans) p 0 *
        coordHessianDiag (vertexCoeff twoOnOneMeans) p 1 +
      coordHessianDiag (vertexCoeff twoOnOneMeans) p 1 *
        coordHessianDiag (vertexCoeff twoOnOneMeans) p 2 +
      coordHessianDiag (vertexCoeff twoOnOneMeans) p 2 *
        coordHessianDiag (vertexCoeff twoOnOneMeans) p 0) :
    IsSimplexStationary (freeEnergy twoOnOneMeans twoOnOneWeights) p ∧
      (∀ v : Fin 3 → ℝ, (∑ r, v r = 0) → v ≠ 0 →
        0 < constrainedHessianQuad (vertexCoeff twoOnOneMeans) p v) ∧
      IsLocalMinOn (freeEnergy twoOnOneMeans twoOnOneWeights) openSimplex3 p ∧
      (∀ᶠ q in 𝓝[openSimplex3 \ {p}] p,
        freeEnergy twoOnOneMeans twoOnOneWeights p <
          freeEnergy twoOnOneMeans twoOnOneWeights q) ∧
      barMu twoOnOneMeans p ∈
        modes (homoscedasticThreeMixture 1 twoOnOneMeans twoOnOneWeights) := by
  have hj : ∀ j : Fin 3, j ≠ 0 → 0 < coordHessianDiag (vertexCoeff twoOnOneMeans) p j :=
    fun j hj0 ↦ by fin_cases j <;> [exact (hj0 rfl).elim; exact hh1; exact hh2]
  have hsum_neg : ∑ r : Fin 3, (coordHessianDiag (vertexCoeff twoOnOneMeans) p r)⁻¹ < 0 := by
    have hprod_neg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hh0 hh1) hh2
    rw [sum_inv_mul_prod_perm (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2) hh0.ne hh1.ne' hh2.ne'] at hdet; nlinarith
  obtain ⟨hmin_sep, hstrict_sep⟩ :=
    isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_neg twoOnOneWeights_pos hstat hh0
      hj hsum_neg
  have hstat_fe :=
    (isSimplexStationary_freeEnergy_iff_separableFreeEnergy twoOnOneMeans twoOnOneWeights p).mpr
      hstat
  have hmin_fe := (isLocalMinOn_freeEnergy_openSimplex3_iff_separableFreeEnergy twoOnOneMeans
    twoOnOneWeights p).mpr hmin_sep
  have hstrict_fe : ∀ᶠ q in 𝓝[openSimplex3 \ {p}] p,
      freeEnergy twoOnOneMeans twoOnOneWeights p <
        freeEnergy twoOnOneMeans twoOnOneWeights q := by
    rw [eventually_nhdsWithin_iff] at hstrict_sep ⊢
    filter_upwards [hstrict_sep] with q hq hqmem
    rw [freeEnergy_eq_separableFreeEnergy twoOnOneMeans twoOnOneWeights hp.2,
      freeEnergy_eq_separableFreeEnergy twoOnOneMeans twoOnOneWeights hqmem.1.2]
    exact hq hqmem
  exact ⟨hstat_fe, (posDef_constrainedHessianQuad_iff_sum_inv_neg hh0 hj).mpr hsum_neg,
    hmin_fe, hstrict_fe, mem_modes_iff.mpr <| (isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax
      twoOnOneMeans twoOnOneWeights_pos hstat_fe).mp hmin_fe⟩

/-- **Proposition 11 (Two minima on the same upper branch)**: `(1/3, 1/3, 1/3)` and
`(2/3, 1/6, 1/6)` are two distinct points in `openSimplex3` that are both nondegenerate strict
local minima of `freeEnergy twoOnOneMeans twoOnOneWeights` with branch-sign pattern $(-, +, +)$,
corresponding to two distinct modes $(\sqrt{6 \log 2} / 3, 0)$ and $(2 \sqrt{6 \log 2} / 3, 0)$ of
the acute-triangle mixture `homoscedasticThreeMixture 1 twoOnOneMeans twoOnOneWeights`. -/
theorem exists_two_minima_same_upper_branch :
    let p₀ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let p₁ : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]
    let a := vertexCoeff twoOnOneMeans
    p₀ ∈ openSimplex3 ∧ p₁ ∈ openSimplex3 ∧ p₀ ≠ p₁ ∧
      (∀ p ∈ ({p₀, p₁} : Set (Fin 3 → ℝ)),
        IsSimplexStationary (freeEnergy twoOnOneMeans twoOnOneWeights) p ∧
        coordHessianDiag a p 0 < 0 ∧ 0 < coordHessianDiag a p 1 ∧ 0 < coordHessianDiag a p 2 ∧
        (∀ v : Fin 3 → ℝ, (∑ r, v r = 0) → v ≠ 0 → 0 < constrainedHessianQuad a p v) ∧
        IsLocalMinOn (freeEnergy twoOnOneMeans twoOnOneWeights) openSimplex3 p ∧
        (∀ᶠ q in 𝓝[openSimplex3 \ {p}] p,
          freeEnergy twoOnOneMeans twoOnOneWeights p <
            freeEnergy twoOnOneMeans twoOnOneWeights q)) ∧
      barMu twoOnOneMeans p₀ = !₂[√(6 * Real.log 2) / 3, 0] ∧
      barMu twoOnOneMeans p₁ = !₂[2 * √(6 * Real.log 2) / 3, 0] ∧
      (!₂[√(6 * Real.log 2) / 3, 0] : EuclideanSpace ℝ (Fin 2)) ≠
        !₂[2 * √(6 * Real.log 2) / 3, 0] ∧
      !₂[√(6 * Real.log 2) / 3, 0] ∈
        modes (homoscedasticThreeMixture 1 twoOnOneMeans twoOnOneWeights) ∧
      !₂[2 * √(6 * Real.log 2) / 3, 0] ∈
        modes (homoscedasticThreeMixture 1 twoOnOneMeans twoOnOneWeights) := by
  intro p₀ p₁ a
  have hlog_lo : (2 : ℝ) / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 3 / 4 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hden : 0 < (2 : ℝ) + √2 := by positivity
  have hlog_sqrt2 : Real.log (√2) = Real.log 2 / 2 := Real.log_sqrt zero_le_two
  have hp₀ : p₀ ∈ openSimplex3 := ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], by
    rw [Fin.sum_univ_three]; norm_num [p₀]⟩
  have hp₁ : p₁ ∈ openSimplex3 := ⟨fun i ↦ by fin_cases i <;> norm_num [p₁], by
    rw [Fin.sum_univ_three]; norm_num [p₁]⟩
  have hp_ne : p₀ ≠ p₁ := fun h ↦ by have h0 := congrFun h 0; norm_num [p₀, p₁] at h0
  have ha_eq : a = ![5 * Real.log 2, 2 * Real.log 2, 2 * Real.log 2] := vertexCoeff_twoOnOneMeans
  have hstat₀ : IsSimplexStationary (separableFreeEnergy a twoOnOneWeights) p₀ := by
    rw [isSimplexStationary_separableFreeEnergy_iff twoOnOneWeights_pos]
    refine ⟨hp₀, -Real.log 3 + Real.log (2 + √2) + Real.log 2 / 3, fun i ↦ ?_⟩
    have hw0 : Real.log ((1 / 3 : ℝ) / (√2 / (2 + √2))) =
        -Real.log 3 - Real.log 2 / 2 + Real.log (2 + √2) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_div one_ne_zero (by norm_num),
        Real.log_one, Real.log_div (by positivity) hden.ne', hlog_sqrt2]; ring
    have hw1 : Real.log ((1 / 3 : ℝ) / (1 / (2 + √2))) = -Real.log 3 + Real.log (2 + √2) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_div one_ne_zero (by norm_num),
        Real.log_div one_ne_zero hden.ne', Real.log_one]; ring
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ha_eq, p₀,
      twoOnOneWeights_zero, twoOnOneWeights_one, twoOnOneWeights_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> linarith
  have hstat₁ : IsSimplexStationary (separableFreeEnergy a twoOnOneWeights) p₁ := by
    rw [isSimplexStationary_separableFreeEnergy_iff twoOnOneWeights_pos]
    refine ⟨hp₁, -Real.log 3 + Real.log (2 + √2) - Real.log 2 / 3, fun i ↦ ?_⟩
    have hw0 : Real.log ((2 / 3 : ℝ) / (√2 / (2 + √2))) =
        Real.log 2 / 2 - Real.log 3 + Real.log (2 + √2) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_div two_ne_zero (by norm_num),
        Real.log_div (by positivity) hden.ne', hlog_sqrt2]; ring
    have hw1 : Real.log ((1 / 6 : ℝ) / (1 / (2 + √2))) =
        -Real.log 2 - Real.log 3 + Real.log (2 + √2) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_div one_ne_zero (by norm_num),
        show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num),
        Real.log_div one_ne_zero hden.ne', Real.log_one]; ring
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ha_eq, p₁,
      twoOnOneWeights_zero, twoOnOneWeights_one, twoOnOneWeights_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> linarith
  have hh0₀ : coordHessianDiag a p₀ 0 < 0 := by simp [coordHessianDiag_def, ha_eq, p₀]; linarith
  have hh1₀ : 0 < coordHessianDiag a p₀ 1 := by simp [coordHessianDiag_def, ha_eq, p₀]; linarith
  have hh2₀ : 0 < coordHessianDiag a p₀ 2 := by simp [coordHessianDiag_def, ha_eq, p₀]; linarith
  have hdet₀ : 0 < coordHessianDiag a p₀ 0 * coordHessianDiag a p₀ 1 +
      coordHessianDiag a p₀ 1 * coordHessianDiag a p₀ 2 +
      coordHessianDiag a p₀ 2 * coordHessianDiag a p₀ 0 := by
    simp only [coordHessianDiag_def, ha_eq, p₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hfac : ((1 / 3 : ℝ)⁻¹ - 5 * Real.log 2) * ((1 / 3 : ℝ)⁻¹ - 2 * Real.log 2) +
        ((1 / 3 : ℝ)⁻¹ - 2 * Real.log 2) * ((1 / 3 : ℝ)⁻¹ - 2 * Real.log 2) +
        ((1 / 3 : ℝ)⁻¹ - 2 * Real.log 2) * ((1 / 3 : ℝ)⁻¹ - 5 * Real.log 2) =
        3 * (3 - 2 * Real.log 2) * (3 - 4 * Real.log 2) := by norm_num; ring
    rw [hfac]; nlinarith
  have hh0₁ : coordHessianDiag a p₁ 0 < 0 := by simp [coordHessianDiag_def, ha_eq, p₁]; linarith
  have hh1₁ : 0 < coordHessianDiag a p₁ 1 := by simp [coordHessianDiag_def, ha_eq, p₁]; linarith
  have hh2₁ : 0 < coordHessianDiag a p₁ 2 := by simp [coordHessianDiag_def, ha_eq, p₁]; linarith
  have hdet₁ : 0 < coordHessianDiag a p₁ 0 * coordHessianDiag a p₁ 1 +
      coordHessianDiag a p₁ 1 * coordHessianDiag a p₁ 2 +
      coordHessianDiag a p₁ 2 * coordHessianDiag a p₁ 0 := by
    simp only [coordHessianDiag_def, ha_eq, p₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hfac : ((2 / 3 : ℝ)⁻¹ - 5 * Real.log 2) * ((1 / 6 : ℝ)⁻¹ - 2 * Real.log 2) +
        ((1 / 6 : ℝ)⁻¹ - 2 * Real.log 2) * ((1 / 6 : ℝ)⁻¹ - 2 * Real.log 2) +
        ((1 / 6 : ℝ)⁻¹ - 2 * Real.log 2) * ((2 / 3 : ℝ)⁻¹ - 5 * Real.log 2) =
        3 * (6 - 2 * Real.log 2) * (3 - 4 * Real.log 2) := by norm_num; ring
    rw [hfac]; nlinarith
  obtain ⟨hst₀, hpd₀, hmin₀, hstr₀, hmode₀⟩ :=
    strict_min_twoOnOne_at hp₀ hstat₀ hh0₀ hh1₀ hh2₀ hdet₀
  obtain ⟨hst₁, hpd₁, hmin₁, hstr₁, hmode₁⟩ :=
    strict_min_twoOnOne_at hp₁ hstat₁ hh0₁ hh1₁ hh2₁ hdet₁
  have hbar₀ : barMu twoOnOneMeans p₀ = !₂[√(6 * Real.log 2) / 3, 0] := by
    ext k; fin_cases k <;> [(rw [barMu_apply, Fin.sum_univ_three]; simp [p₀]; ring);
      (rw [barMu_apply, Fin.sum_univ_three]; simp [p₀])]
  have hbar₁ : barMu twoOnOneMeans p₁ = !₂[2 * √(6 * Real.log 2) / 3, 0] := by
    ext k; fin_cases k <;> [(rw [barMu_apply, Fin.sum_univ_three]; simp [p₁]; ring);
      (rw [barMu_apply, Fin.sum_univ_three]; simp [p₁])]
  have hmodes_ne : (!₂[√(6 * Real.log 2) / 3, 0] : EuclideanSpace ℝ (Fin 2)) ≠
      !₂[2 * √(6 * Real.log 2) / 3, 0] := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp only [Matrix.cons_val_zero] at h0
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < 6 * Real.log 2)]
  refine ⟨hp₀, hp₁, hp_ne, ?_, hbar₀, hbar₁, hmodes_ne, hbar₀ ▸ hmode₀, hbar₁ ▸ hmode₁⟩
  intro p hp_pair; rcases Set.mem_insert_iff.mp hp_pair with rfl | hp_single
  · exact ⟨hst₀, hh0₀, hh1₀, hh2₀, hpd₀, hmin₀, hstr₀⟩
  · rw [Set.mem_singleton_iff.mp hp_single]; exact ⟨hst₁, hh0₁, hh1₁, hh2₁, hpd₁, hmin₁, hstr₁⟩

end Papers.arxiv_2610_15369
