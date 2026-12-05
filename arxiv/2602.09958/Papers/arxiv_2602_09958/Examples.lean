module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2602_09958.ComplexQuotient
public import Papers.arxiv_2602_09958.Defs
public import Papers.arxiv_2602_09958.PathDependent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Examples, Sharpness Remark, Open-Problem Pairs, and 3D Witness

Formalization of Examples 1–3, Remark 1, and the Open Problem examples in Sections 2–4 of Albert
Chern and Sadashige Ishida, *l'Hôpital rules for complex-valued functions in higher dimensions*
(`arXiv:2602.09958v1`), together with the global extra-zero counterexample for Example 3 on `ℝ²`
and a non-degenerate 3D witness for Theorem 4, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_09958.ex1F`, `Papers.arxiv_2602_09958.ex1G`,
  `Papers.arxiv_2602_09958.ex1_properties`, `Papers.arxiv_2602_09958.ex1_no_continuous_quotient`
- `Papers.arxiv_2602_09958.ex2F`, `Papers.arxiv_2602_09958.ex2G`,
  `Papers.arxiv_2602_09958.ex2_properties`, `Papers.arxiv_2602_09958.ex2_no_continuous_quotient`
- `Papers.arxiv_2602_09958.ex3F`, `Papers.arxiv_2602_09958.ex3G`,
  `Papers.arxiv_2602_09958.ex3Quotient`, `Papers.arxiv_2602_09958.ex3Quotient_continuous`,
  `Papers.arxiv_2602_09958.ex3Quotient_not_differentiableAt_zero`,
  `Papers.arxiv_2602_09958.ex3_extra_zero_on_univ`,
  `Papers.arxiv_2602_09958.ex3_remark_on_unit_ball`,
  `Papers.arxiv_2602_09958.ex3_no_differentiable_quotient_on_unit_ball`
- `Papers.arxiv_2602_09958.openProbA_properties`,
  `Papers.arxiv_2602_09958.openProbB_properties`
- `Papers.arxiv_2602_09958.witness3DF`, `Papers.arxiv_2602_09958.witness3DG`,
  `Papers.arxiv_2602_09958.witness3D_theorem4`

## Source correspondence

- Section 2, Example 1 (`eg:NonexampleRatio1`, lines 154–161) & Section 3 (line 253): `ex1*`.
- Section 2, Example 2 (`eg:NonexampleRatio2`, lines 162–164) & Section 3 (line 253): `ex2*`.
- Section 2, Example 3 (`eg:c0_quotient`, lines 208–215) & Section 4, Remark 1 (lines 302–304):
  `ex3*`.
- Section 4.1, Open problem (lines 307–311): `openProbA*`, `openProbB*`.

## Formalization Notes

In `arXiv:2602.09958v1`, Example 3 (line 211) takes `Ω = ℝ²` for `f(x, y) = x + x² + i x + i y`
and `g(x, y) = x + i x + i y`, and Remark 1 (line 303) states that Theorem 4 applies. On `ℝ²`,
`f(-1, 1) = 0` while `g(-1, 1) = -1 ≠ 0` (`ex3_extra_zero_on_univ`); restricting to
`Metric.ball 0 1` restores the common simple zero set `{0}` (`ex3_remark_on_unit_ball`).
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace Papers.arxiv_2602_09958

/-! ### Private linear and calculus helpers -/

private lemma eq_zero_of_coords2 {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 = 0) (h1 : p 1 = 0) : p = 0 := by ext i; fin_cases i <;> assumption

private lemma ofReal_add_ofReal_mul_I_eq_zero {a b : ℝ}
    (h : (a : ℂ) + (b : ℂ) * Complex.I = 0) : a = 0 ∧ b = 0 :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

private lemma abs_coord_lt_one_of_mem_ball {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin n) : |p i| < 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i) hp

private lemma coord_eq_zero_of_add_sq_eq_zero {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hpB : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) {i : Fin n}
    (hre : p i + p i ^ 2 = 0) : p i = 0 := by
  have h1p : 1 + p i ≠ 0 := by linarith [(abs_lt.mp (abs_coord_lt_one_of_mem_ball hpB i)).1]
  exact (mul_eq_zero.mp (show p i * (1 + p i) = 0 by linarith)).resolve_right h1p

private noncomputable def mkLin2 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ ((a * p 0 + b * p 1 : ℝ) : ℂ) + ((c * p 0 + d * p 1 : ℝ) : ℂ) * Complex.I
      map_add' := fun p q ↦ by
        simp only [PiLp.add_apply, Complex.ofReal_add, Complex.ofReal_mul]; ring
      map_smul' := fun r p ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add,
          RingHom.id_apply, Complex.real_smul]; ring }

private lemma mkLin2_apply (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    mkLin2 a b c d p =
      ((a * p 0 + b * p 1 : ℝ) : ℂ) + ((c * p 0 + d * p 1 : ℝ) : ℂ) * Complex.I := rfl

private lemma mkLin2_surjective {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    Function.Surjective (mkLin2 a b c d) := fun z ↦
  ⟨!₂[(d * z.re - b * z.im) / (a * d - b * c), (-c * z.re + a * z.im) / (a * d - b * c)], by
    have hx : a * ((d * z.re - b * z.im) / (a * d - b * c)) +
        b * ((-c * z.re + a * z.im) / (a * d - b * c)) = z.re := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
    have hy : c * ((d * z.re - b * z.im) / (a * d - b * c)) +
        d * ((-c * z.re + a * z.im) / (a * d - b * c)) = z.im := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
    rw [mkLin2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, Complex.re_add_im]⟩

private lemma mkLin2_eq_zero_iff {a b c d : ℝ} (hdet : a * d - b * c ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) : mkLin2 a b c d p = 0 ↔ p = 0 := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by simp [hp]⟩
  obtain ⟨h1, h2⟩ := ofReal_add_ofReal_mul_I_eq_zero hp
  have hx : (a * d - b * c) * p 0 = 0 := by linear_combination d * h1 - b * h2
  have hy : (a * d - b * c) * p 1 = 0 := by linear_combination -c * h1 + a * h2
  exact eq_zero_of_coords2 ((mul_eq_zero.mp hx).resolve_left hdet)
    ((mul_eq_zero.mp hy).resolve_left hdet)

private noncomputable def coordC {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private lemma coordC_apply {n : ℕ} (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    coordC i p = (p i : ℂ) := rfl

private lemma hasFDerivAt_coord_sq {n : ℕ} (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ (q i : ℂ) ^ 2)
      ((2 * (p i : ℂ)) • coordC i) p := by
  convert (coordC i).hasFDerivAt.mul (coordC i).hasFDerivAt using 1
  · ext q; simp [sq, coordC_apply]
  · ext v; simp [coordC_apply]; ring

private lemma hasFDerivAt_coord_sq_zero {n : ℕ} (i : Fin n) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p i = 0) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ (q i : ℂ) ^ 2)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) p := by
  convert hasFDerivAt_coord_sq i p using 1; ext v; simp [hp]

private lemma isScaledRotation_toComplexMatrix_iff (A : ℂ →L[ℝ] ℂ) :
    IsScaledRotation (toComplexMatrix A) ↔ A Complex.I = A 1 * Complex.I := by
  rw [isScaledRotation_iff_entries, toComplexMatrix_apply_00, toComplexMatrix_apply_01,
    toComplexMatrix_apply_10, toComplexMatrix_apply_11, Complex.ext_iff]
  simp [eq_comm, and_comm]

private lemma repr_clm_one :
    Complex.orthonormalBasisOneI.repr.toContinuousLinearMap (1 : ℂ) = !₂[(1 : ℝ), 0] := by
  ext i; fin_cases i <;> simp

private lemma repr_clm_I :
    Complex.orthonormalBasisOneI.repr.toContinuousLinearMap Complex.I = !₂[(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp

private lemma origin_simple_ratio_one_clr {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} (h0Ω : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω)
    (hzf : zeroSet f Ω = {0}) (hgs : HasComplexSimpleZeros g Ω) (hg0 : g 0 = 0)
    (hfd : fderiv ℝ f 0 = fderiv ℝ g 0) :
    HasComplexSimpleZeros f Ω ∧ derivRatioMatrix f g 0 = 1 ∧ ComplexLinearlyRelated Ω f g := by
  have hs0 := hasComplexSimpleZeros_iff.mp hgs 0 h0Ω hg0
  have hmat : derivRatioMatrix f g 0 = 1 :=
    derivRatioMatrix_eq_of_comp hs0
      (by rw [ofComplexMatrix_one, ContinuousLinearMap.id_comp, hfd])
  refine ⟨hasComplexSimpleZeros_iff.mpr fun a ha hfa ↦ ?_, hmat,
    complexLinearlyRelated_iff.mpr fun a ha hfa ↦ ?_⟩
  · have ha0 : a = 0 := Set.mem_singleton_iff.mp (hzf ▸ mem_zeroSet_iff.mpr ⟨ha, hfa⟩)
    subst ha0; rwa [hfd]
  · have ha0 : a = 0 := Set.mem_singleton_iff.mp (hzf ▸ mem_zeroSet_iff.mpr ⟨ha, hfa⟩)
    subst ha0; rw [hmat]; exact isScaledRotation_one

private lemma no_continuous_quotient_of_not_clr {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiffOn ℝ ∞ f Set.univ) (hg : ContDiffOn ℝ ∞ g Set.univ)
    (hfs : HasComplexSimpleZeros f Set.univ) (hgs : HasComplexSimpleZeros g Set.univ)
    (hzf : zeroSet f Set.univ = {0}) (hzg : zeroSet g Set.univ = {0})
    (hnot : ¬ ComplexLinearlyRelated Set.univ f g) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ, ContinuousOn φ Set.univ ∧ ∀ p, f p = g p * φ p := by
  rintro ⟨φ, hφ_cont, hfg⟩
  have hg0 : g 0 = 0 := (mem_zeroSet_iff.mp (hzg.symm ▸ Set.mem_singleton 0)).2
  have h1 := complex_quotient_nD_fderiv_eq isOpen_univ (hg.of_le (by simp)) hφ_cont
    (fun p _ ↦ hfg p) (Set.mem_univ 0) hg0
  apply hnot
  rw [complexLinearlyRelated_iff_exists_mul isOpen_univ (hf.of_le (by simp)) (hg.of_le (by simp))
    hfs hgs (hzf.trans hzg.symm)]
  intro a _ hfa
  have ha0 : a = 0 := Set.mem_singleton_iff.mp (hzf ▸ mem_zeroSet_iff.mpr ⟨Set.mem_univ a, hfa⟩)
  exact ha0.symm ▸ ⟨φ 0, h1⟩

/-! ### Example 1: Shear ratio `(x + y + i y) / (x + i y)` -/

/-- Numerator `f(x, y) = x + y + i y` of the shear non-example on `ℝ²`. -/
def ex1F (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ((p 0 + p 1 : ℝ) : ℂ) + (p 1 : ℂ) * Complex.I

/-- Definitional equation for `ex1F`. -/
theorem ex1F_def :
    ex1F = fun p : EuclideanSpace ℝ (Fin 2) ↦ ((p 0 + p 1 : ℝ) : ℂ) + (p 1 : ℂ) * Complex.I := by
  rfl

/-- Evaluation formula for `ex1F`. -/
@[simp] theorem ex1F_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex1F p = ((p 0 + p 1 : ℝ) : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

/-- Denominator `g(x, y) = x + i y` of the shear non-example on `ℝ²`. -/
def ex1G (p : EuclideanSpace ℝ (Fin 2)) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

/-- Definitional equation for `ex1G`. -/
theorem ex1G_def :
    ex1G = fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `ex1G`. -/
@[simp] theorem ex1G_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex1G p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

private lemma ex1F_eq_mkLin2 : ex1F = mkLin2 1 1 0 1 := by ext p; simp [mkLin2_apply]

private lemma ex1G_eq_repr_symm :
    ex1G = Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap := by ext p; simp

private lemma fderiv_ex1G (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex1G p = Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap := by
  rw [ex1G_eq_repr_symm]; exact ContinuousLinearMap.fderiv _

private lemma fderiv_ex1G_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex1G p v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by rw [fderiv_ex1G]; simp

private lemma ex1G_zeroSet : zeroSet ex1G Set.univ = {0} := by
  ext p; simp only [mem_zeroSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff, ex1G_apply]
  exact ⟨fun hp ↦ let ⟨h0, h1⟩ := ofReal_add_ofReal_mul_I_eq_zero hp; eq_zero_of_coords2 h0 h1,
    fun hp ↦ by simp [hp]⟩

private lemma ex1G_hasComplexSimpleZeros : HasComplexSimpleZeros ex1G Set.univ :=
  hasComplexSimpleZeros_iff.mpr fun _ _ _ ↦ by
    rw [fderiv_ex1G]; exact Complex.orthonormalBasisOneI.repr.symm.surjective

private lemma mkLin2_derivRatioMatrix_ex1G (a b c d : ℝ) :
    derivRatioMatrix (mkLin2 a b c d) ex1G 0 = Matrix.of fun i j ↦
      match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by
  apply derivRatioMatrix_eq_of_comp
    (hasComplexSimpleZeros_iff.mp ex1G_hasComplexSimpleZeros 0 (Set.mem_univ 0) (by simp))
  rw [ContinuousLinearMap.fderiv, fderiv_ex1G]
  ext p; apply Complex.ext <;> simp [mkLin2_apply]

private lemma mkLin2_nonexample_props {a b c d : ℝ} (hdet : a * d - b * c ≠ 0)
    (hnot_sr : ¬ (a = d ∧ b = -c)) :
    ContDiffOn ℝ ∞ (mkLin2 a b c d) Set.univ ∧ ContDiffOn ℝ ∞ ex1G Set.univ ∧
    zeroSet (mkLin2 a b c d) Set.univ = {0} ∧ zeroSet ex1G Set.univ = {0} ∧
    HasComplexSimpleZeros (mkLin2 a b c d) Set.univ ∧ HasComplexSimpleZeros ex1G Set.univ ∧
    ¬ ComplexLinearlyRelated Set.univ (mkLin2 a b c d) ex1G := by
  refine ⟨(mkLin2 a b c d).contDiff.contDiffOn,
    by rw [ex1G_eq_repr_symm]
       exact Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.contDiff.contDiffOn,
    by ext p; simpa [mem_zeroSet_iff] using mkLin2_eq_zero_iff hdet p, ex1G_zeroSet,
    hasComplexSimpleZeros_iff.mpr fun _ _ _ ↦ by
      rw [ContinuousLinearMap.fderiv]; exact mkLin2_surjective hdet,
    ex1G_hasComplexSimpleZeros, fun hclr ↦ hnot_sr ?_⟩
  have hsr := complexLinearlyRelated_iff.mp hclr 0 (Set.mem_univ 0) (by simp [mkLin2_apply])
  rw [mkLin2_derivRatioMatrix_ex1G, isScaledRotation_iff_entries] at hsr
  simpa using hsr

/-- The derivative ratio matrix of the shear non-example at the origin is `[[1, 1], [0, 1]]`. -/
theorem ex1_derivRatioMatrix_zero :
    derivRatioMatrix ex1F ex1G 0 = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := by
  rw [ex1F_eq_mkLin2]; exact mkLin2_derivRatioMatrix_ex1G 1 1 0 1

/-- Smoothness, common simple zero `{0}`, and failure of complex linearity for the shear pair. -/
theorem ex1_properties :
    ContDiffOn ℝ ∞ ex1F Set.univ ∧ ContDiffOn ℝ ∞ ex1G Set.univ ∧
    zeroSet ex1F Set.univ = {0} ∧ zeroSet ex1G Set.univ = {0} ∧
    HasComplexSimpleZeros ex1F Set.univ ∧ HasComplexSimpleZeros ex1G Set.univ ∧
    ¬ ComplexLinearlyRelated Set.univ ex1F ex1G := by
  rw [ex1F_eq_mkLin2]; exact mkLin2_nonexample_props (by norm_num) (by norm_num)

/-- Along `t ↦ (t, c t)` with `t ≠ 0`, the shear quotient equals `(1 + c + i c) / (1 + i c)`. -/
theorem ex1_line_div (c t : ℝ) (ht : t ≠ 0) :
    ex1F !₂[t, c * t] / ex1G !₂[t, c * t] =
      (1 + (c : ℂ) + (c : ℂ) * Complex.I) / (1 + (c : ℂ) * Complex.I) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [ex1F_apply, ex1G_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_add, Complex.ofReal_mul]
  rw [show (t : ℂ) + (c : ℂ) * (t : ℂ) + (c : ℂ) * (t : ℂ) * Complex.I =
      (t : ℂ) * (1 + (c : ℂ) + (c : ℂ) * Complex.I) by ring,
    show (t : ℂ) + (c : ℂ) * (t : ℂ) * Complex.I = (t : ℂ) * (1 + (c : ℂ) * Complex.I) by ring,
    mul_div_mul_left _ _ htC]

/-- The directional limit of the shear quotient along `t ↦ (t, c t)` as `t → 0` equals
`(1 + c + i c) / (1 + i c)` and matches the derivative-ratio formula. -/
theorem ex1_line_tendsto (c : ℝ) :
    Tendsto (fun t : ℝ ↦ ex1F !₂[t, c * t] / ex1G !₂[t, c * t]) (𝓝[≠] (0 : ℝ))
      (𝓝 ((1 + (c : ℂ) + (c : ℂ) * Complex.I) / (1 + (c : ℂ) * Complex.I))) ∧
    ((1 : ℂ) + (c : ℂ) * Complex.I)⁻¹ *
        ofComplexMatrix (derivRatioMatrix ex1F ex1G 0) (1 + (c : ℂ) * Complex.I) =
      (1 + (c : ℂ) + (c : ℂ) * Complex.I) / (1 + (c : ℂ) * Complex.I) := by
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using (ex1_line_div c t ht).symm
  · rw [ex1_derivRatioMatrix_zero, ofComplexMatrix_apply, div_eq_inv_mul]
    congr 1; apply Complex.ext <;> simp

/-- No continuous function `φ` on `ℝ²` satisfies `ex1F p = ex1G p * φ p` everywhere. -/
theorem ex1_no_continuous_quotient :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ, ContinuousOn φ Set.univ ∧ ∀ p, ex1F p = ex1G p * φ p :=
  no_continuous_quotient_of_not_clr ex1_properties.1 ex1_properties.2.1 ex1_properties.2.2.2.2.1
    ex1_properties.2.2.2.2.2.1 ex1_properties.2.2.1 ex1_properties.2.2.2.1
    ex1_properties.2.2.2.2.2.2

/-! ### Example 2: Reflection ratio `(x - i y) / (x + i y)` -/

/-- Numerator `f(x, y) = x - i y` of the conjugate-reflection non-example on `ℝ²`. -/
def ex2F (p : EuclideanSpace ℝ (Fin 2)) : ℂ := (p 0 : ℂ) - (p 1 : ℂ) * Complex.I

/-- Definitional equation for `ex2F`. -/
theorem ex2F_def :
    ex2F = fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 : ℂ) - (p 1 : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `ex2F`. -/
@[simp] theorem ex2F_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex2F p = (p 0 : ℂ) - (p 1 : ℂ) * Complex.I := by rfl

/-- Denominator `g(x, y) = x + i y` of the conjugate-reflection non-example on `ℝ²`. -/
def ex2G (p : EuclideanSpace ℝ (Fin 2)) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

/-- Definitional equation for `ex2G`. -/
theorem ex2G_def :
    ex2G = fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `ex2G`. -/
@[simp] theorem ex2G_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex2G p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

private lemma ex2F_eq_mkLin2 : ex2F = mkLin2 1 0 0 (-1) := by
  ext p; simp [mkLin2_apply, sub_eq_add_neg]

/-- The derivative ratio matrix of the reflection non-example at the origin is
`[[1, 0], [0, -1]]`. -/
theorem ex2_derivRatioMatrix_zero :
    derivRatioMatrix ex2F ex2G 0 = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  rw [ex2F_eq_mkLin2]; exact mkLin2_derivRatioMatrix_ex1G 1 0 0 (-1)

/-- Smoothness, common simple zero `{0}`, and failure of complex linearity for the reflection
pair. -/
theorem ex2_properties :
    ContDiffOn ℝ ∞ ex2F Set.univ ∧ ContDiffOn ℝ ∞ ex2G Set.univ ∧
    zeroSet ex2F Set.univ = {0} ∧ zeroSet ex2G Set.univ = {0} ∧
    HasComplexSimpleZeros ex2F Set.univ ∧ HasComplexSimpleZeros ex2G Set.univ ∧
    ¬ ComplexLinearlyRelated Set.univ ex2F ex2G := by
  rw [ex2F_eq_mkLin2]; exact mkLin2_nonexample_props (by norm_num) (by norm_num)

/-- Along `t ↦ (t, c t)` with `t ≠ 0`, the reflection quotient equals `(1 - i c) / (1 + i c)`. -/
theorem ex2_line_div (c t : ℝ) (ht : t ≠ 0) :
    ex2F !₂[t, c * t] / ex2G !₂[t, c * t] =
      (1 - (c : ℂ) * Complex.I) / (1 + (c : ℂ) * Complex.I) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [ex2F_apply, ex2G_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_mul]
  rw [show (t : ℂ) - (c : ℂ) * (t : ℂ) * Complex.I = (t : ℂ) * (1 - (c : ℂ) * Complex.I) by ring,
    show (t : ℂ) + (c : ℂ) * (t : ℂ) * Complex.I = (t : ℂ) * (1 + (c : ℂ) * Complex.I) by ring,
    mul_div_mul_left _ _ htC]

/-- The directional limit of the reflection quotient along `t ↦ (t, c t)` as `t → 0` equals
`(1 - i c) / (1 + i c)` and matches the derivative-ratio formula. -/
theorem ex2_line_tendsto (c : ℝ) :
    Tendsto (fun t : ℝ ↦ ex2F !₂[t, c * t] / ex2G !₂[t, c * t]) (𝓝[≠] (0 : ℝ))
      (𝓝 ((1 - (c : ℂ) * Complex.I) / (1 + (c : ℂ) * Complex.I))) ∧
    ((1 : ℂ) + (c : ℂ) * Complex.I)⁻¹ *
        ofComplexMatrix (derivRatioMatrix ex2F ex2G 0) (1 + (c : ℂ) * Complex.I) =
      (1 - (c : ℂ) * Complex.I) / (1 + (c : ℂ) * Complex.I) := by
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using (ex2_line_div c t ht).symm
  · rw [ex2_derivRatioMatrix_zero, ofComplexMatrix_apply, div_eq_inv_mul]
    congr 1; apply Complex.ext <;> simp

/-- No continuous function `φ` on `ℝ²` satisfies `ex2F p = ex2G p * φ p` everywhere. -/
theorem ex2_no_continuous_quotient :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ, ContinuousOn φ Set.univ ∧ ∀ p, ex2F p = ex2G p * φ p :=
  no_continuous_quotient_of_not_clr ex2_properties.1 ex2_properties.2.1 ex2_properties.2.2.2.2.1
    ex2_properties.2.2.2.2.2.1 ex2_properties.2.2.1 ex2_properties.2.2.2.1
    ex2_properties.2.2.2.2.2.2

/-! ### Example 3, Extra-Zero Counterexample on `ℝ²`, and Sharpness on `B(0, 1)` -/

/-- Numerator `f(x, y) = x + x² + i(x + y)` of the merely continuous quotient example on `ℝ²`. -/
def ex3F (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((p 0 + p 0 ^ 2 : ℝ) : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I

/-- Definitional equation for `ex3F`. -/
theorem ex3F_def :
    ex3F = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((p 0 + p 0 ^ 2 : ℝ) : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `ex3F`. -/
@[simp] theorem ex3F_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex3F p = ((p 0 + p 0 ^ 2 : ℝ) : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I := by rfl

/-- Denominator `g(x, y) = x + i(x + y)` of the merely continuous quotient example on `ℝ²`. -/
def ex3G (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (p 0 : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I

/-- Definitional equation for `ex3G`. -/
theorem ex3G_def :
    ex3G = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (p 0 : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `ex3G`. -/
@[simp] theorem ex3G_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex3G p = (p 0 : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I := by rfl

/-- The quotient `φ(x, y) = (x + x² + i(x + y)) / (x + i(x + y))` extended by `φ(0, 0) = 1`. -/
noncomputable def ex3Quotient (p : EuclideanSpace ℝ (Fin 2)) : ℂ := by
  classical
  exact if p = 0 then 1 else ex3F p / ex3G p

/-- Value of `ex3Quotient` at the origin. -/
@[simp] theorem ex3Quotient_zero : ex3Quotient 0 = 1 := by
  classical
  change (if (0 : EuclideanSpace ℝ (Fin 2)) = 0 then (1 : ℂ) else ex3F 0 / ex3G 0) = 1; simp

/-- Formula for `ex3Quotient` away from the origin. -/
@[simp] theorem ex3Quotient_of_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ex3Quotient p = ex3F p / ex3G p := by
  classical
  change (if p = 0 then (1 : ℂ) else ex3F p / ex3G p) = ex3F p / ex3G p
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma ex3G_eq_mkLin2 : ex3G = mkLin2 1 0 1 1 := by ext p; simp [mkLin2_apply]

private lemma ex3F_eq_ex3G_add_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ex3F p = ex3G p + (p 0 : ℂ) ^ 2 := by
  simp only [ex3F_apply, ex3G_apply, Complex.ofReal_add, Complex.ofReal_pow]; ring

private lemma ex3G_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) : ex3G p = 0 ↔ p = 0 := by
  rw [ex3G_eq_mkLin2]; exact mkLin2_eq_zero_iff (by norm_num) p

private lemma fderiv_ex3F_zero : fderiv ℝ ex3F 0 = fderiv ℝ ex3G 0 := by
  have hg : HasFDerivAt ex3G (fderiv ℝ ex3G 0) 0 := by
    rw [ex3G_eq_mkLin2, ContinuousLinearMap.fderiv]; exact (mkLin2 1 0 1 1).hasFDerivAt
  have hf : HasFDerivAt ex3F (fderiv ℝ ex3G 0) 0 := by
    convert hg.add (hasFDerivAt_coord_sq_zero (0 : Fin 2) (by simp)) using 1
    · ext p; exact ex3F_eq_ex3G_add_sq p
    · simp
  exact hf.fderiv

/-- Both functions in the merely continuous quotient example are smooth on `ℝ²`. -/
theorem ex3_contDiffOn : ContDiffOn ℝ ∞ ex3F Set.univ ∧ ContDiffOn ℝ ∞ ex3G Set.univ := by
  have hg : ContDiff ℝ ∞ ex3G := by rw [ex3G_eq_mkLin2]; exact (mkLin2 1 0 1 1).contDiff
  have hf : ContDiff ℝ ∞ ex3F := by
    rw [show ex3F = fun p ↦ ex3G p + (coordC (0 : Fin 2) p) ^ 2 from funext ex3F_eq_ex3G_add_sq]
    exact hg.add ((coordC (0 : Fin 2)).contDiff.pow 2)
  exact ⟨hf.contDiffOn, hg.contDiffOn⟩

/-- Everywhere on `ℝ²`, `ex3F` factors as `ex3G * ex3Quotient`. -/
theorem ex3_mul_quotient (p : EuclideanSpace ℝ (Fin 2)) : ex3F p = ex3G p * ex3Quotient p := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [ex3Quotient_of_ne_zero hp, mul_div_cancel₀ _ ((ex3G_eq_zero_iff p).not.mpr hp)]

/-- The quotient `ex3Quotient` is continuous on all of `ℝ²`. -/
theorem ex3Quotient_continuous : Continuous ex3Quotient := by
  rw [continuous_iff_continuousAt]
  intro p; by_cases hp : p = 0
  · subst hp; rw [Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨ε, hε, fun q hq ↦ ?_⟩
    rw [dist_zero_right] at hq; rw [ex3Quotient_zero, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hq
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hsub : ex3Quotient q - 1 = (q 0 : ℂ) ^ 2 / ex3G q := by
        rw [ex3Quotient_of_ne_zero hq0, ex3F_eq_ex3G_add_sq, add_div,
          div_self ((ex3G_eq_zero_iff q).not.mpr hq0), add_sub_cancel_left]
      rw [hsub, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hle_g : |q 0| ≤ ‖ex3G q‖ := by simpa [ex3G_apply] using Complex.abs_re_le_norm (ex3G q)
      have hle_n : |q 0| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 0
      by_cases hc : q 0 = 0
      · simp [hc]
      · have hpos : 0 < |q 0| := abs_pos.mpr hc
        calc |q 0| ^ 2 / ‖ex3G q‖ ≤ |q 0| ^ 2 / |q 0| :=
              div_le_div_of_nonneg_left (sq_nonneg _) hpos hle_g
          _ = |q 0| := by field_simp [hpos.ne']
          _ ≤ ‖q‖ := hle_n
  · refine ((ex3_contDiffOn.1.continuousOn.continuousAt Filter.univ_mem).div
      (ex3_contDiffOn.2.continuousOn.continuousAt Filter.univ_mem)
      ((ex3G_eq_zero_iff p).not.mpr hp)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hp] with q hq using (ex3Quotient_of_ne_zero hq).symm

/-- The continuous quotient `ex3Quotient` fails to be differentiable at the origin. -/
theorem ex3Quotient_not_differentiableAt_zero : ¬ DifferentiableAt ℝ ex3Quotient 0 := by
  intro hdiff
  let L := fderiv ℝ ex3Quotient 0
  have h1I : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; norm_num at this
  have hdir : ∀ (a b : ℝ) (c : ℂ), (a ≠ 0 ∨ b ≠ 0) →
      (∀ t : ℝ, t ≠ 0 → ((t * a : ℝ) : ℂ) ^ 2 / ex3G (t • !₂[a, b]) = (t : ℂ) * c) →
      L !₂[a, b] = c := fun a b c hab hq ↦ by
    let v : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
    have hline : (fun t : ℝ ↦ ex3Quotient (t • v)) = fun t : ℝ ↦ 1 + (t : ℂ) * c := by
      ext t; by_cases ht : t = 0
      · simp [ht]
      · have hne : t • v ≠ 0 := smul_ne_zero ht fun h0 ↦ by
          rcases hab with ha | hb
          · exact ha (by simpa [v] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0)
          · exact hb (by simpa [v] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0)
        rw [ex3Quotient_of_ne_zero hne, ex3F_eq_ex3G_add_sq, add_div,
          div_self ((ex3G_eq_zero_iff _).not.mpr hne)]
        simpa [v] using hq t ht
    have hv : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h1 : HasDerivAt (fun t : ℝ ↦ ex3Quotient (t • v)) (L v) 0 := by
      simpa [Function.comp_def] using (show HasFDerivAt ex3Quotient L ((0 : ℝ) • v) by
        simpa using hdiff.hasFDerivAt).comp_hasDerivAt 0 hv
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * c) c 0 := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_id (0 : ℝ))).mul_const c).const_add 1
    rw [hline] at h1; exact h1.unique h2
  have h10 : L !₂[1, 0] = (1 + Complex.I)⁻¹ := hdir 1 0 _ (Or.inl one_ne_zero) fun t ht ↦ by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [ex3G_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    field_simp [htC, h1I]
  have h01 : L !₂[0, 1] = 0 := hdir 0 1 0 (Or.inr one_ne_zero) fun _ _ ↦ by simp
  have h1m1 : L !₂[1, -1] = 1 := hdir 1 (-1) 1 (Or.inl one_ne_zero) fun t ht ↦ by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [ex3G_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, mul_neg, add_neg_cancel, Complex.ofReal_zero, zero_mul, add_zero]
    field_simp [htC]
  have hvec : (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] - !₂[0, 1] := by
    ext i; fin_cases i <;> simp
  have hlin : (1 : ℂ) = (1 + Complex.I)⁻¹ :=
    calc (1 : ℂ) = L !₂[1, -1] := h1m1.symm
      _ = L (!₂[1, 0] - !₂[0, 1]) := by rw [hvec]
      _ = (1 + Complex.I)⁻¹ := by rw [map_sub, h10, h01, sub_zero]
  have heq : (1 : ℂ) + Complex.I = 1 := by
    simpa [inv_mul_cancel₀ h1I] using congrArg (· * (1 + Complex.I)) hlin
  have him := congrArg Complex.im heq; norm_num at him

/-- On all of `ℝ²`, `ex3F` has an extra zero at `(-1, 1)` where `ex3G(-1, 1) = -1 ≠ 0`, so the
common-zero-set hypothesis fails globally and no non-vanishing continuous quotient exists on
`ℝ²`. -/
theorem ex3_extra_zero_on_univ :
    ex3F !₂[-1, 1] = 0 ∧ ex3G !₂[-1, 1] = -1 ∧ ex3G !₂[-1, 1] ≠ 0 ∧
    zeroSet ex3F Set.univ ≠ zeroSet ex3G Set.univ ∧ ex3Quotient !₂[-1, 1] = 0 ∧
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContinuousOn φ Set.univ ∧ (∀ p, φ p ≠ 0) ∧ ∀ p, ex3F p = ex3G p * φ p := by
  have hf_pt : ex3F !₂[-1, 1] = 0 := by simp [ex3F_apply]
  have hg_pt : ex3G !₂[-1, 1] = -1 := by simp [ex3G_apply]
  have hg_ne : ex3G !₂[-1, 1] ≠ 0 := by rw [hg_pt]; norm_num
  have hpt_ne : (!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0; norm_num at this
  refine ⟨hf_pt, hg_pt, hg_ne, fun hzero ↦
      hg_ne (mem_zeroSet_iff.mp (hzero ▸ mem_zeroSet_iff.mpr ⟨Set.mem_univ _, hf_pt⟩)).2,
    by rw [ex3Quotient_of_ne_zero hpt_ne, hf_pt, zero_div], ?_⟩
  rintro ⟨φ, _, hφ_ne, hfg⟩
  have hmul := hfg !₂[-1, 1]; rw [hf_pt, hg_pt] at hmul
  exact hφ_ne !₂[-1, 1] (by simpa using hmul.symm)

/-- Repaired sharpness statement on `B(0, 1) ⊂ ℝ²`: `ex3F` and `ex3G` are smooth with common
simple zero `{0}`, identity derivative ratio at `0` (hence complex linearly related), and a
continuous non-vanishing quotient `ex3Quotient` on `B(0, 1)` that is not differentiable at `0`. -/
theorem ex3_remark_on_unit_ball :
    ContDiffOn ℝ ∞ ex3F (Metric.ball 0 1) ∧ ContDiffOn ℝ ∞ ex3G (Metric.ball 0 1) ∧
    HasComplexSimpleZeros ex3F (Metric.ball 0 1) ∧ HasComplexSimpleZeros ex3G (Metric.ball 0 1) ∧
    zeroSet ex3F (Metric.ball 0 1) = {0} ∧ zeroSet ex3G (Metric.ball 0 1) = {0} ∧
    derivRatioMatrix ex3F ex3G 0 = 1 ∧ ComplexLinearlyRelated (Metric.ball 0 1) ex3F ex3G ∧
    ContinuousOn ex3Quotient (Metric.ball 0 1) ∧
    (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ex3Quotient p ≠ 0) ∧
    (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ex3F p = ex3G p * ex3Quotient p) ∧
    ¬ DifferentiableAt ℝ ex3Quotient 0 := by
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hzF : zeroSet ex3F (Metric.ball 0 1) = {0} := by
    ext p; simp only [mem_zeroSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hpB, hfp⟩ ↦ ?_, fun hp ↦ by subst hp; exact ⟨h0B, by simp⟩⟩
    obtain ⟨hre, him⟩ := ofReal_add_ofReal_mul_I_eq_zero hfp
    have hp0 := coord_eq_zero_of_add_sq_eq_zero hpB hre
    exact eq_zero_of_coords2 hp0 (by linarith)
  have hzG : zeroSet ex3G (Metric.ball 0 1) = {0} := by
    ext p; simp only [mem_zeroSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hgp⟩ ↦ (ex3G_eq_zero_iff p).mp hgp, fun hp ↦ by subst hp; exact ⟨h0B, by simp⟩⟩
  have hsG : HasComplexSimpleZeros ex3G (Metric.ball 0 1) :=
    hasComplexSimpleZeros_iff.mpr fun _ _ _ ↦ by
      rw [ex3G_eq_mkLin2, ContinuousLinearMap.fderiv]; exact mkLin2_surjective (by norm_num)
  obtain ⟨hsF, hmat, hclr⟩ := origin_simple_ratio_one_clr h0B hzF hsG (by simp) fderiv_ex3F_zero
  have hq_ne : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ex3Quotient p ≠ 0 := by
    intro p hp; by_cases hp0 : p = 0
    · simp [hp0]
    · rw [ex3Quotient_of_ne_zero hp0]
      exact div_ne_zero (fun h0 ↦ hp0 (Set.mem_singleton_iff.mp
        (hzF ▸ mem_zeroSet_iff.mpr ⟨hp, h0⟩))) ((ex3G_eq_zero_iff p).not.mpr hp0)
  exact ⟨ex3_contDiffOn.1.mono (Set.subset_univ _), ex3_contDiffOn.2.mono (Set.subset_univ _),
    hsF, hsG, hzF, hzG, hmat, hclr, ex3Quotient_continuous.continuousOn, hq_ne,
    fun p _ ↦ ex3_mul_quotient p, ex3Quotient_not_differentiableAt_zero⟩

/-- Every continuous quotient of `ex3F` by `ex3G` on the unit ball fails to be differentiable at
the origin. -/
theorem ex3_no_differentiable_quotient_on_unit_ball
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : ContinuousOn φ (Metric.ball 0 1))
    (hfg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ex3F p = ex3G p * φ p) :
    ¬ DifferentiableAt ℝ φ 0 := by
  have heq : φ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] ex3Quotient := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with p hp
    exact complex_quotient_nD_unique Metric.isOpen_ball
      (ex3_remark_on_unit_ball.2.1.of_le (by simp)) ex3_remark_on_unit_ball.2.2.2.1 hφ
      ex3Quotient_continuous.continuousOn hfg (fun q _ ↦ ex3_mul_quotient q) hp
  exact fun hdiff ↦ ex3Quotient_not_differentiableAt_zero (hdiff.congr_of_eventuallyEq heq.symm)

/-! ### Open Problem Examples: Smooth Quotients with Non-Conformal Off-Zero Ratios -/

/-- Numerator `f(x, y) = (x + i y) exp(i (x² + y²))` of the first open-problem example. -/
noncomputable def openProbAF (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * Complex.exp (Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ))

/-- Definitional equation for `openProbAF`. -/
theorem openProbAF_def :
    openProbAF = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ)) := by rfl

/-- Evaluation formula for `openProbAF`. -/
@[simp] theorem openProbAF_apply (p : EuclideanSpace ℝ (Fin 2)) :
    openProbAF p = ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ)) := by rfl

/-- Denominator `g(x, y) = x + i y` of the first open-problem example. -/
def openProbAG (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ex1G p

/-- Definitional equation for `openProbAG`. -/
theorem openProbAG_def : openProbAG = ex1G := by rfl

/-- Evaluation formula for `openProbAG`. -/
@[simp] theorem openProbAG_apply (p : EuclideanSpace ℝ (Fin 2)) :
    openProbAG p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

/-- Smooth nowhere-vanishing quotient `φ(x, y) = exp(i (x² + y²))` of the first open-problem
example. -/
noncomputable def openProbAQuotient (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ))

/-- Definitional equation for `openProbAQuotient`. -/
theorem openProbAQuotient_def :
    openProbAQuotient = fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ)) := by rfl

/-- Evaluation formula for `openProbAQuotient`. -/
@[simp] theorem openProbAQuotient_apply (p : EuclideanSpace ℝ (Fin 2)) :
    openProbAQuotient p = Complex.exp (Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ)) := by rfl

private lemma hasFDerivAt_openProbAF (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt openProbAF
      (openProbAQuotient p • fderiv ℝ ex1G p +
        (ex1G p * openProbAQuotient p * Complex.I) •
          ((2 * (p 0 : ℂ)) • coordC (0 : Fin 2) + (2 * (p 1 : ℂ)) • coordC (1 : Fin 2))) p := by
  have hg : HasFDerivAt ex1G (fderiv ℝ ex1G p) p := by
    rw [ex1G_eq_repr_symm, ContinuousLinearMap.fderiv]
    exact Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.hasFDerivAt
  have hr2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ((q 0 ^ 2 + q 1 ^ 2 : ℝ) : ℂ))
      ((2 * (p 0 : ℂ)) • coordC (0 : Fin 2) + (2 * (p 1 : ℂ)) • coordC (1 : Fin 2)) p := by
    convert (hasFDerivAt_coord_sq (0 : Fin 2) p).add (hasFDerivAt_coord_sq (1 : Fin 2) p) using 1
    ext q; simp
  have hexp : HasFDerivAt openProbAQuotient
      ((openProbAQuotient p * Complex.I) •
        ((2 * (p 0 : ℂ)) • coordC (0 : Fin 2) + (2 * (p 1 : ℂ)) • coordC (1 : Fin 2))) p := by
    convert ((Complex.hasDerivAt_exp
      (Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ))).hasFDerivAt.restrictScalars ℝ).comp
      p (hr2.const_mul Complex.I) using 1
    · ext q; rfl
    · ext v; simp [openProbAQuotient_apply]; ring
  convert hg.mul hexp using 1
  · ext q; rfl
  · ext v; simp; ring

/-- Properties of the first open-problem pair: `openProbAF` and `openProbAG` are smooth on `ℝ²`
with common simple zero `{0}`, identity derivative ratio at `0`, and smooth non-vanishing quotient
`exp(i (x² + y²))`, yet at every `p ≠ 0` the derivative ratio fails to be a scaled rotation. -/
theorem openProbA_properties :
    ContDiffOn ℝ ∞ openProbAF Set.univ ∧ ContDiffOn ℝ ∞ openProbAG Set.univ ∧
    ContDiffOn ℝ ∞ openProbAQuotient Set.univ ∧
    HasComplexSimpleZeros openProbAF Set.univ ∧ HasComplexSimpleZeros openProbAG Set.univ ∧
    zeroSet openProbAF Set.univ = {0} ∧ zeroSet openProbAG Set.univ = {0} ∧
    derivRatioMatrix openProbAF openProbAG 0 = 1 ∧
    ComplexLinearlyRelated Set.univ openProbAF openProbAG ∧
    (∀ p, openProbAQuotient p ≠ 0) ∧ (∀ p, openProbAF p = openProbAG p * openProbAQuotient p) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2), p ≠ 0 →
      ¬ IsScaledRotation (toComplexMatrix ((fderiv ℝ openProbAF p).comp
        Complex.orthonormalBasisOneI.repr.toContinuousLinearMap))) := by
  have hq_cd : ContDiff ℝ ∞ openProbAQuotient := by
    have hr2 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ)) := by
      rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ Complex.I * ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ)) =
          fun p ↦ Complex.I * ((coordC (0 : Fin 2) p) ^ 2 + (coordC (1 : Fin 2) p) ^ 2) by
        ext p; simp [coordC_apply]]
      exact contDiff_const.mul
        (((coordC (0 : Fin 2)).contDiff.pow 2).add ((coordC (1 : Fin 2)).contDiff.pow 2))
    exact Complex.contDiff_exp.comp hr2
  have hg_cd : ContDiff ℝ ∞ openProbAG := by
    rw [openProbAG_def, ex1G_eq_repr_symm]
    exact Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.contDiff
  have hzF : zeroSet openProbAF Set.univ = {0} := by
    ext p; simp only [mem_zeroSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff,
      openProbAF_apply]
    rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
    simpa [mem_zeroSet_iff, ex1G_apply] using Set.ext_iff.mp ex1G_zeroSet p
  have hf0 : fderiv ℝ openProbAF 0 = fderiv ℝ openProbAG 0 := by
    rw [(hasFDerivAt_openProbAF 0).fderiv]; ext v; simp [openProbAG_def, openProbAQuotient_apply]
  have hsG : HasComplexSimpleZeros openProbAG Set.univ := by
    rw [openProbAG_def]; exact ex1G_hasComplexSimpleZeros
  obtain ⟨hsF, hmat, hclr⟩ := origin_simple_ratio_one_clr (Set.mem_univ 0) hzF hsG (by simp) hf0
  refine ⟨(hg_cd.mul hq_cd).contDiffOn, hg_cd.contDiffOn, hq_cd.contDiffOn, hsF,
    ex1G_hasComplexSimpleZeros, hzF, ex1G_zeroSet, hmat, hclr, fun _ ↦ Complex.exp_ne_zero _,
    fun _ ↦ rfl, fun p hp hsr ↦ ?_⟩
  rw [isScaledRotation_toComplexMatrix_iff] at hsr
  have hfd := (hasFDerivAt_openProbAF p).fderiv
  have hval1 : ((fderiv ℝ openProbAF p).comp
      Complex.orthonormalBasisOneI.repr.toContinuousLinearMap) 1 =
      openProbAQuotient p * (1 + ex1G p * Complex.I * (2 * (p 0 : ℂ))) := by
    rw [ContinuousLinearMap.comp_apply, repr_clm_one, hfd]
    simp [fderiv_ex1G_apply, coordC_apply]; ring
  have hvalI : ((fderiv ℝ openProbAF p).comp
      Complex.orthonormalBasisOneI.repr.toContinuousLinearMap) Complex.I =
      openProbAQuotient p * (Complex.I + ex1G p * Complex.I * (2 * (p 1 : ℂ))) := by
    rw [ContinuousLinearMap.comp_apply, repr_clm_I, hfd]
    simp [fderiv_ex1G_apply, coordC_apply]; ring
  rw [hval1, hvalI] at hsr
  have hdiff : openProbAQuotient p * (Complex.I + ex1G p * Complex.I * (2 * (p 1 : ℂ))) -
      openProbAQuotient p * (1 + ex1G p * Complex.I * (2 * (p 0 : ℂ))) * Complex.I =
      2 * openProbAQuotient p * (ex1G p) ^ 2 := by
    apply Complex.ext <;> simp [ex1G_apply, sq] <;> ring
  have hgp : ex1G p ≠ 0 := fun h0 ↦
    hp (Set.mem_singleton_iff.mp (ex1G_zeroSet ▸ mem_zeroSet_iff.mpr ⟨Set.mem_univ p, h0⟩))
  have hqne : openProbAQuotient p ≠ 0 := Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero two_ne_zero hqne) (pow_ne_zero 2 hgp)
    (by rw [← hdiff, hsr, sub_self])

/-- Numerator `f(x, y) = (x + i y)(1 + x - i y)` of the second open-problem example. -/
def openProbBF (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * (1 + (p 0 : ℂ) - (p 1 : ℂ) * Complex.I)

/-- Definitional equation for `openProbBF`. -/
theorem openProbBF_def :
    openProbBF = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * (1 + (p 0 : ℂ) - (p 1 : ℂ) * Complex.I) := by rfl

/-- Evaluation formula for `openProbBF`. -/
@[simp] theorem openProbBF_apply (p : EuclideanSpace ℝ (Fin 2)) :
    openProbBF p = ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) *
      (1 + (p 0 : ℂ) - (p 1 : ℂ) * Complex.I) := by rfl

/-- Denominator `g(x, y) = x + i y` of the second open-problem example. -/
def openProbBG (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ex1G p

/-- Definitional equation for `openProbBG`. -/
theorem openProbBG_def : openProbBG = ex1G := by rfl

/-- Evaluation formula for `openProbBG`. -/
@[simp] theorem openProbBG_apply (p : EuclideanSpace ℝ (Fin 2)) :
    openProbBG p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

/-- Smooth quotient `φ(x, y) = 1 + x - i y` of the second open-problem example. -/
def openProbBQuotient (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  1 + (p 0 : ℂ) - (p 1 : ℂ) * Complex.I

/-- Definitional equation for `openProbBQuotient`. -/
theorem openProbBQuotient_def :
    openProbBQuotient = fun p : EuclideanSpace ℝ (Fin 2) ↦
      1 + (p 0 : ℂ) - (p 1 : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `openProbBQuotient`. -/
@[simp] theorem openProbBQuotient_apply (p : EuclideanSpace ℝ (Fin 2)) :
    openProbBQuotient p = 1 + (p 0 : ℂ) - (p 1 : ℂ) * Complex.I := by rfl

private lemma hasFDerivAt_openProbBF (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt openProbBF
      (openProbBQuotient p • fderiv ℝ ex1G p + ex1G p • mkLin2 1 0 0 (-1)) p := by
  have hg : HasFDerivAt ex1G (fderiv ℝ ex1G p) p := by
    rw [ex1G_eq_repr_symm, ContinuousLinearMap.fderiv]
    exact Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.hasFDerivAt
  have hq : HasFDerivAt openProbBQuotient (mkLin2 1 0 0 (-1)) p := by
    convert (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) p).add (mkLin2 1 0 0 (-1)).hasFDerivAt using 1
    · ext q; simp [openProbBQuotient_apply, mkLin2_apply]; ring
    · simp
  convert hg.mul hq using 1
  · ext q; rfl
  · ext v; simp; ring

/-- Properties of the second open-problem pair on `B(0, 1)`: `openProbBF` and `openProbBG` are
smooth with common simple zero `{0}`, identity derivative ratio at `0`, and smooth non-vanishing
quotient `1 + x - i y`, yet at every nonzero `p ∈ B(0, 1)` the ratio is not a scaled rotation. -/
theorem openProbB_properties :
    ContDiffOn ℝ ∞ openProbBF (Metric.ball 0 1) ∧ ContDiffOn ℝ ∞ openProbBG (Metric.ball 0 1) ∧
    ContDiffOn ℝ ∞ openProbBQuotient (Metric.ball 0 1) ∧
    HasComplexSimpleZeros openProbBF (Metric.ball 0 1) ∧
    HasComplexSimpleZeros openProbBG (Metric.ball 0 1) ∧
    zeroSet openProbBF (Metric.ball 0 1) = {0} ∧ zeroSet openProbBG (Metric.ball 0 1) = {0} ∧
    derivRatioMatrix openProbBF openProbBG 0 = 1 ∧
    ComplexLinearlyRelated (Metric.ball 0 1) openProbBF openProbBG ∧
    (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, openProbBQuotient p ≠ 0) ∧
    (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      openProbBF p = openProbBG p * openProbBQuotient p) ∧
    (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, p ≠ 0 →
      ¬ IsScaledRotation (toComplexMatrix ((fderiv ℝ openProbBF p).comp
        Complex.orthonormalBasisOneI.repr.toContinuousLinearMap))) := by
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hq_cd : ContDiff ℝ ∞ openProbBQuotient := by
    rw [show openProbBQuotient = fun q ↦ (1 : ℂ) + mkLin2 1 0 0 (-1) q by
      ext q; simp [openProbBQuotient_apply, mkLin2_apply]; ring]
    exact contDiff_const.add (mkLin2 1 0 0 (-1)).contDiff
  have hg_cd : ContDiff ℝ ∞ openProbBG := by
    rw [openProbBG_def, ex1G_eq_repr_symm]
    exact Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.contDiff
  have hq_ne : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, openProbBQuotient p ≠ 0 := by
    intro p hp h0
    have hre : 1 + p 0 = 0 := by simpa [openProbBQuotient_apply] using congrArg Complex.re h0
    linarith [(abs_lt.mp (abs_coord_lt_one_of_mem_ball hp 0)).1]
  have hzG : zeroSet openProbBG (Metric.ball 0 1) = {0} := by
    ext p; simp only [mem_zeroSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hgp⟩ ↦ Set.mem_singleton_iff.mp
      (ex1G_zeroSet ▸ mem_zeroSet_iff.mpr ⟨Set.mem_univ p, hgp⟩),
      fun hp ↦ by subst hp; exact ⟨h0B, by simp⟩⟩
  have hzF : zeroSet openProbBF (Metric.ball 0 1) = {0} := by
    ext p; simp only [mem_zeroSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hpB, hfp⟩ ↦ Set.mem_singleton_iff.mp (hzG ▸ mem_zeroSet_iff.mpr
      ⟨hpB, (mul_eq_zero.mp hfp).resolve_right (hq_ne p hpB)⟩),
      fun hp ↦ by subst hp; exact ⟨h0B, by simp⟩⟩
  have hsG : HasComplexSimpleZeros openProbBG (Metric.ball 0 1) :=
    hasComplexSimpleZeros_iff.mpr fun a _ hga ↦
      hasComplexSimpleZeros_iff.mp ex1G_hasComplexSimpleZeros a (Set.mem_univ a) hga
  have hf0 : fderiv ℝ openProbBF 0 = fderiv ℝ openProbBG 0 := by
    rw [(hasFDerivAt_openProbBF 0).fderiv]; ext v; simp [openProbBG_def, openProbBQuotient_apply]
  obtain ⟨hsF, hmat, hclr⟩ := origin_simple_ratio_one_clr h0B hzF hsG (by simp) hf0
  refine ⟨(hg_cd.mul hq_cd).contDiffOn, hg_cd.contDiffOn, hq_cd.contDiffOn, hsF, hsG, hzF, hzG,
    hmat, hclr, hq_ne, fun _ _ ↦ rfl, fun p _ hp hsr ↦ ?_⟩
  rw [isScaledRotation_toComplexMatrix_iff] at hsr
  have hfd := (hasFDerivAt_openProbBF p).fderiv
  have hval1 : ((fderiv ℝ openProbBF p).comp
      Complex.orthonormalBasisOneI.repr.toContinuousLinearMap) 1 =
      openProbBQuotient p + ex1G p := by
    rw [ContinuousLinearMap.comp_apply, repr_clm_one, hfd]; simp [fderiv_ex1G_apply, mkLin2_apply]
  have hvalI : ((fderiv ℝ openProbBF p).comp
      Complex.orthonormalBasisOneI.repr.toContinuousLinearMap) Complex.I =
      openProbBQuotient p * Complex.I - ex1G p * Complex.I := by
    rw [ContinuousLinearMap.comp_apply, repr_clm_I, hfd]
    simp [fderiv_ex1G_apply, mkLin2_apply]; ring
  rw [hval1, hvalI] at hsr
  have hgp : ex1G p ≠ 0 := fun h0 ↦
    hp (Set.mem_singleton_iff.mp (ex1G_zeroSet ▸ mem_zeroSet_iff.mpr ⟨Set.mem_univ p, h0⟩))
  exact mul_ne_zero (mul_ne_zero two_ne_zero hgp) Complex.I_ne_zero (by linear_combination -hsr)

/-! ### Non-Degenerate 3D Witness for the Continuous Quotient Theorem -/

/-- Denominator `g(x, y, z) = x + i(x + y)` of the 3D witness on `B(0, 1) ⊂ ℝ³`. -/
def witness3DG (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (p 0 : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I

/-- Definitional equation for `witness3DG`. -/
theorem witness3DG_def :
    witness3DG = fun p : EuclideanSpace ℝ (Fin 3) ↦
      (p 0 : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I := by rfl

/-- Evaluation formula for `witness3DG`. -/
@[simp] theorem witness3DG_apply (p : EuclideanSpace ℝ (Fin 3)) :
    witness3DG p = (p 0 : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I := by rfl

/-- Numerator `f(x, y, z) = (x + x² + i(x + y)) exp(i z)` of the 3D witness on `B(0, 1) ⊂ ℝ³`. -/
noncomputable def witness3DF (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((p 0 + p 0 ^ 2 : ℝ) : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I) *
    Complex.exp ((p 2 : ℂ) * Complex.I)

/-- Definitional equation for `witness3DF`. -/
theorem witness3DF_def :
    witness3DF = fun p : EuclideanSpace ℝ (Fin 3) ↦
      (((p 0 + p 0 ^ 2 : ℝ) : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((p 2 : ℂ) * Complex.I) := by rfl

/-- Evaluation formula for `witness3DF`. -/
@[simp] theorem witness3DF_apply (p : EuclideanSpace ℝ (Fin 3)) :
    witness3DF p = (((p 0 + p 0 ^ 2 : ℝ) : ℂ) + ((p 0 + p 1 : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((p 2 : ℂ) * Complex.I) := by rfl

private noncomputable def witness3DGCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := witness3DG
      map_add' := fun p q ↦ by
        simp only [witness3DG_apply, PiLp.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun r p ↦ by
        simp only [witness3DG_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_add, RingHom.id_apply, Complex.real_smul]; ring }

/-- Non-degenerate 3D witness for the continuous quotient theorem: on `B(0, 1) ⊂ ℝ³`, `witness3DF`
and `witness3DG` are smooth with complex simple zeros along the 1D vertical segment
`{(0, 0, z) : |z| < 1}`, satisfy `Df = exp(i z) • Dg` with non-constant phase multiplier along the
zero manifold, are complex linearly related, and admit a continuous non-vanishing quotient. -/
theorem witness3D_theorem4 :
    ContDiffOn ℝ ∞ witness3DF (Metric.ball 0 1) ∧ ContDiffOn ℝ ∞ witness3DG (Metric.ball 0 1) ∧
    HasComplexSimpleZeros witness3DF (Metric.ball 0 1) ∧
    HasComplexSimpleZeros witness3DG (Metric.ball 0 1) ∧
    zeroSet witness3DF (Metric.ball 0 1) =
      {p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | p 0 = 0 ∧ p 1 = 0} ∧
    zeroSet witness3DG (Metric.ball 0 1) =
      {p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | p 0 = 0 ∧ p 1 = 0} ∧
    (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, witness3DF p = 0 →
      fderiv ℝ witness3DF p = Complex.exp ((p 2 : ℂ) * Complex.I) • fderiv ℝ witness3DG p) ∧
    (∃ p₁ ∈ zeroSet witness3DF (Metric.ball 0 1), ∃ p₂ ∈ zeroSet witness3DF (Metric.ball 0 1),
      derivRatioMatrix witness3DF witness3DG p₁ ≠ derivRatioMatrix witness3DF witness3DG p₂) ∧
    ComplexLinearlyRelated (Metric.ball 0 1) witness3DF witness3DG ∧
    (∃ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContinuousOn φ (Metric.ball 0 1) ∧
      (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, φ p ≠ 0) ∧
      ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, witness3DF p = witness3DG p * φ p) := by
  let hbase : EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦ witness3DG p + (p 0 : ℂ) ^ 2
  have hg_cd : ContDiff ℝ ∞ witness3DG := witness3DGCLM.contDiff
  have hexp_cd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp ((p 2 : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp (((coordC (2 : Fin 3)).contDiff).mul contDiff_const)
  have hf_eq : witness3DF = fun p ↦ hbase p * Complex.exp ((p 2 : ℂ) * Complex.I) := by
    ext p; simp only [witness3DF_apply, hbase, witness3DG_apply, Complex.ofReal_add,
      Complex.ofReal_pow]; ring
  have hf_cd : ContDiff ℝ ∞ witness3DF := by
    rw [hf_eq]; exact (hg_cd.add ((coordC (0 : Fin 3)).contDiff.pow 2)).mul hexp_cd
  have hzG : zeroSet witness3DG (Metric.ball 0 1) =
      {p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | p 0 = 0 ∧ p 1 = 0} := by
    ext p; simp only [mem_zeroSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun hgp ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
    obtain ⟨h0, h1⟩ := ofReal_add_ofReal_mul_I_eq_zero hgp; exact ⟨h0, by linarith⟩
  have hzF : zeroSet witness3DF (Metric.ball 0 1) =
      {p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 | p 0 = 0 ∧ p 1 = 0} := by
    ext p; simp only [mem_zeroSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hpB ↦ ⟨fun hfp ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
    obtain ⟨hre, him⟩ := ofReal_add_ofReal_mul_I_eq_zero
      ((mul_eq_zero.mp hfp).resolve_right (Complex.exp_ne_zero _))
    have hp0 := coord_eq_zero_of_add_sq_eq_zero hpB hre; exact ⟨hp0, by linarith⟩
  have hsG : HasComplexSimpleZeros witness3DG (Metric.ball 0 1) :=
    hasComplexSimpleZeros_iff.mpr fun a _ _ ↦ by
      change Function.Surjective (fderiv ℝ witness3DGCLM a); rw [ContinuousLinearMap.fderiv]
      exact fun w ↦ ⟨!₂[w.re, w.im - w.re, 0], by
        apply Complex.ext <;> simp [witness3DGCLM, witness3DG_apply]⟩
  have hfd_mul : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, witness3DF p = 0 →
      fderiv ℝ witness3DF p = Complex.exp ((p 2 : ℂ) * Complex.I) • fderiv ℝ witness3DG p := by
    intro p hpB hfp
    have hcoords : p 0 = 0 ∧ p 1 = 0 :=
      (Set.mem_ofPred_eq.mp (hzF ▸ mem_zeroSet_iff.mpr ⟨hpB, hfp⟩)).2
    have hh_fd : HasFDerivAt hbase (fderiv ℝ witness3DG p) p := by
      have hg_fd : HasFDerivAt witness3DG (fderiv ℝ witness3DG p) p := by
        change HasFDerivAt witness3DGCLM (fderiv ℝ witness3DGCLM p) p
        rw [ContinuousLinearMap.fderiv]; exact witness3DGCLM.hasFDerivAt
      convert hg_fd.add (hasFDerivAt_coord_sq_zero (0 : Fin 3) hcoords.1) using 1; simp
    rw [hf_eq]
    exact (hasFDerivAt_mul_of_continuousAt_of_eq_zero hh_fd
      (by simp [hbase, hcoords.1, hcoords.2]) hexp_cd.continuous.continuousAt).fderiv
  have hsF : HasComplexSimpleZeros witness3DF (Metric.ball 0 1) :=
    hasComplexSimpleZeros_iff.mpr fun a ha hfa w ↦ by
      rw [hfd_mul a ha hfa]
      have hga := (mem_zeroSet_iff.mp (hzG.symm ▸ hzF ▸ mem_zeroSet_iff.mpr ⟨ha, hfa⟩)).2
      obtain ⟨v, hv⟩ := hasComplexSimpleZeros_iff.mp hsG a ha hga
        ((Complex.exp ((a 2 : ℂ) * Complex.I))⁻¹ * w)
      exact ⟨v, by simp [hv]⟩
  have hclr : ComplexLinearlyRelated (Metric.ball 0 1) witness3DF witness3DG := by
    rw [complexLinearlyRelated_iff_exists_mul Metric.isOpen_ball
      (hf_cd.contDiffOn.of_le (by simp)) (hg_cd.contDiffOn.of_le (by simp))
      hsF hsG (hzF.trans hzG.symm)]
    exact fun a ha hfa ↦ ⟨Complex.exp ((a 2 : ℂ) * Complex.I), hfd_mul a ha hfa⟩
  have hnonconst : ∃ p₁ ∈ zeroSet witness3DF (Metric.ball 0 1),
      ∃ p₂ ∈ zeroSet witness3DF (Metric.ball 0 1),
      derivRatioMatrix witness3DF witness3DG p₁ ≠ derivRatioMatrix witness3DF witness3DG p₂ := by
    let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1 / 2]
    have hp₁B : p₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [show p₁ = 0 by ext i; fin_cases i <;> simp [p₁]]; exact Metric.mem_ball_self zero_lt_one
    have hp₂B : p₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq,
        show ∑ i : Fin 3, ‖p₂ i‖ ^ 2 = (1 / 4 : ℝ) by simp [p₂, Fin.sum_univ_three]; norm_num]
      exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq Real.sqrt_one
    have hp₁Z : p₁ ∈ zeroSet witness3DF (Metric.ball 0 1) := by
      rw [hzF]; exact ⟨hp₁B, by simp [p₁], by simp [p₁]⟩
    have hp₂Z : p₂ ∈ zeroSet witness3DF (Metric.ball 0 1) := by
      rw [hzF]; exact ⟨hp₂B, by simp [p₂], by simp [p₂]⟩
    refine ⟨p₁, hp₁Z, p₂, hp₂Z, ?_⟩
    have hmat : ∀ p ∈ zeroSet witness3DF (Metric.ball 0 1),
        derivRatioMatrix witness3DF witness3DG p =
          scaledRotationMatrix (Real.cos (p 2)) (Real.sin (p 2)) := by
      intro p hpZ
      have hpB := (mem_zeroSet_iff.mp hpZ).1
      have hpG : witness3DG p = 0 := (mem_zeroSet_iff.mp (hzG.symm ▸ hzF ▸ hpZ)).2
      have hcomp : fderiv ℝ witness3DF p =
          (Complex.exp ((p 2 : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
            (fderiv ℝ witness3DG p) := by
        rw [hfd_mul p hpB (mem_zeroSet_iff.mp hpZ).2]; ext v; simp
      rw [derivRatioMatrix_def,
        derivRatio_eq_of_comp (hasComplexSimpleZeros_iff.mp hsG p hpB hpG) hcomp,
        toComplexMatrix_complexSmul]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hmat p₁ hp₁Z, hmat p₂ hp₂Z]
    intro heq
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) heq
    simp only [scaledRotationMatrix_10, p₁, p₂, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.sin_zero] at h10
    have hsin : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  exact ⟨hf_cd.contDiffOn, hg_cd.contDiffOn, hsF, hsG, hzF, hzG, hfd_mul, hnonconst, hclr,
    (complex_quotient_nD_euclidean_iff Metric.isOpen_ball (hf_cd.contDiffOn.of_le (by simp))
      (hg_cd.contDiffOn.of_le (by simp)) hsF hsG (hzF.trans hzG.symm)).mpr hclr⟩

end Papers.arxiv_2602_09958
