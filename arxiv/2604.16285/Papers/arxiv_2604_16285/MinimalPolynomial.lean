module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter T. J. Bradshaw, Marcus Gouveia, Jonte
   R. Hance, "How to unitarily map between any two pure states with a single closed-form
   exponential", arXiv:2604.16285 (v1), https://arxiv.org/abs/2604.16285. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.MinimalPolynomial
public import Papers.arxiv_2604_16285.Annihilating
public import Papers.arxiv_2604_16285.Defs
public import Papers.arxiv_2604_16285.SpectralProjectors
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Minimal Polynomials of `t(a; b)`

Formalizes the exact minimal polynomial classification for `t(a; b)` over `ℂ` in both Case i
(`H ≠ 0`) and Case ii (`H = 0, t(a; b) ≠ 0`), recalling the canonical `PaperLib` theorems
together with the low-dimensional and printed polynomial counterexamples (`Notes 2` and `3`).

## Main results

- `natDegree_minpoly_unitaryGenerator_le`: universal degree bound `≤ 3`.
- Case i (`H ≠ 0`): `minpoly_unitaryGenerator_of_span_eq_top`,
  `minpoly_unitaryGenerator_of_span_ne_top`, `minpoly_unitaryGenerator_of_finrank_ge_three`,
  `minpoly_unitaryGenerator_of_not_finiteDimensional`, `annihilatingPoly_ne_minpoly_dim_two`.
- Case ii (`H = 0, t(a; b) ≠ 0`): `edgePrintedPoly_aeval_ne_zero`,
  `edgePrintedPoly_counterexample`, `minpoly_unitaryGenerator_of_edge_span_eq_top`,
  `edgeAnnihilatingPoly_ne_minpoly_dim_one`, `minpoly_unitaryGenerator_of_edge_span_ne_top`,
  `minpoly_unitaryGenerator_of_edge_finrank_ge_two`,
  `minpoly_unitaryGenerator_of_edge_not_finiteDimensional`.

## Source correspondence

Formalizes Section 4 (`main.tex`, lines 126–137 and 151–156,
equations (12) and (16)) without requiring `[CompleteSpace H]`.
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace Polynomial

section CaseOneMinpoly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma aeval_apply_of_eigen {T : H →L[ℂ] H} {w : H} {μ : ℂ}
    (hw : T w = μ • w) (p : ℂ[X]) :
    Polynomial.aeval T p w = p.eval μ • w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_apply, hp, hq, eval_add, add_smul]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (T ^ k) w = μ ^ k • w := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hk, map_smul,
          hw, smul_smul, pow_succ]
    rw [aeval_monomial, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hpow, eval_monomial,
      smul_smul]

/-- The minimal polynomial of `t(a; b)` over `ℂ` has degree at most `3`. -/
theorem natDegree_minpoly_unitaryGenerator_le (a b : H) :
    (minpoly ℂ (unitaryGenerator a b)).natDegree ≤ 3 := by
  have hdeg := minpoly.degree_le_of_ne_zero ℂ (unitaryGenerator a b)
    (annihilatingPoly_monic a b).ne_zero (aeval_annihilatingPoly a b)
  have hnat := Polynomial.natDegree_le_natDegree hdeg
  rw [annihilatingPoly_def, natDegree_mul X_ne_zero (quadFactorPoly_monic a b).ne_zero,
    natDegree_X, quadFactorPoly_natDegree] at hnat
  exact hnat

/-- When `H(a, b) ≠ 0` and `span ℂ {a, b} = ⊤`, the minimal polynomial is `x² + 2iωx + H²`. -/
theorem minpoly_unitaryGenerator_of_span_eq_top {a b : H} (hH : bigInner a b ≠ 0)
    (hspan : Submodule.span ℂ ({a, b} : Set H) = ⊤) :
    minpoly ℂ (unitaryGenerator a b) = quadFactorPoly a b :=
  InnerProductSpace.minpoly_unitaryGenerator_of_span_eq_top hH hspan

/-- When `H(a, b) ≠ 0` and `span ℂ {a, b} ≠ ⊤`, the minimal polynomial is
`x(x² + 2iωx + H²)` (eq. (12)). -/
theorem minpoly_unitaryGenerator_of_span_ne_top {a b : H} (hH : bigInner a b ≠ 0)
    (hspan : Submodule.span ℂ ({a, b} : Set H) ≠ ⊤) :
    minpoly ℂ (unitaryGenerator a b) = annihilatingPoly a b :=
  InnerProductSpace.minpoly_unitaryGenerator_of_span_ne_top hH hspan

/-- Corollary: when `H(a, b) ≠ 0` and `3 ≤ Module.finrank ℂ H`, the minimal polynomial has
degree `3`. -/
theorem minpoly_unitaryGenerator_of_finrank_ge_three
    {a b : H} (hH : bigInner a b ≠ 0) (hdim : 3 ≤ Module.finrank ℂ H) :
    minpoly ℂ (unitaryGenerator a b) = annihilatingPoly a b := by
  classical
  refine minpoly_unitaryGenerator_of_span_ne_top hH ?_
  intro hspan
  have hle : Module.finrank ℂ (Submodule.span ℂ ({a, b} : Set H)) ≤ 2 := by
    have h1 := finrank_span_le_card (R := ℂ) ({a, b} : Set H)
    have h2 : ({a, b} : Set H).toFinset.card ≤ 2 := by
      simpa using Finset.card_le_two (a := a) (b := b)
    omega
  rw [hspan, finrank_top] at hle
  omega

/-- Corollary: when `H(a, b) ≠ 0` and `H` is infinite-dimensional, the minimal polynomial has
degree `3`. -/
theorem minpoly_unitaryGenerator_of_not_finiteDimensional {a b : H}
    (hH : bigInner a b ≠ 0) (hinf : ¬ FiniteDimensional ℂ H) :
    minpoly ℂ (unitaryGenerator a b) = annihilatingPoly a b := by
  refine minpoly_unitaryGenerator_of_span_ne_top hH ?_
  intro hspan
  apply hinf
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ ({a, b} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite ({a, b} : Set H))
  rw [hspan] at hfd
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H))

/-- Note 2 counterexample (`main.tex:132`, eq. (12)): on `ℂ²`, `a = e₀` and `b = e₁` have
`H(a, b) ≠ 0` yet `minpoly ℂ (unitaryGenerator a b) ≠ annihilatingPoly a b`. -/
theorem annihilatingPoly_ne_minpoly_dim_two :
    bigInner (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) ≠ 0 ∧
    minpoly ℂ (unitaryGenerator
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) ≠
    annihilatingPoly
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  let a : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have ho := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2))
  have ha1 : ‖a‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
  have hb1 : ‖b‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 1
  have hab : ⟪a, b⟫_ℂ = 0 := by simpa [a, b] using ho 0 1
  have hHsq : bigInnerSq a b = 1 := by
    rw [bigInnerSq_def, ha1, hb1, hab]
    norm_num
  have hH : bigInner a b ≠ 0 := by
    rw [bigInner_def, hHsq, Real.sqrt_one]
    exact one_ne_zero
  refine ⟨hH, ?_⟩
  have hspan : Submodule.span ℂ ({a, b} : Set (EuclideanSpace ℂ (Fin 2))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • a + x 1 • b := by
      ext i
      fin_cases i <;> simp [a, b]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  rw [minpoly_unitaryGenerator_of_span_eq_top hH hspan]
  intro heq
  have hdeg := congrArg Polynomial.natDegree heq
  have ha_deg : (annihilatingPoly a b).natDegree = 3 := by
    rw [annihilatingPoly_def, natDegree_mul X_ne_zero (quadFactorPoly_monic a b).ne_zero,
      natDegree_X, quadFactorPoly_natDegree]
  rw [quadFactorPoly_natDegree, ha_deg] at hdeg
  exact absurd hdeg (by norm_num)

end CaseOneMinpoly

section CaseTwoMinpoly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Note 3 (`main.tex:155`, eq. (16)): the literally printed polynomial `n(x) = x(x + 2iωx)` does
not annihilate `t(a; b)` when `H(a, b) = 0` and `t(a; b) ≠ 0`. -/
theorem edgePrintedPoly_aeval_ne_zero {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    Polynomial.aeval (unitaryGenerator a b) (edgePrintedPoly a b) ≠ 0 := by
  have ha : a ≠ 0 := left_ne_zero_of_unitaryGenerator_ne_zero ht
  have hω : symplecticForm a b ≠ 0 := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hta := unitaryGenerator_apply_left_of_bigInner_eq_zero hH
  intro h0
  have hev := congrArg (fun S : H →L[ℂ] H => S a) h0
  rw [zero_apply, aeval_apply_of_eigen hta] at hev
  rcases smul_eq_zero.mp hev with hroot | ha0
  · rw [edgePrintedPoly_def] at hroot
    simp only [eval_mul, eval_add, eval_X, eval_C] at hroot
    have hμ : (-2 * Complex.I * (symplecticForm a b : ℂ)) ≠ 0 := by
      simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
    have hfac : (1 + 2 * Complex.I * (symplecticForm a b : ℂ)) ≠ 0 := by
      intro h1
      have hre := congrArg Complex.re h1
      simp at hre
    have hroot' : (-2 * Complex.I * (symplecticForm a b : ℂ)) *
        ((-2 * Complex.I * (symplecticForm a b : ℂ)) *
          (1 + 2 * Complex.I * (symplecticForm a b : ℂ))) = 0 := by
      linear_combination hroot
    rcases mul_eq_zero.mp hroot' with h | h
    · exact hμ h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact hμ h'
      · exact hfac h'
  · exact ha ha0

/-- Concrete Note 3 counterexample on `ℂ` with `a = 1`, `b = i`. -/
theorem edgePrintedPoly_counterexample :
    bigInner (1 : ℂ) Complex.I = 0 ∧
    unitaryGenerator (1 : ℂ) Complex.I ≠ 0 ∧
    Polynomial.aeval (unitaryGenerator (1 : ℂ) Complex.I)
      (edgePrintedPoly (1 : ℂ) Complex.I) ≠ 0 := by
  have hH : bigInner (1 : ℂ) Complex.I = 0 := by
    rw [bigInner_def, bigInnerSq_def]
    simp
  have ht : unitaryGenerator (1 : ℂ) Complex.I ≠ 0 := by
    intro h0
    have h1 := congrArg (fun S : ℂ →L[ℂ] ℂ => S 1) h0
    rw [unitaryGenerator_apply, zero_apply] at h1
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one,
      Complex.conj_I, smul_eq_mul, sub_neg_eq_add] at h1
    have h2 : (2 * Complex.I : ℂ) = 0 := by linear_combination h1
    have him := congrArg Complex.im h2
    simp at him
  exact ⟨hH, ht, edgePrintedPoly_aeval_ne_zero hH ht⟩

/-- When `H(a, b) = 0`, `t(a; b) ≠ 0`, and `span ℂ {a} = ⊤`, the minimal polynomial is
`x + 2iω`. -/
theorem minpoly_unitaryGenerator_of_edge_span_eq_top {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0)
    (hspan : Submodule.span ℂ ({a} : Set H) = ⊤) :
    minpoly ℂ (unitaryGenerator a b) = edgeLinearPoly a b :=
  InnerProductSpace.minpoly_unitaryGenerator_of_edge_span_eq_top hH ht hspan

/-- Concrete Note 2/3-type 1-dimensional counterexample on `ℂ` (`a = 1, b = i`), where
`edgeAnnihilatingPoly` is not minimal. -/
theorem edgeAnnihilatingPoly_ne_minpoly_dim_one :
    bigInner (1 : ℂ) Complex.I = 0 ∧
    unitaryGenerator (1 : ℂ) Complex.I ≠ 0 ∧
    minpoly ℂ (unitaryGenerator (1 : ℂ) Complex.I) ≠
      edgeAnnihilatingPoly (1 : ℂ) Complex.I := by
  rcases edgePrintedPoly_counterexample with ⟨hH, ht, _⟩
  refine ⟨hH, ht, ?_⟩
  have hspan : Submodule.span ℂ ({(1 : ℂ)} : Set ℂ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact Submodule.mem_span_singleton.mpr ⟨x, by simp⟩
  rw [minpoly_unitaryGenerator_of_edge_span_eq_top hH ht hspan]
  intro heq
  have hdeg := congrArg Polynomial.natDegree heq
  have hlin : (edgeLinearPoly (1 : ℂ) Complex.I).natDegree = 1 := by
    rw [edgeLinearPoly_eq_X_sub_C, natDegree_X_sub_C]
  have hann : (edgeAnnihilatingPoly (1 : ℂ) Complex.I).natDegree = 2 := by
    rw [edgeAnnihilatingPoly_def,
      natDegree_mul X_ne_zero (edgeLinearPoly_monic (1 : ℂ) Complex.I).ne_zero, natDegree_X,
      hlin]
  rw [hlin, hann] at hdeg
  exact absurd hdeg (by norm_num)

/-- When `H(a, b) = 0`, `t(a; b) ≠ 0`, and `span ℂ {a} ≠ ⊤`, the minimal polynomial is
`x(x + 2iω)` (eq. (16)). -/
theorem minpoly_unitaryGenerator_of_edge_span_ne_top {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0)
    (hspan : Submodule.span ℂ ({a} : Set H) ≠ ⊤) :
    minpoly ℂ (unitaryGenerator a b) = edgeAnnihilatingPoly a b :=
  InnerProductSpace.minpoly_unitaryGenerator_of_edge_span_ne_top hH ht hspan

/-- Corollary: when `H(a, b) = 0`, `t(a; b) ≠ 0`, and `2 ≤ Module.finrank ℂ H`, the minimal
polynomial is `x(x + 2iω)`. -/
theorem minpoly_unitaryGenerator_of_edge_finrank_ge_two
    {a b : H} (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0)
    (hdim : 2 ≤ Module.finrank ℂ H) :
    minpoly ℂ (unitaryGenerator a b) = edgeAnnihilatingPoly a b := by
  classical
  refine minpoly_unitaryGenerator_of_edge_span_ne_top hH ht ?_
  intro hspan
  have hle : Module.finrank ℂ (Submodule.span ℂ ({a} : Set H)) ≤ 1 := by
    have h1 := finrank_span_le_card (R := ℂ) ({a} : Set H)
    have h2 : ({a} : Set H).toFinset.card ≤ 1 := by simp
    omega
  rw [hspan, finrank_top] at hle
  omega

/-- Corollary: when `H(a, b) = 0`, `t(a; b) ≠ 0`, and `H` is infinite-dimensional, the minimal
polynomial is `x(x + 2iω)`. -/
theorem minpoly_unitaryGenerator_of_edge_not_finiteDimensional
    {a b : H} (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0)
    (hinf : ¬ FiniteDimensional ℂ H) :
    minpoly ℂ (unitaryGenerator a b) = edgeAnnihilatingPoly a b := by
  refine minpoly_unitaryGenerator_of_edge_span_ne_top hH ht ?_
  intro hspan
  apply hinf
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ ({a} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite ({a} : Set H))
  rw [hspan] at hfd
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H))

end CaseTwoMinpoly

end Papers.arxiv_2604_16285
