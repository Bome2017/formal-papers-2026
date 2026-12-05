module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin
   Li, Ye Ji, Chun-Gang Zhu, "Bijectivity analysis of rational T-spline surfaces via Bernstein
   representations", arXiv:2608.09838, https://arxiv.org/abs/2608.09838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_09838.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Jacobian, Gram Determinant, and Bernstein Representation for Rational Bézier Patches

Element-wise Jacobian matrices, Gram matrices, Cauchy–Schwarz determinant nonnegativity, and exact
tensor-product Bernstein representations of the Gram determinant numerator for rational and
non-rational bivariate Bézier patches:

- **Jacobian and Gram matrices**: `Papers.arxiv_2608_09838.jacobianMatrix` and
  `Papers.arxiv_2608_09838.gramMatrix` for maps
  `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)`, equivalence with `Matrix.gram`, explicit
  determinant formula `det = ⟨u, u⟩⟨v, v⟩ - ⟨u, v⟩²`, and unconditional nonnegativity
  `Papers.arxiv_2608_09838.gramMatrix_det_nonneg`.
- **Rational Bézier derivative fields and Bernstein construction**: `RationalBezierPatch.uField`
  and `RationalBezierPatch.vField` together with their Bernstein control nets
  `RationalBezierPatch.uFieldCtrl`, `RationalBezierPatch.vFieldCtrl`, inner-product nets
  `RationalBezierPatch.gramACtrl`, `RationalBezierPatch.gramBCtrl`, `RationalBezierPatch.gramCCtrl`,
  and quartic-product nets `RationalBezierPatch.gramECtrl`, `RationalBezierPatch.gramFCtrl`,
  `RationalBezierPatch.gramNumerator` of bi-degree $(8p + 6, 8q + 6)$ for bi-degree
  $(p + 1, q + 1)$ patches.
- **Rational and non-rational Gram–Bernstein theorems**: Fréchet differentiability and smoothness of
  `RationalBezierPatch.evalVec` away from $W^e = 0$, the Bernstein expansion
  `RationalBezierPatch.det_gramMatrix_evalVec_eq_bernstein`, unconditional nonnegativity
  `RationalBezierPatch.patch_gramNumerator_nonneg`, corner identities, and the non-rational
  bi-degree $(4m + 2, 4n + 2)$ counterpart `Papers.arxiv_2608_09838.nonRationalGramNumerator`
  with corner interpolation identities.

## Main declarations

- `Papers.arxiv_2608_09838.jacobianMatrix`, `Papers.arxiv_2608_09838.gramMatrix`,
  `Papers.arxiv_2608_09838.gramMatrix_eq_gram`,
  `Papers.arxiv_2608_09838.det_gramMatrix_eq`, `Papers.arxiv_2608_09838.gramMatrix_det_nonneg`,
  `Papers.arxiv_2608_09838.jacobianMatrix_eq_of_hasFDerivAt`,
  `Papers.arxiv_2608_09838.gramMatrix_eq_gram_of_hasFDerivAt`,
  `Papers.arxiv_2608_09838.det_gramMatrix_eq_of_hasFDerivAt`
- `Papers.arxiv_2608_09838.RationalBezierPatch.uField`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.vField`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.uFieldCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.vFieldCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramACtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramBCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramCCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramECtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramFCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator`
- `Papers.arxiv_2608_09838.RationalBezierPatch.uField_eq_patch`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.vField_eq_patch`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.hasFDerivAt_evalVec`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.contDiffAt_evalVec`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_eq`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_eq_bernstein`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.patch_gramNumerator_nonneg`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_zero_zero`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_last_zero`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_zero_last`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator_last_last`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_zero_zero`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_one_zero`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_zero_one`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_one_one`
- `Papers.arxiv_2608_09838.nonRationalGramNumerator`,
  `Papers.arxiv_2608_09838.det_gramMatrix_patchVec_eq_bernstein`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_zero_zero`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_last_zero`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_zero_last`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_last_last`

## Source correspondence

From `jssc-module.tex` (`arXiv:2608.09838v1`):
- Section 3.1: `Papers.arxiv_2608_09838.RationalBezierPatch.uField`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.vField`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.hasFDerivAt_evalVec`.
- Section 3.2 (, Eq. `\eqref{eq:JeTJe-final}`):
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_eq`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.det_gramMatrix_evalVec_eq_bernstein`.
- Section 3.4: `Papers.arxiv_2608_09838.nonRationalGramNumerator`,
  `Papers.arxiv_2608_09838.det_gramMatrix_patchVec_eq_bernstein`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_zero_zero`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_last_zero`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_zero_last`,
  `Papers.arxiv_2608_09838.nonRationalGramNumerator_last_last`.
- Appendix A: `Papers.arxiv_2608_09838.RationalBezierPatch.uFieldCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.vFieldCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramACtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramBCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramCCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramECtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramFCtrl`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.gramNumerator`.

## Formalization Notes

- In Section 3.2 and Appendix A, the bi-degree $(p, q)$ uses $p - 1$, $q - 1$, $4p - 2$, $4q - 2$,
  $8p - 2$, $8q - 2$, which implicitly requires $p, q \ge 1$; likewise Section 3.4 implicitly
  requires $m, n \ge 1$. Here these positive bi-degrees are written as $(p + 1, q + 1)$ and
  $(m + 1, n + 1)$ so the reduced degrees are $(8p + 6, 8q + 6)$ and $(4m + 2, 4n + 2)$.
- In Section 3.2, the rational identity `\eqref{eq:JeTJe-final}` requires the nonvanishing
  denominator condition $W^e(\xi, \eta) \neq 0$, made explicit as `hW : P.denom ξ η ≠ 0`.
- In Appendix A, the formula for $F^e_{rs}$ writes $C^e_{r_2}$ with a missing second subscript
  $s_2$ for $C^e_{r_2 s_2}$.
- Section 3.1 writes $\mathbb{R}^3$ for the codomain, whereas the formalization holds in arbitrary
  ambient dimension `d : ℕ` (`EuclideanSpace ℝ (Fin d)`).
-/

@[expose] public section

namespace Papers.arxiv_2608_09838

open PaperLib

section JacobianGram

open scoped Matrix

/-- Jacobian matrix of `f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)` at `z` in the
standard orthonormal bases `EuclideanSpace.basisFun`. -/
noncomputable def jacobianMatrix {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin d) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ f z).toLinearMap

/-- Definitional unfolding of `Papers.arxiv_2608_09838.jacobianMatrix`. -/
theorem jacobianMatrix_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix f z =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ f z).toLinearMap := rfl

@[simp, grind =]
theorem jacobianMatrix_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) (i : Fin d) (j : Fin 2) :
    jacobianMatrix f z i j = (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ j)) i := by
  rw [jacobianMatrix_def, LinearMap.toMatrix_apply]
  rfl

/-- First fundamental form (Gram matrix) $\mathcal{J}(z)^\top \mathcal{J}(z)$ of
`f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)` at `z`. -/
noncomputable def gramMatrix {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jacobianMatrix f z)ᵀ * jacobianMatrix f z

/-- Definitional unfolding of `Papers.arxiv_2608_09838.gramMatrix`. -/
theorem gramMatrix_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) :
    gramMatrix f z = (jacobianMatrix f z)ᵀ * jacobianMatrix f z := rfl

@[simp, grind =]
theorem gramMatrix_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) (j k : Fin 2) :
    gramMatrix f z j k =
      inner ℝ (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ j))
        (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ k)) := by
  rw [gramMatrix_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, jacobianMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `Papers.arxiv_2608_09838.gramMatrix f z` coincides with `Matrix.gram ℝ` applied to the two
Fréchet directional
derivatives along the standard basis vectors of `EuclideanSpace ℝ (Fin 2)`. -/
theorem gramMatrix_eq_gram {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) :
    gramMatrix f z =
      Matrix.gram ℝ ![fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  ext j k
  rw [gramMatrix_apply, Matrix.gram_apply]
  fin_cases j <;> fin_cases k <;> rfl

/-- Explicit $2 \times 2$ determinant formula for `Papers.arxiv_2608_09838.gramMatrix f z` in
terms of inner
products of the directional derivatives of `f` along the standard basis vectors. -/
theorem det_gramMatrix_eq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) :
    (gramMatrix f z).det =
      inner ℝ (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) *
        inner ℝ (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) -
      (inner ℝ (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1))) ^ 2 := by
  rw [Matrix.det_fin_two, gramMatrix_apply, gramMatrix_apply, gramMatrix_apply, gramMatrix_apply,
    real_inner_comm (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)), sq]

/-- Unconditional nonnegativity of the Gram determinant `(gramMatrix f z).det` by Cauchy–Schwarz. -/
theorem gramMatrix_det_nonneg {d : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (gramMatrix f z).det := by
  rw [det_gramMatrix_eq, sq]
  exact sub_nonneg.mpr (real_inner_mul_inner_self_le _ _)

private lemma fderiv_basisFun_zero_of_hasFDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} {u v : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight u +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight v) z) :
    fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0) = u := by
  rw [hf.fderiv]
  simp [EuclideanSpace.basisFun_apply]

private lemma fderiv_basisFun_one_of_hasFDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} {u v : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight u +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight v) z) :
    fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1) = v := by
  rw [hf.fderiv]
  simp [EuclideanSpace.basisFun_apply]

/-- When
`HasFDerivAt f ((EuclideanSpace.proj 0).smulRight u + (EuclideanSpace.proj 1).smulRight v) z`,
the Jacobian matrix `jacobianMatrix f z` has columns `u` and `v`. -/
theorem jacobianMatrix_eq_of_hasFDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} {u v : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight u +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight v) z) :
    jacobianMatrix f z = Matrix.of fun i j ↦ (![u, v] j) i := by
  ext i j
  rw [jacobianMatrix_apply, Matrix.of_apply]
  fin_cases j
  · change (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) i = u i
    rw [fderiv_basisFun_zero_of_hasFDerivAt hf]
  · change (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) i = v i
    rw [fderiv_basisFun_one_of_hasFDerivAt hf]

/-- When
`HasFDerivAt f ((EuclideanSpace.proj 0).smulRight u + (EuclideanSpace.proj 1).smulRight v) z`,
`gramMatrix f z` equals `Matrix.gram ℝ ![u, v]`. -/
theorem gramMatrix_eq_gram_of_hasFDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} {u v : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight u +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight v) z) :
    gramMatrix f z = Matrix.gram ℝ ![u, v] := by
  rw [gramMatrix_eq_gram, fderiv_basisFun_zero_of_hasFDerivAt hf,
    fderiv_basisFun_one_of_hasFDerivAt hf]

/-- Explicit $2 \times 2$ determinant formula for `gramMatrix f z` from `HasFDerivAt`. -/
theorem det_gramMatrix_eq_of_hasFDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin 2)} {u v : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight u +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight v) z) :
    (gramMatrix f z).det = inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 := by
  rw [det_gramMatrix_eq, fderiv_basisFun_zero_of_hasFDerivAt hf,
    fderiv_basisFun_one_of_hasFDerivAt hf]

end JacobianGram

section PatchHelpers

private lemma patch_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}
    (C₁ C₂ : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    Bezier.patch (fun r s ↦ C₁ r s - C₂ r s) ξ η =
      Bezier.patch C₁ ξ η - Bezier.patch C₂ ξ η := by
  have hneg : (fun r s ↦ C₁ r s - C₂ r s) = C₁ + (-1 : ℝ) • C₂ := by
    ext r s; simp [sub_eq_add_neg]
  rw [hneg, Bezier.patch_add, Bezier.patch_smul, neg_one_smul, sub_eq_add_neg]

private lemma patch_cast_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m m' n n' : ℕ} {C : Fin (m + 1) → Fin (n + 1) → E}
    {C' : Fin (m' + 1) → Fin (n' + 1) → E}
    (hm : m + 1 = m' + 1) (hn : n + 1 = n' + 1)
    (hC : ∀ r s, C' r s = C (r.cast hm.symm) (s.cast hn.symm)) (ξ η : ℝ) :
    Bezier.patch C' ξ η = Bezier.patch C ξ η := by
  have hm' : m = m' := by omega
  have hn' : n = n' := by omega
  subst hm' hn'
  congr 1; ext r s; exact hC r s

private lemma hasFDerivAt_patchVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (C : Fin (m + 2) → Fin (n + 2) → E) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch C (w 0) (w 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
          (Bezier.patch (Bezier.diffCtrlFst C) (z 0) (z 1)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (Bezier.patch (Bezier.diffCtrlSnd C) (z 0) (z 1)))
      z := by
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
  have hcomp := (Bezier.hasFDerivAt_patch C (z 0) (z 1)).comp z π.hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [π]

end PatchHelpers

namespace RationalBezierPatch

section AppendixA

variable {p q d : ℕ}

/-- First numerator tangent vector field
$\mathbf{U}^e(\xi, \eta) = \mathbf{F}^e_\xi(\xi, \eta) W^e(\xi, \eta) -
\mathbf{F}^e(\xi, \eta) W^e_\xi(\xi, \eta)$. -/
noncomputable def uField (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  P.denom ξ η • Bezier.patch (Bezier.diffCtrlFst P.homogCtrl) ξ η -
    Bezier.patch (Bezier.diffCtrlFst P.weight) ξ η • P.num ξ η

/-- Definitional unfolding of `RationalBezierPatch.uField`. -/
theorem uField_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.uField = fun ξ η ↦
      P.denom ξ η • Bezier.patch (Bezier.diffCtrlFst P.homogCtrl) ξ η -
        Bezier.patch (Bezier.diffCtrlFst P.weight) ξ η • P.num ξ η := rfl

@[simp, grind =]
theorem uField_apply (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    P.uField ξ η =
      P.denom ξ η • Bezier.patch (Bezier.diffCtrlFst P.homogCtrl) ξ η -
        Bezier.patch (Bezier.diffCtrlFst P.weight) ξ η • P.num ξ η := rfl

/-- Second numerator tangent vector field
$\mathbf{V}^e(\xi, \eta) = \mathbf{F}^e_\eta(\xi, \eta) W^e(\xi, \eta) -
\mathbf{F}^e(\xi, \eta) W^e_\eta(\xi, \eta)$. -/
noncomputable def vField (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  P.denom ξ η • Bezier.patch (Bezier.diffCtrlSnd P.homogCtrl) ξ η -
    Bezier.patch (Bezier.diffCtrlSnd P.weight) ξ η • P.num ξ η

/-- Definitional unfolding of `RationalBezierPatch.vField`. -/
theorem vField_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.vField = fun ξ η ↦
      P.denom ξ η • Bezier.patch (Bezier.diffCtrlSnd P.homogCtrl) ξ η -
        Bezier.patch (Bezier.diffCtrlSnd P.weight) ξ η • P.num ξ η := rfl

@[simp, grind =]
theorem vField_apply (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    P.vField ξ η =
      P.denom ξ η • Bezier.patch (Bezier.diffCtrlSnd P.homogCtrl) ξ η -
        Bezier.patch (Bezier.diffCtrlSnd P.weight) ξ η • P.num ξ η := rfl

/-- Explicit Bernstein control net $\mathbf{U}^e_{r,s}$ of bi-degree $(2p + 1, 2q + 2)$ for
`RationalBezierPatch.uField`. -/
noncomputable def uFieldCtrl (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (2 * p + 2)) (s : Fin (2 * q + 3)) : EuclideanSpace ℝ (Fin d) :=
  Bezier.prodPatch P.weight (Bezier.diffCtrlFst P.homogCtrl)
      (r.cast (by omega)) (s.cast (by omega)) -
    Bezier.prodPatch (Bezier.diffCtrlFst P.weight) P.homogCtrl
      (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `RationalBezierPatch.uFieldCtrl`. -/
theorem uFieldCtrl_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.uFieldCtrl = fun r s ↦
      Bezier.prodPatch P.weight (Bezier.diffCtrlFst P.homogCtrl)
          (r.cast (by omega)) (s.cast (by omega)) -
        Bezier.prodPatch (Bezier.diffCtrlFst P.weight) P.homogCtrl
          (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem uFieldCtrl_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (2 * p + 2)) (s : Fin (2 * q + 3)) :
    P.uFieldCtrl r s =
      Bezier.prodPatch P.weight (Bezier.diffCtrlFst P.homogCtrl)
          (r.cast (by omega)) (s.cast (by omega)) -
        Bezier.prodPatch (Bezier.diffCtrlFst P.weight) P.homogCtrl
          (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Bernstein patch identity $\mathbf{U}^e(\xi, \eta) = \mathcal{S}_{\mathbf{U}^e}(\xi, \eta)$. -/
theorem uField_eq_patch (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    P.uField ξ η = Bezier.patch P.uFieldCtrl ξ η := by
  rw [uField_apply, denom_apply, num_apply, Bezier.patch_smul_patch_eq,
    Bezier.patch_smul_patch_eq]
  symm
  calc
    Bezier.patch P.uFieldCtrl ξ η
      = Bezier.patch (fun (r : Fin (2 * p + 2)) (s : Fin (2 * q + 3)) ↦
          Bezier.prodPatch P.weight (Bezier.diffCtrlFst P.homogCtrl)
            (r.cast (by omega)) (s.cast (by omega))) ξ η -
          Bezier.patch (fun (r : Fin (2 * p + 2)) (s : Fin (2 * q + 3)) ↦
            Bezier.prodPatch (Bezier.diffCtrlFst P.weight) P.homogCtrl
              (r.cast (by omega)) (s.cast (by omega))) ξ η := by
        simp only [uFieldCtrl_def]; exact patch_sub _ _ ξ η
    _ = Bezier.patch (Bezier.prodPatch P.weight (Bezier.diffCtrlFst P.homogCtrl)) ξ η -
          Bezier.patch (Bezier.prodPatch (Bezier.diffCtrlFst P.weight) P.homogCtrl) ξ η := by
        congr 1
        · apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
        · apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl

/-- Explicit Bernstein control net $\mathbf{V}^e_{r,s}$ of bi-degree $(2p + 2, 2q + 1)$ for
`RationalBezierPatch.vField`. -/
noncomputable def vFieldCtrl (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (2 * p + 3)) (s : Fin (2 * q + 2)) : EuclideanSpace ℝ (Fin d) :=
  Bezier.prodPatch P.weight (Bezier.diffCtrlSnd P.homogCtrl)
      (r.cast (by omega)) (s.cast (by omega)) -
    Bezier.prodPatch (Bezier.diffCtrlSnd P.weight) P.homogCtrl
      (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `RationalBezierPatch.vFieldCtrl`. -/
theorem vFieldCtrl_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.vFieldCtrl = fun r s ↦
      Bezier.prodPatch P.weight (Bezier.diffCtrlSnd P.homogCtrl)
          (r.cast (by omega)) (s.cast (by omega)) -
        Bezier.prodPatch (Bezier.diffCtrlSnd P.weight) P.homogCtrl
          (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem vFieldCtrl_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (2 * p + 3)) (s : Fin (2 * q + 2)) :
    P.vFieldCtrl r s =
      Bezier.prodPatch P.weight (Bezier.diffCtrlSnd P.homogCtrl)
          (r.cast (by omega)) (s.cast (by omega)) -
        Bezier.prodPatch (Bezier.diffCtrlSnd P.weight) P.homogCtrl
          (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Bernstein patch identity $\mathbf{V}^e(\xi, \eta) = \mathcal{S}_{\mathbf{V}^e}(\xi, \eta)$. -/
theorem vField_eq_patch (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    P.vField ξ η = Bezier.patch P.vFieldCtrl ξ η := by
  rw [vField_apply, denom_apply, num_apply, Bezier.patch_smul_patch_eq,
    Bezier.patch_smul_patch_eq]
  symm
  calc
    Bezier.patch P.vFieldCtrl ξ η
      = Bezier.patch (fun (r : Fin (2 * p + 3)) (s : Fin (2 * q + 2)) ↦
          Bezier.prodPatch P.weight (Bezier.diffCtrlSnd P.homogCtrl)
            (r.cast (by omega)) (s.cast (by omega))) ξ η -
          Bezier.patch (fun (r : Fin (2 * p + 3)) (s : Fin (2 * q + 2)) ↦
            Bezier.prodPatch (Bezier.diffCtrlSnd P.weight) P.homogCtrl
              (r.cast (by omega)) (s.cast (by omega))) ξ η := by
        simp only [vFieldCtrl_def]; exact patch_sub _ _ ξ η
    _ = Bezier.patch (Bezier.prodPatch P.weight (Bezier.diffCtrlSnd P.homogCtrl)) ξ η -
          Bezier.patch (Bezier.prodPatch (Bezier.diffCtrlSnd P.weight) P.homogCtrl) ξ η := by
        congr 1
        · apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
        · apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl

/-- Explicit Bernstein control net $A^e_{r,s}$ of bi-degree $(4p + 2, 4q + 4)$ for
$\langle \mathbf{U}^e, \mathbf{U}^e \rangle$. -/
noncomputable def gramACtrl (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (4 * p + 3)) (s : Fin (4 * q + 5)) : ℝ :=
  Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.uFieldCtrl P.uFieldCtrl
    (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `RationalBezierPatch.gramACtrl`. -/
theorem gramACtrl_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramACtrl = fun r s ↦
      Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.uFieldCtrl P.uFieldCtrl
        (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem gramACtrl_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (4 * p + 3)) (s : Fin (4 * q + 5)) :
    P.gramACtrl r s =
      Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.uFieldCtrl P.uFieldCtrl
        (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Evaluation of `gramACtrl` as $\langle \mathbf{U}^e(\xi, \eta), \mathbf{U}^e(\xi, \eta) \rangle$.
-/
theorem gramACtrl_eval_eq (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    Bezier.patch P.gramACtrl ξ η = inner ℝ (P.uField ξ η) (P.uField ξ η) := by
  have hcast : Bezier.patch P.gramACtrl ξ η =
      Bezier.patch (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
        P.uFieldCtrl P.uFieldCtrl) ξ η := by
    simp only [gramACtrl_def]
    apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
  rw [hcast, ← Bezier.convPatch_eval_eq (innerₗ (EuclideanSpace ℝ (Fin d))),
    ← uField_eq_patch, innerₗ_apply_apply]

/-- Explicit Bernstein control net $B^e_{r,s}$ of bi-degree $(4p + 4, 4q + 2)$ for
$\langle \mathbf{V}^e, \mathbf{V}^e \rangle$. -/
noncomputable def gramBCtrl (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (4 * p + 5)) (s : Fin (4 * q + 3)) : ℝ :=
  Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.vFieldCtrl P.vFieldCtrl
    (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `RationalBezierPatch.gramBCtrl`. -/
theorem gramBCtrl_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramBCtrl = fun r s ↦
      Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.vFieldCtrl P.vFieldCtrl
        (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem gramBCtrl_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (4 * p + 5)) (s : Fin (4 * q + 3)) :
    P.gramBCtrl r s =
      Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.vFieldCtrl P.vFieldCtrl
        (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Evaluation of `gramBCtrl` as $\langle \mathbf{V}^e(\xi, \eta), \mathbf{V}^e(\xi, \eta) \rangle$.
-/
theorem gramBCtrl_eval_eq (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    Bezier.patch P.gramBCtrl ξ η = inner ℝ (P.vField ξ η) (P.vField ξ η) := by
  have hcast : Bezier.patch P.gramBCtrl ξ η =
      Bezier.patch (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
        P.vFieldCtrl P.vFieldCtrl) ξ η := by
    simp only [gramBCtrl_def]
    apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
  rw [hcast, ← Bezier.convPatch_eval_eq (innerₗ (EuclideanSpace ℝ (Fin d))),
    ← vField_eq_patch, innerₗ_apply_apply]

/-- Explicit Bernstein control net $C^e_{r,s}$ of bi-degree $(4p + 3, 4q + 3)$ for
$\langle \mathbf{U}^e, \mathbf{V}^e \rangle$. -/
noncomputable def gramCCtrl (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (4 * p + 4)) (s : Fin (4 * q + 4)) : ℝ :=
  Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.uFieldCtrl P.vFieldCtrl
    (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `RationalBezierPatch.gramCCtrl`. -/
theorem gramCCtrl_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramCCtrl = fun r s ↦
      Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.uFieldCtrl P.vFieldCtrl
        (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem gramCCtrl_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (4 * p + 4)) (s : Fin (4 * q + 4)) :
    P.gramCCtrl r s =
      Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d))) P.uFieldCtrl P.vFieldCtrl
        (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Evaluation of `gramCCtrl` as $\langle \mathbf{U}^e(\xi, \eta), \mathbf{V}^e(\xi, \eta) \rangle$.
-/
theorem gramCCtrl_eval_eq (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    Bezier.patch P.gramCCtrl ξ η = inner ℝ (P.uField ξ η) (P.vField ξ η) := by
  have hcast : Bezier.patch P.gramCCtrl ξ η =
      Bezier.patch (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
        P.uFieldCtrl P.vFieldCtrl) ξ η := by
    simp only [gramCCtrl_def]
    apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
  rw [hcast, ← Bezier.convPatch_eval_eq (innerₗ (EuclideanSpace ℝ (Fin d))),
    ← uField_eq_patch, ← vField_eq_patch, innerₗ_apply_apply]

/-- Explicit Bernstein control net $E^e_{r,s}$ of bi-degree $(8p + 6, 8q + 6)$ for
$\langle \mathbf{U}^e, \mathbf{U}^e \rangle \langle \mathbf{V}^e, \mathbf{V}^e \rangle$. -/
noncomputable def gramECtrl (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (8 * p + 7)) (s : Fin (8 * q + 7)) : ℝ :=
  Bezier.prodPatch P.gramACtrl P.gramBCtrl (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `RationalBezierPatch.gramECtrl`. -/
theorem gramECtrl_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramECtrl = fun r s ↦
      Bezier.prodPatch P.gramACtrl P.gramBCtrl (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem gramECtrl_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (8 * p + 7)) (s : Fin (8 * q + 7)) :
    P.gramECtrl r s =
      Bezier.prodPatch P.gramACtrl P.gramBCtrl (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Evaluation of `gramECtrl` as
$\langle \mathbf{U}^e, \mathbf{U}^e \rangle \langle \mathbf{V}^e, \mathbf{V}^e \rangle$. -/
theorem gramECtrl_eval_eq (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    Bezier.patch P.gramECtrl ξ η =
      inner ℝ (P.uField ξ η) (P.uField ξ η) * inner ℝ (P.vField ξ η) (P.vField ξ η) := by
  have hcast : Bezier.patch P.gramECtrl ξ η =
      Bezier.patch (Bezier.prodPatch P.gramACtrl P.gramBCtrl) ξ η := by
    simp only [gramECtrl_def]
    apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
  rw [hcast, ← Bezier.patch_mul_patch_eq, gramACtrl_eval_eq, gramBCtrl_eval_eq]

/-- Explicit Bernstein control net $F^e_{r,s}$ of bi-degree $(8p + 6, 8q + 6)$ for
$\langle \mathbf{U}^e, \mathbf{V}^e \rangle^2$. -/
noncomputable def gramFCtrl (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (8 * p + 7)) (s : Fin (8 * q + 7)) : ℝ :=
  Bezier.prodPatch P.gramCCtrl P.gramCCtrl (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `RationalBezierPatch.gramFCtrl`. -/
theorem gramFCtrl_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramFCtrl = fun r s ↦
      Bezier.prodPatch P.gramCCtrl P.gramCCtrl (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem gramFCtrl_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (8 * p + 7)) (s : Fin (8 * q + 7)) :
    P.gramFCtrl r s =
      Bezier.prodPatch P.gramCCtrl P.gramCCtrl (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Evaluation of `gramFCtrl` as $\langle \mathbf{U}^e, \mathbf{V}^e \rangle^2$. -/
theorem gramFCtrl_eval_eq (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    Bezier.patch P.gramFCtrl ξ η = (inner ℝ (P.uField ξ η) (P.vField ξ η)) ^ 2 := by
  have hcast : Bezier.patch P.gramFCtrl ξ η =
      Bezier.patch (Bezier.prodPatch P.gramCCtrl P.gramCCtrl) ξ η := by
    simp only [gramFCtrl_def]
    apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
  rw [hcast, ← Bezier.patch_mul_patch_eq, gramCCtrl_eval_eq, sq]

/-- Explicit Bernstein control net $D^e_{r,s} = E^e_{r,s} - F^e_{r,s}$ of bi-degree
$(8p + 6, 8q + 6)$ for the rational Gram determinant numerator $N^e(\xi, \eta)$. -/
noncomputable def gramNumerator (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (8 * p + 7)) (s : Fin (8 * q + 7)) : ℝ :=
  P.gramECtrl r s - P.gramFCtrl r s

/-- Definitional unfolding of `RationalBezierPatch.gramNumerator`. -/
theorem gramNumerator_def (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramNumerator = fun r s ↦ P.gramECtrl r s - P.gramFCtrl r s := rfl

@[simp, grind =]
theorem gramNumerator_apply (P : RationalBezierPatch (p + 1) (q + 1) d)
    (r : Fin (8 * p + 7)) (s : Fin (8 * q + 7)) :
    P.gramNumerator r s = P.gramECtrl r s - P.gramFCtrl r s := rfl

/-- Evaluation of the Bernstein patch `Bezier.patch P.gramNumerator ξ η` as
$\langle \mathbf{U}^e, \mathbf{U}^e \rangle \langle \mathbf{V}^e, \mathbf{V}^e \rangle -
\langle \mathbf{U}^e, \mathbf{V}^e \rangle^2$. -/
theorem patch_gramNumerator_eq (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    Bezier.patch P.gramNumerator ξ η =
      inner ℝ (P.uField ξ η) (P.uField ξ η) * inner ℝ (P.vField ξ η) (P.vField ξ η) -
        (inner ℝ (P.uField ξ η) (P.vField ξ η)) ^ 2 := by
  rw [gramNumerator_def, patch_sub, gramECtrl_eval_eq, gramFCtrl_eval_eq]

/-- Unconditional nonnegativity $0 \le N^e(\xi, \eta)$ of the Gram determinant numerator patch
everywhere on $\mathbb{R}^2$ by Cauchy–Schwarz. -/
theorem patch_gramNumerator_nonneg (P : RationalBezierPatch (p + 1) (q + 1) d) (ξ η : ℝ) :
    0 ≤ Bezier.patch P.gramNumerator ξ η := by
  rw [patch_gramNumerator_eq, sq]
  exact sub_nonneg.mpr (real_inner_mul_inner_self_le _ _)

end AppendixA

section RationalDifferentiation

variable {p q d : ℕ}

/-- Fréchet derivative of `P.evalVec` at `!₂[ξ, η]` whenever `P.denom ξ η ≠ 0`, with partial
columns `(P.denom ξ η ^ 2)⁻¹ • P.uField ξ η` and `(P.denom ξ η ^ 2)⁻¹ • P.vField ξ η`. -/
theorem hasFDerivAt_evalVec (P : RationalBezierPatch (p + 1) (q + 1) d) {ξ η : ℝ}
    (hW : P.denom ξ η ≠ 0) :
    HasFDerivAt P.evalVec
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
          ((P.denom ξ η ^ 2)⁻¹ • P.uField ξ η) +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          ((P.denom ξ η ^ 2)⁻¹ • P.vField ξ η))
      !₂[ξ, η] := by
  have hev : P.evalVec = fun z ↦
      (Bezier.patch P.weight (z 0) (z 1))⁻¹ • Bezier.patch P.homogCtrl (z 0) (z 1) := by
    funext z; rw [evalVec_apply, eval_apply, denom_apply, num_apply]
  have hW' : Bezier.patch P.weight (!₂[ξ, η] 0) (!₂[ξ, η] 1) ≠ 0 := by
    simpa [denom_apply] using hW
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Bezier.patch P.weight (z 0) (z 1))⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (-((Bezier.patch P.weight (!₂[ξ, η] 0) (!₂[ξ, η] 1)) ^ 2)⁻¹)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
          (Bezier.patch (Bezier.diffCtrlFst P.weight) (!₂[ξ, η] 0) (!₂[ξ, η] 1)) +
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
            (Bezier.patch (Bezier.diffCtrlSnd P.weight) (!₂[ξ, η] 0) (!₂[ξ, η] 1))))
      !₂[ξ, η] :=
    (hasFDerivAt_inv hW').comp !₂[ξ, η] (hasFDerivAt_patchVec P.weight !₂[ξ, η])
  have hsmul := hinv.smul (hasFDerivAt_patchVec P.homogCtrl !₂[ξ, η])
  rw [hev]
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  ext i
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, add_apply, smul_apply, EuclideanSpace.coe_proj,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, uField_apply, vField_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← num_apply, ← denom_apply]
  field_simp [hW]
  ring

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `P.evalVec` at `!₂[ξ, η]` whenever `P.denom ξ η ≠ 0`. -/
theorem contDiffAt_evalVec (P : RationalBezierPatch (p + 1) (q + 1) d) {ξ η : ℝ}
    (hW : P.denom ξ η ≠ 0) :
    ContDiffAt ℝ ⊤ P.evalVec !₂[ξ, η] := by
  have hev : P.evalVec = fun z ↦
      (Bezier.patch P.weight (z 0) (z 1))⁻¹ • Bezier.patch P.homogCtrl (z 0) (z 1) := by
    funext z; rw [evalVec_apply, eval_apply, denom_apply, num_apply]
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
  have hnum : ContDiffAt ℝ ⊤
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch P.homogCtrl (z 0) (z 1)) !₂[ξ, η] :=
    ((Bezier.contDiff_patch P.homogCtrl).comp π.contDiff).contDiffAt
  have hden : ContDiffAt ℝ ⊤
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Bezier.patch P.weight (z 0) (z 1)) !₂[ξ, η] :=
    ((Bezier.contDiff_patch P.weight).comp π.contDiff).contDiffAt
  have hW' : Bezier.patch P.weight (!₂[ξ, η] 0) (!₂[ξ, η] 1) ≠ 0 := by
    simpa [denom_apply] using hW
  rw [hev]
  exact (hden.inv hW').smul hnum

/-- Gram determinant identity in terms of $\mathbf{U}^e$ and $\mathbf{V}^e$ whenever
$W^e(\xi, \eta) \neq 0$. -/
theorem det_gramMatrix_evalVec_eq (P : RationalBezierPatch (p + 1) (q + 1) d) {ξ η : ℝ}
    (hW : P.denom ξ η ≠ 0) :
    (gramMatrix P.evalVec !₂[ξ, η]).det =
      (1 / (P.denom ξ η) ^ 8) *
        (inner ℝ (P.uField ξ η) (P.uField ξ η) * inner ℝ (P.vField ξ η) (P.vField ξ η) -
          (inner ℝ (P.uField ξ η) (P.vField ξ η)) ^ 2) := by
  rw [det_gramMatrix_eq_of_hasFDerivAt (hasFDerivAt_evalVec P hW)]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  field_simp [hW]

/-- Bernstein representation of the Gram determinant of a rational Bézier element:
$\det((\mathcal{J}^e)^\top \mathcal{J}^e)(\xi, \eta) =
(W^e(\xi, \eta))^{-8} \mathcal{S}_{D^e}(\xi, \eta)$ whenever $W^e(\xi, \eta) \neq 0$. -/
theorem det_gramMatrix_evalVec_eq_bernstein (P : RationalBezierPatch (p + 1) (q + 1) d) {ξ η : ℝ}
    (hW : P.denom ξ η ≠ 0) :
    (gramMatrix P.evalVec !₂[ξ, η]).det =
      (1 / (P.denom ξ η) ^ 8) * Bezier.patch P.gramNumerator ξ η := by
  rw [det_gramMatrix_evalVec_eq P hW, patch_gramNumerator_eq]

/-- Corner coefficient identity for `P.gramNumerator` at $(0, 0)$. -/
theorem gramNumerator_zero_zero (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramNumerator 0 0 =
      inner ℝ (P.uField 0 0) (P.uField 0 0) * inner ℝ (P.vField 0 0) (P.vField 0 0) -
        (inner ℝ (P.uField 0 0) (P.vField 0 0)) ^ 2 := by
  rw [← Bezier.patch_zero_zero P.gramNumerator, patch_gramNumerator_eq]

/-- Corner coefficient identity for `P.gramNumerator` at $(1, 0)$. -/
theorem gramNumerator_last_zero (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramNumerator (Fin.last (8 * p + 6)) 0 =
      inner ℝ (P.uField 1 0) (P.uField 1 0) * inner ℝ (P.vField 1 0) (P.vField 1 0) -
        (inner ℝ (P.uField 1 0) (P.vField 1 0)) ^ 2 := by
  rw [← Bezier.patch_one_zero P.gramNumerator, patch_gramNumerator_eq]

/-- Corner coefficient identity for `P.gramNumerator` at $(0, 1)$. -/
theorem gramNumerator_zero_last (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramNumerator 0 (Fin.last (8 * q + 6)) =
      inner ℝ (P.uField 0 1) (P.uField 0 1) * inner ℝ (P.vField 0 1) (P.vField 0 1) -
        (inner ℝ (P.uField 0 1) (P.vField 0 1)) ^ 2 := by
  rw [← Bezier.patch_zero_one P.gramNumerator, patch_gramNumerator_eq]

/-- Corner coefficient identity for `P.gramNumerator` at $(1, 1)$. -/
theorem gramNumerator_last_last (P : RationalBezierPatch (p + 1) (q + 1) d) :
    P.gramNumerator (Fin.last (8 * p + 6)) (Fin.last (8 * q + 6)) =
      inner ℝ (P.uField 1 1) (P.uField 1 1) * inner ℝ (P.vField 1 1) (P.vField 1 1) -
        (inner ℝ (P.uField 1 1) (P.vField 1 1)) ^ 2 := by
  rw [← Bezier.patch_one_one P.gramNumerator, patch_gramNumerator_eq]

/-- Rational Gram determinant evaluation at the corner $(0, 0)$ in terms of `P.gramNumerator`. -/
theorem det_gramMatrix_evalVec_zero_zero (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : P.denom 0 0 ≠ 0) :
    (gramMatrix P.evalVec !₂[0, 0]).det =
      (1 / (P.denom 0 0) ^ 8) * P.gramNumerator 0 0 := by
  rw [det_gramMatrix_evalVec_eq_bernstein P hW, Bezier.patch_zero_zero]

/-- Rational Gram determinant evaluation at the corner $(1, 0)$ in terms of `P.gramNumerator`. -/
theorem det_gramMatrix_evalVec_one_zero (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : P.denom 1 0 ≠ 0) :
    (gramMatrix P.evalVec !₂[1, 0]).det =
      (1 / (P.denom 1 0) ^ 8) * P.gramNumerator (Fin.last (8 * p + 6)) 0 := by
  rw [det_gramMatrix_evalVec_eq_bernstein P hW, Bezier.patch_one_zero]

/-- Rational Gram determinant evaluation at the corner $(0, 1)$ in terms of `P.gramNumerator`. -/
theorem det_gramMatrix_evalVec_zero_one (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : P.denom 0 1 ≠ 0) :
    (gramMatrix P.evalVec !₂[0, 1]).det =
      (1 / (P.denom 0 1) ^ 8) * P.gramNumerator 0 (Fin.last (8 * q + 6)) := by
  rw [det_gramMatrix_evalVec_eq_bernstein P hW, Bezier.patch_zero_one]

/-- Rational Gram determinant evaluation at the corner $(1, 1)$ in terms of `P.gramNumerator`. -/
theorem det_gramMatrix_evalVec_one_one (P : RationalBezierPatch (p + 1) (q + 1) d)
    (hW : P.denom 1 1 ≠ 0) :
    (gramMatrix P.evalVec !₂[1, 1]).det =
      (1 / (P.denom 1 1) ^ 8) *
        P.gramNumerator (Fin.last (8 * p + 6)) (Fin.last (8 * q + 6)) := by
  rw [det_gramMatrix_evalVec_eq_bernstein P hW, Bezier.patch_one_one]

end RationalDifferentiation

end RationalBezierPatch

section NonRational

/-- Explicit Bernstein control net $D_{r,s}$ of bi-degree $(4m + 2, 4n + 2)$ representing the Gram
determinant $\det(\mathcal{J}^\top \mathcal{J})(u, v)$ of a non-rational Bézier patch of bi-degree
$(m + 1, n + 1)$. -/
noncomputable def nonRationalGramNumerator {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d))
    (r : Fin (4 * m + 3)) (s : Fin (4 * n + 3)) : ℝ :=
  Bezier.prodPatch
      (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
        (Bezier.diffCtrlFst C) (Bezier.diffCtrlFst C))
      (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
        (Bezier.diffCtrlSnd C) (Bezier.diffCtrlSnd C))
      (r.cast (by omega)) (s.cast (by omega)) -
    Bezier.prodPatch
      (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
        (Bezier.diffCtrlFst C) (Bezier.diffCtrlSnd C))
      (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
        (Bezier.diffCtrlFst C) (Bezier.diffCtrlSnd C))
      (r.cast (by omega)) (s.cast (by omega))

/-- Definitional unfolding of `Papers.arxiv_2608_09838.nonRationalGramNumerator`. -/
theorem nonRationalGramNumerator_def {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d)) :
    nonRationalGramNumerator C = fun r s ↦
      Bezier.prodPatch
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlFst C) (Bezier.diffCtrlFst C))
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlSnd C) (Bezier.diffCtrlSnd C))
          (r.cast (by omega)) (s.cast (by omega)) -
        Bezier.prodPatch
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlFst C) (Bezier.diffCtrlSnd C))
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlFst C) (Bezier.diffCtrlSnd C))
          (r.cast (by omega)) (s.cast (by omega)) := rfl

@[simp, grind =]
theorem nonRationalGramNumerator_apply {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d))
    (r : Fin (4 * m + 3)) (s : Fin (4 * n + 3)) :
    nonRationalGramNumerator C r s =
      Bezier.prodPatch
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlFst C) (Bezier.diffCtrlFst C))
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlSnd C) (Bezier.diffCtrlSnd C))
          (r.cast (by omega)) (s.cast (by omega)) -
        Bezier.prodPatch
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlFst C) (Bezier.diffCtrlSnd C))
          (Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
            (Bezier.diffCtrlFst C) (Bezier.diffCtrlSnd C))
          (r.cast (by omega)) (s.cast (by omega)) := rfl

/-- Exact Bernstein representation of the Gram determinant of a non-rational Bézier patch of
bi-degree $(m + 1, n + 1)$. -/
theorem det_gramMatrix_patchVec_eq_bernstein {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d)) (u v : ℝ) :
    (gramMatrix (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[u, v]).det =
      Bezier.patch (nonRationalGramNumerator C) u v := by
  rw [det_gramMatrix_eq_of_hasFDerivAt (hasFDerivAt_patchVec C !₂[u, v])]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  symm
  let A := Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
    (Bezier.diffCtrlFst C) (Bezier.diffCtrlFst C)
  let B := Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
    (Bezier.diffCtrlSnd C) (Bezier.diffCtrlSnd C)
  let D := Bezier.convPatch (innerₗ (EuclideanSpace ℝ (Fin d)))
    (Bezier.diffCtrlFst C) (Bezier.diffCtrlSnd C)
  calc
    Bezier.patch (nonRationalGramNumerator C) u v
      = Bezier.patch (fun (r : Fin (4 * m + 3)) (s : Fin (4 * n + 3)) ↦
          Bezier.prodPatch A B (r.cast (by omega)) (s.cast (by omega))) u v -
          Bezier.patch (fun (r : Fin (4 * m + 3)) (s : Fin (4 * n + 3)) ↦
            Bezier.prodPatch D D (r.cast (by omega)) (s.cast (by omega))) u v := by
        simp only [nonRationalGramNumerator_def]; exact patch_sub _ _ u v
    _ = Bezier.patch (Bezier.prodPatch A B) u v -
          Bezier.patch (Bezier.prodPatch D D) u v := by
        congr 1
        · apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
        · apply patch_cast_apply <;> first | omega | exact fun _ _ ↦ rfl
    _ = Bezier.patch A u v * Bezier.patch B u v - (Bezier.patch D u v) ^ 2 := by
        rw [← Bezier.patch_mul_patch_eq, ← Bezier.patch_mul_patch_eq, sq]
    _ = inner ℝ (Bezier.patch (Bezier.diffCtrlFst C) u v)
          (Bezier.patch (Bezier.diffCtrlFst C) u v) *
        inner ℝ (Bezier.patch (Bezier.diffCtrlSnd C) u v)
          (Bezier.patch (Bezier.diffCtrlSnd C) u v) -
        (inner ℝ (Bezier.patch (Bezier.diffCtrlFst C) u v)
          (Bezier.patch (Bezier.diffCtrlSnd C) u v)) ^ 2 := by
        simp only [A, B, D, ← Bezier.convPatch_eval_eq (innerₗ (EuclideanSpace ℝ (Fin d))),
          innerₗ_apply_apply]

/-- Corner coefficient identity $D_{0,0} = \det(\mathcal{J}^\top \mathcal{J})(0, 0)$ for a
non-rational Bézier patch. -/
theorem nonRationalGramNumerator_zero_zero {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d)) :
    nonRationalGramNumerator C 0 0 =
      (gramMatrix (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[0, 0]).det := by
  rw [← Bezier.patch_zero_zero (nonRationalGramNumerator C), det_gramMatrix_patchVec_eq_bernstein]

/-- Corner coefficient identity $D_{4m+2,0} = \det(\mathcal{J}^\top \mathcal{J})(1, 0)$ for a
non-rational Bézier patch. -/
theorem nonRationalGramNumerator_last_zero {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d)) :
    nonRationalGramNumerator C (Fin.last (4 * m + 2)) 0 =
      (gramMatrix (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[1, 0]).det := by
  rw [← Bezier.patch_one_zero (nonRationalGramNumerator C), det_gramMatrix_patchVec_eq_bernstein]

/-- Corner coefficient identity $D_{0,4n+2} = \det(\mathcal{J}^\top \mathcal{J})(0, 1)$ for a
non-rational Bézier patch. -/
theorem nonRationalGramNumerator_zero_last {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d)) :
    nonRationalGramNumerator C 0 (Fin.last (4 * n + 2)) =
      (gramMatrix (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[0, 1]).det := by
  rw [← Bezier.patch_zero_one (nonRationalGramNumerator C), det_gramMatrix_patchVec_eq_bernstein]

/-- Corner coefficient identity $D_{4m+2,4n+2} = \det(\mathcal{J}^\top \mathcal{J})(1, 1)$ for a
non-rational Bézier patch. -/
theorem nonRationalGramNumerator_last_last {m n d : ℕ}
    (C : Fin (m + 2) → Fin (n + 2) → EuclideanSpace ℝ (Fin d)) :
    nonRationalGramNumerator C (Fin.last (4 * m + 2)) (Fin.last (4 * n + 2)) =
      (gramMatrix (fun z ↦ Bezier.patch C (z 0) (z 1)) !₂[1, 1]).det := by
  rw [← Bezier.patch_one_one (nonRationalGramNumerator C), det_gramMatrix_patchVec_eq_bernstein]

end NonRational

end Papers.arxiv_2608_09838
