module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Gonzalez-Carriedo, Kiko Kawamura,
   Jonathan Leung, R. Dániel Prokaj, "On the revolving structure of the Lévy dragon and its
   linear transforms", arXiv:2606.05565, https://arxiv.org/abs/2606.05565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05565.RevolvingDefs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Transformations of the Lévy Dragon and Revolving Digit Classification

This module formalizes the action of complex affine transformations $S(z) = \lambda z + \tau$ on
the Lévy dragon $\Lambda$, the conjugated iterated function system $\widehat{\mathcal{F}} =
\{\widehat{f}_0, \widehat{f}_1\}$, its canonical symbolic projection $\widehat{\Pi}$ and complex
power series expansion, the invariance of the underlying $8$-node directed graph
$\mathcal{G}_{\mathrm{L}}$ (showing that $\Lambda$ and $S(\Lambda)$ share the same revolving
pattern whenever $\lambda \neq 0$), the concrete translated Lévy dragon example $S(z) = z -
\frac{1 - i}{2}$, and the classification of the revolving digit count $d \in \{4, 5, 8\}$ in terms
of $(\lambda, \tau)$.

## Main declarations

- `affineMap`, `affineMapHomeomorph`, `transformedF0`, `transformedF1`, `transformedIFS`,
  `transformedF0_affineMap`, `transformedF1_affineMap`, `isContractingSimilarity_transformedF0`,
  `isContractingSimilarity_transformedF1`, `isHyperbolicIFSWith_transformedIFS`,
  `isHyperbolicIFS_transformedIFS`, `transformedIFS_attractor_eq`,
  `transformed_levyDragon_eq_union`: complex affine maps, the conjugated two-branch IFS, fixed
  points, hyperbolicity, and identification of the attractor with $S(\Lambda)$.
- `transformedProj`, `range_transformedProj_eq`, `isCodingMap_transformedProj`,
  `transformedProj_iterate`, `summable_transformedProj_term`, `hasSum_transformedProj`: symbolic
  coding map $\widehat{\Pi}$ and its $k$-step iteration and complex power series representation.
- `transformedLabel`, `transformedLabel_snd_zero`, `transformedLabel_snd_one`,
  `transformedLabeledDigraph`, `transformedDigitFinset`, `transformedDigitSet`,
  `hasUniformRevolvingStructure_transformed`, `hasRevolvingStructure_transformed`,
  `sameRevolvingPattern_levyDragon_transformed`: the transformed labeled digraph and the main
  theorem that $S(\Lambda)$ admits a revolving structure with the same revolving pattern as
  $\Lambda$.
- `translatedS`, `translatedF0`, `translatedF1`, `transformedF0_translated`,
  `transformedF1_translated`, `translatedProj`, `translatedLabel`, `translatedLabeledDigraph`,
  `translatedDigitSet`, `hasSum_translatedProj`, `hasUniformRevolvingStructure_translated`,
  `hasRevolvingStructure_translated`, `sameRevolvingPattern_levyDragon_translated`: the translated
  IFS example $S(z) = z - \frac{1 - i}{2}$ with $4$-element digit set $\{1, i, -1, -i\}$.
- `digitCount`, `digitCount_eq_four_iff`, `digitCount_eq_five_iff`, `digitCount_eq_eight_iff`,
  `digitCount_cases`, `exists_k_mem_one_two_three_of_digitCount_eq_four`: algebraic classification
  of the number of distinct digits $d \in \{4, 5, 8\}$ in the revolving structure of $S(\Lambda)$.

## Source correspondence

- Section 1 (Introduction, main theorem on linear transforms):
  `hasRevolvingStructure_transformed`, `sameRevolvingPattern_levyDragon_transformed`.
- Section 3 (Linear transformations, conjugated IFS, series, and revolving pattern):
  `affineMap`, `affineMap_def`, `affineMap_apply`, `continuous_affineMap`, `affineMap_injective`,
  `affineMapHomeomorph`, `affineMapHomeomorph_apply`, `coe_affineMapHomeomorph`,
  `affineMap_symm_apply`, `transformedF0`, `transformedF0_def`, `transformedF0_apply`,
  `transformedF1`, `transformedF1_def`, `transformedF1_apply`, `transformedF0_fixedPoint`,
  `transformedF1_fixedPoint`, `transformedF0_eq_self_iff`, `transformedF1_eq_self_iff`,
  `isFixedPt_transformedF0_iff`, `isFixedPt_transformedF1_iff`, `transformedIFS`,
  `transformedIFS_zero`, `transformedIFS_one`, `transformedF0_affineMap`,
  `transformedF1_affineMap`, `transformedIFS_affineMap`, `transformedF0_conj`,
  `transformedF1_conj`, `transformedIFS_conj`, `isContractingSimilarity_transformedF0`,
  `isContractingSimilarity_transformedF1`, `isContractingSimilarity_transformedIFS`,
  `isHyperbolicIFSWith_transformedIFS`, `isHyperbolicIFS_transformedIFS`,
  `transformedIFS_attractor_eq`, `transformed_levyDragon_eq_union`, `transformedProj`,
  `transformedProj_def`, `transformedProj_apply`, `range_transformedProj_eq`,
  `transformedProj_seqPrepend_zero`, `transformedProj_seqPrepend_one`,
  `transformedProj_seqPrepend`, `isCodingMap_transformedProj`, `transformedProj_iterate`,
  `summable_transformedProj_term`, `hasSum_transformedProj`, `transformedProj_eq_tsum`,
  `transformedLabel`, `transformedLabel_def`, `transformedLabel_apply`,
  `transformedLabel_snd_zero`, `transformedLabel_snd_one`, `transformedLabel_mk_zero`,
  `transformedLabel_mk_one`, `transformedLabeledDigraph`, `transformedLabeledDigraph_def`,
  `transformedLabeledDigraph_graph`, `transformedLabeledDigraph_label`, `transformedDigitFinset`,
  `transformedDigitFinset_def`, `transformedDigitFinset_eq`, `transformedDigitSet`,
  `transformedDigitSet_def`, `transformedDigitSet_eq`, `mem_transformedDigitSet_iff`,
  `transformedLabel_mem_transformedDigitSet`, `transformedLabel_levyWalk`,
  `isRevolvingNumberWith_transformedProj`, `hasUniformRevolvingStructure_transformed`.
- Section 3 (Translated IFS example):
  `translatedS`, `translatedS_def`, `translatedS_apply`, `translatedF0`, `translatedF0_def`,
  `translatedF0_apply`, `translatedF1`, `translatedF1_def`, `translatedF1_apply`,
  `transformedF0_translated`, `transformedF1_translated`, `translated_levyDragon_eq_union`,
  `translatedProj`, `translatedProj_def`, `translatedProj_apply`, `range_translatedProj_eq`,
  `translatedLabel`, `translatedLabel_def`, `translatedLabel_apply`, `translatedLabeledDigraph`,
  `translatedLabeledDigraph_def`, `translatedLabeledDigraph_graph`,
  `translatedLabeledDigraph_label`, `translatedDigitSet`, `translatedDigitSet_def`,
  `mem_translatedDigitSet_iff`, `translatedLabel_mem_translatedDigitSet`,
  `translatedLabel_levyWalk`, `hasSum_translatedProj_unscaled`, `hasSum_translatedProj`,
  `translatedProj_eq_mul_tsum`, `isRevolvingNumberWith_translatedProj`,
  `hasUniformRevolvingStructure_translated`, `hasRevolvingStructure_translated`,
  `sameRevolvingPattern_levyDragon_translated`.
- Section 3 (Digit count classification and nontrivial power remark):
  `digitCount`, `digitCount_def`, `digitCount_eq_four_iff`, `digitCount_eq_five_iff`,
  `digitCount_eq_eight_iff`, `digitCount_cases`,
  `exists_k_mem_one_two_three_of_digitCount_eq_four`,
  `norm_lam_add_tau_eq_norm_tau_of_digitCount_eq_four`, `digitCount_translated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_05565

section AffineTransformAndIFS

open Set TopologicalSpace
open scoped NNReal

/-- Complex affine transformation $S(z) = \lambda z + \tau$ on $\mathbb{C}$. -/
noncomputable def affineMap (lam tau z : ℂ) : ℂ :=
  lam * z + tau

/-- Definitional equality for `affineMap`. -/
lemma affineMap_def (lam tau : ℂ) : affineMap lam tau = fun z : ℂ ↦ lam * z + tau :=
  rfl

/-- Pointwise evaluation of `affineMap`. -/
@[simp, grind =]
lemma affineMap_apply (lam tau z : ℂ) : affineMap lam tau z = lam * z + tau :=
  rfl

/-- Continuity of the complex affine map `affineMap lam tau`. -/
theorem continuous_affineMap (lam tau : ℂ) : Continuous (affineMap lam tau) := by
  rw [affineMap_def]
  exact (continuous_const.mul continuous_id).add continuous_const

/-- Injectivity of `affineMap lam tau` when $\lambda \neq 0$. -/
theorem affineMap_injective {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    Function.Injective (affineMap lam tau) := by
  intro z₁ z₂ h
  simp only [affineMap_apply, add_left_inj] at h
  exact mul_left_cancel₀ hlam h

/-- Homeomorphism of $\mathbb{C}$ induced by a non-singular affine map
$S(z) = \lambda z + \tau$ ($\lambda \neq 0$), with inverse $S^{-1}(z) = (z - \tau) / \lambda$. -/
noncomputable def affineMapHomeomorph (lam tau : ℂ) (hlam : lam ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := affineMap lam tau
  invFun z := (z - tau) / lam
  left_inv z := by
    simp only [affineMap_apply, add_sub_cancel_right]
    exact mul_div_cancel_left₀ z hlam
  right_inv z := by
    simp only [affineMap_apply]
    rw [mul_div_cancel₀ (z - tau) hlam, sub_add_cancel]
  continuous_toFun := continuous_affineMap lam tau
  continuous_invFun := (continuous_id.sub continuous_const).div_const lam

/-- Pointwise evaluation of `affineMapHomeomorph`. -/
@[simp, grind =]
lemma affineMapHomeomorph_apply (lam tau : ℂ) (hlam : lam ≠ 0) (z : ℂ) :
    affineMapHomeomorph lam tau hlam z = affineMap lam tau z :=
  rfl

/-- Coercion of `affineMapHomeomorph` to a function equals `affineMap`. -/
lemma coe_affineMapHomeomorph (lam tau : ℂ) (hlam : lam ≠ 0) :
    (affineMapHomeomorph lam tau hlam : ℂ → ℂ) = affineMap lam tau :=
  rfl

/-- Evaluation of the inverse homeomorphism `(affineMapHomeomorph lam tau hlam).symm`. -/
@[simp, grind =]
lemma affineMap_symm_apply (lam tau : ℂ) (hlam : lam ≠ 0) (z : ℂ) :
    (affineMapHomeomorph lam tau hlam).symm z = (z - tau) / lam :=
  rfl

/-- First conjugated contraction similarity
$\widehat{f}_0(z) = \frac{1 - i}{2} z + \frac{1 + i}{2} \tau$. -/
noncomputable def transformedF0 : ℂ → ℂ → ℂ → ℂ :=
  fun _ tau z ↦ ((1 - Complex.I) / 2) * z + ((1 + Complex.I) / 2) * tau

/-- Definitional equality for `transformedF0`. -/
lemma transformedF0_def (lam tau : ℂ) :
    transformedF0 lam tau = fun z : ℂ ↦ ((1 - Complex.I) / 2) * z + ((1 + Complex.I) / 2) * tau :=
  rfl

/-- Pointwise evaluation of `transformedF0`. -/
@[simp, grind =]
lemma transformedF0_apply (lam tau z : ℂ) :
    transformedF0 lam tau z = ((1 - Complex.I) / 2) * z + ((1 + Complex.I) / 2) * tau :=
  rfl

/-- Second conjugated contraction similarity
$\widehat{f}_1(z) = \frac{1 + i}{2} z + \frac{1 - i}{2} (\lambda + \tau)$. -/
noncomputable def transformedF1 (lam tau z : ℂ) : ℂ :=
  ((1 + Complex.I) / 2) * z + ((1 - Complex.I) / 2) * (lam + tau)

/-- Definitional equality for `transformedF1`. -/
lemma transformedF1_def (lam tau : ℂ) :
    transformedF1 lam tau =
      fun z : ℂ ↦ ((1 + Complex.I) / 2) * z + ((1 - Complex.I) / 2) * (lam + tau) :=
  rfl

/-- Pointwise evaluation of `transformedF1`. -/
@[simp, grind =]
lemma transformedF1_apply (lam tau z : ℂ) :
    transformedF1 lam tau z = ((1 + Complex.I) / 2) * z + ((1 - Complex.I) / 2) * (lam + tau) :=
  rfl

private lemma one_sub_I_ne_zero : (1 - Complex.I : ℂ) ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp at him

private lemma one_add_I_div_two_ne_zero : ((1 + Complex.I) / 2 : ℂ) ≠ 0 :=
  div_ne_zero one_add_I_ne_zero two_ne_zero

private lemma one_sub_I_div_two_ne_zero : ((1 - Complex.I) / 2 : ℂ) ≠ 0 :=
  div_ne_zero one_sub_I_ne_zero two_ne_zero

/-- The point $\tau$ is a fixed point of `transformedF0 lam tau`. -/
theorem transformedF0_fixedPoint (lam tau : ℂ) :
    transformedF0 lam tau tau = tau := by
  rw [transformedF0_apply]
  ring

/-- The point $\lambda + \tau$ is a fixed point of `transformedF1 lam tau`. -/
theorem transformedF1_fixedPoint (lam tau : ℂ) :
    transformedF1 lam tau (lam + tau) = lam + tau := by
  rw [transformedF1_apply]
  ring

/-- Uniqueness characterization of the fixed point of `transformedF0 lam tau`:
$\widehat{f}_0(z) = z \iff z = \tau$. -/
theorem transformedF0_eq_self_iff (lam tau z : ℂ) :
    transformedF0 lam tau z = z ↔ z = tau := by
  rw [transformedF0_apply]
  constructor
  · intro h
    have hsub : ((1 + Complex.I) / 2) * (tau - z) = 0 := by
      linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left one_add_I_div_two_ne_zero)).symm
  · rintro rfl
    ring

/-- Uniqueness characterization of the fixed point of `transformedF1 lam tau`:
$\widehat{f}_1(z) = z \iff z = \lambda + \tau$. -/
theorem transformedF1_eq_self_iff (lam tau z : ℂ) :
    transformedF1 lam tau z = z ↔ z = lam + tau := by
  rw [transformedF1_apply]
  constructor
  · intro h
    have hsub : ((1 - Complex.I) / 2) * (lam + tau - z) = 0 := by
      linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left one_sub_I_div_two_ne_zero)).symm
  · rintro rfl
    ring

/-- `Function.IsFixedPt` characterization for `transformedF0 lam tau`. -/
@[simp]
theorem isFixedPt_transformedF0_iff (lam tau z : ℂ) :
    Function.IsFixedPt (transformedF0 lam tau) z ↔ z = tau :=
  transformedF0_eq_self_iff lam tau z

/-- `Function.IsFixedPt` characterization for `transformedF1 lam tau`. -/
@[simp]
theorem isFixedPt_transformedF1_iff (lam tau z : ℂ) :
    Function.IsFixedPt (transformedF1 lam tau) z ↔ z = lam + tau :=
  transformedF1_eq_self_iff lam tau z

/-- The conjugated two-map iterated function system $\widehat{\mathcal{F}} =
\{\widehat{f}_0, \widehat{f}_1\}$. -/
noncomputable def transformedIFS (lam tau : ℂ) : Fin 2 → ℂ → ℂ
  | 0 => transformedF0 lam tau
  | 1 => transformedF1 lam tau

/-- Definitional equality for `transformedIFS` at index `0`. -/
@[simp, grind =]
lemma transformedIFS_zero (lam tau : ℂ) :
    transformedIFS lam tau 0 = transformedF0 lam tau :=
  rfl

/-- Definitional equality for `transformedIFS` at index `1`. -/
@[simp, grind =]
lemma transformedIFS_one (lam tau : ℂ) :
    transformedIFS lam tau 1 = transformedF1 lam tau :=
  rfl

/-- Semi-conjugacy $\widehat{f}_0(S(z)) = S(f_0(z))$ between `levyF0` and `transformedF0`. -/
theorem transformedF0_affineMap (lam tau z : ℂ) :
    transformedF0 lam tau (affineMap lam tau z) = affineMap lam tau (levyF0 z) := by
  rw [transformedF0_apply, affineMap_apply, affineMap_apply, levyF0_apply]
  ring

/-- Semi-conjugacy $\widehat{f}_1(S(z)) = S(f_1(z))$ between `levyF1` and `transformedF1`. -/
theorem transformedF1_affineMap (lam tau z : ℂ) :
    transformedF1 lam tau (affineMap lam tau z) = affineMap lam tau (levyF1 z) := by
  rw [transformedF1_apply, affineMap_apply, affineMap_apply, levyF1_apply]
  ring

/-- Branchwise semi-conjugacy $\widehat{f}_i(S(z)) = S(f_i(z))$ for `transformedIFS`. -/
theorem transformedIFS_affineMap (lam tau : ℂ) (i : Fin 2) (z : ℂ) :
    transformedIFS lam tau i (affineMap lam tau z) = affineMap lam tau (levyIFS i z) := by
  fin_cases i
  · exact transformedF0_affineMap lam tau z
  · exact transformedF1_affineMap lam tau z

/-- Conjugation formula $\widehat{f}_0(z) = S(f_0(S^{-1}(z)))$ when $\lambda \neq 0$. -/
theorem transformedF0_conj {lam : ℂ} (hlam : lam ≠ 0) (tau z : ℂ) :
    transformedF0 lam tau z = affineMap lam tau (levyF0 ((z - tau) / lam)) := by
  have hz : affineMap lam tau ((z - tau) / lam) = z := by
    rw [← affineMapHomeomorph_apply lam tau hlam, ← affineMap_symm_apply lam tau hlam]
    exact (affineMapHomeomorph lam tau hlam).apply_symm_apply z
  conv_lhs => rw [← hz]
  exact transformedF0_affineMap lam tau ((z - tau) / lam)

/-- Conjugation formula $\widehat{f}_1(z) = S(f_1(S^{-1}(z)))$ when $\lambda \neq 0$. -/
theorem transformedF1_conj {lam : ℂ} (hlam : lam ≠ 0) (tau z : ℂ) :
    transformedF1 lam tau z = affineMap lam tau (levyF1 ((z - tau) / lam)) := by
  have hz : affineMap lam tau ((z - tau) / lam) = z := by
    rw [← affineMapHomeomorph_apply lam tau hlam, ← affineMap_symm_apply lam tau hlam]
    exact (affineMapHomeomorph lam tau hlam).apply_symm_apply z
  conv_lhs => rw [← hz]
  exact transformedF1_affineMap lam tau ((z - tau) / lam)

/-- Homeomorphic conjugacy $\widehat{f}_i(z) = S(f_i(S^{-1}(z)))$ for `transformedIFS` when
$\lambda \neq 0$. -/
theorem transformedIFS_conj {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) (i : Fin 2) (z : ℂ) :
    transformedIFS lam tau i z =
      affineMapHomeomorph lam tau hlam
        (levyIFS i ((affineMapHomeomorph lam tau hlam).symm z)) := by
  conv_lhs => rw [← (affineMapHomeomorph lam tau hlam).apply_symm_apply z]
  rw [affineMapHomeomorph_apply, affineMapHomeomorph_apply]
  exact transformedIFS_affineMap lam tau i ((affineMapHomeomorph lam tau hlam).symm z)

/-- The first conjugated branch `transformedF0 lam tau` is a contracting similarity on $\mathbb{C}$
with ratio $1 / \sqrt{2}$. -/
theorem isContractingSimilarity_transformedF0 (lam tau : ℂ) :
    Dynamics.IsContractingSimilarity (1 / Real.sqrt 2) (transformedF0 lam tau) := by
  refine Dynamics.isContractingSimilarity_iff.mpr ⟨by positivity, one_div_sqrt_two_lt_one, ?_⟩
  intro x y
  simp only [transformedF0_apply, Complex.dist_eq]
  have hsub :
      (((1 - Complex.I) / 2) * x + ((1 + Complex.I) / 2) * tau) -
        (((1 - Complex.I) / 2) * y + ((1 + Complex.I) / 2) * tau) =
      ((1 - Complex.I) / 2) * (x - y) := by
    ring
  rw [hsub, norm_mul, norm_one_sub_I_div_two]

/-- The second conjugated branch `transformedF1 lam tau` is a contracting similarity on $\mathbb{C}$
with ratio $1 / \sqrt{2}$. -/
theorem isContractingSimilarity_transformedF1 (lam tau : ℂ) :
    Dynamics.IsContractingSimilarity (1 / Real.sqrt 2) (transformedF1 lam tau) := by
  refine Dynamics.isContractingSimilarity_iff.mpr ⟨by positivity, one_div_sqrt_two_lt_one, ?_⟩
  intro x y
  simp only [transformedF1_apply, Complex.dist_eq]
  have hsub :
      (((1 + Complex.I) / 2) * x + ((1 - Complex.I) / 2) * (lam + tau)) -
        (((1 + Complex.I) / 2) * y + ((1 - Complex.I) / 2) * (lam + tau)) =
      ((1 + Complex.I) / 2) * (x - y) := by
    ring
  rw [hsub, norm_mul, norm_one_add_I_div_two]

/-- Both branches of `transformedIFS lam tau` are contracting similarities with ratio
$1 / \sqrt{2}$. -/
theorem isContractingSimilarity_transformedIFS (lam tau : ℂ) (i : Fin 2) :
    Dynamics.IsContractingSimilarity (1 / Real.sqrt 2) (transformedIFS lam tau i) := by
  fin_cases i
  · exact isContractingSimilarity_transformedF0 lam tau
  · exact isContractingSimilarity_transformedF1 lam tau

/-- The conjugated IFS `transformedIFS lam tau` is hyperbolic with contraction factor
$1 / \sqrt{2}$. -/
theorem isHyperbolicIFSWith_transformedIFS (lam tau : ℂ) :
    Dynamics.IsHyperbolicIFSWith
      ⟨1 / Real.sqrt 2, div_nonneg zero_le_one (Real.sqrt_nonneg 2)⟩
      (transformedIFS lam tau) := by
  refine Dynamics.isHyperbolicIFSWith_iff.mpr
    ⟨Subtype.mk_lt_mk.mpr one_div_sqrt_two_lt_one, fun i ↦ ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [(isContractingSimilarity_transformedIFS lam tau i).dist_eq x y]
  exact le_rfl

/-- The conjugated IFS `transformedIFS lam tau` is hyperbolic on $\mathbb{C}$. -/
theorem isHyperbolicIFS_transformedIFS (lam tau : ℂ) :
    Dynamics.IsHyperbolicIFS (transformedIFS lam tau) :=
  (isHyperbolicIFSWith_transformedIFS lam tau).isHyperbolicIFS

private lemma iUnion_transformedIFS_image (lam tau : ℂ) (K : Set ℂ) :
    (⋃ i : Fin 2, transformedIFS lam tau i '' K) =
      transformedF0 lam tau '' K ∪ transformedF1 lam tau '' K := by
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hz⟩
    fin_cases i
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨0, hz⟩
    · exact ⟨1, hz⟩

/-- Self-similarity equation $S(\Lambda) = \widehat{f}_0(S(\Lambda)) \cup \widehat{f}_1(S(\Lambda))$
for any affine image of the Lévy dragon. -/
theorem transformed_levyDragon_eq_union (lam tau : ℂ) :
    affineMap lam tau '' levyDragon =
      transformedF0 lam tau '' (affineMap lam tau '' levyDragon) ∪
        transformedF1 lam tau '' (affineMap lam tau '' levyDragon) := by
  have h0 :
      transformedF0 lam tau '' (affineMap lam tau '' levyDragon) =
        affineMap lam tau '' (levyF0 '' levyDragon) := by
    rw [image_image, image_image]
    simp only [transformedF0_affineMap]
  have h1 :
      transformedF1 lam tau '' (affineMap lam tau '' levyDragon) =
        affineMap lam tau '' (levyF1 '' levyDragon) := by
    rw [image_image, image_image]
    simp only [transformedF1_affineMap]
  rw [h0, h1, ← image_union, ← levyDragon_eq_union]

/-- For every non-singular affine map $S(z) = \lambda z + \tau$ ($\lambda \neq 0$), the unique
compact attractor of `transformedIFS lam tau` equals the transformed Lévy dragon $S(\Lambda)$. -/
theorem transformedIFS_attractor_eq {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    ((isHyperbolicIFS_transformedIFS lam tau).attractor : Set ℂ) =
      affineMap lam tau '' levyDragon := by
  have hK :
      (⋃ i : Fin 2, levyIFS i '' (levyDragonCompact : Set ℂ)) =
        (levyDragonCompact : Set ℂ) := by
    rw [levyDragonCompact_def]
    exact Dynamics.iUnion_image_attractor isHyperbolicIFS_levyIFS
  have hmap :=
    Dynamics.map_homeomorph_attractor_eq (affineMapHomeomorph lam tau hlam) hK
      (transformedIFS_conj hlam tau) (isHyperbolicIFS_transformedIFS lam tau)
  have hcoe := congr_arg (fun B : NonemptyCompacts ℂ ↦ (B : Set ℂ)) hmap.symm
  rw [NonemptyCompacts.coe_map, coe_affineMapHomeomorph, ← levyDragon_def] at hcoe
  exact hcoe

private lemma transformedIFS_attractor_eq_all (lam tau : ℂ) :
    ((isHyperbolicIFS_transformedIFS lam tau).attractor : Set ℂ) =
      affineMap lam tau '' levyDragon := by
  let B : NonemptyCompacts ℂ :=
    levyDragonCompact.map (affineMap lam tau) (continuous_affineMap lam tau)
  have hB :
      (⋃ i : Fin 2, transformedIFS lam tau i '' (B : Set ℂ)) = (B : Set ℂ) := by
    rw [iUnion_transformedIFS_image]
    change transformedF0 lam tau '' (affineMap lam tau '' levyDragon) ∪
        transformedF1 lam tau '' (affineMap lam tau '' levyDragon) =
      affineMap lam tau '' levyDragon
    exact (transformed_levyDragon_eq_union lam tau).symm
  exact (congr_arg (fun C : NonemptyCompacts ℂ ↦ (C : Set ℂ))
    (Dynamics.eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_transformedIFS lam tau) hB)).symm

end AffineTransformAndIFS

section TransformedProjectionAndSeries

open Set Filter
open scoped NNReal Topology

/-- Canonical symbolic projection $\widehat{\Pi}(\omega) = S(\Pi(\omega)) = \lambda \Pi(\omega) +
\tau$ onto the transformed Lévy dragon $S(\Lambda)$. -/
noncomputable def transformedProj (lam tau : ℂ) (ω : ℕ → Fin 2) : ℂ :=
  affineMap lam tau (levyProj ω)

/-- Definitional equality for `transformedProj`. -/
lemma transformedProj_def (lam tau : ℂ) :
    transformedProj lam tau = fun ω : ℕ → Fin 2 ↦ affineMap lam tau (levyProj ω) :=
  rfl

/-- Pointwise evaluation of `transformedProj`. -/
@[simp, grind =]
lemma transformedProj_apply (lam tau : ℂ) (ω : ℕ → Fin 2) :
    transformedProj lam tau ω = affineMap lam tau (levyProj ω) :=
  rfl

/-- The range of `transformedProj lam tau` equals $S(\Lambda)$. -/
theorem range_transformedProj_eq (lam tau : ℂ) :
    Set.range (transformedProj lam tau) = affineMap lam tau '' levyDragon := by
  change Set.range (affineMap lam tau ∘ levyProj) = affineMap lam tau '' levyDragon
  rw [Set.range_comp, range_levyProj_eq]

/-- Prepending `0` to $\omega$ applies `transformedF0 lam tau` to `transformedProj lam tau ω`. -/
theorem transformedProj_seqPrepend_zero (lam tau : ℂ) (ω : ℕ → Fin 2) :
    transformedProj lam tau (Dynamics.seqPrepend 0 ω) =
      transformedF0 lam tau (transformedProj lam tau ω) := by
  rw [transformedProj_apply, transformedProj_apply, levyProj_seqPrepend_zero,
    transformedF0_affineMap]

/-- Prepending `1` to $\omega$ applies `transformedF1 lam tau` to `transformedProj lam tau ω`. -/
theorem transformedProj_seqPrepend_one (lam tau : ℂ) (ω : ℕ → Fin 2) :
    transformedProj lam tau (Dynamics.seqPrepend 1 ω) =
      transformedF1 lam tau (transformedProj lam tau ω) := by
  rw [transformedProj_apply, transformedProj_apply, levyProj_seqPrepend_one,
    transformedF1_affineMap]

/-- Intertwining property $\widehat{\Pi}(i\omega) = \widehat{f}_i(\widehat{\Pi}(\omega))$ for both
branches $i \in \mathrm{Fin}\,2$. -/
theorem transformedProj_seqPrepend (lam tau : ℂ) (i : Fin 2) (ω : ℕ → Fin 2) :
    transformedProj lam tau (Dynamics.seqPrepend i ω) =
      transformedIFS lam tau i (transformedProj lam tau ω) := by
  fin_cases i
  · exact transformedProj_seqPrepend_zero lam tau ω
  · exact transformedProj_seqPrepend_one lam tau ω

private lemma transformedProj_seqAppendWord (lam tau : ℂ) (w : Dynamics.Word (Fin 2))
    (ω : ℕ → Fin 2) :
    transformedProj lam tau (Dynamics.seqAppendWord w ω) =
      Dynamics.wordMap (transformedIFS lam tau) w (transformedProj lam tau ω) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Dynamics.seqAppendWord_cons, transformedProj_seqPrepend, ih, Dynamics.wordMap_cons,
      Function.comp_apply]

/-- `transformedProj lam tau` is the symbolic coding map for `transformedIFS lam tau` onto
$S(\Lambda)$. -/
theorem isCodingMap_transformedProj (lam tau : ℂ) :
    Dynamics.IsCodingMap (transformedIFS lam tau) (affineMap lam tau '' levyDragon)
      (transformedProj lam tau) := by
  rcases Dynamics.existsUnique_codingMap (isHyperbolicIFSWith_transformedIFS lam tau) with
    ⟨π, hπ, _⟩
  have hKeq :
      ((isHyperbolicIFSWith_transformedIFS lam tau).attractor : Set ℂ) =
        affineMap lam tau '' levyDragon := by
    rw [(isHyperbolicIFSWith_transformedIFS lam tau).attractor_eq,
      transformedIFS_attractor_eq_all]
  rw [hKeq] at hπ
  have hEq : transformedProj lam tau = π := by
    funext ω
    have hmem :
        transformedProj lam tau ω ∈
          ⋂ n : ℕ, Dynamics.ifsCell (transformedIFS lam tau)
            (affineMap lam tau '' levyDragon) (Dynamics.seqRestrict ω n) := by
      refine mem_iInter.mpr fun n ↦ ?_
      rw [Dynamics.ifsCell_def]
      refine ⟨transformedProj lam tau (Dynamics.seqShift^[n] ω), ?_, ?_⟩
      · rw [← range_transformedProj_eq]
        exact mem_range_self _
      · rw [← transformedProj_seqAppendWord, Dynamics.seqAppendWord_seqRestrict_seqShift]
    rw [hπ.iInter_ifsCell_eq ω] at hmem
    exact mem_singleton_iff.mp hmem
  exact hEq ▸ hπ

/-- Finite $k$-step iteration identity for `transformedProj`:
$$\widehat{\Pi}(\omega) = \left(\frac{1 - i}{2}\right)^k i^{q_k(\omega)} \widehat{\Pi}(\sigma^k
\omega) + \sum_{n = 0}^{k - 1} \left(\frac{1 - i}{2}\right)^n i^{q_n(\omega)} \left(\frac{1 + i}{2}
\tau + \omega_n \left(\frac{1 - i}{2} \lambda - i \tau\right)\right).$$ -/
theorem transformedProj_iterate (lam tau : ℂ) (k : ℕ) (ω : ℕ → Fin 2) :
    transformedProj lam tau ω =
      ((1 - Complex.I) / 2) ^ k * Complex.I ^ digitSum k ω *
          transformedProj lam tau (Dynamics.seqShift^[k] ω) +
        ∑ n ∈ Finset.range k,
          ((1 - Complex.I) / 2) ^ n * Complex.I ^ digitSum n ω *
            (((1 + Complex.I) / 2) * tau +
              ((ω n : ℕ) : ℂ) * (((1 - Complex.I) / 2) * lam - Complex.I * tau)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let ω' : ℕ → Fin 2 := Dynamics.seqShift^[k] ω
    have hshift : Dynamics.seqShift ω' = Dynamics.seqShift^[k + 1] ω :=
      (Function.iterate_succ_apply' Dynamics.seqShift k ω).symm
    have hhead : ω' 0 = ω k := by
      change Dynamics.seqShift^[k] ω 0 = ω k
      rw [Dynamics.seqShift_iterate, zero_add]
    have hstep :
        transformedProj lam tau (Dynamics.seqShift^[k] ω) =
          transformedIFS lam tau (ω k) (transformedProj lam tau (Dynamics.seqShift^[k + 1] ω)) := by
      change transformedProj lam tau ω' = _
      conv_lhs => rw [← Dynamics.seqPrepend_zero_seqShift ω']
      rw [hhead, hshift, transformedProj_seqPrepend]
    have hA :
        ((1 - Complex.I) / 2) ^ k * Complex.I ^ digitSum k ω *
            transformedProj lam tau (Dynamics.seqShift^[k] ω) =
          ((1 - Complex.I) / 2) ^ (k + 1) * Complex.I ^ digitSum (k + 1) ω *
              transformedProj lam tau (Dynamics.seqShift^[k + 1] ω) +
            ((1 - Complex.I) / 2) ^ k * Complex.I ^ digitSum k ω *
              (((1 + Complex.I) / 2) * tau +
                ((ω k : ℕ) : ℂ) * (((1 - Complex.I) / 2) * lam - Complex.I * tau)) := by
      rw [hstep]
      rcases Fin.exists_fin_two.mp ⟨ω k, rfl⟩ with hk | hk
      · rw [hk, transformedIFS_zero, transformedF0_apply, digitSum_succ, hk, Fin.val_zero,
          add_zero, Nat.cast_zero, zero_mul, add_zero, pow_succ]
        ring
      · rw [hk, transformedIFS_one, transformedF1_apply, digitSum_succ, hk, Fin.val_one,
          Nat.cast_one, one_mul, pow_add, pow_one, pow_succ]
        have htau :
            ((1 + Complex.I) / 2) * tau + (((1 - Complex.I) / 2) * lam - Complex.I * tau) =
              ((1 - Complex.I) / 2) * (lam + tau) := by
          ring
        have hmul : ((1 - Complex.I) / 2) * Complex.I = (1 + Complex.I) / 2 := by
          rw [← one_add_I_inv, one_add_I_inv_mul_I]
        rw [htau, ← hmul]
        ring
    rw [ih, hA, Finset.sum_range_succ]
    ring

private lemma transformedProj_iterate_term_eq (lam tau : ℂ) (ω : ℕ → Fin 2) (n : ℕ) :
    ((1 - Complex.I) / 2) ^ n * Complex.I ^ digitSum n ω *
        (((1 + Complex.I) / 2) * tau +
          ((ω n : ℕ) : ℂ) * (((1 - Complex.I) / 2) * lam - Complex.I * tau)) =
      (1 + Complex.I)⁻¹ ^ (n + 1) *
        (Complex.I ^ digitSum n ω *
          (Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau))) := by
  rw [one_add_I_inv, pow_succ]
  have h1 : ((1 - Complex.I) / 2) * (Complex.I * tau) = ((1 + Complex.I) / 2) * tau := by
    calc
      ((1 - Complex.I) / 2) * (Complex.I * tau)
          = ((Complex.I - Complex.I ^ 2) / 2) * tau := by ring
      _ = ((1 + Complex.I) / 2) * tau := by rw [Complex.I_sq]; ring
  have h2 :
      ((1 - Complex.I) / 2) * (lam + (1 - Complex.I) * tau) =
        ((1 - Complex.I) / 2) * lam - Complex.I * tau := by
    calc
      ((1 - Complex.I) / 2) * (lam + (1 - Complex.I) * tau)
          = ((1 - Complex.I) / 2) * lam +
              ((1 - 2 * Complex.I + Complex.I ^ 2) / 2) * tau := by ring
      _ = ((1 - Complex.I) / 2) * lam - Complex.I * tau := by rw [Complex.I_sq]; ring
  calc
    ((1 - Complex.I) / 2) ^ n * Complex.I ^ digitSum n ω *
        (((1 + Complex.I) / 2) * tau +
          ((ω n : ℕ) : ℂ) * (((1 - Complex.I) / 2) * lam - Complex.I * tau))
        = ((1 - Complex.I) / 2) ^ n * Complex.I ^ digitSum n ω *
            (((1 - Complex.I) / 2) * (Complex.I * tau) +
              ((ω n : ℕ) : ℂ) * (((1 - Complex.I) / 2) * (lam + (1 - Complex.I) * tau))) := by
          rw [h1, h2]
    _ = (((1 - Complex.I) / 2) ^ n * ((1 - Complex.I) / 2)) *
          (Complex.I ^ digitSum n ω *
            (Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau))) := by
          ring

private lemma norm_fin_two_le_one_aux (a : Fin 2) : ‖((a : ℕ) : ℂ)‖ ≤ 1 := by
  fin_cases a <;> simp

/-- Summability of the complex power series terms for `transformedProj lam tau ω`. -/
theorem summable_transformedProj_term (lam tau : ℂ) (ω : ℕ → Fin 2) :
    Summable (fun n : ℕ ↦
      (1 + Complex.I)⁻¹ ^ (n + 1) *
        (Complex.I ^ digitSum n ω *
          (Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau)))) := by
  let C : ℝ := ‖tau‖ + ‖lam + (1 - Complex.I) * tau‖
  have hgeom :
      Summable (fun n : ℕ ↦ (1 / Real.sqrt 2) ^ n * ((1 / Real.sqrt 2) * C)) :=
    (summable_geometric_of_lt_one (by positivity) one_div_sqrt_two_lt_one).mul_right _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, one_add_I_inv, norm_one_sub_I_div_two, pow_succ, norm_pow,
    Complex.norm_I, one_pow, one_mul, mul_assoc]
  gcongr
  calc
    ‖Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau)‖
        ≤ ‖Complex.I * tau‖ + ‖((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau)‖ :=
          norm_add_le _ _
    _ = ‖tau‖ + ‖((ω n : ℕ) : ℂ)‖ * ‖lam + (1 - Complex.I) * tau‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
    _ ≤ ‖tau‖ + 1 * ‖lam + (1 - Complex.I) * tau‖ := by
          gcongr
          exact norm_fin_two_le_one_aux (ω n)
    _ = C := by rw [one_mul]

/-- Explicit `HasSum` expansion for the transformed canonical projection:
$$\widehat{\Pi}(\omega) = \sum_{n = 0}^{\infty} (1 + i)^{-(n + 1)} i^{q_n(\omega)}
\bigl(i\tau + \omega_n (\lambda + (1 - i)\tau)\bigr).$$ -/
theorem hasSum_transformedProj (lam tau : ℂ) (ω : ℕ → Fin 2) :
    HasSum
      (fun n : ℕ ↦
        (1 + Complex.I)⁻¹ ^ (n + 1) *
          (Complex.I ^ digitSum n ω *
            (Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau))))
      (transformedProj lam tau ω) := by
  let f : ℕ → ℂ := fun n ↦
    (1 + Complex.I)⁻¹ ^ (n + 1) *
      (Complex.I ^ digitSum n ω *
        (Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau)))
  have hf : Summable f := summable_transformedProj_term lam tau ω
  obtain ⟨R, hR⟩ := isCompact_levyDragon.isBounded.subset_closedBall (0 : ℂ)
  let B : ℝ := ‖lam‖ * R + ‖tau‖
  have hbound : ∀ τ : ℕ → Fin 2, ‖transformedProj lam tau τ‖ ≤ B := fun τ ↦ by
    have hτ : ‖levyProj τ‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (levyProj_mem_levyDragon τ)
    rw [transformedProj_apply, affineMap_apply]
    calc
      ‖lam * levyProj τ + tau‖ ≤ ‖lam * levyProj τ‖ + ‖tau‖ := norm_add_le _ _
      _ = ‖lam‖ * ‖levyProj τ‖ + ‖tau‖ := by rw [norm_mul]
      _ ≤ ‖lam‖ * R + ‖tau‖ := by gcongr
  have hrem :
      Tendsto (fun k : ℕ ↦ ‖(∑ n ∈ Finset.range k, f n) - transformedProj lam tau ω‖)
        atTop (𝓝 0) := by
    have hzero : Tendsto (fun k : ℕ ↦ (1 / Real.sqrt 2) ^ k * B) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) one_div_sqrt_two_lt_one).mul_const B
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
    have hiter := transformedProj_iterate lam tau k ω
    simp_rw [transformedProj_iterate_term_eq] at hiter
    have hdiff :
        (∑ n ∈ Finset.range k, f n) - transformedProj lam tau ω =
          -(((1 - Complex.I) / 2) ^ k * Complex.I ^ digitSum k ω *
            transformedProj lam tau (Dynamics.seqShift^[k] ω)) := by
      linear_combination -hiter
    rw [hdiff, norm_neg, norm_mul, norm_mul, norm_pow, norm_one_sub_I_div_two, norm_pow,
      Complex.norm_I, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg (by positivity) k)
  have htend :
      Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range k, f n) atTop (𝓝 (transformedProj lam tau ω)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hrem
  have htsum_eq : transformedProj lam tau ω = ∑' n : ℕ, f n :=
    tendsto_nhds_unique htend hf.hasSum.tendsto_sum_nat
  exact htsum_eq ▸ hf.hasSum

/-- Infinite series representation of `transformedProj lam tau ω` via `tsum`. -/
theorem transformedProj_eq_tsum (lam tau : ℂ) (ω : ℕ → Fin 2) :
    transformedProj lam tau ω =
      ∑' n : ℕ,
        (1 + Complex.I)⁻¹ ^ (n + 1) *
          (Complex.I ^ digitSum n ω *
            (Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau))) :=
  (hasSum_transformedProj lam tau ω).tsum_eq.symm

end TransformedProjectionAndSeries

section TransformedDigraphAndMainTheorem

/-- Vertex labeling of the transformed $8$-node digraph assigning
$i^{v_1.\mathrm{val}} (i\tau + v_2 (\lambda + (1 - i)\tau))$ to each vertex
$v = (v_1, v_2) \in \mathrm{ZMod}\,4 \times \mathrm{Fin}\,2$. -/
noncomputable def transformedLabel (lam tau : ℂ) (v : LevyVertex) : ℂ :=
  Complex.I ^ v.1.val * (Complex.I * tau + ((v.2 : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau))

/-- Definitional equality for `transformedLabel`. -/
lemma transformedLabel_def (lam tau : ℂ) (v : LevyVertex) :
    transformedLabel lam tau v =
      Complex.I ^ v.1.val *
        (Complex.I * tau + ((v.2 : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau)) :=
  rfl

/-- Pointwise evaluation of `transformedLabel`. -/
@[simp, grind =]
lemma transformedLabel_apply (lam tau : ℂ) (v : LevyVertex) :
    transformedLabel lam tau v =
      Complex.I ^ v.1.val *
        (Complex.I * tau + ((v.2 : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau)) :=
  rfl

/-- On vertices with second coordinate `0`, `transformedLabel` evaluates to
$i^{v_1.\mathrm{val} + 1} \tau$. -/
theorem transformedLabel_snd_zero (lam tau : ℂ) {v : LevyVertex} (hv : v.2 = 0) :
    transformedLabel lam tau v = Complex.I ^ (v.1.val + 1) * tau := by
  rw [transformedLabel_apply, hv, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, pow_succ]
  ring

/-- On vertices with second coordinate `1`, `transformedLabel` evaluates to
$i^{v_1.\mathrm{val}} (\lambda + \tau)$. -/
theorem transformedLabel_snd_one (lam tau : ℂ) {v : LevyVertex} (hv : v.2 = 1) :
    transformedLabel lam tau v = Complex.I ^ v.1.val * (lam + tau) := by
  rw [transformedLabel_apply, hv, Fin.val_one, Nat.cast_one, one_mul]
  ring

/-- Evaluation of `transformedLabel` at `(k, 0)`. -/
lemma transformedLabel_mk_zero (lam tau : ℂ) (k : ZMod 4) :
    transformedLabel lam tau (k, 0) = Complex.I ^ (k.val + 1) * tau :=
  transformedLabel_snd_zero lam tau rfl

/-- Evaluation of `transformedLabel` at `(k, 1)`. -/
lemma transformedLabel_mk_one (lam tau : ℂ) (k : ZMod 4) :
    transformedLabel lam tau (k, 1) = Complex.I ^ k.val * (lam + tau) :=
  transformedLabel_snd_one lam tau rfl

/-- The labeled directed graph governing the revolving structure of $S(\Lambda)$, sharing the
underlying digraph `levyDigraph` with `levyLabeledDigraph`. -/
noncomputable def transformedLabeledDigraph (lam tau : ℂ) : LabeledDigraph LevyVertex :=
  ⟨levyDigraph, transformedLabel lam tau⟩

/-- Definitional equality for `transformedLabeledDigraph`. -/
lemma transformedLabeledDigraph_def (lam tau : ℂ) :
    transformedLabeledDigraph lam tau = ⟨levyDigraph, transformedLabel lam tau⟩ :=
  rfl

/-- Underlying graph of `transformedLabeledDigraph`. -/
@[simp]
lemma transformedLabeledDigraph_graph (lam tau : ℂ) :
    (transformedLabeledDigraph lam tau).graph = levyDigraph :=
  rfl

/-- Vertex labeling of `transformedLabeledDigraph`. -/
@[simp]
lemma transformedLabeledDigraph_label (lam tau : ℂ) :
    (transformedLabeledDigraph lam tau).label = transformedLabel lam tau :=
  rfl

/-- The finite set of complex digits appearing as vertex labels on
`transformedLabeledDigraph lam tau`. -/
noncomputable def transformedDigitFinset (lam tau : ℂ) : Finset ℂ :=
  Finset.univ.image (transformedLabel lam tau)

/-- Definitional equality for `transformedDigitFinset`. -/
lemma transformedDigitFinset_def (lam tau : ℂ) :
    transformedDigitFinset lam tau = Finset.univ.image (transformedLabel lam tau) :=
  rfl

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]
  ring

private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  calc
    Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [Complex.I_sq]
    _ = 1 := by norm_num

/-- Explicit enumeration of the $8$-generator digit finset
$\{\lambda + \tau, i(\lambda + \tau), -(\lambda + \tau), -i(\lambda + \tau), \tau, i\tau, -\tau,
-i\tau\}$. -/
theorem transformedDigitFinset_eq (lam tau : ℂ) :
    transformedDigitFinset lam tau =
      {lam + tau, Complex.I * (lam + tau), -(lam + tau), -Complex.I * (lam + tau),
        tau, Complex.I * tau, -tau, -Complex.I * tau} := by
  ext z
  simp only [transformedDigitFinset_def, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, b, rfl⟩
    have hk : k.val < 4 := ZMod.val_lt k
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · rw [transformedLabel_mk_zero]
      interval_cases hval : k.val
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          rw [Complex.I_sq]; ring)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          rw [I_pow_three])))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [I_pow_four, one_mul])))))
    · rw [transformedLabel_mk_one]
      interval_cases hval : k.val
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inl (by rw [Complex.I_sq]; ring)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [I_pow_three]))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, by rw [transformedLabel_mk_one, ZMod.val_zero, pow_zero, one_mul]⟩
    · refine ⟨1, 1, ?_⟩
      have h1 : (1 : ZMod 4).val = 1 := rfl
      rw [transformedLabel_mk_one, h1, pow_one]
    · refine ⟨2, 1, ?_⟩
      have h2 : (2 : ZMod 4).val = 2 := rfl
      rw [transformedLabel_mk_one, h2, Complex.I_sq]
      ring
    · refine ⟨3, 1, ?_⟩
      have h3 : (3 : ZMod 4).val = 3 := rfl
      rw [transformedLabel_mk_one, h3, I_pow_three]
    · refine ⟨3, 0, ?_⟩
      have h3 : (3 : ZMod 4).val = 3 := rfl
      rw [transformedLabel_mk_zero, h3, I_pow_four, one_mul]
    · exact ⟨0, 0, by rw [transformedLabel_mk_zero, ZMod.val_zero, zero_add, pow_one]⟩
    · refine ⟨1, 0, ?_⟩
      have h1 : (1 : ZMod 4).val = 1 := rfl
      rw [transformedLabel_mk_zero, h1, Complex.I_sq]
      ring
    · refine ⟨2, 0, ?_⟩
      have h2 : (2 : ZMod 4).val = 2 := rfl
      rw [transformedLabel_mk_zero, h2, I_pow_three]

/-- The digit set of the transformed Lévy dragon $S(\Lambda)$ as a subset of $\mathbb{C}$. -/
noncomputable def transformedDigitSet (lam tau : ℂ) : Set ℂ :=
  (transformedDigitFinset lam tau : Set ℂ)

/-- Definitional equality for `transformedDigitSet`. -/
lemma transformedDigitSet_def (lam tau : ℂ) :
    transformedDigitSet lam tau = (transformedDigitFinset lam tau : Set ℂ) :=
  rfl

/-- Explicit set literal form of `transformedDigitSet`. -/
theorem transformedDigitSet_eq (lam tau : ℂ) :
    transformedDigitSet lam tau =
      {lam + tau, Complex.I * (lam + tau), -(lam + tau), -Complex.I * (lam + tau),
        tau, Complex.I * tau, -tau, -Complex.I * tau} := by
  rw [transformedDigitSet_def, transformedDigitFinset_eq]
  simp

/-- Membership characterization for `transformedDigitSet`. -/
@[simp, grind =]
theorem mem_transformedDigitSet_iff {lam tau z : ℂ} :
    z ∈ transformedDigitSet lam tau ↔
      z = lam + tau ∨ z = Complex.I * (lam + tau) ∨ z = -(lam + tau) ∨
        z = -Complex.I * (lam + tau) ∨ z = tau ∨ z = Complex.I * tau ∨
        z = -tau ∨ z = -Complex.I * tau := by
  rw [transformedDigitSet_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every vertex label of `transformedLabeledDigraph` lies in `transformedDigitSet`. -/
theorem transformedLabel_mem_transformedDigitSet (lam tau : ℂ) (v : LevyVertex) :
    transformedLabel lam tau v ∈ transformedDigitSet lam tau := by
  rw [transformedDigitSet_def, Finset.mem_coe, transformedDigitFinset_def]
  exact Finset.mem_image_of_mem (transformedLabel lam tau) (Finset.mem_univ v)

/-- Evaluation of `transformedLabel` along the canonical symbolic walk `levyWalk ω`. -/
lemma transformedLabel_levyWalk (lam tau : ℂ) (ω : ℕ → Fin 2) (n : ℕ) :
    transformedLabel lam tau (levyWalk ω n) =
      Complex.I ^ digitSum n ω *
        (Complex.I * tau + ((ω n : ℕ) : ℂ) * (lam + (1 - Complex.I) * tau)) := by
  rw [transformedLabel_apply, levyWalk_apply, ← i_pow_eq_zmod_val]

/-- Every point `transformedProj lam tau ω` is a revolving number with base $1 + i$, digit set
`transformedDigitSet lam tau`, digraph `transformedLabeledDigraph lam tau`, and multiplier $1$. -/
theorem isRevolvingNumberWith_transformedProj (lam tau : ℂ) (ω : ℕ → Fin 2) :
    IsRevolvingNumberWith (1 + Complex.I) (transformedDigitSet lam tau)
      (transformedLabeledDigraph lam tau) 1 (transformedProj lam tau ω) := by
  refine isRevolvingNumberWith_iff.mpr ⟨one_add_I_ne_zero, fun v ↦ ?_, ?_⟩
  · rw [transformedLabeledDigraph_label]
    exact transformedLabel_mem_transformedDigitSet lam tau v
  · refine ⟨fun n ↦ transformedLabel lam tau (levyWalk ω n), levyWalk ω,
      transformedProj lam tau ω, fun n ↦ transformedLabel_mem_transformedDigitSet lam tau _,
      fun n ↦ rfl, fun n ↦ ?_, ?_, (one_mul _).symm⟩
    · rw [transformedLabeledDigraph_graph]
      exact levyDigraph_adj_levyWalk ω n
    · simpa only [transformedLabel_levyWalk] using hasSum_transformedProj lam tau ω

/-- Every non-singular affine image $S(\Lambda)$ ($\lambda \neq 0$) admits a uniform revolving
structure with base $1 + i$, digit set `transformedDigitSet lam tau`, labeled digraph
`transformedLabeledDigraph lam tau`, and multiplier $1$. -/
theorem hasUniformRevolvingStructure_transformed {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    HasUniformRevolvingStructure (affineMap lam tau '' levyDragon) (1 + Complex.I)
      (transformedDigitSet lam tau) (transformedLabeledDigraph lam tau) 1 := by
  have hattr := transformedIFS_attractor_eq hlam tau
  refine hasUniformRevolvingStructure_iff.mpr ⟨one_ne_zero, fun x hx ↦ ?_⟩
  rw [← hattr] at hx
  have hmem : x ∈ Set.range (transformedProj lam tau) := by
    rw [range_transformedProj_eq, ← hattr]
    exact hx
  rcases Set.mem_range.mp hmem with ⟨ω, rfl⟩
  exact isRevolvingNumberWith_transformedProj lam tau ω

/-- Every non-singular affine image $S(\Lambda)$ ($\lambda \neq 0$) admits a revolving structure
with base $1 + i$, digit set `transformedDigitSet lam tau`, and labeled digraph
`transformedLabeledDigraph lam tau`. -/
theorem hasRevolvingStructure_transformed {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    HasRevolvingStructure (affineMap lam tau '' levyDragon) (1 + Complex.I)
      (transformedDigitSet lam tau) (transformedLabeledDigraph lam tau) :=
  (hasUniformRevolvingStructure_transformed hlam tau).hasRevolvingStructure

/-- Main theorem: for any non-singular linear transformation $S(z) = \lambda z + \tau$
($\lambda \neq 0$), the Lévy dragon $\Lambda$ and its image $S(\Lambda)$ have the same revolving
pattern. -/
theorem sameRevolvingPattern_levyDragon_transformed {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    SameRevolvingPattern levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph
      (affineMap lam tau '' levyDragon) (1 + Complex.I) (transformedDigitSet lam tau)
      (transformedLabeledDigraph lam tau) := by
  refine sameRevolvingPattern_iff.mpr
    ⟨hasRevolvingStructure_levyDragon, hasRevolvingStructure_transformed hlam tau, ?_⟩
  rw [levyLabeledDigraph_graph, transformedLabeledDigraph_graph]

end TransformedDigraphAndMainTheorem

section TranslatedExample

/-- The concrete translation $S(z) = z - \frac{1 - i}{2}$ on the complex plane. -/
noncomputable def translatedS : ℂ → ℂ :=
  affineMap 1 (-(1 - Complex.I) / 2)

/-- Definitional equality for `translatedS`. -/
lemma translatedS_def : translatedS = affineMap 1 (-(1 - Complex.I) / 2) :=
  rfl

/-- Pointwise evaluation of `translatedS`. -/
@[simp, grind =]
lemma translatedS_apply (z : ℂ) : translatedS z = z - (1 - Complex.I) / 2 := by
  rw [translatedS_def, affineMap_apply]
  ring

/-- First branch $\widehat{f}_0(z) = \frac{1 - i}{2} z - \frac{1}{2}$ of the translated Lévy dragon
IFS. -/
noncomputable def translatedF0 (z : ℂ) : ℂ :=
  ((1 - Complex.I) / 2) * z - 1 / 2

/-- Definitional equality for `translatedF0`. -/
lemma translatedF0_def : translatedF0 = fun z : ℂ ↦ ((1 - Complex.I) / 2) * z - 1 / 2 :=
  rfl

/-- Pointwise evaluation of `translatedF0`. -/
@[simp, grind =]
lemma translatedF0_apply (z : ℂ) : translatedF0 z = ((1 - Complex.I) / 2) * z - 1 / 2 :=
  rfl

/-- Second branch $\widehat{f}_1(z) = \frac{1 + i}{2} z + \frac{1}{2}$ of the translated Lévy
dragon IFS. -/
noncomputable def translatedF1 (z : ℂ) : ℂ :=
  ((1 + Complex.I) / 2) * z + 1 / 2

/-- Definitional equality for `translatedF1`. -/
lemma translatedF1_def : translatedF1 = fun z : ℂ ↦ ((1 + Complex.I) / 2) * z + 1 / 2 :=
  rfl

/-- Pointwise evaluation of `translatedF1`. -/
@[simp, grind =]
lemma translatedF1_apply (z : ℂ) : translatedF1 z = ((1 + Complex.I) / 2) * z + 1 / 2 :=
  rfl

/-- Specialization of `transformedF0` at $\lambda = 1$, $\tau = -(1 - i) / 2$ agrees with
`translatedF0`. -/
theorem transformedF0_translated :
    transformedF0 1 (-(1 - Complex.I) / 2) = translatedF0 := by
  funext z
  rw [transformedF0_apply, translatedF0_apply]
  calc
    ((1 - Complex.I) / 2) * z + ((1 + Complex.I) / 2) * (-(1 - Complex.I) / 2)
        = ((1 - Complex.I) / 2) * z - (1 - Complex.I ^ 2) / 4 := by ring
    _ = ((1 - Complex.I) / 2) * z - 1 / 2 := by rw [Complex.I_sq]; ring

/-- Specialization of `transformedF1` at $\lambda = 1$, $\tau = -(1 - i) / 2$ agrees with
`translatedF1`. -/
theorem transformedF1_translated :
    transformedF1 1 (-(1 - Complex.I) / 2) = translatedF1 := by
  funext z
  rw [transformedF1_apply, translatedF1_apply]
  calc
    ((1 + Complex.I) / 2) * z + ((1 - Complex.I) / 2) * (1 + -(1 - Complex.I) / 2)
        = ((1 + Complex.I) / 2) * z + (1 - Complex.I ^ 2) / 4 := by ring
    _ = ((1 + Complex.I) / 2) * z + 1 / 2 := by rw [Complex.I_sq]; ring

/-- Self-similarity equation $S(\Lambda) = \widehat{f}_0(S(\Lambda)) \cup
\widehat{f}_1(S(\Lambda))$ for the translated Lévy dragon. -/
theorem translated_levyDragon_eq_union :
    translatedS '' levyDragon =
      translatedF0 '' (translatedS '' levyDragon) ∪
        translatedF1 '' (translatedS '' levyDragon) := by
  rw [translatedS_def, ← transformedF0_translated, ← transformedF1_translated]
  exact transformed_levyDragon_eq_union 1 (-(1 - Complex.I) / 2)

/-- Canonical symbolic projection $\widehat{\Pi}(\omega) = \Pi(\omega) - \frac{1 - i}{2}$ of the
translated Lévy dragon IFS. -/
noncomputable def translatedProj (ω : ℕ → Fin 2) : ℂ :=
  transformedProj 1 (-(1 - Complex.I) / 2) ω

/-- Definitional equality for `translatedProj`. -/
lemma translatedProj_def : translatedProj = transformedProj 1 (-(1 - Complex.I) / 2) :=
  rfl

/-- Pointwise evaluation of `translatedProj`. -/
@[simp, grind =]
lemma translatedProj_apply (ω : ℕ → Fin 2) :
    translatedProj ω = translatedS (levyProj ω) :=
  rfl

/-- The range of `translatedProj` equals the translated Lévy dragon `translatedS '' levyDragon`. -/
theorem range_translatedProj_eq : Set.range translatedProj = translatedS '' levyDragon :=
  range_transformedProj_eq 1 (-(1 - Complex.I) / 2)

/-- Vertex labeling $i^{v_1.\mathrm{val}} (-1)^{1 - v_2}$ of the translated Lévy dragon digraph
with multiplier $c = (1 + i) / 2$. -/
noncomputable def translatedLabel (v : LevyVertex) : ℂ :=
  Complex.I ^ v.1.val * (-1 : ℂ) ^ (1 - (v.2 : ℕ))

/-- Definitional equality for `translatedLabel`. -/
lemma translatedLabel_def (v : LevyVertex) :
    translatedLabel v = Complex.I ^ v.1.val * (-1 : ℂ) ^ (1 - (v.2 : ℕ)) :=
  rfl

/-- Pointwise evaluation of `translatedLabel`. -/
@[simp, grind =]
lemma translatedLabel_apply (v : LevyVertex) :
    translatedLabel v = Complex.I ^ v.1.val * (-1 : ℂ) ^ (1 - (v.2 : ℕ)) :=
  rfl

/-- Labeled directed graph of the translated Lévy dragon over `levyDigraph`. -/
noncomputable def translatedLabeledDigraph : LabeledDigraph LevyVertex :=
  ⟨levyDigraph, translatedLabel⟩

/-- Definitional equality for `translatedLabeledDigraph`. -/
lemma translatedLabeledDigraph_def : translatedLabeledDigraph = ⟨levyDigraph, translatedLabel⟩ :=
  rfl

/-- Underlying graph of `translatedLabeledDigraph`. -/
@[simp]
lemma translatedLabeledDigraph_graph : translatedLabeledDigraph.graph = levyDigraph :=
  rfl

/-- Vertex labeling of `translatedLabeledDigraph`. -/
@[simp]
lemma translatedLabeledDigraph_label : translatedLabeledDigraph.label = translatedLabel :=
  rfl

/-- The four-element digit set $\{1, i, -1, -i\}$ of the translated Lévy dragon. -/
def translatedDigitSet : Set ℂ :=
  {1, Complex.I, -1, -Complex.I}

/-- Definitional equality for `translatedDigitSet`. -/
lemma translatedDigitSet_def : translatedDigitSet = {1, Complex.I, -1, -Complex.I} :=
  rfl

/-- Membership characterization for `translatedDigitSet`. -/
@[simp, grind =]
lemma mem_translatedDigitSet_iff {z : ℂ} :
    z ∈ translatedDigitSet ↔ z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I :=
  Iff.rfl

/-- Every vertex label of `translatedLabeledDigraph` lies in `translatedDigitSet`. -/
theorem translatedLabel_mem_translatedDigitSet (v : LevyVertex) :
    translatedLabel v ∈ translatedDigitSet := by
  rcases v with ⟨k, b⟩
  have hk : k.val < 4 := ZMod.val_lt k
  rw [translatedLabel_apply, mem_translatedDigitSet_iff]
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · simp only [Fin.val_zero, Nat.sub_zero, pow_one]
    interval_cases hval : k.val
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inl (by rw [Complex.I_sq]; ring)
    · exact Or.inr (Or.inl (by rw [I_pow_three]; ring))
  · simp only [Fin.val_one, Nat.sub_self, pow_zero, mul_one]
    interval_cases hval : k.val
    · exact Or.inl (pow_zero Complex.I)
    · exact Or.inr (Or.inl (pow_one Complex.I))
    · exact Or.inr (Or.inr (Or.inl Complex.I_sq))
    · exact Or.inr (Or.inr (Or.inr I_pow_three))

/-- Evaluation of `translatedLabel` along `levyWalk ω`. -/
lemma translatedLabel_levyWalk (ω : ℕ → Fin 2) (n : ℕ) :
    translatedLabel (levyWalk ω n) =
      Complex.I ^ digitSum n ω * (-1 : ℂ) ^ (1 - (ω n : ℕ)) := by
  rw [translatedLabel_apply, levyWalk_apply, ← i_pow_eq_zmod_val]

private lemma translated_term_eq (ω : ℕ → Fin 2) (n : ℕ) :
    (1 + Complex.I)⁻¹ ^ (n + 1) *
        (Complex.I ^ digitSum n ω *
          (Complex.I * (-(1 - Complex.I) / 2) +
            ((ω n : ℕ) : ℂ) * (1 + (1 - Complex.I) * (-(1 - Complex.I) / 2)))) =
      ((1 + Complex.I) / 2) *
        ((1 + Complex.I)⁻¹ ^ (n + 1) *
          (Complex.I ^ digitSum n ω * (-1 : ℂ) ^ (1 - (ω n : ℕ)))) := by
  have htau : Complex.I * (-(1 - Complex.I) / 2) = -((1 + Complex.I) / 2) := by
    calc
      Complex.I * (-(1 - Complex.I) / 2) = (-Complex.I + Complex.I ^ 2) / 2 := by ring
      _ = -((1 + Complex.I) / 2) := by rw [Complex.I_sq]; ring
  have hlam : 1 + (1 - Complex.I) * (-(1 - Complex.I) / 2) = 1 + Complex.I := by
    calc
      1 + (1 - Complex.I) * (-(1 - Complex.I) / 2)
          = 1 - (1 - 2 * Complex.I + Complex.I ^ 2) / 2 := by ring
      _ = 1 + Complex.I := by rw [Complex.I_sq]; ring
  rw [htau, hlam]
  rcases Fin.exists_fin_two.mp ⟨ω n, rfl⟩ with h | h
  · rw [h, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero, pow_one]
    ring
  · rw [h, Fin.val_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    ring

/-- Unscaled `HasSum` expansion for the translated Lévy dragon with digits
$i^{q_n(\omega)} (-1)^{1 - \omega_n}$. -/
theorem hasSum_translatedProj_unscaled (ω : ℕ → Fin 2) :
    HasSum
      (fun n : ℕ ↦
        (1 + Complex.I)⁻¹ ^ (n + 1) *
          (Complex.I ^ digitSum n ω * (-1 : ℂ) ^ (1 - (ω n : ℕ))))
      (((1 + Complex.I) / 2)⁻¹ * translatedProj ω) := by
  have hsum := hasSum_transformedProj 1 (-(1 - Complex.I) / 2) ω
  simp_rw [translated_term_eq] at hsum
  have hmul := hsum.mul_left ((1 + Complex.I) / 2)⁻¹
  have hcancel :
      (fun n : ℕ ↦
        ((1 + Complex.I) / 2)⁻¹ *
          (((1 + Complex.I) / 2) *
            ((1 + Complex.I)⁻¹ ^ (n + 1) *
              (Complex.I ^ digitSum n ω * (-1 : ℂ) ^ (1 - (ω n : ℕ)))))) =
      fun n : ℕ ↦
        (1 + Complex.I)⁻¹ ^ (n + 1) *
          (Complex.I ^ digitSum n ω * (-1 : ℂ) ^ (1 - (ω n : ℕ))) := by
    funext n
    exact inv_mul_cancel_left₀ one_add_I_div_two_ne_zero _
  rw [hcancel] at hmul
  exact hmul

/-- Power series expansion of `translatedProj ω` with leading factor $(1 + i) / 2$ and digits
$i^{q_n(\omega)} (-1)^{1 - \omega_n}$. -/
theorem hasSum_translatedProj (ω : ℕ → Fin 2) :
    HasSum
      (fun n : ℕ ↦
        ((1 + Complex.I) / 2) *
          ((1 + Complex.I)⁻¹ ^ (n + 1) *
            (Complex.I ^ digitSum n ω * (-1 : ℂ) ^ (1 - (ω n : ℕ)))))
      (translatedProj ω) := by
  have hsum := hasSum_transformedProj 1 (-(1 - Complex.I) / 2) ω
  rw [translatedProj_def]
  simpa only [translated_term_eq] using hsum

/-- Explicit factored `tsum` formula
$\widehat{\Pi}(\omega) = \frac{1 + i}{2} \sum_{n = 0}^{\infty} (1 + i)^{-(n + 1)} i^{q_n(\omega)}
(-1)^{1 - \omega_n}$. -/
theorem translatedProj_eq_mul_tsum (ω : ℕ → Fin 2) :
    translatedProj ω =
      ((1 + Complex.I) / 2) *
        ∑' n : ℕ,
          (1 + Complex.I)⁻¹ ^ (n + 1) *
            (Complex.I ^ digitSum n ω * (-1 : ℂ) ^ (1 - (ω n : ℕ))) := by
  rw [(hasSum_translatedProj_unscaled ω).tsum_eq,
    mul_inv_cancel_left₀ one_add_I_div_two_ne_zero]

/-- Every point `translatedProj ω` is a revolving number with base $1 + i$, digit set
`{1, i, -1, -i}`, labeled digraph `translatedLabeledDigraph`, and multiplier $(1 + i) / 2$. -/
theorem isRevolvingNumberWith_translatedProj (ω : ℕ → Fin 2) :
    IsRevolvingNumberWith (1 + Complex.I) translatedDigitSet translatedLabeledDigraph
      ((1 + Complex.I) / 2) (translatedProj ω) := by
  refine isRevolvingNumberWith_iff.mpr
    ⟨one_add_I_ne_zero, translatedLabel_mem_translatedDigitSet, ?_⟩
  refine ⟨fun n ↦ translatedLabel (levyWalk ω n), levyWalk ω,
    ((1 + Complex.I) / 2)⁻¹ * translatedProj ω,
    fun n ↦ translatedLabel_mem_translatedDigitSet _, fun _ ↦ rfl,
    levyDigraph_adj_levyWalk ω, ?_, ?_⟩
  · simpa only [translatedLabel_levyWalk] using hasSum_translatedProj_unscaled ω
  · exact (mul_inv_cancel_left₀ one_add_I_div_two_ne_zero (translatedProj ω)).symm

/-- The translated Lévy dragon $S(\Lambda)$ has a uniform revolving structure with parameters
$(1 + i, \{1, i, -1, -i\}, \text{`translatedLabeledDigraph`}, (1 + i) / 2)$. -/
theorem hasUniformRevolvingStructure_translated :
    HasUniformRevolvingStructure (translatedS '' levyDragon) (1 + Complex.I)
      translatedDigitSet translatedLabeledDigraph ((1 + Complex.I) / 2) := by
  refine hasUniformRevolvingStructure_iff.mpr ⟨one_add_I_div_two_ne_zero, fun x hx ↦ ?_⟩
  rw [← range_translatedProj_eq] at hx
  rcases Set.mem_range.mp hx with ⟨ω, rfl⟩
  exact isRevolvingNumberWith_translatedProj ω

/-- The translated Lévy dragon $S(\Lambda)$ admits a revolving structure with base $1 + i$ and
$4$-element digit set $\{1, i, -1, -i\}$. -/
theorem hasRevolvingStructure_translated :
    HasRevolvingStructure (translatedS '' levyDragon) (1 + Complex.I)
      translatedDigitSet translatedLabeledDigraph :=
  hasUniformRevolvingStructure_translated.hasRevolvingStructure

/-- The Lévy dragon $\Lambda$ and its translation $S(\Lambda)$ under $S(z) = z - (1 - i) / 2$ have
the same revolving pattern. -/
theorem sameRevolvingPattern_levyDragon_translated :
    SameRevolvingPattern levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph
      (translatedS '' levyDragon) (1 + Complex.I) translatedDigitSet translatedLabeledDigraph :=
  sameRevolvingPattern_iff.mpr
    ⟨hasRevolvingStructure_levyDragon, hasRevolvingStructure_translated, rfl⟩

end TranslatedExample

section DigitCountClassification

/-- The number of distinct digits $d = |\text{`transformedDigitFinset lam tau`}|$ in the revolving
structure of $S(\Lambda)$. -/
noncomputable def digitCount (lam tau : ℂ) : ℕ :=
  (transformedDigitFinset lam tau).card

/-- Definitional equality for `digitCount`. -/
lemma digitCount_def (lam tau : ℂ) :
    digitCount lam tau = (transformedDigitFinset lam tau).card :=
  rfl

private noncomputable def orbitFinset (w : ℂ) : Finset ℂ :=
  {w, Complex.I * w, -w, -Complex.I * w}

private lemma transformedDigitFinset_eq_orbitFinset_union (lam tau : ℂ) :
    transformedDigitFinset lam tau = orbitFinset (lam + tau) ∪ orbitFinset tau := by
  ext z
  simp only [transformedDigitFinset_eq, orbitFinset, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

private lemma orbitFinset_zero : orbitFinset 0 = {0} := by
  ext z
  simp [orbitFinset]

private lemma card_orbitFinset_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    (orbitFinset w).card = 4 := by
  have h1I : (1 : ℂ) ≠ Complex.I := by
    intro h; have := congr_arg Complex.im h; simp at this
  have h1m1 : (1 : ℂ) ≠ -1 := by
    intro h; have := congr_arg Complex.re h; norm_num at this
  have h1mI : (1 : ℂ) ≠ -Complex.I := by
    intro h; have := congr_arg Complex.im h; simp at this
  have hIm1 : (Complex.I : ℂ) ≠ -1 := by
    intro h; have := congr_arg Complex.im h; simp at this
  have hImI : (Complex.I : ℂ) ≠ -Complex.I := by
    intro h; have := congr_arg Complex.im h; norm_num at this
  have hm1mI : (-1 : ℂ) ≠ -Complex.I := by
    intro h; have := congr_arg Complex.im h; simp at this
  have hne : ∀ {a b : ℂ}, a ≠ b → a * w ≠ b * w := fun hab h ↦ hab (mul_right_cancel₀ hw h)
  have hm1 : w ∉ ({Complex.I * w, -w, -Complex.I * w} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · simpa using hne h1I
    · simpa using hne h1m1
    · simpa using hne h1mI
  have hm2 : Complex.I * w ∉ ({-w, -Complex.I * w} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · simpa using hne hIm1
    · simpa using hne hImI
  have hm3 : -w ∉ ({-Complex.I * w} : Finset ℂ) := by
    rw [Finset.mem_singleton]
    simpa using hne hm1mI
  change (insert w (insert (Complex.I * w) (insert (-w) ({-Complex.I * w} : Finset ℂ)))).card = 4
  rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
    Finset.card_insert_of_notMem hm3, Finset.card_singleton]

private lemma mem_orbitFinset_iff_exists_pow {w z : ℂ} :
    z ∈ orbitFinset w ↔ ∃ k : ℕ, Complex.I ^ k * w = z := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by rw [Complex.I_sq]; ring⟩
    · exact ⟨3, by rw [I_pow_three]⟩
  · rintro ⟨k, rfl⟩
    rw [i_pow_eq_zmod_val k]
    have hk : (k : ZMod 4).val < 4 := ZMod.val_lt (k : ZMod 4)
    interval_cases hval : (k : ZMod 4).val
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [Complex.I_sq]; ring)))
    · exact Or.inr (Or.inr (Or.inr (by rw [I_pow_three])))

private lemma digitCount_eq_four_of_exists_pow {lam : ℂ} (hlam : lam ≠ 0) {tau : ℂ}
    (hk : ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau) :
    digitCount lam tau = 4 := by
  rcases hk with ⟨k, hk_eq⟩
  have hw1 : lam + tau ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk_eq
    rw [← hk_eq, add_zero] at h0
    exact hlam h0
  have hsub : orbitFinset tau ⊆ orbitFinset (lam + tau) := by
    intro z hz
    rcases mem_orbitFinset_iff_exists_pow.mp hz with ⟨m, rfl⟩
    refine mem_orbitFinset_iff_exists_pow.mpr ⟨m + k, ?_⟩
    rw [pow_add, mul_assoc, hk_eq]
  rw [digitCount_def, transformedDigitFinset_eq_orbitFinset_union,
    Finset.union_eq_left.mpr hsub]
  exact card_orbitFinset_of_ne_zero hw1

private lemma disjoint_orbitFinset_of_not_exists_pow {lam tau : ℂ}
    (hnk : ¬ ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau) :
    Disjoint (orbitFinset (lam + tau)) (orbitFinset tau) := by
  refine Finset.disjoint_left.mpr fun z hz1 hz0 ↦ hnk ?_
  rcases mem_orbitFinset_iff_exists_pow.mp hz1 with ⟨a, rfl⟩
  rcases mem_orbitFinset_iff_exists_pow.mp hz0 with ⟨b, hb⟩
  refine ⟨3 * b + a, ?_⟩
  calc
    Complex.I ^ (3 * b + a) * (lam + tau)
        = Complex.I ^ (3 * b) * (Complex.I ^ a * (lam + tau)) := by rw [pow_add, mul_assoc]
    _ = Complex.I ^ (3 * b) * (Complex.I ^ b * tau) := by rw [hb]
    _ = (Complex.I ^ 4) ^ b * tau := by
          rw [← mul_assoc, ← pow_add, show 3 * b + b = 4 * b by ring, pow_mul]
    _ = tau := by rw [I_pow_four, one_pow, one_mul]

private lemma not_exists_pow_of_tau_zero_or_neg_lam {lam : ℂ} (hlam : lam ≠ 0) {tau : ℂ}
    (ht : tau = 0 ∨ tau = -lam) :
    ¬ ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau := by
  rintro ⟨k, hk⟩
  rcases ht with rfl | rfl
  · rw [add_zero] at hk
    exact hlam ((mul_eq_zero.mp hk).resolve_left (pow_ne_zero k Complex.I_ne_zero))
  · rw [add_neg_cancel, mul_zero] at hk
    exact hlam (neg_eq_zero.mp hk.symm)

private lemma digitCount_eq_five_of_tau_zero_or_neg_lam {lam : ℂ} (hlam : lam ≠ 0) {tau : ℂ}
    (ht : tau = 0 ∨ tau = -lam) :
    digitCount lam tau = 5 := by
  have hdisj :=
    disjoint_orbitFinset_of_not_exists_pow (not_exists_pow_of_tau_zero_or_neg_lam hlam ht)
  rw [digitCount_def, transformedDigitFinset_eq_orbitFinset_union,
    Finset.card_union_of_disjoint hdisj]
  rcases ht with rfl | rfl
  · rw [add_zero, card_orbitFinset_of_ne_zero hlam, orbitFinset_zero, Finset.card_singleton]
  · rw [add_neg_cancel, orbitFinset_zero, Finset.card_singleton,
      card_orbitFinset_of_ne_zero (neg_ne_zero.mpr hlam)]

private lemma digitCount_eq_eight_of_general {lam tau : ℂ}
    (hnk : ¬ ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau)
    (ht0 : tau ≠ 0) (htl : tau ≠ -lam) :
    digitCount lam tau = 8 := by
  have hw1 : lam + tau ≠ 0 := by
    intro h
    exact htl (eq_neg_of_add_eq_zero_right h)
  rw [digitCount_def, transformedDigitFinset_eq_orbitFinset_union,
    Finset.card_union_of_disjoint (disjoint_orbitFinset_of_not_exists_pow hnk),
    card_orbitFinset_of_ne_zero hw1, card_orbitFinset_of_ne_zero ht0]

/-- For a non-singular affine map $S(z) = \lambda z + \tau$ ($\lambda \neq 0$), the number of
distinct revolving digits of $S(\Lambda)$ is $4$, $5$, or $8$. -/
theorem digitCount_cases {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 4 ∨ digitCount lam tau = 5 ∨ digitCount lam tau = 8 := by
  by_cases hk : ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau
  · exact Or.inl (digitCount_eq_four_of_exists_pow hlam hk)
  · by_cases ht : tau = 0 ∨ tau = -lam
    · exact Or.inr (Or.inl (digitCount_eq_five_of_tau_zero_or_neg_lam hlam ht))
    · push Not at ht
      exact Or.inr (Or.inr (digitCount_eq_eight_of_general hk ht.1 ht.2))

/-- For $\lambda \neq 0$, the revolving structure of $S(\Lambda)$ has $4$ distinct digits if and
only if $\exists k \in \mathbb{N},\; i^k (\lambda + \tau) = \tau$. -/
theorem digitCount_eq_four_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 4 ↔ ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau := by
  constructor
  · intro hd
    by_contra hnk
    by_cases ht : tau = 0 ∨ tau = -lam
    · have h5 := digitCount_eq_five_of_tau_zero_or_neg_lam hlam ht
      omega
    · push Not at ht
      have h8 := digitCount_eq_eight_of_general hnk ht.1 ht.2
      omega
  · exact digitCount_eq_four_of_exists_pow hlam

/-- For $\lambda \neq 0$, the revolving structure of $S(\Lambda)$ has $5$ distinct digits if and
only if $\tau = 0$ or $\tau = -\lambda$. -/
theorem digitCount_eq_five_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 5 ↔ tau = 0 ∨ tau = -lam := by
  constructor
  · intro hd
    by_contra hnt
    push Not at hnt
    by_cases hk : ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau
    · have h4 := digitCount_eq_four_of_exists_pow hlam hk
      omega
    · have h8 := digitCount_eq_eight_of_general hk hnt.1 hnt.2
      omega
  · exact digitCount_eq_five_of_tau_zero_or_neg_lam hlam

/-- For $\lambda \neq 0$, the revolving structure of $S(\Lambda)$ has $8$ distinct digits if and
only if $(\nexists k \in \mathbb{N},\; i^k (\lambda + \tau) = \tau)$, $\tau \neq 0$, and
$\tau \neq -\lambda$. -/
theorem digitCount_eq_eight_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ) :
    digitCount lam tau = 8 ↔
      (¬ ∃ k : ℕ, Complex.I ^ k * (lam + tau) = tau) ∧ tau ≠ 0 ∧ tau ≠ -lam := by
  constructor
  · intro hd
    refine ⟨?_, ?_, ?_⟩
    · intro hk
      have h4 := digitCount_eq_four_of_exists_pow hlam hk
      omega
    · intro ht0
      have h5 := digitCount_eq_five_of_tau_zero_or_neg_lam hlam (Or.inl ht0)
      omega
    · intro htl
      have h5 := digitCount_eq_five_of_tau_zero_or_neg_lam hlam (Or.inr htl)
      omega
  · rintro ⟨hnk, ht0, htl⟩
    exact digitCount_eq_eight_of_general hnk ht0 htl

/-- If $\lambda \neq 0$ and $S(\Lambda)$ has $4$ revolving digits, then
$\tau = i^k (\tau + \lambda)$ for some $k \in \{1, 2, 3\}$. -/
theorem exists_k_mem_one_two_three_of_digitCount_eq_four {lam : ℂ} (hlam : lam ≠ 0) {tau : ℂ}
    (hd : digitCount lam tau = 4) :
    ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) ∧ tau = Complex.I ^ k * (tau + lam) := by
  rcases (digitCount_eq_four_iff hlam tau).mp hd with ⟨k₀, hk₀⟩
  rw [i_pow_eq_zmod_val k₀] at hk₀
  let k : ℕ := (k₀ : ZMod 4).val
  have hk_lt : k < 4 := ZMod.val_lt (k₀ : ZMod 4)
  have hk_eq : tau = Complex.I ^ k * (tau + lam) := by
    rw [add_comm tau lam]
    exact hk₀.symm
  interval_cases k
  · have hlam0 : lam = 0 := by
      rw [pow_zero, one_mul] at hk_eq
      linear_combination -hk_eq
    exact False.elim (hlam hlam0)
  · exact ⟨1, Or.inl rfl, hk_eq⟩
  · exact ⟨2, Or.inr (Or.inl rfl), hk_eq⟩
  · exact ⟨3, Or.inr (Or.inr rfl), hk_eq⟩

/-- When $\lambda \neq 0$ and $d = 4$, the fixed points $\lambda + \tau$ and $\tau$ lie on the
same circle centered at the origin: $\|\lambda + \tau\| = \|\tau\|$. -/
theorem norm_lam_add_tau_eq_norm_tau_of_digitCount_eq_four {lam : ℂ} (hlam : lam ≠ 0) {tau : ℂ}
    (hd : digitCount lam tau = 4) :
    ‖lam + tau‖ = ‖tau‖ := by
  rcases exists_k_mem_one_two_three_of_digitCount_eq_four hlam hd with ⟨k, _, hk⟩
  conv_rhs => rw [hk]
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, add_comm]

/-- Sanity check on the translated IFS example ($\lambda = 1$, $\tau = -(1 - i) / 2$):
its transformed digit count equals $4$. -/
theorem digitCount_translated : digitCount 1 (-(1 - Complex.I) / 2) = 4 := by
  refine (digitCount_eq_four_iff one_ne_zero (-(1 - Complex.I) / 2)).mpr ⟨1, ?_⟩
  rw [pow_one]
  calc
    Complex.I * (1 + -(1 - Complex.I) / 2)
        = (Complex.I + Complex.I ^ 2) / 2 := by ring
    _ = -(1 - Complex.I) / 2 := by rw [Complex.I_sq]; ring

end DigitCountClassification

end Papers.arxiv_2606_05565
