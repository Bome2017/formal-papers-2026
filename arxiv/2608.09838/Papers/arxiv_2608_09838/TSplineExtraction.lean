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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Element-Wise Bézier Extraction and Rational T-Spline Surface Representation

Formalizes element-wise Bézier extraction for rational T-spline surfaces, establishing the exact
correspondence between global T-spline blending functions and element-wise rational Bézier
patches, together with a concrete 3-element non-planar watertight T-junction witness on
$[0, 1]^2 \to \mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2608_09838.TSplineElement.extractedLocalBasis`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedLocalBasis_def`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedLocalBasis_apply`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedLocalBasis_eq_patch`,
  `Papers.arxiv_2608_09838.TSplineElement.hasDerivAt_extractedLocalBasis_fst`,
  `Papers.arxiv_2608_09838.TSplineElement.hasDerivAt_extractedLocalBasis_snd`,
  `Papers.arxiv_2608_09838.TSplineElement.hasDerivAt_extractedPatch_denom_fst`,
  `Papers.arxiv_2608_09838.TSplineElement.hasDerivAt_extractedPatch_denom_snd`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedWeight_diffCtrlFst_eq`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedWeight_diffCtrlSnd_eq`
- `Papers.arxiv_2608_09838.RationalTSpline.weightSum_paramMap_eq_denom`,
  `Papers.arxiv_2608_09838.RationalTSpline.rationalBasis_eq_zero_of_notMem`,
  `Papers.arxiv_2608_09838.RationalTSpline.rationalBasis_active_eq`,
  `Papers.arxiv_2608_09838.RationalTSpline.eval_paramMap_eq_extractedPatch`,
  `Papers.arxiv_2608_09838.RationalTSpline.sum_rationalBasis_eq_one_on_element`,
  `Papers.arxiv_2608_09838.RationalTSpline.denom_extractedPatch_pos_of_weight_pos`,
  `Papers.arxiv_2608_09838.RationalTSpline.hasDerivWithinAt_rationalBasis_fst`,
  `Papers.arxiv_2608_09838.RationalTSpline.hasDerivAt_rationalBasis_fst`,
  `Papers.arxiv_2608_09838.RationalTSpline.hasDerivWithinAt_rationalBasis_snd`,
  `Papers.arxiv_2608_09838.RationalTSpline.hasDerivAt_rationalBasis_snd`,
  `Papers.arxiv_2608_09838.RationalTSpline.hasFDerivWithinAt_rationalBasis`
- `Papers.arxiv_2608_09838.tJunctionSurface`, `Papers.arxiv_2608_09838.tJunctionElem₀`,
  `Papers.arxiv_2608_09838.tJunctionElem₁`,
  `Papers.arxiv_2608_09838.tJunctionElem₂`,
  `Papers.arxiv_2608_09838.isExtractedFrom_tJunctionElem₀`,
  `Papers.arxiv_2608_09838.isExtractedFrom_tJunctionElem₁`,
  `Papers.arxiv_2608_09838.isExtractedFrom_tJunctionElem₂`,
  `Papers.arxiv_2608_09838.tJunction_denom_pos`,
  `Papers.arxiv_2608_09838.tJunction_watertight_edge`,
  `Papers.arxiv_2608_09838.tJunction_nonplanar`

## Source correspondence

From `jssc-module.tex` (`arXiv:2608.09838v1`), Section 2.1, Section 2.2, and Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09838

open PaperLib

/-! ### 1. Local Extracted Bernstein Basis and Partial Derivative Calculus -/

namespace TSplineElement

section LocalBasis

private lemma patch_castFst {p q m : ℕ} (h : m = p + 1)
    (C : Fin (m + 1) → Fin (q + 1) → ℝ) (ξ η : ℝ) :
    Bezier.patch C ξ η = Bezier.patch (fun (r : Fin (p + 2)) (s : Fin (q + 1)) ↦
      C (r.cast (congrArg Nat.succ h.symm)) s) ξ η := by subst h; rfl

private lemma patch_castSnd {p q n : ℕ} (h : n = q + 1)
    (C : Fin (p + 1) → Fin (n + 1) → ℝ) (ξ η : ℝ) :
    Bezier.patch C ξ η = Bezier.patch (fun (r : Fin (p + 1)) (s : Fin (q + 2)) ↦
      C r (s.cast (congrArg Nat.succ h.symm))) ξ η := by subst h; rfl

private lemma patch_castBoth {p q m n : ℕ} (hm : m = p + 1) (hn : n = q + 1)
    (C : Fin (m + 1) → Fin (n + 1) → ℝ) (ξ η : ℝ) :
    Bezier.patch C ξ η = Bezier.patch (fun (r : Fin (p + 2)) (s : Fin (q + 2)) ↦
      C (r.cast (congrArg Nat.succ hm.symm)) (s.cast (congrArg Nat.succ hn.symm))) ξ η := by
  subst hm hn; rfl

/-- Element-wise extracted T-spline blending polynomial
$N^e_a(\xi, \eta) = \sum_{r=0}^p \sum_{s=0}^q C^e_{a,(r,s)} B_r^p(\xi) B_s^q(\eta)$
on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def extractedLocalBasis {n d : ℕ} (e : TSplineElement n d)
    (a : Fin e.localCount) (ξ η : ℝ) : ℝ :=
  ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1), e.extraction a (r, s) *
    ((bernsteinPolynomial ℝ e.degU r.val).eval ξ * (bernsteinPolynomial ℝ e.degV s.val).eval η)

/-- Definitional unfolding of `TSplineElement.extractedLocalBasis`. -/
theorem extractedLocalBasis_def {n d : ℕ} (e : TSplineElement n d) (a : Fin e.localCount) :
    e.extractedLocalBasis a = fun ξ η ↦
      ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1), e.extraction a (r, s) *
        ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
          (bernsteinPolynomial ℝ e.degV s.val).eval η) := rfl

@[simp, grind =]
theorem extractedLocalBasis_apply {n d : ℕ} (e : TSplineElement n d)
    (a : Fin e.localCount) (ξ η : ℝ) :
    e.extractedLocalBasis a ξ η =
      ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1), e.extraction a (r, s) *
        ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
          (bernsteinPolynomial ℝ e.degV s.val).eval η) := rfl

/-- Representation of `TSplineElement.extractedLocalBasis` as a scalar `Bezier.patch`. -/
theorem extractedLocalBasis_eq_patch {n d : ℕ} (e : TSplineElement n d)
    (a : Fin e.localCount) (ξ η : ℝ) :
    e.extractedLocalBasis a ξ η = Bezier.patch (fun r s ↦ e.extraction a (r, s)) ξ η := by
  rw [extractedLocalBasis_apply, Bezier.patch_apply]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- First partial derivative of `extractedLocalBasis` on $\mathbb{R}$ when `e.degU = p + 1`. -/
theorem hasDerivAt_extractedLocalBasis_fst {n d p : ℕ} (e : TSplineElement n d)
    (hp : e.degU = p + 1) (a : Fin e.localCount) (ξ η : ℝ) :
    HasDerivAt (fun x ↦ e.extractedLocalBasis a x η)
      (Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
        e.extraction a (r.cast (congrArg Nat.succ hp.symm), s))) ξ η) ξ := by
  have hfun : (fun x ↦ e.extractedLocalBasis a x η) = fun x ↦ Bezier.patch
      (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
        e.extraction a (r.cast (congrArg Nat.succ hp.symm), s)) x η := by
    ext x; rw [extractedLocalBasis_eq_patch]; exact patch_castFst hp _ x η
  rw [hfun]; exact Bezier.hasDerivAt_patch_fst _ ξ η

/-- Second partial derivative of `extractedLocalBasis` on $\mathbb{R}$ when `e.degV = q + 1`. -/
theorem hasDerivAt_extractedLocalBasis_snd {n d q : ℕ} (e : TSplineElement n d)
    (hq : e.degV = q + 1) (a : Fin e.localCount) (ξ η : ℝ) :
    HasDerivAt (fun y ↦ e.extractedLocalBasis a ξ y)
      (Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
        e.extraction a (r, s.cast (congrArg Nat.succ hq.symm)))) ξ η) η := by
  have hfun : (fun y ↦ e.extractedLocalBasis a ξ y) = fun y ↦ Bezier.patch
      (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
        e.extraction a (r, s.cast (congrArg Nat.succ hq.symm))) ξ y := by
    ext y; rw [extractedLocalBasis_eq_patch]; exact patch_castSnd hq _ ξ y
  rw [hfun]; exact Bezier.hasDerivAt_patch_snd _ ξ η

/-- First partial derivative of `(e.extractedPatch S).denom` on $\mathbb{R}$ when
`e.degU = p + 1`. -/
theorem hasDerivAt_extractedPatch_denom_fst {d p : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hp : e.degU = p + 1) (ξ η : ℝ) :
    HasDerivAt (fun x ↦ (e.extractedPatch S).denom x η)
      (Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
        e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm)) s)) ξ η) ξ := by
  have hfun : (fun x ↦ (e.extractedPatch S).denom x η) = fun x ↦ Bezier.patch
      (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
        e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm)) s) x η := by
    ext x; rw [RationalBezierPatch.denom_apply, extractedPatch_weight]; exact patch_castFst hp _ x η
  rw [hfun]; exact Bezier.hasDerivAt_patch_fst _ ξ η

/-- Second partial derivative of `(e.extractedPatch S).denom` on $\mathbb{R}$ when
`e.degV = q + 1`. -/
theorem hasDerivAt_extractedPatch_denom_snd {d q : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hq : e.degV = q + 1) (ξ η : ℝ) :
    HasDerivAt (fun y ↦ (e.extractedPatch S).denom ξ y)
      (Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
        e.extractedWeight S r (s.cast (congrArg Nat.succ hq.symm)))) ξ η) η := by
  have hfun : (fun y ↦ (e.extractedPatch S).denom ξ y) = fun y ↦ Bezier.patch
      (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
        e.extractedWeight S r (s.cast (congrArg Nat.succ hq.symm))) ξ y := by
    ext y; rw [RationalBezierPatch.denom_apply, extractedPatch_weight]; exact patch_castSnd hq _ ξ y
  rw [hfun]; exact Bezier.hasDerivAt_patch_snd _ ξ η

/-- Expansion of the first denominator derivative as $W_{,\xi} = (\mathbf{w}^e)^\top
\mathbf{C}^e \mathbf{B}_{,\xi}$. -/
theorem extractedWeight_diffCtrlFst_eq {d p : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hp : e.degU = p + 1) (ξ η : ℝ) :
    Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
      e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm)) s)) ξ η =
      ∑ b : Fin e.localCount, S.weight (e.activeIdx b) *
        Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
          e.extraction b (r.cast (congrArg Nat.succ hp.symm), s))) ξ η := by
  have hnet : ∀ i j, Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
      e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm)) s) i j =
      ∑ b : Fin e.localCount, S.weight (e.activeIdx b) * Bezier.diffCtrlFst
        (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
          e.extraction b (r.cast (congrArg Nat.succ hp.symm), s)) i j := fun i j ↦ by
    simp only [Bezier.diffCtrlFst_apply, extractedWeight_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [Bezier.patch_apply, hnet, smul_eq_mul, Finset.mul_sum]
  have hswap : ∀ r : Fin (p + 1), (∑ s : Fin (e.degV + 1), ∑ b : Fin e.localCount,
      ((bernsteinPolynomial ℝ p r.val).eval ξ * (bernsteinPolynomial ℝ e.degV s.val).eval η) *
        (S.weight (e.activeIdx b) * Bezier.diffCtrlFst (fun (r : Fin (p + 2))
          (s : Fin (e.degV + 1)) ↦ e.extraction b (r.cast (congrArg Nat.succ hp.symm), s)) r s)) =
      ∑ b : Fin e.localCount, ∑ s : Fin (e.degV + 1), S.weight (e.activeIdx b) *
        (((bernsteinPolynomial ℝ p r.val).eval ξ * (bernsteinPolynomial ℝ e.degV s.val).eval η) *
          Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
            e.extraction b (r.cast (congrArg Nat.succ hp.symm), s)) r s) := fun r ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hswap]; exact Finset.sum_comm

/-- Expansion of the second denominator derivative as $W_{,\eta} = (\mathbf{w}^e)^\top
\mathbf{C}^e \mathbf{B}_{,\eta}$. -/
theorem extractedWeight_diffCtrlSnd_eq {d q : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hq : e.degV = q + 1) (ξ η : ℝ) :
    Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
      e.extractedWeight S r (s.cast (congrArg Nat.succ hq.symm)))) ξ η =
      ∑ b : Fin e.localCount, S.weight (e.activeIdx b) *
        Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
          e.extraction b (r, s.cast (congrArg Nat.succ hq.symm)))) ξ η := by
  have hnet : ∀ i j, Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
      e.extractedWeight S r (s.cast (congrArg Nat.succ hq.symm))) i j =
      ∑ b : Fin e.localCount, S.weight (e.activeIdx b) * Bezier.diffCtrlSnd
        (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
          e.extraction b (r, s.cast (congrArg Nat.succ hq.symm))) i j := fun i j ↦ by
    simp only [Bezier.diffCtrlSnd_apply, extractedWeight_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [Bezier.patch_apply, hnet, smul_eq_mul, Finset.mul_sum]
  have hswap : ∀ r : Fin (e.degU + 1), (∑ s : Fin (q + 1), ∑ b : Fin e.localCount,
      ((bernsteinPolynomial ℝ e.degU r.val).eval ξ * (bernsteinPolynomial ℝ q s.val).eval η) *
        (S.weight (e.activeIdx b) * Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2))
          ↦ e.extraction b (r, s.cast (congrArg Nat.succ hq.symm))) r s)) =
      ∑ b : Fin e.localCount, ∑ s : Fin (q + 1), S.weight (e.activeIdx b) *
        (((bernsteinPolynomial ℝ e.degU r.val).eval ξ * (bernsteinPolynomial ℝ q s.val).eval η) *
          Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
            e.extraction b (r, s.cast (congrArg Nat.succ hq.symm))) r s) := fun r ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hswap]; exact Finset.sum_comm

end LocalBasis

end TSplineElement

/-! ### 2. Element-Wise Bézier Extraction Theorems for Rational T-Splines -/

namespace RationalTSpline

variable {d : ℕ}

/-- Exact equivalence between the global rational T-spline weight denominator along
`e.paramMap ξ η` and `(e.extractedPatch S).denom ξ η` over $[0, 1]^2$. -/
theorem weightSum_paramMap_eq_denom (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    NURBS.weightSum S.weight (fun j ↦ S.blending j (e.paramMap ξ η)) =
      (e.extractedPatch S).denom ξ η := by
  classical
  obtain ⟨_, hinj, hzero, hactive⟩ := (TSplineElement.isExtractedFrom_iff S e).mp he
  rw [NURBS.weightSum_def]
  have hsub : ∑ i ∈ Finset.univ.image e.activeIdx, S.weight i * S.blending i (e.paramMap ξ η) =
      ∑ j : Fin S.numBasis, S.weight j * S.blending j (e.paramMap ξ η) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [hzero i (by simpa [Finset.mem_image, Set.mem_range] using hi) ξ hξ η hη, mul_zero]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ hab ↦ hinj hab)]
  have h1 : ∀ a : Fin e.localCount,
      S.weight (e.activeIdx a) * S.blending (e.activeIdx a) (e.paramMap ξ η) =
        ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1),
          ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
            (bernsteinPolynomial ℝ e.degV s.val).eval η) *
            (S.weight (e.activeIdx a) * e.extraction a (r, s)) := fun a ↦ by
    rw [hactive a ξ hξ η hη, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm, RationalBezierPatch.denom_apply, Bezier.patch_apply,
    TSplineElement.extractedPatch_weight]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, TSplineElement.extractedWeight_apply, Finset.mul_sum]

/-- Vanishing of inactive global rational T-spline basis functions along `e.paramMap ξ η`
on $[0, 1]^2$. -/
theorem rationalBasis_eq_zero_of_notMem (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    {i : Fin S.numBasis} (hi : i ∉ Set.range e.activeIdx)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    S.rationalBasis (e.paramMap ξ η) i = 0 := by
  have hzero := ((TSplineElement.isExtractedFrom_iff S e).mp he).2.2.1 i hi ξ hξ η hη
  rw [rationalBasis_apply, NURBS.basis_apply, hzero, mul_zero, zero_div]

/-- Element-wise Bézier extraction formula for active rational T-spline basis functions on
$[0, 1]^2$. -/
theorem rationalBasis_active_eq (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    (a : Fin e.localCount) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    S.rationalBasis (e.paramMap ξ η) (e.activeIdx a) =
      (S.weight (e.activeIdx a) *
        ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1), e.extraction a (r, s) *
          ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
            (bernsteinPolynomial ℝ e.degV s.val).eval η)) /
        (e.extractedPatch S).denom ξ η := by
  have hact := ((TSplineElement.isExtractedFrom_iff S e).mp he).2.2.2 a ξ hξ η hη
  rw [rationalBasis_apply, NURBS.basis_apply, weightSum_paramMap_eq_denom S e he hξ hη, hact]

/-- Version of `rationalBasis_active_eq` expressed via `TSplineElement.extractedLocalBasis`. -/
theorem rationalBasis_active_eq_extractedLocalBasis (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    (a : Fin e.localCount) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    S.rationalBasis (e.paramMap ξ η) (e.activeIdx a) =
      (S.weight (e.activeIdx a) * e.extractedLocalBasis a ξ η) /
        (e.extractedPatch S).denom ξ η := by
  rw [rationalBasis_active_eq S e he a hξ hη, TSplineElement.extractedLocalBasis_apply]

/-- Exact geometric equivalence between the global rational T-spline surface and the extracted
rational Bézier patch on $[0, 1]^2$: $\bm{x}(\Phi_e(\xi, \eta)) = \bm{x}^e(\xi, \eta)$. -/
theorem eval_paramMap_eq_extractedPatch (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    S.eval (e.paramMap ξ η) = (e.extractedPatch S).eval ξ η := by
  classical
  have hinj : Function.Injective e.activeIdx := ((TSplineElement.isExtractedFrom_iff S e).mp he).2.1
  rw [eval_apply, NURBS.point_def]; simp_rw [← rationalBasis_apply]
  have hsub : ∑ i ∈ Finset.univ.image e.activeIdx,
      S.rationalBasis (e.paramMap ξ η) i • S.ctrl i =
        ∑ i : Fin S.numBasis, S.rationalBasis (e.paramMap ξ η) i • S.ctrl i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [rationalBasis_eq_zero_of_notMem S e he
      (by simpa [Finset.mem_image, Set.mem_range] using hi) hξ hη, zero_smul]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ hab ↦ hinj hab)]
  have hnum_a : ∀ a : Fin e.localCount,
      (S.weight (e.activeIdx a) * e.extractedLocalBasis a ξ η) • S.ctrl (e.activeIdx a) =
        ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1),
          ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
            (bernsteinPolynomial ℝ e.degV s.val).eval η) •
            ((S.weight (e.activeIdx a) * e.extraction a (r, s)) • S.ctrl (e.activeIdx a)) := by
    intro a; rw [TSplineElement.extractedLocalBasis_apply, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul]; exact congrArg (· • S.ctrl (e.activeIdx a)) (by ring)
  have hred : (∑ a : Fin e.localCount,
      S.rationalBasis (e.paramMap ξ η) (e.activeIdx a) • S.ctrl (e.activeIdx a)) =
        ((e.extractedPatch S).denom ξ η)⁻¹ • ∑ a : Fin e.localCount,
          (S.weight (e.activeIdx a) * e.extractedLocalBasis a ξ η) • S.ctrl (e.activeIdx a) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [rationalBasis_active_eq_extractedLocalBasis S e he a hξ hη, div_eq_inv_mul, mul_smul]
  rw [hred]; simp_rw [hnum_a]
  rw [Finset.sum_comm, RationalBezierPatch.eval_apply, RationalBezierPatch.num_apply,
    Bezier.patch_apply, TSplineElement.extractedPatch_homogCtrl]
  refine congrArg (((e.extractedPatch S).denom ξ η)⁻¹ • ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TSplineElement.extractedHomogCtrl_apply, Finset.smul_sum]

/-- Partition of unity for the global rational T-spline basis along `e.paramMap ξ η` whenever
`(e.extractedPatch S).denom ξ η ≠ 0`. -/
theorem sum_rationalBasis_eq_one_on_element (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hW : (e.extractedPatch S).denom ξ η ≠ 0) :
    ∑ i : Fin S.numBasis, S.rationalBasis (e.paramMap ξ η) i = 1 := by
  simp_rw [rationalBasis_apply]
  refine NURBS.sum_basis_eq_one_of_ne_zero ?_
  rw [weightSum_paramMap_eq_denom S e he hξ hη]; exact hW

/-- Strict positivity of `(e.extractedPatch S).denom` on $[0, 1]^2$ when all extracted
Bernstein weights `e.extractedWeight S r s` are strictly positive. -/
theorem denom_extractedPatch_pos_of_weight_pos (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (hw : ∀ r s, 0 < e.extractedWeight S r s)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    0 < (e.extractedPatch S).denom ξ η := by
  refine (e.extractedPatch S).denom_pos_of_weight_pos (fun r s ↦ ?_) hξ hη
  rw [TSplineElement.extractedPatch_weight]; exact hw r s

/-- First partial derivative within $[0, 1]$ of an active rational T-spline basis function. -/
theorem hasDerivWithinAt_rationalBasis_fst {p : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S) (hp : e.degU = p + 1)
    (a : Fin e.localCount) {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hW : (e.extractedPatch S).denom ξ η ≠ 0) :
    HasDerivWithinAt (fun x ↦ S.rationalBasis (e.paramMap x η) (e.activeIdx a))
      (S.weight (e.activeIdx a) * (Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2))
        (s : Fin (e.degV + 1)) ↦ e.extraction a (r.cast (congrArg Nat.succ hp.symm), s))) ξ η /
          (e.extractedPatch S).denom ξ η - Bezier.patch (Bezier.diffCtrlFst
            (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
              e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm)) s)) ξ η /
            ((e.extractedPatch S).denom ξ η) ^ 2 * e.extractedLocalBasis a ξ η))
      (Set.Icc (0 : ℝ) 1) ξ := by
  have hnum := (e.hasDerivAt_extractedLocalBasis_fst hp a ξ η).const_mul (S.weight (e.activeIdx a))
  have hdiv := (hnum.div (e.hasDerivAt_extractedPatch_denom_fst S hp ξ η) hW).hasDerivWithinAt
    (s := Set.Icc (0 : ℝ) 1)
  convert hdiv.congr (f₁ := fun x ↦ S.rationalBasis (e.paramMap x η) (e.activeIdx a))
    (fun _ hx ↦ rationalBasis_active_eq_extractedLocalBasis S e he a hx hη)
    (rationalBasis_active_eq_extractedLocalBasis S e he a hξ hη) using 1
  field_simp [hW]

/-- First partial derivative on $(0, 1)$ of an active rational T-spline basis function. -/
theorem hasDerivAt_rationalBasis_fst {p : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S) (hp : e.degU = p + 1)
    (a : Fin e.localCount) {ξ η : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hW : (e.extractedPatch S).denom ξ η ≠ 0) :
    HasDerivAt (fun x ↦ S.rationalBasis (e.paramMap x η) (e.activeIdx a))
      (S.weight (e.activeIdx a) * (Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2))
        (s : Fin (e.degV + 1)) ↦ e.extraction a (r.cast (congrArg Nat.succ hp.symm), s))) ξ η /
          (e.extractedPatch S).denom ξ η - Bezier.patch (Bezier.diffCtrlFst
            (fun (r : Fin (p + 2)) (s : Fin (e.degV + 1)) ↦
              e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm)) s)) ξ η /
            ((e.extractedPatch S).denom ξ η) ^ 2 * e.extractedLocalBasis a ξ η)) ξ :=
  (hasDerivWithinAt_rationalBasis_fst S e he hp a (Set.Ioo_subset_Icc_self hξ) hη hW).hasDerivAt
    (Icc_mem_nhds hξ.1 hξ.2)

/-- Second partial derivative within $[0, 1]$ of an active rational T-spline basis function. -/
theorem hasDerivWithinAt_rationalBasis_snd {q : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S) (hq : e.degV = q + 1)
    (a : Fin e.localCount) {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hW : (e.extractedPatch S).denom ξ η ≠ 0) :
    HasDerivWithinAt (fun y ↦ S.rationalBasis (e.paramMap ξ y) (e.activeIdx a))
      (S.weight (e.activeIdx a) * (Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1))
        (s : Fin (q + 2)) ↦ e.extraction a (r, s.cast (congrArg Nat.succ hq.symm)))) ξ η /
          (e.extractedPatch S).denom ξ η - Bezier.patch (Bezier.diffCtrlSnd
            (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
              e.extractedWeight S r (s.cast (congrArg Nat.succ hq.symm)))) ξ η /
            ((e.extractedPatch S).denom ξ η) ^ 2 * e.extractedLocalBasis a ξ η))
      (Set.Icc (0 : ℝ) 1) η := by
  have hnum := (e.hasDerivAt_extractedLocalBasis_snd hq a ξ η).const_mul (S.weight (e.activeIdx a))
  have hdiv := (hnum.div (e.hasDerivAt_extractedPatch_denom_snd S hq ξ η) hW).hasDerivWithinAt
    (s := Set.Icc (0 : ℝ) 1)
  convert hdiv.congr (f₁ := fun y ↦ S.rationalBasis (e.paramMap ξ y) (e.activeIdx a))
    (fun _ hy ↦ rationalBasis_active_eq_extractedLocalBasis S e he a hξ hy)
    (rationalBasis_active_eq_extractedLocalBasis S e he a hξ hη) using 1
  field_simp [hW]

/-- Second partial derivative on $(0, 1)$ of an active rational T-spline basis function. -/
theorem hasDerivAt_rationalBasis_snd {q : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S) (hq : e.degV = q + 1)
    (a : Fin e.localCount) {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hW : (e.extractedPatch S).denom ξ η ≠ 0) :
    HasDerivAt (fun y ↦ S.rationalBasis (e.paramMap ξ y) (e.activeIdx a))
      (S.weight (e.activeIdx a) * (Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (e.degU + 1))
        (s : Fin (q + 2)) ↦ e.extraction a (r, s.cast (congrArg Nat.succ hq.symm)))) ξ η /
          (e.extractedPatch S).denom ξ η - Bezier.patch (Bezier.diffCtrlSnd
            (fun (r : Fin (e.degU + 1)) (s : Fin (q + 2)) ↦
              e.extractedWeight S r (s.cast (congrArg Nat.succ hq.symm)))) ξ η /
            ((e.extractedPatch S).denom ξ η) ^ 2 * e.extractedLocalBasis a ξ η)) η :=
  (hasDerivWithinAt_rationalBasis_snd S e he hq a hξ (Set.Ioo_subset_Icc_self hη) hW).hasDerivAt
    (Icc_mem_nhds hη.1 hη.2)

/-- Total Fréchet derivative within $[0, 1]^2$ of an active rational T-spline basis function. -/
theorem hasFDerivWithinAt_rationalBasis {p q : ℕ} (S : RationalTSpline d)
    (e : TSplineElement S.numBasis d) (he : e.IsExtractedFrom S)
    (hp : e.degU = p + 1) (hq : e.degV = q + 1) (a : Fin e.localCount) {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hW : (e.extractedPatch S).denom ξ η ≠ 0) :
    HasFDerivWithinAt (fun z : ℝ × ℝ ↦ S.rationalBasis (e.paramMap z.1 z.2) (e.activeIdx a))
      ((S.weight (e.activeIdx a) *
          (Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (q + 2)) ↦
            e.extraction a (r.cast (congrArg Nat.succ hp.symm),
              s.cast (congrArg Nat.succ hq.symm)))) ξ η / (e.extractedPatch S).denom ξ η -
            Bezier.patch (Bezier.diffCtrlFst (fun (r : Fin (p + 2)) (s : Fin (q + 2)) ↦
              e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm))
                (s.cast (congrArg Nat.succ hq.symm)))) ξ η /
              ((e.extractedPatch S).denom ξ η) ^ 2 * e.extractedLocalBasis a ξ η)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (S.weight (e.activeIdx a) *
          (Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (p + 2)) (s : Fin (q + 2)) ↦
            e.extraction a (r.cast (congrArg Nat.succ hp.symm),
              s.cast (congrArg Nat.succ hq.symm)))) ξ η / (e.extractedPatch S).denom ξ η -
            Bezier.patch (Bezier.diffCtrlSnd (fun (r : Fin (p + 2)) (s : Fin (q + 2)) ↦
              e.extractedWeight S (r.cast (congrArg Nat.succ hp.symm))
                (s.cast (congrArg Nat.succ hq.symm)))) ξ η /
              ((e.extractedPatch S).denom ξ η) ^ 2 * e.extractedLocalBasis a ξ η)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (ξ, η) := by
  have hfn : Function.uncurry (e.extractedLocalBasis a) = Function.uncurry (Bezier.patch
      (fun (r : Fin (p + 2)) (s : Fin (q + 2)) ↦ e.extraction a
        (r.cast (congrArg Nat.succ hp.symm), s.cast (congrArg Nat.succ hq.symm)))) := by
    ext z; rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      TSplineElement.extractedLocalBasis_eq_patch]; exact TSplineElement.patch_castBoth hp hq _ _ _
  have hfd : Function.uncurry (e.extractedPatch S).denom = Function.uncurry (Bezier.patch
      (fun (r : Fin (p + 2)) (s : Fin (q + 2)) ↦ e.extractedWeight S
        (r.cast (congrArg Nat.succ hp.symm)) (s.cast (congrArg Nat.succ hq.symm)))) := by
    ext z; rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      RationalBezierPatch.denom_apply, TSplineElement.extractedPatch_weight]
    exact TSplineElement.patch_castBoth hp hq _ _ _
  have hnum := ((hfn ▸ Bezier.hasFDerivAt_patch _ ξ η)).const_mul (S.weight (e.activeIdx a))
  have hinv := (hasFDerivAt_inv hW).comp (ξ, η) (hfd ▸ Bezier.hasFDerivAt_patch _ ξ η)
  have hdiv := (hnum.fun_mul hinv).hasFDerivWithinAt
    (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  refine (hdiv.congr
    (f₁ := fun z : ℝ × ℝ ↦ S.rationalBasis (e.paramMap z.1 z.2) (e.activeIdx a))
    (fun z hz ↦ by
      have hz' := Set.mem_prod.mp hz
      dsimp only
      rw [rationalBasis_active_eq_extractedLocalBasis S e he a hz'.1 hz'.2, div_eq_mul_inv]; rfl)
    (by
      rw [rationalBasis_active_eq_extractedLocalBasis S e he a hξ hη, div_eq_mul_inv]
      rfl)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Function.uncurry_apply_pair]
  field_simp [hW]; ring

end RationalTSpline

/-! ### 3. Concrete Watertight 3-Element T-Junction Rational T-Spline Surface -/

private lemma bernstein_one_zero (t : ℝ) : (bernsteinPolynomial ℝ 1 0).eval t = 1 - t := by
  rw [bernsteinPolynomial]; simp

private lemma bernstein_one_one (t : ℝ) : (bernsteinPolynomial ℝ 1 1).eval t = t := by
  rw [bernsteinPolynomial]; simp

private lemma clampedBasis_k1_vals {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    BSpline.clampedBasis (BSpline.clampedUniformKnot 1 1 0 1) 1 1 0 x = 1 - x ∧
      BSpline.clampedBasis (BSpline.clampedUniformKnot 1 1 0 1) 1 1 1 x = x := by
  have hk0 := BSpline.clampedUniformKnot_of_le 1 1 0 1 (j := 0) (by decide)
  have hk1 := BSpline.clampedUniformKnot_of_le 1 1 0 1 (j := 1) (by decide)
  have hk2 : BSpline.clampedUniformKnot 1 1 0 1 2 = 1 :=
    BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hk3 : BSpline.clampedUniformKnot 1 1 0 1 3 = 1 :=
    BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hlt : BSpline.clampedUniformKnot 1 1 0 1 1 < BSpline.clampedUniformKnot 1 1 0 1 2 := by
    rw [hk1, hk2]; norm_num
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have h0 := BSpline.clampedBasis_right hlt 0; have h1 := BSpline.clampedBasis_right hlt 1
    rw [hk2] at h0 h1; rw [h0, h1]; norm_num
  · have hb0 : BSpline.basis (BSpline.clampedUniformKnot 1 1 0 1) 0 1 x = 1 := by
      rw [BSpline.basis_zero_apply, hk1, hk2]
      split_ifs with h <;> first | rfl | exact absurd ⟨hx.1, hx_lt⟩ h
    rw [BSpline.clampedBasis_eq_basis_of_lt _ 1 1 0 (by rw [hk2]; exact hx_lt),
      BSpline.clampedBasis_eq_basis_of_lt _ 1 1 1 (by rw [hk2]; exact hx_lt),
      BSpline.basis_succ_apply, BSpline.basis_succ_apply, hk0, hk1, hk2, hk3, hb0]; norm_num

private lemma clampedUniformKnot_k2_vals :
    BSpline.clampedUniformKnot 2 1 0 1 0 = 0 ∧ BSpline.clampedUniformKnot 2 1 0 1 1 = 0 ∧
      BSpline.clampedUniformKnot 2 1 0 1 2 = 1 / 2 ∧
      BSpline.clampedUniformKnot 2 1 0 1 3 = 1 ∧ BSpline.clampedUniformKnot 2 1 0 1 4 = 1 :=
  ⟨BSpline.clampedUniformKnot_of_le 2 1 0 1 (by decide),
    BSpline.clampedUniformKnot_of_le 2 1 0 1 (by decide),
    by rw [BSpline.clampedUniformKnot_def]; norm_num,
    BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide),
    BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide)⟩

private lemma clampedBasis_k2_left {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2 0 x = 1 - 2 * x ∧
      BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2 1 x = 2 * x ∧
      BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2 2 x = 0 := by
  obtain ⟨hk0, hk1, hk2, hk3, hk4⟩ := clampedUniformKnot_k2_vals
  have hx_lt1 : x < BSpline.clampedUniformKnot 2 1 0 1 3 := by rw [hk3]; linarith [hx.2]
  rw [BSpline.clampedBasis_eq_basis_of_lt _ 1 2 0 hx_lt1,
    BSpline.clampedBasis_eq_basis_of_lt _ 1 2 1 hx_lt1,
    BSpline.clampedBasis_eq_basis_of_lt _ 1 2 2 hx_lt1]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt_half
  · have hb1 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 1 (1 / 2) = 0 := by
      rw [BSpline.basis_zero_apply, hk1, hk2]; norm_num
    have hb2 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 2 (1 / 2) = 1 := by
      rw [BSpline.basis_zero_apply, hk2, hk3]; norm_num
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, BSpline.basis_succ_apply,
      hk0, hk1, hk2, hk3, hk4, hb1, hb2]; norm_num
  · have hb1 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 1 x = 1 := by
      rw [BSpline.basis_zero_apply, hk1, hk2]
      split_ifs with h <;> first | rfl | exact absurd ⟨hx.1, hx_lt_half⟩ h
    have hb2 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 2 x = 0 := by
      rw [BSpline.basis_zero_apply, hk2, hk3]
      split_ifs with h <;> first | rfl | exact absurd h.1 (not_le_of_gt hx_lt_half)
    rw [BSpline.basis_succ_apply, BSpline.basis_succ_apply, BSpline.basis_succ_apply,
      hk0, hk1, hk2, hk3, hk4, hb1, hb2]; norm_num; exact ⟨by ring, by ring⟩

private lemma clampedBasis_k2_right {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2 0 x = 0 ∧
      BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2 1 x = 2 - 2 * x ∧
      BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2 2 x = 2 * x - 1 := by
  obtain ⟨hk0, hk1, hk2, hk3, hk4⟩ := clampedUniformKnot_k2_vals
  have hlt : BSpline.clampedUniformKnot 2 1 0 1 1 < BSpline.clampedUniformKnot 2 1 0 1 3 := by
    rw [hk1, hk3]; norm_num
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have h0 := BSpline.clampedBasis_right hlt 0; have h1 := BSpline.clampedBasis_right hlt 1
    have h2 := BSpline.clampedBasis_right hlt 2; rw [hk3] at h0 h1 h2; rw [h0, h1, h2]; norm_num
  · have hx_lt3 : x < BSpline.clampedUniformKnot 2 1 0 1 3 := by rw [hk3]; exact hx_lt
    have hb0 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 0 x = 0 := by
      rw [BSpline.basis_zero_apply, hk0, hk1]
      split_ifs with h <;> first | rfl | exact absurd h.2 (not_lt_of_ge (by linarith [hx.1]))
    have hb1 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 1 x = 0 := by
      rw [BSpline.basis_zero_apply, hk1, hk2]
      split_ifs with h <;> first | rfl | exact absurd h.2 (not_lt_of_ge hx.1)
    have hb2 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 2 x = 1 := by
      rw [BSpline.basis_zero_apply, hk2, hk3]
      split_ifs with h <;> first | rfl | exact absurd ⟨hx.1, hx_lt⟩ h
    rw [BSpline.clampedBasis_eq_basis_of_lt _ 1 2 0 hx_lt3,
      BSpline.clampedBasis_eq_basis_of_lt _ 1 2 1 hx_lt3,
      BSpline.clampedBasis_eq_basis_of_lt _ 1 2 2 hx_lt3,
      BSpline.basis_succ_apply, BSpline.basis_succ_apply, BSpline.basis_succ_apply,
      hk0, hk1, hk2, hk3, hk4, hb0, hb1, hb2]; norm_num; exact ⟨by ring, by ring⟩

/-- Global non-planar 3-element rational T-spline surface on $[0, 1]^2$ into
`EuclideanSpace ℝ (Fin 3)` with a genuine T-junction at $(1/2, 1/2)$, 7 clamped bilinear B-spline
blending functions, and non-constant weights (`w 5 = 2`, others `1`). -/
noncomputable def tJunctionSurface : RationalTSpline 3 where
  numBasis := 7
  ctrl := ![!₂[0, 0, 0], !₂[0, 1, 0], !₂[1 / 2, 0, 0], !₂[1 / 2, 1, 1],
    !₂[1, 0, 0], !₂[1, 1 / 2, 1], !₂[1, 1, 0]]
  weight := ![1, 1, 1, 1, 1, 2, 1]
  weight_pos i := by fin_cases i <;> norm_num
  blending i x :=
    let uBasis := BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2
    let vCoarse := BSpline.clampedBasis (BSpline.clampedUniformKnot 1 1 0 1) 1 1
    let vFine := BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2
    match i.val with
    | 0 => uBasis 0 (x 0) * vCoarse 0 (x 1)
    | 1 => uBasis 0 (x 0) * vCoarse 1 (x 1)
    | 2 => uBasis 1 (x 0) * vCoarse 0 (x 1)
    | 3 => uBasis 1 (x 0) * vCoarse 1 (x 1)
    | 4 => uBasis 2 (x 0) * vFine 0 (x 1)
    | 5 => uBasis 2 (x 0) * vFine 1 (x 1)
    | _ => uBasis 2 (x 0) * vFine 2 (x 1)
  domain := { x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 }

/-- Element $e_0 = [0, 1/2] \times [0, 1]$ of `tJunctionSurface`. -/
noncomputable def tJunctionElem₀ : TSplineElement 7 3 where
  degU := 1; degV := 1; paramMap ξ η := !₂[ξ / 2, η]; localCount := 4; activeIdx := ![0, 1, 2, 3]
  extraction := Matrix.of fun a rs ↦ match a.val, rs.1.val, rs.2.val with
    | 0, 0, 0 => 1 | 1, 0, 1 => 1 | 2, 1, 0 => 1 | 3, 1, 1 => 1 | _, _, _ => 0

/-- Element $e_1 = [1/2, 1] \times [0, 1/2]$ of `tJunctionSurface` with $1/2$ knot-insertion
weights along the T-junction edge. -/
noncomputable def tJunctionElem₁ : TSplineElement 7 3 where
  degU := 1; degV := 1; paramMap ξ η := !₂[(1 + ξ) / 2, η / 2]
  localCount := 4; activeIdx := ![2, 3, 4, 5]
  extraction := Matrix.of fun a rs ↦ match a.val, rs.1.val, rs.2.val with
    | 0, 0, 0 => 1 | 0, 0, 1 => 1 / 2 | 1, 0, 1 => 1 / 2
    | 2, 1, 0 => 1 | 3, 1, 1 => 1 | _, _, _ => 0

/-- Element $e_2 = [1/2, 1] \times [1/2, 1]$ of `tJunctionSurface` with $1/2$ knot-insertion
weights along the T-junction edge. -/
noncomputable def tJunctionElem₂ : TSplineElement 7 3 where
  degU := 1; degV := 1; paramMap ξ η := !₂[(1 + ξ) / 2, (1 + η) / 2]
  localCount := 4; activeIdx := ![2, 3, 5, 6]
  extraction := Matrix.of fun a rs ↦ match a.val, rs.1.val, rs.2.val with
    | 0, 0, 0 => 1 / 2 | 1, 0, 0 => 1 / 2 | 1, 0, 1 => 1
    | 2, 1, 0 => 1 | 3, 1, 1 => 1 | _, _, _ => 0

private def tJIdx (k : Fin 7) : Fin tJunctionSurface.numBasis := ⟨k.val, k.isLt⟩

private lemma fin7_ne_of_notMem_range {f : Fin 4 → Fin 7} {i : Fin 7} (hi : i ∉ Set.range f) :
    i ≠ f 0 ∧ i ≠ f 1 ∧ i ≠ f 2 ∧ i ≠ f 3 :=
  ⟨fun h ↦ hi ⟨0, h.symm⟩, fun h ↦ hi ⟨1, h.symm⟩, fun h ↦ hi ⟨2, h.symm⟩, fun h ↦ hi ⟨3, h.symm⟩⟩

private lemma tJunction_blending_eval (x : EuclideanSpace ℝ (Fin 2)) :
    let uB := BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2
    let vC := BSpline.clampedBasis (BSpline.clampedUniformKnot 1 1 0 1) 1 1
    let vF := BSpline.clampedBasis (BSpline.clampedUniformKnot 2 1 0 1) 1 2
    tJunctionSurface.blending (tJIdx 0) x = uB 0 (x 0) * vC 0 (x 1) ∧
    tJunctionSurface.blending (tJIdx 1) x = uB 0 (x 0) * vC 1 (x 1) ∧
    tJunctionSurface.blending (tJIdx 2) x = uB 1 (x 0) * vC 0 (x 1) ∧
    tJunctionSurface.blending (tJIdx 3) x = uB 1 (x 0) * vC 1 (x 1) ∧
    tJunctionSurface.blending (tJIdx 4) x = uB 2 (x 0) * vF 0 (x 1) ∧
    tJunctionSurface.blending (tJIdx 5) x = uB 2 (x 0) * vF 1 (x 1) ∧
    tJunctionSurface.blending (tJIdx 6) x = uB 2 (x 0) * vF 2 (x 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma isExtractedFrom_bilinear_four (e : TSplineElement 7 3)
    (hdegU : e.degU = 1) (hdegV : e.degV = 1)
    (hdom : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      e.paramMap ξ η ∈ tJunctionSurface.domain)
    (hinj : Function.Injective e.activeIdx)
    (hzero : ∀ i : Fin 7, i ∉ Set.range e.activeIdx →
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        tJunctionSurface.blending i (e.paramMap ξ η) = 0)
    (hact : ∀ (a : Fin e.localCount) (ξ : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 →
        tJunctionSurface.blending (e.activeIdx a) (e.paramMap ξ η) =
          e.extraction a (⟨0, by omega⟩, ⟨0, by omega⟩) * ((1 - ξ) * (1 - η)) +
            e.extraction a (⟨0, by omega⟩, ⟨1, by omega⟩) * ((1 - ξ) * η) +
            e.extraction a (⟨1, by omega⟩, ⟨0, by omega⟩) * (ξ * (1 - η)) +
            e.extraction a (⟨1, by omega⟩, ⟨1, by omega⟩) * (ξ * η)) :
    e.IsExtractedFrom tJunctionSurface := by
  refine (TSplineElement.isExtractedFrom_iff tJunctionSurface e).mpr
    ⟨hdom, hinj, hzero, fun a ξ hξ η hη ↦ ?_⟩
  rw [hact a ξ hξ η hη]
  have h_u : ∀ g : Fin (e.degU + 1) → ℝ, ∑ r, g r = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := fun g ↦ by
    rw [← Equiv.sum_comp (finCongr (congrArg Nat.succ hdegU)).symm g, Fin.sum_univ_two]; rfl
  have h_v : ∀ g : Fin (e.degV + 1) → ℝ, ∑ s, g s = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := fun g ↦ by
    rw [← Equiv.sum_comp (finCongr (congrArg Nat.succ hdegV)).symm g, Fin.sum_univ_two]; rfl
  symm; rw [h_u]; simp only [h_v, hdegU, hdegV, bernstein_one_zero, bernstein_one_one]; ring

/-- Exact Bézier extraction theorem for element `tJunctionElem₀` on $[0, 1/2] \times [0, 1]$. -/
theorem isExtractedFrom_tJunctionElem₀ :
    tJunctionElem₀.IsExtractedFrom tJunctionSurface := by
  refine isExtractedFrom_bilinear_four tJunctionElem₀ rfl rfl ?_ ?_ ?_ ?_
  · intro ξ hξ η hη
    simp only [tJunctionElem₀, tJunctionSurface, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hη⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [tJunctionElem₀]
  · intro i hi ξ hξ η _
    have hu2 := (clampedBasis_k2_left (x := ξ / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).2.2
    obtain ⟨_, _, _, _, hb4, hb5, hb6⟩ := tJunction_blending_eval (tJunctionElem₀.paramMap ξ η)
    obtain ⟨h0, h1, h2, h3⟩ := fin7_ne_of_notMem_range hi
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · change tJunctionSurface.blending (tJIdx 4) _ = 0
      rw [hb4]; dsimp [tJunctionElem₀]; rw [hu2, zero_mul]
    · change tJunctionSurface.blending (tJIdx 5) _ = 0
      rw [hb5]; dsimp [tJunctionElem₀]; rw [hu2, zero_mul]
    · change tJunctionSurface.blending (tJIdx 6) _ = 0
      rw [hb6]; dsimp [tJunctionElem₀]; rw [hu2, zero_mul]
  · intro a ξ hξ η hη
    obtain ⟨hu0, hu1, _⟩ :=
      clampedBasis_k2_left (x := ξ / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    obtain ⟨hv0, hv1⟩ := clampedBasis_k1_vals hη
    obtain ⟨hb0, hb1, hb2, hb3, _⟩ := tJunction_blending_eval (tJunctionElem₀.paramMap ξ η)
    fin_cases a
    · change tJunctionSurface.blending (tJIdx 0) _ = _
      rw [hb0]; dsimp [tJunctionElem₀]; rw [hu0, hv0]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 1) _ = _
      rw [hb1]; dsimp [tJunctionElem₀]; rw [hu0, hv1]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 2) _ = _
      rw [hb2]; dsimp [tJunctionElem₀]; rw [hu1, hv0]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 3) _ = _
      rw [hb3]; dsimp [tJunctionElem₀]; rw [hu1, hv1]; (conv_rhs => simp); ring

/-- Exact Bézier extraction theorem for element `tJunctionElem₁` on $[1/2, 1] \times [0, 1/2]$. -/
theorem isExtractedFrom_tJunctionElem₁ :
    tJunctionElem₁.IsExtractedFrom tJunctionSurface := by
  refine isExtractedFrom_bilinear_four tJunctionElem₁ rfl rfl ?_ ?_ ?_ ?_
  · intro ξ hξ η hη
    simp only [tJunctionElem₁, tJunctionSurface, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ⟨by linarith [hη.1], by linarith [hη.2]⟩⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [tJunctionElem₁]
  · intro i hi ξ hξ η hη
    have hu0 :=
      (clampedBasis_k2_right (x := (1 + ξ) / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).1
    have hv2 := (clampedBasis_k2_left (x := η / 2) ⟨by linarith [hη.1], by linarith [hη.2]⟩).2.2
    obtain ⟨hb0, hb1, _, _, _, _, hb6⟩ := tJunction_blending_eval (tJunctionElem₁.paramMap ξ η)
    obtain ⟨h0, h1, h2, h3⟩ := fin7_ne_of_notMem_range hi
    fin_cases i
    · change tJunctionSurface.blending (tJIdx 0) _ = 0
      rw [hb0]; dsimp [tJunctionElem₁]; rw [hu0, zero_mul]
    · change tJunctionSurface.blending (tJIdx 1) _ = 0
      rw [hb1]; dsimp [tJunctionElem₁]; rw [hu0, zero_mul]
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · change tJunctionSurface.blending (tJIdx 6) _ = 0
      rw [hb6]; dsimp [tJunctionElem₁]; rw [hv2, mul_zero]
  · intro a ξ hξ η hη
    have hv : η / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    obtain ⟨_, hu1, hu2⟩ :=
      clampedBasis_k2_right (x := (1 + ξ) / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    obtain ⟨hvc0, hvc1⟩ := clampedBasis_k1_vals ⟨hv.1, by linarith [hv.2]⟩
    obtain ⟨hvf0, hvf1, _⟩ := clampedBasis_k2_left hv
    obtain ⟨_, _, hb2, hb3, hb4, hb5, _⟩ := tJunction_blending_eval (tJunctionElem₁.paramMap ξ η)
    fin_cases a
    · change tJunctionSurface.blending (tJIdx 2) _ = _
      rw [hb2]; dsimp [tJunctionElem₁]; rw [hu1, hvc0]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 3) _ = _
      rw [hb3]; dsimp [tJunctionElem₁]; rw [hu1, hvc1]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 4) _ = _
      rw [hb4]; dsimp [tJunctionElem₁]; rw [hu2, hvf0]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 5) _ = _
      rw [hb5]; dsimp [tJunctionElem₁]; rw [hu2, hvf1]; (conv_rhs => simp); ring

/-- Exact Bézier extraction theorem for element `tJunctionElem₂` on $[1/2, 1] \times [1/2, 1]$. -/
theorem isExtractedFrom_tJunctionElem₂ :
    tJunctionElem₂.IsExtractedFrom tJunctionSurface := by
  refine isExtractedFrom_bilinear_four tJunctionElem₂ rfl rfl ?_ ?_ ?_ ?_
  · intro ξ hξ η hη
    simp only [tJunctionElem₂, tJunctionSurface, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ⟨by linarith [hη.1], by linarith [hη.2]⟩⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [tJunctionElem₂]
  · intro i hi ξ hξ η hη
    have hu0 :=
      (clampedBasis_k2_right (x := (1 + ξ) / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).1
    have hv0 :=
      (clampedBasis_k2_right (x := (1 + η) / 2) ⟨by linarith [hη.1], by linarith [hη.2]⟩).1
    obtain ⟨hb0, hb1, _, _, hb4, _, _⟩ := tJunction_blending_eval (tJunctionElem₂.paramMap ξ η)
    obtain ⟨h0, h1, h2, h3⟩ := fin7_ne_of_notMem_range hi
    fin_cases i
    · change tJunctionSurface.blending (tJIdx 0) _ = 0
      rw [hb0]; dsimp [tJunctionElem₂]; rw [hu0, zero_mul]
    · change tJunctionSurface.blending (tJIdx 1) _ = 0
      rw [hb1]; dsimp [tJunctionElem₂]; rw [hu0, zero_mul]
    · exact absurd rfl h0
    · exact absurd rfl h1
    · change tJunctionSurface.blending (tJIdx 4) _ = 0
      rw [hb4]; dsimp [tJunctionElem₂]; rw [hv0, mul_zero]
    · exact absurd rfl h2
    · exact absurd rfl h3
  · intro a ξ hξ η hη
    have hv : (1 + η) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    obtain ⟨_, hu1, hu2⟩ :=
      clampedBasis_k2_right (x := (1 + ξ) / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    obtain ⟨hvc0, hvc1⟩ := clampedBasis_k1_vals ⟨by linarith [hv.1], hv.2⟩
    obtain ⟨_, hvf1, hvf2⟩ := clampedBasis_k2_right hv
    obtain ⟨_, _, hb2, hb3, _, hb5, hb6⟩ := tJunction_blending_eval (tJunctionElem₂.paramMap ξ η)
    fin_cases a
    · change tJunctionSurface.blending (tJIdx 2) _ = _
      rw [hb2]; dsimp [tJunctionElem₂]; rw [hu1, hvc0]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 3) _ = _
      rw [hb3]; dsimp [tJunctionElem₂]; rw [hu1, hvc1]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 5) _ = _
      rw [hb5]; dsimp [tJunctionElem₂]; rw [hu2, hvf1]; (conv_rhs => simp); ring
    · change tJunctionSurface.blending (tJIdx 6) _ = _
      rw [hb6]; dsimp [tJunctionElem₂]; rw [hu2, hvf2]; (conv_rhs => simp); ring

private lemma tJunction_elem_denom_pos (e : TSplineElement 7 3) (hlc : e.localCount = 4)
    (hw : ∀ r s, 0 < ∑ a : Fin 4, tJunctionSurface.weight (e.activeIdx (a.cast hlc.symm)) *
      e.extraction (a.cast hlc.symm) (r, s))
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    0 < (e.extractedPatch tJunctionSurface).denom ξ η := by
  refine RationalTSpline.denom_extractedPatch_pos_of_weight_pos tJunctionSurface e
    (fun r s ↦ ?_) hξ hη
  have hwt := TSplineElement.extractedWeight_apply tJunctionSurface e r s
  rw [hwt, ← Equiv.sum_comp (finCongr hlc).symm]
  exact hw r s

/-- Strict positivity of the extracted Bernstein denominators on all three elements of
`tJunctionSurface` over $[0, 1]^2$. -/
theorem tJunction_denom_pos {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    0 < (tJunctionElem₀.extractedPatch tJunctionSurface).denom ξ η ∧
      0 < (tJunctionElem₁.extractedPatch tJunctionSurface).denom ξ η ∧
      0 < (tJunctionElem₂.extractedPatch tJunctionSurface).denom ξ η := by
  refine ⟨tJunction_elem_denom_pos tJunctionElem₀ rfl (fun r s ↦ ?_) hξ hη,
    tJunction_elem_denom_pos tJunctionElem₁ rfl (fun r s ↦ ?_) hξ hη,
    tJunction_elem_denom_pos tJunctionElem₂ rfl (fun r s ↦ ?_) hξ hη⟩ <;>
  · fin_cases r <;> fin_cases s <;>
      (dsimp [tJunctionSurface, tJunctionElem₀, tJunctionElem₁, tJunctionElem₂];
        rw [Fin.sum_univ_four]; norm_num)

/-- Watertightness across the T-junction interface $u = 1/2$: the right edge $\xi = 1$ of
`tJunctionElem₀` agrees pointwise with the left edge $\xi = 0$ of `tJunctionElem₁` under
$\eta \mapsto 2\eta$ on $[0, 1/2]$ and with `tJunctionElem₂` under $\eta \mapsto 2\eta - 1$ on
$[1/2, 1]$. -/
theorem tJunction_watertight_edge :
    (∀ η ∈ Set.Icc (0 : ℝ) (1 / 2),
      (tJunctionElem₀.extractedPatch tJunctionSurface).eval 1 η =
        (tJunctionElem₁.extractedPatch tJunctionSurface).eval 0 (2 * η)) ∧
    (∀ η ∈ Set.Icc (1 / 2 : ℝ) 1,
      (tJunctionElem₀.extractedPatch tJunctionSurface).eval 1 η =
        (tJunctionElem₂.extractedPatch tJunctionSurface).eval 0 (2 * η - 1)) := by
  refine ⟨fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · rw [← RationalTSpline.eval_paramMap_eq_extractedPatch tJunctionSurface tJunctionElem₀
        isExtractedFrom_tJunctionElem₀ (by norm_num) ⟨hη.1, by linarith [hη.2]⟩,
      ← RationalTSpline.eval_paramMap_eq_extractedPatch tJunctionSurface tJunctionElem₁
        isExtractedFrom_tJunctionElem₁ (by norm_num) ⟨by linarith [hη.1], by linarith [hη.2]⟩,
      show tJunctionElem₀.paramMap 1 η = tJunctionElem₁.paramMap 0 (2 * η) by
        ext i; fin_cases i <;> simp [tJunctionElem₀, tJunctionElem₁]]
  · rw [← RationalTSpline.eval_paramMap_eq_extractedPatch tJunctionSurface tJunctionElem₀
        isExtractedFrom_tJunctionElem₀ (by norm_num) ⟨by linarith [hη.1], hη.2⟩,
      ← RationalTSpline.eval_paramMap_eq_extractedPatch tJunctionSurface tJunctionElem₂
        isExtractedFrom_tJunctionElem₂ (by norm_num) ⟨by linarith [hη.1], by linarith [hη.2]⟩,
      show tJunctionElem₀.paramMap 1 η = tJunctionElem₂.paramMap 0 (2 * η - 1) by
        ext i; fin_cases i <;> simp [tJunctionElem₀, tJunctionElem₂]]

private lemma tJunction_eval_elem₀ {ξ η : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    tJunctionSurface.eval (tJunctionElem₀.paramMap ξ η) = !₂[ξ / 2, η, ξ * η] := by
  have hw := TSplineElement.extractedPatch_weight tJunctionSurface tJunctionElem₀
  have hc := TSplineElement.extractedPatch_homogCtrl tJunctionSurface tJunctionElem₀
  have hwt := fun r s ↦ TSplineElement.extractedWeight_apply tJunctionSurface tJunctionElem₀ r s
  have hctrl := fun r s ↦
    TSplineElement.extractedHomogCtrl_apply tJunctionSurface tJunctionElem₀ r s
  rw [RationalTSpline.eval_paramMap_eq_extractedPatch tJunctionSurface tJunctionElem₀
    isExtractedFrom_tJunctionElem₀ hξ hη, RationalBezierPatch.eval_apply,
    RationalBezierPatch.denom_apply, RationalBezierPatch.num_apply, Bezier.patch_apply,
    Bezier.patch_apply, hw, hc]
  have hden : (∑ r : Fin (tJunctionElem₀.degU + 1), ∑ s : Fin (tJunctionElem₀.degV + 1),
      ((bernsteinPolynomial ℝ tJunctionElem₀.degU r.val).eval ξ *
        (bernsteinPolynomial ℝ tJunctionElem₀.degV s.val).eval η) •
        tJunctionElem₀.extractedWeight tJunctionSurface r s) = 1 := by
    simp_rw [hwt]; change (∑ r : Fin 2, ∑ s : Fin 2, ((bernsteinPolynomial ℝ 1 r.val).eval ξ *
      (bernsteinPolynomial ℝ 1 s.val).eval η) • ∑ a : Fin 4, tJunctionSurface.weight
        (tJunctionElem₀.activeIdx a) * tJunctionElem₀.extraction a (r, s)) = 1
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      bernstein_one_zero, bernstein_one_one, smul_eq_mul]
    dsimp [tJunctionElem₀, tJunctionSurface]; (conv_lhs => simp); ring
  rw [hden, inv_one, one_smul]; simp_rw [hctrl]
  change (∑ r : Fin 2, ∑ s : Fin 2, ((bernsteinPolynomial ℝ 1 r.val).eval ξ *
    (bernsteinPolynomial ℝ 1 s.val).eval η) • ∑ a : Fin 4,
      (tJunctionSurface.weight (tJunctionElem₀.activeIdx a) * tJunctionElem₀.extraction a (r, s)) •
        tJunctionSurface.ctrl (tJunctionElem₀.activeIdx a)) = !₂[ξ / 2, η, ξ * η]
  ext i; fin_cases i <;>
    (simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      bernstein_one_zero, bernstein_one_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
      dsimp [tJunctionElem₀, tJunctionSurface]; conv_lhs => simp); all_goals ring

/-- Non-planarity of `tJunctionSurface` in $\mathbb{R}^3$: no affine hyperplane contains the
image of `tJunctionSurface` over $[0, 1]^2$. -/
theorem tJunction_nonplanar :
    ¬ ∃ (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ), n ≠ 0 ∧
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        inner ℝ (tJunctionSurface.eval !₂[ξ, η]) n = c := by
  rintro ⟨n, c, hn, hplane⟩
  have eval_pt (ξ η : ℝ) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
      inner ℝ (!₂[ξ / 2, η, ξ * η] : EuclideanSpace ℝ (Fin 3)) n = c := by
    rw [← tJunction_eval_elem₀ hξ hη]
    exact hplane (ξ / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ η hη
  have he00 := eval_pt 0 0 (by norm_num) (by norm_num)
  have he01 := eval_pt 0 1 (by norm_num) (by norm_num)
  have he10 := eval_pt 1 0 (by norm_num) (by norm_num)
  have he11 := eval_pt 1 1 (by norm_num) (by norm_num)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    at he00 he01 he10 he11
  norm_num at he00 he01 he10 he11; apply hn; ext i; fin_cases i <;> simp <;> linarith

end Papers.arxiv_2608_09838

end
