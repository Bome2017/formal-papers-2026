module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.FourthMoment

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Higher-Order Coefficient Operator Maps, Quadrilinear Extremizer, and Fourth-Moment Defect

This module formalizes the higher-order Hilbertian Kahane--Salem--Zygmund fourth-moment estimate
and extremal characterization by keeping the first $q = k - 2$ vector arguments separate and
integrating the Gram defect over a product of unit Euclidean spheres, together with an explicit
unimodular quadrilinear extremizer on $\ell_2^2 \times \ell_2^2 \times \ell_2^4 \times \ell_2^4$,
all proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2608_08246.higherFormOfSlices`,
  `Papers.arxiv_2608_08246.higherSliceMatrix_higherFormOfSlices`,
  `Papers.arxiv_2608_08246.higherFormOfSlices_higherSliceMatrix`,
  `Papers.arxiv_2608_08246.isUnimodularForm_iff_forall_isSignMatrix_higherSliceMatrix`,
  `Papers.arxiv_2608_08246.isSignMatrix_higherSliceMatrix`,
  `Papers.arxiv_2608_08246.isUnimodularForm_higherFormOfSlices`: construction and sign-slice
  characterization of $(q + 2)$-linear forms via their $m \times n$ slice matrices $T_\alpha$.
* `Papers.arxiv_2608_08246.higherForm_apply_eq_inner_higherCoeffMap`,
  `Papers.arxiv_2608_08246.matrixOpNorm_higherCoeffMap_le`,
  `Papers.arxiv_2608_08246.higher_norm_eq_sSup_sphereProd`,
  `Papers.arxiv_2608_08246.continuous_higherCoeffMap`: inner-product expansion, operator-norm
  bound, product-sphere supremum norm formula, and continuity of $\Phi_A$.
* `Papers.arxiv_2608_08246.quadrilinearExtremizer`,
  `Papers.arxiv_2608_08246.quadrilinearExtremizer_higherArgs`,
  `Papers.arxiv_2608_08246.isUnimodularForm_quadrilinearExtremizer`,
  `Papers.arxiv_2608_08246.higherCoeffMap_quadrilinearExtremizer_gram`,
  `Papers.arxiv_2608_08246.norm_quadrilinearExtremizer`,
  `Papers.arxiv_2608_08246.higherDefect_quadrilinearExtremizer`: explicit coordinate unimodular
  quadrilinear form $Q$ on $\ell_2^2 \times \ell_2^2 \times \ell_2^4 \times \ell_2^4$ attaining
  $\|Q\| = 2 = \sqrt{4}$ and $\delta_4(Q) = 0$.
* `Papers.arxiv_2608_08246.higherDefect_nonneg`,
  `Papers.arxiv_2608_08246.higher_fourth_moment_defect_le`,
  `Papers.arxiv_2608_08246.higher_norm_div_sqrt_ge_fourth_root`,
  `Papers.arxiv_2608_08246.higherDefect_eq_zero_iff_gram`,
  `Papers.arxiv_2608_08246.higher_norm_eq_sqrt_iff_gram`: nonnegativity of $\delta_k(A)$,
  product-sphere fourth-moment Gram defect inequality, normalized fourth-root lower bound, and
  equality characterizations.
* `Papers.arxiv_2608_08246.higherDefect_le_of_norm_le`,
  `Papers.arxiv_2608_08246.higher_gram_iff_orthogonal_multiplication`,
  `Papers.arxiv_2608_08246.higherCoeffMap_scaled_mem_orthogonalGroup`,
  `Papers.arxiv_2608_08246.one_le_kszKMulti`,
  `Papers.arxiv_2608_08246.main_theorem_B`: quantitative $L^2$ Gram defect bound for
  near-extremizers, scaled multilinear orthogonal-multiplication equivalence, square-case
  orthogonality of normalized $\Phi_A(x)$, and the complete higher-order main theorem.

## Source correspondence

* Section 1: higher-order Hilbertian Kahane--Salem--Zygmund estimate and extremal
  characterizations via $\delta_k(A)$ and scaled multilinear orthogonal multiplications.
* Section 6: explicit unimodular quadrilinear extremizer on
  $\ell_2^2 \times \ell_2^2 \times \ell_2^4 \times \ell_2^4$, higher-order coefficient operator map
  $\Phi_A$ and product-sphere norm representation, higher-order fourth-moment defect inequality and
  equality condition (proved for arbitrary positive dimensions $m, n > 0$ without requiring
  $m \le n$), square-matrix orthogonality of normalized $\Phi_A(x)$, and quantitative $L^2$ defect
  bound.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2608_08246

/-! ### 1. Higher-order slice representation, inner product, and product-sphere norm -/

section HigherSliceRepresentation

private theorem fin_castAdd_two {q : ℕ} (ν : Fin q) :
    Fin.castAdd 2 ν = ν.castSucc.castSucc := by
  ext; rfl

private theorem fin_add_two_cases {q : ℕ} (l : Fin (q + 2)) :
    (∃ ν : Fin q, l = Fin.castAdd 2 ν) ∨
      l = Fin.castSucc (Fin.last q) ∨ l = Fin.last (q + 1) := by
  refine Fin.lastCases (Or.inr (Or.inr rfl)) (fun l₁ ↦ Fin.lastCases (Or.inr (Or.inl rfl))
    (fun ν ↦ Or.inl ⟨ν, (fin_castAdd_two ν).symm⟩) l₁) l

private theorem cast_cast_self {α β : Type} (h₁ : α = β) (h₂ : β = α) (a : α) :
    _root_.cast h₂ (_root_.cast h₁ a) = a := by
  subst h₁; rw [Subsingleton.elim h₂ rfl]; rfl

private theorem norm_cast_euclideanSpace {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (hty : EuclideanSpace ℝ (Fin d₁) = EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) :
    ‖_root_.cast hty x‖ = ‖x‖ := by
  subst h; rw [Subsingleton.elim hty rfl]; rfl

private theorem ofLp_cast_euclideanSpace {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (hty : EuclideanSpace ℝ (Fin d₁) = EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₂) :
    (_root_.cast hty x).ofLp i = x.ofLp (Fin.cast h.symm i) := by
  subst h; rw [Subsingleton.elim hty rfl]; rfl

private theorem cast_euclideanSpace_single {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (hty : EuclideanSpace ℝ (Fin d₁) = EuclideanSpace ℝ (Fin d₂))
    (i : Fin d₁) (c : ℝ) :
    _root_.cast hty (EuclideanSpace.single i c) = EuclideanSpace.single (Fin.cast h i) c := by
  subst h; rw [Subsingleton.elim hty rfl]; rfl

private def higherIdx {q m n : ℕ} {r : Fin q → ℕ}
    (α : ∀ ν : Fin q, Fin (r ν)) (j : Fin m) (s : Fin n) :
    ∀ l : Fin (q + 2), Fin (higherDims r m n l) :=
  Fin.lastCases (Fin.cast (higherDims_last r m n).symm s)
    (Fin.lastCases (Fin.cast (higherDims_penultimate r m n).symm j)
      (fun ν ↦ Fin.cast (by rw [← fin_castAdd_two, higherDims_castAdd_two]) (α ν)))

private theorem higherIdx_castAdd_two {q m n : ℕ} {r : Fin q → ℕ}
    (α : ∀ ν : Fin q, Fin (r ν)) (j : Fin m) (s : Fin n) (ν : Fin q) :
    Fin.cast (higherDims_castAdd_two r m n ν) (higherIdx α j s (Fin.castAdd 2 ν)) = α ν := by
  apply Fin.ext
  have hval : (higherIdx α j s (Fin.castAdd 2 ν)).val =
      (higherIdx α j s ν.castSucc.castSucc).val :=
    congrArg (fun l ↦ (higherIdx α j s l).val) (fin_castAdd_two ν)
  simpa [higherIdx] using hval

private theorem higherIdx_penultimate {q m n : ℕ} {r : Fin q → ℕ}
    (α : ∀ ν : Fin q, Fin (r ν)) (j : Fin m) (s : Fin n) :
    Fin.cast (higherDims_penultimate r m n)
      (higherIdx α j s (Fin.castSucc (Fin.last q))) = j := by
  apply Fin.ext; simp [higherIdx]

private theorem higherIdx_last {q m n : ℕ} {r : Fin q → ℕ}
    (α : ∀ ν : Fin q, Fin (r ν)) (j : Fin m) (s : Fin n) :
    Fin.cast (higherDims_last r m n) (higherIdx α j s (Fin.last (q + 1))) = s := by
  apply Fin.ext; simp [higherIdx]

private theorem higherIdx_eta {q m n : ℕ} {r : Fin q → ℕ}
    (idx : ∀ l : Fin (q + 2), Fin (higherDims r m n l)) :
    higherIdx
      (fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν) (idx (Fin.castAdd 2 ν)))
      (Fin.cast (higherDims_penultimate r m n) (idx (Fin.castSucc (Fin.last q))))
      (Fin.cast (higherDims_last r m n) (idx (Fin.last (q + 1)))) = idx := by
  funext l; apply Fin.ext
  rcases fin_add_two_cases l with ⟨ν, rfl⟩ | rfl | rfl
  · have h := congrArg Fin.val (higherIdx_castAdd_two
      (fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν) (idx (Fin.castAdd 2 ν)))
      (Fin.cast (higherDims_penultimate r m n) (idx (Fin.castSucc (Fin.last q))))
      (Fin.cast (higherDims_last r m n) (idx (Fin.last (q + 1)))) ν)
    simpa using h
  · simp [higherIdx]
  · simp [higherIdx]

private theorem higherArgs_eta {q m n : ℕ} {r : Fin q → ℕ}
    (v : ∀ l : Fin (q + 2), EuclideanSpace ℝ (Fin (higherDims r m n l))) :
    higherArgs
      (fun ν ↦ _root_.cast (by rw [higherDims_castAdd_two]) (v (Fin.castAdd 2 ν)))
      (_root_.cast (by rw [higherDims_penultimate]) (v (Fin.castSucc (Fin.last q))))
      (_root_.cast (by rw [higherDims_last]) (v (Fin.last (q + 1)))) = v := by
  funext l
  rcases fin_add_two_cases l with ⟨ν, rfl⟩ | rfl | rfl
  · rw [higherArgs_castAdd_two]; exact cast_cast_self _ _ _
  · rw [higherArgs_penultimate]; exact cast_cast_self _ _ _
  · rw [higherArgs_last]; exact cast_cast_self _ _ _

private theorem forall_higherArgs {q m n : ℕ} {r : Fin q → ℕ}
    {P : (∀ l : Fin (q + 2), EuclideanSpace ℝ (Fin (higherDims r m n l))) → Prop} :
    (∀ v, P v) ↔
      ∀ (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
        (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)),
        P (higherArgs x y z) :=
  ⟨fun h x y z ↦ h (higherArgs x y z), fun h v ↦ higherArgs_eta v ▸ h _ _ _⟩

private theorem higherArgs_single_eq {q m n : ℕ} {r : Fin q → ℕ}
    (α : ∀ ν : Fin q, Fin (r ν)) (j : Fin m) (s : Fin n) :
    higherArgs (fun ν ↦ EuclideanSpace.single (α ν) (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single s (1 : ℝ)) =
      fun l : Fin (q + 2) ↦ EuclideanSpace.single (higherIdx α j s l) (1 : ℝ) := by
  funext l
  rcases fin_add_two_cases l with ⟨ν, rfl⟩ | rfl | rfl
  · rw [higherArgs_castAdd_two,
      cast_euclideanSpace_single (higherDims_castAdd_two r m n ν).symm _ (α ν) 1]
    congr 1; apply Fin.ext
    have h := congrArg Fin.val (higherIdx_castAdd_two α j s ν)
    simpa using h.symm
  · rw [higherArgs_penultimate,
      cast_euclideanSpace_single (higherDims_penultimate r m n).symm _ j 1]
    congr 1; apply Fin.ext; simp [higherIdx]
  · rw [higherArgs_last,
      cast_euclideanSpace_single (higherDims_last r m n).symm _ s 1]
    congr 1; apply Fin.ext; simp [higherIdx]

/-- Constructs a continuous $(q + 2)$-linear form on
$\ell_2^{r_1} \times \cdots \times \ell_2^{r_q} \times \ell_2^m \times \ell_2^n$ from its family
of $m \times n$ coefficient slice matrices $T_\alpha$. -/
noncomputable def higherFormOfSlices {q m n : ℕ} {r : Fin q → ℕ}
    (T : (∀ ν : Fin q, Fin (r ν)) → Matrix (Fin m) (Fin n) ℝ) :
    MultilinearForm (q + 2) (higherDims r m n) :=
  multilinearFormOfTensor fun idx ↦
    T (fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν) (idx (Fin.castAdd 2 ν)))
      (Fin.cast (higherDims_penultimate r m n) (idx (Fin.castSucc (Fin.last q))))
      (Fin.cast (higherDims_last r m n) (idx (Fin.last (q + 1))))

/-- Unfolding lemma for `higherFormOfSlices` in terms of `multilinearFormOfTensor`. -/
theorem higherFormOfSlices_def {q m n : ℕ} {r : Fin q → ℕ}
    (T : (∀ ν : Fin q, Fin (r ν)) → Matrix (Fin m) (Fin n) ℝ) :
    higherFormOfSlices T =
      multilinearFormOfTensor fun idx ↦
        T (fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν) (idx (Fin.castAdd 2 ν)))
          (Fin.cast (higherDims_penultimate r m n) (idx (Fin.castSucc (Fin.last q))))
          (Fin.cast (higherDims_last r m n) (idx (Fin.last (q + 1)))) := by
  rfl

/-- Coordinate expansion of `higherFormOfSlices T` on `higherArgs x y z`. -/
@[simp, grind =]
theorem higherFormOfSlices_higherArgs {q m n : ℕ} {r : Fin q → ℕ}
    (T : (∀ ν : Fin q, Fin (r ν)) → Matrix (Fin m) (Fin n) ℝ)
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    higherFormOfSlices T (higherArgs x y z) =
      ∑ α : ∀ ν : Fin q, Fin (r ν), ∑ j : Fin m, ∑ s : Fin n,
        T α j s * (∏ ν : Fin q, (x ν).ofLp (α ν)) * y.ofLp j * z.ofLp s := by
  rw [higherFormOfSlices_def, multilinearFormOfTensor_apply]
  let e : ((∀ ν : Fin q, Fin (r ν)) × Fin m × Fin n) ≃
      (∀ l : Fin (q + 2), Fin (higherDims r m n l)) :=
    { toFun := fun p ↦ higherIdx p.1 p.2.1 p.2.2
      invFun := fun idx ↦
        (fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν) (idx (Fin.castAdd 2 ν)),
          Fin.cast (higherDims_penultimate r m n) (idx (Fin.castSucc (Fin.last q))),
          Fin.cast (higherDims_last r m n) (idx (Fin.last (q + 1))))
      left_inv := fun ⟨α, j, s⟩ ↦ by
        simp [higherIdx_castAdd_two, higherIdx_penultimate, higherIdx_last]
      right_inv := higherIdx_eta }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have he_apply : e (α, j, s) = higherIdx α j s := rfl
  rw [he_apply]
  have hprod : (∏ l : Fin (q + 2), (higherArgs x y z l).ofLp (higherIdx α j s l)) =
      (∏ ν : Fin q, (x ν).ofLp (α ν)) * y.ofLp j * z.ofLp s := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 : (∏ ν : Fin q, (higherArgs x y z ν.castSucc.castSucc).ofLp
        (higherIdx α j s ν.castSucc.castSucc)) = ∏ ν : Fin q, (x ν).ofLp (α ν) := by
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      refine (congrArg (fun l : Fin (q + 2) ↦ (higherArgs x y z l).ofLp (higherIdx α j s l))
        (fin_castAdd_two ν).symm).trans ?_
      rw [higherArgs_castAdd_two,
        ofLp_cast_euclideanSpace (higherDims_castAdd_two r m n ν).symm]
      exact congrArg (fun i : Fin (r ν) ↦ (x ν).ofLp i)
        (by simpa using higherIdx_castAdd_two α j s ν)
    have h2 : (higherArgs x y z (Fin.castSucc (Fin.last q))).ofLp
        (higherIdx α j s (Fin.castSucc (Fin.last q))) = y.ofLp j := by
      rw [higherArgs_penultimate, ofLp_cast_euclideanSpace (higherDims_penultimate r m n).symm]
      exact congrArg (fun i : Fin m ↦ y.ofLp i) (by simpa using higherIdx_penultimate α j s)
    have h3 : (higherArgs x y z (Fin.last (q + 1))).ofLp
        (higherIdx α j s (Fin.last (q + 1))) = z.ofLp s := by
      rw [higherArgs_last, ofLp_cast_euclideanSpace (higherDims_last r m n).symm]
      exact congrArg (fun i : Fin n ↦ z.ofLp i) (by simpa using higherIdx_last α j s)
    rw [h1, h2, h3]
  have hT : T (fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν)
        (higherIdx α j s (Fin.castAdd 2 ν)))
      (Fin.cast (higherDims_penultimate r m n) (higherIdx α j s (Fin.castSucc (Fin.last q))))
      (Fin.cast (higherDims_last r m n) (higherIdx α j s (Fin.last (q + 1)))) = T α j s := by
    simp [higherIdx_castAdd_two, higherIdx_penultimate, higherIdx_last]
  rw [hT, hprod]; ring

/-- Constructing a $(q + 2)$-linear form from slices $T_\alpha$ recovers $T_\alpha$ as its
$\alpha$-slice matrix. -/
@[simp, grind =]
theorem higherSliceMatrix_higherFormOfSlices {q m n : ℕ} {r : Fin q → ℕ}
    (T : (∀ ν : Fin q, Fin (r ν)) → Matrix (Fin m) (Fin n) ℝ)
    (α : ∀ ν : Fin q, Fin (r ν)) :
    higherSliceMatrix (higherFormOfSlices T) α = T α := by
  ext j s
  rw [higherSliceMatrix_apply, higherArgs_single_eq, higherFormOfSlices_def,
    ← tensorOfMultilinearForm_apply, tensorOfMultilinearForm_multilinearFormOfTensor]
  simp [higherIdx_castAdd_two, higherIdx_penultimate, higherIdx_last]

/-- Every continuous $(q + 2)$-linear form is reconstructed from its family of coefficient slice
matrices. -/
@[simp, grind =]
theorem higherFormOfSlices_higherSliceMatrix {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) :
    higherFormOfSlices (higherSliceMatrix A) = A := by
  rw [higherFormOfSlices_def]
  have hten : (fun idx : ∀ l : Fin (q + 2), Fin (higherDims r m n l) ↦
      higherSliceMatrix A
        (fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν) (idx (Fin.castAdd 2 ν)))
        (Fin.cast (higherDims_penultimate r m n) (idx (Fin.castSucc (Fin.last q))))
        (Fin.cast (higherDims_last r m n) (idx (Fin.last (q + 1))))) =
      tensorOfMultilinearForm A := funext fun idx ↦ by
    rw [higherSliceMatrix_apply, higherArgs_single_eq, tensorOfMultilinearForm_apply]
    exact congrArg (fun f : ∀ l : Fin (q + 2), Fin (higherDims r m n l) ↦
      A (fun l ↦ EuclideanSpace.single (f l) (1 : ℝ))) (higherIdx_eta idx)
  rw [hten, multilinearFormOfTensor_tensorOfMultilinearForm]

/-- Coefficient operator map $\Phi_A$ of a $(q + 2)$-linear form constructed from slices $T_\alpha$.
-/
@[simp, grind =]
theorem higherCoeffMap_higherFormOfSlices {q m n : ℕ} {r : Fin q → ℕ}
    (T : (∀ ν : Fin q, Fin (r ν)) → Matrix (Fin m) (Fin n) ℝ)
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))) :
    higherCoeffMap (higherFormOfSlices T) x =
      ∑ α : ∀ ν : Fin q, Fin (r ν), (∏ ν : Fin q, (x ν).ofLp (α ν)) • T α := by
  simp [higherCoeffMap_def]

/-- A $(q + 2)$-linear form is unimodular if and only if every slice matrix $T_\alpha$ is a sign
matrix. -/
theorem isUnimodularForm_iff_forall_isSignMatrix_higherSliceMatrix {q m n : ℕ} {r : Fin q → ℕ}
    {A : MultilinearForm (q + 2) (higherDims r m n)} :
    IsUnimodularForm A ↔ ∀ α : ∀ ν : Fin q, Fin (r ν), IsSignMatrix (higherSliceMatrix A α) := by
  rw [isUnimodularForm_iff]; simp_rw [isSignMatrix_iff]
  constructor
  · intro hA α j s
    rw [higherSliceMatrix_apply, higherArgs_single_eq]
    exact hA (higherIdx α j s)
  · intro hT idx
    let α : ∀ ν : Fin q, Fin (r ν) :=
      fun ν ↦ Fin.cast (higherDims_castAdd_two r m n ν) (idx (Fin.castAdd 2 ν))
    let j : Fin m := Fin.cast (higherDims_penultimate r m n) (idx (Fin.castSucc (Fin.last q)))
    let s : Fin n := Fin.cast (higherDims_last r m n) (idx (Fin.last (q + 1)))
    have h := hT α j s
    rw [higherSliceMatrix_apply, higherArgs_single_eq] at h
    have heval : A (fun l ↦ EuclideanSpace.single (higherIdx α j s l) (1 : ℝ)) =
        A (fun l ↦ EuclideanSpace.single (idx l) (1 : ℝ)) :=
      congrArg (fun f : ∀ l : Fin (q + 2), Fin (higherDims r m n l) ↦
        A (fun l ↦ EuclideanSpace.single (f l) (1 : ℝ))) (higherIdx_eta idx)
    rwa [heval] at h

/-- Every coefficient slice matrix $T_\alpha$ of a unimodular $(q + 2)$-linear form is a sign
matrix. -/
theorem isSignMatrix_higherSliceMatrix {q m n : ℕ} {r : Fin q → ℕ}
    {A : MultilinearForm (q + 2) (higherDims r m n)} (hA : IsUnimodularForm A)
    (α : ∀ ν : Fin q, Fin (r ν)) :
    IsSignMatrix (higherSliceMatrix A α) :=
  isUnimodularForm_iff_forall_isSignMatrix_higherSliceMatrix.mp hA α

/-- `higherFormOfSlices T` is unimodular if and only if each matrix $T_\alpha$ is a sign
matrix. -/
@[grind =]
theorem isUnimodularForm_higherFormOfSlices {q m n : ℕ} {r : Fin q → ℕ}
    {T : (∀ ν : Fin q, Fin (r ν)) → Matrix (Fin m) (Fin n) ℝ} :
    IsUnimodularForm (higherFormOfSlices T) ↔ ∀ α, IsSignMatrix (T α) := by
  rw [isUnimodularForm_iff_forall_isSignMatrix_higherSliceMatrix]; simp

/-- Evaluation of a $(q + 2)$-linear form $A$ on $(x^{(1)}, \dots, x^{(q)}, y, z)$ equals the
Euclidean inner product $\langle \Phi_A(x^{(1)}, \dots, x^{(q)}) z, y \rangle$. -/
theorem higherForm_apply_eq_inner_higherCoeffMap {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n))
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    A (higherArgs x y z) = ⟪Matrix.toEuclideanLin (higherCoeffMap A x) z, y⟫_ℝ := by
  conv_lhs => rw [← higherFormOfSlices_higherSliceMatrix A]
  rw [higherFormOfSlices_higherArgs, PiLp.inner_apply]
  have hcoord : ∀ j : Fin m, (Matrix.toEuclideanLin (higherCoeffMap A x) z).ofLp j =
      ∑ α : ∀ ν : Fin q, Fin (r ν), ∑ s : Fin n,
        (∏ ν : Fin q, (x ν).ofLp (α ν)) * higherSliceMatrix A α j s * z.ofLp s := fun j ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      higherCoeffMap_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hrhs : (∑ j : Fin m, inner ℝ ((Matrix.toEuclideanLin (higherCoeffMap A x) z).ofLp j)
        (y.ofLp j)) =
      ∑ j : Fin m, ∑ α : ∀ ν : Fin q, Fin (r ν), ∑ s : Fin n,
        higherSliceMatrix A α j s * (∏ ν : Fin q, (x ν).ofLp (α ν)) * y.ofLp j * z.ofLp s := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hcoord j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs, Finset.sum_comm]

private theorem prod_norm_higherArgs {q m n : ℕ} {r : Fin q → ℕ}
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    (∏ l : Fin (q + 2), ‖higherArgs x y z l‖) = (∏ ν : Fin q, ‖x ν‖) * ‖y‖ * ‖z‖ := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have h1 : (∏ ν : Fin q, ‖higherArgs x y z ν.castSucc.castSucc‖) = ∏ ν : Fin q, ‖x ν‖ := by
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    have hl : ‖higherArgs x y z ν.castSucc.castSucc‖ =
        ‖higherArgs x y z (Fin.castAdd 2 ν)‖ :=
      congrArg (fun l : Fin (q + 2) ↦ ‖higherArgs x y z l‖) (fin_castAdd_two ν).symm
    rw [hl, higherArgs_castAdd_two, norm_cast_euclideanSpace (higherDims_castAdd_two r m n ν).symm]
  have h2 : ‖higherArgs x y z (Fin.castSucc (Fin.last q))‖ = ‖y‖ := by
    rw [higherArgs_penultimate, norm_cast_euclideanSpace (higherDims_penultimate r m n).symm]
  have h3 : ‖higherArgs x y z (Fin.last (q + 1))‖ = ‖z‖ := by
    rw [higherArgs_last, norm_cast_euclideanSpace (higherDims_last r m n).symm]
  rw [h1, h2, h3]

private theorem abs_higherForm_higherArgs_le {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n))
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    |A (higherArgs x y z)| ≤ ‖A‖ * (∏ ν : Fin q, ‖x ν‖) * ‖y‖ * ‖z‖ := by
  have h := A.le_opNorm (higherArgs x y z)
  rw [Real.norm_eq_abs, prod_norm_higherArgs] at h
  exact h.trans_eq (by ring)

private theorem higherCoeffMap_smul_coord {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n))
    (c : Fin q → ℝ) (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))) :
    higherCoeffMap A (fun ν ↦ c ν • x ν) = (∏ ν : Fin q, c ν) • higherCoeffMap A x := by
  rw [higherCoeffMap_def, higherCoeffMap_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_smul]

private theorem higherCoeffMap_eq_zero_of_coord_eq_zero {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n))
    {x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))} {ν₀ : Fin q} (hν₀ : x ν₀ = 0) :
    higherCoeffMap A x = 0 := by
  rw [higherCoeffMap_def]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ν₀) (by simp [hν₀]), zero_smul]

/-- Pointwise operator-norm bound $\|\Phi_A(x^{(1)}, \dots, x^{(q)})\|_{\mathrm{op}} \le
\|A\| \prod_{\nu=1}^q \|x^{(\nu)}\|_2$. -/
theorem matrixOpNorm_higherCoeffMap_le {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n))
    (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))) :
    matrixOpNorm (higherCoeffMap A x) ≤ ‖A‖ * ∏ ν : Fin q, ‖x ν‖ := by
  have hprod_nn : 0 ≤ ∏ ν : Fin q, ‖x ν‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [matrixOpNorm_le_iff (mul_nonneg (norm_nonneg A) hprod_nn)]
  intro z
  set v := Matrix.toEuclideanLin (higherCoeffMap A x) z
  by_cases hv : v = 0
  · rw [hv, norm_zero]; positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let y : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hinner : ⟪v, y⟫_ℝ = ‖v‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hv_pos.ne', one_mul]
    have hbound := abs_higherForm_higherArgs_le A x y z
    rw [hy_norm, mul_one, higherForm_apply_eq_inner_higherCoeffMap] at hbound
    exact (le_abs_self _).trans (hinner ▸ hbound)

private theorem norm_higherForm_le_of_sphereProd_bound {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : ∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1,
      matrixOpNorm (higherCoeffMap A (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν))))) ≤ C) :
    ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC (forall_higherArgs.mpr fun x y z ↦ ?_)
  rw [Real.norm_eq_abs, prod_norm_higherArgs]
  by_cases hzero : ∃ ν₀ : Fin q, x ν₀ = 0
  · rcases hzero with ⟨ν₀, hν₀⟩
    rw [higherForm_apply_eq_inner_higherCoeffMap,
      higherCoeffMap_eq_zero_of_coord_eq_zero A hν₀]
    simp only [map_zero, LinearMap.zero_apply, inner_zero_left, abs_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ ν₀) (by simp [hν₀])]; simp
  · push Not at hzero
    have hx_pos : ∀ ν : Fin q, 0 < ‖x ν‖ := fun ν ↦ norm_pos_iff.mpr (hzero ν)
    let u : ∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1 := fun ν ↦
      ⟨‖x ν‖⁻¹ • x ν, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hx_pos ν)), inv_mul_cancel₀ (hx_pos ν).ne']⟩
    have hx_eq : x = fun ν ↦ ‖x ν‖ • (u ν : EuclideanSpace ℝ (Fin (r ν))) := by
      funext ν; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (hx_pos ν).ne', one_smul]
    have hprod_nn : 0 ≤ ∏ ν : Fin q, ‖x ν‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hop : matrixOpNorm (higherCoeffMap A x) ≤ C * ∏ ν : Fin q, ‖x ν‖ := by
      conv_lhs =>
        rw [hx_eq, higherCoeffMap_smul_coord, matrixOpNorm_smul, Real.norm_eq_abs,
          abs_of_nonneg hprod_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound u) hprod_nn
    calc
      |A (higherArgs x y z)|
        = |⟪Matrix.toEuclideanLin (higherCoeffMap A x) z, y⟫_ℝ| := by
            rw [higherForm_apply_eq_inner_higherCoeffMap]
      _ ≤ ‖Matrix.toEuclideanLin (higherCoeffMap A x) z‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ (matrixOpNorm (higherCoeffMap A x) * ‖z‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_matrixOpNorm _ _) (norm_nonneg y)
      _ ≤ ((C * ∏ ν : Fin q, ‖x ν‖) * ‖z‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hop (norm_nonneg z)) (norm_nonneg y)
      _ = C * ((∏ ν : Fin q, ‖x ν‖) * ‖y‖ * ‖z‖) := by ring

/-- When all first-mode dimensions $r_\nu$ are positive, the norm of a $(q + 2)$-linear form $A$
equals the supremum of $\|\Phi_A(x^{(1)}, \dots, x^{(q)})\|_{\mathrm{op}}$ over the product of unit
spheres $S^{r_1 - 1} \times \cdots \times S^{r_q - 1}$. -/
theorem higher_norm_eq_sSup_sphereProd {q m n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν)
    (A : MultilinearForm (q + 2) (higherDims r m n)) :
    ‖A‖ = sSup ((fun x : ∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1 ↦
      matrixOpNorm (higherCoeffMap A
        (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))) '' Set.univ) := by
  let f : (∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1) → ℝ :=
    fun x ↦ matrixOpNorm (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))
  let u₀ : ∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1 :=
    fun ν ↦ ⟨EuclideanSpace.single ⟨0, hr ν⟩ (1 : ℝ), by simp⟩
  have hbdd : BddAbove (f '' Set.univ) := ⟨‖A‖, by
    rintro _ ⟨u, _, rfl⟩
    have hprod_one : (∏ ν : Fin q, ‖(u ν : EuclideanSpace ℝ (Fin (r ν)))‖) = 1 :=
      Finset.prod_eq_one fun ν _ ↦ norm_eq_of_mem_sphere (u ν)
    simpa [f, hprod_one] using
      matrixOpNorm_higherCoeffMap_le A (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν))))⟩
  apply le_antisymm
  · exact norm_higherForm_le_of_sphereProd_bound A
      ((matrixOpNorm_nonneg _).trans (le_csSup hbdd ⟨u₀, Set.mem_univ u₀, rfl⟩))
      fun u ↦ le_csSup hbdd ⟨u, Set.mem_univ u, rfl⟩
  · refine csSup_le ⟨f u₀, u₀, Set.mem_univ u₀, rfl⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    have hprod_one : (∏ ν : Fin q, ‖(u ν : EuclideanSpace ℝ (Fin (r ν)))‖) = 1 :=
      Finset.prod_eq_one fun ν _ ↦ norm_eq_of_mem_sphere (u ν)
    simpa [f, hprod_one] using
      matrixOpNorm_higherCoeffMap_le A (fun ν ↦ (u ν : EuclideanSpace ℝ (Fin (r ν))))

/-- The higher-order coefficient operator map $\Phi_A$ is continuous. -/
theorem continuous_higherCoeffMap {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) :
    Continuous (higherCoeffMap A) := by
  refine continuous_pi fun j ↦ continuous_pi fun s ↦ ?_
  simp only [higherCoeffMap_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

end HigherSliceRepresentation

/-! ### 2. Higher-order fourth-moment defect estimate and equality characterization -/

section HigherFourthMoment

private abbrev SphereProd {q : ℕ} (r : Fin q → ℕ) : Type :=
  ∀ ν : Fin q, Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1

private theorem integrable_sphereProdMeasure_of_continuous {q : ℕ} {r : Fin q → ℕ}
    {f : SphereProd r → ℝ} (hf : Continuous f) :
    MeasureTheory.Integrable f (sphereProdMeasure r) := by
  have : ∀ ν : Fin q, MeasureTheory.IsFiniteMeasure (sphereProbMeasure (r ν)) := fun ν ↦ by
    rw [sphereProbMeasure_def]; infer_instance
  have : MeasureTheory.IsFiniteMeasure (sphereProdMeasure r) := by
    rw [sphereProdMeasure_def]; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_sphereProdMeasure_prod_mul {q : ℕ} {r : Fin q → ℕ}
    (α β : ∀ ν : Fin q, Fin (r ν)) :
    ∫ x, (∏ ν : Fin q, ((x ν : EuclideanSpace ℝ (Fin (r ν))).ofLp (α ν) *
        (x ν : EuclideanSpace ℝ (Fin (r ν))).ofLp (β ν))) ∂sphereProdMeasure r =
      if α = β then (∏ ν : Fin q, (r ν : ℝ))⁻¹ else 0 := by
  have : ∀ ν : Fin q, MeasureTheory.IsFiniteMeasure (sphereProbMeasure (r ν)) := fun ν ↦ by
    rw [sphereProbMeasure_def]; infer_instance
  rw [sphereProdMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
    (fun ν (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r ν))) 1) ↦
      (u : EuclideanSpace ℝ (Fin (r ν))).ofLp (α ν) *
        (u : EuclideanSpace ℝ (Fin (r ν))).ofLp (β ν))]
  simp_rw [integral_sphereProbMeasure_mul]
  split_ifs with hαβ
  · subst hαβ
    simp only [↓reduceIte, one_div, Finset.prod_inv_distrib]
  · rcases Function.ne_iff.mp hαβ with ⟨ν₀, hν₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ ν₀) (by simp [hν₀])

private theorem integral_sphereProdMeasure_trace_gram {q m n : ℕ} {r : Fin q → ℕ}
    (hr : ∀ ν, 0 < r ν) {A : MultilinearForm (q + 2) (higherDims r m n)}
    (hA : IsUnimodularForm A) :
    ∫ x, (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
        (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ).trace
      ∂sphereProdMeasure r = (m : ℝ) * (n : ℝ) := by
  have hexp : ∀ x : SphereProd r,
      (higherCoeffMap A (fun ν ↦ (x ν).1) * (higherCoeffMap A (fun ν ↦ (x ν).1))ᵀ).trace =
        ∑ α : ∀ ν : Fin q, Fin (r ν), ∑ β : ∀ ν : Fin q, Fin (r ν),
          (∏ ν : Fin q, ((x ν).1.ofLp (α ν) * (x ν).1.ofLp (β ν))) *
            (higherSliceMatrix A α * (higherSliceMatrix A β)ᵀ).trace := fun x ↦ by
    rw [higherCoeffMap_def, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
    integrable_sphereProdMeasure_of_continuous (by fun_prop)]
  have hrow : ∀ α : ∀ ν : Fin q, Fin (r ν),
      ∫ x : SphereProd r, (∑ β : ∀ ν : Fin q, Fin (r ν),
        (∏ ν : Fin q, ((x ν).1.ofLp (α ν) * (x ν).1.ofLp (β ν))) *
          (higherSliceMatrix A α * (higherSliceMatrix A β)ᵀ).trace) ∂sphereProdMeasure r =
        (∏ ν : Fin q, (r ν : ℝ))⁻¹ * ((m : ℝ) * (n : ℝ)) := fun α ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦
      integrable_sphereProdMeasure_of_continuous (by fun_prop)]
    rw [Finset.sum_eq_single α]
    · rw [MeasureTheory.integral_mul_const, integral_sphereProdMeasure_prod_mul α α,
        ← matrixHSNorm_sq_eq_trace_mul_transpose,
        (isSignMatrix_higherSliceMatrix hA α).matrixHSNorm_sq,
        Fintype.card_fin, Fintype.card_fin]
      simp
    · intro β _ hβα
      rw [MeasureTheory.integral_mul_const, integral_sphereProdMeasure_prod_mul α β]
      simp [hβα.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
  simp only [Fintype.card_fin, Nat.cast_prod]
  have hprod_pos : (0 : ℝ) < ∏ ν : Fin q, (r ν : ℝ) :=
    Finset.prod_pos fun ν _ ↦ Nat.cast_pos.mpr (hr ν)
  rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]

/-- The higher-order normalized spherical $L^2$ Gram defect $\delta_k(A)$ is nonnegative. -/
theorem higherDefect_nonneg {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) :
    0 ≤ higherDefect A := by
  rw [higherDefect_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (n : ℝ))))
    (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- Higher-order fourth-moment Gram defect inequality: for positive dimensions $r_\nu > 0$ and
$m > 0$, every unimodular $(q + 2)$-linear form $A$ satisfies
$\|A\|^4 \ge n^2 + \frac{1}{m} \int_\Omega \|\Phi_A(x) \Phi_A(x)^T - n I_m\|_{\mathrm{HS}}^2
\, d\mu(x)$. -/
theorem higher_fourth_moment_defect_le {q m n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν)
    (hm : 0 < m) {A : MultilinearForm (q + 2) (higherDims r m n)} (hA : IsUnimodularForm A) :
    (n : ℝ) ^ 2 +
      (1 / (m : ℝ)) *
        ∫ x, matrixHSNorm
          (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
            (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ -
            (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r ≤ ‖A‖ ^ 4 := by
  have : ∀ ν : Fin q, NeZero (r ν) := fun ν ↦ ⟨(hr ν).ne'⟩
  let S : SphereProd r → Matrix (Fin m) (Fin m) ℝ := fun x ↦
    higherCoeffMap A (fun ν ↦ (x ν).1) * (higherCoeffMap A (fun ν ↦ (x ν).1))ᵀ
  have hS_entry : ∀ a b : Fin m, Continuous (fun x : SphereProd r ↦ S x a b) := fun a b ↦ by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, higherCoeffMap_def, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hident : ∀ x : SphereProd r,
      ((S x) * (S x)).trace =
        (matrixHSNorm (S x - (n : ℝ) • 1) ^ 2 + 2 * (n : ℝ) * (S x).trace) -
          (m : ℝ) * (n : ℝ) ^ 2 := fun x ↦ by
    have hsymm : (S x)ᵀ = S x := by simp [S, Matrix.transpose_mul]
    rw [matrixHSNorm_sq_eq_trace_transpose_mul, Matrix.transpose_sub, hsymm,
      Matrix.transpose_smul, Matrix.transpose_one]
    have hexp : (S x - (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *
        (S x - (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) =
        S x * S x - (2 * (n : ℝ)) • S x + ((n : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one]
      ext a b; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    ring
  have hpointwise : ∀ x : SphereProd r, ((S x) * (S x)).trace ≤ (m : ℝ) * ‖A‖ ^ 4 := fun x ↦ by
    have hprod_one : (∏ ν : Fin q, ‖(x ν : EuclideanSpace ℝ (Fin (r ν)))‖) = 1 :=
      Finset.prod_eq_one fun ν _ ↦ norm_eq_of_mem_sphere (x ν)
    have hop : matrixOpNorm (higherCoeffMap A (fun ν ↦ (x ν).1)) ≤ ‖A‖ := by
      simpa [hprod_one] using matrixOpNorm_higherCoeffMap_le A (fun ν ↦ (x ν).1)
    have htr := trace_sq_mul_transpose_le_card_mul_matrixOpNorm_pow_four
      (higherCoeffMap A (fun ν ↦ (x ν).1))
    rw [Fintype.card_fin] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (matrixOpNorm_nonneg _) hop 4) (Nat.cast_nonneg m))
  have hhs_cont : Continuous (fun x : SphereProd r ↦ matrixHSNorm (S x - (n : ℝ) • 1) ^ 2) := by
    simp only [matrixHSNorm_sq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have htr_cont : Continuous (fun x : SphereProd r ↦ (S x).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hint_lhs : MeasureTheory.Integrable (fun x : SphereProd r ↦ ((S x) * (S x)).trace)
      (sphereProdMeasure r) := by
    simp_rw [hident]
    exact integrable_sphereProdMeasure_of_continuous (by fun_prop)
  have hint_le : ∫ x, ((S x) * (S x)).trace ∂sphereProdMeasure r ≤ (m : ℝ) * ‖A‖ ^ 4 :=
    (MeasureTheory.integral_mono hint_lhs (MeasureTheory.integrable_const _) hpointwise).trans_eq
      (by simp)
  have hint_eval : ∫ x, ((S x) * (S x)).trace ∂sphereProdMeasure r =
      (m : ℝ) * (n : ℝ) ^ 2 +
        ∫ x, matrixHSNorm (S x - (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r := by
    simp_rw [hident]
    rw [MeasureTheory.integral_sub
        (integrable_sphereProdMeasure_of_continuous (by fun_prop))
        (MeasureTheory.integrable_const _),
      MeasureTheory.integral_add
        (integrable_sphereProdMeasure_of_continuous hhs_cont)
        (integrable_sphereProdMeasure_of_continuous (by fun_prop)),
      MeasureTheory.integral_const_mul, integral_sphereProdMeasure_trace_gram hr hA]
    simp; ring
  rw [hint_eval] at hint_le
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv : ((m : ℝ) * (n : ℝ) ^ 2 +
      ∫ x, matrixHSNorm (S x - (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r) / (m : ℝ) =
      (n : ℝ) ^ 2 +
        (1 / (m : ℝ)) * ∫ x, matrixHSNorm (S x - (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r := by
    rw [add_div, mul_div_cancel_left₀ _ hm_pos.ne']; ring
  rw [← hdiv]; exact (div_le_iff₀ hm_pos).mpr (by linarith)

/-- Normalized fourth-root lower bound: for positive dimensions $r_\nu > 0$, $m > 0$, and $n > 0$,
every unimodular $(q + 2)$-linear form $A$ satisfies
$(1 + \delta_k(A))^{1/4} \le \|A\| / \sqrt{n}$. -/
theorem higher_norm_div_sqrt_ge_fourth_root {q m n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν)
    (hm : 0 < m) (hn : 0 < n) {A : MultilinearForm (q + 2) (higherDims r m n)}
    (hA : IsUnimodularForm A) :
    (1 + higherDefect A) ^ ((1 : ℝ) / 4) ≤ ‖A‖ / √(n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle := higher_fourth_moment_defect_le hr hm hA
  have hpow4 : 1 + higherDefect A ≤ (‖A‖ / √(n : ℝ)) ^ 4 := by
    have hdiv := div_le_div_of_nonneg_right hle (sq_nonneg (n : ℝ))
    have hlhs : ((n : ℝ) ^ 2 + (1 / (m : ℝ)) *
        ∫ x, matrixHSNorm
          (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
            (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ -
            (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r) / (n : ℝ) ^ 2 = 1 + higherDefect A := by
      rw [higherDefect_def, add_div, div_self (pow_ne_zero 2 hn_pos.ne')]
      congr 1; field_simp
    have hrhs : ‖A‖ ^ 4 / (n : ℝ) ^ 2 = (‖A‖ / √(n : ℝ)) ^ 4 := by
      have hsqrt4 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
        calc √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      rw [div_pow, hsqrt4]
    rwa [hlhs, hrhs] at hdiv
  have hnn_lhs : 0 ≤ 1 + higherDefect A := by linarith [higherDefect_nonneg A]
  have hnn_rhs : 0 ≤ ‖A‖ / √(n : ℝ) := div_nonneg (norm_nonneg A) (Real.sqrt_nonneg _)
  have hrpow := Real.rpow_le_rpow hnn_lhs hpow4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
  have hrhs_rpow : ((‖A‖ / √(n : ℝ)) ^ 4) ^ ((1 : ℝ) / 4) = ‖A‖ / √(n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_rhs]; norm_num
  rwa [hrhs_rpow] at hrpow

private theorem integral_gram_defect_eq_zero_iff_gram {q m n : ℕ} {r : Fin q → ℕ}
    (hr : ∀ ν, 0 < r ν) (A : MultilinearForm (q + 2) (higherDims r m n)) :
    (∫ x, matrixHSNorm
        (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
          (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ -
          (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r = 0) ↔
      ∀ x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)),
        higherCoeffMap A x * (higherCoeffMap A x)ᵀ =
          ((n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have : ∀ ν : Fin q, NeZero (r ν) := fun ν ↦ ⟨(hr ν).ne'⟩
  let f : SphereProd r → ℝ := fun x ↦
    matrixHSNorm (higherCoeffMap A (fun ν ↦ (x ν).1) *
      (higherCoeffMap A (fun ν ↦ (x ν).1))ᵀ - (n : ℝ) • 1) ^ 2
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp only [matrixHSNorm_sq, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, higherCoeffMap_def, Matrix.sum_apply]
    fun_prop
  have hf_nn : 0 ≤ f := fun _ ↦ sq_nonneg _
  rw [MeasureTheory.integral_eq_zero_iff_of_nonneg hf_nn
      (integrable_sphereProdMeasure_of_continuous hf_cont),
    hf_cont.ae_eq_iff_eq (sphereProdMeasure r) continuous_zero, funext_iff]
  constructor
  · intro hzero x
    by_cases hcoord0 : ∃ ν₀ : Fin q, x ν₀ = 0
    · rcases hcoord0 with ⟨ν₀, hν₀⟩
      rw [higherCoeffMap_eq_zero_of_coord_eq_zero A hν₀, Matrix.zero_mul,
        Finset.prod_eq_zero (Finset.mem_univ ν₀) (by simp [hν₀]), mul_zero, zero_smul]
    · push Not at hcoord0
      have hx_pos : ∀ ν : Fin q, 0 < ‖x ν‖ := fun ν ↦ norm_pos_iff.mpr (hcoord0 ν)
      let u : SphereProd r := fun ν ↦
        ⟨‖x ν‖⁻¹ • x ν, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hx_pos ν)), inv_mul_cancel₀ (hx_pos ν).ne']⟩
      have hx_eq : x = fun ν ↦ ‖x ν‖ • (u ν).1 := by
        funext ν; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (hx_pos ν).ne', one_smul]
      have hu_gram : higherCoeffMap A (fun ν ↦ (u ν).1) *
          (higherCoeffMap A (fun ν ↦ (u ν).1))ᵀ = (n : ℝ) • 1 := by
        have hfu := hzero u
        simpa [f, sub_eq_zero] using hfu
      conv_lhs => rw [hx_eq, higherCoeffMap_smul_coord]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu_gram, smul_smul,
        ← sq, Finset.prod_pow, mul_comm]
  · intro hgram u
    have hprod_one : (∏ ν : Fin q, ‖(u ν : EuclideanSpace ℝ (Fin (r ν)))‖ ^ 2) = 1 :=
      Finset.prod_eq_one fun ν _ ↦ by rw [norm_eq_of_mem_sphere (u ν), one_pow]
    have hu := hgram (fun ν ↦ (u ν).1)
    rw [hprod_one, mul_one] at hu
    simp [f, hu]

/-- For positive dimensions $r_\nu > 0$, $m > 0$, and $n > 0$, the higher-order defect $\delta_k(A)$
vanishes if and only if $\Phi_A(x) \Phi_A(x)^T = n (\prod_\nu \|x^{(\nu)}\|_2^2) I_m$ for all
$x^{(\nu)} \in \ell_2^{r_\nu}$. -/
theorem higherDefect_eq_zero_iff_gram {q m n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν)
    (hm : 0 < m) (hn : 0 < n) (A : MultilinearForm (q + 2) (higherDims r m n)) :
    higherDefect A = 0 ↔
      ∀ x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)),
        higherCoeffMap A x * (higherCoeffMap A x)ᵀ =
          ((n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_ne : ((m : ℝ) * (n : ℝ) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [higherDefect_def, mul_eq_zero, or_iff_right hinv_ne,
    integral_gram_defect_eq_zero_iff_gram hr A]

/-- Equality characterization in the higher-order fourth-moment estimate: for $r_\nu > 0$ and
$m > 0$, a unimodular $(q + 2)$-linear form $A$ satisfies $\|A\| = \sqrt{n}$ if and only if
$\Phi_A(x) \Phi_A(x)^T = n (\prod_{\nu=1}^q \|x^{(\nu)}\|_2^2) I_m$ for all
$x^{(\nu)} \in \ell_2^{r_\nu}$. -/
theorem higher_norm_eq_sqrt_iff_gram {q m n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν)
    (hm : 0 < m) {A : MultilinearForm (q + 2) (higherDims r m n)} (hA : IsUnimodularForm A) :
    ‖A‖ = √(n : ℝ) ↔
      ∀ x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)),
        higherCoeffMap A x * (higherCoeffMap A x)ᵀ =
          ((n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [← integral_gram_defect_eq_zero_iff_gram hr A]
  constructor
  · intro hnorm
    have h4 : ‖A‖ ^ 4 = (n : ℝ) ^ 2 := by
      rw [hnorm]
      calc √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hle := higher_fourth_moment_defect_le hr hm hA
    rw [h4] at hle
    set I := ∫ x, matrixHSNorm
      (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
        (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ -
        (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r
    have hI_nn : 0 ≤ I := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hm_inv_pos : 0 < 1 / (m : ℝ) := div_pos one_pos (Nat.cast_pos.mpr hm)
    have hmul_le : (1 / (m : ℝ)) * I ≤ 0 := by linarith
    have hI_le : I ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact not_lt_of_ge hmul_le (mul_pos hm_inv_pos hpos)
    exact le_antisymm hI_le hI_nn
  · intro hint0
    have hgram := (integral_gram_defect_eq_zero_iff_gram hr A).mp hint0
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hop_sphere : ∀ u : SphereProd r,
        matrixOpNorm (higherCoeffMap A (fun ν ↦ (u ν).1)) = √(n : ℝ) := fun u ↦ by
      have hprod_one : (∏ ν : Fin q, ‖(u ν : EuclideanSpace ℝ (Fin (r ν)))‖ ^ 2) = 1 :=
        Finset.prod_eq_one fun ν _ ↦ by rw [norm_eq_of_mem_sphere (u ν), one_pow]
      have hu := hgram (fun ν ↦ (u ν).1)
      rw [hprod_one, mul_one] at hu
      have hsq : matrixOpNorm (higherCoeffMap A (fun ν ↦ (u ν).1)) ^ 2 = √(n : ℝ) ^ 2 := by
        rw [← matrixOpNorm_mul_transpose_self, hu, matrixOpNorm_smul, matrixOpNorm_one, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg n)]
      exact (sq_eq_sq₀ (matrixOpNorm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    rw [higher_norm_eq_sSup_sphereProd hr A]
    let u₀ : SphereProd r := fun ν ↦ ⟨EuclideanSpace.single ⟨0, hr ν⟩ (1 : ℝ), by simp⟩
    have himg : ((fun x : SphereProd r ↦
        matrixOpNorm (higherCoeffMap A (fun ν ↦ (x ν).1))) '' Set.univ) = {√(n : ℝ)} := by
      ext val; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨u, rfl⟩; exact hop_sphere u, by rintro rfl; exact ⟨u₀, hop_sphere u₀⟩⟩
    rw [himg, csSup_singleton]

end HigherFourthMoment

/-! ### 3. Concrete unimodular quadrilinear extremizer -/

section QuadrilinearExtremizer

private def quadrilinearMatrixAux (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun j s ↦
    if j = 0 then
      if s = 0 then a * c else if s = 1 then a * d else if s = 2 then b * c else b * d
    else if j = 1 then
      if s = 0 then a * d else if s = 1 then -(a * c) else if s = 2 then b * d else -(b * c)
    else if j = 2 then
      if s = 0 then b * c else if s = 1 then b * d else if s = 2 then -(a * c) else -(a * d)
    else
      if s = 0 then b * d else if s = 1 then -(b * c) else if s = 2 then -(a * d) else a * c

/-- Explicit coordinate unimodular quadrilinear extremizer $Q$ on
$\ell_2^2 \times \ell_2^2 \times \ell_2^4 \times \ell_2^4$ realizing $\|Q\| = 2 = \sqrt{4}$ and
vanishing Gram defect $\delta_4(Q) = 0$. -/
noncomputable def quadrilinearExtremizer : MultilinearForm 4 (higherDims ![2, 2] 4 4) :=
  higherFormOfSlices fun α ↦
    quadrilinearMatrixAux
      1 (if (α 0).val = 0 then 1 else -1)
      1 (if (α 1).val = 0 then 1 else -1)

private theorem quadrilinearExtremizer_eq :
    quadrilinearExtremizer =
      higherFormOfSlices fun α ↦
        quadrilinearMatrixAux
          1 (if (α 0).val = 0 then 1 else -1)
          1 (if (α 1).val = 0 then 1 else -1) := by
  rfl

private theorem higherCoeffMap_quadrilinearExtremizer_eq
    (x : ∀ ν : Fin 2, EuclideanSpace ℝ (Fin (![2, 2] ν))) :
    higherCoeffMap quadrilinearExtremizer x =
      quadrilinearMatrixAux
        ((x 0).ofLp (0 : Fin 2) + (x 0).ofLp (1 : Fin 2))
        ((x 0).ofLp (0 : Fin 2) - (x 0).ofLp (1 : Fin 2))
        ((x 1).ofLp (0 : Fin 2) + (x 1).ofLp (1 : Fin 2))
        ((x 1).ofLp (0 : Fin 2) - (x 1).ofLp (1 : Fin 2)) := by
  let e : (Fin 2 × Fin 2) ≃ (∀ ν : Fin 2, Fin (![2, 2] ν)) :=
    { toFun := fun p ↦ Fin.cons (α := fun ν : Fin 2 ↦ Fin (![2, 2] ν)) p.1
        (Fin.cons (α := fun ν : Fin 1 ↦ Fin (![2] ν)) p.2 finZeroElim)
      invFun := fun α ↦ (α 0, α 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun α ↦ funext fun ν ↦ Fin.cases rfl (fun ν₁ ↦ Fin.cases rfl finZeroElim ν₁) ν }
  have he0 : ∀ p : Fin 2 × Fin 2, (e p 0).val = p.1.val := fun _ ↦ rfl
  have he1 : ∀ p : Fin 2 × Fin 2, (e p 1).val = p.2.val := fun _ ↦ rfl
  have he0_lp : ∀ p : Fin 2 × Fin 2, (x 0).ofLp (e p 0) = (x 0).ofLp p.1 := fun _ ↦ rfl
  have he1_lp : ∀ p : Fin 2 × Fin 2, (x 1).ofLp (e p 1) = (x 1).ofLp p.2 := fun _ ↦ rfl
  ext j s
  rw [quadrilinearExtremizer_eq, higherCoeffMap_higherFormOfSlices, Matrix.sum_apply,
    ← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, he0, he1, he0_lp, he1_lp,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases j <;> fin_cases s <;> simp [quadrilinearMatrixAux] <;> ring

/-- Coordinate formula for `quadrilinearExtremizer` in terms of $a = x_1 + x_2$, $b = x_1 - x_2$,
$c = y_1 + y_2$, and $d = y_1 - y_2$. -/
theorem quadrilinearExtremizer_higherArgs
    (x : ∀ ν : Fin 2, EuclideanSpace ℝ (Fin (![2, 2] ν)))
    (u v : EuclideanSpace ℝ (Fin 4)) :
    quadrilinearExtremizer (higherArgs x u v) =
      let a := (x 0).ofLp (0 : Fin 2) + (x 0).ofLp (1 : Fin 2)
      let b := (x 0).ofLp (0 : Fin 2) - (x 0).ofLp (1 : Fin 2)
      let c := (x 1).ofLp (0 : Fin 2) + (x 1).ofLp (1 : Fin 2)
      let d := (x 1).ofLp (0 : Fin 2) - (x 1).ofLp (1 : Fin 2)
      u.ofLp 0 * (a * c * v.ofLp 0 + a * d * v.ofLp 1 + b * c * v.ofLp 2 + b * d * v.ofLp 3) +
      u.ofLp 1 * (a * d * v.ofLp 0 - a * c * v.ofLp 1 + b * d * v.ofLp 2 - b * c * v.ofLp 3) +
      u.ofLp 2 * (b * c * v.ofLp 0 + b * d * v.ofLp 1 - a * c * v.ofLp 2 - a * d * v.ofLp 3) +
      u.ofLp 3 * (b * d * v.ofLp 0 - b * c * v.ofLp 1 - a * d * v.ofLp 2 + a * c * v.ofLp 3) := by
  rw [higherForm_apply_eq_inner_higherCoeffMap, higherCoeffMap_quadrilinearExtremizer_eq,
    PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, quadrilinearMatrixAux, Matrix.of_apply]
  norm_num; ring

/-- `quadrilinearExtremizer` is a unimodular quadrilinear form (all $2 \times 2 \times 4 \times 4$
canonical coefficients lie in $\{1, -1\}$). -/
theorem isUnimodularForm_quadrilinearExtremizer : IsUnimodularForm quadrilinearExtremizer := by
  rw [quadrilinearExtremizer_eq, isUnimodularForm_higherFormOfSlices]
  simp_rw [isSignMatrix_iff]
  intro α j s
  have h0 : (α 0).val = 0 ∨ (α 0).val = 1 := by
    have hlt : (α 0).val < 2 := (α 0).isLt; omega
  have h1 : (α 1).val = 0 ∨ (α 1).val = 1 := by
    have hlt : (α 1).val < 2 := (α 1).isLt; omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    fin_cases j <;> fin_cases s <;> simp [quadrilinearMatrixAux, h0, h1]

/-- Exact Gram orthogonality identity for `quadrilinearExtremizer`:
$\Phi_Q(x, y) \Phi_Q(x, y)^T = 4 \|x\|_2^2 \|y\|_2^2 I_4$. -/
theorem higherCoeffMap_quadrilinearExtremizer_gram
    (x : ∀ ν : Fin 2, EuclideanSpace ℝ (Fin (![2, 2] ν))) :
    higherCoeffMap quadrilinearExtremizer x * (higherCoeffMap quadrilinearExtremizer x)ᵀ =
      (4 * ∏ ν : Fin 2, ‖x ν‖ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := x 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := x 1
  have hx0 : ‖x 0‖ ^ 2 = ((x 0).ofLp (0 : Fin 2)) ^ 2 + ((x 0).ofLp (1 : Fin 2)) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq x₀
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  have hx1 : ‖x 1‖ ^ 2 = ((x 1).ofLp (0 : Fin 2)) ^ 2 + ((x 1).ofLp (1 : Fin 2)) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq x₁
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  rw [higherCoeffMap_quadrilinearExtremizer_eq, Fin.prod_univ_two, hx0, hx1]
  ext j₁ j₂
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp [quadrilinearMatrixAux, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem pos_two_two : ∀ ν : Fin 2, 0 < (![2, 2] : Fin 2 → ℕ) ν := by
  intro ν; fin_cases ν <;> decide

/-- The unimodular quadrilinear form `quadrilinearExtremizer` has norm $2 = \sqrt{4}$. -/
theorem norm_quadrilinearExtremizer : ‖quadrilinearExtremizer‖ = 2 := by
  have hsqrt4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← hsqrt4]
  exact (higher_norm_eq_sqrt_iff_gram (q := 2) (m := 4) (n := 4) (r := ![2, 2])
    pos_two_two (by decide) isUnimodularForm_quadrilinearExtremizer).mpr
    fun x ↦ by simpa using higherCoeffMap_quadrilinearExtremizer_gram x

/-- The normalized higher-order Gram defect of `quadrilinearExtremizer` vanishes. -/
theorem higherDefect_quadrilinearExtremizer : higherDefect quadrilinearExtremizer = 0 :=
  (higherDefect_eq_zero_iff_gram (q := 2) (m := 4) (n := 4) (r := ![2, 2])
    pos_two_two (by decide) (by decide) quadrilinearExtremizer).mpr
    fun x ↦ by simpa using higherCoeffMap_quadrilinearExtremizer_gram x

end QuadrilinearExtremizer

/-! ### 4. Quantitative $L^2$ defect bound, orthogonal multiplication, and main theorem -/

section MainTheoremB

/-- Quantitative higher-order $L^2$ Gram defect bound for square last variables: if $r_\nu > 0$,
$n > 0$, and a unimodular $(q + 2)$-linear form $A$ on
$\ell_2^{r_1} \times \cdots \times \ell_2^{r_q} \times \ell_2^n \times \ell_2^n$ satisfies
$\|A\| \le (1 + \varepsilon) \sqrt{n}$, then $\delta_k(A) \le (1 + \varepsilon)^4 - 1$. -/
theorem higherDefect_le_of_norm_le {q n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν) (hn : 0 < n)
    {A : MultilinearForm (q + 2) (higherDims r n n)} (hA : IsUnimodularForm A)
    {ε : ℝ} (hε : ‖A‖ ≤ (1 + ε) * √(n : ℝ)) :
    higherDefect A ≤ (1 + ε) ^ 4 - 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow4 : ‖A‖ ^ 4 ≤ (1 + ε) ^ 4 * (n : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg A) hε 4
    have hrhs : ((1 + ε) * √(n : ℝ)) ^ 4 = (1 + ε) ^ 4 * (n : ℝ) ^ 2 := by
      rw [mul_pow]
      congr 1
      calc √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
    rwa [hrhs] at h
  have hdef := higher_fourth_moment_defect_le hr hn hA
  have hcomb : (n : ℝ) ^ 2 * (1 + higherDefect A) ≤ (1 + ε) ^ 4 * (n : ℝ) ^ 2 := by
    have hlhs : (n : ℝ) ^ 2 * (1 + higherDefect A) =
        (n : ℝ) ^ 2 + (1 / (n : ℝ)) *
          ∫ x, matrixHSNorm
            (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))) *
              (higherCoeffMap A (fun ν ↦ (x ν : EuclideanSpace ℝ (Fin (r ν)))))ᵀ -
              (n : ℝ) • 1) ^ 2 ∂sphereProdMeasure r := by
      rw [higherDefect_def, mul_add, mul_one]
      congr 1; field_simp
    rw [hlhs]; exact hdef.trans hpow4
  have hle : 1 + higherDefect A ≤ (1 + ε) ^ 4 :=
    le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hn_pos)
  linarith

private theorem norm_sq_toEuclideanLin_transpose_higher {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin Bᵀ y‖ ^ 2 = ⟪Matrix.toEuclideanLin (B * Bᵀ) y, y⟫_ℝ := by
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin B) = Matrix.toEuclideanLin Bᵀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← real_inner_self_eq_norm_sq, ← hadj, LinearMap.adjoint_inner_left, hadj, real_inner_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem eq_zero_of_isSymm_forall_inner_eq_zero_higher {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsSymm)
    (hquad : ∀ y : EuclideanSpace ℝ (Fin m), ⟪Matrix.toEuclideanLin S y, y⟫_ℝ = 0) :
    S = 0 := by
  have hsym : ∀ x y : EuclideanSpace ℝ (Fin m),
      ⟪Matrix.toEuclideanLin S x, y⟫_ℝ = 0 := fun x y ↦ by
    have hxy := hquad (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad x, hquad y] at hxy
    have hadj : ⟪Matrix.toEuclideanLin S y, x⟫_ℝ = ⟪Matrix.toEuclideanLin S x, y⟫_ℝ := by
      conv_lhs => rw [← hS.eq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
        real_inner_comm]
    linarith
  ext a b
  simpa [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct] using hsym (EuclideanSpace.single b (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))

/-- Equivalence between the matrix Gram identity
$\Phi_A(x) \Phi_A(x)^T = n (\prod_{\nu=1}^q \|x^{(\nu)}\|_2^2) I_m$ and the scaled multilinear
orthogonal-multiplication norm identity
$\|\Phi_A(x)^T y\|_2 = \sqrt{n} (\prod_{\nu=1}^q \|x^{(\nu)}\|_2) \|y\|_2$. -/
theorem higher_gram_iff_orthogonal_multiplication {q m n : ℕ} {r : Fin q → ℕ}
    (A : MultilinearForm (q + 2) (higherDims r m n)) :
    (∀ x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)),
        higherCoeffMap A x * (higherCoeffMap A x)ᵀ =
          ((n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) ↔
      ∀ (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))) (y : EuclideanSpace ℝ (Fin m)),
        ‖Matrix.toEuclideanLin (higherCoeffMap A x)ᵀ y‖ =
          √(n : ℝ) * (∏ ν : Fin q, ‖x ν‖) * ‖y‖ := by
  constructor
  · intro hgram x y
    have hone : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) y = y := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hsq : ‖Matrix.toEuclideanLin (higherCoeffMap A x)ᵀ y‖ ^ 2 =
        (√(n : ℝ) * (∏ ν : Fin q, ‖x ν‖) * ‖y‖) ^ 2 := by
      rw [norm_sq_toEuclideanLin_transpose_higher, hgram x, map_smul, LinearMap.smul_apply, hone,
        real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), Finset.prod_pow]
    have hrhs_nn : 0 ≤ √(n : ℝ) * (∏ ν : Fin q, ‖x ν‖) * ‖y‖ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg y)
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq
  · intro horth x
    set c : ℝ := (n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2
    let R : Matrix (Fin m) (Fin m) ℝ := higherCoeffMap A x * (higherCoeffMap A x)ᵀ - c • 1
    have hR_symm : R.IsSymm := by
      rw [Matrix.IsSymm]
      simp [R, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul]
    have hR0 : R = 0 := by
      refine eq_zero_of_isSymm_forall_inner_eq_zero_higher hR_symm fun y ↦ ?_
      have hone : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) y = y := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      have hsq : ‖Matrix.toEuclideanLin (higherCoeffMap A x)ᵀ y‖ ^ 2 = c * ‖y‖ ^ 2 := by
        rw [horth x y, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.prod_pow]
      rw [norm_sq_toEuclideanLin_transpose_higher] at hsq
      dsimp [R]
      rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_smul, LinearMap.smul_apply, hone,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
    exact sub_eq_zero.mp hR0

/-- In the square case $m = n > 0$, when $\Phi_A$ satisfies the extremal Gram identity and every
$x^{(\nu)}$ is nonzero, the normalized matrix
$(\sqrt{n} \prod_{\nu=1}^q \|x^{(\nu)}\|_2)^{-1} \Phi_A(x^{(1)}, \dots, x^{(q)})$ is orthogonal. -/
theorem higherCoeffMap_scaled_mem_orthogonalGroup {q n : ℕ} {r : Fin q → ℕ} (hn : 0 < n)
    {A : MultilinearForm (q + 2) (higherDims r n n)}
    (hgram : ∀ x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)),
      higherCoeffMap A x * (higherCoeffMap A x)ᵀ =
        ((n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    {x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))} (hx : ∀ ν, x ν ≠ 0) :
    ((√(n : ℝ) * ∏ ν : Fin q, ‖x ν‖)⁻¹ • higherCoeffMap A x) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_smul, smul_mul_smul_comm, hgram x,
    smul_smul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_pos : 0 < ∏ ν : Fin q, ‖x ν‖ :=
    Finset.prod_pos fun ν _ ↦ norm_pos_iff.mpr (hx ν)
  have hden_pos : 0 < √(n : ℝ) * ∏ ν : Fin q, ‖x ν‖ :=
    mul_pos (Real.sqrt_pos.mpr hn_pos) hprod_pos
  have hsq : (√(n : ℝ) * ∏ ν : Fin q, ‖x ν‖) ^ 2 = (n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le, Finset.prod_pow]
  have hcancel : (√(n : ℝ) * ∏ ν : Fin q, ‖x ν‖)⁻¹ * (√(n : ℝ) * ∏ ν : Fin q, ‖x ν‖)⁻¹ *
      ((n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) = 1 := by
    rw [← hsq, sq, ← mul_inv_rev]; exact inv_mul_cancel₀ (mul_ne_zero hden_pos.ne' hden_pos.ne')
  rw [hcancel, one_smul]

/-- For positive dimensions $r_\nu > 0$ and $n > 0$, the normalized higher-order Hilbertian KSZ
constant satisfies $K_k(r_1, \dots, r_q; n) \ge 1$. -/
theorem one_le_kszKMulti {q n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν) (hn : 0 < n) :
    1 ≤ kszKMulti r n := by
  have hd : ∀ l : Fin (q + 2), 0 < higherDims r n n l := fun l ↦ by
    rcases fin_add_two_cases l with ⟨ν, rfl⟩ | rfl | rfl
    · simpa using hr ν
    · simpa using hn
    · simpa using hn
  rw [kszKMulti_def, one_le_div (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
  simpa using sqrt_le_kszLambdaMulti hd (Fin.last (q + 1))

/-- Higher-order Hilbertian Kahane--Salem--Zygmund estimate and extremal characterization: for
positive dimensions $r_\nu > 0$, $m > 0$, and $n > 0$ and any unimodular $(q + 2)$-linear form $A$
on $\ell_2^{r_1} \times \cdots \times \ell_2^{r_q} \times \ell_2^m \times \ell_2^n$, one has
$(1 + \delta_k(A))^{1/4} \le \|A\| / \sqrt{n}$, and the conditions $\|A\| = \sqrt{n}$,
$\delta_k(A) = 0$, $\Phi_A(x) \Phi_A(x)^T = n (\prod_{\nu=1}^q \|x^{(\nu)}\|_2^2) I_m$, and the
scaled multilinear orthogonal-multiplication identity
$\|\Phi_A(x)^T y\|_2 = \sqrt{n} (\prod_{\nu=1}^q \|x^{(\nu)}\|_2) \|y\|_2$ are all equivalent. -/
theorem main_theorem_B {q m n : ℕ} {r : Fin q → ℕ} (hr : ∀ ν, 0 < r ν)
    (hm : 0 < m) (hn : 0 < n) {A : MultilinearForm (q + 2) (higherDims r m n)}
    (hA : IsUnimodularForm A) :
    (1 + higherDefect A) ^ ((1 : ℝ) / 4) ≤ ‖A‖ / √(n : ℝ) ∧
      (‖A‖ = √(n : ℝ) ↔ higherDefect A = 0) ∧
      (higherDefect A = 0 ↔
        ∀ x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν)),
          higherCoeffMap A x * (higherCoeffMap A x)ᵀ =
            ((n : ℝ) * ∏ ν : Fin q, ‖x ν‖ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
      (higherDefect A = 0 ↔
        ∀ (x : ∀ ν : Fin q, EuclideanSpace ℝ (Fin (r ν))) (y : EuclideanSpace ℝ (Fin m)),
          ‖Matrix.toEuclideanLin (higherCoeffMap A x)ᵀ y‖ =
            √(n : ℝ) * (∏ ν : Fin q, ‖x ν‖) * ‖y‖) := by
  have hdef_gram := higherDefect_eq_zero_iff_gram hr hm hn A
  exact ⟨higher_norm_div_sqrt_ge_fourth_root hr hm hn hA,
    (higher_norm_eq_sqrt_iff_gram hr hm hA).trans hdef_gram.symm,
    hdef_gram,
    hdef_gram.trans (higher_gram_iff_orthogonal_multiplication A)⟩

end MainTheoremB

end Papers.arxiv_2608_08246
