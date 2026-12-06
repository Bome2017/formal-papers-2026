module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2606_28014.FastAffineMap

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Jacobian Determinants of the Base and Natural Extension Affine Maps

Formalization of Section 12, Proposition 12.1 and Theorem 12.3 of Joe Fox and Thomas Garrity,
*The Natural Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An
Internal Symmetry from Young Conjugation* (`arXiv:2606.28014v2`,
`Garrity-Fox_Tree_Structure.tex`, lines 2177–2207), proved under standard Lean axioms.

## Main declarations

- **Openness of affine domains**: `isOpen_affineSimplex`, `isOpen_affineSimplexZero`,
  `isOpen_affineSimplexOne`, `isOpen_affineBaseFastDomain`, `isOpen_affinePartSpace`,
  `isOpen_affineTriZero`, `isOpen_affineTriOne`, `isOpen_affineNablaZero`,
  `isOpen_affineNablaOne`, `isOpen_affineFastDom`.
- **Base map Jacobians (Proposition 12.1)**: `hasFDerivAt_affineBaseStepZero`,
  `det_fderiv_affineBaseStepZero`, `abs_det_fderiv_affineBaseStepZero`,
  `hasFDerivAt_affineBaseStepOne`, `det_fderiv_affineBaseStepOne`,
  `abs_det_fderiv_affineBaseStepOne`, `hasFDerivAt_affineBaseFastStep`,
  `det_fderiv_affineBaseFastStep`, `abs_det_fderiv_affineBaseFastStep`,
  `det_fderiv_affineBaseTriMap_zero`, `abs_det_fderiv_affineBaseTriMap_zero`,
  `det_fderiv_affineBaseTriMap_one`, `abs_det_fderiv_affineBaseTriMap_one`,
  `det_fderiv_affineBaseFastMap`, `abs_det_fderiv_affineBaseFastMap`.
- **Natural extension Jacobians (Theorem 12.3)**: `hasFDerivAt_affineStepZero`,
  `det_fderiv_affineStepZero`, `abs_det_fderiv_affineStepZero`, `hasFDerivAt_affineStepOne`,
  `det_fderiv_affineStepOne`, `abs_det_fderiv_affineStepOne`, `hasFDerivAt_affineFastStep`,
  `det_fderiv_affineFastStep`, `abs_det_fderiv_affineFastStep`,
  `abs_det_fderiv_affineTriMap_zero`, `abs_det_fderiv_affineTriMap_one`,
  `abs_det_fderiv_affineFastMap`.
- **Sign counterexample witness**: `affineBaseStepZero_jacobian_sign_counterexample`.

## Source correspondence & formalization notes

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Section 12):
- Proposition 12.1 (lines 2177–2183): Jacobian determinants of $T_0^A$, $T_1^A$, and $G_n^A$
  on $\triangle_m^A$.
- Theorem 12.3 (lines 2202–2205): unit Jacobian determinants $|\det D \tilde{T}_0^A| =
  |\det D \tilde{T}_1^A| = |\det D \tilde{G}_n^A| = 1$ (in fact all signed determinants equal
  $+1$).
- Discrepancies (lines 2177–2183): Proposition 12.1 omits absolute value bars (for odd $m$, e.g.
  $m = 1$, the signed Jacobian determinant of $T_0^A$ and $G_n^A$ is $-1/t_1^2 < 0$, not
  $+1/t_1^2$; see `affineBaseStepZero_jacobian_sign_counterexample`). Both exact signed
  determinants (`det_fderiv_*`) and unsigned Jacobian determinants (`abs_det_fderiv_*`) are
  provided. (In `v2`, line 2182 already prints $1/(1 - t_m)^{m+1}$ with the subscript $m$.)
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators Topology

/-! ## Openness of Affine Domains -/

section OpenDomains

/-- The affine simplex $\triangle_m^A$ is open in $\mathbb{R}^m$. -/
theorem isOpen_affineSimplex {m : ℕ} [NeZero m] : IsOpen (affineSimplex m) := by
  have h : affineSimplex m = {t : Fin m → ℝ | t 0 < 1} ∩
      (⋂ p : {p : Fin m × Fin m // p.1 < p.2}, {t : Fin m → ℝ | t p.1.2 < t p.1.1}) ∩
      {t : Fin m → ℝ | 0 < t (affineIdxLast m)} := by
    ext t
    simp only [mem_affineSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall, StrictAnti]
    tauto
  rw [h]
  exact ((isOpen_lt (continuous_apply 0) continuous_const).inter
    (isOpen_iInter_of_finite fun p : {p : Fin m × Fin m // p.1 < p.2} ↦
      isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1))).inter
    (isOpen_lt continuous_const (continuous_apply (affineIdxLast m)))

/-- The zero-branch affine simplex $\triangle_0^A(m)$ is open in $\mathbb{R}^m$. -/
theorem isOpen_affineSimplexZero {m : ℕ} [NeZero m] : IsOpen (affineSimplexZero m) :=
  isOpen_affineSimplex.inter
    (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply (affineIdxLast m))))

/-- The one-branch affine simplex $\triangle_1^A(m)$ is open in $\mathbb{R}^m$. -/
theorem isOpen_affineSimplexOne {m : ℕ} [NeZero m] : IsOpen (affineSimplexOne m) :=
  isOpen_affineSimplex.inter
    (isOpen_lt ((continuous_apply 0).add (continuous_apply (affineIdxLast m))) continuous_const)

/-- The $n$-th base affine fast domain $\mathrm{Domain}(G_n^A)$ is open in $\mathbb{R}^m$. -/
theorem isOpen_affineBaseFastDomain {m : ℕ} [NeZero m] (n : ℕ) :
    IsOpen (affineBaseFastDomain m n) := by
  have h : affineBaseFastDomain m n = affineSimplex m ∩
      {t : Fin m → ℝ | 0 < 1 - t 0 - (n : ℝ) * t (affineIdxLast m)} ∩
      {t : Fin m → ℝ | 1 - t 0 - ((n : ℝ) + 1) * t (affineIdxLast m) < 0} := by
    ext t; simp [and_assoc]
  rw [h]
  have hc : ∀ c : ℝ, Continuous (fun t : Fin m → ℝ ↦ 1 - t 0 - c * t (affineIdxLast m)) :=
    fun c ↦ (continuous_const.sub (continuous_apply 0)).sub
      (continuous_const.mul (continuous_apply (affineIdxLast m)))
  exact (isOpen_affineSimplex.inter (isOpen_lt continuous_const (hc n))).inter
    (isOpen_lt (hc ((n : ℝ) + 1)) continuous_const)

private lemma continuous_affineInner {m : ℕ} (N : ℝ) :
    Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ N - ∑ i, q.1 i * q.2 i) := by
  have hsum : ∀ s : Finset (Fin m),
      Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ ∑ i ∈ s, q.1 i * q.2 i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : (Fin m → ℝ) × (Fin m → ℝ) ↦ (0 : ℝ))
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_apply a).comp continuous_fst).mul
        ((continuous_apply a).comp continuous_snd)).add ih
  exact continuous_const.sub (hsum Finset.univ)

/-- The affine partition space $\tilde{\triangle}_m^A(N)$ is open in
$\mathbb{R}^m \times \mathbb{R}^m$. -/
theorem isOpen_affinePartSpace {m : ℕ} [NeZero m] (N : ℝ) : IsOpen (affinePartSpace m N) := by
  have h : affinePartSpace m N = (Prod.fst ⁻¹' affineSimplex m) ∩
      (⋂ i : Fin m, {q : (Fin m → ℝ) × (Fin m → ℝ) | 0 < q.2 i}) ∩
      {q : (Fin m → ℝ) × (Fin m → ℝ) | 0 < N - ∑ i, q.1 i * q.2 i} := by
    ext q; simp [and_assoc]
  rw [h]
  exact (((isOpen_affineSimplex (m := m)).preimage continuous_fst).inter
    (isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd))).inter
    (isOpen_lt continuous_const (continuous_affineInner N))

/-- The affine zero-branch domain $\tilde{\triangle}_0^A(N)$ is open. -/
theorem isOpen_affineTriZero {m : ℕ} [NeZero m] (N : ℝ) : IsOpen (affineTriZero m N) :=
  (isOpen_affinePartSpace N).inter ((isOpen_affineSimplexZero (m := m)).preimage continuous_fst)

/-- The affine one-branch domain $\tilde{\triangle}_1^A(N)$ is open. -/
theorem isOpen_affineTriOne {m : ℕ} [NeZero m] (N : ℝ) : IsOpen (affineTriOne m N) :=
  (isOpen_affinePartSpace N).inter ((isOpen_affineSimplexOne (m := m)).preimage continuous_fst)

/-- The affine zero-branch codomain $\tilde{\nabla}_0^A(N)$ is open. -/
theorem isOpen_affineNablaZero {m : ℕ} [NeZero m] (N : ℝ) : IsOpen (affineNablaZero m N) :=
  (isOpen_affinePartSpace N).inter
    (isOpen_lt ((continuous_apply (affineIdxLast m)).comp continuous_snd)
      (continuous_affineInner N))

/-- The affine one-branch codomain $\tilde{\nabla}_1^A(N)$ is open. -/
theorem isOpen_affineNablaOne {m : ℕ} [NeZero m] (N : ℝ) : IsOpen (affineNablaOne m N) :=
  (isOpen_affinePartSpace N).inter
    (isOpen_lt (continuous_affineInner N)
      ((continuous_apply (affineIdxLast m)).comp continuous_snd))

/-- The $n$-th affine fast domain $\mathrm{Domain}(\tilde{G}_n^A)$ is open. -/
theorem isOpen_affineFastDom {m : ℕ} [NeZero m] (N : ℝ) (n : ℕ) :
    IsOpen (affineFastDom m N n) := by
  rw [affineFastDom_def]
  exact (isOpen_affineNablaZero N).inter
    ((isOpen_affineBaseFastDomain (m := m) n).preimage continuous_fst)

end OpenDomains

/-! ## Private Calculus and Linear-Algebra Helpers -/

section Helpers

private abbrev coord (m : ℕ) (i : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i

private abbrev fstCLM (m : ℕ) : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ)

private abbrev sndCLM (m : ℕ) : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ)

private lemma hasFDerivAt_coord {m : ℕ} (i : Fin m) (t : Fin m → ℝ) :
    HasFDerivAt (fun x : Fin m → ℝ ↦ x i) (coord m i) t :=
  (coord m i).hasFDerivAt

private lemma hasFDerivAt_fst_coord {m : ℕ} (i : Fin m) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 i)
      ((coord m i).comp (fstCLM m)) q :=
  (coord m i).hasFDerivAt.comp q hasFDerivAt_fst

private lemma hasFDerivAt_snd_coord {m : ℕ} (i : Fin m) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 i)
      ((coord m i).comp (sndCLM m)) q :=
  (coord m i).hasFDerivAt.comp q hasFDerivAt_snd

private lemma hasFDerivAt_congr_of_nhds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (heq : f =ᶠ[𝓝 x] g) (hg : HasFDerivAt g (fderiv ℝ g x) x) :
    HasFDerivAt f (fderiv ℝ f x) x := by
  have h := hg.congr_of_eventuallyEq heq
  rwa [h.fderiv]

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul : HasFDerivAt (fun y ↦ f y * (g y)⁻¹)
      (f x • ((-(g x ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := hf.fun_mul hinv
  have hfn : (fun y ↦ f y / g y) = (fun y ↦ f y * (g y)⁻¹) := funext fun y ↦ div_eq_mul_inv _ _
  rw [hfn]
  refine hmul.congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

private lemma det_clm_eq_toMatrix' {m : ℕ} (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    L.det = (LinearMap.toMatrix' L.toLinearMap).det :=
  (LinearMap.det_toMatrix' L.toLinearMap).symm

private lemma det_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

private lemma det_upperTriangular_fin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j : Fin m, j < i → M i j = 0) : M.det = ∏ i : Fin m, M i i :=
  (show M.BlockTriangular id from fun i j hij ↦ hM i j hij).det_eq_prod_diag Function.injective_id

private lemma det_lowerTriangular_fin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j : Fin m, i < j → M i j = 0) : M.det = ∏ i : Fin m, M i i :=
  (show M.BlockTriangular OrderDual.toDual from fun i j hij ↦ hM i j hij).det_eq_prod_diag
    OrderDual.toDual.injective

private lemma prod_ite_last {m : ℕ} [NeZero m] (a b : ℝ) :
    ∏ i : Fin m, (if i = affineIdxLast m then a else b) = a * b ^ (m - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (affineIdxLast m)),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  congr 1
  calc
    ∏ x ∈ Finset.univ.erase (affineIdxLast m), (if x = affineIdxLast m then a else b)
      = ∏ _x ∈ Finset.univ.erase (affineIdxLast m), b :=
        Finset.prod_congr rfl fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hx h).elim
    _ = b ^ (Finset.univ.erase (affineIdxLast m)).card := Finset.prod_const _
    _ = b ^ (m - 1) := by simp

private lemma det_prod_blockLowerTri {m : ℕ}
    (L : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)))
    (A B₂ : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (h1 : ∀ p, (L p).1 = A p.1) (h2 : ∀ du, (L (0, du)).2 = B₂ du) :
    L.det = A.det * B₂.det := by
  let e : ((Fin m → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin m ⊕ Fin m → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin m) ℝ ℝ).symm
  let F : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin m ⊕ Fin m → ℝ) :=
    (e : _ →ₗ[ℝ] _) ∘ₗ L.toLinearMap ∘ₗ (e.symm : _ →ₗ[ℝ] _)
  have hesL : ∀ j : Fin m, e.symm (Pi.single (Sum.inl j) 1) = (Pi.single j 1, 0) := fun j ↦
    Prod.ext (funext fun k ↦ by simp [e, Pi.single_apply])
      (funext fun k ↦ by simp [e])
  have hesR : ∀ j : Fin m, e.symm (Pi.single (Sum.inr j) 1) = (0, Pi.single j 1) := fun j ↦
    Prod.ext (funext fun k ↦ by simp [e])
      (funext fun k ↦ by simp [e, Pi.single_apply])
  change LinearMap.det L.toLinearMap =
    LinearMap.det A.toLinearMap * LinearMap.det B₂.toLinearMap
  rw [(LinearMap.det_conj L.toLinearMap e).symm, ← LinearMap.det_toMatrix' F]
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (L (Pi.single j 1, 0)).2 i
  have hM : LinearMap.toMatrix' F = Matrix.fromBlocks (LinearMap.toMatrix' A.toLinearMap) 0 C
      (LinearMap.toMatrix' B₂.toLinearMap) := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change e (L (e.symm (Pi.single (Sum.inl j) 1))) (Sum.inl i) = A (Pi.single j 1) i
        rw [hesL j]
        exact congrFun (h1 (Pi.single j 1, 0)) i
      | inr j =>
        change e (L (e.symm (Pi.single (Sum.inr j) 1))) (Sum.inl i) = 0
        rw [hesR j]
        exact (congrFun (h1 (0, Pi.single j 1)) i).trans (by simp)
    | inr i =>
      cases b with
      | inl j =>
        change e (L (e.symm (Pi.single (Sum.inl j) 1))) (Sum.inr i) = (L (Pi.single j 1, 0)).2 i
        rw [hesL j]; rfl
      | inr j =>
        change e (L (e.symm (Pi.single (Sum.inr j) 1))) (Sum.inr i) = B₂ (Pi.single j 1) i
        rw [hesR j]
        exact congrFun (h2 (Pi.single j 1)) i
  rw [hM, Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix', LinearMap.det_toMatrix']

private def transvection (m : ℕ) (r s : Fin m) (c : ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ if i = r then coord m r + c • coord m s else coord m i

private lemma transvection_apply {m : ℕ} (r s : Fin m) (c : ℝ) (y : Fin m → ℝ) (i : Fin m) :
    transvection m r s c y i = if i = r then y r + c * y s else y i := by
  simp only [transvection, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private lemma det_transvection {m : ℕ} {r s : Fin m} (hrs : r ≠ s) (c : ℝ) :
    (transvection m r s c).det = 1 := by
  have hdiag : ∀ i : Fin m, LinearMap.toMatrix' (transvection m r s c).toLinearMap i i = 1 := by
    intro i
    rw [LinearMap.toMatrix'_apply]
    change transvection m r s c (Pi.single i 1) i = 1
    rw [transvection_apply]
    split_ifs with hi
    · subst hi; simp [Pi.single_eq_of_ne hrs.symm]
    · simp
  rw [det_clm_eq_toMatrix']
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · rw [det_upperTriangular_fin]
    · exact Finset.prod_eq_one fun i _ ↦ hdiag i
    · intro i j hij
      rw [LinearMap.toMatrix'_apply]
      change transvection m r s c (Pi.single j 1) i = 0
      rw [transvection_apply]
      split_ifs with hi
      · have hsj : s ≠ j := (hij.trans_eq hi |>.trans hlt).ne'
        simp [Pi.single_eq_of_ne (hi ▸ hij.ne'), Pi.single_eq_of_ne hsj]
      · exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hij.ne' 1
  · rw [det_lowerTriangular_fin]
    · exact Finset.prod_eq_one fun i _ ↦ hdiag i
    · intro i j hij
      rw [LinearMap.toMatrix'_apply]
      change transvection m r s c (Pi.single j 1) i = 0
      rw [transvection_apply]
      split_ifs with hi
      · have hsj : s ≠ j := (hgt.trans (hi ▸ hij)).ne
        simp [Pi.single_eq_of_ne (hi ▸ hij.ne), Pi.single_eq_of_ne hsj]
      · exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hij.ne 1

end Helpers

/-! ## Base Affine Map Jacobians (Proposition 12.1) -/

section BaseJacobians

private lemma hasFDerivAt_affineBaseStepZero_aux {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht0 : t 0 ≠ 0) :
    ∃ L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ),
      HasFDerivAt (affineBaseStepZero m) L t ∧ L.det = (-1 : ℝ) ^ m / (t 0) ^ (m + 1) := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
    if h : i.1 + 1 < m then
      (t 0)⁻¹ • coord m ⟨i.1 + 1, h⟩ - (t ⟨i.1 + 1, h⟩ / (t 0) ^ 2) • coord m 0
    else (-(1 / (t 0) ^ 2)) • coord m 0
  refine ⟨L, hasFDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
  · simp only [affineBaseStepZero_apply]
    split_ifs with hi
    · exact hasFDerivAt_div_real (hasFDerivAt_coord ⟨i.1 + 1, hi⟩ t) (hasFDerivAt_coord 0 t) ht0
    · have hnum : HasFDerivAt (fun x : Fin m → ℝ ↦ 1 - x 0) (-(coord m 0)) t := by
        simpa using (hasFDerivAt_const (1 : ℝ) t).fun_sub (hasFDerivAt_coord 0 t)
      refine (hasFDerivAt_div_real hnum (hasFDerivAt_coord 0 t) ht0).congr_fderiv ?_
      ext v; simp only [sub_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]; field_simp; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    rw [det_clm_eq_toMatrix', Matrix.det_succ_row _ (Fin.last k)]
    have hrow : ∀ j : Fin (k + 1), j ≠ 0 →
        LinearMap.toMatrix' L.toLinearMap (Fin.last k) j = 0 := fun j hj ↦ by
      rw [LinearMap.toMatrix'_apply]
      change L (Pi.single j 1) (Fin.last k) = 0
      simp [L, Pi.single_eq_of_ne hj.symm]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hrow j hj]) (by simp)]
    have hentry : LinearMap.toMatrix' L.toLinearMap (Fin.last k) 0 = -(1 / (t 0) ^ 2) := by
      rw [LinearMap.toMatrix'_apply]; change L (Pi.single 0 1) (Fin.last k) = _; simp [L]
    have hsub : (LinearMap.toMatrix' L.toLinearMap).submatrix (Fin.last k).succAbove
        (0 : Fin (k + 1)).succAbove = Matrix.diagonal (fun _ : Fin k ↦ (t 0)⁻¹) := by
      ext a b
      rw [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, Matrix.diagonal_apply,
        Fin.succAbove_last, Fin.succAbove_zero]
      change L (Pi.single b.succ 1) a.castSucc = if a = b then (t 0)⁻¹ else 0
      have ha : a.castSucc.1 + 1 < k + 1 := by simp [a.isLt]
      have hidx : (⟨a.castSucc.1 + 1, ha⟩ : Fin (k + 1)) = a.succ := Fin.ext rfl
      have h0ne : (0 : Fin (k + 1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
      simp only [L, ContinuousLinearMap.pi_apply, ha, dite_true, hidx, sub_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_eq_of_ne h0ne, mul_zero, sub_zero]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hentry, hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Fin.val_last, Fin.val_zero, add_zero, Nat.succ_eq_add_one]
    rw [inv_pow, pow_succ, pow_succ, pow_succ]
    field_simp; ring

/-- Differentiability of the base zero branch $T_0^A$ whenever $t_1 \ne 0$. -/
theorem hasFDerivAt_affineBaseStepZero {m : ℕ} [NeZero m] {t : Fin m → ℝ} (ht0 : t 0 ≠ 0) :
    HasFDerivAt (affineBaseStepZero m) (fderiv ℝ (affineBaseStepZero m) t) t := by
  obtain ⟨L, hL, _⟩ := hasFDerivAt_affineBaseStepZero_aux ht0; rwa [hL.fderiv]

/-- Signed Jacobian determinant of $T_0^A$: $\det D T_0^A(t) = (-1)^m / t_1^{m+1}$ for
$t_1 \ne 0$. -/
theorem det_fderiv_affineBaseStepZero {m : ℕ} [NeZero m] {t : Fin m → ℝ} (ht0 : t 0 ≠ 0) :
    (fderiv ℝ (affineBaseStepZero m) t).det = (-1 : ℝ) ^ m / (t 0) ^ (m + 1) := by
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_affineBaseStepZero_aux ht0; rwa [hL.fderiv]

/-- Proposition 12.1 ($T_0^A$ branch): $|\det D T_0^A(t)| = 1 / t_1^{m+1}$ for $t_1 > 0$. -/
theorem abs_det_fderiv_affineBaseStepZero {m : ℕ} [NeZero m] {t : Fin m → ℝ} (ht0 : 0 < t 0) :
    |(fderiv ℝ (affineBaseStepZero m) t).det| = 1 / (t 0) ^ (m + 1) := by
  rw [det_fderiv_affineBaseStepZero ht0.ne', abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (pow_pos ht0 (m + 1))]

private lemma hasFDerivAt_affineBaseStepOne_aux {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (hd : 1 - t (affineIdxLast m) ≠ 0) :
    ∃ L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ),
      HasFDerivAt (affineBaseStepOne m) L t ∧
      L.det = 1 / (1 - t (affineIdxLast m)) ^ (m + 1) := by
  let c : ℝ := 1 - t (affineIdxLast m)
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
    c⁻¹ • coord m i + (t i / c ^ 2) • coord m (affineIdxLast m)
  refine ⟨L, hasFDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
  · have hden : HasFDerivAt (fun x : Fin m → ℝ ↦ 1 - x (affineIdxLast m))
        (-(coord m (affineIdxLast m))) t := by
      simpa using (hasFDerivAt_const (1 : ℝ) t).fun_sub (hasFDerivAt_coord (affineIdxLast m) t)
    refine (hasFDerivAt_div_real (hasFDerivAt_coord i t) hden hd).congr_fderiv ?_
    ext v; simp only [c, add_apply, sub_apply, smul_apply, neg_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · rw [det_clm_eq_toMatrix', det_upperTriangular_fin]
    · have hdiag : ∀ i : Fin m, LinearMap.toMatrix' L.toLinearMap i i =
          if i = affineIdxLast m then c⁻¹ ^ 2 else c⁻¹ := fun i ↦ by
        rw [LinearMap.toMatrix'_apply]; change L (Pi.single i 1) i = _
        simp only [L, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        split_ifs with h
        · rw [h, Pi.single_eq_same, mul_one]
          have hc : c ≠ 0 := hd; dsimp only [c]; field_simp; ring
        · rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero, add_zero]
      simp_rw [hdiag]; rw [prod_ite_last, ← pow_add]
      have hexp : 2 + (m - 1) = m + 1 := by have := NeZero.pos m; omega
      rw [hexp, inv_pow, one_div]
    · intro i j hij
      rw [LinearMap.toMatrix'_apply]; change L (Pi.single j 1) i = 0
      have hne2 : affineIdxLast m ≠ j := by
        intro heq; rw [← heq] at hij
        have := i.isLt; change (affineIdxLast m).1 < i.1 at hij; simp at hij; omega
      simp [L, Pi.single_eq_of_ne hij.ne', Pi.single_eq_of_ne hne2]

/-- Differentiability of the base one branch $T_1^A$ whenever $1 - t_m \ne 0$. -/
theorem hasFDerivAt_affineBaseStepOne {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (hd : 1 - t (affineIdxLast m) ≠ 0) :
    HasFDerivAt (affineBaseStepOne m) (fderiv ℝ (affineBaseStepOne m) t) t := by
  obtain ⟨L, hL, _⟩ := hasFDerivAt_affineBaseStepOne_aux hd; rwa [hL.fderiv]

/-- Proposition 12.1 ($T_1^A$ branch, signed): $\det D T_1^A(t) = 1 / (1 - t_m)^{m+1}$ for
$1 - t_m \ne 0$. -/
theorem det_fderiv_affineBaseStepOne {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (hd : 1 - t (affineIdxLast m) ≠ 0) :
    (fderiv ℝ (affineBaseStepOne m) t).det = 1 / (1 - t (affineIdxLast m)) ^ (m + 1) := by
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_affineBaseStepOne_aux hd; rwa [hL.fderiv]

/-- Proposition 12.1 ($T_1^A$ branch): $|\det D T_1^A(t)| = 1 / (1 - t_m)^{m+1}$ for
$t_m < 1$. -/
theorem abs_det_fderiv_affineBaseStepOne {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t (affineIdxLast m) < 1) :
    |(fderiv ℝ (affineBaseStepOne m) t).det| = 1 / (1 - t (affineIdxLast m)) ^ (m + 1) := by
  have hd : 0 < 1 - t (affineIdxLast m) := sub_pos.mpr ht
  rw [det_fderiv_affineBaseStepOne hd.ne', abs_of_pos (div_pos one_pos (pow_pos hd (m + 1)))]

private lemma last_ne_prev {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    affineIdxLast m ≠ (⟨m - 2, by omega⟩ : Fin m) := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private lemma affineBaseFastStep_eq_shear_comp {m : ℕ} [NeZero m] (hm : 2 ≤ m) (n : ℕ) :
    affineBaseFastStep m n =
      transvection m (affineIdxLast m) ⟨m - 2, by omega⟩ (-(n : ℝ)) ∘ affineBaseStepZero m := by
  funext t; ext i
  rw [Function.comp_apply, transvection_apply, affineBaseFastStep_apply]
  by_cases hi : i = affineIdxLast m
  · subst hi
    have hnot : ¬ (affineIdxLast m).1 + 1 < m := by simp; omega
    have hp : (⟨m - 2, by omega⟩ : Fin m).1 + 1 < m := by simp; omega
    have hidx : (⟨(⟨m - 2, by omega⟩ : Fin m).1 + 1, hp⟩ : Fin m) = affineIdxLast m :=
      Fin.ext (by simp; omega)
    rw [dite_eq_right hnot, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, affineBaseStepZero_last,
      affineBaseStepZero_apply, dite_eq_left hp, hidx]
    ring
  · have hlt : i.1 + 1 < m := by
      have := i.isLt; have hne : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext (by simp [h]))
      omega
    rw [dite_eq_left hlt, ite_eq_right_iff.mpr fun h ↦ (hi h).elim, affineBaseStepZero_apply,
      dite_eq_left hlt]

private lemma affineBaseFastStep_one_eventuallyEq {n : ℕ} {t : Fin 1 → ℝ} (ht0 : t 0 ≠ 0) :
    affineBaseFastStep 1 n =ᶠ[𝓝 t] fun x ↦ affineBaseStepZero 1 x - fun _ ↦ (n : ℝ) := by
  refine Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨{x : Fin 1 → ℝ | x 0 ≠ 0}, (isOpen_ne.preimage (continuous_apply 0)).mem_nhds ht0, ?_⟩
  intro x hx; ext i
  rw [Subsingleton.elim i 0, affineBaseFastStep_one_apply]; dsimp only
  rw [Pi.sub_apply, affineBaseStepZero_apply]
  have h0 : ¬ (0 : Fin 1).1 + 1 < 1 := by simp
  have hx0 : x 0 ≠ 0 := hx
  simp only [h0, dite_false]; field_simp; ring

private lemma hasFDerivAt_affineBaseFastStep_aux {m : ℕ} [NeZero m] (n : ℕ) {t : Fin m → ℝ}
    (ht0 : t 0 ≠ 0) :
    HasFDerivAt (affineBaseFastStep m n) (fderiv ℝ (affineBaseFastStep m n) t) t ∧
      (fderiv ℝ (affineBaseFastStep m n) t).det = (-1 : ℝ) ^ m / (t 0) ^ (m + 1) := by
  by_cases hm : 2 ≤ m
  · let S := transvection m (affineIdxLast m) ⟨m - 2, by omega⟩ (-(n : ℝ))
    have h := S.hasFDerivAt.comp t (hasFDerivAt_affineBaseStepZero ht0)
    rw [← affineBaseFastStep_eq_shear_comp hm n] at h
    refine ⟨by rwa [h.fderiv], ?_⟩
    rw [h.fderiv, det_clm_comp, det_transvection (last_ne_prev hm), one_mul,
      det_fderiv_affineBaseStepZero ht0]
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1
    have h := ((hasFDerivAt_affineBaseStepZero ht0).fun_sub
      (hasFDerivAt_const (fun _ : Fin 1 ↦ (n : ℝ)) t)).congr_of_eventuallyEq
      (affineBaseFastStep_one_eventuallyEq ht0)
    exact ⟨by rwa [h.fderiv], by rw [h.fderiv, sub_zero, det_fderiv_affineBaseStepZero ht0]⟩

/-- Differentiability of the base fast branch $G_n^A$ whenever $t_1 \ne 0$. -/
theorem hasFDerivAt_affineBaseFastStep {m : ℕ} [NeZero m] (n : ℕ) {t : Fin m → ℝ}
    (ht0 : t 0 ≠ 0) :
    HasFDerivAt (affineBaseFastStep m n) (fderiv ℝ (affineBaseFastStep m n) t) t :=
  (hasFDerivAt_affineBaseFastStep_aux n ht0).1

/-- Signed Jacobian determinant of $G_n^A$: $\det D G_n^A(t) = (-1)^m / t_1^{m+1}$ for
$t_1 \ne 0$. -/
theorem det_fderiv_affineBaseFastStep {m : ℕ} [NeZero m] (n : ℕ) {t : Fin m → ℝ}
    (ht0 : t 0 ≠ 0) :
    (fderiv ℝ (affineBaseFastStep m n) t).det = (-1 : ℝ) ^ m / (t 0) ^ (m + 1) :=
  (hasFDerivAt_affineBaseFastStep_aux n ht0).2

/-- Proposition 12.1 ($G_n^A$ branch): $|\det D G_n^A(t)| = 1 / t_1^{m+1}$ for $t_1 > 0$. -/
theorem abs_det_fderiv_affineBaseFastStep {m : ℕ} [NeZero m] (n : ℕ) {t : Fin m → ℝ}
    (ht0 : 0 < t 0) :
    |(fderiv ℝ (affineBaseFastStep m n) t).det| = 1 / (t 0) ^ (m + 1) := by
  rw [det_fderiv_affineBaseFastStep n ht0.ne', abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (pow_pos ht0 (m + 1))]

private lemma affineBaseTriMap_eventuallyEq_zero {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexZero m) : affineBaseTriMap m =ᶠ[𝓝 t] affineBaseStepZero m :=
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨affineSimplexZero m, isOpen_affineSimplexZero.mem_nhds ht,
      fun _ hx ↦ affineBaseTriMap_eq_affineBaseStepZero_of_mem hx⟩

private lemma affineBaseTriMap_eventuallyEq_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexOne m) : affineBaseTriMap m =ᶠ[𝓝 t] affineBaseStepOne m :=
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨affineSimplexOne m, isOpen_affineSimplexOne.mem_nhds ht,
      fun _ hx ↦ affineBaseTriMap_eq_affineBaseStepOne_of_mem hx⟩

private lemma affineBaseFastMap_eventuallyEq {m : ℕ} [NeZero m] {n : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ affineBaseFastDomain m n) : affineBaseFastMap m =ᶠ[𝓝 t] affineBaseFastStep m n :=
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨affineBaseFastDomain m n, (isOpen_affineBaseFastDomain n).mem_nhds ht,
      fun _ hx ↦ affineBaseFastMap_eq_step_of_mem hx⟩

/-- Differentiability of `affineBaseTriMap m` on `affineSimplexZero m`. -/
theorem hasFDerivAt_affineBaseTriMap_zero {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexZero m) :
    HasFDerivAt (affineBaseTriMap m) (fderiv ℝ (affineBaseTriMap m) t) t :=
  hasFDerivAt_congr_of_nhds (affineBaseTriMap_eventuallyEq_zero ht)
    (hasFDerivAt_affineBaseStepZero (affineSimplex_pos ht.1 0).ne')

/-- Signed Jacobian determinant of $T^A$ on $\triangle_0^A$:
$\det D T^A(t) = (-1)^m / t_1^{m+1}$. -/
theorem det_fderiv_affineBaseTriMap_zero {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexZero m) :
    (fderiv ℝ (affineBaseTriMap m) t).det = (-1 : ℝ) ^ m / (t 0) ^ (m + 1) := by
  rw [(affineBaseTriMap_eventuallyEq_zero ht).fderiv_eq,
    det_fderiv_affineBaseStepZero (affineSimplex_pos ht.1 0).ne']

/-- Proposition 12.1 ($T^A$ on $\triangle_0^A$): $|\det D T^A(t)| = 1 / t_1^{m+1}$. -/
theorem abs_det_fderiv_affineBaseTriMap_zero {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexZero m) :
    |(fderiv ℝ (affineBaseTriMap m) t).det| = 1 / (t 0) ^ (m + 1) := by
  rw [(affineBaseTriMap_eventuallyEq_zero ht).fderiv_eq,
    abs_det_fderiv_affineBaseStepZero (affineSimplex_pos ht.1 0)]

/-- Differentiability of `affineBaseTriMap m` on `affineSimplexOne m`. -/
theorem hasFDerivAt_affineBaseTriMap_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexOne m) :
    HasFDerivAt (affineBaseTriMap m) (fderiv ℝ (affineBaseTriMap m) t) t :=
  hasFDerivAt_congr_of_nhds (affineBaseTriMap_eventuallyEq_one ht)
    (hasFDerivAt_affineBaseStepOne (sub_pos.mpr (affineSimplex_lt_one ht.1 _)).ne')

/-- Signed Jacobian determinant of $T^A$ on $\triangle_1^A$:
$\det D T^A(t) = 1 / (1 - t_m)^{m+1}$. -/
theorem det_fderiv_affineBaseTriMap_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexOne m) :
    (fderiv ℝ (affineBaseTriMap m) t).det = 1 / (1 - t (affineIdxLast m)) ^ (m + 1) := by
  rw [(affineBaseTriMap_eventuallyEq_one ht).fderiv_eq,
    det_fderiv_affineBaseStepOne (sub_pos.mpr (affineSimplex_lt_one ht.1 _)).ne']

/-- Proposition 12.1 ($T^A$ on $\triangle_1^A$): $|\det D T^A(t)| = 1 / (1 - t_m)^{m+1}$. -/
theorem abs_det_fderiv_affineBaseTriMap_one {m : ℕ} [NeZero m] {t : Fin m → ℝ}
    (ht : t ∈ affineSimplexOne m) :
    |(fderiv ℝ (affineBaseTriMap m) t).det| = 1 / (1 - t (affineIdxLast m)) ^ (m + 1) := by
  rw [(affineBaseTriMap_eventuallyEq_one ht).fderiv_eq,
    abs_det_fderiv_affineBaseStepOne (affineSimplex_lt_one ht.1 _)]

/-- Differentiability of `affineBaseFastMap m` on `affineBaseFastDomain m n`. -/
theorem hasFDerivAt_affineBaseFastMap {m : ℕ} [NeZero m] {n : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ affineBaseFastDomain m n) :
    HasFDerivAt (affineBaseFastMap m) (fderiv ℝ (affineBaseFastMap m) t) t :=
  hasFDerivAt_congr_of_nhds (affineBaseFastMap_eventuallyEq ht)
    (hasFDerivAt_affineBaseFastStep n
      (affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht).1 0).ne')

/-- Signed Jacobian determinant of $G^A$ on $\mathrm{Domain}(G_n^A)$:
$\det D G^A(t) = (-1)^m / t_1^{m+1}$. -/
theorem det_fderiv_affineBaseFastMap {m : ℕ} [NeZero m] {n : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ affineBaseFastDomain m n) :
    (fderiv ℝ (affineBaseFastMap m) t).det = (-1 : ℝ) ^ m / (t 0) ^ (m + 1) := by
  rw [(affineBaseFastMap_eventuallyEq ht).fderiv_eq,
    det_fderiv_affineBaseFastStep n
      (affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht).1 0).ne']

/-- Proposition 12.1 ($G^A$ on $\mathrm{Domain}(G_n^A)$): $|\det D G^A(t)| = 1 / t_1^{m+1}$. -/
theorem abs_det_fderiv_affineBaseFastMap {m : ℕ} [NeZero m] {n : ℕ} {t : Fin m → ℝ}
    (ht : t ∈ affineBaseFastDomain m n) :
    |(fderiv ℝ (affineBaseFastMap m) t).det| = 1 / (t 0) ^ (m + 1) := by
  rw [(affineBaseFastMap_eventuallyEq ht).fderiv_eq,
    abs_det_fderiv_affineBaseFastStep n
      (affineSimplex_pos (mem_affineBaseFastDomain_iff.mp ht).1 0)]

/-- Sign counterexample witness for Proposition 12.1: at $m = 1$ and
$t = (3/4) \in \triangle_0^A(1) \cap \mathrm{Domain}(G_0^A)$, the signed Jacobian determinants of
$T_0^A$, $T^A$, and $G^A$ equal $-1 / t_1^2 = -16/9 < 0$, contradicting $\det = 1 / t_1^2$. -/
theorem affineBaseStepZero_jacobian_sign_counterexample :
    let t : Fin 1 → ℝ := fun _ ↦ 3 / 4
    t ∈ affineSimplexZero 1 ∧ t ∈ affineBaseFastDomain 1 0 ∧
      (fderiv ℝ (affineBaseStepZero 1) t).det = -(1 / (t 0) ^ 2) ∧
      (fderiv ℝ (affineBaseTriMap 1) t).det ≠ 1 / (t 0) ^ 2 ∧
      (fderiv ℝ (affineBaseFastMap 1) t).det ≠ 1 / (t 0) ^ 2 := by
  intro t
  have hsimp : t ∈ affineSimplex 1 := by
    rw [mem_affineSimplex_iff_succ]
    exact ⟨by norm_num [t], fun i hi ↦ by have := i.isLt; omega, by norm_num [t]⟩
  have hz : t ∈ affineSimplexZero 1 := ⟨hsimp, by norm_num [t]⟩
  have hf : t ∈ affineBaseFastDomain 1 0 :=
    mem_affineBaseFastDomain_iff.mpr ⟨hsimp, by norm_num [t], by norm_num [t]⟩
  have h0 : (fderiv ℝ (affineBaseStepZero 1) t).det = -(1 / (t 0) ^ 2) := by
    rw [det_fderiv_affineBaseStepZero (by norm_num [t])]; ring
  have htri : (fderiv ℝ (affineBaseTriMap 1) t).det = -(1 / (t 0) ^ 2) := by
    rw [(affineBaseTriMap_eventuallyEq_zero hz).fderiv_eq, h0]
  have hfast : (fderiv ℝ (affineBaseFastMap 1) t).det = -(1 / (t 0) ^ 2) := by
    rw [(affineBaseFastMap_eventuallyEq hf).fderiv_eq,
      det_fderiv_affineBaseFastStep 0 (by norm_num [t])]; ring
  refine ⟨hz, hf, h0, ?_, ?_⟩ <;> [rw [htri]; rw [hfast]] <;> norm_num [t]

end BaseJacobians

/-! ## Natural Extension Jacobians (Theorem 12.3) -/

section ExtendedJacobians

private lemma hasFDerivAt_affineInner {m : ℕ} (N : ℝ) (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ N - ∑ j, p.1 j * p.2 j)
      (-(∑ j : Fin m,
        (q.1 j • (coord m j).comp (sndCLM m) + q.2 j • (coord m j).comp (fstCLM m)))) q := by
  have hsum : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ∑ j, p.1 j * p.2 j)
      (∑ j : Fin m,
        (q.1 j • (coord m j).comp (sndCLM m) + q.2 j • (coord m j).comp (fstCLM m))) q :=
    HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_fst_coord j q).fun_mul (hasFDerivAt_snd_coord j q)
  simpa using (hasFDerivAt_const N q).fun_sub hsum

private lemma hasFDerivAt_affineStepZero_aux {m : ℕ} [NeZero m] (N : ℝ)
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    ∃ L : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)),
      HasFDerivAt (affineStepZero m N) L q ∧ L.det = 1 := by
  have h1 : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ affineBaseStepZero m p.1)
      ((fderiv ℝ (affineBaseStepZero m) q.1).comp (fstCLM m)) q :=
    (hasFDerivAt_affineBaseStepZero hq).comp q hasFDerivAt_fst
  have h2coord : ∀ i : Fin m, ∃ D : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt (fun p ↦ (affineStepZero m N p).2 i) D q ∧
      ∀ du : Fin m → ℝ, D (0, du) =
        if hi : i.1 + 1 < m then q.1 0 * du ⟨i.1 + 1, hi⟩
        else -(q.1 0 * ∑ j, q.1 j * du j) := fun i ↦ by
    simp only [affineStepZero_snd_apply]
    split_ifs with hi
    · exact ⟨_, (hasFDerivAt_fst_coord 0 q).fun_mul (hasFDerivAt_snd_coord ⟨i.1 + 1, hi⟩ q),
        fun du ↦ by simp⟩
    · exact ⟨_, (hasFDerivAt_fst_coord 0 q).fun_mul (hasFDerivAt_affineInner N q),
        fun du ↦ by simp⟩
  choose D hD hD0 using h2coord
  let L := ((fderiv ℝ (affineBaseStepZero m) q.1).comp (fstCLM m)).prod (ContinuousLinearMap.pi D)
  let B₂ : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
    if hi : i.1 + 1 < m then q.1 0 • coord m ⟨i.1 + 1, hi⟩
    else -(q.1 0 • ∑ j : Fin m, q.1 j • coord m j)
  have hB2_det : B₂.det = (-1 : ℝ) ^ m * (q.1 0) ^ (m + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    rw [det_clm_eq_toMatrix', Matrix.det_succ_column_zero]
    have hcol : ∀ i : Fin (k + 1), i ≠ Fin.last k →
        LinearMap.toMatrix' B₂.toLinearMap i 0 = 0 := fun i hi ↦ by
      have hlt : i.1 < k := by
        have := i.isLt; have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h); omega
      rw [LinearMap.toMatrix'_apply]; change B₂ (Pi.single 0 1) i = 0
      simp [B₂, hlt]
    rw [Finset.sum_eq_single (Fin.last k) (fun i _ hi ↦ by simp [hcol i hi]) (by simp)]
    have hentry : LinearMap.toMatrix' B₂.toLinearMap (Fin.last k) 0 = -(q.1 0) ^ 2 := by
      rw [LinearMap.toMatrix'_apply]; change B₂ (Pi.single 0 1) (Fin.last k) = _
      have hnot : ¬ (Fin.last k).1 + 1 < k + 1 := by simp
      simp only [B₂, ContinuousLinearMap.pi_apply, hnot, dite_false, neg_apply, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp; ring
    have hsub : (LinearMap.toMatrix' B₂.toLinearMap).submatrix (Fin.last k).succAbove Fin.succ =
        Matrix.diagonal (fun _ : Fin k ↦ q.1 0) := by
      ext a b
      rw [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, Matrix.diagonal_apply,
        Fin.succAbove_last]
      change B₂ (Pi.single b.succ 1) a.castSucc = if a = b then q.1 0 else 0
      have ha : a.castSucc.1 + 1 < k + 1 := by simp [a.isLt]
      have hidx : (⟨a.castSucc.1 + 1, ha⟩ : Fin (k + 1)) = a.succ := Fin.ext rfl
      simp only [B₂, ContinuousLinearMap.pi_apply, ha, dite_true, hidx, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hentry, hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Fin.val_last, Nat.succ_eq_add_one, pow_succ]; ring
  refine ⟨L, h1.prodMk (hasFDerivAt_pi.mpr hD), ?_⟩
  rw [det_prod_blockLowerTri L (fderiv ℝ (affineBaseStepZero m) q.1) B₂ (fun _ ↦ rfl)
    (fun du ↦ funext fun i ↦ by
      simp only [L, B₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, hD0]
      split_ifs <;> simp [Finset.mul_sum]),
    det_fderiv_affineBaseStepZero hq, hB2_det]
  have hpow : (q.1 0) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : ℝ) ^ m / q.1 0 ^ (m + 1) * ((-1 : ℝ) ^ m * q.1 0 ^ (m + 1))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (q.1 0 ^ (m + 1) / q.1 0 ^ (m + 1)) := by ring
    _ = 1 := by rw [hsign, div_self hpow, mul_one]

/-- Differentiability of the extended zero branch $\tilde{T}_0^A$ whenever $t_1 \ne 0$. -/
theorem hasFDerivAt_affineStepZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    HasFDerivAt (affineStepZero m N) (fderiv ℝ (affineStepZero m N) q) q := by
  obtain ⟨L, hL, _⟩ := hasFDerivAt_affineStepZero_aux N hq; rwa [hL.fderiv]

/-- Theorem 12.3 ($\tilde{T}_0^A$, signed): $\det D \tilde{T}_0^A(q) = 1$ whenever $t_1 \ne 0$. -/
theorem det_fderiv_affineStepZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    (fderiv ℝ (affineStepZero m N) q).det = 1 := by
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_affineStepZero_aux N hq; rwa [hL.fderiv]

/-- Theorem 12.3 ($\tilde{T}_0^A$): $|\det D \tilde{T}_0^A(q)| = 1$ whenever $t_1 \ne 0$. -/
theorem abs_det_fderiv_affineStepZero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    |(fderiv ℝ (affineStepZero m N) q).det| = 1 := by
  rw [det_fderiv_affineStepZero hq, abs_one]

private lemma hasFDerivAt_affineStepOne_aux {m : ℕ} [NeZero m] (N : ℝ)
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hd : 1 - q.1 (affineIdxLast m) ≠ 0) :
    ∃ L : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)),
      HasFDerivAt (affineStepOne m N) L q ∧ L.det = 1 := by
  let c : ℝ := 1 - q.1 (affineIdxLast m)
  have h1 : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ affineBaseStepOne m p.1)
      ((fderiv ℝ (affineBaseStepOne m) q.1).comp (fstCLM m)) q :=
    (hasFDerivAt_affineBaseStepOne hd).comp q hasFDerivAt_fst
  have hc : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ 1 - p.1 (affineIdxLast m))
      (-((coord m (affineIdxLast m)).comp (fstCLM m))) q := by
    simpa using (hasFDerivAt_const (1 : ℝ) q).fun_sub (hasFDerivAt_fst_coord (affineIdxLast m) q)
  have h2coord : ∀ i : Fin m, ∃ D : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt (fun p ↦ (affineStepOne m N p).2 i) D q ∧
      ∀ du : Fin m → ℝ, D (0, du) =
        if i = affineIdxLast m then c * (du (affineIdxLast m) - ∑ j, q.1 j * du j)
        else c * du i := fun i ↦ by
    simp only [affineStepOne_snd_apply]
    split_ifs with hi
    · have hinner : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
          N + p.2 (affineIdxLast m) - ∑ j, p.1 j * p.2 j) _ q :=
        ((hasFDerivAt_snd_coord (affineIdxLast m) q).fun_add
          (hasFDerivAt_affineInner N q)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p ↦ by ring)
      exact ⟨_, hc.fun_mul hinner, fun du ↦ by simp [c]; ring⟩
    · exact ⟨_, hc.fun_mul (hasFDerivAt_snd_coord i q), fun du ↦ by simp [c]⟩
  choose D hD hD0 using h2coord
  let L := ((fderiv ℝ (affineBaseStepOne m) q.1).comp (fstCLM m)).prod (ContinuousLinearMap.pi D)
  let B₂ : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
    if i = affineIdxLast m then
      c • (coord m (affineIdxLast m) - ∑ j : Fin m, q.1 j • coord m j)
    else c • coord m i
  have hB2_det : B₂.det = c ^ (m + 1) := by
    rw [det_clm_eq_toMatrix', det_lowerTriangular_fin]
    · have hdiag : ∀ i : Fin m, LinearMap.toMatrix' B₂.toLinearMap i i =
          if i = affineIdxLast m then c ^ 2 else c := fun i ↦ by
        rw [LinearMap.toMatrix'_apply]; change B₂ (Pi.single i 1) i = _
        simp only [B₂, ContinuousLinearMap.pi_apply]
        split_ifs with hi
        · simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, FunLike.coe_sum,
            Finset.sum_apply, smul_eq_mul, hi, Pi.single_eq_same]
          rw [Finset.sum_eq_single (affineIdxLast m)
            (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
          simp [c]; ring
        · simp
      simp_rw [hdiag]; rw [prod_ite_last, ← pow_add]
      have hexp : 2 + (m - 1) = m + 1 := by have := NeZero.pos m; omega
      rw [hexp]
    · intro i j hij
      rw [LinearMap.toMatrix'_apply]; change B₂ (Pi.single j 1) i = 0
      have hne : i ≠ affineIdxLast m := by
        intro heq; rw [heq] at hij
        have := j.isLt; change (affineIdxLast m).1 < j.1 at hij; simp at hij; omega
      simp [B₂, hne, Pi.single_eq_of_ne hij.ne]
  refine ⟨L, h1.prodMk (hasFDerivAt_pi.mpr hD), ?_⟩
  rw [det_prod_blockLowerTri L (fderiv ℝ (affineBaseStepOne m) q.1) B₂ (fun _ ↦ rfl)
    (fun du ↦ funext fun i ↦ by
      simp only [L, B₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, hD0]
      split_ifs <;> simp),
    det_fderiv_affineBaseStepOne hd, hB2_det]
  exact one_div_mul_cancel (pow_ne_zero (m + 1) hd)

/-- Differentiability of the extended one branch $\tilde{T}_1^A$ whenever $1 - t_m \ne 0$. -/
theorem hasFDerivAt_affineStepOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hd : 1 - q.1 (affineIdxLast m) ≠ 0) :
    HasFDerivAt (affineStepOne m N) (fderiv ℝ (affineStepOne m N) q) q := by
  obtain ⟨L, hL, _⟩ := hasFDerivAt_affineStepOne_aux N hd; rwa [hL.fderiv]

/-- Theorem 12.3 ($\tilde{T}_1^A$, signed): $\det D \tilde{T}_1^A(q) = 1$ whenever
$1 - t_m \ne 0$. -/
theorem det_fderiv_affineStepOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hd : 1 - q.1 (affineIdxLast m) ≠ 0) :
    (fderiv ℝ (affineStepOne m N) q).det = 1 := by
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_affineStepOne_aux N hd; rwa [hL.fderiv]

/-- Theorem 12.3 ($\tilde{T}_1^A$): $|\det D \tilde{T}_1^A(q)| = 1$ whenever $1 - t_m \ne 0$. -/
theorem abs_det_fderiv_affineStepOne {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hd : 1 - q.1 (affineIdxLast m) ≠ 0) :
    |(fderiv ℝ (affineStepOne m N) q).det| = 1 := by
  rw [det_fderiv_affineStepOne hd, abs_one]

private lemma affineFastStep_eq_shear_comp {m : ℕ} [NeZero m] (hm : 2 ≤ m) (N : ℝ) (n : ℕ) :
    affineFastStep m N n =
      ((transvection m (affineIdxLast m) ⟨m - 2, by omega⟩ (-(n : ℝ))).prodMap
        (transvection m ⟨m - 2, by omega⟩ (affineIdxLast m) (n : ℝ))) ∘ affineStepZero m N := by
  funext q
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · change (affineFastStep m N n q).1 =
      transvection m (affineIdxLast m) ⟨m - 2, by omega⟩ (-(n : ℝ)) (affineStepZero m N q).1
    rw [affineFastStep_fst, affineStepZero_fst]
    exact congrFun (affineBaseFastStep_eq_shear_comp hm n) q.1
  · change (affineFastStep m N n q).2 i =
      transvection m ⟨m - 2, by omega⟩ (affineIdxLast m) (n : ℝ) (affineStepZero m N q).2 i
    rw [transvection_apply]
    by_cases hprev : i = (⟨m - 2, by omega⟩ : Fin m)
    · subst hprev
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, affineFastStep_snd_prev_of_two_le m N n q hm]
      have hp : (⟨m - 2, by omega⟩ : Fin m).1 + 1 < m := by simp; omega
      have hidx : (⟨(⟨m - 2, by omega⟩ : Fin m).1 + 1, hp⟩ : Fin m) = affineIdxLast m :=
        Fin.ext (by simp; omega)
      have hnot : ¬ (affineIdxLast m).1 + 1 < m := by simp; omega
      simp only [affineStepZero_snd_apply, hp, dite_true, hidx, hnot, dite_false]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hprev h).elim]
      by_cases hlast : i = affineIdxLast m
      · subst hlast
        have hnot : ¬ (affineIdxLast m).1 + 1 < m := by simp; omega
        simp only [affineFastStep_snd_last, affineStepZero_snd_apply, hnot, dite_false]
      · have hlt2 : i.1 + 2 < m := by
          have := i.isLt
          have h1 : i.1 ≠ m - 2 := fun h ↦ hprev (Fin.ext h)
          have h2 : i.1 ≠ m - 1 := fun h ↦ hlast (Fin.ext (by simp [h]))
          omega
        rw [affineFastStep_snd_of_lt_sub_two m N n q hlt2, affineStepZero_snd_apply,
          dite_eq_left (by omega)]

private lemma affineFastStep_one_eventuallyEq (N : ℝ) (n : ℕ) {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)}
    (hq : q.1 0 ≠ 0) :
    affineFastStep 1 N n =ᶠ[𝓝 q] fun p ↦ affineStepZero 1 N p - (fun _ ↦ (n : ℝ), 0) := by
  refine Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨{p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.1 0 ≠ 0},
      (isOpen_ne.preimage ((continuous_apply 0).comp continuous_fst)).mem_nhds hq, ?_⟩
  intro p hp
  have hp0 : p.1 0 ≠ 0 := hp
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [Subsingleton.elim i 0, affineFastStep_one_apply]
    simp only [Prod.fst_sub, Pi.sub_apply, affineStepZero_fst, affineBaseStepZero_apply]
    have h0 : ¬ (0 : Fin 1).1 + 1 < 1 := by simp
    simp only [h0, dite_false]; field_simp; ring
  · rw [Subsingleton.elim i 0, affineFastStep_one_apply]
    simp [affineStepZero_snd_apply]

private lemma hasFDerivAt_affineFastStep_aux {m : ℕ} [NeZero m] {N : ℝ} (n : ℕ)
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    HasFDerivAt (affineFastStep m N n) (fderiv ℝ (affineFastStep m N n) q) q ∧
      (fderiv ℝ (affineFastStep m N n) q).det = 1 := by
  by_cases hm : 2 ≤ m
  · let S₁ := transvection m (affineIdxLast m) ⟨m - 2, by omega⟩ (-(n : ℝ))
    let S₂ := transvection m ⟨m - 2, by omega⟩ (affineIdxLast m) (n : ℝ)
    let S := S₁.prodMap S₂
    have hS : S.det = 1 := by
      rw [det_prod_blockLowerTri S S₁ S₂ (fun _ ↦ rfl) (fun _ ↦ rfl),
        det_transvection (last_ne_prev hm), det_transvection (last_ne_prev hm).symm, mul_one]
    have h := S.hasFDerivAt.comp q (hasFDerivAt_affineStepZero (N := N) hq)
    rw [← affineFastStep_eq_shear_comp hm N n] at h
    exact ⟨by rwa [h.fderiv], by rw [h.fderiv, det_clm_comp, hS, one_mul,
      det_fderiv_affineStepZero (N := N) hq]⟩
  · have hm1 : m = 1 := by have := NeZero.pos m; omega
    subst hm1
    have h := ((hasFDerivAt_affineStepZero (N := N) hq).fun_sub
      (hasFDerivAt_const ((fun _ : Fin 1 ↦ (n : ℝ)), (0 : Fin 1 → ℝ)) q)).congr_of_eventuallyEq
      (affineFastStep_one_eventuallyEq N n hq)
    exact ⟨by rwa [h.fderiv], by rw [h.fderiv, sub_zero, det_fderiv_affineStepZero (N := N) hq]⟩

/-- Differentiability of the extended fast branch $\tilde{G}_n^A$ whenever $t_1 \ne 0$. -/
theorem hasFDerivAt_affineFastStep {m : ℕ} [NeZero m] {N : ℝ} (n : ℕ)
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    HasFDerivAt (affineFastStep m N n) (fderiv ℝ (affineFastStep m N n) q) q :=
  (hasFDerivAt_affineFastStep_aux n hq).1

/-- Theorem 12.3 ($\tilde{G}_n^A$, signed): $\det D \tilde{G}_n^A(q) = 1$ whenever
$t_1 \ne 0$. -/
theorem det_fderiv_affineFastStep {m : ℕ} [NeZero m] {N : ℝ} (n : ℕ)
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    (fderiv ℝ (affineFastStep m N n) q).det = 1 :=
  (hasFDerivAt_affineFastStep_aux n hq).2

/-- Theorem 12.3 ($\tilde{G}_n^A$): $|\det D \tilde{G}_n^A(q)| = 1$ whenever $t_1 \ne 0$. -/
theorem abs_det_fderiv_affineFastStep {m : ℕ} [NeZero m] {N : ℝ} (n : ℕ)
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q.1 0 ≠ 0) :
    |(fderiv ℝ (affineFastStep m N n) q).det| = 1 := by
  rw [det_fderiv_affineFastStep n hq, abs_one]

private lemma affineTriMap_eventuallyEq_zero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N) :
    affineTriMap m N =ᶠ[𝓝 q] affineStepZero m N :=
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨affineTriZero m N, (isOpen_affineTriZero N).mem_nhds hq,
      fun _ hx ↦ affineTriMap_eq_affineStepZero_of_mem hx⟩

private lemma affineTriMap_eventuallyEq_one {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriOne m N) :
    affineTriMap m N =ᶠ[𝓝 q] affineStepOne m N :=
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨affineTriOne m N, (isOpen_affineTriOne N).mem_nhds hq,
      fun _ hx ↦ affineTriMap_eq_affineStepOne_of_mem hx⟩

private lemma affineFastMap_eventuallyEq {m : ℕ} [NeZero m] {N : ℝ} {n : ℕ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineFastDom m N n) :
    affineFastMap m N =ᶠ[𝓝 q] affineFastStep m N n :=
  Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨affineFastDom m N n, (isOpen_affineFastDom N n).mem_nhds hq,
      fun _ hx ↦ affineFastMap_eq_step_of_mem hx⟩

/-- Differentiability of `affineTriMap m N` on `affineTriZero m N`. -/
theorem hasFDerivAt_affineTriMap_zero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N) :
    HasFDerivAt (affineTriMap m N) (fderiv ℝ (affineTriMap m N) q) q :=
  hasFDerivAt_congr_of_nhds (affineTriMap_eventuallyEq_zero hq)
    (hasFDerivAt_affineStepZero (affineSimplex_pos hq.1.1 0).ne')

/-- Theorem 12.3 ($\tilde{T}^A$ on $\tilde{\triangle}_0^A$): $|\det D \tilde{T}^A(q)| = 1$. -/
theorem abs_det_fderiv_affineTriMap_zero {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriZero m N) :
    |(fderiv ℝ (affineTriMap m N) q).det| = 1 := by
  rw [(affineTriMap_eventuallyEq_zero hq).fderiv_eq,
    abs_det_fderiv_affineStepZero (affineSimplex_pos hq.1.1 0).ne']

/-- Differentiability of `affineTriMap m N` on `affineTriOne m N`. -/
theorem hasFDerivAt_affineTriMap_one {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriOne m N) :
    HasFDerivAt (affineTriMap m N) (fderiv ℝ (affineTriMap m N) q) q :=
  hasFDerivAt_congr_of_nhds (affineTriMap_eventuallyEq_one hq)
    (hasFDerivAt_affineStepOne (sub_pos.mpr (affineSimplex_lt_one hq.1.1 _)).ne')

/-- Theorem 12.3 ($\tilde{T}^A$ on $\tilde{\triangle}_1^A$): $|\det D \tilde{T}^A(q)| = 1$. -/
theorem abs_det_fderiv_affineTriMap_one {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriOne m N) :
    |(fderiv ℝ (affineTriMap m N) q).det| = 1 := by
  rw [(affineTriMap_eventuallyEq_one hq).fderiv_eq,
    abs_det_fderiv_affineStepOne (sub_pos.mpr (affineSimplex_lt_one hq.1.1 _)).ne']

/-- Differentiability of `affineFastMap m N` on $\bigcup_n \mathrm{Domain}(\tilde{G}_n^A)$. -/
theorem hasFDerivAt_affineFastMap {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ ⋃ n, affineFastDom m N n) :
    HasFDerivAt (affineFastMap m N) (fderiv ℝ (affineFastMap m N) q) q := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
  exact hasFDerivAt_congr_of_nhds (affineFastMap_eventuallyEq hn)
    (hasFDerivAt_affineFastStep n (affineSimplex_pos (mem_affineFastDom_iff.mp hn).1.1.1 0).ne')

/-- Theorem 12.3 ($\tilde{G}^A$ on $\bigcup_n \mathrm{Domain}(\tilde{G}_n^A)$):
$|\det D \tilde{G}^A(q)| = 1$. -/
theorem abs_det_fderiv_affineFastMap {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ ⋃ n, affineFastDom m N n) :
    |(fderiv ℝ (affineFastMap m N) q).det| = 1 := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
  rw [(affineFastMap_eventuallyEq hn).fderiv_eq,
    abs_det_fderiv_affineFastStep n (affineSimplex_pos (mem_affineFastDom_iff.mp hn).1.1.1 0).ne']

end ExtendedJacobians

end Papers.arxiv_2606_28014
