module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.MilnorStructure
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Section 6.1 (Part 1): Coordinate Models, Proposition `\ref{de-23}`, and Theorem `\ref{de-24}`

Shared coordinate-superspace infrastructure for Section 6, plus the classification of
non-degenerate `A • A` pseudo-Euclidean Novikov superalgebras in the even case of dimension `≤ 3`
(Proposition `\ref{de-23}`) and the odd case of dimension `≤ 4` (Theorem `\ref{de-24}`) from Saïd
Benayadi, Sofiane Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras:
Structure and Properties* (`arXiv:2605.20775`).

## Main declarations

- Coordinate-superspace infrastructure: `coordGrading`, `decompositionCoordGrading`, `coordForm`,
  `coordMul`, `basisOfGramNondegenerate`, `pseudoEuclideanIso_of_basis`.
- Normal-form basis lemmas: `exists_orthonormal_basis_of_isSymm`,
  `exists_symplectic_pair_of_finrank_two`, `exists_odd_pair_of_finrank_two`,
  `mul_eq_zero_of_finrank_prodSubmodule_le_one`.
- Coordinate models & classification: `modelA3_2*`, `modelA3_3*`, `modelA3_4*`, `modelA4_6*`,
  `prop_de_23_dim2`, `prop_de_23_dim3`, `theorem_de_24_dim2`, `theorem_de_24_dim4`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 6.1:
  Proposition `\ref{de-23}` (lines 2893–3058) and Theorem `\ref{de-24}` (lines 3457–3516).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic helpers -/

private lemma eq_zero_of_eq_neg {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) : a = 0 :=
  (mul_eq_zero.mp (by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a)).resolve_left two_ne_zero

private lemma zmod2_eq_add_one_of_ne {i j : ZMod 2} (h : j ≠ i) : j = i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    first | exact absurd rfl h | decide

private lemma mul_units_smul {K : Type*} [Ring K] (a : K) (u : ℤˣ) (b : K) :
    a * (u • b) = u • (a * b) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_eq_zero_of_prodSubmodule_eq_bot {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {mul : A →ₗ[K] A →ₗ[K] A} (h : prodSubmodule mul = ⊥) : mul = 0 :=
  LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
    (Submodule.mem_bot K).mp (h ▸ mul_mem_prodSubmodule _ u v)

private lemma prodSubmodule_ne_top_of_mul_ne_zero {K A : Type*} [Field K] [CharZero K]
    [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (h : mul ≠ 0) : prodSubmodule mul ≠ ⊤ :=
  fun htop ↦ h (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
    hPEN.derived_and_prod_properties.1 u (htop.symm ▸ trivial) v)

private lemma sum_swap_bca {K : Type*} [Field K] {n : ℕ} (f : Fin n → Fin n → Fin n → K) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_swap_cdba {K : Type*} [Field K] {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → K) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  rw [Finset.sum_congr rfl fun a _ ↦ sum_swap_bca (f a), Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ sum_swap_bca fun a d b ↦ f a b _ d

/-! ### Reusable coordinate-superspace infrastructure -/

section CoordSuperspace
variable {K : Type*} [Field K]

/-- Canonical `ZMod 2`-grading on `Fin n → K` determined by a parity assignment `par`. -/
def coordGrading {n : ℕ} (par : Fin n → ZMod 2) (i : ZMod 2) : Submodule K (Fin n → K) where
  carrier := {x | ∀ k, par k ≠ i → x k = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  smul_mem' _ _ hx k hk := by simp [hx k hk]

theorem coordGrading_def {n : ℕ} (par : Fin n → ZMod 2) (i : ZMod 2) :
    (coordGrading (K := K) par i : Set (Fin n → K)) = {x | ∀ k, par k ≠ i → x k = 0} := by rfl

@[simp] theorem mem_coordGrading_iff {n : ℕ} {par : Fin n → ZMod 2} {i : ZMod 2}
    {x : Fin n → K} : x ∈ coordGrading par i ↔ ∀ k, par k ≠ i → x k = 0 := Iff.rfl

theorem pi_single_mem_coordGrading {n : ℕ} {par : Fin n → ZMod 2} (k : Fin n) (c : K) :
    Pi.single k c ∈ coordGrading par (par k) := fun _ hj ↦
  by simp [Pi.single_eq_of_ne (fun h ↦ hj (congrArg par h))]

theorem pi_single_mem_coordGrading_of_eq {n : ℕ} {par : Fin n → ZMod 2} {k : Fin n} {i : ZMod 2}
    (h : par k = i) (c : K) : Pi.single k c ∈ coordGrading par i :=
  h ▸ pi_single_mem_coordGrading k c

/-- Computable internal `ZMod 2`-decomposition on `Fin n → K` along `coordGrading par`. -/
@[instance_reducible]
def decompositionCoordGrading {n : ℕ} (par : Fin n → ZMod 2) :
    DirectSum.Decomposition (coordGrading (K := K) par) :=
  let pr (i : ZMod 2) : (Fin n → K) →ₗ[K] ↥(coordGrading (K := K) par i) :=
    { toFun := fun x ↦ ⟨fun k ↦ if par k = i then x k else 0, fun _ hk ↦ by simp [hk]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by dsimp; split_ifs <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by dsimp; split_ifs <;> simp) }
  DirectSum.Decomposition.ofLinearMap (coordGrading (K := K) par)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(coordGrading (K := K) par i)) 0).comp (pr 0) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(coordGrading (K := K) par i)) 1).comp (pr 1))
    (LinearMap.ext fun x ↦ funext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change (if par k = 0 then x k else 0) + (if par k = 1 then x k else 0) = x k
      rcases eq_zero_or_eq_one (par k) with h | h <;> simp [h])
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hs : pr i y.1 = y := Subtype.ext (funext fun k ↦ by
        change (if par k = i then y.1 k else 0) = y.1 k
        by_cases h : par k = i <;> simp [h, y.2 k])
      have hne : ∀ {j : ZMod 2}, i ≠ j → pr j y.1 = 0 := fun {j} hij ↦ Subtype.ext (funext fun k ↦
        by change (if par k = j then y.1 k else 0) = 0
           split_ifs with h <;> [exact y.2 k (h ▸ hij.symm); rfl])
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        [rw [hs, hne (by decide), map_zero, add_zero];
         rw [hne (by decide), hs, map_zero, zero_add]])

@[simp] theorem proj_coordGrading_apply {n : ℕ} (par : Fin n → ZMod 2)
    [DirectSum.Decomposition (coordGrading (K := K) par)] (i : ZMod 2) (x : Fin n → K)
    (k : Fin n) : proj (coordGrading (K := K) par) i x k = if par k = i then x k else 0 := by
  let x₀ : Fin n → K := fun j ↦ if par j = 0 then x j else 0
  let x₁ : Fin n → K := fun j ↦ if par j = 1 then x j else 0
  have hx₀ : x₀ ∈ coordGrading par 0 := fun _ hj ↦ by simp [x₀, hj]
  have hx₁ : x₁ ∈ coordGrading par 1 := fun _ hj ↦ by simp [x₁, hj]
  have hsum : x₀ + x₁ = x := funext fun j ↦ by
    change (if par j = 0 then x j else 0) + (if par j = 1 then x j else 0) = x j
    rcases eq_zero_or_eq_one (par j) with h | h <;> simp [h]
  rw [← hsum, map_add]; rcases eq_zero_or_eq_one i with rfl | rfl <;>
    [rw [proj_of_mem_same _ hx₀, proj_of_mem_ne _ hx₁ (by decide), add_zero];
     rw [proj_of_mem_ne _ hx₀ (by decide), proj_of_mem_same _ hx₁, zero_add]] <;>
    (rcases eq_zero_or_eq_one (par k) with hk | hk <;> simp [x₀, x₁, hk])

/-- The `K`-dimension of `coordGrading par i` equals the number of indices of parity `i`. -/
theorem finrank_coordGrading_eq_card {n : ℕ} (par : Fin n → ZMod 2) (i : ZMod 2) :
    Module.finrank K ↥(coordGrading (K := K) par i) =
      (Finset.univ.filter fun k : Fin n ↦ par k = i).card := by
  let e : ↥(coordGrading (K := K) par i) ≃ₗ[K] ({k : Fin n // par k = i} → K) :=
    { toFun := fun x k ↦ x.1 k.1
      invFun := fun y ↦ ⟨fun k ↦ if h : par k = i then y ⟨k, h⟩ else 0, fun _ hk ↦ by simp [hk]⟩
      left_inv := fun x ↦ Subtype.ext (funext fun k ↦ by by_cases h : par k = i <;> simp [h, x.2 k])
      right_inv := fun _ ↦ funext fun ⟨_, hk⟩ ↦ by simp [hk]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- Bilinear form on `Fin n → K` associated to a matrix `M : Matrix (Fin n) (Fin n) K`. -/
def coordForm {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : LinearMap.BilinForm K (Fin n → K) :=
  LinearMap.mk₂ K (fun x y ↦ ∑ i, ∑ j, x i * M i j * y j)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc])
theorem coordForm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    coordForm M x y = ∑ i, ∑ j, x i * M i j * y j := by rfl
@[simp] theorem coordForm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    coordForm M x y = ∑ i, ∑ j, x i * M i j * y j := by rfl
theorem coordForm_single_single {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    coordForm M (Pi.single i 1) (Pi.single j 1) = M i j := by
  rw [coordForm_apply, Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun _ _ ↦
    by simp [Pi.single_eq_of_ne hki]) (fun h ↦ absurd (Finset.mem_univ i) h), Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

/-- Coordinate-matrix criterion for `IsPseudoEuclideanSuperspace` on `(Fin n → K, coordGrading)`. -/
theorem isPseudoEuclideanSuperspace_coordForm_of_matrix {n : ℕ} (par : Fin n → ZMod 2)
    (p : ZMod 2) (M : Matrix (Fin n) (Fin n) K) (hpar : ∀ i j, par i + par j ≠ p → M i j = 0)
    (hsymm : ∀ i j, M j i = koszulSign (par i) (par j) • M i j)
    (hnd : ∀ x : Fin n → K, (∀ i, ∑ j, M i j * x j = 0) → x = 0) :
    IsPseudoEuclideanSuperspace (coordGrading (K := K) par) p (coordForm M) := by
  let _ := decompositionCoordGrading (K := K) par
  have hH : IsHomogeneousForm (coordGrading (K := K) par) p (coordForm M) :=
    isHomogeneousForm_iff.mpr fun a b x y hx hy hab ↦ by
      rw [coordForm_apply]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : par i = a <;> by_cases hj : par j = b <;>
        first | (rw [hpar i j (by rwa [hi, hj]), mul_zero, zero_mul]) | simp [hy j hj] |
          simp [hx i hi]
  have hS : IsSuperSymmForm (coordGrading (K := K) par) (coordForm M) :=
    isSuperSymmForm_iff.mpr fun a b x y hx hy ↦ by
      rw [coordForm_apply, coordForm_apply, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : par i = a <;> by_cases hj : par j = b <;>
        first | (rw [hsymm i j, hi, hj]; simp only [Units.smul_def, zsmul_eq_mul]; ring) |
          simp [hy j hj] | simp [hx i hi]
  refine isPseudoEuclideanSuperspace_iff.mpr
    ⟨hH, hS, (nondegenerate_iff_separatingRight hH hS).mpr fun x hx ↦ hnd x fun i ↦ ?_⟩
  have hi := hx (Pi.single i 1)
  rw [coordForm_apply, Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun _ _ ↦
    by simp [Pi.single_eq_of_ne hki]) (fun h ↦ absurd (Finset.mem_univ i) h)] at hi
  simpa only [Pi.single_eq_same, one_mul] using hi

/-- Bilinear multiplication on `Fin n → K` determined by structure constants `c`. -/
def coordMul {n : ℕ} (c : Fin n → Fin n → Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.mk₂ K (fun x y k ↦ ∑ i, ∑ j, x i * y j * c i j k)
    (fun _ _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [Pi.smul_apply, Finset.mul_sum, mul_left_comm, mul_assoc])
theorem coordMul_def {n : ℕ} (c : Fin n → Fin n → Fin n → K) (x y : Fin n → K) (k : Fin n) :
    coordMul c x y k = ∑ i, ∑ j, x i * y j * c i j k := by rfl
@[simp] theorem coordMul_apply {n : ℕ} (c : Fin n → Fin n → Fin n → K) (x y : Fin n → K)
    (k : Fin n) : coordMul c x y k = ∑ i, ∑ j, x i * y j * c i j k := by rfl
@[simp] theorem coordMul_single_single {n : ℕ} (c : Fin n → Fin n → Fin n → K) (i j : Fin n) :
    coordMul c (Pi.single i 1) (Pi.single j 1) = c i j := by
  ext k; rw [coordMul_apply, Finset.sum_eq_single i (fun l _ hli ↦ Finset.sum_eq_zero fun _ _ ↦
    by simp [Pi.single_eq_of_ne hli]) (fun h ↦ absurd (Finset.mem_univ i) h), Finset.sum_eq_single j
    (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

/-- Structure-constant criterion for evenness of `coordMul c`. -/
theorem isHomogeneousBilinearMap_coordMul_of_const {n : ℕ} (par : Fin n → ZMod 2)
    (c : Fin n → Fin n → Fin n → K) (hpar : ∀ i j k, par k ≠ par i + par j → c i j k = 0) :
    IsHomogeneousBilinearMap (coordGrading (K := K) par) 0 (coordMul c) := by
  intro a b x y hx hy k hk; rw [add_zero] at hk; rw [coordMul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : par i = a <;> by_cases hj : par j = b <;>
    first | (rw [hpar i j k (by rwa [hi, hj]), mul_zero]) | simp [hy j hj] | simp [hx i hi]

/-- Structure-constant criterion for `IsLeftMulSkew` on `(coordGrading, coordForm, coordMul)`. -/
theorem isLeftMulSkew_coordForm_coordMul_of_const {n : ℕ} (par : Fin n → ZMod 2)
    (M : Matrix (Fin n) (Fin n) K) (c : Fin n → Fin n → Fin n → K)
    (hskew : ∀ i j l, ∑ k, c i j k * M k l = -(koszulSign (par i) (par j) • ∑ k, M j k * c i l k)) :
    IsLeftMulSkew (coordGrading (K := K) par) (coordForm M) (coordMul c) := by
  rw [isLeftMulSkew_iff]; intro a b u v hu hv w; rw [coordForm_apply, coordForm_apply]
  have hL : ∑ k, ∑ l, coordMul c u v k * M k l * w l =
      ∑ i, ∑ j, ∑ l, u i * v j * w l * ∑ k, c i j k * M k l := by
    simp only [coordMul_apply, Finset.sum_mul, Finset.mul_sum]; rw [sum_swap_cdba]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : ∑ j, ∑ k, v j * M j k * coordMul c u w k =
      ∑ i, ∑ j, ∑ l, u i * v j * w l * ∑ k, M j k * c i l k := by
    simp only [coordMul_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ sum_swap_bca _, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hR]; simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hi : par i = a <;> by_cases hj : par j = b <;>
    first | (rw [hskew i j l, hi, hj, mul_neg, mul_units_smul]) | simp [hv j hj] | simp [hu i hi]

/-- Structure-constant criterion for `IsNovikovSuper` when `(u • v) • w = 0` and left
multiplications supercommute. -/
theorem isNovikovSuper_coordMul_of_const {n : ℕ} (par : Fin n → ZMod 2)
    (c : Fin n → Fin n → Fin n → K) (hpar : ∀ i j k, par k ≠ par i + par j → c i j k = 0)
    (hprod0 : ∀ i j k m, ∑ r, c i j r * c r k m = 0) (hcomm : ∀ i j k m,
      ∑ r, c j k r * c i r m = koszulSign (par i) (par j) • ∑ r, c i k r * c j r m) :
    IsNovikovSuper (coordGrading (K := K) par) (coordMul c) := by
  have heven := isHomogeneousBilinearMap_coordMul_of_const (K := K) par c hpar
  have hmul0 : ∀ u v w : Fin n → K, coordMul c (coordMul c u v) w = 0 := fun u v w ↦ funext fun m ↦
    by simp only [coordMul_apply, Pi.zero_apply, Finset.sum_mul]
       have hswap : ∑ r, ∑ k, ∑ i, ∑ j, u i * v j * c i j r * w k * c r k m =
           ∑ i, ∑ j, ∑ k, u i * v j * w k * ∑ r, c i j r * c r k m := by
         rw [sum_swap_cdba]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
           Finset.sum_congr rfl fun _ _ ↦ by
             rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
       rw [hswap]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
         Finset.sum_eq_zero fun _ _ ↦ by rw [hprod0, mul_zero]
  have hLcomm : ∀ (a b : ZMod 2) (u v : Fin n → K), u ∈ coordGrading par a →
      v ∈ coordGrading par b → ∀ w : Fin n → K,
      coordMul c u (coordMul c v w) = koszulSign a b • coordMul c v (coordMul c u w) := by
    intro a b u v hu hv w; ext m; simp only [coordMul_apply, Pi.smul_apply]
    have hre : ∀ (p q : Fin n → K), ∑ i, ∑ r, p i * (∑ j, ∑ k, q j * w k * c j k r) * c i r m =
        ∑ i, ∑ j, ∑ k, p i * q j * w k * ∑ r, c j k r * c i r m := fun p q ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_swap_bca]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre u v, hre v u, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hj : par j = a <;> by_cases hi : par i = b
    · have hc := hcomm i j k m; rw [hi, hj, koszulSign_comm b a] at hc
      rw [hc, mul_units_smul, smul_smul, koszulSign_mul_self, one_smul]; congr 1; ring
    · simp [hv i hi]
    · simp [hu j hj]
    · simp [hu j hj]
  refine (isNovikovSuper_iff _).mpr ⟨(isLeftSymmSuper_iff _).mpr ⟨heven, fun a b u v hu hv w ↦ ?_⟩,
    (isRSuper_iff _).mpr ⟨heven, fun _ _ u v _ _ w ↦ by rw [hmul0, hmul0, smul_zero]⟩⟩
  simp only [LinearMap.mulAssociator_apply, hmul0, zero_sub, smul_neg, hLcomm a b u v hu hv w]

/-- Construct a `Module.Basis (Fin n) K A` from an `n`-tuple whose Gram matrix with respect to `B`
has trivial right kernel. -/
noncomputable def basisOfGramNondegenerate {A : Type*} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {n : ℕ} (B : LinearMap.BilinForm K A) (v : Fin n → A)
    (M : Matrix (Fin n) (Fin n) K) (hdim : Module.finrank K A = n)
    (hgram : ∀ i j, B (v i) (v j) = M i j)
    (hnd : ∀ x : Fin n → K, (∀ i, ∑ j, M i j * x j = 0) → x = 0) : Module.Basis (Fin n) K A :=
  basisOfLinearIndependentOfCardEqFinrank' v
    (Fintype.linearIndependent_iff.mpr fun x hx j ↦ congrFun (hnd x fun i ↦ by
      have h0 := congrArg (B (v i)) hx; simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
      simpa only [hgram, mul_comm] using h0) j) (by rw [Fintype.card_fin, hdim])
@[simp] theorem basisOfGramNondegenerate_apply {A : Type*} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {n : ℕ} (B : LinearMap.BilinForm K A) (v : Fin n → A)
    (M : Matrix (Fin n) (Fin n) K) (hdim : Module.finrank K A = n)
    (hgram : ∀ i j, B (v i) (v j) = M i j)
    (hnd : ∀ x : Fin n → K, (∀ i, ∑ j, M i j * x j = 0) → x = 0) (k : Fin n) :
    basisOfGramNondegenerate B v M hdim hgram hnd k = v k := by simp [basisOfGramNondegenerate]

/-- Construct a `PseudoEuclideanIso` from `(A, 𝒜, mul, B)` to a coordinate model from a homogeneous
basis matching the structure constants `c` and Gram matrix `M`. -/
noncomputable def pseudoEuclideanIso_of_basis {A : Type*} [AddCommGroup A] [Module K A] {n : ℕ}
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {mul : A →ₗ[K] A →ₗ[K] A}
    {B : LinearMap.BilinForm K A} (par : Fin n → ZMod 2) (c : Fin n → Fin n → Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (e : Module.Basis (Fin n) K A) (hpar : ∀ k, e k ∈ 𝒜 (par k))
    (hmul : ∀ i j, mul (e i) (e j) = ∑ k, c i j k • e k) (hform : ∀ i j, B (e i) (e j) = M i j) :
    PseudoEuclideanIso 𝒜 (coordGrading (K := K) par) mul (coordMul c) B (coordForm M) where
  toLinearEquiv := e.equivFun
  map_mem_grading := fun {i} {x} hx k hk ↦ by
    have hsum : ∑ j, (if par j ≠ i then e.equivFun x j else 0) • e j = 0 := by
      have hr : proj 𝒜 (i + 1) (∑ j, e.equivFun x j • e j) = 0 := by
        rw [e.sum_equivFun]
        exact proj_of_mem_ne 𝒜 hx (by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide)
      rw [map_sum] at hr; rw [← hr]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul]
      split_ifs with hji
      · rw [proj_of_mem_same 𝒜 (zmod2_eq_add_one_of_ne hji ▸ hpar j)]
      · push Not at hji; rw [proj_of_mem_ne 𝒜 (hji ▸ hpar j)
          (by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide), smul_zero, zero_smul]
    simpa [hk] using Fintype.linearIndependent_iff.mp e.linearIndependent
      (fun j ↦ if par j ≠ i then e.equivFun x j else 0) hsum k
  symm_map_mem_grading := fun {i} {y} hy ↦ by
    rw [Module.Basis.equivFun_symm_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : par k = i
    · exact Submodule.smul_mem _ _ (hk ▸ hpar k)
    · rw [hy k hk, zero_smul]; exact zero_mem _
  map_mul := fun x y ↦ by
    conv_lhs => rw [← e.sum_equivFun x, ← e.sum_equivFun y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hmul]; ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordMul_apply,
      e.equivFun_apply, e.repr_self, Finsupp.single_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  map_form := fun x y ↦ by
    conv_rhs => rw [← e.sum_equivFun x, ← e.sum_equivFun y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hform,
      coordForm_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem pseudoEuclideanIso_of_basis_toLinearEquiv {A : Type*} [AddCommGroup A] [Module K A] {n : ℕ}
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {mul : A →ₗ[K] A →ₗ[K] A}
    {B : LinearMap.BilinForm K A} (par : Fin n → ZMod 2) (c : Fin n → Fin n → Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (e : Module.Basis (Fin n) K A) (hpar : ∀ k, e k ∈ 𝒜 (par k))
    (hmul : ∀ i j, mul (e i) (e j) = ∑ k, c i j k • e k) (hform : ∀ i j, B (e i) (e j) = M i j) :
    (pseudoEuclideanIso_of_basis par c M e hpar hmul hform).toLinearEquiv = e.equivFun := by rfl
@[simp] theorem pseudoEuclideanIso_of_basis_apply {A : Type*} [AddCommGroup A] [Module K A] {n : ℕ}
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {mul : A →ₗ[K] A →ₗ[K] A}
    {B : LinearMap.BilinForm K A} (par : Fin n → ZMod 2) (c : Fin n → Fin n → Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (e : Module.Basis (Fin n) K A) (hpar : ∀ k, e k ∈ 𝒜 (par k))
    (hmul : ∀ i j, mul (e i) (e j) = ∑ k, c i j k • e k)
    (hform : ∀ i j, B (e i) (e j) = M i j) (x : A) :
    (pseudoEuclideanIso_of_basis par c M e hpar hmul hform).toLinearEquiv x = e.equivFun x := by rfl
@[simp] theorem pseudoEuclideanIso_of_basis_symm_apply {A : Type*} [AddCommGroup A] [Module K A]
    {n : ℕ} {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {mul : A →ₗ[K] A →ₗ[K] A}
    {B : LinearMap.BilinForm K A} (par : Fin n → ZMod 2) (c : Fin n → Fin n → Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (e : Module.Basis (Fin n) K A) (hpar : ∀ k, e k ∈ 𝒜 (par k))
    (hmul : ∀ i j, mul (e i) (e j) = ∑ k, c i j k • e k)
    (hform : ∀ i j, B (e i) (e j) = M i j) (y : Fin n → K) :
    (pseudoEuclideanIso_of_basis par c M e hpar hmul hform).toLinearEquiv.symm y =
      e.equivFun.symm y := by rfl

end CoordSuperspace

/-! ### Graded restrictions, orthogonals, and canonical normal-form bases -/

section CanonicalBasis
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Restriction of a pseudo-Euclidean superspace structure to a non-degenerate graded
submodule is again a pseudo-Euclidean superspace of the same parity. -/
theorem isPseudoEuclideanSuperspace_restrict {𝒜 : ZMod 2 → Submodule K A}
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {S : Submodule K A} (hnd : (B.restrict S).Nondegenerate) :
    IsPseudoEuclideanSuperspace (subGrading 𝒜 S) p (B.restrict S) := by
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  exact isPseudoEuclideanSuperspace_iff.mpr
    ⟨isHomogeneousForm_iff.mpr fun _ _ _ _ hx hy hij ↦
      (isHomogeneousForm_iff.mp hH) _ _ _ _ hx hy hij,
     isSuperSymmForm_iff.mpr fun _ _ _ _ hx hy ↦ (isSuperSymmForm_iff.mp hS) _ _ _ _ hx hy, hnd⟩

/-- On a finite-dimensional pseudo-Euclidean superspace, the orthogonal complement of a
non-degenerate graded submodule `S` is non-degenerate and pseudo-Euclidean. -/
theorem isPseudoEuclideanSuperspace_orthogonal [FiniteDimensional K A]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) (hnd : (B.restrict S).Nondegenerate) :
    let _ := decompositionSubGrading 𝒜 (isGradedSubmodule_orthogonal
      (isPseudoEuclideanSuperspace_iff.mp hPE).1 (isPseudoEuclideanSuperspace_iff.mp hPE).2.1 hgr)
    IsPseudoEuclideanSuperspace (subGrading 𝒜 (B.orthogonal S)) p
      (B.restrict (B.orthogonal S)) := by
  intro _; obtain ⟨hH, hS, hndB⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hcompl := isCompl_orthogonal_of_nondegenerate_restrict hPE hgr hnd
  have hHo : IsHomogeneousForm (subGrading 𝒜 (B.orthogonal S)) p (B.restrict (B.orthogonal S)) :=
    isHomogeneousForm_iff.mpr fun _ _ _ _ hx hy hij ↦
      (isHomogeneousForm_iff.mp hH) _ _ _ _ hx hy hij
  have hSo : IsSuperSymmForm (subGrading 𝒜 (B.orthogonal S)) (B.restrict (B.orthogonal S)) :=
    isSuperSymmForm_iff.mpr fun _ _ _ _ hx hy ↦ (isSuperSymmForm_iff.mp hS) _ _ _ _ hx hy
  refine isPseudoEuclideanSuperspace_iff.mpr ⟨hHo, hSo,
    (nondegenerate_iff_separatingRight hHo hSo).mpr fun x hx ↦ Subtype.ext (hndB.2 x.1 fun y ↦ ?_)⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ :=
    Submodule.mem_sup.mp (show y ∈ S ⊔ B.orthogonal S from hcompl.sup_eq_top ▸ Submodule.mem_top)
  rw [← hy, map_add, LinearMap.add_apply, x.2 y₁ hy₁, zero_add]; exact hx ⟨y₂, hy₂⟩

/-- For a non-degenerate graded `S`, `finrank S + finrank (B.orthogonal S) = finrank A`. -/
theorem finrank_add_finrank_orthogonal_of_nondegenerate [FiniteDimensional K A]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 p B)
    {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) (hnd : (B.restrict S).Nondegenerate) :
    Module.finrank K S + Module.finrank K (B.orthogonal S) = Module.finrank K A :=
  Submodule.finrank_add_eq_of_isCompl (isCompl_orthogonal_of_nondegenerate_restrict hPE hgr hnd)

/-- For a finite-dimensional pseudo-Euclidean Novikov superalgebra with `A • A` non-degenerate,
`A • A = (A • A)⊥ • (A • A)`. -/
theorem prodSubmodule_eq_mulSubmodule_orthogonal [FiniteDimensional K A] [CharZero K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) :
    prodSubmodule mul =
      mulSubmodule mul (B.orthogonal (prodSubmodule mul)) (prodSubmodule mul) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  have hhom := hNov.isLieAdmissibleSuper.1
  have hcompl :=
    isCompl_orthogonal_of_nondegenerate_restrict hPE (isGradedSubmodule_prodSubmodule 𝒜 hhom) hnd
  have hprod0 := hPEN.derived_and_prod_properties.1
  refine le_antisymm ?_ (mulSubmodule_le_iff.mpr fun x _ y _ ↦ mul_mem_prodSubmodule mul x y)
  rw [prodSubmodule_le_iff]; intro x y
  obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := Submodule.mem_sup.mp
    (show x ∈ prodSubmodule mul ⊔ B.orthogonal (prodSubmodule mul) from hcompl.sup_eq_top ▸ trivial)
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp
    (show y ∈ prodSubmodule mul ⊔ B.orthogonal (prodSubmodule mul) from hcompl.sup_eq_top ▸ trivial)
  have hy₂_zero : ∀ u : A, mul u y₂ = 0 := (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom).mp
    (orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew ▸ hy₂)
  rw [← hx, ← hy, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    hprod0 x₁ hx₁ y₁, hprod0 x₁ hx₁ y₂, hy₂_zero x₂, zero_add, zero_add, add_zero]
  exact mul_mem_mulSubmodule hx₂ hy₁

private lemma finrank_subGrading_split [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) :
    Module.finrank K ↥(subGrading 𝒜 S 0) + Module.finrank K ↥(subGrading 𝒜 S 1) =
      Module.finrank K S := by
  let _ := decompositionSubGrading 𝒜 hgr
  have h := Submodule.finrank_sup_add_finrank_inf_eq (subGrading 𝒜 S 0) (subGrading 𝒜 S 1)
  rw [Superalgebra.sup_eq_top (subGrading 𝒜 S), Superalgebra.inf_eq_bot (subGrading 𝒜 S),
    finrank_top, finrank_bot, add_zero] at h; exact h.symm

private lemma subGrading_le_of_finrank_zero [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S)
    (i j : ZMod 2) (hne : i ≠ j) (hz : Module.finrank K ↥(subGrading 𝒜 S j) = 0) :
    S ≤ 𝒜 i := fun x hx ↦ by
  let _ := decompositionSubGrading 𝒜 hgr
  have hsub : Subsingleton ↥(subGrading 𝒜 S j) := Module.finrank_zero_iff.mp hz
  have hj : proj 𝒜 j x = 0 := congrArg (fun w : subGrading 𝒜 S j ↦ (w.1 : A))
    (@Subsingleton.elim _ hsub
      ⟨⟨proj 𝒜 j x, hgr j x hx⟩, mem_subGrading_iff.mpr (proj_mem 𝒜 j x)⟩ 0)
  rw [← proj_zero_add_proj_one 𝒜 x]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    first | exact absurd rfl hne |
      (rw [hj, add_zero]; exact proj_mem 𝒜 0 x) | (rw [hj, zero_add]; exact proj_mem 𝒜 1 x)

private lemma linearIndependent_pair_of_gram {B : LinearMap.BilinForm K A} {e₁ e₂ : A}
    (h11 : B e₁ e₁ = 0) (h22 : B e₂ e₂ = 0) (h12 : B e₁ e₂ = 1) (h21 : B e₂ e₁ = -1 ∨ B e₂ e₁ = 1) :
    LinearIndependent K ![e₁, e₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc1 := congrArg (B e₁) hc; have hc2 := congrArg (B e₂) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
    smul_eq_mul, h11, h12, h22, map_zero, mul_zero, mul_one, zero_add, add_zero] at hc1 hc2
  fin_cases i <;> [rcases h21 with h | h <;> rw [h] at hc2 <;> simpa using hc2; simpa using hc1]

private lemma span_pair_eq_of_finrank_two [FiniteDimensional K A] {S : Submodule K A}
    (hdim : Module.finrank K S = 2) {e₁ e₂ : A} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (hli : LinearIndependent K ![e₁, e₂]) : S = Submodule.span K {e₁, e₂} := by
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.insert_subset he₁ (Set.singleton_subset_iff.mpr he₂))) ?_).symm
  have hr : Set.range ![e₁, e₂] = {e₁, e₂} := by ext x; simp [eq_comm, or_comm]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, hdim]

private lemma linearIndependent_coe_of_sub {S : Submodule K A}
    {e₁ e₂ : S} (hli : LinearIndependent K ![e₁, e₂]) : LinearIndependent K ![e₁.1, e₂.1] :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦
    (Fintype.linearIndependent_iff.mp hli) c (Subtype.ext (by simpa [Fin.sum_univ_two] using hc)) i

private lemma span_pair_eq_of_sub_pair [FiniteDimensional K A] {S : Submodule K A}
    (hdim : Module.finrank K S = 2) {e₁ e₂ : S} (hli : LinearIndependent K ![e₁, e₂]) :
    S = Submodule.span K {e₁.1, e₂.1} :=
  span_pair_eq_of_finrank_two hdim e₁.2 e₂.2 (linearIndependent_coe_of_sub hli)

/-- Over a characteristic-zero algebraically closed field, any finite-dimensional vector space
with a non-degenerate symmetric bilinear form admits an orthonormal basis. -/
theorem exists_orthonormal_basis_of_isSymm [CharZero K] [IsAlgClosed K] [FiniteDimensional K A]
    {B : LinearMap.BilinForm K A} (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ e : Module.Basis (Fin (Module.finrank K A)) K A,
      ∀ i j, B (e i) (e j) = if i = j then 1 else 0 := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := B.exists_orthogonal_basis (⟨fun x y ↦ hSymm.eq x y⟩ : LinearMap.IsSymm B)
  have hne : ∀ k : Fin (Module.finrank K A), B (v k) (v k) ≠ 0 := fun k hk ↦
    v.ne_zero k (hnd.1 (v k) fun y ↦ by
      rw [← v.sum_equivFun y, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]; by_cases hjk : k = j
      · subst hjk; rw [hk, mul_zero]
      · rw [LinearMap.isOrthoᵢ_def.mp hv k j hjk, mul_zero])
  choose c hc using fun k ↦ (isSquare_iff_exists_sq (B (v k) (v k))).mp (IsAlgClosed.isSquare _)
  have hcnz : ∀ k, c k ≠ 0 := fun k h0 ↦ hne k (by rw [hc k, h0, sq, mul_zero])
  refine ⟨v.unitsSMul fun k ↦ Units.mk0 (c k)⁻¹ (inv_ne_zero (hcnz k)), fun i j ↦ ?_⟩
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Units.val_mk0]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hc i, sq]; field_simp [hcnz i]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), LinearMap.isOrthoᵢ_def.mp hv i j hij,
      mul_zero, mul_zero]

/-- On a 2-dimensional space with a non-degenerate alternating bilinear form, there is a
symplectic pair `e₁, e₂` with `B e₁ e₂ = 1`, `B e₂ e₁ = -1`, `B e₁ e₁ = 0`, `B e₂ e₂ = 0`. -/
theorem exists_symplectic_pair_of_finrank_two {B : LinearMap.BilinForm K A}
    (hdim : Module.finrank K A = 2) (hAlt : B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ e₁ e₂ : A, LinearIndependent K ![e₁, e₂] ∧
      B e₁ e₂ = 1 ∧ B e₂ e₁ = -1 ∧ B e₁ e₁ = 0 ∧ B e₂ e₂ = 0 := by
  have : FiniteDimensional K A := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨e₁, he₁⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hdim]; omega)
  obtain ⟨y, hy⟩ : ∃ y : A, B e₁ y ≠ 0 := by by_contra h; push Not at h; exact he₁ (hnd.1 e₁ h)
  let e₂ := (B e₁ y)⁻¹ • y; have h12 : B e₁ e₂ = 1 := by simp [e₂, map_smul, hy]
  have h21 : B e₂ e₁ = -1 := eq_neg_of_add_eq_zero_right <| by
    simpa [hAlt e₁, hAlt e₂, h12] using hAlt (e₁ + e₂)
  exact ⟨e₁, e₂, linearIndependent_pair_of_gram (hAlt e₁) (hAlt e₂) h12 (Or.inl h21),
    h12, h21, hAlt e₁, hAlt e₂⟩

/-- On a 2-dimensional odd pseudo-Euclidean superspace, there is a homogeneous dual pair
`e₁ ∈ 𝒱 0`, `f₁ ∈ 𝒱 1` with `B e₁ f₁ = 1`, `B f₁ e₁ = 1`, `B e₁ e₁ = 0`, `B f₁ f₁ = 0`. -/
theorem exists_odd_pair_of_finrank_two {𝒱 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒱] {B : LinearMap.BilinForm K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒱 1 B) (hdim : Module.finrank K A = 2) :
    ∃ e₁ ∈ 𝒱 0, ∃ f₁ ∈ 𝒱 1, LinearIndependent K ![e₁, f₁] ∧
      B e₁ f₁ = 1 ∧ B f₁ e₁ = 1 ∧ B e₁ e₁ = 0 ∧ B f₁ f₁ = 0 := by
  have : FiniteDimensional K A := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (𝒱 0) (𝒱 1)
  rw [Superalgebra.sup_eq_top 𝒱, Superalgebra.inf_eq_bot 𝒱, finrank_top, finrank_bot, add_zero,
    hdim, ← hPE.finrank_even_eq_finrank_odd] at hsup
  obtain ⟨⟨e₁, he₁_mem⟩, he₁_ne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank K ↥(𝒱 0) by omega)
  obtain ⟨f, hf_mem, hf_ne⟩ : ∃ f ∈ 𝒱 1, B e₁ f ≠ 0 := by
    by_contra h; push Not at h
    exact he₁_ne (Subtype.ext (hnd.1 e₁ fun y ↦ by
      rw [← proj_zero_add_proj_one 𝒱 y, map_add,
        (isHomogeneousForm_iff.mp hH) 0 0 e₁ _ he₁_mem (proj_mem 𝒱 0 y) (by decide), zero_add]
      exact h _ (proj_mem 𝒱 1 y)))
  let f₁ := (B e₁ f)⁻¹ • f; have hf₁_mem : f₁ ∈ 𝒱 1 := Submodule.smul_mem _ _ hf_mem
  have h12 : B e₁ f₁ = 1 := by simp [f₁, map_smul, hf_ne]
  have h21 : B f₁ e₁ = 1 := by
    rw [(isSuperSymmForm_iff.mp hS) 0 1 e₁ f₁ he₁_mem hf₁_mem, koszulSign_zero_left, one_smul, h12]
  have h11 : B e₁ e₁ = 0 := (isHomogeneousForm_iff.mp hH) 0 0 e₁ e₁ he₁_mem he₁_mem (by decide)
  have h22 : B f₁ f₁ = 0 := (isHomogeneousForm_iff.mp hH) 1 1 f₁ f₁ hf₁_mem hf₁_mem (by decide)
  exact ⟨e₁, he₁_mem, f₁, hf₁_mem, linearIndependent_pair_of_gram h11 h22 h12 (Or.inr h21),
    h12, h21, h11, h22⟩

/-- In a finite-dimensional pseudo-Euclidean Novikov superalgebra with `A • A` non-degenerate
and `dim (A • A) ≤ 1`, the multiplication is trivial (`mul = 0`). -/
theorem mul_eq_zero_of_finrank_prodSubmodule_le_one [FiniteDimensional K A] [CharZero K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate)
    (hle : Module.finrank K (prodSubmodule mul) ≤ 1) : mul = 0 := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hNov.isLieAdmissibleSuper.1
  have hPE_P := isPseudoEuclideanSuperspace_restrict hPE hnd
  let _ := decompositionSubGrading 𝒜 hgrP
  by_contra hmul_ne
  have hP_ne_bot : prodSubmodule mul ≠ ⊥ :=
    fun hbot ↦ hmul_ne (mul_eq_zero_of_prodSubmodule_eq_bot hbot)
  have hP_pos : 0 < Module.finrank K (prodSubmodule mul) :=
    Nat.pos_of_ne_zero fun h0 ↦ hP_ne_bot (Submodule.finrank_eq_zero.mp h0)
  have hP1 : Module.finrank K (prodSubmodule mul) = 1 := by omega
  rcases eq_zero_or_eq_one p with rfl | rfl
  · have hsum := finrank_subGrading_split hgrP; rw [hP1] at hsum
    have hP0_one : Module.finrank K ↥(subGrading 𝒜 (prodSubmodule mul) 0) = 1 := by
      rcases hPE_P.even_finrank_odd_part with ⟨k, hk⟩; omega
    obtain ⟨e, he_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hP0_one]; omega)
    have he0 : (e.1 : A) ∈ 𝒜 0 := mem_subGrading_iff.mp e.2
    have he_top : Submodule.span K ({e.1} : Set (prodSubmodule mul)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_singleton (fun h ↦ he_ne (Subtype.ext h)), hP1])
    have hmem_span : ∀ y : ↥(prodSubmodule mul), ∃ c : K, c • e.1 = y := fun y ↦
      Submodule.mem_span_singleton.mp (by rw [he_top]; trivial)
    have hee : B e.1.1 e.1.1 ≠ 0 := fun h0 ↦ he_ne (Subtype.ext (hnd.1 e.1 fun y ↦ by
      obtain ⟨c, hc⟩ := hmem_span y
      rw [← hc, map_smul, smul_eq_mul]; change c * B e.1.1 e.1.1 = 0; rw [h0, mul_zero]))
    have hmul0_e : ∀ u : A, mul u e.1.1 = 0 := fun u ↦ by
      rw [← proj_zero_add_proj_one 𝒜 u, map_add, LinearMap.add_apply]
      have hc : ∀ i : ZMod 2, mul (proj 𝒜 i u) e.1.1 = 0 := fun i ↦ by
        obtain ⟨α, hα⟩ := hmem_span
          ⟨mul (proj 𝒜 i u) e.1.1, mul_mem_prodSubmodule mul (proj 𝒜 i u) e.1.1⟩
        have hα' : mul (proj 𝒜 i u) e.1.1 = α • e.1.1 := congrArg (fun z ↦ z.1) hα.symm
        have hsk := (isLeftMulSkew_iff 𝒜).mp hSkew i 0 (proj 𝒜 i u) e.1.1 (proj_mem 𝒜 i u) he0 e.1.1
        rw [koszulSign_zero_right, one_smul, hα'] at hsk
        have hα0 : α = 0 := (mul_eq_zero.mp (eq_zero_of_eq_neg
          (by simpa [map_smul, smul_eq_mul] using hsk))).resolve_right hee
        rw [hα', hα0, zero_smul]
      rw [hc 0, hc 1, add_zero]
    exact hP_ne_bot (by
      rw [prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd, ← le_bot_iff, mulSubmodule_le_iff]
      intro x _ y hy; obtain ⟨c, hc⟩ := hmem_span ⟨y, hy⟩
      rw [show y = c • e.1.1 from congrArg (fun z ↦ z.1) hc.symm, map_smul, hmul0_e x, smul_zero]
      exact zero_mem _)
  · rcases hPE_P.even_finrank_of_odd with ⟨k, hk⟩; omega

private lemma mul_eq_zero_of_finrank_two [FiniteDimensional K A] [CharZero K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜] {p : ZMod 2}
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (hdim : Module.finrank K A = 2)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) : mul = 0 := by
  by_contra hne
  have := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (prodSubmodule_ne_top_of_mul_ne_zero hPEN hne))
  rw [finrank_top, hdim] at this
  exact hne (mul_eq_zero_of_finrank_prodSubmodule_le_one hPEN hnd (by omega))
end CanonicalBasis

/-! ### Explicit coordinate models `A^3_2`, `A^3_3`, `A^3_4`, and `A^4_6` -/

section Models
variable {K : Type*} [Field K]

private lemma coordForm_right_zero_of_left_zero {n : ℕ} {par : Fin n → ZMod 2} {p : ZMod 2}
    {M : Matrix (Fin n) (Fin n) K}
    (hPE : IsPseudoEuclideanSuperspace (coordGrading par) p (coordForm M))
    {i : Fin n} {x : Fin n → K} (h : coordForm M (Pi.single i 1) x = 0) :
    coordForm M x (Pi.single i 1) = 0 := by
  let _ := decompositionCoordGrading (K := K) par
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  rw [← proj_zero_add_proj_one (coordGrading par) x, map_add, LinearMap.add_apply]
  have hc : ∀ a : ZMod 2, coordForm M (proj (coordGrading par) a x) (Pi.single i 1) = 0 := fun a ↦
    by rw [(isSuperSymmForm_iff.mp hS) (par i) a (Pi.single i 1) (proj (coordGrading par) a x)
          (pi_single_mem_coordGrading i 1) (proj_mem _ a x)]
       suffices h0 : coordForm M (Pi.single i 1) (proj (coordGrading par) a x) = 0 by
         rw [h0, smul_zero]
       by_cases ha : a = par i + p
       · subst ha; rw [← hH.apply_right_eq_proj (pi_single_mem_coordGrading i 1) x, h]
       · exact (isHomogeneousForm_iff.mp hH) (par i) a (Pi.single i 1)
           (proj (coordGrading par) a x) (pi_single_mem_coordGrading i 1) (proj_mem _ a x)
           fun heq ↦ ha (by
             rw [← heq, ← add_assoc, (by decide : ∀ z : ZMod 2, z + z = 0), zero_add])
  rw [hc 0, hc 1, add_zero]

private lemma pi_single_mem_prodSubmodule_of_mul {n : ℕ}
    {mul : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)} {i j k : Fin n} {a : K} (ha : a ≠ 0)
    (hm : mul (Pi.single i 1) (Pi.single j 1) = a • Pi.single k 1) :
    Pi.single k (1 : K) ∈ prodSubmodule mul := by
  have hsm := Submodule.smul_mem (prodSubmodule mul) a⁻¹
    (mul_mem_prodSubmodule mul (Pi.single i 1) (Pi.single j 1))
  rwa [hm, smul_smul, inv_mul_cancel₀ ha, one_smul] at hsm

private lemma prodSubmodule_nondegenerate_of_basis_two {n : ℕ} (par : Fin n → ZMod 2)
    (p : ZMod 2) (M : Matrix (Fin n) (Fin n) K)
    (mul : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (hPE : IsPseudoEuclideanSuperspace (coordGrading (K := K) par) p (coordForm M))
    (hmul : IsHomogeneousBilinearMap (coordGrading (K := K) par) 0 mul)
    {i₁ i₂ : Fin n} (hi₁ : Pi.single i₁ (1 : K) ∈ prodSubmodule mul)
    (hi₂ : Pi.single i₂ (1 : K) ∈ prodSubmodule mul)
    (hsp : prodSubmodule mul ≤ Submodule.span K {Pi.single i₁ (1 : K), Pi.single i₂ (1 : K)})
    (hnd2 : ∀ x : Fin n → K, x ∈ Submodule.span K {Pi.single i₁ (1 : K), Pi.single i₂ (1 : K)} →
      coordForm M x (Pi.single i₁ 1) = 0 → coordForm M x (Pi.single i₂ 1) = 0 → x = 0) :
    ((coordForm M).restrict (prodSubmodule mul)).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) par
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  let _ := decompositionSubGrading (coordGrading (K := K) par)
    (isGradedSubmodule_prodSubmodule (coordGrading (K := K) par) hmul)
  have hHP : IsHomogeneousForm (subGrading (coordGrading par) (prodSubmodule mul)) p
      ((coordForm M).restrict (prodSubmodule mul)) :=
    isHomogeneousForm_iff.mpr fun _ _ _ _ hx hy hij ↦
      (isHomogeneousForm_iff.mp hH) _ _ _ _ hx hy hij
  have hSP : IsSuperSymmForm (subGrading (coordGrading par) (prodSubmodule mul))
      ((coordForm M).restrict (prodSubmodule mul)) :=
    isSuperSymmForm_iff.mpr fun _ _ _ _ hx hy ↦ (isSuperSymmForm_iff.mp hS) _ _ _ _ hx hy
  refine (nondegenerate_iff_separatingRight hHP hSP).mpr fun x hx ↦ Subtype.ext ?_
  exact hnd2 x.1 (hsp x.2)
    (coordForm_right_zero_of_left_zero hPE (by simpa using hx ⟨Pi.single i₁ 1, hi₁⟩))
    (coordForm_right_zero_of_left_zero hPE (by simpa using hx ⟨Pi.single i₂ 1, hi₂⟩))

/-! #### Model `A^3_2(λ, ε)` -/

/-- Parity assignment `![0, 0, 0]` for the 3-dimensional model `A^3_2(λ, ε)`. -/
def modelA3_2Par : Fin 3 → ZMod 2 := fun _ ↦ 0
theorem modelA3_2Par_def (k : Fin 3) : modelA3_2Par k = 0 := by rfl
@[simp] theorem modelA3_2Par_apply (k : Fin 3) : modelA3_2Par k = 0 := by rfl

/-- Gram matrix `diag(1, ε, 1)` for `A^3_2(λ, ε)`. -/
def modelA3_2Matrix (eps : K) : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then eps else if i = 2 ∧ j = 2 then 1 else 0
theorem modelA3_2Matrix_def (eps : K) (i j : Fin 3) : modelA3_2Matrix eps i j =
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then eps else if i = 2 ∧ j = 2 then 1 else 0 :=
  by rfl
@[simp] theorem modelA3_2Matrix_apply (eps : K) (i j : Fin 3) : modelA3_2Matrix eps i j =
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then eps else if i = 2 ∧ j = 2 then 1 else 0 :=
  by rfl

/-- Structure constants for `A^3_2(λ, ε)`: `f₁ • e₁ = λ e₂`, `f₁ • e₂ = -ε λ e₁`. -/
def modelA3_2Const (lam eps : K) (i j k : Fin 3) : K :=
  if i = 2 ∧ j = 0 ∧ k = 1 then lam else if i = 2 ∧ j = 1 ∧ k = 0 then -(eps * lam) else 0
theorem modelA3_2Const_def (lam eps : K) (i j k : Fin 3) : modelA3_2Const lam eps i j k =
    if i = 2 ∧ j = 0 ∧ k = 1 then lam else if i = 2 ∧ j = 1 ∧ k = 0 then -(eps * lam) else 0 :=
  by rfl
@[simp] theorem modelA3_2Const_apply (lam eps : K) (i j k : Fin 3) :
    modelA3_2Const lam eps i j k = if i = 2 ∧ j = 0 ∧ k = 1 then lam
      else if i = 2 ∧ j = 1 ∧ k = 0 then -(eps * lam) else 0 := by rfl

/-- Bilinear form on `Fin 3 → K` for `A^3_2(λ, ε)`. -/
def modelA3_2Form (eps : K) : LinearMap.BilinForm K (Fin 3 → K) := coordForm (modelA3_2Matrix eps)
theorem modelA3_2Form_def (eps : K) : modelA3_2Form eps = coordForm (modelA3_2Matrix eps) := by rfl
@[simp] theorem modelA3_2Form_apply (eps : K) (x y : Fin 3 → K) :
    modelA3_2Form eps x y = x 0 * y 0 + eps * (x 1 * y 1) + x 2 * y 2 := by
  simp [modelA3_2Form, coordForm_apply, Fin.sum_univ_three]; ring

/-- Multiplication on `Fin 3 → K` for `A^3_2(λ, ε)`. -/
def modelA3_2Mul (lam eps : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  coordMul (modelA3_2Const lam eps)
theorem modelA3_2Mul_def (lam eps : K) :
    modelA3_2Mul lam eps = coordMul (modelA3_2Const lam eps) := by rfl
@[simp] theorem modelA3_2Mul_apply (lam eps : K) (x y : Fin 3 → K) (k : Fin 3) :
    modelA3_2Mul lam eps x y k =
      if k = 0 then -(eps * lam) * (x 2 * y 1) else if k = 1 then lam * (x 2 * y 0) else 0 := by
  simp only [modelA3_2Mul, coordMul_apply, Fin.sum_univ_three, modelA3_2Const_apply]
  fin_cases k <;> simp <;> ring

private lemma modelA3_2Matrix_nd {eps : K} (heps : eps ≠ 0) :
    ∀ x : Fin 3 → K, (∀ i, ∑ j, modelA3_2Matrix eps i j * x j = 0) → x = 0 := fun x hx ↦
  funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.sum_univ_three, modelA3_2Matrix_apply] at h0 h1 h2
    fin_cases k <;> [simpa using h0; exact (mul_eq_zero.mp (by simpa using h1)).resolve_left heps;
      simpa using h2]

/-- `A^3_2(λ, ε)` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA3_2 {lam eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA3_2Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA3_2Par) 0
      (modelA3_2Form eps) (modelA3_2Mul lam eps) := by
  intro _; have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA3_2Par 0 (modelA3_2Matrix eps)
      (fun _ _ hij ↦ absurd (by simp) hij) (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (modelA3_2Matrix_nd heps_nz),
    isNovikovSuper_coordMul_of_const modelA3_2Par (modelA3_2Const lam eps)
      (fun _ _ _ h ↦ absurd (by simp) h) (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_three, modelA3_2Const_apply]; fin_cases i <;> fin_cases j <;> simp)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_three, modelA3_2Const_apply, modelA3_2Par_apply,
          koszulSign_zero_left, one_smul]; fin_cases i <;> fin_cases j <;> simp),
    isLeftMulSkew_coordForm_coordMul_of_const modelA3_2Par (modelA3_2Matrix eps)
      (modelA3_2Const lam eps) fun i j l ↦ by
        simp only [Fin.sum_univ_three, modelA3_2Const_apply, modelA3_2Matrix_apply,
          modelA3_2Par_apply, koszulSign_zero_left, one_smul]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [mul_comm]⟩

/-- `A • A` is non-degenerate in `A^3_2(λ, ε)` whenever `λ ≠ 0` and `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA3_2 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((modelA3_2Form eps).restrict (prodSubmodule (modelA3_2Mul lam eps))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA3_2Par
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp
    (isPseudoEuclideanNovikovSuper_modelA3_2 (lam := lam) heps)
  refine prodSubmodule_nondegenerate_of_basis_two modelA3_2Par 0 (modelA3_2Matrix eps)
    (modelA3_2Mul lam eps) hPN.1 hPN.2.1.isLieAdmissibleSuper.1 (i₁ := 0) (i₂ := 1)
    (pi_single_mem_prodSubmodule_of_mul (i := 2) (j := 1) (k := 0)
      (neg_ne_zero.mpr (mul_ne_zero heps_nz hlam)) (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 2) (j := 0) (k := 1) hlam
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨-(eps * lam) * (u 2 * v 1), lam * (u 2 * v 0), by ext i; fin_cases i <;> simp⟩)
    fun x hx h0 h1 ↦ by
      obtain ⟨_, _, hab⟩ := Submodule.mem_span_pair.mp hx; ext k; fin_cases k <;>
        [simpa [Fin.sum_univ_three] using h0;
         exact (mul_eq_zero.mp (by simpa [Fin.sum_univ_three] using h1)).resolve_right heps_nz;
         simpa using (congrFun hab 2).symm]

/-! #### Models `A^3_3(λ)` and `A^3_4(λ)` -/

/-- Parity assignment `![0, 1, 1]` for the 3-dimensional models `A^3_3(λ)` and `A^3_4(λ)`. -/
def modelA3OddPar : Fin 3 → ZMod 2 := ![0, 1, 1]
theorem modelA3OddPar_def : modelA3OddPar = ![0, 1, 1] := by rfl
@[simp] theorem modelA3OddPar_zero : modelA3OddPar 0 = 0 := by rfl
@[simp] theorem modelA3OddPar_one : modelA3OddPar 1 = 1 := by rfl
@[simp] theorem modelA3OddPar_two : modelA3OddPar 2 = 1 := by rfl

/-- Gram matrix for `f₁^* ⊗ f₁^* - e₁^* ⊙ e₂^*` (`B f₁ f₁ = 1`, `B e₁ e₂ = 1`,
`B e₂ e₁ = -1`). -/
def modelA3OddMatrix : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0
theorem modelA3OddMatrix_def (i j : Fin 3) : modelA3OddMatrix (K := K) i j =
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0 :=
  by rfl
@[simp] theorem modelA3OddMatrix_apply (i j : Fin 3) : modelA3OddMatrix (K := K) i j =
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0 :=
  by rfl

/-- Bilinear form `-e₁^* ⊙ e₂^* + f₁^* ⊗ f₁^*` on `Fin 3 → K` (basis `![f₁, e₁, e₂]`). -/
def modelA3OddForm : LinearMap.BilinForm K (Fin 3 → K) := coordForm modelA3OddMatrix
theorem modelA3OddForm_def : modelA3OddForm (K := K) = coordForm modelA3OddMatrix := by rfl
@[simp] theorem modelA3OddForm_apply (x y : Fin 3 → K) :
    modelA3OddForm x y = x 0 * y 0 + x 1 * y 2 - x 2 * y 1 := by
  simp [modelA3OddForm, coordForm_apply, Fin.sum_univ_three]; ring

private lemma modelA3OddMatrix_nd :
    ∀ x : Fin 3 → K, (∀ i, ∑ j, (modelA3OddMatrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.sum_univ_three, modelA3OddMatrix_apply] at h0 h1 h2
    fin_cases k <;> [simpa using h0; simpa using neg_eq_zero.mp (by simpa using h2); simpa using h1]

/-- `modelA3OddForm` makes `(Fin 3 → K, coordGrading modelA3OddPar)` an even
pseudo-Euclidean superspace. -/
theorem isPseudoEuclideanSuperspace_modelA3OddForm :
    let _ := decompositionCoordGrading (K := K) modelA3OddPar
    IsPseudoEuclideanSuperspace (coordGrading (K := K) modelA3OddPar) 0
      (modelA3OddForm (K := K)) := by
  intro _; exact isPseudoEuclideanSuperspace_coordForm_of_matrix modelA3OddPar 0 modelA3OddMatrix
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [show (1 : ZMod 2) + 1 = 0 by decide])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA3OddMatrix_nd

private lemma isPseudoEuclideanNovikovSuper_modelA3Odd (c : Fin 3 → Fin 3 → Fin 3 → K)
    (h0 : ∀ i j k, i ≠ 0 → c i j k = 0) (h12 : ∀ j k, j = 0 ∨ k = 0 → c 0 j k = 0)
    (hskew : ∀ j l, ∑ k, c 0 j k * modelA3OddMatrix k l = -(∑ k, modelA3OddMatrix j k * c 0 l k)) :
    let _ := decompositionCoordGrading (K := K) modelA3OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA3OddPar) 0
      modelA3OddForm (coordMul c) := by
  intro _; refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_modelA3OddForm,
    isNovikovSuper_coordMul_of_const modelA3OddPar c
      (fun i j k h ↦ by
        by_cases hi : i = 0
        · subst hi; fin_cases j <;> fin_cases k <;>
            first | (exfalso; revert h; decide) | exact h12 _ _ (by simp)
        · exact h0 i j k hi)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_three]; by_cases hi : i = 0
        · subst hi; simp [h12 j 0 (Or.inr rfl), h0 1 _ _ (by decide), h0 2 _ _ (by decide)]
        · simp [h0 i j _ hi])
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_three]; by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi hj; simp
        · subst hi; simp [h0 j _ _ hj, h12 _ 0 (Or.inr rfl)]
        · subst hj; simp [h0 i _ _ hi, h12 _ 0 (Or.inr rfl)]
        · simp [h0 i _ _ hi, h0 j _ _ hj]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA3OddPar modelA3OddMatrix c fun i j l ↦ by
      by_cases hi : i = 0
      · subst hi; simpa [koszulSign_zero_left] using hskew j l
      · simp [h0 i _ _ hi]⟩

private lemma prodSubmodule_nondegenerate_modelA3Odd
    (mul : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K))
    (hmul : IsHomogeneousBilinearMap (coordGrading (K := K) modelA3OddPar) 0 mul)
    (h1 : Pi.single 1 (1 : K) ∈ prodSubmodule mul)
    (h2 : Pi.single 2 (1 : K) ∈ prodSubmodule mul)
    (hsp : prodSubmodule mul ≤ Submodule.span K {Pi.single 1 (1 : K), Pi.single 2 1}) :
    ((modelA3OddForm (K := K)).restrict (prodSubmodule mul)).Nondegenerate :=
  prodSubmodule_nondegenerate_of_basis_two modelA3OddPar 0 modelA3OddMatrix mul
    isPseudoEuclideanSuperspace_modelA3OddForm hmul (i₁ := 1) (i₂ := 2) h1 h2 hsp
    fun x hx h1' h2' ↦ by
      obtain ⟨_, _, hab⟩ := Submodule.mem_span_pair.mp hx
      have hx0 : x 0 = 0 := by simpa using (congrFun hab 0).symm
      ext k; fin_cases k <;> [exact hx0; simpa [Fin.sum_univ_three, hx0] using neg_eq_zero.mp (by
        simpa [Fin.sum_univ_three, hx0] using h2'); simpa [Fin.sum_univ_three, hx0] using h1']

/-- Structure constants for `A^3_3(λ)`: `f₁ • e₁ = λ e₁`, `f₁ • e₂ = -λ e₂`. -/
def modelA3_3Const (lam : K) (i j k : Fin 3) : K :=
  if i = 0 ∧ j = 1 ∧ k = 1 then lam else if i = 0 ∧ j = 2 ∧ k = 2 then -lam else 0
theorem modelA3_3Const_def (lam : K) (i j k : Fin 3) : modelA3_3Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 1 then lam else if i = 0 ∧ j = 2 ∧ k = 2 then -lam else 0 := by rfl
@[simp] theorem modelA3_3Const_apply (lam : K) (i j k : Fin 3) : modelA3_3Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 1 then lam else if i = 0 ∧ j = 2 ∧ k = 2 then -lam else 0 := by rfl

/-- Multiplication on `Fin 3 → K` for `A^3_3(λ)`. -/
def modelA3_3Mul (lam : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  coordMul (modelA3_3Const lam)
theorem modelA3_3Mul_def (lam : K) : modelA3_3Mul lam = coordMul (modelA3_3Const lam) := by rfl
@[simp] theorem modelA3_3Mul_apply (lam : K) (x y : Fin 3 → K) (k : Fin 3) :
    modelA3_3Mul lam x y k =
      if k = 1 then lam * (x 0 * y 1) else if k = 2 then -lam * (x 0 * y 2) else 0 := by
  simp only [modelA3_3Mul, coordMul_apply, Fin.sum_univ_three, modelA3_3Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^3_3(λ)` is an even pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA3_3 (lam : K) :
    let _ := decompositionCoordGrading (K := K) modelA3OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA3OddPar) 0
      modelA3OddForm (modelA3_3Mul lam) :=
  isPseudoEuclideanNovikovSuper_modelA3Odd (modelA3_3Const lam) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with rfl | rfl <;> simp)
    (fun j l ↦ by fin_cases j <;> fin_cases l <;> simp)

/-- `A • A` is non-degenerate in `A^3_3(λ)` whenever `λ ≠ 0`. -/
theorem prodSubmodule_nondegenerate_modelA3_3 {lam : K} (hlam : lam ≠ 0) :
    ((modelA3OddForm (K := K)).restrict (prodSubmodule (modelA3_3Mul lam))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA3OddPar
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp (isPseudoEuclideanNovikovSuper_modelA3_3 lam)
  refine prodSubmodule_nondegenerate_modelA3Odd (modelA3_3Mul lam) hPN.2.1.isLieAdmissibleSuper.1
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 1) (k := 1) hlam
      (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 2) (k := 2) (neg_ne_zero.mpr hlam)
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨lam * (u 0 * v 1), -lam * (u 0 * v 2), by ext i; fin_cases i <;> simp⟩)

/-- Structure constants for `A^3_4(λ)`: `f₁ • e₁ = λ e₂`, `f₁ • e₂ = e₁`. -/
def modelA3_4Const (lam : K) (i j k : Fin 3) : K :=
  if i = 0 ∧ j = 1 ∧ k = 2 then lam else if i = 0 ∧ j = 2 ∧ k = 1 then 1 else 0
theorem modelA3_4Const_def (lam : K) (i j k : Fin 3) : modelA3_4Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 2 then lam else if i = 0 ∧ j = 2 ∧ k = 1 then 1 else 0 := by rfl
@[simp] theorem modelA3_4Const_apply (lam : K) (i j k : Fin 3) : modelA3_4Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 2 then lam else if i = 0 ∧ j = 2 ∧ k = 1 then 1 else 0 := by rfl

/-- Multiplication on `Fin 3 → K` for `A^3_4(λ)`. -/
def modelA3_4Mul (lam : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  coordMul (modelA3_4Const lam)
theorem modelA3_4Mul_def (lam : K) : modelA3_4Mul lam = coordMul (modelA3_4Const lam) := by rfl
@[simp] theorem modelA3_4Mul_apply (lam : K) (x y : Fin 3 → K) (k : Fin 3) :
    modelA3_4Mul lam x y k =
      if k = 1 then x 0 * y 2 else if k = 2 then lam * (x 0 * y 1) else 0 := by
  simp only [modelA3_4Mul, coordMul_apply, Fin.sum_univ_three, modelA3_4Const_apply]
  fin_cases k <;> simp; ring

/-- `A^3_4(λ)` is an even pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA3_4 (lam : K) :
    let _ := decompositionCoordGrading (K := K) modelA3OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA3OddPar) 0
      modelA3OddForm (modelA3_4Mul lam) :=
  isPseudoEuclideanNovikovSuper_modelA3Odd (modelA3_4Const lam) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with rfl | rfl <;> simp)
    (fun j l ↦ by fin_cases j <;> fin_cases l <;> simp)

/-- `A • A` is non-degenerate in `A^3_4(λ)` whenever `λ ≠ 0`. -/
theorem prodSubmodule_nondegenerate_modelA3_4 {lam : K} (hlam : lam ≠ 0) :
    ((modelA3OddForm (K := K)).restrict (prodSubmodule (modelA3_4Mul lam))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA3OddPar
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp (isPseudoEuclideanNovikovSuper_modelA3_4 lam)
  refine prodSubmodule_nondegenerate_modelA3Odd (modelA3_4Mul lam) hPN.2.1.isLieAdmissibleSuper.1
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 2) (k := 1) one_ne_zero
      (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 1) (k := 2) hlam
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨u 0 * v 2, lam * (u 0 * v 1), by ext i; fin_cases i <;> simp⟩)

/-! #### Model `A^4_6(λ)` -/

/-- Parity assignment `![0, 0, 1, 1]` for the 4-dimensional odd model `A^4_6(λ)`
with homogeneous basis `![e₁, f₁, e₂, f₂]`. -/
def modelA4_6Par : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem modelA4_6Par_def : modelA4_6Par = ![0, 0, 1, 1] := by rfl
@[simp] theorem modelA4_6Par_zero : modelA4_6Par 0 = 0 := by rfl
@[simp] theorem modelA4_6Par_one : modelA4_6Par 1 = 0 := by rfl
@[simp] theorem modelA4_6Par_two : modelA4_6Par 2 = 1 := by rfl
@[simp] theorem modelA4_6Par_three : modelA4_6Par 3 = 1 := by rfl

/-- Odd Gram matrix `e₁^* ⊙ e₂^* + f₁^* ⊙ f₂^*` (`B 0 2 = B 2 0 = B 1 3 = B 3 1 = 1`). -/
def modelA4_6Matrix : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0
theorem modelA4_6Matrix_def (i j : Fin 4) : modelA4_6Matrix (K := K) i j =
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0 := by
  rfl
@[simp] theorem modelA4_6Matrix_apply (i j : Fin 4) : modelA4_6Matrix (K := K) i j =
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0 := by
  rfl

/-- Structure constants for `A^4_6(λ)`: `f₁ • e₁ = λ e₁`, `f₁ • e₂ = -λ e₂`. -/
def modelA4_6Const (lam : K) (i j k : Fin 4) : K :=
  if i = 1 ∧ j = 0 ∧ k = 0 then lam else if i = 1 ∧ j = 2 ∧ k = 2 then -lam else 0
theorem modelA4_6Const_def (lam : K) (i j k : Fin 4) : modelA4_6Const lam i j k =
    if i = 1 ∧ j = 0 ∧ k = 0 then lam else if i = 1 ∧ j = 2 ∧ k = 2 then -lam else 0 := by rfl
@[simp] theorem modelA4_6Const_apply (lam : K) (i j k : Fin 4) : modelA4_6Const lam i j k =
    if i = 1 ∧ j = 0 ∧ k = 0 then lam else if i = 1 ∧ j = 2 ∧ k = 2 then -lam else 0 := by rfl

/-- Odd bilinear form `e₁^* ⊙ e₂^* + f₁^* ⊙ f₂^*` on `Fin 4 → K` (basis `![e₁, f₁, e₂, f₂]`). -/
def modelA4_6Form : LinearMap.BilinForm K (Fin 4 → K) := coordForm modelA4_6Matrix
theorem modelA4_6Form_def : modelA4_6Form (K := K) = coordForm modelA4_6Matrix := by rfl
@[simp] theorem modelA4_6Form_apply (x y : Fin 4 → K) :
    modelA4_6Form x y = x 0 * y 2 + x 2 * y 0 + x 1 * y 3 + x 3 * y 1 := by
  simp [modelA4_6Form, coordForm_apply, Fin.sum_univ_four]; ring

/-- Multiplication on `Fin 4 → K` for `A^4_6(λ)`. -/
def modelA4_6Mul (lam : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_6Const lam)
theorem modelA4_6Mul_def (lam : K) : modelA4_6Mul lam = coordMul (modelA4_6Const lam) := by rfl
@[simp] theorem modelA4_6Mul_apply (lam : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_6Mul lam x y k =
      if k = 0 then lam * (x 1 * y 0) else if k = 2 then -lam * (x 1 * y 2) else 0 := by
  simp only [modelA4_6Mul, coordMul_apply, Fin.sum_univ_four, modelA4_6Const_apply]
  fin_cases k <;> simp <;> ring

private lemma modelA4_6Matrix_nd :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, (modelA4_6Matrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, modelA4_6Matrix_apply] at h0 h1 h2 h3
    fin_cases k <;> [simpa using h2; simpa using h3; simpa using h0; simpa using h1]

/-- `A^4_6(λ)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_6 (lam : K) :
    let _ := decompositionCoordGrading (K := K) modelA4_6Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_6Par) 1
      modelA4_6Form (modelA4_6Mul lam) := by
  intro _; refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_6Par 1 modelA4_6Matrix
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA4_6Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA4_6Par (modelA4_6Const lam)
      (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_four, modelA4_6Const_apply]; fin_cases i <;> fin_cases j <;> simp)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_four, modelA4_6Const_apply]; fin_cases i <;> fin_cases j <;> simp),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_6Par modelA4_6Matrix (modelA4_6Const lam)
      fun i j l ↦ by
        simp only [Fin.sum_univ_four, modelA4_6Const_apply, modelA4_6Matrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp⟩

/-- `A • A` is non-degenerate in `A^4_6(λ)` whenever `λ ≠ 0`. -/
theorem prodSubmodule_nondegenerate_modelA4_6 {lam : K} (hlam : lam ≠ 0) :
    ((modelA4_6Form (K := K)).restrict (prodSubmodule (modelA4_6Mul lam))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA4_6Par
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp (isPseudoEuclideanNovikovSuper_modelA4_6 lam)
  refine prodSubmodule_nondegenerate_of_basis_two modelA4_6Par 1 modelA4_6Matrix
    (modelA4_6Mul lam) hPN.1 hPN.2.1.isLieAdmissibleSuper.1 (i₁ := 0) (i₂ := 2)
    (pi_single_mem_prodSubmodule_of_mul (i := 1) (j := 0) (k := 0) hlam
      (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 1) (j := 2) (k := 2) (neg_ne_zero.mpr hlam)
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨lam * (u 1 * v 0), -lam * (u 1 * v 2), by ext i; fin_cases i <;> simp⟩)
    fun x hx h0 h2 ↦ by
      obtain ⟨_, _, hab⟩ := Submodule.mem_span_pair.mp hx
      have hx1 : x 1 = 0 := by simpa using (congrFun hab 1).symm
      have hx3 : x 3 = 0 := by simpa using (congrFun hab 3).symm
      ext k; fin_cases k <;> [simpa [Fin.sum_univ_four, hx1, hx3] using h2; exact hx1;
        simpa [Fin.sum_univ_four, hx1, hx3] using h0; exact hx3]

end Models

/-! ### Proposition `\ref{de-23}` (Even classification in dimension `≤ 3`) -/
private lemma mem_span_singleton_of_subGrading_one {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {P : Submodule K A} (hgrP : IsGradedSubmodule 𝒜 P) {j : ZMod 2}
    {e : A} (heP : e ∈ P) (hej : e ∈ 𝒜 j) (he_nz : e ≠ 0)
    (hj1 : Module.finrank K ↥(subGrading 𝒜 P j) = 1) {z : A} (hzP : z ∈ P) (hzj : z ∈ 𝒜 j) :
    ∃ c : K, z = c • e := by
  let _ := decompositionSubGrading 𝒜 hgrP
  let e' : subGrading 𝒜 P j := ⟨⟨e, heP⟩, mem_subGrading_iff.mpr hej⟩
  have hsp : Submodule.span K ({e'} : Set (subGrading 𝒜 P j)) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_singleton (fun h ↦ he_nz (congrArg (fun x ↦ x.1.1) h)), hj1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (by rw [hsp]; trivial : (⟨⟨z, hzP⟩, mem_subGrading_iff.mpr hzj⟩ : subGrading 𝒜 P j) ∈ _)
  exact ⟨c, congrArg (fun x ↦ x.1.1) hc.symm⟩

private lemma one_dim_orthogonal_unit {K A : Type*} [Field K] [CharZero K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] [IsAlgClosed K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {B : LinearMap.BilinForm K A} {P : Submodule K A}
    (hPE : IsPseudoEuclideanSuperspace 𝒜 0 B) (hgrP : IsGradedSubmodule 𝒜 P)
    (hnd : (B.restrict P).Nondegenerate) (hO1 : Module.finrank K (B.orthogonal P) = 1) :
    ∃ f₁ : A, f₁ ∈ B.orthogonal P ∧ f₁ ∈ 𝒜 0 ∧ B f₁ f₁ = 1 ∧
      Submodule.span K ({f₁} : Set A) = B.orthogonal P := by
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hgrPO := isGradedSubmodule_orthogonal hH hS hgrP
  have hPE_O := isPseudoEuclideanSuperspace_orthogonal hPE hgrP hnd
  let _ := decompositionSubGrading 𝒜 hgrPO
  have hO0_one : Module.finrank K ↥(subGrading 𝒜 (B.orthogonal P) 0) = 1 := by
    have := finrank_subGrading_split hgrPO; rcases hPE_O.even_finrank_odd_part with ⟨k, hk⟩; omega
  obtain ⟨⟨f₀, hf₀_mem⟩, hf₀_ne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hO0_one]; omega)
  have hf₀_sub_ne : f₀ ≠ 0 := fun h ↦ hf₀_ne (Subtype.ext h)
  have hf₀_top : Submodule.span K ({f₀} : Set (B.orthogonal P)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hf₀_sub_ne, hO1])
  obtain ⟨_, _, hnd_O⟩ := isPseudoEuclideanSuperspace_iff.mp hPE_O
  have hf₀_sq_nz : B f₀.1 f₀.1 ≠ 0 := fun h0 ↦ hf₀_sub_ne (hnd_O.1 f₀ fun y ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hf₀_top]; trivial : y ∈ _)
    rw [← hc, map_smul, smul_eq_mul, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply]; change c * B f₀.1 f₀.1 = 0; rw [h0, mul_zero])
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq (B f₀.1 f₀.1)).mp (IsAlgClosed.isSquare _)
  have hs_nz : s ≠ 0 := fun h0 ↦ hf₀_sq_nz (by rw [hs, h0, sq, mul_zero])
  let f₁ : A := s⁻¹ • f₀.1
  have hf₁_sq : B f₁ f₁ = 1 := by
    simp only [f₁, map_smul, LinearMap.smul_apply, smul_eq_mul]; rw [hs, sq]; field_simp [hs_nz]
  exact ⟨f₁, Submodule.smul_mem _ _ f₀.2, Submodule.smul_mem _ _ (mem_subGrading_iff.mp hf₀_mem),
    hf₁_sq, Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.smul_mem _ _ f₀.2)))
      (by rw [finrank_span_singleton (fun h0 ↦ zero_ne_one (α := K)
        (by simpa [h0] using hf₁_sq.symm)), hO1])⟩

section PropDe23
variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- Proposition `\ref{de-23}` (1): an even pseudo-Euclidean Novikov superalgebra of dimension `2`
with `A • A` non-degenerate is trivial (`mul = 0`). -/
theorem prop_de_23_dim2 {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 2)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) : mul = 0 :=
  mul_eq_zero_of_finrank_two hPEN hdim hnd

private theorem prop_de_23_dim3_even {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    [IsAlgClosed K] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 3)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) (hmul0 : mul ≠ 0)
    (hP2 : Module.finrank K (prodSubmodule mul) = 2)
    {f₁ : A} (hf₁_O : f₁ ∈ B.orthogonal (prodSubmodule mul)) (hf₁_mem : f₁ ∈ 𝒜 0)
    (hf₁_sq : B f₁ f₁ = 1) (hOf₁_top : Submodule.span K {f₁} = B.orthogonal (prodSubmodule mul))
    (hP_even : prodSubmodule mul ≤ 𝒜 0) :
    ∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
      Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3_2Par)
        mul (modelA3_2Mul lam eps) B (modelA3_2Form eps)) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1; have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hprod0 := hPEN.derived_and_prod_properties.1
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isSymm (⟨fun x y ↦ by
    simpa [LinearMap.BilinForm.restrict_apply] using
      ((isSuperSymmForm_iff.mp hS) 0 0 x.1 y.1 (hP_even x.2) (hP_even y.2)).symm⟩ :
    (B.restrict (prodSubmodule mul)).IsSymm) hnd
  let e₁ : A := (b ⟨0, by omega⟩).1; let e₂ : A := (b ⟨1, by omega⟩).1
  have he₁_P : e₁ ∈ prodSubmodule mul := (b ⟨0, by omega⟩).2
  have he₂_P : e₂ ∈ prodSubmodule mul := (b ⟨1, by omega⟩).2
  have he₁ : e₁ ∈ 𝒜 0 := hP_even he₁_P; have he₂ : e₂ ∈ 𝒜 0 := hP_even he₂_P
  have h11 : B e₁ e₁ = 1 := hb ⟨0, by omega⟩ ⟨0, by omega⟩
  have h22 : B e₂ e₂ = 1 := hb ⟨1, by omega⟩ ⟨1, by omega⟩
  have h12 : B e₁ e₂ = 0 := hb ⟨0, by omega⟩ ⟨1, by omega⟩
  have h21 : B e₂ e₁ = 0 := hb ⟨1, by omega⟩ ⟨0, by omega⟩
  have hP_sp : prodSubmodule mul = Submodule.span K {e₁, e₂} :=
    span_pair_eq_of_finrank_two hP2 he₁_P he₂_P (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hc1 := congrArg (B e₁) hc; have hc2 := congrArg (B e₂) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        smul_eq_mul, h11, h12, h21, h22, map_zero, mul_zero, mul_one, zero_add, add_zero] at hc1 hc2
      fin_cases i <;> [simpa using hc1; simpa using hc2])
  obtain ⟨α₁, β₁, hfe₁⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f₁ e₁)
  obtain ⟨α₂, β₂, hfe₂⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f₁ e₂)
  have hsk1 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f₁ e₁ hf₁_mem he₁ e₁
  have hsk2 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f₁ e₂ hf₁_mem he₂ e₂
  have hsk12 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f₁ e₁ hf₁_mem he₁ e₂
  rw [koszulSign_zero_left, one_smul, ← hfe₁] at hsk1
  rw [koszulSign_zero_left, one_smul, ← hfe₂] at hsk2
  rw [koszulSign_zero_left, one_smul, ← hfe₁, ← hfe₂] at hsk12
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h11, h12,
    h21, h22, mul_one, mul_zero, add_zero, zero_add] at hsk1 hsk2 hsk12
  have hα₁ : α₁ = 0 := eq_zero_of_eq_neg hsk1; have hβ₂ : β₂ = 0 := eq_zero_of_eq_neg hsk2
  have hα₂ : α₂ = -β₁ := by linear_combination hsk12
  have hβ₁_nz : β₁ ≠ 0 := fun h0 ↦ hmul0 (mul_eq_zero_of_prodSubmodule_eq_bot (by
    rw [prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd, ← le_bot_iff, mulSubmodule_le_iff]
    intro x hx y hy; obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp (hOf₁_top.symm ▸ hx)
    obtain ⟨_, _, rfl⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ hy)
    simp [← hfe₁, ← hfe₂, hα₁, hβ₂, hα₂, h0]))
  let v : Fin 3 → A := ![e₁, e₂, f₁]
  have hfe₁' : B f₁ e₁ = 0 := (mem_orthogonal_iff_right_of_isGraded hH hS hgrP).mp hf₁_O e₁ he₁_P
  have hfe₂' : B f₁ e₂ = 0 := (mem_orthogonal_iff_right_of_isGraded hH hS hgrP).mp hf₁_O e₂ he₂_P
  have hgram : ∀ i j, B (v i) (v j) = modelA3_2Matrix (1 : K) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [v, h11, h12, h21, h22, hfe₁', hfe₂', hf₁_O e₁ he₁_P, hf₁_O e₂ he₂_P, hf₁_sq]
  let basis := basisOfGramNondegenerate B v (modelA3_2Matrix (1 : K)) hdim hgram
    (modelA3_2Matrix_nd one_ne_zero)
  have hOf : ∀ w : A, mul w f₁ = 0 := (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom).mp
    (by rwa [← orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew])
  exact ⟨β₁, 1, hβ₁_nz, Or.inl rfl, ⟨pseudoEuclideanIso_of_basis modelA3_2Par (modelA3_2Const β₁ 1)
    (modelA3_2Matrix 1) basis (fun i ↦ by fin_cases i <;> simp [basis, v, he₁, he₂, hf₁_mem])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [basis, v, hprod0 e₁ he₁_P, hprod0 e₂ he₂_P, hOf, ← hfe₁, ← hfe₂, hα₁, hβ₂, hα₂])
    fun i j ↦ by simp [basis, hgram]⟩⟩

private theorem prop_de_23_dim3_odd_to_A3_4 [IsAlgClosed K]
    {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A} (hdim : Module.finrank K A = 3)
    {f₁ e₁ e₂ : A} (hf₁ : f₁ ∈ 𝒜 0) (he₁ : e₁ ∈ 𝒜 1) (he₂ : e₂ ∈ 𝒜 1)
    (hBB : B f₁ f₁ = 1 ∧ B f₁ e₁ = 0 ∧ B f₁ e₂ = 0 ∧ B e₁ f₁ = 0 ∧ B e₂ f₁ = 0 ∧
      B e₁ e₁ = 0 ∧ B e₂ e₂ = 0 ∧ B e₁ e₂ = 1 ∧ B e₂ e₁ = -1)
    {α₁ β₁ α₂ : K} (hdet : α₁ * α₁ + α₂ * β₁ ≠ 0) (hmul_f : mul f₁ f₁ = 0)
    (hmul_1f : mul e₁ f₁ = 0) (hmul_2f : mul e₂ f₁ = 0)
    (hmul_ee : mul e₁ e₁ = 0 ∧ mul e₁ e₂ = 0 ∧ mul e₂ e₁ = 0 ∧ mul e₂ e₂ = 0)
    (hmul_f1 : mul f₁ e₁ = α₁ • e₁ + β₁ • e₂) (hmul_f2 : mul f₁ e₂ = α₂ • e₁ - α₁ • e₂)
    (hne : α₂ ≠ 0) :
    ∃ lam : K, lam ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3OddPar)
      mul (modelA3_4Mul lam) B modelA3OddForm) := by
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq α₂).mp (IsAlgClosed.isSquare α₂)
  have hr_nz : r ≠ 0 := fun h0 ↦ hne (by rw [hr, h0, sq, mul_zero])
  let x₁ : A := r⁻¹ • (α₂ • e₁ - α₁ • e₂); let x₂ : A := r⁻¹ • e₂; let lam : K := α₁ * α₁ + α₂ * β₁
  have hx₁_mem : x₁ ∈ 𝒜 1 :=
    Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ he₁) (Submodule.smul_mem _ _ he₂))
  have hx₂_mem : x₂ ∈ 𝒜 1 := Submodule.smul_mem _ _ he₂
  have h12 : B x₁ x₂ = 1 := by
    simp only [x₁, x₂, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hBB.2.2.2.2.2.2.2.1, hBB.2.2.2.2.2.2.1, mul_one, mul_zero, sub_zero]
    rw [hr, sq]; field_simp [hr_nz]
  have h21 : B x₂ x₁ = -1 := by
    simp only [x₁, x₂, map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul,
      hBB.2.2.2.2.2.2.2.2, hBB.2.2.2.2.2.2.1, mul_zero, sub_zero]; rw [hr, sq]; field_simp [hr_nz]
  have h11 : B x₁ x₁ = 0 := by
    simp only [x₁, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hBB.2.2.2.2.2.1, hBB.2.2.2.2.2.2.2.1, hBB.2.2.2.2.2.2.2.2, hBB.2.2.2.2.2.2.1]; ring
  let v : Fin 3 → A := ![f₁, x₁, x₂]
  have hgram : ∀ i j, B (v i) (v j) = modelA3OddMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v, hBB.1, h11, h12, h21,
      show B f₁ x₁ = 0 by simp [x₁, hBB.2.1, hBB.2.2.1], show B f₁ x₂ = 0 by simp [x₂, hBB.2.2.1],
      show B x₁ f₁ = 0 by simp [x₁, map_sub, hBB.2.2.2.1, hBB.2.2.2.2.1],
      show B x₂ f₁ = 0 by simp [x₂, hBB.2.2.2.2.1],
      show B x₂ x₂ = 0 by simp [x₂, hBB.2.2.2.2.2.2.1]]
  let basis := basisOfGramNondegenerate B v modelA3OddMatrix hdim hgram modelA3OddMatrix_nd
  have hmul_fx1 : mul f₁ x₁ = lam • x₂ := by
    simp only [x₁, x₂, lam, map_smul, map_sub, hmul_f1, hmul_f2]; module
  have hmul_fx2 : mul f₁ x₂ = x₁ := by simp only [x₁, x₂, map_smul, hmul_f2]
  exact ⟨lam, hdet, ⟨pseudoEuclideanIso_of_basis modelA3OddPar (modelA3_4Const lam)
    modelA3OddMatrix basis (fun k ↦ by fin_cases k <;> simp [basis, v, hf₁, hx₁_mem, hx₂_mem])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [basis, v, x₁, x₂, map_sub, hmul_f,
      hmul_fx1, hmul_fx2, hmul_1f, hmul_2f, hmul_ee.1, hmul_ee.2.1, hmul_ee.2.2.1, hmul_ee.2.2.2])
    fun i j ↦ by simp [basis, hgram]⟩⟩

private theorem prop_de_23_dim3_odd {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    [IsAlgClosed K] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 3)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate)
    (hP2 : Module.finrank K (prodSubmodule mul) = 2)
    {f₁ : A} (hf₁_O : f₁ ∈ B.orthogonal (prodSubmodule mul)) (hf₁_mem : f₁ ∈ 𝒜 0)
    (hf₁_sq : B f₁ f₁ = 1) (hOf₁_top : Submodule.span K {f₁} = B.orthogonal (prodSubmodule mul))
    (hP_odd : prodSubmodule mul ≤ 𝒜 1) :
    (∃ lam : K, lam ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3OddPar)
      mul (modelA3_3Mul lam) B modelA3OddForm)) ∨
    (∃ lam : K, lam ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3OddPar)
      mul (modelA3_4Mul lam) B modelA3OddForm)) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1; have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hPE_P := isPseudoEuclideanSuperspace_restrict hPE hnd
  have hprod0 := hPEN.derived_and_prod_properties.1
  have hAlt_P : (B.restrict (prodSubmodule mul)).IsAlt := fun x ↦ eq_zero_of_eq_neg <| by
    simpa only [koszulSign_one_one, Units.neg_smul, one_smul, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply] using
      (isSuperSymmForm_iff.mp hS) 1 1 x.1 x.1 (hP_odd x.2) (hP_odd x.2)
  obtain ⟨⟨e₁, he₁_P⟩, ⟨e₂, he₂_P⟩, hli_P, h12, h21, h11, h22⟩ :=
    exists_symplectic_pair_of_finrank_two hP2 hAlt_P hnd
  have he₁ : e₁ ∈ 𝒜 1 := hP_odd he₁_P; have he₂ : e₂ ∈ 𝒜 1 := hP_odd he₂_P
  have hP_sp : prodSubmodule mul = Submodule.span K {e₁, e₂} := span_pair_eq_of_sub_pair hP2 hli_P
  have hli := linearIndependent_coe_of_sub hli_P
  obtain ⟨α₁, β₁, hfe₁⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f₁ e₁)
  obtain ⟨α₂, β₂, hfe₂⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f₁ e₂)
  have hsk12 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 1 f₁ e₁ hf₁_mem he₁ e₂
  rw [koszulSign_zero_left, one_smul, ← hfe₁, ← hfe₂] at hsk12
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    show B e₁ e₁ = 0 from h11, show B e₁ e₂ = 1 from h12, show B e₂ e₂ = 0 from h22,
    mul_one, mul_zero, add_zero, zero_add] at hsk12
  have hβ₂ : β₂ = -α₁ := by linear_combination hsk12
  have hfe₁' : B f₁ e₁ = 0 := (mem_orthogonal_iff_right_of_isGraded hH hS hgrP).mp hf₁_O e₁ he₁_P
  have hfe₂' : B f₁ e₂ = 0 := (mem_orthogonal_iff_right_of_isGraded hH hS hgrP).mp hf₁_O e₂ he₂_P
  have he₁f : B e₁ f₁ = 0 := hf₁_O e₁ he₁_P; have he₂f : B e₂ f₁ = 0 := hf₁_O e₂ he₂_P
  have hOf : ∀ v : A, mul v f₁ = 0 := (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom).mp
    (by rwa [← orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew])
  have hmul_ee : mul e₁ e₁ = 0 ∧ mul e₁ e₂ = 0 ∧ mul e₂ e₁ = 0 ∧ mul e₂ e₂ = 0 :=
    ⟨hprod0 e₁ he₁_P e₁, hprod0 e₁ he₁_P e₂, hprod0 e₂ he₂_P e₁, hprod0 e₂ he₂_P e₂⟩
  have hdet : α₁ * α₁ + α₂ * β₁ ≠ 0 := fun h0 ↦ by
    let _ := decompositionSubGrading 𝒜 hgrP
    obtain ⟨hH_P, hS_P, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE_P
    have hkill : ∀ w : A, w ∈ prodSubmodule mul → B w (mul f₁ e₁) = 0 →
        B w (mul f₁ e₂) = 0 → w = 0 := fun w hwP hw1 hw2 ↦ congrArg Subtype.val <|
      (nondegenerate_iff_separatingLeft hH_P hS_P).mp hnd ⟨w, hwP⟩ fun y ↦ by
        have hyM : y.1 ∈ mulSubmodule mul (B.orthogonal (prodSubmodule mul)) (prodSubmodule mul) :=
          prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd ▸ y.2
        exact (mulSubmodule_le_iff (U := LinearMap.ker (B w))).mpr (fun a ha b hb ↦ by
          obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp (hOf₁_top.symm ▸ ha)
          obtain ⟨_, _, rfl⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ hb); simp [hw1, hw2]) hyM
    have hli' := Fintype.linearIndependent_iff.mp hli
    by_cases hα₂ : α₂ ≠ 0
    · exact hα₂ (hli' ![α₂, -α₁] (by
        have hw0 := hkill (α₂ • e₁ - α₁ • e₂)
          (sub_mem (Submodule.smul_mem _ _ he₁_P) (Submodule.smul_mem _ _ he₂_P))
          (by rw [← hfe₁]; simp [map_smul, map_sub, show B e₁ e₁ = 0 from h11,
            show B e₁ e₂ = 1 from h12, show B e₂ e₁ = -1 from h21, show B e₂ e₂ = 0 from h22]
              linear_combination h0)
          (by rw [← hfe₂, hβ₂]; simp [map_smul, map_sub, map_add, show B e₁ e₁ = 0 from h11,
            show B e₁ e₂ = 1 from h12, show B e₂ e₁ = -1 from h21, show B e₂ e₂ = 0 from h22])
        simpa [Fin.sum_univ_two, sub_eq_add_neg] using hw0) 0)
    · push Not at hα₂; have hα₁ : α₁ = 0 := mul_self_eq_zero.mp (by simpa [hα₂] using h0)
      have hw0 := hkill e₂ he₂_P (by rw [← hfe₁]; simp [hα₁, show B e₂ e₂ = 0 from h22])
        (by rw [← hfe₂, hβ₂]; simp [hα₁, hα₂])
      exact one_ne_zero (hli' ![0, 1] (by simpa [Fin.sum_univ_two] using hw0) 1)
  by_cases hα₂_nz : α₂ ≠ 0
  · exact Or.inr (prop_de_23_dim3_odd_to_A3_4 hdim hf₁_mem he₁ he₂ ⟨hf₁_sq, hfe₁', hfe₂', he₁f,
      he₂f, h11, h22, h12, h21⟩ hdet (hOf f₁) (hOf e₁) (hOf e₂) hmul_ee hfe₁.symm
      (by rw [← hfe₂, hβ₂]; module) hα₂_nz)
  · push Not at hα₂_nz; by_cases hβ₁_nz : β₁ ≠ 0
    · have hdet' : (-α₁) * (-α₁) + (-β₁) * (-α₂) ≠ 0 := fun h ↦ hdet (by linear_combination h)
      exact Or.inr (prop_de_23_dim3_odd_to_A3_4 hdim hf₁_mem he₂ (neg_mem he₁) ⟨hf₁_sq, hfe₂',
        by simp [hfe₁'], he₂f, by simp [he₁f], h22, by simp [show B e₁ e₁ = 0 from h11],
        by simp [show B e₂ e₁ = -1 from h21], by simp [show B e₁ e₂ = 1 from h12]⟩
        hdet' (hOf f₁) (hOf e₂) (by simp [hOf e₁])
        ⟨hmul_ee.2.2.2, by simp [hmul_ee.2.2.1], by simp [hmul_ee.2.1], by simp [hmul_ee.1]⟩
        (by rw [← hfe₂, hβ₂, hα₂_nz]; module) (by rw [map_neg, ← hfe₁]; module)
        (neg_ne_zero.mpr hβ₁_nz))
    · push Not at hβ₁_nz; have hα₁_nz : α₁ ≠ 0 := fun h0 ↦ hdet (by simp [h0, hα₂_nz])
      let v : Fin 3 → A := ![f₁, e₁, e₂]
      have hgram : ∀ i j, B (v i) (v j) = modelA3OddMatrix i j := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [v, hf₁_sq, hfe₁', hfe₂', he₁f, he₂f,
          show B e₁ e₁ = 0 from h11, show B e₁ e₂ = 1 from h12,
          show B e₂ e₁ = -1 from h21, show B e₂ e₂ = 0 from h22]
      let basis := basisOfGramNondegenerate B v modelA3OddMatrix hdim hgram modelA3OddMatrix_nd
      exact Or.inl ⟨α₁, hα₁_nz, ⟨pseudoEuclideanIso_of_basis modelA3OddPar (modelA3_3Const α₁)
        modelA3OddMatrix basis (fun i ↦ by fin_cases i <;> simp [basis, v, hf₁_mem, he₁, he₂])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;>
          simp [basis, v, hOf, hmul_ee.1, hmul_ee.2.1, hmul_ee.2.2.1, hmul_ee.2.2.2,
            ← hfe₁, ← hfe₂, hβ₁_nz, hα₂_nz, hβ₂]) fun i j ↦ by simp [basis, hgram]⟩⟩

/-- Proposition `\ref{de-23}` (2): an even pseudo-Euclidean Novikov superalgebra of dimension `3`
with `A • A` non-degenerate is either trivial (`mul = 0`) or isomorphic to one of `A^3_2(λ, ε)`,
`A^3_3(λ)`, or `A^3_4(λ)` (`λ ≠ 0`, `ε ∈ {1, -1}`). -/
theorem prop_de_23_dim3 [IsAlgClosed K] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 3)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) :
    mul = 0 ∨
      (∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3_2Par)
          mul (modelA3_2Mul lam eps) B (modelA3_2Form eps))) ∨
      (∃ lam : K, lam ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3OddPar)
        mul (modelA3_3Mul lam) B modelA3OddForm)) ∨
      (∃ lam : K, lam ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3OddPar)
        mul (modelA3_4Mul lam) B modelA3OddForm)) := by
  by_cases hmul0 : mul = 0; · exact Or.inl hmul0
  have hP_lt3 : Module.finrank K (prodSubmodule mul) < 3 := by
    rw [← hdim, ← finrank_top K A]; exact Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (prodSubmodule_ne_top_of_mul_ne_zero hPEN hmul0))
  have hP_ge2 : 2 ≤ Module.finrank K (prodSubmodule mul) := by
    by_contra! hle; exact hmul0 (mul_eq_zero_of_finrank_prodSubmodule_le_one hPEN hnd (by omega))
  have hP2 : Module.finrank K (prodSubmodule mul) = 2 := by omega
  obtain ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hNov.isLieAdmissibleSuper.1
  have hO1 : Module.finrank K (B.orthogonal (prodSubmodule mul)) = 1 := by
    have := finrank_add_finrank_orthogonal_of_nondegenerate hPE hgrP hnd; omega
  obtain ⟨f₁, hf₁_O, hf₁_mem, hf₁_sq, hOf₁_top⟩ := one_dim_orthogonal_unit hPE hgrP hnd hO1
  have hPE_P := isPseudoEuclideanSuperspace_restrict hPE hnd
  let _ := decompositionSubGrading 𝒜 hgrP
  have hP_sum := finrank_subGrading_split hgrP; rw [hP2] at hP_sum
  rcases hPE_P.even_finrank_odd_part with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Or.inr (Or.inl (prop_de_23_dim3_even hPEN hdim hnd hmul0 hP2 hf₁_O hf₁_mem hf₁_sq
      hOf₁_top (subGrading_le_of_finrank_zero hgrP 0 1 (by decide) (by omega))))
  · rcases prop_de_23_dim3_odd hPEN hdim hnd hP2 hf₁_O hf₁_mem hf₁_sq hOf₁_top
      (subGrading_le_of_finrank_zero hgrP 1 0 (by decide) (by omega)) with h3 | h4
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
end PropDe23

/-! ### Theorem `\ref{de-24}` (Odd classification in dimension `≤ 4`) -/
section ThmDe24
variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- Theorem `\ref{de-24}` (1): an odd pseudo-Euclidean Novikov superalgebra of dimension `2`
with `A • A` non-degenerate is trivial (`mul = 0`). -/
theorem theorem_de_24_dim2 {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) (hdim : Module.finrank K A = 2)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) : mul = 0 :=
  mul_eq_zero_of_finrank_two hPEN hdim hnd

/-- Theorem `\ref{de-24}` (2): an odd pseudo-Euclidean Novikov superalgebra of dimension `4`
with `A • A` non-degenerate is either trivial (`mul = 0`) or isomorphic to `A^4_6(λ)` for some
`λ ≠ 0`. -/
theorem theorem_de_24_dim4 {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) (hdim : Module.finrank K A = 4)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) :
    mul = 0 ∨
      ∃ lam : K, lam ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_6Par)
        mul (modelA4_6Mul lam) B modelA4_6Form) := by
  by_cases hmul0 : mul = 0; · exact Or.inl hmul0
  have hP_lt4 : Module.finrank K (prodSubmodule mul) < 4 := by
    rw [← hdim, ← finrank_top K A]; exact Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (prodSubmodule_ne_top_of_mul_ne_zero hPEN hmul0))
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1; have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hPE_P := isPseudoEuclideanSuperspace_restrict hPE hnd
  have hPE_O := isPseudoEuclideanSuperspace_orthogonal hPE hgrP hnd
  let _ := decompositionSubGrading 𝒜 hgrP
  have hP_pos : 0 < Module.finrank K (prodSubmodule mul) := Nat.pos_of_ne_zero fun h0 ↦
    hmul0 (mul_eq_zero_of_prodSubmodule_eq_bot (Submodule.finrank_eq_zero.mp h0))
  have hP2 : Module.finrank K (prodSubmodule mul) = 2 := by
    rcases hPE_P.even_finrank_of_odd with ⟨k, hk⟩; omega
  have hO2 : Module.finrank K (B.orthogonal (prodSubmodule mul)) = 2 := by
    have := finrank_add_finrank_orthogonal_of_nondegenerate hPE hgrP hnd; omega
  let _ := decompositionSubGrading 𝒜 (isGradedSubmodule_orthogonal hH hS hgrP)
  obtain ⟨⟨e₁, he₁_P⟩, he₁_m, ⟨e₂, he₂_P⟩, he₂_m, hli_P, h12_P, h21_P, h11_P, h22_P⟩ :=
    exists_odd_pair_of_finrank_two hPE_P hP2
  obtain ⟨⟨f₁, hf₁_O⟩, hf₁_m, ⟨f₂, hf₂_O⟩, hf₂_m, hli_O, h12_O, h21_O, h11_O, h22_O⟩ :=
    exists_odd_pair_of_finrank_two hPE_O hO2
  have he₁ := mem_subGrading_iff.mp he₁_m; have he₂ := mem_subGrading_iff.mp he₂_m
  have hf₁ := mem_subGrading_iff.mp hf₁_m; have hf₂ := mem_subGrading_iff.mp hf₂_m
  have hP0_1 : Module.finrank K ↥(subGrading 𝒜 (prodSubmodule mul) 0) = 1 := by
    have hs := finrank_subGrading_split hgrP
    rw [hP2, ← hPE_P.finrank_even_eq_finrank_odd] at hs; omega
  have hP1_1 : Module.finrank K ↥(subGrading 𝒜 (prodSubmodule mul) 1) = 1 := by
    rwa [← hPE_P.finrank_even_eq_finrank_odd]
  have he₁_nz : e₁ ≠ 0 := fun h ↦ zero_ne_one (α := K) (by simp [h] at h12_P)
  have he₂_nz : e₂ ≠ 0 := fun h ↦ zero_ne_one (α := K) (by simp [h] at h21_P)
  obtain ⟨α, h11⟩ := mem_span_singleton_of_subGrading_one hgrP he₁_P he₁ he₁_nz hP0_1
    (mul_mem_prodSubmodule mul f₁ e₁) (by simpa using hhom hf₁ he₁)
  obtain ⟨β, h12⟩ := mem_span_singleton_of_subGrading_one hgrP he₂_P he₂ he₂_nz hP1_1
    (mul_mem_prodSubmodule mul f₁ e₂) (by simpa using hhom hf₁ he₂)
  obtain ⟨α₁, h21⟩ := mem_span_singleton_of_subGrading_one hgrP he₂_P he₂ he₂_nz hP1_1
    (mul_mem_prodSubmodule mul f₂ e₁) (by simpa using hhom hf₂ he₁)
  obtain ⟨β₁, h22⟩ := mem_span_singleton_of_subGrading_one hgrP he₁_P he₁ he₁_nz hP0_1
    (mul_mem_prodSubmodule mul f₂ e₂)
    (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hhom hf₂ he₂)
  have hsk1 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f₁ e₁ hf₁ he₁ e₂
  rw [koszulSign_zero_left, one_smul, h11, h12] at hsk1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, show B e₁ e₂ = 1 from h12_P] at hsk1
  have hβ_eq : β = -α := by linear_combination hsk1
  have hsk2 := (isLeftMulSkew_iff 𝒜).mp hSkew 1 0 f₂ e₁ hf₂ he₁ e₁
  rw [koszulSign_zero_right, one_smul, h21] at hsk2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    show B e₂ e₁ = 1 from h21_P, show B e₁ e₂ = 1 from h12_P] at hsk2
  have hα₁0 : α₁ = 0 := eq_zero_of_eq_neg (by linear_combination hsk2)
  have hP_sp : prodSubmodule mul = Submodule.span K {e₁, e₂} := span_pair_eq_of_sub_pair hP2 hli_P
  have hO_sp : B.orthogonal (prodSubmodule mul) = Submodule.span K {f₁, f₂} :=
    span_pair_eq_of_sub_pair hO2 hli_O
  have hprod0 := hPEN.derived_and_prod_properties.1
  have hOf : ∀ x ∈ B.orthogonal (prodSubmodule mul), ∀ v : A, mul v x = 0 := fun x hx ↦
    (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom).mp
      (by rwa [← orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew])
  have hα_nz : α ≠ 0 := fun h0 ↦ by
    have hβ0 : β = 0 := by rw [hβ_eq, h0, neg_zero]
    have hP_le : prodSubmodule mul ≤ Submodule.span K ({e₁} : Set A) := by
      rw [prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd, mulSubmodule_le_iff]; intro x hx y hy
      obtain ⟨_, _, rfl⟩ := Submodule.mem_span_pair.mp (hO_sp ▸ hx)
      obtain ⟨_, _, rfl⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ hy)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        h11, h12, h21, h22, h0, hβ0, hα₁0, zero_smul, smul_zero, add_zero, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton e₁))))
    have hle1 : Module.finrank K (prodSubmodule mul) ≤ 1 :=
      (Submodule.finrank_mono hP_le).trans (by simpa using finrank_span_le_card ({e₁} : Set A))
    omega
  have hcomm_e₂ := congrArg (fun f ↦ f e₂) (hPEN.eq_kly0.2.2.1 0 1 f₁ f₂ hf₁ hf₂)
  simp only [supercommutator_linearMap_apply, leftMul_apply, koszulSign_zero_left, one_smul,
    LinearMap.zero_apply, sub_eq_zero] at hcomm_e₂
  rw [h22, map_smul, h11, h12, hβ_eq, map_smul, h22] at hcomm_e₂
  have hβ₁0 : β₁ = 0 := by
    have hdiff : ((2 * α) * β₁) • e₁ = 0 := by
      have : (β₁ * α) • e₁ - (-α * β₁) • e₁ = 0 :=
        sub_eq_zero.mpr (by simpa [smul_smul, neg_mul] using hcomm_e₂)
      simpa only [← sub_smul, show β₁ * α - -α * β₁ = 2 * α * β₁ by ring] using this
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right he₁_nz)).resolve_left
      (mul_ne_zero two_ne_zero hα_nz)
  let v : Fin 4 → A := ![e₁, f₁, e₂, f₂]
  have hOR : ∀ {x : A}, x ∈ B.orthogonal (prodSubmodule mul) ↔ ∀ y ∈ prodSubmodule mul, B x y = 0 :=
    fun {x} ↦ mem_orthogonal_iff_right_of_isGraded hH hS hgrP
  have hgram : ∀ i j, B (v i) (v j) = modelA4_6Matrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v, show B e₁ e₁ = 0 from h11_P,
      show B e₁ e₂ = 1 from h12_P, show B e₂ e₁ = 1 from h21_P, show B e₂ e₂ = 0 from h22_P,
      show B f₁ f₁ = 0 from h11_O, show B f₁ f₂ = 1 from h12_O, show B f₂ f₁ = 1 from h21_O,
      show B f₂ f₂ = 0 from h22_O, hf₁_O e₁ he₁_P, hf₁_O e₂ he₂_P, hf₂_O e₁ he₁_P, hf₂_O e₂ he₂_P,
      hOR.mp hf₁_O e₁ he₁_P, hOR.mp hf₂_O e₁ he₁_P, hOR.mp hf₁_O e₂ he₂_P, hOR.mp hf₂_O e₂ he₂_P]
  let basis := basisOfGramNondegenerate B v modelA4_6Matrix hdim hgram modelA4_6Matrix_nd
  exact Or.inr ⟨α, hα_nz, ⟨pseudoEuclideanIso_of_basis modelA4_6Par (modelA4_6Const α)
    modelA4_6Matrix basis (fun i ↦ by fin_cases i <;> simp [basis, v, he₁, hf₁, he₂, hf₂])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [basis, v, hprod0 e₁ he₁_P, hprod0 e₂ he₂_P, hOf f₁ hf₁_O, hOf f₂ hf₂_O,
        h11, h12, hβ_eq, h21, h22, hα₁0, hβ₁0]) fun i j ↦ by simp [basis, hgram]⟩⟩
end ThmDe24
end Papers.arxiv_2605_20775
