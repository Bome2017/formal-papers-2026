module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, Daniel Panario, Qiang Wang, "Constructions of complete permutations over
   $\mathbb{F}_q^n$", arXiv:2609.05564 (v1), https://arxiv.org/abs/2609.05564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05564.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linearly Extended Permutations and Complete Permutations over $\mathbb{F}_q^n$

This module formalizes Lemma 2.3 and Section 3 of Hasan, Kaur, Kumar, Panario, and Wang
(`arXiv:2609.05564v1`), analyzing the bijectivity and complete permutation properties of
linearly extended mappings
$$F(X) = T\bigl(X + B^t f(AX)\bigr)$$
over a finite field $K$, without requiring $AB^t = 0$:

1. **Linearly extended and induced mappings (`linExtMap`, `linExtInducedG`, `linExtInducedH1`,
   `linExtInducedH2`)**: the extended transformation $F : K^n \to K^n$ and the reduced maps
   $g(X) = X + AB^t f(X)$, $h_1(X) = X + A(T + \mathbf{I}_n)^{-1} T B^t f(X)$, and
   $h_2(X) = C T B^t f(X)$ on $K^m$.
2. **AGW bijectivity reduction (`bijective_linExtMap_iff`, Theorem 3.1)**: $F$ is bijective on
   $K^n$ if and only if $g$ is bijective on $K^m$, recovering Gravel--Panario's $AB^t = 0$
   extension (`bijective_linExtMap_of_mul_transpose_eq_zero`, Lemma 2.3) and the differential
   kernel criterion (`bijective_linExtMap_of_sub_mem_ker`, Theorem 3.2).
3. **Orthogonal-system extensions and counting (`bijective_linExtMap_of_orthogonalSystem`,
   `bijective_linExtMap_of_orthogonalPolySystem`, Theorem 3.3; `card_function_space_eq`,
   `card_orthogonal_extension_family_eq`, Remark 3.4)**: extending orthogonal systems
   $(g_1, \dots, g_k)$ when $AB^t = \mathrm{diag}(\mathbf{I}_k, \mathbf{0})$ with
   $k < \min(m, n - m)$, and enumerating the $(q^k)!\, q^{(n - m - k)q^m}$ constructed maps.
4. **Complete permutation characterization (`isCompletePermutation_linExtMap_iff`,
   Theorem 3.5)**: complete three-regime rank classification ($\mathrm{rank}(T + \mathbf{I}_n)
   = n$, $= n - m$, or $\in (n - m, n)$) for $F$ to be a complete permutation over $K^n$.

## Main declarations

- `Papers.arxiv_2609_05564.linExtMap`, `Papers.arxiv_2609_05564.linExtInducedG`,
  `Papers.arxiv_2609_05564.linExtInducedH1`, `Papers.arxiv_2609_05564.linExtInducedH2`:
  the extended map $F$ and its induced maps $g, h_1, h_2$.
- `Papers.arxiv_2609_05564.bijective_linExtMap_iff`: Theorem 3.1.
- `Papers.arxiv_2609_05564.bijective_linExtMap_of_mul_transpose_eq_zero`: Lemma 2.3.
- `Papers.arxiv_2609_05564.bijective_linExtMap_of_sub_mem_ker`: Theorem 3.2.
- `Papers.arxiv_2609_05564.bijective_linExtMap_of_orthogonalSystem`,
  `Papers.arxiv_2609_05564.bijective_linExtMap_of_orthogonalPolySystem`: Theorem 3.3.
- `Papers.arxiv_2609_05564.card_function_space_eq`,
  `Papers.arxiv_2609_05564.card_orthogonal_extension_family_eq`: Remark 3.4.
- `Papers.arxiv_2609_05564.isCompletePermutation_linExtMap_iff`: Theorem 3.5.

## Source correspondence

- `FinalVersion.tex`:
  - Section 2 Lemma 2.3 (`\label{l21}`, `\cite[Lemma 1]{GP}`):
    `bijective_linExtMap_of_mul_transpose_eq_zero`.
  - Section 3 Theorem 3.1: `bijective_linExtMap_iff`.
  - Section 3 Theorem 3.2: `bijective_linExtMap_of_sub_mem_ker`.
  - Section 3 Theorem 3.3: `topLeftIdBlock`, `orthogonalExtensionFun`,
    `bijective_linExtMap_of_orthogonalSystem`, `bijective_linExtMap_of_orthogonalPolySystem`.
  - Section 3 Remark 3.4: `card_function_space_eq`, `card_orthogonal_extension_family_eq`.
  - Section 3 Theorem 3.5: `bijective_linExtInducedH2_iff_of_fullRank`,
    `isCompletePermutation_linExtMap_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Nat

namespace Papers.arxiv_2609_05564

/-! ### 1. Linearly Extended Mappings and Induced Maps -/

section Definitions

variable {K : Type*} [Field K] {m n : ℕ}

/-- The linearly extended mapping $F(X) = T(X + B^t f(AX))$ on $K^n$ determined by
$T \in K^{n \times n}$, $A \in K^{m \times n}$, $B \in K^{(n - m) \times n}$, and
$f : K^m \to K^{n - m}$. -/
def linExtMap (T : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin n → K) : Fin n → K :=
  T.mulVec (X + Bᵀ.mulVec (f (A.mulVec X)))

/-- Definitional unfolding of `linExtMap`. -/
theorem linExtMap_def (T : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin n → K) :
    linExtMap T A B f X = T.mulVec (X + Bᵀ.mulVec (f (A.mulVec X))) :=
  rfl

/-- Evaluation simp lemma for `linExtMap`. -/
@[simp, grind =]
theorem linExtMap_apply (T : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin n → K) :
    linExtMap T A B f X = T.mulVec (X + Bᵀ.mulVec (f (A.mulVec X))) :=
  rfl

/-- The induced mapping $g(X) = X + A B^t f(X)$ on $K^m$. -/
def linExtInducedG (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) (X : Fin m → K) : Fin m → K :=
  X + (A * Bᵀ).mulVec (f X)

/-- Definitional unfolding of `linExtInducedG`. -/
theorem linExtInducedG_def (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) (X : Fin m → K) :
    linExtInducedG A B f X = X + (A * Bᵀ).mulVec (f X) :=
  rfl

/-- Evaluation simp lemma for `linExtInducedG`. -/
@[simp, grind =]
theorem linExtInducedG_apply (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) (X : Fin m → K) :
    linExtInducedG A B f X = X + (A * Bᵀ).mulVec (f X) :=
  rfl

/-- The induced mapping $h_1(X) = X + A(T + \mathbf{I}_n)^{-1} T B^t f(X)$ on $K^m$. -/
noncomputable def linExtInducedH1 (T : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin m → K) : Fin m → K :=
  X + (A * (T + 1)⁻¹ * T * Bᵀ).mulVec (f X)

/-- Definitional unfolding of `linExtInducedH1`. -/
theorem linExtInducedH1_def (T : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin m → K) :
    linExtInducedH1 T A B f X = X + (A * (T + 1)⁻¹ * T * Bᵀ).mulVec (f X) :=
  rfl

/-- Evaluation simp lemma for `linExtInducedH1`. -/
@[simp, grind =]
theorem linExtInducedH1_apply (T : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin m → K) :
    linExtInducedH1 T A B f X = X + (A * (T + 1)⁻¹ * T * Bᵀ).mulVec (f X) :=
  rfl

/-- The induced mapping $h_2(X) = C T B^t f(X)$ on $K^m$. -/
def linExtInducedH2 (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin m → K) : Fin m → K :=
  (C * T * Bᵀ).mulVec (f X)

/-- Definitional unfolding of `linExtInducedH2`. -/
theorem linExtInducedH2_def (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin m → K) :
    linExtInducedH2 C T B f X = (C * T * Bᵀ).mulVec (f X) :=
  rfl

/-- Evaluation simp lemma for `linExtInducedH2`. -/
@[simp, grind =]
theorem linExtInducedH2_apply (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin m → K) :
    linExtInducedH2 C T B f X = (C * T * Bᵀ).mulVec (f X) :=
  rfl

end Definitions

/-! ### 2. Invertibility and Bijectivity Criteria (Theorems 3.1, 3.2, and Lemma 2.3) -/

section Bijectivity

variable {K : Type*} [Field K]

private theorem inv_mul_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private theorem isUnit_of_rank_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : M.rank = n) :
    IsUnit M := by
  have hsurj : Function.Surjective M.mulVecLin := surjective_mulVec_of_rank_eq hM
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective M.mulVecLin hbij
  have hunit_lin : IsUnit (Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) M) := by
    have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) M = M.mulVecLin := by
      ext x i
      simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2]
    refine ⟨⟨e.toLinearMap, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · exact LinearMap.ext fun x ↦ e.apply_symm_apply x
    · exact LinearMap.ext fun x ↦ e.symm_apply_apply x
  exact (Matrix.isUnit_toLin_iff (Pi.basisFun K (Fin n))).mp hunit_lin

private theorem surjective_mul_inv_mulVec {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} {M : Matrix (Fin n) (Fin n) K}
    (hA : A.rank = m) (hM : IsUnit M) :
    Function.Surjective (A * M⁻¹).mulVec := by
  have hAsurj : Function.Surjective A.mulVec := surjective_mulVec_of_rank_eq hA
  have hMinv_surj : Function.Surjective M⁻¹.mulVec := by
    intro y
    refine ⟨M.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, inv_mul_of_isUnit hM, Matrix.one_mulVec]
  intro z
  obtain ⟨y, rfl⟩ := hAsurj z
  obtain ⟨x, rfl⟩ := hMinv_surj y
  exact ⟨x, (Matrix.mulVec_mulVec x A M⁻¹).symm⟩

/-- **Theorem 3.1**: for $T \in \mathrm{GL}_n(K)$ and $A \in K^{m \times n}$ of
full row rank $m$ over a finite field $K$, the linearly extended map
$F(X) = T(X + B^t f(AX))$ is bijective on $K^n$ if and only if $g(X) = X + A B^t f(X)$ is
bijective on $K^m$. -/
theorem bijective_linExtMap_iff [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    (hT : IsUnit T) (hA : A.rank = m)
    (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) :
    Function.Bijective (linExtMap T A B f) ↔ Function.Bijective (linExtInducedG A B f) := by
  have hcomm :
      (A * T⁻¹).mulVec ∘ linExtMap T A B f = linExtInducedG A B f ∘ A.mulVec := by
    funext X
    simp only [Function.comp_apply, linExtMap_apply, linExtInducedG_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, inv_mul_of_isUnit hT, Matrix.mul_one,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hlam' : Function.Surjective (A * T⁻¹).mulVec := surjective_mul_inv_mulVec hA hT
  rw [agw_criterion (rfl : Nat.card (Fin m → K) = Nat.card (Fin m → K)) hcomm hlam']
  refine ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, fun s X hX Y hY hF ↦ ?_⟩⟩
  rw [Set.mem_ofPred_eq] at hX hY
  have hF' :
      T⁻¹.mulVec (linExtMap T A B f X) = T⁻¹.mulVec (linExtMap T A B f Y) :=
    congrArg T⁻¹.mulVec hF
  simp only [linExtMap_apply, Matrix.mulVec_mulVec, inv_mul_of_isUnit hT,
    Matrix.one_mulVec, hX, hY] at hF'
  exact add_right_cancel hF'

/-- **Lemma 2.3 (`\label{l21}`, Gravel--Panario)**: when $A B^t = 0$, every map
$f : K^m \to K^{n - m}$ extends to a bijection $F(X) = T(X + B^t f(AX))$ over $K^n$. -/
theorem bijective_linExtMap_of_mul_transpose_eq_zero [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {B : Matrix (Fin (n - m)) (Fin n) K}
    (hT : IsUnit T) (hA : A.rank = m) (hAB : A * Bᵀ = 0)
    (f : (Fin m → K) → (Fin (n - m) → K)) :
    Function.Bijective (linExtMap T A B f) := by
  rw [bijective_linExtMap_iff hT hA B f]
  have hid : linExtInducedG A B f = id := by
    funext X
    simp [linExtInducedG_apply, hAB]
  rw [hid]
  exact Function.bijective_id

/-- **Theorem 3.2**: if $f(X + a) - f(X) \in \ker(A B^t)$ for every nonzero
$a \in K^m$, then $F(X) = T(X + B^t f(AX))$ is bijective over $K^n$. -/
theorem bijective_linExtMap_of_sub_mem_ker [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {B : Matrix (Fin (n - m)) (Fin n) K}
    (hT : IsUnit T) (hA : A.rank = m)
    {f : (Fin m → K) → (Fin (n - m) → K)}
    (hf : ∀ X a : Fin m → K, a ≠ 0 → f (X + a) - f X ∈ LinearMap.ker (A * Bᵀ).mulVecLin) :
    Function.Bijective (linExtMap T A B f) := by
  rw [bijective_linExtMap_iff hT hA B f, ← Finite.injective_iff_bijective]
  intro Y₁ Y₂ hg
  by_contra hne
  have ha : Y₁ - Y₂ ≠ 0 := sub_ne_zero.mpr hne
  have hker := hf Y₂ (Y₁ - Y₂) ha
  rw [add_sub_cancel, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
    sub_eq_zero] at hker
  simp only [linExtInducedG_apply] at hg
  rw [hker] at hg
  exact hne (add_right_cancel hg)

end Bijectivity

/-! ### 3. Orthogonal-System Extensions and Counting (Theorem 3.3 and Remark 3.4) -/

section OrthogonalExtension

/-- The $m \times r$ block matrix
$\begin{bmatrix} \mathbf{I}_k & \mathbf{0}_{k \times (r - k)} \\
\mathbf{0}_{(m - k) \times k} & \mathbf{0}_{(m - k) \times (r - k)} \end{bmatrix}$
having $\mathbf{I}_k$ in its top-left $k \times k$ block and zero elsewhere. -/
def topLeftIdBlock (K : Type*) [Zero K] [One K] (m r k : ℕ) : Matrix (Fin m) (Fin r) K :=
  Matrix.of fun i j ↦ if i.1 < k ∧ i.1 = j.1 then 1 else 0

/-- Definitional unfolding of `topLeftIdBlock`. -/
theorem topLeftIdBlock_def (K : Type*) [Zero K] [One K] (m r k : ℕ) :
    topLeftIdBlock K m r k = Matrix.of fun i j ↦ if i.1 < k ∧ i.1 = j.1 then 1 else 0 :=
  rfl

/-- Entrywise simp lemma for `topLeftIdBlock`. -/
@[simp, grind =]
theorem topLeftIdBlock_apply (K : Type*) [Zero K] [One K] (m r k : ℕ) (i : Fin m) (j : Fin r) :
    topLeftIdBlock K m r k i j = if i.1 < k ∧ i.1 = j.1 then 1 else 0 :=
  rfl

private theorem topLeftIdBlock_mulVec_of_lt {K : Type*} [Semiring K] {m r k : ℕ}
    (hkr : k ≤ r) (y : Fin r → K) (i : Fin m) (hi : i.1 < k) :
    (topLeftIdBlock K m r k).mulVec y i = y ⟨i.1, Nat.lt_of_lt_of_le hi hkr⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, topLeftIdBlock_apply]
  have hsingle :
      ∀ j : Fin r,
        (if i.1 < k ∧ i.1 = j.1 then (1 : K) else 0) * y j =
          if j = ⟨i.1, Nat.lt_of_lt_of_le hi hkr⟩ then
            y ⟨i.1, Nat.lt_of_lt_of_le hi hkr⟩
          else 0 := by
    intro j
    by_cases hj : j = ⟨i.1, Nat.lt_of_lt_of_le hi hkr⟩
    · subst hj
      simp [hi]
    · have hjne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hjne, hj]
  simp_rw [hsingle]
  simp

private theorem topLeftIdBlock_mulVec_of_ge {K : Type*} [Semiring K] {m r k : ℕ}
    (y : Fin r → K) (i : Fin m) (hi : ¬ i.1 < k) :
    (topLeftIdBlock K m r k).mulVec y i = 0 := by
  simp only [Matrix.mulVec, dotProduct, topLeftIdBlock_apply, hi, false_and, ↓reduceIte,
    zero_mul, Finset.sum_const_zero]

/-- The function $f : K^m \to K^r$ constructed in Theorem 3.3 from $g_1, \dots, g_k : K^k \to K$
and $h_1, \dots, h_{r - k} : K^m \to K$:
$$f(x) = \bigl(g_1(x_1,\dots,x_k) - x_1, \dots, g_k(x_1,\dots,x_k) - x_k, h_1(x), \dots,
h_{r - k}(x)\bigr).$$ -/
def orthogonalExtensionFun {K : Type*} [Sub K] {m r k : ℕ} (hkm : k ≤ m)
    (g : Fin k → (Fin k → K) → K) (h : Fin (r - k) → (Fin m → K) → K)
    (x : Fin m → K) (j : Fin r) : K :=
  if hj : j.1 < k then
    g ⟨j.1, hj⟩ (fun l : Fin k ↦ x ⟨l.1, Nat.lt_of_lt_of_le l.2 hkm⟩) -
      x ⟨j.1, Nat.lt_of_lt_of_le hj hkm⟩
  else
    h ⟨j.1 - k, by omega⟩ x

/-- Definitional unfolding of `orthogonalExtensionFun`. -/
theorem orthogonalExtensionFun_def {K : Type*} [Sub K] {m r k : ℕ} (hkm : k ≤ m)
    (g : Fin k → (Fin k → K) → K) (h : Fin (r - k) → (Fin m → K) → K)
    (x : Fin m → K) (j : Fin r) :
    orthogonalExtensionFun hkm g h x j =
      if hj : j.1 < k then
        g ⟨j.1, hj⟩ (fun l : Fin k ↦ x ⟨l.1, Nat.lt_of_lt_of_le l.2 hkm⟩) -
          x ⟨j.1, Nat.lt_of_lt_of_le hj hkm⟩
      else
        h ⟨j.1 - k, by omega⟩ x :=
  rfl

/-- **Theorem 3.3 (`\label{T33}`, map version)**: when
$AB^t = \mathrm{diag}(\mathbf{I}_k, \mathbf{0})$ with $k < \min(m, n - m)$, any orthogonal system
$g_1, \dots, g_k : K^k \to K$ and arbitrary maps $h_1, \dots, h_{n - m - k} : K^m \to K$ yield a
bijective extended map $F(X) = T(X + B^t f(AX))$ over $K^n$. -/
theorem bijective_linExtMap_of_orthogonalSystem {K : Type*} [Field K] [Finite K] {m n k : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {B : Matrix (Fin (n - m)) (Fin n) K}
    (hT : IsUnit T) (hA : A.rank = m) (hk : k < min m (n - m))
    (hAB : A * Bᵀ = topLeftIdBlock K m (n - m) k)
    {g : Fin k → (Fin k → K) → K} (hg : IsOrthogonalMapSystem g)
    (h : Fin (n - m - k) → (Fin m → K) → K) :
    Function.Bijective
      (linExtMap T A B
        (orthogonalExtensionFun
          (Nat.le_of_lt (lt_of_lt_of_le hk (Nat.min_le_left m (n - m)))) g h)) := by
  have hkm : k ≤ m := Nat.le_of_lt (lt_of_lt_of_le hk (Nat.min_le_left m (n - m)))
  have hknm : k ≤ n - m := Nat.le_of_lt (lt_of_lt_of_le hk (Nat.min_le_right m (n - m)))
  let f := orthogonalExtensionFun hkm g h
  rw [bijective_linExtMap_iff hT hA B f, ← Finite.injective_iff_bijective]
  have hg_bij : Function.Bijective (fun u : Fin k → K ↦ fun l ↦ g l u) :=
    (isOrthogonalMapSystem_iff_bijective g).mp hg
  have hG_formula :
      ∀ (x : Fin m → K) (i : Fin m),
        linExtInducedG A B f x i =
          if hi : i.1 < k then
            g ⟨i.1, hi⟩ (fun l : Fin k ↦ x ⟨l.1, Nat.lt_of_lt_of_le l.2 hkm⟩)
          else
            x i := by
    intro x i
    simp only [linExtInducedG_apply, Pi.add_apply, hAB]
    by_cases hi : i.1 < k
    · rw [topLeftIdBlock_mulVec_of_lt hknm (f x) i hi]
      simp only [hi, ↓reduceDIte]
      have hf_val :
          f x ⟨i.1, Nat.lt_of_lt_of_le hi hknm⟩ =
            g ⟨i.1, hi⟩ (fun l : Fin k ↦ x ⟨l.1, Nat.lt_of_lt_of_le l.2 hkm⟩) - x i := by
        simp [f, orthogonalExtensionFun_def, hi]
      rw [hf_val, add_sub_cancel]
    · rw [topLeftIdBlock_mulVec_of_ge (f x) i hi]
      simp [hi]
  intro x y hxy
  have hhead_out :
      (fun l : Fin k ↦ g l (fun r : Fin k ↦ x ⟨r.1, Nat.lt_of_lt_of_le r.2 hkm⟩)) =
        (fun l : Fin k ↦ g l (fun r : Fin k ↦ y ⟨r.1, Nat.lt_of_lt_of_le r.2 hkm⟩)) := by
    funext l
    let i : Fin m := ⟨l.1, Nat.lt_of_lt_of_le l.2 hkm⟩
    have hi : i.1 < k := l.2
    have hcoord := congrFun hxy i
    rw [hG_formula x i, hG_formula y i] at hcoord
    simpa [hi] using hcoord
  have hhead :
      (fun r : Fin k ↦ x ⟨r.1, Nat.lt_of_lt_of_le r.2 hkm⟩) =
        (fun r : Fin k ↦ y ⟨r.1, Nat.lt_of_lt_of_le r.2 hkm⟩) :=
    hg_bij.1 hhead_out
  funext i
  by_cases hi : i.1 < k
  · exact congrFun hhead ⟨i.1, hi⟩
  · have hcoord := congrFun hxy i
    rw [hG_formula x i, hG_formula y i] at hcoord
    simpa [hi] using hcoord

/-- **Theorem 3.3 (`\label{T33}`, polynomial version)**: specialization of Theorem 3.3 to an
orthogonal polynomial system $g_1, \dots, g_k \in K[X_1, \dots, X_k]$ and arbitrary polynomials
$h_1, \dots, h_{n - m - k} \in K[X_1, \dots, X_m]$. -/
theorem bijective_linExtMap_of_orthogonalPolySystem {K : Type*} [Field K] [Finite K] {m n k : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {B : Matrix (Fin (n - m)) (Fin n) K}
    (hT : IsUnit T) (hA : A.rank = m) (hk : k < min m (n - m))
    (hAB : A * Bᵀ = topLeftIdBlock K m (n - m) k)
    {g : Fin k → MvPolynomial (Fin k) K} (hg : IsOrthogonalPolySystem g)
    (h : Fin (n - m - k) → MvPolynomial (Fin m) K) :
    Function.Bijective
      (linExtMap T A B
        (orthogonalExtensionFun
          (Nat.le_of_lt (lt_of_lt_of_le hk (Nat.min_le_left m (n - m))))
          (fun i x ↦ MvPolynomial.eval x (g i))
          (fun j x ↦ MvPolynomial.eval x (h j)))) :=
  bijective_linExtMap_of_orthogonalSystem hT hA hk hAB hg (fun j x ↦ MvPolynomial.eval x (h j))

/-- **Remark 3.4 (total function space size)**: over a finite field $K$ of cardinality
$q = |K|$, there are $q^{(n - m) q^m}$ functions from $K^m$ to $K^{n - m}$. -/
theorem card_function_space_eq (K : Type*) [Finite K] (m n : ℕ) :
    Nat.card ((Fin m → K) → (Fin (n - m) → K)) =
      (Nat.card K) ^ ((n - m) * (Nat.card K) ^ m) := by
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin, ← pow_mul]

/-- **Remark 3.4 (size of the Theorem 3.3 extension family)**: for $k < \min(m, n - m)$,
the construction of Theorem 3.3 yields $(q^k)!\, q^{(n - m - k) q^m}$ distinct functions
$f : K^m \to K^{n - m}$ extending to permutations of $K^n$. -/
theorem card_orthogonal_extension_family_eq (K : Type*) [Field K] [Finite K]
    {m n k : ℕ} (hk : k < min m (n - m)) :
    Nat.card
        (Set.range
          (fun p : {g : Fin k → (Fin k → K) → K // IsOrthogonalMapSystem g} ×
              (Fin (n - m - k) → (Fin m → K) → K) ↦
            orthogonalExtensionFun
              (Nat.le_of_lt (lt_of_lt_of_le hk (Nat.min_le_left m (n - m))))
              p.1.1 p.2)) =
      ((Nat.card K) ^ k)! * (Nat.card K) ^ ((n - m - k) * (Nat.card K) ^ m) := by
  classical
  have hkm : k ≤ m := Nat.le_of_lt (lt_of_lt_of_le hk (Nat.min_le_left m (n - m)))
  have hknm : k ≤ n - m := Nat.le_of_lt (lt_of_lt_of_le hk (Nat.min_le_right m (n - m)))
  let Φ :
      {g : Fin k → (Fin k → K) → K // IsOrthogonalMapSystem g} ×
        (Fin (n - m - k) → (Fin m → K) → K) →
      (Fin m → K) → (Fin (n - m) → K) :=
    fun p ↦ orthogonalExtensionFun hkm p.1.1 p.2
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨g₁, hg₁⟩, h₁⟩ ⟨⟨g₂, hg₂⟩, h₂⟩ heq
    have hg_eq : g₁ = g₂ := by
      funext i u
      let x : Fin m → K := fun r ↦ if hr : r.1 < k then u ⟨r.1, hr⟩ else 0
      have hx_head : (fun l : Fin k ↦ x ⟨l.1, Nat.lt_of_lt_of_le l.2 hkm⟩) = u := by
        funext l
        simp [x, l.2]
      have hcoord := congrFun (congrFun heq x) ⟨i.1, Nat.lt_of_lt_of_le i.2 hknm⟩
      simp only [Φ, orthogonalExtensionFun_def, i.2, ↓reduceDIte, hx_head] at hcoord
      exact sub_left_inj.mp hcoord
    have hh_eq : h₁ = h₂ := by
      funext l x
      have hk_not : ¬ k + l.1 < k := by omega
      have hcoord := congrFun (congrFun heq x) ⟨k + l.1, by omega⟩
      simp only [Φ, orthogonalExtensionFun_def, hk_not, ↓reduceDIte, Nat.add_sub_cancel_left]
        at hcoord
      exact hcoord
    cases hg_eq
    cases hh_eq
    rfl
  rw [Nat.card_range_of_injective hinj, Nat.card_prod]
  let eOrth :
      {g : Fin k → (Fin k → K) → K // IsOrthogonalMapSystem g} ≃ Equiv.Perm (Fin k → K) :=
    { toFun := fun g ↦ Equiv.ofBijective _ ((isOrthogonalMapSystem_iff_bijective g.1).mp g.2)
      invFun := fun σ ↦
        ⟨fun i u ↦ σ u i, (isOrthogonalMapSystem_iff_bijective _).mpr σ.bijective⟩
      left_inv := fun g ↦ Subtype.ext rfl
      right_inv := fun σ ↦ Equiv.ext fun u ↦ rfl }
  have hcard_orth :
      Nat.card {g : Fin k → (Fin k → K) → K // IsOrthogonalMapSystem g} =
        ((Nat.card K) ^ k)! := by
    let instK : Fintype K := Fintype.ofFinite K
    rw [Nat.card_congr eOrth, Nat.card_eq_fintype_card, Fintype.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have hcard_tail :
      Nat.card (Fin (n - m - k) → (Fin m → K) → K) =
        (Nat.card K) ^ ((n - m - k) * (Nat.card K) ^ m) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin, ← pow_mul,
      Nat.mul_comm]
  rw [hcard_orth, hcard_tail]

end OrthogonalExtension

/-! ### 4. Complete Permutation Characterization (Theorem 3.5) -/

section CompletePermutationCharacterization

variable {K : Type*} [Field K]

private theorem exists_fullRank_leftAnnihilator_of_eq {n r k : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (hN : N.rank = k) (hk : k ≤ n) (hr : n - k = r) :
    ∃ C : Matrix (Fin r) (Fin n) K, C.rank = r ∧ Nᵀ * Cᵀ = 0 := by
  subst hr
  exact exists_fullRank_leftAnnihilator N hN hk

private theorem span_row_eq_ker_transpose_of_fullRank_of_eq {n r k : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N.rank = k) (hr : n - k = r)
    {C : Matrix (Fin r) (Fin n) K} (hC : C.rank = r) (hNC : Nᵀ * Cᵀ = 0) :
    Submodule.span K (Set.range C.row) = LinearMap.ker Nᵀ.mulVecLin := by
  subst hr
  exact span_row_eq_ker_transpose_of_fullRank hN hC hNC

/-- Invariance of bijectivity of $h_2(X) = C T B^t f(X)$ across full-rank left annihilators
$C \in K^{m \times n}$ of $T + \mathbf{I}_n$ when $\mathrm{rank}(T + \mathbf{I}_n) =
n - m$. -/
theorem bijective_linExtInducedH2_iff_of_fullRank [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} (hm : m ≤ n) (hrank : (T + 1).rank = n - m)
    {C₁ C₂ : Matrix (Fin m) (Fin n) K}
    (hC₁ : C₁.rank = m) (hTC₁ : (T + 1)ᵀ * C₁ᵀ = 0)
    (hC₂ : C₂.rank = m) (hTC₂ : (T + 1)ᵀ * C₂ᵀ = 0)
    (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) :
    Function.Bijective (linExtInducedH2 C₁ T B f) ↔
      Function.Bijective (linExtInducedH2 C₂ T B f) := by
  have hspan₁ := span_row_eq_ker_transpose_of_fullRank_of_eq (k := n - m) hrank (by omega) hC₁ hTC₁
  have hspan₂ := span_row_eq_ker_transpose_of_fullRank_of_eq (k := n - m) hrank (by omega) hC₂ hTC₂
  have hker : LinearMap.ker C₁.mulVecLin = LinearMap.ker C₂.mulVecLin :=
    ker_mulVecLin_eq_of_span_row_eq (hspan₁.trans hspan₂.symm)
  rw [← Finite.injective_iff_bijective, ← Finite.injective_iff_bijective]
  have hinj_iff :
      ∀ {C : Matrix (Fin m) (Fin n) K},
        Function.Injective (linExtInducedH2 C T B f) ↔
          ∀ X Y : Fin m → K,
            (T * Bᵀ).mulVec (f X) - (T * Bᵀ).mulVec (f Y) ∈ LinearMap.ker C.mulVecLin →
              X = Y := by
    intro C
    refine ⟨fun hinj X Y hmem ↦ hinj ?_, fun h X Y hXY ↦ h X Y ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at hmem
      simpa only [linExtInducedH2_apply, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hmem
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero]
      simpa only [linExtInducedH2_apply, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hXY
  rw [hinj_iff, hinj_iff, hker]

private theorem add_id_linExtMap_eq {m n : ℕ}
    (T : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin (n - m)) (Fin n) K) (f : (Fin m → K) → (Fin (n - m) → K))
    (X : Fin n → K) :
    linExtMap T A B f X + X = (T + 1).mulVec X + (T * Bᵀ).mulVec (f (A.mulVec X)) := by
  simp only [linExtMap_apply, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
  abel

private theorem le_rank_add_one_of_bijective_add_self {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    (hA : A.rank = m)
    {B : Matrix (Fin (n - m)) (Fin n) K}
    {f : (Fin m → K) → (Fin (n - m) → K)}
    (hbij : Function.Bijective (fun X ↦ linExtMap T A B f X + X)) :
    n - m ≤ (T + 1).rank := by
  let S : Matrix (Fin n ⊕ Fin m) (Fin n) K := Matrix.of (Sum.elim (T + 1).row A.row)
  have hker : LinearMap.ker S.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro Z hZ
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hZ
    have hTZ : (T + 1).mulVec Z = 0 := by
      ext i
      exact congrFun hZ (Sum.inl i)
    have hAZ : A.mulVec Z = 0 := by
      ext j
      exact congrFun hZ (Sum.inr j)
    have hA0 : A.mulVec 0 = 0 := Matrix.mulVec_zero A
    have hT0 : (T + 1).mulVec 0 = 0 := Matrix.mulVec_zero (T + 1)
    have heq : linExtMap T A B f Z + Z = linExtMap T A B f 0 + 0 := by
      rw [add_id_linExtMap_eq, add_id_linExtMap_eq, hTZ, hAZ, hT0, hA0]
    exact hbij.1 heq
  have hS_rank : S.rank = n := by
    have h1 := Matrix.rank_eq_finrank_range_toLin S (Pi.basisFun K (Fin n ⊕ Fin m))
      (Pi.basisFun K (Fin n))
    have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n ⊕ Fin m)) S =
        S.mulVecLin := by
      ext x i
      simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2] at h1
    have hnull := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnull
    rw [h1, hnull]
  have hS_span :
      Submodule.span K (Set.range S.row) =
        Submodule.span K (Set.range (T + 1).row) ⊔ Submodule.span K (Set.range A.row) := by
    have hrange : Set.range S.row = Set.range (T + 1).row ∪ Set.range A.row := by
      ext v
      constructor
      · rintro ⟨i | j, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr j, rfl⟩
    rw [hrange, Submodule.span_union]
  have hle : S.rank ≤ (T + 1).rank + m := by
    rw [Matrix.rank_eq_finrank_span_row, hS_span]
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K (Set.range (T + 1).row)) (Submodule.span K (Set.range A.row))
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, hA] at hsub
    omega
  omega

private theorem bijective_add_self_case1_iff [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    (hA : A.rank = m) (hrank : (T + 1).rank = n)
    (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) :
    Function.Bijective (fun X ↦ linExtMap T A B f X + X) ↔
      Function.Bijective (linExtInducedH1 T A B f) := by
  have hunit : IsUnit (T + 1) := isUnit_of_rank_eq hrank
  have hcomm :
      (A * (T + 1)⁻¹).mulVec ∘ (fun X ↦ linExtMap T A B f X + X) =
        linExtInducedH1 T A B f ∘ A.mulVec := by
    funext X
    simp only [Function.comp_apply, add_id_linExtMap_eq, linExtInducedH1_apply,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc A (T + 1)⁻¹ (T + 1), inv_mul_of_isUnit hunit, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hlam' : Function.Surjective (A * (T + 1)⁻¹).mulVec := surjective_mul_inv_mulVec hA hunit
  rw [agw_criterion (rfl : Nat.card (Fin m → K) = Nat.card (Fin m → K)) hcomm hlam']
  refine ⟨fun h ↦ h.1, fun hh ↦ ⟨hh, fun b X hX Y hY hF ↦ ?_⟩⟩
  rw [Set.mem_ofPred_eq] at hX hY
  have hF' :
      (T + 1)⁻¹.mulVec (linExtMap T A B f X + X) =
        (T + 1)⁻¹.mulVec (linExtMap T A B f Y + Y) :=
    congrArg (T + 1)⁻¹.mulVec hF
  simp only [add_id_linExtMap_eq, hX, hY, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    inv_mul_of_isUnit hunit, Matrix.one_mulVec] at hF'
  exact add_right_cancel hF'

private theorem bijective_add_self_case2_iff [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    (hm : m ≤ n) (hA : A.rank = m) (hrank : (T + 1).rank = n - m)
    (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) :
    Function.Bijective (fun X ↦ linExtMap T A B f X + X) ↔
      (∃ C : Matrix (Fin m) (Fin n) K,
        C.rank = m ∧ (T + 1)ᵀ * Cᵀ = 0 ∧ Function.Bijective (linExtInducedH2 C T B f)) ∧
        ∀ j : Fin m,
          A.row j ∉ Submodule.span K (Set.range (T + 1).row ∪ (A.row '' {l : Fin m | l ≠ j})) := by
  have hfib_iff :
      (∀ b : Fin m → K,
        Set.InjOn (fun X ↦ linExtMap T A B f X + X)
          {X : Fin n → K | A.mulVec X = b}) ↔
        ∀ j : Fin m,
          A.row j ∉ Submodule.span K
            (Set.range (T + 1).row ∪ (A.row '' {l : Fin m | l ≠ j})) := by
    rw [← rank_stack_eq_iff_row_notMem_span hrank hm A]
    let S : Matrix (Fin n ⊕ Fin m) (Fin n) K :=
      Matrix.of (Sum.elim (T + 1).row A.row)
    have hS_inj_iff : S.rank = n ↔ Function.Injective S.mulVecLin := by
      have h1 := Matrix.rank_eq_finrank_range_toLin S
        (Pi.basisFun K (Fin n ⊕ Fin m)) (Pi.basisFun K (Fin n))
      have h2 :
          Matrix.toLin (Pi.basisFun K (Fin n))
            (Pi.basisFun K (Fin n ⊕ Fin m)) S = S.mulVecLin := by
        ext x i
        simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h2] at h1
      rw [LinearMap.ker_eq_bot.symm, ← Submodule.finrank_eq_zero]
      have hnull := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hnull
      omega
    rw [hS_inj_iff, ← LinearMap.ker_eq_bot]
    constructor
    · intro hfib
      rw [eq_bot_iff]
      intro Z hZ
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hZ
      have hTZ : (T + 1).mulVec Z = 0 := by
        ext i
        exact congrFun hZ (Sum.inl i)
      have hAZ : A.mulVec Z = 0 := by
        ext j
        exact congrFun hZ (Sum.inr j)
      have hA0 : A.mulVec 0 = 0 := Matrix.mulVec_zero A
      have hT0 : (T + 1).mulVec 0 = 0 := Matrix.mulVec_zero (T + 1)
      have hZ_mem : Z ∈ {X : Fin n → K | A.mulVec X = 0} := hAZ
      have h0_mem : (0 : Fin n → K) ∈ {X : Fin n → K | A.mulVec X = 0} := hA0
      have heq : linExtMap T A B f Z + Z = linExtMap T A B f 0 + 0 := by
        rw [add_id_linExtMap_eq, add_id_linExtMap_eq, hTZ, hAZ, hT0, hA0]
      exact hfib 0 hZ_mem h0_mem heq
    · intro hker b X hX Y hY hF
      rw [Set.mem_ofPred_eq] at hX hY
      simp only [add_id_linExtMap_eq, hX, hY] at hF
      have hT_sub : (T + 1).mulVec (X - Y) = 0 := by
        rw [Matrix.mulVec_sub, sub_eq_zero]
        exact add_right_cancel hF
      have hA_sub : A.mulVec (X - Y) = 0 := by
        rw [Matrix.mulVec_sub, hX, hY, sub_self]
      have hmem : X - Y ∈ LinearMap.ker S.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i
        rcases i with i | j
        · exact congrFun hT_sub i
        · exact congrFun hA_sub j
      rw [hker] at hmem
      exact sub_eq_zero.mp hmem
  have hdiag :
      ∀ {C : Matrix (Fin m) (Fin n) K},
        C.rank = m → (T + 1)ᵀ * Cᵀ = 0 →
          (Function.Bijective (fun X ↦ linExtMap T A B f X + X) ↔
            Function.Bijective (linExtInducedH2 C T B f) ∧
              ∀ b : Fin m → K,
                Set.InjOn (fun X ↦ linExtMap T A B f X + X)
                  {X : Fin n → K | A.mulVec X = b}) := by
    intro C hC hTC
    have hCT : C * (T + 1) = 0 := by
      have htr : ((T + 1)ᵀ * Cᵀ)ᵀ = 0 := congrArg Matrix.transpose hTC
      simpa [Matrix.transpose_mul] using htr
    have hcomm :
        C.mulVec ∘ (fun X ↦ linExtMap T A B f X + X) = linExtInducedH2 C T B f ∘ A.mulVec := by
      funext X
      simp only [Function.comp_apply, add_id_linExtMap_eq, linExtInducedH2_apply,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, hCT, Matrix.zero_mulVec, zero_add,
        Matrix.mul_assoc]
    exact agw_criterion
      (rfl : Nat.card (Fin m → K) = Nat.card (Fin m → K))
      hcomm (surjective_mulVec_of_rank_eq hC)
  constructor
  · intro hbij
    obtain ⟨C, hC, hTC⟩ :=
      exists_fullRank_leftAnnihilator_of_eq (r := m) (k := n - m) (T + 1) hrank
        (by omega) (by omega)
    obtain ⟨hh2, hfib⟩ := (hdiag hC hTC).mp hbij
    exact ⟨⟨C, hC, hTC, hh2⟩, hfib_iff.mp hfib⟩
  · rintro ⟨⟨C, hC, hTC, hh2⟩, hrow⟩
    exact (hdiag hC hTC).mpr ⟨hh2, hfib_iff.mpr hrow⟩

private theorem bijective_add_self_case3_iff [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    (hk_lt : (T + 1).rank < n)
    (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) :
    Function.Bijective (fun X ↦ linExtMap T A B f X + X) ↔
      ∃ C : Matrix (Fin (n - (T + 1).rank)) (Fin n) K,
        C.rank = n - (T + 1).rank ∧ (T + 1)ᵀ * Cᵀ = 0 ∧
          Function.Surjective (fun X ↦ (C * T * Bᵀ).mulVec (f (A.mulVec X))) ∧
          ∀ y : Fin (n - (T + 1).rank) → K,
            Set.InjOn (fun X ↦ linExtMap T A B f X + X)
              {X : Fin n → K | (C * T * Bᵀ).mulVec (f (A.mulVec X)) = y} := by
  have hcomm_of :
      ∀ {C : Matrix (Fin (n - (T + 1).rank)) (Fin n) K},
        (T + 1)ᵀ * Cᵀ = 0 →
          C.mulVec ∘ (fun X ↦ linExtMap T A B f X + X) =
            id ∘ (fun X ↦ (C * T * Bᵀ).mulVec (f (A.mulVec X))) := by
    intro C hTC
    have hCT : C * (T + 1) = 0 := by
      have htr : ((T + 1)ᵀ * Cᵀ)ᵀ = 0 := congrArg Matrix.transpose hTC
      simpa [Matrix.transpose_mul] using htr
    funext X
    simp only [Function.comp_apply, id_eq, add_id_linExtMap_eq, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hCT, Matrix.zero_mulVec, zero_add, Matrix.mul_assoc]
  constructor
  · intro hbij
    obtain ⟨C, hC, hTC⟩ :=
      exists_fullRank_leftAnnihilator (T + 1) rfl (Nat.le_of_lt hk_lt)
    have hcomm := hcomm_of hTC
    have hsurj : Function.Surjective (fun X ↦ (C * T * Bᵀ).mulVec (f (A.mulVec X))) := by
      have hcomp :
          Function.Surjective (C.mulVec ∘ (fun X ↦ linExtMap T A B f X + X)) :=
        (surjective_mulVec_of_rank_eq hC).comp hbij.2
      rwa [hcomm] at hcomp
    refine ⟨C, hC, hTC, hsurj, fun y X _ Y _ hF ↦ hbij.1 hF⟩
  · rintro ⟨C, hC, hTC, _, hfib⟩
    exact (agw_criterion
      (rfl : Nat.card (Fin (n - (T + 1).rank) → K) = Nat.card (Fin (n - (T + 1).rank) → K))
      (hcomm_of hTC) (surjective_mulVec_of_rank_eq hC)).mpr ⟨Function.bijective_id, hfib⟩

/-- **Theorem 3.5**: for $T \in \mathrm{GL}_n(K)$ and $A \in K^{m \times n}$ of
full row rank $m$ with $m \le n$, the linearly extended map $F(X) = T(X + B^t f(AX))$ is a
complete permutation over $K^n$ if and only if $g(X) = X + A B^t f(X)$ permutes $K^m$ and one of
the following three rank regimes holds for $T + \mathbf{I}_n$:
1. $\mathrm{rank}(T + \mathbf{I}_n) = n$ and
   $h_1(X) = X + A(T + \mathbf{I}_n)^{-1} T B^t f(X)$ permutes $K^m$;
2. $\mathrm{rank}(T + \mathbf{I}_n) = n - m$, $h_2(X) = C T B^t f(X)$ permutes $K^m$ for a
   full-rank $m \times n$ matrix $C$ with $(T^t + \mathbf{I}_n) C^t = 0$, and every row $r_j$
   of $A$ lies outside $\mathrm{span}(\{R_1, \dots, R_n\} \cup \{r_l \mid l \neq j\})$,
   where $R_1, \dots, R_n$ are the rows of $T + \mathbf{I}_n$;
3. $n - m < \mathrm{rank}(T + \mathbf{I}_n) = k < n$, $C T B^t f(AX)$ is surjective onto
   $K^{n - k}$, and $F(X) + X$ is injective on each fiber of $C T B^t f(AX)$ for a full-rank
   $(n - k) \times n$ matrix $C$ with $(T^t + \mathbf{I}_n) C^t = 0$. -/
theorem isCompletePermutation_linExtMap_iff [Finite K] {m n : ℕ}
    {T : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    (hm : m ≤ n) (hT : IsUnit T) (hA : A.rank = m)
    (B : Matrix (Fin (n - m)) (Fin n) K)
    (f : (Fin m → K) → (Fin (n - m) → K)) :
    IsCompletePermutation (linExtMap T A B f) ↔
      Function.Bijective (linExtInducedG A B f) ∧
        (((T + 1).rank = n ∧ Function.Bijective (linExtInducedH1 T A B f)) ∨
          ((T + 1).rank = n - m ∧
            (∃ C : Matrix (Fin m) (Fin n) K,
              C.rank = m ∧ (T + 1)ᵀ * Cᵀ = 0 ∧
                Function.Bijective (linExtInducedH2 C T B f)) ∧
            ∀ j : Fin m,
              A.row j ∉
                Submodule.span K (Set.range (T + 1).row ∪ (A.row '' {l : Fin m | l ≠ j}))) ∨
          (n - m < (T + 1).rank ∧ (T + 1).rank < n ∧
            ∃ C : Matrix (Fin (n - (T + 1).rank)) (Fin n) K,
              C.rank = n - (T + 1).rank ∧ (T + 1)ᵀ * Cᵀ = 0 ∧
                Function.Surjective (fun X ↦ (C * T * Bᵀ).mulVec (f (A.mulVec X))) ∧
                ∀ y : Fin (n - (T + 1).rank) → K,
                  Set.InjOn (fun X ↦ linExtMap T A B f X + X)
                    {X : Fin n → K | (C * T * Bᵀ).mulVec (f (A.mulVec X)) = y})) := by
  rw [isCompletePermutation_iff, bijective_linExtMap_iff hT hA B f]
  refine and_congr_right fun _ ↦ ?_
  have hrank_le : (T + 1).rank ≤ n := (T + 1).rank_le_height
  constructor
  · intro hbij
    have hrank_ge : n - m ≤ (T + 1).rank := le_rank_add_one_of_bijective_add_self hA hbij
    by_cases h1 : (T + 1).rank = n
    · exact Or.inl ⟨h1, (bijective_add_self_case1_iff hA h1 B f).mp hbij⟩
    · by_cases h2 : (T + 1).rank = n - m
      · exact Or.inr (Or.inl ⟨h2, (bijective_add_self_case2_iff hm hA h2 B f).mp hbij⟩)
      · have hk_gt : n - m < (T + 1).rank := by omega
        have hk_lt : (T + 1).rank < n := by omega
        exact Or.inr (Or.inr
          ⟨hk_gt, hk_lt, (bijective_add_self_case3_iff hk_lt B f).mp hbij⟩)
  · rintro (⟨h1, hh1⟩ | ⟨h2, hcase2⟩ | ⟨_, hk_lt, hcase3⟩)
    · exact (bijective_add_self_case1_iff hA h1 B f).mpr hh1
    · exact (bijective_add_self_case2_iff hm hA h2 B f).mpr hcase2
    · exact (bijective_add_self_case3_iff hk_lt B f).mpr hcase3

end CompletePermutationCharacterization

end Papers.arxiv_2609_05564
