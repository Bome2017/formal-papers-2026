module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.Bruhat
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.Quaternity
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.Tactic.FinCases

/-!
# Long Products and $S(n)$ Evolutions

This module formalizes Section 12 of the paper (`bz-wronskians6.tex:3324-3401`): the three-parameter
$2 \times 2$ matrix $A(a, b, c)$, $c(n)$-fold and truncated products $A(\mathbf{a})_{\le k}$ along
reduced decompositions of the longest permutation $w_0(n) \in S_n$, the inductive Borel
decompositions $A(\mathbf{a})_{\le k} \in B_+(n) \iota(w_k) \cap \iota(w_k) B_-(n)$, the total
product theorem $A(\mathbf{a}) \in B_+^c(n)$, the minimal and maximal reduced decompositions of
$w_0(n)$, and the repaired left/right permutation-decomposition theorems (`permut-decomp` and
`permut-decomp-gen`).

## Main declarations

* `Papers.arxiv_2601_18039.matThreeParam`, `Papers.arxiv_2601_18039.matThreeParamGL`, and
  `Papers.arxiv_2601_18039.matThreeParamGL_mem_cUpperBorel`: the $2 \times 2$ block $A(a, b, c)$
  and its lift to $B_+^c(2) \subset GL_2(R)$.
* `Papers.arxiv_2601_18039.longProductMat` and `Papers.arxiv_2601_18039.longProductGL`: the
  truncated product $A(\mathbf{a})_{\le k}$ along a word in $S_n$.
* `Papers.arxiv_2601_18039.longProductMat_mul_perm_inv_isUpperTriangular` and
  `Papers.arxiv_2601_18039.perm_inv_mul_longProductMat_isLowerTriangular`: inductive
  triangularity decompositions $A(\mathbf{a})_{\le k} \iota(w_k^{-1}) \in B_+(n)$ and
  $\iota(w_k^{-1}) A(\mathbf{a})_{\le k} \in B_-(n)$ along any reduced word.
* `Papers.arxiv_2601_18039.longProduct_mem_cUpperBorel`: for any reduced decomposition of
  $w_0(n)$, $A(\mathbf{a}) \in B_+^c(n)$.
* `Papers.arxiv_2601_18039.permutDecompGen`: repaired general permutation-decomposition theorem
  for all $0 \le k \le c(n)$.
* `Papers.arxiv_2601_18039.minRedDecomp`, `Papers.arxiv_2601_18039.maxRedDecomp`,
  `Papers.arxiv_2601_18039.minRedDecomp_permutDecomp`, and
  `Papers.arxiv_2601_18039.maxRedDecomp_permutDecomp`: minimal and maximal reduced decompositions
  of $w_0(n)$ and their specializations.

## Source correspondence

* Section 12.1 (`bz-wronskians6.tex:3326-3347`): `matThreeParam`, `matThreeParamGL`,
  `longProductMat`, `longProductGL`, `longProduct_mem_cUpperBorel`.
* Section 12.2 (`bz-wronskians6.tex:3350-3400`): core inductive decompositions, `minRedDecomp`,
  `maxRedDecomp`,
  `permutDecompGen`, `minRedDecomp_permutDecomp`, `maxRedDecomp_permutDecomp`.

## Formalization Notes

* In `\label{permut-decomp}` (L3379) and `\label{permut-decomp-gen}` (L3396), part (a) writes
  $\iota(w_k) A(\mathbf{a})_{\le k} \in B_+^c(n)$; the unique left permutation putting
  $A(\mathbf{a})_{\le k}$ into $B_+^c(n)$ is $\sigma = w_0(n) w_k^{-1}$ (which already fails to
  equal $w_k$ at $n = 3, k = 1$ for $w_0(3) = s_1 s_2 s_1$). Part (b) with $w'_k = w_k^{-1} w_0(n)$
  holds verbatim.
* L3369 writes $s_n$ for $s_{n-1}$ in the maximal reduced decomposition, and L3392 writes
  $1 \le k \le n$ for $1 \le k \le c(n)$ (the repaired statement holds for all $0 \le k \le c(n)$).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open Matrix TauCeti

/-! ### 1. Three-Parameter Block Matrix and Long Products (§12.1) -/

section LongProductDefs

/-- The three-parameter $2 \times 2$ matrix $A(a, b, c) = \begin{pmatrix} a & b \\ c & 0
\end{pmatrix}$ (§12.1, L965–968, L3327). -/
def matThreeParam {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, b; c, 0]

/-- Definitional formula for `matThreeParam`. -/
theorem matThreeParam_def {R : Type*} [CommRing R] (a b c : R) :
    matThreeParam a b c = !![a, b; c, 0] :=
  rfl

@[simp, grind =]
theorem matThreeParam_apply_zero_zero {R : Type*} [CommRing R] (a b c : R) :
    matThreeParam a b c 0 0 = a :=
  rfl

@[simp, grind =]
theorem matThreeParam_apply_zero_one {R : Type*} [CommRing R] (a b c : R) :
    matThreeParam a b c 0 1 = b :=
  rfl

@[simp, grind =]
theorem matThreeParam_apply_one_zero {R : Type*} [CommRing R] (a b c : R) :
    matThreeParam a b c 1 0 = c :=
  rfl

@[simp, grind =]
theorem matThreeParam_apply_one_one {R : Type*} [CommRing R] (a b c : R) :
    matThreeParam a b c 1 1 = 0 :=
  rfl

/-- Right-multiplying `matThreeParam a b c` by the $2 \times 2$ swap matrix yields an upper
triangular matrix $\begin{pmatrix} b & a \\ 0 & c \end{pmatrix}$. -/
theorem matThreeParam_mul_swap {R : Type*} [CommRing R] (a b c : R) :
    matThreeParam a b c * !![0, (1 : R); 1, 0] = !![b, a; 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matThreeParam_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left-multiplying `matThreeParam a b c` by the $2 \times 2$ swap matrix yields a lower
triangular matrix $\begin{pmatrix} c & 0 \\ a & b \end{pmatrix}$. -/
theorem swap_mul_matThreeParam {R : Type*} [CommRing R] (a b c : R) :
    !![0, (1 : R); 1, 0] * matThreeParam a b c = !![c, 0; a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matThreeParam_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Lift of `matThreeParam a (b : R) (c : R)` to `GL (Fin 2) R` when `b` and `c` are units. -/
def matThreeParamGL {R : Type*} [CommRing R] (a : R) (b c : Rˣ) : GL (Fin 2) R where
  val := matThreeParam a (b : R) (c : R)
  inv := !![0, ((c⁻¹ : Rˣ) : R); ((b⁻¹ : Rˣ) : R),
    -((b⁻¹ : Rˣ) : R) * a * ((c⁻¹ : Rˣ) : R)]
  val_inv := by
    have hb : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := Units.mul_inv b
    ext i j
    fin_cases i <;> fin_cases j
    · simp [matThreeParam_def, Matrix.mul_apply, Fin.sum_univ_two]
    · suffices a * ((c⁻¹ : Rˣ) : R) + (b : R) * (-((b⁻¹ : Rˣ) : R) * a * ((c⁻¹ : Rˣ) : R)) = 0 by
        simpa [matThreeParam_def, Matrix.mul_apply, Fin.sum_univ_two] using this
      linear_combination -(a * ((c⁻¹ : Rˣ) : R)) * hb
    · simp [matThreeParam_def, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [matThreeParam_def, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matThreeParam_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `matThreeParamGL a b c`. -/
@[simp, grind =]
theorem coe_matThreeParamGL {R : Type*} [CommRing R] (a : R) (b c : Rˣ) :
    (matThreeParamGL a b c : Matrix (Fin 2) (Fin 2) R) = matThreeParam a (b : R) (c : R) :=
  rfl

/-- Every `matThreeParamGL a b c` lies in $B_+^c(2)$. -/
theorem matThreeParamGL_mem_cUpperBorel {R : Type*} [CommRing R] (a : R) (b c : Rˣ) :
    matThreeParamGL a b c ∈ cUpperBorel 2 R := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i
    · simp
    · simp

/-- The truncated $k$-fold matrix product $A(\mathbf{a})_{\le k}$ along `word` (§12.2,
L3360–3362). -/
def longProductMat {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a b c : ℕ → R) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  matrixEvolution n word
    (List.ofFn fun idx : Fin word.length ↦ matThreeParam (a idx.val) (b idx.val) (c idx.val)) k

/-- Definitional formula for `longProductMat`. -/
theorem longProductMat_def {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a b c : ℕ → R) (k : ℕ) :
    longProductMat n word a b c k =
      matrixEvolution n word
        (List.ofFn fun idx : Fin word.length ↦ matThreeParam (a idx.val) (b idx.val) (c idx.val))
        k :=
  rfl

@[simp, grind =]
theorem longProductMat_zero {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a b c : ℕ → R) :
    longProductMat n word a b c 0 = 1 := by
  simp [longProductMat_def, matrixEvolution_def]

theorem longProductMat_succ_of_lt {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a b c : ℕ → R) {k : ℕ} (hk : k < word.length) :
    longProductMat n word a b c (k + 1) =
      longProductMat n word a b c k *
        phiEmbed n word[k] (matThreeParam (a k) (b k) (c k)) := by
  let mats : List (Matrix (Fin 2) (Fin 2) R) :=
    List.ofFn fun idx : Fin word.length ↦ matThreeParam (a idx.val) (b idx.val) (c idx.val)
  let factors : List (Matrix (Fin n) (Fin n) R) := List.zipWith (phiEmbed n) word mats
  have hlen : factors.length = word.length := by
    simp [factors, mats]
  have hkf : k < factors.length := hlen ▸ hk
  have htake : factors.take (k + 1) = factors.take k ++ [factors[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hkf, Option.toList_some]
  have hfk : factors[k] = phiEmbed n word[k] (matThreeParam (a k) (b k) (c k)) := by
    simp [factors, mats]
  change (factors.take (k + 1)).prod = (factors.take k).prod * _
  rw [htake, List.prod_append, List.prod_singleton, hfk]

theorem longProductMat_succ_of_le {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a b c : ℕ → R) {k : ℕ} (hk : word.length ≤ k) :
    longProductMat n word a b c (k + 1) = longProductMat n word a b c k := by
  let mats : List (Matrix (Fin 2) (Fin 2) R) :=
    List.ofFn fun idx : Fin word.length ↦ matThreeParam (a idx.val) (b idx.val) (c idx.val)
  let factors : List (Matrix (Fin n) (Fin n) R) := List.zipWith (phiEmbed n) word mats
  have hlen : factors.length = word.length := by
    simp [factors, mats]
  change (factors.take (k + 1)).prod = (factors.take k).prod
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- The truncated $k$-fold product $A(\mathbf{a})_{\le k}$ lifted to $GL_n(R)$ when
$b_m, c_m \in R^\times$ (§12.2, L3360–3362). -/
def longProductGL {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) : GL (Fin n) R :=
  ((List.zipWith (fun i g ↦ phiEmbedGL n i g) word
    (List.ofFn fun idx : Fin word.length ↦
      matThreeParamGL (a idx.val) (b idx.val) (c idx.val))).take k).prod

/-- Definitional formula for `longProductGL`. -/
theorem longProductGL_def {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    longProductGL n word a b c k =
      ((List.zipWith (fun i g ↦ phiEmbedGL n i g) word
        (List.ofFn fun idx : Fin word.length ↦
          matThreeParamGL (a idx.val) (b idx.val) (c idx.val))).take k).prod :=
  rfl

@[simp, grind =]
theorem longProductGL_zero {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a : ℕ → R) (b c : ℕ → Rˣ) :
    longProductGL n word a b c 0 = 1 := by
  simp [longProductGL_def]

/-- The matrix underlying `longProductGL` equals `longProductMat`. -/
@[simp, grind =]
theorem coe_longProductGL {R : Type*} [CommRing R] (n : ℕ) (word : List (Fin (n - 1)))
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    (longProductGL n word a b c k : Matrix (Fin n) (Fin n) R) =
      longProductMat n word a (fun m ↦ (b m : R)) (fun m ↦ (c m : R)) k := by
  rw [longProductGL_def, longProductMat_def, matrixEvolution_def]
  rw [← Units.coeHom_apply, map_list_prod]
  congr 1
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp

end LongProductDefs

/-! ### 2. Core Inductive Borel Decompositions (§12.1–§12.2) -/

section CoreDecompositions

private lemma strand_eq_mk {n : ℕ} (i : Fin (n - 1)) :
    TauCeti.BraidGroup.strand i = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ :=
  Fin.ext (TauCeti.BraidGroup.val_strand i)

private lemma strandSucc_eq_mk {n : ℕ} (i : Fin (n - 1)) :
    TauCeti.BraidGroup.strandSucc i = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ :=
  Fin.ext (TauCeti.BraidGroup.val_strandSucc i)

private lemma coe_permutationGL_apply {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) (r c : ι) :
    (TauCeti.permutationGL (k := R) σ : Matrix ι ι R) r c = if r = σ c then 1 else 0 := by
  have h := TauCeti.coe_mul_permutationGL_apply (k := R) (1 : GL ι R) σ r c
  simpa only [one_mul, Units.val_one, Matrix.one_apply] using h

private lemma mul_coe_permutationGL_apply {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (σ : Equiv.Perm ι) (r c : ι) :
    (M * (TauCeti.permutationGL (k := R) σ : Matrix ι ι R)) r c = M r (σ c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ c)]
  · simp [coe_permutationGL_apply]
  · intro x _ hx
    simp [coe_permutationGL_apply, hx]
  · intro hmem
    exact absurd (Finset.mem_univ (σ c)) hmem

private lemma coe_permutationGL_mul_apply {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) (M : Matrix ι ι R) (r c : ι) :
    ((TauCeti.permutationGL (k := R) σ : Matrix ι ι R) * M) r c = M (σ⁻¹ r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ r)]
  · simp [coe_permutationGL_apply]
  · intro x _ hx
    have hne : r ≠ σ x := fun h ↦ hx (by simp [h])
    simp [coe_permutationGL_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ (σ⁻¹ r)) hmem

private lemma conj_coe_permutationGL_apply {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) (M : Matrix ι ι R) (r c : ι) :
    ((TauCeti.permutationGL (k := R) σ : Matrix ι ι R) * M *
        (TauCeti.permutationGL (k := R) σ⁻¹ : Matrix ι ι R)) r c =
      M (σ⁻¹ r) (σ⁻¹ c) := by
  rw [mul_coe_permutationGL_apply, coe_permutationGL_mul_apply]

private lemma coe_permutationGL_mul_inv_self {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) :
    (TauCeti.permutationGL (k := R) σ : Matrix ι ι R) *
        (TauCeti.permutationGL (k := R) σ⁻¹ : Matrix ι ι R) =
      1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

private lemma coe_permutationGL_inv_mul_self {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) :
    (TauCeti.permutationGL (k := R) σ⁻¹ : Matrix ι ι R) *
        (TauCeti.permutationGL (k := R) σ : Matrix ι ι R) =
      1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

private lemma coe_permutationGL_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    (TauCeti.permutationGL (k := R) σ : Matrix ι ι R) *
        (TauCeti.permutationGL (k := R) τ : Matrix ι ι R) =
      (TauCeti.permutationGL (k := R) (σ * τ) : Matrix ι ι R) := by
  rw [← Units.val_mul, ← map_mul]

private lemma phiEmbed_swapMat2 {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n - 1)) :
    phiEmbed n i !![0, (1 : R); 1, 0] =
      (TauCeti.permutationGL (k := R) (TauCeti.BraidGroup.transposition i) :
        Matrix (Fin n) (Fin n) R) := by
  ext r c
  rw [phiEmbed_def, Matrix.of_apply, coe_permutationGL_apply, ← strand_eq_mk,
    ← strandSucc_eq_mk]
  have hne : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strandSucc i :=
    TauCeti.BraidGroup.strand_ne_strandSucc i
  by_cases hc0 : c = TauCeti.BraidGroup.strand i
  · subst hc0
    rw [TauCeti.BraidGroup.transposition_apply_strand]
    by_cases hr0 : r = TauCeti.BraidGroup.strand i
    · subst hr0; simp [hne]
    · by_cases hr1 : r = TauCeti.BraidGroup.strandSucc i
      · subst hr1; simp [hr0]
      · simp [hr0, hr1]
  · by_cases hc1 : c = TauCeti.BraidGroup.strandSucc i
    · subst hc1
      rw [TauCeti.BraidGroup.transposition_apply_strandSucc]
      by_cases hr0 : r = TauCeti.BraidGroup.strand i
      · subst hr0; simp [hne.symm]
      · by_cases hr1 : r = TauCeti.BraidGroup.strandSucc i
        · subst hr1; simp [hne.symm]
        · simp [hr0, hr1]
    · have hfix : TauCeti.BraidGroup.transposition i c = c := by
        rw [TauCeti.BraidGroup.transposition_eq_swap]
        exact Equiv.swap_apply_of_ne_of_ne hc0 hc1
      rw [hfix]
      by_cases hr0 : r = TauCeti.BraidGroup.strand i
      · subst hr0; simp [hc0, hc1, Ne.symm hc0]
      · by_cases hr1 : r = TauCeti.BraidGroup.strandSucc i
        · subst hr1; simp [hr0, hc0, hc1, Ne.symm hc1]
        · simp [hr0, hr1]

private lemma conj_phiEmbed_isUpperTriangular {R : Type*} [CommRing R] (n : ℕ)
    (i : Fin (n - 1)) (σ : Equiv.Perm (Fin n))
    (hord : σ (TauCeti.BraidGroup.strand i) < σ (TauCeti.BraidGroup.strandSucc i))
    (B : Matrix (Fin 2) (Fin 2) R) (hB : B 1 0 = 0) :
    ((TauCeti.permutationGL (k := R) σ : Matrix (Fin n) (Fin n) R) * phiEmbed n i B *
        (TauCeti.permutationGL (k := R) σ⁻¹ : Matrix (Fin n) (Fin n) R)).IsUpperTriangular := by
  intro r c hcr
  rw [conj_coe_permutationGL_apply, phiEmbed_def, Matrix.of_apply, ← strand_eq_mk,
    ← strandSucc_eq_mk]
  have hne : σ⁻¹ r ≠ σ⁻¹ c := fun h ↦ hcr.ne' (σ⁻¹.injective h)
  have hst : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strandSucc i :=
    TauCeti.BraidGroup.strand_ne_strandSucc i
  rw [Equiv.Perm.inv_def] at hne ⊢
  by_cases hr0 : σ.symm r = TauCeti.BraidGroup.strand i
  · by_cases hc0 : σ.symm c = TauCeti.BraidGroup.strand i
    · exact absurd (hr0.trans hc0.symm) hne
    · by_cases hc1 : σ.symm c = TauCeti.BraidGroup.strandSucc i
      · have hlt : r < c := by
          have hr : r = σ (TauCeti.BraidGroup.strand i) := by simpa using congrArg σ hr0
          have hc : c = σ (TauCeti.BraidGroup.strandSucc i) := by simpa using congrArg σ hc1
          rw [hr, hc]
          exact hord
        exact absurd hlt (lt_asymm hcr)
      · simp [hr0, hc0, hc1]
  · by_cases hr1 : σ.symm r = TauCeti.BraidGroup.strandSucc i
    · by_cases hc0 : σ.symm c = TauCeti.BraidGroup.strand i
      · simp [hr1, hc0, hst.symm, hB]
      · by_cases hc1 : σ.symm c = TauCeti.BraidGroup.strandSucc i
        · exact absurd (hr1.trans hc1.symm) hne
        · simp [hr1, hst.symm, hc0, hc1]
    · simp [hr0, hr1, show r ≠ c from hcr.ne']

private lemma conj_transposition_isLowerTriangular {R : Type*} [CommRing R] (n : ℕ)
    (i : Fin (n - 1)) (M : Matrix (Fin n) (Fin n) R) (hM : M.IsLowerTriangular)
    (hswap : M (TauCeti.BraidGroup.strandSucc i) (TauCeti.BraidGroup.strand i) = 0) :
    let s := TauCeti.BraidGroup.transposition i
    ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) * M *
        (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R)).IsLowerTriangular := by
  intro s r c hrc
  have hrc' : r < c := OrderDual.toDual_lt_toDual.mp hrc
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
  have hentry :
      ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) * M *
          (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R)) r c =
        M (s r) (s c) := by
    have h := conj_coe_permutationGL_apply (R := R) s M r c
    rwa [hsinv] at h
  rw [hentry]
  by_cases hpair : r = TauCeti.BraidGroup.strand i ∧ c = TauCeti.BraidGroup.strandSucc i
  · rw [hpair.1, hpair.2]
    simpa [s] using hswap
  · have hlt : s r < s c := by
      rw [Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
        TauCeti.BraidGroup.val_transposition_apply]
      rw [Fin.lt_def] at hrc'
      have hne : r.val ≠ i.val ∨ c.val ≠ i.val + 1 := by
        by_contra hcon
        push Not at hcon
        exact hpair ⟨Fin.ext (hcon.1.trans (TauCeti.BraidGroup.val_strand i).symm),
          Fin.ext (hcon.2.trans (TauCeti.BraidGroup.val_strandSucc i).symm)⟩
      split_ifs <;> omega
    exact hM (OrderDual.toDual_lt_toDual.mpr hlt)

private lemma phiEmbed_isLowerTriangular {R : Type*} [CommRing R] (n : ℕ)
    (i : Fin (n - 1)) (B : Matrix (Fin 2) (Fin 2) R) (hB : B 0 1 = 0) :
    (phiEmbed n i B).IsLowerTriangular := by
  intro r c hrc
  have hrc' : r < c := OrderDual.toDual_lt_toDual.mp hrc
  have hne : r ≠ c := hrc'.ne
  have hne' : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strandSucc i :=
    TauCeti.BraidGroup.strand_ne_strandSucc i
  rw [phiEmbed_def, Matrix.of_apply, ← strand_eq_mk, ← strandSucc_eq_mk]
  by_cases hr0 : r = TauCeti.BraidGroup.strand i
  · by_cases hc0 : c = TauCeti.BraidGroup.strand i
    · exact absurd (hr0.trans hc0.symm) hne
    · by_cases hc1 : c = TauCeti.BraidGroup.strandSucc i
      · simp [hr0, hc1, hne'.symm, hB]
      · simp [hr0, hc0, hc1]
  · by_cases hr1 : r = TauCeti.BraidGroup.strandSucc i
    · by_cases hc0 : c = TauCeti.BraidGroup.strand i
      · exfalso
        rw [Fin.lt_def, hr1, hc0] at hrc'
        simp only [TauCeti.BraidGroup.val_strandSucc, TauCeti.BraidGroup.val_strand] at hrc'
        omega
      · by_cases hc1 : c = TauCeti.BraidGroup.strandSucc i
        · exact absurd (hr1.trans hc1.symm) hne
        · simp [hr1, hc0, hc1]
    · simp [hr0, hr1, hne]

private lemma wordProd_take_succ_of_lt {n : ℕ} (word : List (Fin (n - 1))) {k : ℕ}
    (hk : k < word.length) :
    (TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)) =
      (TauCeti.permCoxeterSystem n).wordProd (word.take k) *
        TauCeti.BraidGroup.transposition word[k] := by
  have htake : word.take (k + 1) = word.take k ++ [word[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  rw [htake, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
    TauCeti.permCoxeterSystem_simple]

private lemma wordProd_take_succ_of_le {n : ℕ} (word : List (Fin (n - 1))) {k : ℕ}
    (hk : word.length ≤ k) :
    (TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)) =
      (TauCeti.permCoxeterSystem n).wordProd (word.take k) := by
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- If `word` is reduced in `TauCeti.permCoxeterSystem n` and `k < word.length`, then the prefix
permutation `w_k` preserves the order of `strand word[k]` and `strandSucc word[k]`. -/
theorem wordProd_take_strand_lt_strandSucc {n : ℕ} {word : List (Fin (n - 1))}
    (hred : (TauCeti.permCoxeterSystem n).IsReduced word) {k : ℕ} (hk : k < word.length) :
    (TauCeti.permCoxeterSystem n).wordProd (word.take k) (TauCeti.BraidGroup.strand word[k]) <
      (TauCeti.permCoxeterSystem n).wordProd (word.take k)
        (TauCeti.BraidGroup.strandSucc word[k]) := by
  set cs := TauCeti.permCoxeterSystem n
  set w := cs.wordProd (word.take k)
  set i := word[k]
  have hred_k : cs.IsReduced (word.take k) := hred.take k
  have hred_k1 : cs.IsReduced (word.take (k + 1)) := hred.take (k + 1)
  have hlen_k : cs.length w = k := by
    rw [hred_k.eq, List.length_take_of_le hk.le]
  have hlen_k1 : cs.length (w * cs.simple i) = k + 1 := by
    have htake : cs.wordProd (word.take (k + 1)) = w * cs.simple i := by
      rw [wordProd_take_succ_of_lt word hk, TauCeti.permCoxeterSystem_simple]
    rw [← htake, hred_k1.eq, List.length_take_of_le hk]
  have hndesc : ¬cs.IsRightDescent w i := by
    rw [CoxeterSystem.IsRightDescent, hlen_k, hlen_k1]
    omega
  have hnrev : ¬w (TauCeti.BraidGroup.strandSucc i) < w (TauCeti.BraidGroup.strand i) := by
    rwa [← TauCeti.isRightDescent_permCoxeterSystem_iff]
  have hne : w (TauCeti.BraidGroup.strand i) ≠ w (TauCeti.BraidGroup.strandSucc i) :=
    w.injective.ne (TauCeti.BraidGroup.strand_ne_strandSucc i)
  exact lt_of_le_of_ne (not_lt.mp hnrev) hne

/-- Core upper-right decomposition: for any reduced word `word` and any $k \ge 0$, the product
$A(\mathbf{a})_{\le k} \iota(w_k^{-1})$ is upper triangular. -/
theorem longProductMat_mul_perm_inv_isUpperTriangular {R : Type*} [CommRing R] (n : ℕ)
    (word : List (Fin (n - 1))) (hred : (TauCeti.permCoxeterSystem n).IsReduced word)
    (a b c : ℕ → R) (k : ℕ) :
    (longProductMat n word a b c k *
        (TauCeti.permutationGL (k := R)
          ((TauCeti.permCoxeterSystem n).wordProd (word.take k))⁻¹ :
          Matrix (Fin n) (Fin n) R)).IsUpperTriangular := by
  induction k with
  | zero =>
    simp [Matrix.blockTriangular_one]
  | succ k ih =>
    by_cases hk : k < word.length
    · set i := word[k]
      set w := (TauCeti.permCoxeterSystem n).wordProd (word.take k)
      set s := TauCeti.BraidGroup.transposition i
      have hsinv : s⁻¹ = s :=
        inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
      have hw_succ : ((TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)))⁻¹ = s * w⁻¹ := by
        rw [wordProd_take_succ_of_lt word hk, _root_.mul_inv_rev, hsinv]
      have hfact :
          longProductMat n word a b c (k + 1) *
              (TauCeti.permutationGL (k := R)
                ((TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)))⁻¹ :
                Matrix (Fin n) (Fin n) R) =
            (longProductMat n word a b c k *
                (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R)) *
              ((TauCeti.permutationGL (k := R) w : Matrix (Fin n) (Fin n) R) *
                phiEmbed n i !![b k, a k; 0, c k] *
                (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R)) := by
        calc
          longProductMat n word a b c (k + 1) *
              (TauCeti.permutationGL (k := R)
                ((TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)))⁻¹ :
                Matrix (Fin n) (Fin n) R)
            = (longProductMat n word a b c k * phiEmbed n i (matThreeParam (a k) (b k) (c k))) *
                ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) *
                  (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R)) := by
              rw [longProductMat_succ_of_lt n word a b c hk, hw_succ, ← coe_permutationGL_mul]
          _ = longProductMat n word a b c k *
                (phiEmbed n i (matThreeParam (a k) (b k) (c k)) *
                  (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R)) *
                (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R) := by
              simp only [Matrix.mul_assoc]
          _ = longProductMat n word a b c k *
                phiEmbed n i !![b k, a k; 0, c k] *
                (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R) := by
              rw [← phiEmbed_swapMat2, ← phiEmbed_mul, matThreeParam_mul_swap]
          _ = (longProductMat n word a b c k *
                  (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R)) *
                ((TauCeti.permutationGL (k := R) w : Matrix (Fin n) (Fin n) R) *
                  phiEmbed n i !![b k, a k; 0, c k] *
                  (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R)) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc
                (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R),
                coe_permutationGL_inv_mul_self w, Matrix.one_mul]
      rw [hfact]
      refine ih.mul (conj_phiEmbed_isUpperTriangular n i w
        (wordProd_take_strand_lt_strandSucc hred hk) _ rfl)
    · have hle : word.length ≤ k := not_lt.mp hk
      rw [longProductMat_succ_of_le n word a b c hle, wordProd_take_succ_of_le word hle]
      exact ih

/-- `GL`-level upper-right decomposition: $A(\mathbf{a})_{\le k} \iota(w_k)^{-1} \in B_+(n)$. -/
theorem longProductGL_mul_perm_inv_mem_upperTriangularGroup {R : Type*} [CommRing R] (n : ℕ)
    (word : List (Fin (n - 1))) (hred : (TauCeti.permCoxeterSystem n).IsReduced word)
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    longProductGL n word a b c k *
        (TauCeti.permutationGL (k := R)
          ((TauCeti.permCoxeterSystem n).wordProd (word.take k)))⁻¹ ∈
      TauCeti.upperTriangularGroup (Fin n) R := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, Units.val_mul, ← map_inv, coe_longProductGL]
  exact longProductMat_mul_perm_inv_isUpperTriangular n word hred a
    (fun m ↦ (b m : R)) (fun m ↦ (c m : R)) k

/-- Core lower-left decomposition: for any reduced word `word` and any $k \ge 0$, the product
$\iota(w_k^{-1}) A(\mathbf{a})_{\le k}$ is lower triangular. -/
theorem perm_inv_mul_longProductMat_isLowerTriangular {R : Type*} [CommRing R] (n : ℕ)
    (word : List (Fin (n - 1))) (hred : (TauCeti.permCoxeterSystem n).IsReduced word)
    (a b c : ℕ → R) (k : ℕ) :
    ((TauCeti.permutationGL (k := R)
          ((TauCeti.permCoxeterSystem n).wordProd (word.take k))⁻¹ :
          Matrix (Fin n) (Fin n) R) *
        longProductMat n word a b c k).IsLowerTriangular := by
  induction k with
  | zero =>
    simp [Matrix.blockTriangular_one]
  | succ k ih =>
    by_cases hk : k < word.length
    · set i := word[k]
      set w := (TauCeti.permCoxeterSystem n).wordProd (word.take k)
      set s := TauCeti.BraidGroup.transposition i
      have hsinv : s⁻¹ = s :=
        inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
      have hw_succ : ((TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)))⁻¹ = s * w⁻¹ := by
        rw [wordProd_take_succ_of_lt word hk, _root_.mul_inv_rev, hsinv]
      have hss :
          (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) *
              (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) =
            1 := by
        have h := coe_permutationGL_mul_inv_self (R := R) s
        rwa [hsinv] at h
      have hfact :
          (TauCeti.permutationGL (k := R)
                ((TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)))⁻¹ :
                Matrix (Fin n) (Fin n) R) *
              longProductMat n word a b c (k + 1) =
            ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) *
                ((TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R) *
                  longProductMat n word a b c k) *
                (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R)) *
              phiEmbed n i !![c k, 0; a k, b k] := by
        calc
          (TauCeti.permutationGL (k := R)
                ((TauCeti.permCoxeterSystem n).wordProd (word.take (k + 1)))⁻¹ :
                Matrix (Fin n) (Fin n) R) *
              longProductMat n word a b c (k + 1)
            = ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) *
                  (TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R)) *
                (longProductMat n word a b c k *
                  phiEmbed n i (matThreeParam (a k) (b k) (c k))) := by
              rw [longProductMat_succ_of_lt n word a b c hk, hw_succ, ← coe_permutationGL_mul]
          _ = ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) *
                  ((TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R) *
                    longProductMat n word a b c k) *
                  (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R)) *
                ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) *
                  phiEmbed n i (matThreeParam (a k) (b k) (c k))) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R)
                (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R), hss, Matrix.one_mul]
          _ = ((TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R) *
                  ((TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R) *
                    longProductMat n word a b c k) *
                  (TauCeti.permutationGL (k := R) s : Matrix (Fin n) (Fin n) R)) *
                phiEmbed n i !![c k, 0; a k, b k] := by
              rw [← phiEmbed_swapMat2, ← phiEmbed_mul, swap_mul_matThreeParam]
      have hswap :
          ((TauCeti.permutationGL (k := R) w⁻¹ : Matrix (Fin n) (Fin n) R) *
              longProductMat n word a b c k)
            (TauCeti.BraidGroup.strandSucc i) (TauCeti.BraidGroup.strand i) = 0 := by
        rw [coe_permutationGL_mul_apply, inv_inv]
        have hU := longProductMat_mul_perm_inv_isUpperTriangular n word hred a b c k
        have hlt := wordProd_take_strand_lt_strandSucc hred hk
        have hzero := hU hlt
        rw [mul_coe_permutationGL_apply] at hzero
        simpa only [w, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using hzero
      rw [hfact]
      refine (conj_transposition_isLowerTriangular n i _ ih hswap).mul
        (phiEmbed_isLowerTriangular n i _ rfl)
    · have hle : word.length ≤ k := not_lt.mp hk
      rw [wordProd_take_succ_of_le word hle, longProductMat_succ_of_le n word a b c hle]
      exact ih

/-- `GL`-level lower-left decomposition: $\iota(w_k)^{-1} A(\mathbf{a})_{\le k} \in B_-(n)$. -/
theorem perm_inv_mul_longProductGL_mem_lowerTriangularGroup {R : Type*} [CommRing R] (n : ℕ)
    (word : List (Fin (n - 1))) (hred : (TauCeti.permCoxeterSystem n).IsReduced word)
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    (TauCeti.permutationGL (k := R)
          ((TauCeti.permCoxeterSystem n).wordProd (word.take k)))⁻¹ *
        longProductGL n word a b c k ∈
      lowerTriangularGroup n R := by
  rw [mem_lowerTriangularGroup_iff, Units.val_mul, ← map_inv, coe_longProductGL]
  exact perm_inv_mul_longProductMat_isLowerTriangular n word hred a
    (fun m ↦ (b m : R)) (fun m ↦ (c m : R)) k

end CoreDecompositions

/-! ### 3. Total Product Theorem and General Permutation Decomposition (§12.1–§12.2) -/

section MainTheorems

private lemma mem_cUpperBorel_iff_antiDiagPermGL_mul {R : Type*} [CommRing R] (n : ℕ)
    {g : GL (Fin n) R} :
    g ∈ cUpperBorel n R ↔ antiDiagPermGL n R * g ∈ lowerTriangularGroup n R := by
  rw [← antiDiagPermGL_mul_mem_cUpperBorel_iff n, ← mul_assoc, antiDiagPermGL_sq, one_mul]

/-- Total $c(n)$-fold matrix product theorem: for any reduced decomposition $u \in A(n, 2)$ of
$w_0(n)$ and arbitrary parameters $\mathbf{a}, \mathbf{b}, \mathbf{c}$, the matrix $A(\mathbf{a})$
is $c$-upper triangular (§12.1, L3346–3347). -/
theorem longProductMat_isCUpperTriangular {R : Type*} [CommRing R] (n : ℕ)
    (u : RedDecomp n) (a b c : ℕ → R) :
    IsCUpperTriangular (longProductMat n u.1 a b c u.1.length) := by
  have hU := longProductMat_mul_perm_inv_isUpperTriangular n u.1 u.2.1 a b c u.1.length
  have htake : (TauCeti.permCoxeterSystem n).wordProd (u.1.take u.1.length) = Fin.revPerm := by
    rw [List.take_length]
    exact u.2.2
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right (by ext x; simp)
  rw [htake, hrev_inv] at hU
  rw [isCUpperTriangular_iff_rev]
  intro i j hij
  have hzero := hU hij
  rw [mul_coe_permutationGL_apply] at hzero
  convert hzero using 2
  ext
  simp [Fin.revPerm_apply]
  omega

/-- Total $c(n)$-fold `GL` product theorem: for any reduced decomposition $u \in A(n, 2)$ and
invertible $b_m, c_m \in R^\times$, $A(\mathbf{a}) \in B_+^c(n)$ (§12.1, L3346–3347). -/
theorem longProduct_mem_cUpperBorel {R : Type*} [CommRing R] (n : ℕ) (u : RedDecomp n)
    (a : ℕ → R) (b c : ℕ → Rˣ) :
    longProductGL n u.1 a b c u.1.length ∈ cUpperBorel n R := by
  rw [← mul_antiDiagPermGL_mem_upperTriangular_iff, antiDiagPermGL_def]
  have hU := longProductGL_mul_perm_inv_mem_upperTriangularGroup n u.1 u.2.1 a b c u.1.length
  have htake : (TauCeti.permCoxeterSystem n).wordProd (u.1.take u.1.length) = Fin.revPerm := by
    rw [List.take_length]
    exact u.2.2
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right (by ext x; simp)
  rw [htake, ← map_inv, hrev_inv] at hU
  exact hU

/-- Over a nontrivial commutative ring, a permutation matrix is upper triangular iff the
permutation is the identity. -/
theorem permutationGL_mem_upperTriangularGroup_iff {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {τ : Equiv.Perm (Fin n)} :
    TauCeti.permutationGL (k := R) τ ∈ TauCeti.upperTriangularGroup (Fin n) R ↔ τ = 1 := by
  constructor
  · intro hτ
    rw [TauCeti.UpperTriangularGroup.mem_iff] at hτ
    have hle : ∀ j : Fin n, (τ j).val ≤ j.val := by
      intro j
      by_contra hgt
      have hlt : j < τ j := Fin.lt_def.mpr (not_le.mp hgt)
      have hzero := hτ hlt
      simp [coe_permutationGL_apply] at hzero
    have hsum : ∑ j : Fin n, (τ j).val = ∑ j : Fin n, j.val :=
      Equiv.sum_comp τ Fin.val
    have heq : ∀ j ∈ (Finset.univ : Finset (Fin n)), (τ j).val = j.val :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum
    ext j
    exact heq j (Finset.mem_univ j)
  · rintro rfl
    rw [map_one]
    exact (TauCeti.upperTriangularGroup (Fin n) R).one_mem

/-- Over a nontrivial commutative ring, a permutation matrix is lower triangular iff the
permutation is the identity. -/
theorem permutationGL_mem_lowerTriangularGroup_iff {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {τ : Equiv.Perm (Fin n)} :
    TauCeti.permutationGL (k := R) τ ∈ lowerTriangularGroup n R ↔ τ = 1 := by
  constructor
  · intro hτ
    rw [mem_lowerTriangularGroup_iff] at hτ
    have hle : ∀ j : Fin n, j.val ≤ (τ j).val := by
      intro j
      by_contra hlt
      have hlt' : τ j < j := Fin.lt_def.mpr (not_le.mp hlt)
      have hzero := hτ (OrderDual.toDual_lt_toDual.mpr hlt')
      simp [coe_permutationGL_apply] at hzero
    have hsum : ∑ j : Fin n, j.val = ∑ j : Fin n, (τ j).val :=
      (Equiv.sum_comp τ Fin.val).symm
    have heq : ∀ j ∈ (Finset.univ : Finset (Fin n)), j.val = (τ j).val :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum
    ext j
    exact (heq j (Finset.mem_univ j)).symm
  · rintro rfl
    rw [map_one]
    exact (lowerTriangularGroup n R).one_mem

/-- Factorization of $w_0(n) = w_k w'_k$ for any reduced decomposition $u \in A(n, 2)$ and
truncation index $k$. -/
theorem wordProd_take_mul_wordProd_drop {n : ℕ} (u : RedDecomp n) (k : ℕ) :
    (TauCeti.permCoxeterSystem n).wordProd (u.1.take k) *
        (TauCeti.permCoxeterSystem n).wordProd (u.1.drop k) =
      Fin.revPerm := by
  rw [← CoxeterSystem.wordProd_append, List.take_append_drop]
  exact u.2.2

/-- Explicit formula $w'_k = w_k^{-1} w_0(n)$ for the suffix permutation of a truncation. -/
theorem wordProd_drop_eq_inv_mul_revPerm {n : ℕ} (u : RedDecomp n) (k : ℕ) :
    (TauCeti.permCoxeterSystem n).wordProd (u.1.drop k) =
      ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹ * Fin.revPerm :=
  eq_inv_mul_of_mul_eq (wordProd_take_mul_wordProd_drop u k)

/-- Left permutation membership for arbitrary truncated products (over any commutative ring):
$\iota(w_0(n) w_k^{-1}) A(\mathbf{a})_{\le k} \in B_+^c(n)$. -/
theorem perm_mul_longProductGL_mem_cUpperBorel {R : Type*} [CommRing R] (n : ℕ) (u : RedDecomp n)
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    TauCeti.permutationGL (k := R)
          (Fin.revPerm * ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹) *
        longProductGL n u.1 a b c k ∈
      cUpperBorel n R := by
  rw [mem_cUpperBorel_iff_antiDiagPermGL_mul, antiDiagPermGL_def]
  have hrev_sq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext x; simp
  have heq :
      TauCeti.permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin n)) *
          (TauCeti.permutationGL (k := R)
              (Fin.revPerm * ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹) *
            longProductGL n u.1 a b c k) =
        (TauCeti.permutationGL (k := R)
            ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k)))⁻¹ *
          longProductGL n u.1 a b c k := by
    rw [← mul_assoc, ← map_mul, ← mul_assoc, hrev_sq, one_mul, map_inv]
  rw [heq]
  exact perm_inv_mul_longProductGL_mem_lowerTriangularGroup n u.1 u.2.1 a b c k

/-- Right permutation membership for arbitrary truncated products (over any commutative ring):
$A(\mathbf{a})_{\le k} \iota(w'_k) \in B_+^c(n)$. -/
theorem longProductGL_mul_perm_mem_cUpperBorel {R : Type*} [CommRing R] (n : ℕ) (u : RedDecomp n)
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    longProductGL n u.1 a b c k *
        TauCeti.permutationGL (k := R)
          ((TauCeti.permCoxeterSystem n).wordProd (u.1.drop k)) ∈
      cUpperBorel n R := by
  rw [← mul_antiDiagPermGL_mem_upperTriangular_iff, antiDiagPermGL_def]
  have heq :
      longProductGL n u.1 a b c k *
          TauCeti.permutationGL (k := R)
            ((TauCeti.permCoxeterSystem n).wordProd (u.1.drop k)) *
          TauCeti.permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin n)) =
        longProductGL n u.1 a b c k *
          (TauCeti.permutationGL (k := R)
            ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k)))⁻¹ := by
    have hdrop :
        (TauCeti.permCoxeterSystem n).wordProd (u.1.drop k) * Fin.revPerm =
          ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹ := by
      rw [wordProd_drop_eq_inv_mul_revPerm, mul_assoc]
      have hsq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
      rw [hsq, mul_one]
    rw [mul_assoc, ← map_mul, hdrop, map_inv]
  rw [heq]
  exact longProductGL_mul_perm_inv_mem_upperTriangularGroup n u.1 u.2.1 a b c k

/-- **Repaired Theorem `\label{permut-decomp-gen}` (L3392–3400)** for an arbitrary reduced
decomposition $u \in A(n, 2)$ and all $k \ge 0$ (covering $0 \le k \le c(n)$):
(a) $\sigma = w_0(n) w_k^{-1}$ is the unique permutation with
$\iota(\sigma) A(\mathbf{a})_{\le k} \in B_+^c(n)$;
(b) $\sigma = w'_k = w_k^{-1} w_0(n)$ is the unique permutation with
$A(\mathbf{a})_{\le k} \iota(\sigma) \in B_+^c(n)$. -/
theorem permutDecompGen {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (u : RedDecomp n)
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    (∀ σ : Equiv.Perm (Fin n),
        TauCeti.permutationGL (k := R) σ * longProductGL n u.1 a b c k ∈ cUpperBorel n R ↔
          σ = Fin.revPerm * ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹) ∧
      (∀ σ : Equiv.Perm (Fin n),
        longProductGL n u.1 a b c k * TauCeti.permutationGL (k := R) σ ∈ cUpperBorel n R ↔
          σ = (TauCeti.permCoxeterSystem n).wordProd (u.1.drop k)) := by
  set w := (TauCeti.permCoxeterSystem n).wordProd (u.1.take k)
  have hrev_sq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
  have hL : (TauCeti.permutationGL (k := R) w)⁻¹ * longProductGL n u.1 a b c k ∈
      lowerTriangularGroup n R :=
    perm_inv_mul_longProductGL_mem_lowerTriangularGroup n u.1 u.2.1 a b c k
  have hU : longProductGL n u.1 a b c k * (TauCeti.permutationGL (k := R) w)⁻¹ ∈
      TauCeti.upperTriangularGroup (Fin n) R :=
    longProductGL_mul_perm_inv_mem_upperTriangularGroup n u.1 u.2.1 a b c k
  constructor
  · intro σ
    constructor
    · intro hmem
      rw [mem_cUpperBorel_iff_antiDiagPermGL_mul, antiDiagPermGL_def] at hmem
      have hprod :
          TauCeti.permutationGL (k := R) (Fin.revPerm * σ * w) *
              ((TauCeti.permutationGL (k := R) w)⁻¹ * longProductGL n u.1 a b c k) =
            TauCeti.permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin n)) *
              (TauCeti.permutationGL (k := R) σ * longProductGL n u.1 a b c k) := by
        simp only [map_mul, mul_assoc, mul_inv_cancel_left]
      rw [← hprod] at hmem
      have hperm : TauCeti.permutationGL (k := R) (Fin.revPerm * σ * w) ∈
          lowerTriangularGroup n R :=
        (mul_mem_cancel_right hL).mp hmem
      rw [permutationGL_mem_lowerTriangularGroup_iff] at hperm
      have h1 : σ * w = Fin.revPerm := by
        calc
          σ * w = Fin.revPerm * (Fin.revPerm * σ * w) := by
            simp only [← mul_assoc, hrev_sq, one_mul]
          _ = Fin.revPerm * 1 := by rw [hperm]
          _ = Fin.revPerm := mul_one _
      exact eq_mul_inv_of_mul_eq h1
    · rintro rfl
      exact perm_mul_longProductGL_mem_cUpperBorel n u a b c k
  · intro σ
    constructor
    · intro hmem
      rw [← mul_antiDiagPermGL_mem_upperTriangular_iff, antiDiagPermGL_def] at hmem
      have hprod :
          (longProductGL n u.1 a b c k * (TauCeti.permutationGL (k := R) w)⁻¹) *
              TauCeti.permutationGL (k := R) (w * σ * Fin.revPerm) =
            longProductGL n u.1 a b c k * TauCeti.permutationGL (k := R) σ *
              TauCeti.permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin n)) := by
        simp only [map_mul, mul_assoc, inv_mul_cancel_left]
      rw [← hprod] at hmem
      have hperm : TauCeti.permutationGL (k := R) (w * σ * Fin.revPerm) ∈
          TauCeti.upperTriangularGroup (Fin n) R :=
        (mul_mem_cancel_left hU).mp hmem
      rw [permutationGL_mem_upperTriangularGroup_iff] at hperm
      have h1 : w * σ = Fin.revPerm := by
        calc
          w * σ = (w * σ * Fin.revPerm) * Fin.revPerm := by
            simp only [mul_assoc, hrev_sq, mul_one]
          _ = 1 * Fin.revPerm := by rw [hperm]
          _ = Fin.revPerm := one_mul _
      rw [wordProd_drop_eq_inv_mul_revPerm]
      exact eq_inv_mul_of_mul_eq h1
    · rintro rfl
      exact longProductGL_mul_perm_mem_cUpperBorel n u a b c k

/-- Characterization of the unique left permutation in `\label{permut-decomp-gen}` (a). -/
theorem perm_mul_longProductGL_mem_cUpperBorel_iff {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (u : RedDecomp n) (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := R) σ * longProductGL n u.1 a b c k ∈ cUpperBorel n R ↔
      σ = Fin.revPerm * ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹ :=
  (permutDecompGen n u a b c k).1 σ

/-- Characterization of the unique right permutation in `\label{permut-decomp-gen}` (b). -/
theorem longProductGL_mul_perm_mem_cUpperBorel_iff {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (u : RedDecomp n) (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    longProductGL n u.1 a b c k * TauCeti.permutationGL (k := R) σ ∈ cUpperBorel n R ↔
      σ = (TauCeti.permCoxeterSystem n).wordProd (u.1.drop k) :=
  (permutDecompGen n u a b c k).2 σ

end MainTheorems

/-! ### 4. Minimal and Maximal Reduced Decompositions (§12.2, L3363–3383) -/

section MinMaxDecompositions

/-- Recursive helper constructing the minimal reduced word of $w_0(k + 1)$. -/
def minRedWordAux : (k : ℕ) → List (Fin k)
  | 0 => []
  | k + 1 => (minRedWordAux k).map Fin.castSucc ++ (List.finRange (k + 1)).reverse

private lemma length_minRedWordAux (k : ℕ) : (minRedWordAux k).length = (k + 1).choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [minRedWordAux, List.length_append, List.length_map, List.length_reverse,
      List.length_finRange, ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]

/-- The minimal reduced word $s_1 (s_2 s_1) \cdots (s_{n-1} \cdots s_1)$ of $w_0(n)$ in $0$-based
Coxeter indices (`Fin (n - 1)`) (L3365). -/
def minRedWord (n : ℕ) : List (Fin (n - 1)) :=
  minRedWordAux (n - 1)

/-- Length of `minRedWord n` equals $\binom{n}{2}$. -/
@[simp]
theorem length_minRedWord (n : ℕ) : (minRedWord n).length = n.choose 2 := by
  cases n with
  | zero => simp [minRedWord, minRedWordAux]
  | succ m =>
    simpa [minRedWord] using length_minRedWordAux m

private lemma transposition_castSucc_last {m : ℕ} (i : Fin m) :
    TauCeti.BraidGroup.transposition (n := m + 2) i.castSucc (Fin.last (m + 1)) =
      Fin.last (m + 1) := by
  rw [TauCeti.BraidGroup.transposition_eq_swap]
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · refine Fin.ne_of_val_ne ?_
    simp only [TauCeti.BraidGroup.val_strand, Fin.val_castSucc, Fin.val_last]
    omega
  · refine Fin.ne_of_val_ne ?_
    simp only [TauCeti.BraidGroup.val_strandSucc, Fin.val_castSucc, Fin.val_last]
    omega

private lemma transposition_castSucc_castSucc {m : ℕ} (i : Fin m) (y : Fin (m + 1)) :
    TauCeti.BraidGroup.transposition (n := m + 2) i.castSucc y.castSucc =
      (TauCeti.BraidGroup.transposition (n := m + 1) i y).castSucc := by
  apply Fin.ext
  rw [Fin.val_castSucc, TauCeti.BraidGroup.val_transposition_apply,
    TauCeti.BraidGroup.val_transposition_apply]
  simp only [Fin.val_castSucc]

private lemma wordProd_map_castSucc_last {m : ℕ} (ω : List (Fin m)) :
    ((TauCeti.permCoxeterSystem (m + 2)).wordProd (ω.map Fin.castSucc)) (Fin.last (m + 1)) =
      Fin.last (m + 1) := by
  induction ω with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple,
      Equiv.Perm.mul_apply, ih, transposition_castSucc_last]

private lemma wordProd_map_castSucc_castSucc {m : ℕ} (ω : List (Fin m)) (y : Fin (m + 1)) :
    ((TauCeti.permCoxeterSystem (m + 2)).wordProd (ω.map Fin.castSucc)) y.castSucc =
      (((TauCeti.permCoxeterSystem (m + 1)).wordProd ω) y).castSucc := by
  induction ω with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, transposition_castSucc_castSucc]

private lemma wordProd_minRedWordAux (m : ℕ) :
    (TauCeti.permCoxeterSystem (m + 1)).wordProd (minRedWordAux m) = Fin.revPerm := by
  induction m with
  | zero =>
    ext1 x
    exact Fin.ext (by omega)
  | succ m ih =>
    rw [minRedWordAux, CoxeterSystem.wordProd_append]
    have hrev_rot :
        (TauCeti.permCoxeterSystem (m + 2)).wordProd (List.finRange (m + 1)).reverse =
          (finRotate (m + 2))⁻¹ := by
      have hfr := TauCeti.permCoxeterSystem_wordProd_finRange (n := m + 2)
      change (TauCeti.permCoxeterSystem (m + 2)).wordProd (List.finRange (m + 1)) =
          finRotate (m + 2) at hfr
      rw [CoxeterSystem.wordProd_reverse, hfr]
    rw [hrev_rot]
    ext1 x
    rw [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    refine Fin.cases ?_ ?_ x
    · have h0 : (finRotate (m + 2))⁻¹ (0 : Fin (m + 2)) = Fin.last (m + 1) := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact (finRotate_last (n := m + 1)).symm
      rw [h0, wordProd_map_castSucc_last]
      simp
    · intro y
      have hy : (finRotate (m + 2))⁻¹ y.succ = y.castSucc := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        apply Fin.ext
        have hrot := congrArg Fin.val (finRotate_of_lt (n := m + 1) y.isLt).symm
        simp [Fin.val_succ]
      rw [hy, wordProd_map_castSucc_castSucc, ih, Fin.revPerm_apply]
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
      omega

/-- The product of `minRedWord n` in `S_n` is `Fin.revPerm`. -/
theorem wordProd_minRedWord (n : ℕ) :
    (TauCeti.permCoxeterSystem n).wordProd (minRedWord n) = Fin.revPerm := by
  cases n with
  | zero =>
    ext x
    exact Fin.elim0 x
  | succ m => simpa [minRedWord] using wordProd_minRedWordAux m

/-- `minRedWord n` is a valid reduced decomposition of $w_0(n)$ in `RedDecomp n`. -/
theorem minRedWord_mem_redDecomp (n : ℕ) :
    (TauCeti.permCoxeterSystem n).IsReduced (minRedWord n) ∧
      (TauCeti.permCoxeterSystem n).wordProd (minRedWord n) = Fin.revPerm :=
  (mem_redDecomp_iff (minRedWord n)).mpr
    ⟨length_minRedWord n, by rw [← TauCeti.permCoxeterSystem_wordProd, wordProd_minRedWord]⟩

/-- The minimal reduced decomposition $s_1 s_2 s_1 s_3 s_2 s_1 \cdots$ as an element of
`RedDecomp n` (L3365). -/
def minRedDecomp (n : ℕ) : RedDecomp n :=
  ⟨minRedWord n, minRedWord_mem_redDecomp n⟩

/-- The maximal reduced word $s_{n-1} (s_{n-2} s_{n-1}) \cdots (s_1 \cdots s_{n-1})$ of $w_0(n)$
obtained by reversing the simple generator indices `Fin.rev` in `minRedWord n` (correcting the
$s_n$ typo at L3369). -/
def maxRedWord (n : ℕ) : List (Fin (n - 1)) :=
  (minRedWord n).map Fin.rev

/-- Length of `maxRedWord n` equals $\binom{n}{2}$. -/
@[simp]
theorem length_maxRedWord (n : ℕ) : (maxRedWord n).length = n.choose 2 := by
  simp [maxRedWord]

private lemma revPerm_mul_transposition_mul_revPerm {n : ℕ} (i : Fin (n - 1)) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * TauCeti.BraidGroup.transposition i * Fin.revPerm =
      TauCeti.BraidGroup.transposition i.rev := by
  have hrev_strand : Fin.rev (TauCeti.BraidGroup.strand i.rev) =
      TauCeti.BraidGroup.strandSucc i := by
    apply Fin.ext
    simp only [Fin.val_rev, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    have hi := i.isLt
    omega
  have hrev_strandSucc : Fin.rev (TauCeti.BraidGroup.strandSucc i.rev) =
      TauCeti.BraidGroup.strand i := by
    apply Fin.ext
    simp only [Fin.val_rev, TauCeti.BraidGroup.val_strandSucc, TauCeti.BraidGroup.val_strand]
    have hi := i.isLt
    omega
  ext x
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  by_cases hx0 : x = TauCeti.BraidGroup.strand i.rev
  · subst hx0
    rw [TauCeti.BraidGroup.transposition_apply_strand, hrev_strand,
      TauCeti.BraidGroup.transposition_apply_strandSucc, ← hrev_strandSucc, Fin.rev_rev]
  · by_cases hx1 : x = TauCeti.BraidGroup.strandSucc i.rev
    · subst hx1
      rw [TauCeti.BraidGroup.transposition_apply_strandSucc, hrev_strandSucc,
        TauCeti.BraidGroup.transposition_apply_strand, ← hrev_strand, Fin.rev_rev]
    · have hfx0 : Fin.rev x ≠ TauCeti.BraidGroup.strand i := by
        intro h
        apply hx1
        apply Fin.ext
        have h' := congrArg Fin.val h
        simp only [Fin.val_rev, TauCeti.BraidGroup.val_strand,
          TauCeti.BraidGroup.val_strandSucc] at h' ⊢
        have hi := i.isLt
        omega
      have hfx1 : Fin.rev x ≠ TauCeti.BraidGroup.strandSucc i := by
        intro h
        apply hx0
        apply Fin.ext
        have h' := congrArg Fin.val h
        simp only [Fin.val_rev, TauCeti.BraidGroup.val_strandSucc,
          TauCeti.BraidGroup.val_strand] at h' ⊢
        have hi := i.isLt
        omega
      rw [TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne hfx0 hfx1, Equiv.swap_apply_of_ne_of_ne hx0 hx1, Fin.rev_rev]

private lemma wordProd_map_rev {n : ℕ} (ω : List (Fin (n - 1))) :
    (TauCeti.permCoxeterSystem n).wordProd (ω.map Fin.rev) =
      Fin.revPerm * (TauCeti.permCoxeterSystem n).wordProd ω * Fin.revPerm := by
  have hsq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
  induction ω with
  | nil => simp [hsq]
  | cons a t ih =>
    rw [List.map_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple,
      ih, ← revPerm_mul_transposition_mul_revPerm a]
    simp only [mul_assoc]
    rw [← mul_assoc (Fin.revPerm : Equiv.Perm (Fin n)) Fin.revPerm, hsq, one_mul]

/-- The product of `maxRedWord n` in `S_n` is `Fin.revPerm`. -/
theorem wordProd_maxRedWord (n : ℕ) :
    (TauCeti.permCoxeterSystem n).wordProd (maxRedWord n) = Fin.revPerm := by
  have hsq : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
  rw [maxRedWord, wordProd_map_rev, wordProd_minRedWord, hsq, one_mul]

/-- `maxRedWord n` is a valid reduced decomposition of $w_0(n)$ in `RedDecomp n`. -/
theorem maxRedWord_mem_redDecomp (n : ℕ) :
    (TauCeti.permCoxeterSystem n).IsReduced (maxRedWord n) ∧
      (TauCeti.permCoxeterSystem n).wordProd (maxRedWord n) = Fin.revPerm :=
  (mem_redDecomp_iff (maxRedWord n)).mpr
    ⟨length_maxRedWord n, by rw [← TauCeti.permCoxeterSystem_wordProd, wordProd_maxRedWord]⟩

/-- The maximal reduced decomposition $s_{n-1} s_{n-2} s_{n-1} \cdots$ as an element of
`RedDecomp n` (correcting $s_n$ to $s_{n-1}$ at L3369). -/
def maxRedDecomp (n : ℕ) : RedDecomp n :=
  ⟨maxRedWord n, maxRedWord_mem_redDecomp n⟩

/-- At $n = 3$, `minRedDecomp 3` coincides with `(121)` (`red3_121`). -/
theorem minRedDecomp_three : minRedDecomp 3 = red3_121 :=
  Subtype.ext (by decide)

/-- At $n = 3$, `maxRedDecomp 3` coincides with `(212)` (`red3_212`). -/
theorem maxRedDecomp_three : maxRedDecomp 3 = red3_212 :=
  Subtype.ext (by decide)

/-- At $n = 4$, `(minRedDecomp 4).1` coincides with `(121321)`. -/
theorem minRedWord_four : minRedWord 4 = A42Obj.w121321.word := by
  decide

/-- At $n = 4$, `(maxRedDecomp 4).1` coincides with `(323123)`. -/
theorem maxRedWord_four : maxRedWord 4 = A42Obj.w323123.word := by
  decide

/-- **Repaired Theorem `\label{permut-decomp}` (L3376–3383)** specialized to `minRedDecomp n`:
for all $k \ge 0$ (covering $0 \le k \le c(n)$), $w_0(n) w_k^{-1}$ is the unique left permutation
and $w'_k$ is the unique right permutation putting $A(\mathbf{a})_{\le k}$ into $B_+^c(n)$. -/
theorem minRedDecomp_permutDecomp {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ)
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    (∀ σ : Equiv.Perm (Fin n),
        TauCeti.permutationGL (k := R) σ * longProductGL n (minRedDecomp n).1 a b c k ∈
            cUpperBorel n R ↔
          σ = Fin.revPerm *
            ((TauCeti.permCoxeterSystem n).wordProd ((minRedDecomp n).1.take k))⁻¹) ∧
      (∀ σ : Equiv.Perm (Fin n),
        longProductGL n (minRedDecomp n).1 a b c k * TauCeti.permutationGL (k := R) σ ∈
            cUpperBorel n R ↔
          σ = (TauCeti.permCoxeterSystem n).wordProd ((minRedDecomp n).1.drop k)) :=
  permutDecompGen n (minRedDecomp n) a b c k

/-- **Repaired Theorem `\label{permut-decomp}` (L3376–3383)** specialized to `maxRedDecomp n`:
for all $k \ge 0$ (covering $0 \le k \le c(n)$), $w_0(n) w_k^{-1}$ is the unique left permutation
and $w'_k$ is the unique right permutation putting $A(\mathbf{a})_{\le k}$ into $B_+^c(n)$. -/
theorem maxRedDecomp_permutDecomp {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ)
    (a : ℕ → R) (b c : ℕ → Rˣ) (k : ℕ) :
    (∀ σ : Equiv.Perm (Fin n),
        TauCeti.permutationGL (k := R) σ * longProductGL n (maxRedDecomp n).1 a b c k ∈
            cUpperBorel n R ↔
          σ = Fin.revPerm *
            ((TauCeti.permCoxeterSystem n).wordProd ((maxRedDecomp n).1.take k))⁻¹) ∧
      (∀ σ : Equiv.Perm (Fin n),
        longProductGL n (maxRedDecomp n).1 a b c k * TauCeti.permutationGL (k := R) σ ∈
            cUpperBorel n R ↔
          σ = (TauCeti.permCoxeterSystem n).wordProd ((maxRedDecomp n).1.drop k)) :=
  permutDecompGen n (maxRedDecomp n) a b c k

end MinMaxDecompositions

end Papers.arxiv_2601_18039
