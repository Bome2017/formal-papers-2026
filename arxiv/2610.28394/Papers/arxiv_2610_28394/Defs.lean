module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Pádraig Ó Catháin, "On complete
   morphisms of Butson Hadamard matrices", arXiv:2610.28394v1, https://arxiv.org/abs/2610.28394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Core Definitions for Butson Hadamard Matrices, Complete Morphisms, and Amiable Pairs

This module defines Butson Hadamard matrices $\mathrm{BH}(n, k)$, Fourier Butson matrices,
blockwise morphism images $H^\phi$, complete morphisms $\mathrm{BH}(n, k) \to \mathrm{BH}(mn, t)$,
canonical primitive roots $\zeta_k$, and $(k, t)$-flat and $(k, t)$-amiable matrix pairs,
together with their basic `@[simp]` and closure API, following Ronan Egan and Pádraig Ó Catháin,
*On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`).

## Main declarations

- Butson Hadamard matrices:
  `IsButsonHadamard`, `IsButsonHadamard.entryRoot`, `isButsonHadamard_iff_mul_conjTranspose`,
  `IsButsonHadamard.kronecker`, `primitiveFourierMatrix`,
  `isButsonHadamard_primitiveFourierMatrix`, `fourierButson`, `isButsonHadamard_fourierButson`
- Complete morphisms:
  `butsonBlockProd`, `butsonBlockImage`, `IsCompleteMorphism`, `CompleteMorphism`,
  `CompleteMorphism.isButsonHadamard_butsonBlockProd`, `CompleteMorphism.ofDvd`,
  `CompleteMorphism.comp`
- Primitive roots and matrix pairs:
  `zetaRoot`, `isPrimitiveRoot_zetaRoot`, `exists_zetaRoot_pow_eq`,
  `IsFlatPair`, `IsAmiablePair`, `AmiablePair`

## Source correspondence

- `OCathainEganCompleteMorphisms.tex` (`arXiv:2610.28394v1`):
  - Section 1: `IsButsonHadamard`, `isButsonHadamard_iff_mul_conjTranspose`,
    `IsButsonHadamard.kronecker`, `fourierButson`, `isButsonHadamard_fourierButson`.
  - Section 1 Definition: `butsonBlockProd`, `butsonBlockImage`, `IsCompleteMorphism`,
    `CompleteMorphism`, `CompleteMorphism.isButsonHadamard_butsonBlockProd`,
    `CompleteMorphism.ofDvd`, `CompleteMorphism.comp`.
  - Section 2 Definition (`\label{def:pair}`): `IsFlatPair`, `IsAmiablePair`, `AmiablePair`.
-/

public section

namespace Papers.arxiv_2610_28394

open Matrix
open scoped Kronecker Polynomial

private lemma smul_one_apply {α : Type*} [DecidableEq α] (c : ℂ) (i j : α) :
    (c • (1 : Matrix α α ℂ)) i j = if i = j then c else 0 := by
  by_cases h : i = j <;> simp [h]

private lemma mem_unitary_of_pow_eq_one {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) :
    z ∈ unitary ℂ := by
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hk.ne'
  have hconj : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  exact Unitary.mem_iff.mpr ⟨by rwa [mul_comm], hconj⟩

/-- For $k > 0$ and $u \in \mu_k \subset \mathbb{C}$, $u \overline{u} = 1$. -/
theorem mul_star_coe_rootOfUnity {k : ℕ} (hk : 0 < k) (u : rootsOfUnity k ℂ) :
    (((u : ℂˣ) : ℂ)) * star (((u : ℂˣ) : ℂ)) = 1 :=
  (Unitary.mem_iff.mp (mem_unitary_of_pow_eq_one hk ((mem_rootsOfUnity' k (u : ℂˣ)).mp u.2))).2

section ButsonHadamard

/-- $H \in \mathrm{M}_n(\mathbb{C})$ lies in $\mathrm{BH}(n, k)$ if $H$ is complex Hadamard and
every entry satisfies $H_{ij}^k = 1$. -/
def IsButsonHadamard (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) : Prop :=
  H.IsHadamard ∧ ∀ i j : n, H i j ^ k = 1

lemma isButsonHadamard_def (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    IsButsonHadamard k H = (H.IsHadamard ∧ ∀ i j : n, H i j ^ k = 1) := (rfl)

@[simp low, grind =]
lemma isButsonHadamard_iff {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} :
    IsButsonHadamard k H ↔ H.IsHadamard ∧ ∀ i j : n, H i j ^ k = 1 := Iff.rfl

/-- The $(i, j)$-entry of $H \in \mathrm{BH}(n, k)$ as an element of `rootsOfUnity k ℂ`. -/
noncomputable def IsButsonHadamard.entryRoot {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : IsButsonHadamard k H) (i j : n) : rootsOfUnity k ℂ :=
  ⟨Unitary.toUnits ⟨H i j, hH.1.apply_mem i j⟩, (mem_rootsOfUnity' k _).mpr (hH.2 i j)⟩

section ButsonLemmas

variable {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- Every Butson Hadamard matrix is a complex Hadamard matrix. -/
theorem IsButsonHadamard.isHadamard (hH : IsButsonHadamard k H) : H.IsHadamard := hH.1

/-- Every entry of $H \in \mathrm{BH}(n, k)$ satisfies $H_{ij}^k = 1$. -/
theorem IsButsonHadamard.entry_pow_eq_one (hH : IsButsonHadamard k H) (i j : n) :
    H i j ^ k = 1 := hH.2 i j

/-- Every entry of a Butson Hadamard matrix has complex modulus $1$. -/
theorem IsButsonHadamard.norm_entry_eq_one (hH : IsButsonHadamard k H) (i j : n) :
    ‖H i j‖ = 1 := by
  have hnorm : ‖star (H i j) * H i j‖ = 1 := by
    rw [(Unitary.mem_iff.mp (hH.isHadamard.apply_mem i j)).1, norm_one]
  rw [norm_mul, norm_star, ← sq] at hnorm
  nlinarith [norm_nonneg (H i j)]

lemma IsButsonHadamard.entryRoot_def (hH : IsButsonHadamard k H) (i j : n) :
    hH.entryRoot i j = ⟨Unitary.toUnits ⟨H i j, hH.isHadamard.apply_mem i j⟩,
      (mem_rootsOfUnity' k _).mpr (hH.entry_pow_eq_one i j)⟩ := (rfl)

@[simp, grind =]
theorem IsButsonHadamard.coe_entryRoot (hH : IsButsonHadamard k H) (i j : n) :
    (((hH.entryRoot i j : ℂˣ) : ℂ)) = H i j := (rfl)

/-- For $k > 0$, $H \in \mathrm{BH}(n, k)$ iff all $H_{ij}^k = 1$ and $H H^\ast = n I_n$. -/
theorem isButsonHadamard_iff_mul_conjTranspose (hk : 0 < k) :
    IsButsonHadamard k H ↔
      (∀ i j : n, H i j ^ k = 1) ∧ H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) := by
  refine ⟨fun hH ↦ ⟨hH.entry_pow_eq_one, hH.isHadamard.mul_conjTranspose⟩, fun ⟨hpow, hmul⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · have hempty : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
    exact ⟨⟨fun i ↦ hempty.elim i, hmul, Matrix.ext fun i ↦ hempty.elim i⟩, hpow⟩
  · exact ⟨IsHadamard.of_mul_conjTranspose (fun i j ↦ mem_unitary_of_pow_eq_one hk (hpow i j))
      hmul (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')), hpow⟩

/-- Monotonicity: $k_1 \mid k_2$ implies $\mathrm{BH}(n, k_1) \subseteq \mathrm{BH}(n, k_2)$. -/
theorem IsButsonHadamard.mono_dvd {k₁ k₂ : ℕ} (hdvd : k₁ ∣ k₂) (hH : IsButsonHadamard k₁ H) :
    IsButsonHadamard k₂ H := by
  obtain ⟨d, rfl⟩ := hdvd
  exact ⟨hH.isHadamard, fun i j ↦ by rw [pow_mul, hH.entry_pow_eq_one i j, one_pow]⟩

/-- Conjugate transpose preserves `IsButsonHadamard`. -/
theorem IsButsonHadamard.conjTranspose (hH : IsButsonHadamard k H) :
    IsButsonHadamard k Hᴴ :=
  ⟨hH.isHadamard.conjTranspose, fun i j ↦ by
    rw [conjTranspose_apply, ← star_pow, hH.entry_pow_eq_one j i, star_one]⟩

@[simp, grind =]
theorem isButsonHadamard_conjTranspose_iff :
    IsButsonHadamard k Hᴴ ↔ IsButsonHadamard k H :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsButsonHadamard.conjTranspose⟩

/-- Transpose preserves `IsButsonHadamard`. -/
theorem IsButsonHadamard.transpose (hH : IsButsonHadamard k H) : IsButsonHadamard k Hᵀ :=
  ⟨hH.isHadamard.transpose, fun i j ↦ hH.entry_pow_eq_one j i⟩

@[simp, grind =]
theorem isButsonHadamard_transpose_iff :
    IsButsonHadamard k Hᵀ ↔ IsButsonHadamard k H :=
  ⟨fun h ↦ by simpa using h.transpose, IsButsonHadamard.transpose⟩

/-- Reindexing rows and columns preserves `IsButsonHadamard`. -/
theorem IsButsonHadamard.reindex {m : Type*} [Fintype m] [DecidableEq m] (e₁ e₂ : n ≃ m)
    (hH : IsButsonHadamard k H) : IsButsonHadamard k (reindex e₁ e₂ H) :=
  ⟨hH.isHadamard.reindex e₁ e₂, fun i j ↦ hH.entry_pow_eq_one (e₁.symm i) (e₂.symm j)⟩

@[simp, grind =]
theorem isButsonHadamard_submatrix_equiv_iff {m : Type*} [Fintype m] [DecidableEq m]
    (e₁ e₂ : m ≃ n) :
    IsButsonHadamard k (H.submatrix e₁ e₂) ↔ IsButsonHadamard k H :=
  ⟨fun h ↦ by simpa using h.reindex e₁ e₂,
    fun h ↦ by simpa [reindex_apply] using h.reindex e₁.symm e₂.symm⟩

/-- Reindexing equivalence preserves `IsButsonHadamard`. -/
@[grind =]
theorem isButsonHadamard_reindex_iff {m : Type*} [Fintype m] [DecidableEq m] (e₁ e₂ : n ≃ m) :
    IsButsonHadamard k (reindex e₁ e₂ H) ↔ IsButsonHadamard k H := by
  rw [reindex_apply, isButsonHadamard_submatrix_equiv_iff]

/-- Row scaling of $H \in \mathrm{BH}(n, k)$ ($k > 0$) by $\mu_k$ preserves `IsButsonHadamard`. -/
theorem IsButsonHadamard.diagonal_rootsOfUnity_mul (hk : 0 < k) (r : n → rootsOfUnity k ℂ)
    (hH : IsButsonHadamard k H) :
    IsButsonHadamard k (diagonal (fun i ↦ (((r i : ℂˣ) : ℂ))) * H) := by
  rw [isButsonHadamard_iff_mul_conjTranspose hk]
  refine ⟨fun i j ↦ by
    rw [diagonal_mul, mul_pow, (mem_rootsOfUnity' k (r i : ℂˣ)).mp (r i).2,
      hH.entry_pow_eq_one i j, one_mul], ?_⟩
  set D := diagonal (fun i ↦ (((r i : ℂˣ) : ℂ)))
  have hD : D * Dᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Pi.star_apply] using mul_star_coe_rootOfUnity hk (r i)
    · simp [hij]
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc D H Hᴴ, hH.isHadamard.mul_conjTranspose,
    mul_smul_comm, mul_one, smul_mul_assoc, hD]

/-- Column scaling in $\mathrm{BH}(n, k)$ ($k > 0$) by $\mu_k$ preserves `IsButsonHadamard`. -/
theorem IsButsonHadamard.mul_diagonal_rootsOfUnity (hk : 0 < k) (c : n → rootsOfUnity k ℂ)
    (hH : IsButsonHadamard k H) :
    IsButsonHadamard k (H * diagonal (fun j ↦ (((c j : ℂˣ) : ℂ)))) := by
  rw [← isButsonHadamard_transpose_iff, transpose_mul, diagonal_transpose]
  exact hH.transpose.diagonal_rootsOfUnity_mul hk c

/-- Scaling $H \in \mathrm{BH}(n, k)$ ($k > 0$) by $u \in \mu_k$ preserves `IsButsonHadamard`. -/
theorem IsButsonHadamard.smul_rootOfUnity (hk : 0 < k) (u : rootsOfUnity k ℂ)
    (hH : IsButsonHadamard k H) : IsButsonHadamard k ((((u : ℂˣ) : ℂ)) • H) := by
  have hdiag : ((((u : ℂˣ) : ℂ)) • H) = diagonal (fun _ : n ↦ (((u : ℂˣ) : ℂ))) * H := by
    ext i j; simp
  rw [hdiag]
  exact hH.diagonal_rootsOfUnity_mul hk (fun _ ↦ u)

end ButsonLemmas

/-- Kronecker product closure: $H_1 \in \mathrm{BH}(m, k_1)$ and $H_2 \in \mathrm{BH}(n, k_2)$
give $H_1 \otimes H_2 \in \mathrm{BH}(m \times n, k)$ whenever $\mathrm{lcm}(k_1, k_2) \mid k$. -/
theorem IsButsonHadamard.kronecker {k₁ k₂ k : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {H₁ : Matrix m m ℂ} {H₂ : Matrix n n ℂ}
    (hH₁ : IsButsonHadamard k₁ H₁) (hH₂ : IsButsonHadamard k₂ H₂) (hdvd : Nat.lcm k₁ k₂ ∣ k) :
    IsButsonHadamard k (H₁ ⊗ₖ H₂) := by
  have h₁ := hH₁.mono_dvd ((Nat.dvd_lcm_left k₁ k₂).trans hdvd)
  have h₂ := hH₂.mono_dvd ((Nat.dvd_lcm_right k₁ k₂).trans hdvd)
  refine ⟨h₁.isHadamard.kronecker h₂.isHadamard, fun p q ↦ ?_⟩
  rw [kroneckerMap_apply, mul_pow, h₁.entry_pow_eq_one, h₂.entry_pow_eq_one, mul_one]

/-- Fourier matrix $(\eta^{i j})_{0 \le i, j < p}$ associated to an arbitrary $p$-th root of
unity $\eta \in \mathbb{C}$. -/
def primitiveFourierMatrix (p : ℕ) (η : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦ η ^ (i.val * j.val)

lemma primitiveFourierMatrix_def (p : ℕ) (η : ℂ) :
    primitiveFourierMatrix p η = Matrix.of fun i j ↦ η ^ (i.val * j.val) := (rfl)

@[simp, grind =]
theorem primitiveFourierMatrix_apply (p : ℕ) (η : ℂ) (i j : Fin p) :
    primitiveFourierMatrix p η i j = η ^ (i.val * j.val) := (rfl)

/-- For $p > 0$ and any primitive $p$-th root of unity $\eta \in \mathbb{C}$,
`primitiveFourierMatrix p η` belongs to $\mathrm{BH}(p, p)$. -/
theorem isButsonHadamard_primitiveFourierMatrix {p : ℕ} (hp : 0 < p) {η : ℂ}
    (hη : IsPrimitiveRoot η p) : IsButsonHadamard p (primitiveFourierMatrix p η) := by
  rw [isButsonHadamard_iff_mul_conjTranspose hp]
  have hunit : η ∈ unitary ℂ := mem_unitary_of_pow_eq_one hp hη.pow_eq_one
  have hstar_η : star η = η⁻¹ := mul_left_cancel₀ (hη.ne_zero hp.ne')
    ((Unitary.mem_iff.mp hunit).2.trans (mul_inv_cancel₀ (hη.ne_zero hp.ne')).symm)
  refine ⟨fun i j ↦ by
    change (η ^ (i.val * j.val)) ^ p = 1
    rw [← pow_mul, mul_comm _ p, pow_mul, hη.pow_eq_one, one_pow], ?_⟩
  ext i j
  rw [Matrix.mul_apply, smul_one_apply]
  simp only [conjTranspose_apply, primitiveFourierMatrix_apply, Fintype.card_fin]
  split_ifs with hij
  · subst hij
    have hterm : ∀ l : Fin p, η ^ (i.val * l.val) * star (η ^ (i.val * l.val)) = 1 :=
      fun l ↦ (Unitary.mem_iff.mp (pow_mem hunit _)).2
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
    simp
  · wlog hlt : j.val < i.val generalizing i j
    · have hgt : i.val < j.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij)
      simpa [star_sum, star_mul] using congrArg star (this j i (Ne.symm hij) hgt)
    set d := i.val - j.val
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hndvd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos (by have := i.isLt; omega)
    have hω_pow : (η ^ d) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
    have hω_ne : η ^ d ≠ 1 := fun h1 ↦ hndvd (hη.dvd_of_pow_eq_one d h1)
    have hrew : ∑ l : Fin p, η ^ (i.val * l.val) * star (η ^ (j.val * l.val)) =
        ∑ l ∈ Finset.range p, (η ^ d) ^ l := by
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
        (Fin.sum_univ_eq_sum_range (fun l ↦ (η ^ d) ^ l) p)
      have hi_eq : i.val * l.val = d * l.val + j.val * l.val := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      rw [hi_eq, pow_add, mul_assoc, star_pow, hstar_η, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ (hη.ne_zero hp.ne')), mul_one, pow_mul]
    have hgeom : (∑ l ∈ Finset.range p, (η ^ d) ^ l) * (η ^ d - 1) = 0 := by
      rw [geom_sum_mul, hω_pow, sub_self]
    rw [hrew]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

/-- Canonical $k \times k$ Fourier matrix $F_k = (\exp(2\pi i / k)^{r c})_{0 \le r, c < k}$. -/
noncomputable def fourierButson (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ (Complex.exp (2 * Real.pi * Complex.I / k)) ^ (i.val * j.val)

lemma fourierButson_def (k : ℕ) :
    fourierButson k =
      Matrix.of fun i j ↦ (Complex.exp (2 * Real.pi * Complex.I / k)) ^ (i.val * j.val) := (rfl)

@[simp, grind =]
theorem fourierButson_apply {k : ℕ} (i j : Fin k) :
    fourierButson k i j = (Complex.exp (2 * Real.pi * Complex.I / k)) ^ (i.val * j.val) := (rfl)

/-- For every $p > 0$, `fourierButson p` belongs to $\mathrm{BH}(p, p)$. -/
theorem isButsonHadamard_fourierButson {p : ℕ} (hp : 0 < p) :
    IsButsonHadamard p (fourierButson p) :=
  isButsonHadamard_primitiveFourierMatrix hp (Complex.isPrimitiveRoot_exp p hp.ne')

/-- For $p > 0$ with $p \mid k$, `fourierButson p` belongs to $\mathrm{BH}(p, k)$. -/
theorem isButsonHadamard_fourierButson_of_dvd {p k : ℕ} (hp : 0 < p) (hdvd : p ∣ k) :
    IsButsonHadamard k (fourierButson p) :=
  (isButsonHadamard_fourierButson hp).mono_dvd hdvd

end ButsonHadamard

section CompleteMorphismDefs

/-- Blockwise substitution of $\phi : \mu_k \to \mathrm{M}_m(\mathbb{C})$ into
$H \in \mathrm{BH}(n, k)$, indexed on `n × Fin m`. -/
noncomputable def butsonBlockProd {k m : ℕ} (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : IsButsonHadamard k H) :
    Matrix (n × Fin m) (n × Fin m) ℂ :=
  fun p q ↦ φ (hH.entryRoot p.1 q.1) p.2 q.2

lemma butsonBlockProd_def {k m : ℕ} (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : IsButsonHadamard k H) :
    butsonBlockProd φ H hH = fun p q ↦ φ (hH.entryRoot p.1 q.1) p.2 q.2 := (rfl)

@[simp, grind =]
theorem butsonBlockProd_apply {k m : ℕ} (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : IsButsonHadamard k H)
    (p q : n × Fin m) :
    butsonBlockProd φ H hH p q = φ (hH.entryRoot p.1 q.1) p.2 q.2 := (rfl)

/-- Blockwise image $H^\phi \in \mathrm{M}_{m n}(\mathbb{C})$ of $H \in \mathrm{BH}(n, k)$ under
$\phi : \mu_k \to \mathrm{M}_m(\mathbb{C})$, reindexed onto `Fin (m * n)`. -/
noncomputable def butsonBlockImage {k m : ℕ} (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ)
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : IsButsonHadamard k H) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  reindex ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv) (butsonBlockProd φ H hH)

lemma butsonBlockImage_def {k m : ℕ} (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ)
    {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : IsButsonHadamard k H) :
    butsonBlockImage φ H hH =
      reindex ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv) (butsonBlockProd φ H hH) :=
  (rfl)

@[simp, grind =]
theorem isButsonHadamard_butsonBlockImage_iff {k m t n : ℕ}
    (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : IsButsonHadamard k H) :
    IsButsonHadamard t (butsonBlockImage φ H hH) ↔
      IsButsonHadamard t (butsonBlockProd φ H hH) := by
  rw [butsonBlockImage_def, isButsonHadamard_reindex_iff]

/-- A map $\phi : \mu_k \to \mathrm{M}_m(\mathbb{C})$ is a complete morphism
$\mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$ if every $\phi(\zeta)$ has entries in $\mu_t$ and
every $H \in \mathrm{BH}(n, k)$ maps to $H^\phi \in \mathrm{BH}(m n, t)$. -/
def IsCompleteMorphism (k m t : ℕ) (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ (ζ : rootsOfUnity k ℂ) (r s : Fin m), (φ ζ r s) ^ t = 1) ∧
    ∀ ⦃n : ℕ⦄ (H : Matrix (Fin n) (Fin n) ℂ) (hH : IsButsonHadamard k H),
      IsButsonHadamard t (butsonBlockImage φ H hH)

lemma isCompleteMorphism_def (k m t : ℕ) (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) :
    IsCompleteMorphism k m t φ =
      ((∀ (ζ : rootsOfUnity k ℂ) (r s : Fin m), (φ ζ r s) ^ t = 1) ∧
        ∀ ⦃n : ℕ⦄ (H : Matrix (Fin n) (Fin n) ℂ) (hH : IsButsonHadamard k H),
          IsButsonHadamard t (butsonBlockImage φ H hH)) := (rfl)

@[simp, grind =]
lemma isCompleteMorphism_iff {k m t : ℕ} {φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ} :
    IsCompleteMorphism k m t φ ↔
      (∀ (ζ : rootsOfUnity k ℂ) (r s : Fin m), (φ ζ r s) ^ t = 1) ∧
        ∀ ⦃n : ℕ⦄ (H : Matrix (Fin n) (Fin n) ℂ) (hH : IsButsonHadamard k H),
          IsButsonHadamard t (butsonBlockImage φ H hH) := Iff.rfl

/-- Bundled complete morphism $\mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$. -/
@[ext] structure CompleteMorphism (k m t : ℕ) where
  /-- Underlying block map $\phi : \mu_k \to \mathrm{M}_m(\mathbb{C})$. -/
  toFun : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ
  /-- Every entry of $\phi(\zeta)$ is a $t$-th root of unity. -/
  entry_pow_eq_one : ∀ (ζ : rootsOfUnity k ℂ) (r s : Fin m), (toFun ζ r s) ^ t = 1
  /-- Blockwise image of any $H \in \mathrm{BH}(n, k)$ lies in $\mathrm{BH}(m n, t)$. -/
  map_isButsonHadamard : ∀ ⦃n : ℕ⦄ (H : Matrix (Fin n) (Fin n) ℂ) (hH : IsButsonHadamard k H),
    IsButsonHadamard t (butsonBlockImage toFun H hH)

/-- Coercion of `CompleteMorphism k m t` to `rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ`. -/
instance instFunLikeCompleteMorphism (k m t : ℕ) :
    FunLike (CompleteMorphism k m t) (rootsOfUnity k ℂ) (Matrix (Fin m) (Fin m) ℂ) where
  coe := CompleteMorphism.toFun
  coe_injective _ _ h := CompleteMorphism.ext h

@[simp, grind =]
theorem CompleteMorphism.coe_toFun {k m t : ℕ} (φ : CompleteMorphism k m t) :
    φ.toFun = (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) := (rfl)

@[simp, grind =]
theorem CompleteMorphism.coe_mk {k m t : ℕ}
    (f : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) (h₁ h₂) :
    ((⟨f, h₁, h₂⟩ : CompleteMorphism k m t) : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) = f :=
  (rfl)

/-- Every bundled `CompleteMorphism` satisfies `IsCompleteMorphism`. -/
theorem CompleteMorphism.isCompleteMorphism {k m t : ℕ} (φ : CompleteMorphism k m t) :
    IsCompleteMorphism k m t φ := ⟨φ.entry_pow_eq_one, φ.map_isButsonHadamard⟩

/-- Construct a bundled `CompleteMorphism` from `IsCompleteMorphism`. -/
def CompleteMorphism.ofIsCompleteMorphism {k m t : ℕ}
    (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) (hφ : IsCompleteMorphism k m t φ) :
    CompleteMorphism k m t := ⟨φ, hφ.1, hφ.2⟩

@[simp, grind =]
theorem CompleteMorphism.coe_ofIsCompleteMorphism {k m t : ℕ}
    (φ : rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) (hφ : IsCompleteMorphism k m t φ) :
    (CompleteMorphism.ofIsCompleteMorphism φ hφ :
      rootsOfUnity k ℂ → Matrix (Fin m) (Fin m) ℂ) = φ := (rfl)

/-- Blockwise substitution of a complete morphism into any $H \in \mathrm{BH}(\iota, k)$ indexed by
a finite type $\iota$ produces a matrix in $\mathrm{BH}(\iota \times \mathrm{Fin}\,m, t)$. -/
theorem CompleteMorphism.isButsonHadamard_butsonBlockProd {k m t : ℕ}
    (φ : CompleteMorphism k m t) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : IsButsonHadamard k H) :
    IsButsonHadamard t (butsonBlockProd φ H hH) := by
  let e := Fintype.equivFin ι
  let H' := reindex e e H
  have hH' := hH.reindex e e
  have heq : butsonBlockProd φ H hH = (butsonBlockProd φ H' hH').submatrix
      (e.prodCongr (Equiv.refl (Fin m))) (e.prodCongr (Equiv.refl (Fin m))) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    have hroot : hH'.entryRoot (e i) (e j) = hH.entryRoot i j :=
      rootsOfUnity.coe_injective (by simp)
    simp [hroot]
  rw [heq, isButsonHadamard_submatrix_equiv_iff]
  exact (isButsonHadamard_butsonBlockImage_iff φ H' hH').mp (φ.map_isButsonHadamard H' hH')

/-- Inclusion complete morphism $\mathrm{BH}(n, k) \to \mathrm{BH}(n, t)$ for $k \mid t$. -/
noncomputable def CompleteMorphism.ofDvd {k t : ℕ} (hdvd : k ∣ t) : CompleteMorphism k 1 t where
  toFun ζ := Matrix.of fun _ _ ↦ (((ζ : ℂˣ) : ℂ))
  entry_pow_eq_one ζ _ _ := by
    obtain ⟨d, rfl⟩ := hdvd
    simp only [of_apply, pow_mul, (mem_rootsOfUnity' k (ζ : ℂˣ)).mp ζ.2, one_pow]
  map_isButsonHadamard _ H hH := by
    rw [isButsonHadamard_butsonBlockImage_iff]
    have heq : butsonBlockProd (fun ζ : rootsOfUnity k ℂ ↦
        Matrix.of fun _ _ : Fin 1 ↦ (((ζ : ℂˣ) : ℂ))) H hH =
        H.submatrix (Equiv.prodUnique (Fin _) (Fin 1)) (Equiv.prodUnique (Fin _) (Fin 1)) := by
      ext ⟨i, r⟩ ⟨j, s⟩; simp
    rw [heq, isButsonHadamard_submatrix_equiv_iff]
    exact hH.mono_dvd hdvd

@[simp, grind =]
theorem CompleteMorphism.ofDvd_apply {k t : ℕ} (hdvd : k ∣ t) (ζ : rootsOfUnity k ℂ)
    (r s : Fin 1) : CompleteMorphism.ofDvd hdvd ζ r s = (((ζ : ℂˣ) : ℂ)) := (rfl)

private noncomputable def liftRootOfPow {s : ℕ} (z : ℂ) (hz : z ^ s = 1) : rootsOfUnity s ℂ := by
  classical
  exact if hu : IsUnit z then ⟨hu.unit, (mem_rootsOfUnity' s _).mpr (by simpa using hz)⟩ else 1

private lemma liftRootOfPow_eq_entryRoot {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : IsButsonHadamard s H) (i j : n) (hz : H i j ^ s = 1) :
    liftRootOfPow (H i j) hz = hH.entryRoot i j := by
  have hu : IsUnit (H i j) := (Unitary.toUnits ⟨H i j, hH.isHadamard.apply_mem i j⟩).isUnit
  apply rootsOfUnity.coe_injective
  unfold liftRootOfPow
  split_ifs
  exact hu.unit_spec

/-- Composition of complete morphisms $\mathrm{BH}(n, k) \to \mathrm{BH}(m_1 n, s)$ and
$\mathrm{BH}(n', s) \to \mathrm{BH}(m_2 n', t)$. -/
noncomputable def CompleteMorphism.comp {k m₁ s m₂ t : ℕ}
    (φ₁ : CompleteMorphism k m₁ s) (φ₂ : CompleteMorphism s m₂ t) :
    CompleteMorphism k (m₂ * m₁) t where
  toFun ζ := reindex ((Equiv.prodComm (Fin m₁) (Fin m₂)).trans finProdFinEquiv)
    ((Equiv.prodComm (Fin m₁) (Fin m₂)).trans finProdFinEquiv)
    (fun p q : Fin m₁ × Fin m₂ ↦
      φ₂ (liftRootOfPow (φ₁ ζ p.1 q.1) (φ₁.entry_pow_eq_one ζ p.1 q.1)) p.2 q.2)
  entry_pow_eq_one _ _ _ := φ₂.entry_pow_eq_one _ _ _
  map_isButsonHadamard n H hH := by
    rw [isButsonHadamard_butsonBlockImage_iff]
    let H₁ := butsonBlockImage φ₁ H hH
    have hH₁ : IsButsonHadamard s H₁ := φ₁.map_isButsonHadamard H hH
    let e₁ := (Equiv.prodComm (Fin n) (Fin m₁)).trans finProdFinEquiv
    let e₂ := (Equiv.prodComm (Fin m₁) (Fin m₂)).trans finProdFinEquiv
    let eInv : Fin n × Fin (m₂ * m₁) ≃ Fin (m₁ * n) × Fin m₂ :=
      ((Equiv.refl (Fin n)).prodCongr e₂.symm).trans
        ((Equiv.prodAssoc (Fin n) (Fin m₁) (Fin m₂)).symm.trans (e₁.prodCongr (.refl (Fin m₂))))
    have heq : butsonBlockProd (fun ζ : rootsOfUnity k ℂ ↦ reindex e₂ e₂
        (fun p q : Fin m₁ × Fin m₂ ↦
          φ₂ (liftRootOfPow (φ₁ ζ p.1 q.1) (φ₁.entry_pow_eq_one ζ p.1 q.1)) p.2 q.2)) H hH =
        (butsonBlockProd φ₂ H₁ hH₁).submatrix eInv eInv := by
      ext ⟨i, u⟩ ⟨j, v⟩
      set p := e₂.symm u
      set q := e₂.symm v
      have hent : H₁ (e₁ (i, p.1)) (e₁ (j, q.1)) = φ₁ (hH.entryRoot i j) p.1 q.1 := by
        simp [H₁, butsonBlockImage_def, e₁]
      have hroot : liftRootOfPow (φ₁ (hH.entryRoot i j) p.1 q.1)
          (φ₁.entry_pow_eq_one (hH.entryRoot i j) p.1 q.1) =
          hH₁.entryRoot (e₁ (i, p.1)) (e₁ (j, q.1)) := by
        simpa [hent] using liftRootOfPow_eq_entryRoot hH₁ (e₁ (i, p.1)) (e₁ (j, q.1))
          (hent ▸ φ₁.entry_pow_eq_one (hH.entryRoot i j) p.1 q.1)
      change φ₂ (liftRootOfPow (φ₁ (hH.entryRoot i j) p.1 q.1) _) p.2 q.2 =
        φ₂ (hH₁.entryRoot (e₁ (i, p.1)) (e₁ (j, q.1))) p.2 q.2
      rw [hroot]
    rw [heq, isButsonHadamard_submatrix_equiv_iff]
    exact φ₂.isButsonHadamard_butsonBlockProd H₁ hH₁

end CompleteMorphismDefs

section PrimitiveRootsAndPairs

/-- Canonical primitive $k$-th root of unity $\zeta_k = \exp(2\pi i / k)$ in `rootsOfUnity k ℂ`. -/
noncomputable def zetaRoot (k : ℕ) (hk : 0 < k) : rootsOfUnity k ℂ :=
  let _ : NeZero k := ⟨hk.ne'⟩
  rootsOfUnity.mkOfPowEq (Complex.exp (2 * Real.pi * Complex.I / k))
    (Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one

lemma zetaRoot_def (k : ℕ) (hk : 0 < k) :
    zetaRoot k hk = (let _ : NeZero k := ⟨hk.ne'⟩
      rootsOfUnity.mkOfPowEq (Complex.exp (2 * Real.pi * Complex.I / k))
        (Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one) := (rfl)

@[simp, grind =]
theorem coe_zetaRoot (k : ℕ) (hk : 0 < k) :
    (((zetaRoot k hk : ℂˣ) : ℂ)) = Complex.exp (2 * Real.pi * Complex.I / k) := (rfl)

/-- The complex value of `zetaRoot k hk` is a primitive $k$-th root of unity. -/
theorem isPrimitiveRoot_zetaRoot (k : ℕ) (hk : 0 < k) :
    IsPrimitiveRoot (((zetaRoot k hk : ℂˣ) : ℂ)) k :=
  Complex.isPrimitiveRoot_exp k hk.ne'

/-- Every $u \in \mu_k$ ($k > 0$) equals $\zeta^j$ ($j < k$) for primitive $\zeta \in \mu_k$. -/
theorem exists_pow_eq_of_isPrimitiveRoot {k : ℕ} (hk : 0 < k) {ζ : rootsOfUnity k ℂ}
    (hζ : IsPrimitiveRoot (((ζ : ℂˣ) : ℂ)) k) (u : rootsOfUnity k ℂ) : ∃ j < k, ζ ^ j = u := by
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨j, hj, hpow⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' k (u : ℂˣ)).mp u.2)
  exact ⟨j, hj, rootsOfUnity.coe_injective (by simpa using hpow)⟩

/-- Every $u \in \mu_k$ ($k > 0$) is a power `(zetaRoot k hk) ^ j` ($j < k$). -/
theorem exists_zetaRoot_pow_eq {k : ℕ} (hk : 0 < k) (u : rootsOfUnity k ℂ) :
    ∃ j < k, zetaRoot k hk ^ j = u :=
  exists_pow_eq_of_isPrimitiveRoot hk (isPrimitiveRoot_zetaRoot k hk) u

/-- A pair $(U, Z)$ of $m \times m$ complex matrices is $(k, t)$-flat if $U$ is unitary,
$\Phi_k(U) = 0$, and every $U^j Z$ ($0 \le j < k$) has all entries in $\mu_t$. -/
def IsFlatPair (k t : ℕ) {m : ℕ} (U Z : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧ Polynomial.aeval U (Polynomial.cyclotomic k ℂ) = 0 ∧
    ∀ j < k, ∀ r s : Fin m, ((U ^ j * Z) r s) ^ t = 1

lemma isFlatPair_def (k t : ℕ) {m : ℕ} (U Z : Matrix (Fin m) (Fin m) ℂ) :
    IsFlatPair k t U Z = (U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      Polynomial.aeval U (Polynomial.cyclotomic k ℂ) = 0 ∧
      ∀ j < k, ∀ r s : Fin m, ((U ^ j * Z) r s) ^ t = 1) := (rfl)

@[simp, grind =]
lemma isFlatPair_iff {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ} :
    IsFlatPair k t U Z ↔ U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      Polynomial.aeval U (Polynomial.cyclotomic k ℂ) = 0 ∧
      ∀ j < k, ∀ r s : Fin m, ((U ^ j * Z) r s) ^ t = 1 := Iff.rfl

/-- A $(k, t)$-flat pair $(U, Z)$ is $(k, t)$-amiable if $Z Z^\ast = m I_m$. -/
def IsAmiablePair (k t : ℕ) {m : ℕ} (U Z : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsFlatPair k t U Z ∧ Z * Zᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)

lemma isAmiablePair_def (k t : ℕ) {m : ℕ} (U Z : Matrix (Fin m) (Fin m) ℂ) :
    IsAmiablePair k t U Z =
      (IsFlatPair k t U Z ∧ Z * Zᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) := (rfl)

@[simp, grind =]
lemma isAmiablePair_iff {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ} :
    IsAmiablePair k t U Z ↔ IsFlatPair k t U Z ∧ Z * Zᴴ = (m : ℂ) • 1 := Iff.rfl

section PairLemmas

variable {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}

/-- Unitarity projection of `IsFlatPair`. -/
theorem IsFlatPair.mem_unitaryGroup (h : IsFlatPair k t U Z) : U ∈ unitaryGroup (Fin m) ℂ := h.1

/-- Cyclotomic annihilation projection of `IsFlatPair`. -/
theorem IsFlatPair.aeval_cyclotomic (h : IsFlatPair k t U Z) :
    Polynomial.aeval U (Polynomial.cyclotomic k ℂ) = 0 := h.2.1

/-- Entry root-of-unity projection of `IsFlatPair` for $j < k$. -/
theorem IsFlatPair.pow_mul_entry_pow_eq_one (h : IsFlatPair k t U Z) {j : ℕ} (hj : j < k)
    (r s : Fin m) : ((U ^ j * Z) r s) ^ t = 1 := h.2.2 j hj r s

/-- If $(U, Z)$ is $(k, t)$-flat, then $U^k = 1$. -/
theorem IsFlatPair.pow_eq_one (h : IsFlatPair k t U Z) : U ^ k = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one k ℂ
  have hsub : Polynomial.aeval U (Polynomial.X ^ k - 1 : ℂ[X]) = 0 := by
    rw [hQ, map_mul, h.aeval_cyclotomic, zero_mul]
  simpa [sub_eq_zero] using hsub

/-- If $(U, Z)$ is $(k, t)$-flat and $k > 0$, then $((U^j Z)_{rs})^t = 1$ for every $j$. -/
theorem IsFlatPair.pow_mul_entry_pow_eq_one_all (h : IsFlatPair k t U Z) (hk : 0 < k) (j : ℕ)
    (r s : Fin m) : ((U ^ j * Z) r s) ^ t = 1 := by
  have hj_eq : U ^ j = U ^ (j % k) := by
    conv_lhs => rw [← Nat.div_add_mod j k]
    rw [pow_add, pow_mul, h.pow_eq_one, one_pow, one_mul]
  rw [hj_eq]
  exact h.pow_mul_entry_pow_eq_one (Nat.mod_lt j hk) r s

/-- Every $(k, t)$-amiable pair is $(k, t)$-flat. -/
theorem IsAmiablePair.isFlatPair (h : IsAmiablePair k t U Z) : IsFlatPair k t U Z := h.1

/-- Row orthogonality projection $Z Z^\ast = m I_m$ of `IsAmiablePair`. -/
theorem IsAmiablePair.mul_conjTranspose_Z (h : IsAmiablePair k t U Z) :
    Z * Zᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := h.2

/-- For $k, t > 0$, an amiable pair satisfies $U^j Z \in \mathrm{BH}(m, t)$ for all $j$. -/
theorem IsAmiablePair.isButsonHadamard_pow_mul (h : IsAmiablePair k t U Z) (hk : 0 < k)
    (ht : 0 < t) (j : ℕ) : IsButsonHadamard t (U ^ j * Z) := by
  rw [isButsonHadamard_iff_mul_conjTranspose ht]
  refine ⟨h.isFlatPair.pow_mul_entry_pow_eq_one_all hk j, ?_⟩
  have hUj_mul : U ^ j * (U ^ j)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (pow_mem h.isFlatPair.mem_unitaryGroup j)
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc (U ^ j) Z Zᴴ, h.mul_conjTranspose_Z,
    mul_smul_comm, mul_one, smul_mul_assoc, hUj_mul, Fintype.card_fin]

/-- For $k, t > 0$, if $(U, Z)$ is $(k, t)$-amiable then $Z \in \mathrm{BH}(m, t)$. -/
theorem IsAmiablePair.isButsonHadamard_Z (h : IsAmiablePair k t U Z) (hk : 0 < k) (ht : 0 < t) :
    IsButsonHadamard t Z := by
  simpa using h.isButsonHadamard_pow_mul hk ht 0

end PairLemmas

/-- Bundled $(k, t)$-amiable pair $(U, Z)$ of $m \times m$ complex matrices. -/
@[ext] structure AmiablePair (m k t : ℕ) where
  /-- Unitary matrix $U \in \mathrm{U}_m(\mathbb{C})$ annihilated by $\Phi_k$. -/
  U : Matrix (Fin m) (Fin m) ℂ
  /-- Base matrix $Z$ satisfying $Z Z^\ast = m I_m$. -/
  Z : Matrix (Fin m) (Fin m) ℂ
  /-- $U$ belongs to $\mathrm{U}_m(\mathbb{C})$. -/
  mem_unitaryGroup : U ∈ Matrix.unitaryGroup (Fin m) ℂ
  /-- $U$ is annihilated by $\Phi_k(X)$. -/
  aeval_cyclotomic : Polynomial.aeval U (Polynomial.cyclotomic k ℂ) = 0
  /-- Every matrix $U^j Z$ ($0 \le j < k$) has all entries in $\mu_t$. -/
  pow_mul_entry_pow_eq_one : ∀ j < k, ∀ r s : Fin m, ((U ^ j * Z) r s) ^ t = 1
  /-- Row orthogonality $Z Z^\ast = m I_m$. -/
  mul_conjTranspose_Z : Z * Zᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)

/-- Every bundled `AmiablePair` satisfies `IsAmiablePair`. -/
theorem AmiablePair.isAmiablePair {m k t : ℕ} (P : AmiablePair m k t) :
    IsAmiablePair k t P.U P.Z :=
  ⟨⟨P.mem_unitaryGroup, P.aeval_cyclotomic, P.pow_mul_entry_pow_eq_one⟩, P.mul_conjTranspose_Z⟩

/-- Construct a bundled `AmiablePair` from `IsAmiablePair`. -/
def AmiablePair.ofIsAmiablePair {m k t : ℕ} (U Z : Matrix (Fin m) (Fin m) ℂ)
    (h : IsAmiablePair k t U Z) : AmiablePair m k t := ⟨U, Z, h.1.1, h.1.2.1, h.1.2.2, h.2⟩

@[simp, grind =]
theorem AmiablePair.ofIsAmiablePair_U {m k t : ℕ} (U Z : Matrix (Fin m) (Fin m) ℂ)
    (h : IsAmiablePair k t U Z) : (AmiablePair.ofIsAmiablePair U Z h).U = U := (rfl)

@[simp, grind =]
theorem AmiablePair.ofIsAmiablePair_Z {m k t : ℕ} (U Z : Matrix (Fin m) (Fin m) ℂ)
    (h : IsAmiablePair k t U Z) : (AmiablePair.ofIsAmiablePair U Z h).Z = Z := (rfl)

end PrimitiveRootsAndPairs

end Papers.arxiv_2610_28394
