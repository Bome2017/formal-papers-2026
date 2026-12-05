module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Tan, Ying Zhang, "Fuglede's Conjecture
   for Cyclic Groups of Square-free Order", arXiv:2610.02218, https://arxiv.org/abs/2610.02218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntegerTiling.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Exponent

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Definitions and Character-Matrix Foundations for Square-Free Cyclic Fuglede Theory

This module develops the foundational cyclotomic, matrix-orthogonality, spectral-pair, tiling,
and Chinese Remainder Theorem definitions and equivalences under standard Lean axioms for the
study of Fuglede's conjecture on cyclic groups of square-free order.

## Main declarations

* `Papers.arxiv_2610_02218.zeta`, `Papers.arxiv_2610_02218.cyclotomicRatField`,
  `Papers.arxiv_2610_02218.cyclotomicIntRing`: the complex primitive root of unity
  $\zeta_d = \exp(2\pi i / d)$, the cyclotomic field $\mathbb{Q}(\zeta_n) \subseteq \mathbb{C}$,
  and the cyclotomic integer ring $\mathbb{Z}[\zeta_n] \subseteq \mathbb{C}$, together with
  conjugation stability and `ZMod.stdAddChar` bridges
  (`Papers.arxiv_2610_02218.stdAddChar_mul_star_stdAddChar`,
  `Papers.arxiv_2610_02218.star_stdAddChar_mul_stdAddChar`,
  `Papers.arxiv_2610_02218.stdAddChar_zmod_two`,
  `Papers.arxiv_2610_02218.star_addChar_apply`,
  `Papers.arxiv_2610_02218.addChar_apply_mem_cyclotomicIntRing`,
  `Papers.arxiv_2610_02218.stdAddChar_mem_cyclotomicIntRing`).
* `Papers.arxiv_2610_02218.mul_conjTranspose_eq_smul_one_iff`,
  `Papers.arxiv_2610_02218.eq_of_row_eq_of_mul_conjTranspose_eq_smul_one`,
  `Papers.arxiv_2610_02218.eq_of_col_eq_of_conjTranspose_mul_eq_smul_one`: equivalence of row
  and column orthogonality for square complex matrices and injectivity of row/column indexing.
* `Papers.arxiv_2610_02218.abelianCharMatrix`,
  `Papers.arxiv_2610_02218.IsAbelianSpectralPair`,
  `Papers.arxiv_2610_02218.IsAbelianSpectral`,
  `Papers.arxiv_2610_02218.abelianCharRestrictL2`,
  `Papers.arxiv_2610_02218.isAbelianSpectralPair_iff_orthogonalBasis_l2`,
  `Papers.arxiv_2610_02218.IsGroupTiling`, `Papers.arxiv_2610_02218.TilesGroup`: spectral
  pairs, $\ell^2(A)$ orthogonal-basis characterization, and translational tilings in finite
  abelian groups.
* `Papers.arxiv_2610_02218.cyclicCharMatrix`,
  `Papers.arxiv_2610_02218.IsCyclicSpectralPair`,
  `Papers.arxiv_2610_02218.IsCyclicSpectral`,
  `Papers.arxiv_2610_02218.bijective_stdAddChar_mulShift`,
  `Papers.arxiv_2610_02218.isCyclicSpectral_iff_isAbelianSpectral`,
  `Papers.arxiv_2610_02218.TilesCyclic`, `Papers.arxiv_2610_02218.subgroupMultiples`,
  `Papers.arxiv_2610_02218.standardCyclicSpectrum`: cyclic spectral pairs and spectra,
  Pontryagin self-duality on $\mathbb{Z}/N\mathbb{Z}$, cyclic tilings, and canonical subgroup
  complements and spectra.
* `Papers.arxiv_2610_02218.abelianProdAddChar`,
  `Papers.arxiv_2610_02218.abelianProdCharMatrix`,
  `Papers.arxiv_2610_02218.IsAbelianProdSpectralPair`,
  `Papers.arxiv_2610_02218.prodCharMatrix`, `Papers.arxiv_2610_02218.IsProdSpectralPair`,
  `Papers.arxiv_2610_02218.crtSpatialEquiv`, `Papers.arxiv_2610_02218.crtFreqEquiv`,
  `Papers.arxiv_2610_02218.stdAddChar_mul_eq_prod_crt`,
  `Papers.arxiv_2610_02218.isCyclicSpectralPair_iff_isProdSpectralPair_crt`: product character
  pairings on $H \times \mathbb{Z}/P\mathbb{Z}$ and $\mathbb{Z}/n\mathbb{Z} \times
  \mathbb{Z}/P\mathbb{Z}$ and Chinese Remainder spatial/frequency equivalences.

## Source correspondence

* `Squarefree_Cyclic_Fuglede_for_Advances_2026-09-10.tex`,
  Section 1.1: discrete and cyclic spectral sets, spectral pairs,
  character matrices, and translational tilings.
* Section 1.3: explicit subgroup tile complement $m\mathbb{Z}_N$
  (`subgroupMultiples`) and standard cyclic spectrum $(N/m)\{0, \dots, m - 1\}$
  (`standardCyclicSpectrum`).
* Section 2 preamble and `\label{cor:abelian-elimination}`:
  primitive roots $\zeta_d$, cyclotomic fields $\mathbb{Q}(\zeta_n)$ and integer rings
  $\mathbb{Z}[\zeta_n]$, product pairings on $\mathbb{Z}_n \times \mathbb{Z}_P$ and
  $H \times \mathbb{Z}_P$, and Chinese Remainder spatial and frequency coordinate maps.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2610_02218

/-! ### 1. Primitive roots, cyclotomic fields, and cyclotomic integer rings -/

section Cyclotomic

/-- The standard complex $d$-th root of unity $\zeta_d = \exp(2\pi i / d)$. -/
noncomputable def zeta (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / d)

theorem zeta_def (d : ℕ) : zeta d = Complex.exp (2 * Real.pi * Complex.I / d) :=
  rfl

@[simp, grind =]
theorem zeta_one : zeta 1 = 1 := by
  simp [zeta_def, Complex.exp_two_pi_mul_I]

@[simp, grind =]
theorem zeta_two : zeta 2 = -1 := by
  rw [zeta_def, Nat.cast_ofNat]
  have h : (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I := by ring
  rw [h, Complex.exp_pi_mul_I]

/-- For nonzero $d$, $\zeta_d = \exp(2\pi i / d)$ is a primitive $d$-th root of unity in
$\mathbb{C}$. -/
theorem isPrimitiveRoot_zeta {d : ℕ} [NeZero d] : IsPrimitiveRoot (zeta d) d :=
  Complex.isPrimitiveRoot_exp d (NeZero.ne d)

@[simp, grind =]
theorem zeta_pow_self {d : ℕ} [NeZero d] : zeta d ^ d = 1 :=
  isPrimitiveRoot_zeta.pow_eq_one

@[simp, grind =]
theorem norm_zeta {d : ℕ} [NeZero d] : ‖zeta d‖ = 1 :=
  isPrimitiveRoot_zeta.norm'_eq_one (NeZero.ne d)

/-- Complex conjugation inverts $\zeta_d$ for nonzero $d$. -/
theorem star_zeta {d : ℕ} [NeZero d] : star (zeta d) = (zeta d)⁻¹ :=
  (RCLike.inv_eq_conj norm_zeta).symm

/-- Complex conjugation inverts powers of $\zeta_d$ for nonzero $d$. -/
theorem star_zeta_pow {d : ℕ} [NeZero d] (k : ℕ) : star (zeta d ^ k) = (zeta d ^ k)⁻¹ := by
  rw [star_pow, star_zeta, inv_pow]

/-- On $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$), `ZMod.stdAddChar` evaluates a natural number cast
$k$ to $\zeta_N^k$. -/
theorem stdAddChar_natCast_eq_zeta_pow {N : ℕ} [NeZero N] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod N) = zeta N ^ k := by
  have hk : (k : ZMod N) = ((k : ℤ) : ZMod N) := by simp
  rw [hk, ZMod.stdAddChar_coe, zeta_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- On $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$), `ZMod.stdAddChar x` equals $\zeta_N^{\mathrm{val}(x)}$.
-/
theorem stdAddChar_eq_zeta_pow {N : ℕ} [NeZero N] (x : ZMod N) :
    ZMod.stdAddChar x = zeta N ^ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact stdAddChar_natCast_eq_zeta_pow x.val

/-- Complex conjugation of `ZMod.stdAddChar x` equals `ZMod.stdAddChar (-x)`. -/
theorem star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
  (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm

/-- Row-inner-product phase cancellation identity for `ZMod.stdAddChar`. -/
theorem stdAddChar_mul_star_stdAddChar {N : ℕ} [NeZero N] (x y u : ZMod N) :
    ZMod.stdAddChar (x * u) * star (ZMod.stdAddChar (y * u)) =
      ZMod.stdAddChar ((x - y) * u) := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← neg_mul, ← add_mul, ← sub_eq_add_neg]

/-- Column-inner-product phase cancellation identity for `ZMod.stdAddChar`. -/
theorem star_stdAddChar_mul_stdAddChar {N : ℕ} [NeZero N] (a u v : ZMod N) :
    star (ZMod.stdAddChar (a * u)) * ZMod.stdAddChar (a * v) =
      ZMod.stdAddChar (a * (v - u)) := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add, add_comm, ← sub_eq_add_neg]

/-- On $\mathbb{Z}/2\mathbb{Z}$, `ZMod.stdAddChar j` equals $(-1)^{\mathrm{val}(j)}$. -/
theorem stdAddChar_zmod_two (j : ZMod 2) : ZMod.stdAddChar j = (-1 : ℂ) ^ j.val := by
  rw [stdAddChar_eq_zeta_pow, zeta_two]

/-- The $n$-th cyclotomic field $\mathbb{Q}(\zeta_n)$ realized as an intermediate field of
$\mathbb{C}/\mathbb{Q}$. -/
noncomputable def cyclotomicRatField (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({zeta n} : Set ℂ)

theorem cyclotomicRatField_def (n : ℕ) :
    cyclotomicRatField n = IntermediateField.adjoin ℚ ({zeta n} : Set ℂ) :=
  rfl

@[simp]
theorem zeta_mem_cyclotomicRatField (n : ℕ) : zeta n ∈ cyclotomicRatField n :=
  IntermediateField.mem_adjoin_simple_self ℚ (zeta n)

/-- The $n$-th cyclotomic integer ring $\mathbb{Z}[\zeta_n]$ realized as a $\mathbb{Z}$-subalgebra
of $\mathbb{C}$. -/
noncomputable def cyclotomicIntRing (n : ℕ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ ({zeta n} : Set ℂ)

theorem cyclotomicIntRing_def (n : ℕ) :
    cyclotomicIntRing n = Algebra.adjoin ℤ ({zeta n} : Set ℂ) :=
  rfl

@[simp]
theorem zeta_mem_cyclotomicIntRing (n : ℕ) : zeta n ∈ cyclotomicIntRing n :=
  Algebra.self_mem_adjoin_singleton ℤ (zeta n)

/-- Every natural power of $\zeta_n$ belongs to $\mathbb{Z}[\zeta_n]$. -/
theorem zeta_pow_mem_cyclotomicIntRing {n : ℕ} (k : ℕ) : zeta n ^ k ∈ cyclotomicIntRing n :=
  pow_mem (zeta_mem_cyclotomicIntRing n) k

/-- Every element of the cyclotomic integer ring $\mathbb{Z}[\zeta_n]$ belongs to the cyclotomic
field $\mathbb{Q}(\zeta_n)$. -/
theorem cyclotomicIntRing_subset_cyclotomicRatField {n : ℕ} {z : ℂ}
    (hz : z ∈ cyclotomicIntRing n) : z ∈ cyclotomicRatField n := by
  rw [cyclotomicIntRing_def] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact zeta_mem_cyclotomicRatField n
  | algebraMap r =>
    simp
  | add x y _ _ hx hy =>
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    exact mul_mem hx hy

/-- For nonzero $n$, the cyclotomic integer ring $\mathbb{Z}[\zeta_n]$ is closed under complex
conjugation. -/
theorem star_mem_cyclotomicIntRing {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ cyclotomicIntRing n) : star z ∈ cyclotomicIntRing n := by
  rw [cyclotomicIntRing_def] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx, star_zeta]
    have hmul : zeta n * zeta n ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)),
        zeta_pow_self]
    rw [inv_eq_of_mul_eq_one_right hmul]
    exact zeta_pow_mem_cyclotomicIntRing (n - 1)
  | algebraMap r =>
    simp
  | add x y _ _ hx hy =>
    rw [star_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [star_mul]
    exact mul_mem hy hx

/-- Every complex additive character of a finite abelian group $H$ satisfies
$\overline{\chi(x)} = \chi(-x)$. -/
theorem star_addChar_apply {H : Type*} [AddCommGroup H] [Finite H] (χ : AddChar H ℂ) (x : H) :
    star (χ x) = χ (-x) := by
  classical
  let := Fintype.ofFinite H
  have hpow : χ x ^ Fintype.card H = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖χ x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  rw [AddChar.map_neg_eq_inv, RCLike.inv_eq_conj hnorm, RCLike.star_def]

/-- Every complex additive character of a finite abelian group $H$ of exponent $e$ takes values in
$\mathbb{Z}[\zeta_e]$. -/
theorem addChar_apply_mem_cyclotomicIntRing {H : Type*} [AddCommGroup H] [Finite H]
    (χ : AddChar H ℂ) (x : H) :
    χ x ∈ cyclotomicIntRing (AddMonoid.exponent H) := by
  classical
  let := Fintype.ofFinite H
  let e := AddMonoid.exponent H
  have he_pos : 0 < e :=
    AddMonoid.exponent_pos_of_exists (Fintype.card H) Fintype.card_pos fun g ↦ card_nsmul_eq_zero
  have : NeZero e := ⟨he_pos.ne'⟩
  have hpow : χ x ^ e = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, AddMonoid.exponent_nsmul_eq_zero, AddChar.map_zero_eq_one]
  obtain ⟨k, _, hk⟩ := (isPrimitiveRoot_zeta (d := e)).eq_pow_of_pow_eq_one hpow
  rw [← hk]
  exact zeta_pow_mem_cyclotomicIntRing k

/-- On $\mathbb{Z}/n\mathbb{Z}$ ($n \ne 0$), `ZMod.stdAddChar` takes values in
$\mathbb{Z}[\zeta_n]$. -/
theorem stdAddChar_mem_cyclotomicIntRing {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar x ∈ cyclotomicIntRing n := by
  rw [stdAddChar_eq_zeta_pow]
  exact zeta_pow_mem_cyclotomicIntRing x.val

end Cyclotomic

/-! ### 2. Square complex matrix orthogonality and row/column collision exclusion -/

section MatrixOrthogonality

/-- For complex matrices over finite index types of equal cardinality and nonzero scalar $c$,
row orthogonality $F F^* = c I$ and column orthogonality $F^* F = c I$ are equivalent. -/
theorem mul_conjTranspose_eq_smul_one_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (hcard : Fintype.card ι = Fintype.card κ)
    {F : Matrix ι κ ℂ} {c : ℂ} (hc : c ≠ 0) :
    F * Fᴴ = c • 1 ↔ Fᴴ * F = c • 1 := by
  have h1 : F * Fᴴ = c • 1 ↔ F * (c⁻¹ • Fᴴ) = 1 := by
    rw [Matrix.mul_smul]
    exact ⟨fun h ↦ by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul],
      fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hc] using congrArg (c • ·) h⟩
  have h2 : Fᴴ * F = c • 1 ↔ (c⁻¹ • Fᴴ) * F = 1 := by
    rw [Matrix.smul_mul]
    exact ⟨fun h ↦ by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul],
      fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hc] using congrArg (c • ·) h⟩
  rw [h1, h2]
  exact Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)

/-- If $W W^* = c I$ with $c \ne 0$, then no two distinct rows of $W$ can be identical. -/
theorem eq_of_row_eq_of_mul_conjTranspose_eq_smul_one {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    {W : Matrix ι κ ℂ} {c : ℂ} (hc : c ≠ 0) (hWW : W * Wᴴ = c • 1) {i₁ i₂ : ι}
    (hrow : ∀ j : κ, W i₁ j = W i₂ j) : i₁ = i₂ := by
  by_contra hne
  have hdiag : (W * Wᴴ) i₁ i₁ = c := by
    simpa using congrFun (congrFun hWW i₁) i₁
  have hoff : (W * Wᴴ) i₁ i₂ = 0 := by
    simpa [Matrix.one_apply_ne hne] using congrFun (congrFun hWW i₁) i₂
  have heq : (W * Wᴴ) i₁ i₁ = (W * Wᴴ) i₁ i₂ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
  exact hc (hdiag.symm.trans (heq.trans hoff))

/-- If $W^* W = c I$ with $c \ne 0$, then no two distinct columns of $W$ can be identical. -/
theorem eq_of_col_eq_of_conjTranspose_mul_eq_smul_one {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {W : Matrix ι κ ℂ} {c : ℂ} (hc : c ≠ 0) (hWW : Wᴴ * W = c • 1) {j₁ j₂ : κ}
    (hcol : ∀ i : ι, W i j₁ = W i j₂) : j₁ = j₂ := by
  refine eq_of_row_eq_of_mul_conjTranspose_eq_smul_one (W := Wᴴ) hc ?_ fun i ↦ ?_
  · rwa [Matrix.conjTranspose_conjTranspose]
  · simp [hcol i]

/-- Equivalence between a finite set $S$ and its image under an injective map $f$. -/
private noncomputable def finsetImageEquiv {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset α) : S ≃ S.image f :=
  Equiv.ofBijective (fun x ↦ ⟨f x.1, Finset.mem_image_of_mem f x.2⟩)
    ⟨fun x y h ↦ Subtype.ext (hf (Subtype.ext_iff.mp h)),
      fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩⟩

@[simp]
private lemma finsetImageEquiv_coe {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset α) (x : S) :
    (finsetImageEquiv hf S x).1 = f x.1 :=
  rfl

private noncomputable def finsetImageFstEquiv {α β : Type*} [DecidableEq α]
    (S : Finset (α × β)) (hinj : Set.InjOn Prod.fst (S : Set (α × β))) :
    S ≃ S.image Prod.fst :=
  Equiv.ofBijective (fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem Prod.fst x.2⟩)
    ⟨fun x₁ x₂ h ↦ Subtype.ext (hinj x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
      fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩⟩

private lemma submatrix_mul_conjTranspose_eq_smul_one_iff {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) {M₁ : Matrix ι₁ κ₁ ℂ} {M₂ : Matrix ι₂ κ₂ ℂ}
    (hM : ∀ i j, M₁ i j = M₂ (e₁ i) (e₂ j)) (c : ℂ) :
    M₁ * M₁ᴴ = c • 1 ↔ M₂ * M₂ᴴ = c • 1 := by
  have hsub : M₁ = M₂.submatrix e₁ e₂ := Matrix.ext hM
  have hmul : M₁ * M₁ᴴ = (M₂ * M₂ᴴ).submatrix e₁ e₁ := by
    rw [hsub, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [hmul]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, Matrix.submatrix_smul]
    simp [Matrix.submatrix_one_equiv]⟩
  have h' := congrArg (fun X : Matrix ι₁ ι₁ ℂ ↦ X.submatrix e₁.symm e₁.symm) h
  simpa [Matrix.submatrix_smul, Matrix.submatrix_one_equiv] using h'

private lemma spectralPair_iff_of_equiv {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq κ₁] [DecidableEq ι₂] [DecidableEq κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) {M₁ : Matrix ι₁ κ₁ ℂ} {M₂ : Matrix ι₂ κ₂ ℂ}
    (hM : ∀ i j, M₁ i j = M₂ (e₁ i) (e₂ j)) :
    (Nonempty ι₁ ∧ Fintype.card ι₁ = Fintype.card κ₁ ∧
        M₁ * M₁ᴴ = (Fintype.card ι₁ : ℂ) • 1 ∧ M₁ᴴ * M₁ = (Fintype.card κ₁ : ℂ) • 1) ↔
      (Nonempty ι₂ ∧ Fintype.card ι₂ = Fintype.card κ₂ ∧
        M₂ * M₂ᴴ = (Fintype.card ι₂ : ℂ) • 1 ∧ M₂ᴴ * M₂ = (Fintype.card κ₂ : ℂ) • 1) := by
  have hcard₁ : Fintype.card ι₁ = Fintype.card ι₂ := Fintype.card_congr e₁
  have hcard₂ : Fintype.card κ₁ = Fintype.card κ₂ := Fintype.card_congr e₂
  have hM' : ∀ j i, M₁ᴴ j i = M₂ᴴ (e₂ j) (e₁ i) := fun j i ↦ by
    simp [Matrix.conjTranspose_apply, hM i j]
  have h1 : M₁ * M₁ᴴ = (Fintype.card ι₁ : ℂ) • 1 ↔ M₂ * M₂ᴴ = (Fintype.card ι₂ : ℂ) • 1 := by
    rw [hcard₁]
    exact submatrix_mul_conjTranspose_eq_smul_one_iff e₁ e₂ hM (Fintype.card ι₂ : ℂ)
  have h2 : M₁ᴴ * M₁ = (Fintype.card κ₁ : ℂ) • 1 ↔ M₂ᴴ * M₂ = (Fintype.card κ₂ : ℂ) • 1 := by
    rw [hcard₂]
    have hs := submatrix_mul_conjTranspose_eq_smul_one_iff e₂ e₁ hM' (Fintype.card κ₂ : ℂ)
    simpa [Matrix.conjTranspose_conjTranspose] using hs
  rw [e₁.nonempty_congr, h1, h2, hcard₁, hcard₂]

private lemma spectralPair_iff_mul_conjTranspose {α β : Type*} (A : Finset α) (Λ : Finset β)
    [DecidableEq α] [DecidableEq β] (F : Matrix A Λ ℂ) :
    (A.Nonempty ∧ A.card = Λ.card ∧
        F * Fᴴ = (A.card : ℂ) • 1 ∧ Fᴴ * F = (Λ.card : ℂ) • 1) ↔
      (A.Nonempty ∧ A.card = Λ.card ∧ F * Fᴴ = (A.card : ℂ) • 1) := by
  refine ⟨fun ⟨hA, hcard, hFF, _⟩ ↦ ⟨hA, hcard, hFF⟩, fun ⟨hA, hcard, hFF⟩ ↦ ⟨hA, hcard, hFF, ?_⟩⟩
  have hc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hcard' : Fintype.card A = Fintype.card Λ := by simpa using hcard
  rw [← hcard]
  exact (mul_conjTranspose_eq_smul_one_iff hcard' hc).mp hFF

private lemma spectralPair_iff_conjTranspose_mul {α β : Type*} (A : Finset α) (Λ : Finset β)
    [DecidableEq α] [DecidableEq β] (F : Matrix A Λ ℂ) :
    (A.Nonempty ∧ A.card = Λ.card ∧
        F * Fᴴ = (A.card : ℂ) • 1 ∧ Fᴴ * F = (Λ.card : ℂ) • 1) ↔
      (A.Nonempty ∧ A.card = Λ.card ∧ Fᴴ * F = (Λ.card : ℂ) • 1) := by
  refine ⟨fun ⟨hA, hcard, _, hFF⟩ ↦ ⟨hA, hcard, hFF⟩, fun ⟨hA, hcard, hFF⟩ ↦ ⟨hA, hcard, ?_, hFF⟩⟩
  have hc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hcard' : Fintype.card A = Fintype.card Λ := by simpa using hcard
  rw [← hcard] at hFF
  exact (mul_conjTranspose_eq_smul_one_iff hcard' hc).mpr hFF

end MatrixOrthogonality

/-! ### 3. General finite abelian and cyclic spectral pairs, spectra, and tilings -/

section AbelianAndCyclicSpectral

/-- The character evaluation matrix $(\chi(a))_{a \in A, \chi \in \Lambda}$ for finite subsets
$A \subseteq G$ and $\Lambda \subseteq \widehat{G}$ of an additive commutative group $G$. -/
def abelianCharMatrix {G : Type*} [AddCommGroup G] (A : Finset G)
    (Λ : Finset (AddChar G ℂ)) : Matrix A Λ ℂ :=
  fun a χ ↦ χ.1 a.1

theorem abelianCharMatrix_def {G : Type*} [AddCommGroup G] (A : Finset G)
    (Λ : Finset (AddChar G ℂ)) :
    abelianCharMatrix A Λ = fun a χ ↦ χ.1 a.1 :=
  rfl

@[simp, grind =]
theorem abelianCharMatrix_apply {G : Type*} [AddCommGroup G] (A : Finset G)
    (Λ : Finset (AddChar G ℂ)) (a : A) (χ : Λ) :
    abelianCharMatrix A Λ a χ = χ.1 a.1 :=
  rfl

/-- Two finite subsets $A \subseteq G$ and $\Lambda \subseteq \widehat{G}$ form a spectral pair in
an additive commutative group $G$ if $A$ is nonempty, $|A| = |\Lambda|$, and the character matrix
$F = \mathrm{abelianCharMatrix}(A, \Lambda)$ satisfies $F F^* = |A| I$ and $F^* F = |\Lambda| I$.
-/
def IsAbelianSpectralPair {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (Λ : Finset (AddChar G ℂ)) : Prop :=
  A.Nonempty ∧ A.card = Λ.card ∧
    abelianCharMatrix A Λ * (abelianCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
    (abelianCharMatrix A Λ)ᴴ * abelianCharMatrix A Λ = (Λ.card : ℂ) • 1

theorem isAbelianSpectralPair_def {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (Λ : Finset (AddChar G ℂ)) :
    IsAbelianSpectralPair A Λ =
      (A.Nonempty ∧ A.card = Λ.card ∧
        abelianCharMatrix A Λ * (abelianCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
        (abelianCharMatrix A Λ)ᴴ * abelianCharMatrix A Λ = (Λ.card : ℂ) • 1) :=
  rfl

/-- Row-orthogonality characterization of `IsAbelianSpectralPair`. -/
theorem isAbelianSpectralPair_iff_mul_conjTranspose {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {Λ : Finset (AddChar G ℂ)} :
    IsAbelianSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        abelianCharMatrix A Λ * (abelianCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 :=
  spectralPair_iff_mul_conjTranspose A Λ (abelianCharMatrix A Λ)

/-- Column-orthogonality characterization of `IsAbelianSpectralPair`. -/
theorem isAbelianSpectralPair_iff_conjTranspose_mul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {Λ : Finset (AddChar G ℂ)} :
    IsAbelianSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        (abelianCharMatrix A Λ)ᴴ * abelianCharMatrix A Λ = (Λ.card : ℂ) • 1 :=
  spectralPair_iff_conjTranspose_mul A Λ (abelianCharMatrix A Λ)

/-- Restriction of an additive character $\chi \in \widehat{G}$ to a finite subset $A \subseteq G$,
viewed as a vector in $\ell^2(A) = \mathrm{EuclideanSpace}\ \mathbb{C}\ A$. -/
noncomputable def abelianCharRestrictL2 {G : Type*} [AddCommGroup G] (A : Finset G)
    (χ : AddChar G ℂ) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun a : A ↦ χ a.1)

theorem abelianCharRestrictL2_def {G : Type*} [AddCommGroup G] (A : Finset G)
    (χ : AddChar G ℂ) :
    abelianCharRestrictL2 A χ = WithLp.toLp 2 (fun a : A ↦ χ a.1) :=
  rfl

@[simp, grind =]
theorem abelianCharRestrictL2_apply {G : Type*} [AddCommGroup G] (A : Finset G)
    (χ : AddChar G ℂ) (a : A) :
    abelianCharRestrictL2 A χ a = χ a.1 :=
  rfl

/-- The $(\chi_1, \chi_2)$ entry of $F^* F$ equals the $\ell^2(A)$ inner product of the restricted
characters $\chi_1|_A$ and $\chi_2|_A$. -/
theorem conjTranspose_mul_abelianCharMatrix_apply_eq_inner {G : Type*} [AddCommGroup G]
    (A : Finset G) (Λ : Finset (AddChar G ℂ)) (χ₁ χ₂ : Λ) :
    ((abelianCharMatrix A Λ)ᴴ * abelianCharMatrix A Λ) χ₁ χ₂ =
      inner ℂ (abelianCharRestrictL2 A χ₁.1) (abelianCharRestrictL2 A χ₂.1) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, abelianCharMatrix_apply,
    PiLp.inner_apply, abelianCharRestrictL2_apply, RCLike.inner_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- In a finite abelian group $G$, $(A, \Lambda)$ is a spectral pair if and only if $A$ is nonempty
and the restricted characters $\{\chi|_A : \chi \in \Lambda\}$ form a pairwise orthogonal
$\mathbb{C}$-basis of $\ell^2(A) = \mathrm{EuclideanSpace}\ \mathbb{C}\ A$. -/
theorem isAbelianSpectralPair_iff_orthogonalBasis_l2 {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {A : Finset G} {Λ : Finset (AddChar G ℂ)} :
    IsAbelianSpectralPair A Λ ↔
      A.Nonempty ∧ ∃ b : Module.Basis Λ ℂ (EuclideanSpace ℂ A),
        (∀ χ : Λ, b χ = abelianCharRestrictL2 A χ.1) ∧
          Pairwise (fun χ₁ χ₂ : Λ ↦ inner ℂ (b χ₁) (b χ₂) = 0) := by
  rw [isAbelianSpectralPair_iff_conjTranspose_mul]
  refine ⟨fun ⟨hA, hcard, hFF⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, b, hb, horth⟩ ↦ ⟨hA, ?_⟩⟩
  · let v : Λ → EuclideanSpace ℂ A := fun χ ↦ abelianCharRestrictL2 A χ.1
    have hinner : ∀ χ₁ χ₂ : Λ,
        inner ℂ (v χ₁) (v χ₂) = if χ₁ = χ₂ then (Λ.card : ℂ) else 0 := fun χ₁ χ₂ ↦ by
      rw [← conjTranspose_mul_abelianCharMatrix_apply_eq_inner, hFF, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hpair : Pairwise (fun χ₁ χ₂ : Λ ↦ inner ℂ (v χ₁) (v χ₂) = 0) := fun χ₁ χ₂ hne ↦ by
      change inner ℂ (v χ₁) (v χ₂) = 0
      rw [hinner, ite_eq_right_iff]
      exact fun heq ↦ absurd heq hne
    have hΛpos : 0 < Λ.card := hcard ▸ hA.card_pos
    have hv_ne : ∀ χ : Λ, v χ ≠ 0 := fun χ hzero ↦ by
      have hself := hinner χ χ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hzero, inner_zero_left] at hself
      exact Nat.cast_ne_zero.mpr hΛpos.ne' hself.symm
    have hli : LinearIndependent ℂ v :=
      linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hpair
    have hfinrank : Fintype.card Λ = Module.finrank ℂ (EuclideanSpace ℂ A) := by
      rw [finrank_euclideanSpace, Fintype.card_coe, Fintype.card_coe, hcard]
    have : Nonempty Λ := Finset.Nonempty.to_subtype (Finset.card_pos.mp hΛpos)
    let b : Module.Basis Λ ℂ (EuclideanSpace ℂ A) :=
      basisOfLinearIndependentOfCardEqFinrank hli hfinrank
    have hb : ∀ χ : Λ, b χ = v χ := fun χ ↦ by
      simp [b]
    refine ⟨b, hb, fun χ₁ χ₂ hne ↦ ?_⟩
    change inner ℂ (b χ₁) (b χ₂) = 0
    rw [hb χ₁, hb χ₂]
    exact hpair hne
  · have hcard : A.card = Λ.card := by
      have hfin := Module.finrank_eq_card_basis b
      rwa [finrank_euclideanSpace, Fintype.card_coe, Fintype.card_coe] at hfin
    refine ⟨hcard, Matrix.ext fun χ₁ χ₂ ↦ ?_⟩
    rw [conjTranspose_mul_abelianCharMatrix_apply_eq_inner, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with heq
    · subst heq
      rw [PiLp.inner_apply]
      simp only [abelianCharRestrictL2_apply, RCLike.inner_apply, ← RCLike.star_def,
        star_addChar_apply, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one, hcard]
    · rw [← hb χ₁, ← hb χ₂]
      exact horth heq

/-- A finite subset $A \subseteq G$ of an additive commutative group is spectral if $(A, \Lambda)$
is a spectral pair for some finite character set $\Lambda \subseteq \widehat{G}$. -/
def IsAbelianSpectral {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ Λ : Finset (AddChar G ℂ), IsAbelianSpectralPair A Λ

theorem isAbelianSpectral_def {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    IsAbelianSpectral A = (∃ Λ : Finset (AddChar G ℂ), IsAbelianSpectralPair A Λ) :=
  rfl

@[grind =]
theorem isAbelianSpectral_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} :
    IsAbelianSpectral A ↔ ∃ Λ : Finset (AddChar G ℂ), IsAbelianSpectralPair A Λ :=
  Iff.rfl

/-- In a finite abelian group $G$, $A$ is spectral if and only if $A$ is nonempty and some set of
characters of $G$ restricts to a pairwise orthogonal basis of $\ell^2(A)$. -/
theorem isAbelianSpectral_iff_exists_orthogonalBasis_l2 {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {A : Finset G} :
    IsAbelianSpectral A ↔
      ∃ Λ : Finset (AddChar G ℂ), A.Nonempty ∧
        ∃ b : Module.Basis Λ ℂ (EuclideanSpace ℂ A),
          (∀ χ : Λ, b χ = abelianCharRestrictL2 A χ.1) ∧
            Pairwise (fun χ₁ χ₂ : Λ ↦ inner ℂ (b χ₁) (b χ₂) = 0) :=
  exists_congr fun _ ↦ isAbelianSpectralPair_iff_orthogonalBasis_l2

/-- Two finite subsets $A, B \subseteq G$ of an additive commutative group form a translational
tiling $A \oplus B = G$ if addition $A \times B \to G$ is bijective, modeled via
`AddSubgroup.IsComplement`. -/
def IsGroupTiling {G : Type*} [AddCommGroup G] (A B : Finset G) : Prop :=
  AddSubgroup.IsComplement (A : Set G) (B : Set G)

theorem isGroupTiling_def {G : Type*} [AddCommGroup G] (A B : Finset G) :
    IsGroupTiling A B = AddSubgroup.IsComplement (A : Set G) (B : Set G) :=
  rfl

@[grind =]
theorem isGroupTiling_iff {G : Type*} [AddCommGroup G] {A B : Finset G} :
    IsGroupTiling A B ↔ AddSubgroup.IsComplement (A : Set G) (B : Set G) :=
  Iff.rfl

/-- `IsGroupTiling A B` holds if and only if the addition map $A \times B \to G$ is bijective. -/
theorem isGroupTiling_iff_bijective {G : Type*} [AddCommGroup G] {A B : Finset G} :
    IsGroupTiling A B ↔ Function.Bijective (fun p : A × B ↦ p.1.1 + p.2.1) :=
  Iff.rfl

/-- A finite subset $A \subseteq G$ tiles an additive commutative group $G$ if $A \oplus B = G$
for some finite subset $B \subseteq G$. -/
def TilesGroup {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∃ B : Finset G, IsGroupTiling A B

theorem tilesGroup_def {G : Type*} [AddCommGroup G] (A : Finset G) :
    TilesGroup A = (∃ B : Finset G, IsGroupTiling A B) :=
  rfl

@[grind =]
theorem tilesGroup_iff {G : Type*} [AddCommGroup G] {A : Finset G} :
    TilesGroup A ↔ ∃ B : Finset G, IsGroupTiling A B :=
  Iff.rfl

/-- The cyclic character matrix
$F = (\mathrm{stdAddChar}(a \lambda))_{a \in A, \lambda \in \Lambda}$ on $\mathbb{Z}/N\mathbb{Z}$
($N \ne 0$). -/
noncomputable def cyclicCharMatrix {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N)) : Matrix A Λ ℂ :=
  fun a l ↦ ZMod.stdAddChar (a.1 * l.1)

theorem cyclicCharMatrix_def {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N)) :
    cyclicCharMatrix A Λ = fun a l ↦ ZMod.stdAddChar (a.1 * l.1) :=
  rfl

@[simp, grind =]
theorem cyclicCharMatrix_apply {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N)) (a : A) (l : Λ) :
    cyclicCharMatrix A Λ a l = ZMod.stdAddChar (a.1 * l.1) :=
  rfl

/-- Explicit exponential formula $\exp(2\pi i a \lambda / N)$ for entries of `cyclicCharMatrix`. -/
theorem cyclicCharMatrix_apply_exp {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N)) (a : A) (l : Λ) :
    cyclicCharMatrix A Λ a l =
      Complex.exp (2 * Real.pi * Complex.I * (a.1.val : ℂ) * (l.1.val : ℂ) / N) := by
  rw [cyclicCharMatrix_apply]
  have hcast : a.1 * l.1 = (((a.1.val * l.1.val : ℕ) : ℤ) : ZMod N) := by
    simp
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Entrywise formula for $F F^*$ of `cyclicCharMatrix A Λ`. -/
theorem cyclicCharMatrix_mul_conjTranspose_apply {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N))
    (a₁ a₂ : A) :
    (cyclicCharMatrix A Λ * (cyclicCharMatrix A Λ)ᴴ) a₁ a₂ =
      ∑ l : Λ, ZMod.stdAddChar ((a₁.1 - a₂.1) * l.1) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicCharMatrix_apply,
    stdAddChar_mul_star_stdAddChar]

/-- Entrywise formula for $F^* F$ of `cyclicCharMatrix A Λ`. -/
theorem conjTranspose_mul_cyclicCharMatrix_apply {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N))
    (l₁ l₂ : Λ) :
    ((cyclicCharMatrix A Λ)ᴴ * cyclicCharMatrix A Λ) l₁ l₂ =
      ∑ a : A, ZMod.stdAddChar (a.1 * (l₂.1 - l₁.1)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicCharMatrix_apply,
    star_stdAddChar_mul_stdAddChar]

/-- Two finite subsets $A, \Lambda \subseteq \mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) form a cyclic
spectral pair if $A$ is nonempty, $|A| = |\Lambda|$, and the cyclic character matrix $F$ satisfies
$F F^* = |A| I$ and $F^* F = |\Lambda| I$. -/
def IsCyclicSpectralPair {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = Λ.card ∧
    cyclicCharMatrix A Λ * (cyclicCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
    (cyclicCharMatrix A Λ)ᴴ * cyclicCharMatrix A Λ = (Λ.card : ℂ) • 1

theorem isCyclicSpectralPair_def {N : ℕ} [NeZero N] (A Λ : Finset (ZMod N)) :
    IsCyclicSpectralPair A Λ =
      (A.Nonempty ∧ A.card = Λ.card ∧
        cyclicCharMatrix A Λ * (cyclicCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
        (cyclicCharMatrix A Λ)ᴴ * cyclicCharMatrix A Λ = (Λ.card : ℂ) • 1) :=
  rfl

/-- Row-orthogonality characterization of `IsCyclicSpectralPair`. -/
theorem isCyclicSpectralPair_iff_mul_conjTranspose {N : ℕ} [NeZero N] {A Λ : Finset (ZMod N)} :
    IsCyclicSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        cyclicCharMatrix A Λ * (cyclicCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 :=
  spectralPair_iff_mul_conjTranspose A Λ (cyclicCharMatrix A Λ)

/-- Column-orthogonality characterization of `IsCyclicSpectralPair`. -/
theorem isCyclicSpectralPair_iff_conjTranspose_mul {N : ℕ} [NeZero N] {A Λ : Finset (ZMod N)} :
    IsCyclicSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        (cyclicCharMatrix A Λ)ᴴ * cyclicCharMatrix A Λ = (Λ.card : ℂ) • 1 :=
  spectralPair_iff_conjTranspose_mul A Λ (cyclicCharMatrix A Λ)

/-- Symmetry of cyclic spectral pairs: if $(A, \Lambda)$ is a spectral pair in
$\mathbb{Z}/N\mathbb{Z}$, then $(\Lambda, A)$ is also a spectral pair. -/
theorem IsCyclicSpectralPair.symm {N : ℕ} [NeZero N] {A Λ : Finset (ZMod N)}
    (h : IsCyclicSpectralPair A Λ) : IsCyclicSpectralPair Λ A := by
  rcases h with ⟨hA, hcard, _, hcol⟩
  rw [isCyclicSpectralPair_iff_mul_conjTranspose]
  have hΛ : Λ.Nonempty := Finset.card_pos.mp (hcard ▸ hA.card_pos)
  have htr : cyclicCharMatrix Λ A = (cyclicCharMatrix A Λ)ᵀ :=
    Matrix.ext fun l a ↦ by simp [mul_comm]
  have hconj : (cyclicCharMatrix A Λ)ᵀᴴ = (cyclicCharMatrix A Λ)ᴴᵀ := by
    ext a l
    rfl
  have hmul : cyclicCharMatrix Λ A * (cyclicCharMatrix Λ A)ᴴ =
      ((cyclicCharMatrix A Λ)ᴴ * cyclicCharMatrix A Λ)ᵀ := by
    rw [htr, hconj, ← Matrix.transpose_mul]
  refine ⟨hΛ, hcard.symm, ?_⟩
  rw [hmul, hcol, Matrix.transpose_smul, Matrix.transpose_one]

/-- A finite subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) is spectral if $(A, \Lambda)$
is a cyclic spectral pair for some $\Lambda \subseteq \mathbb{Z}/N\mathbb{Z}$. -/
def IsCyclicSpectral {N : ℕ} [NeZero N] (A : Finset (ZMod N)) : Prop :=
  ∃ Λ : Finset (ZMod N), IsCyclicSpectralPair A Λ

theorem isCyclicSpectral_def {N : ℕ} [NeZero N] (A : Finset (ZMod N)) :
    IsCyclicSpectral A = (∃ Λ : Finset (ZMod N), IsCyclicSpectralPair A Λ) :=
  rfl

@[grind =]
theorem isCyclicSpectral_iff {N : ℕ} [NeZero N] {A : Finset (ZMod N)} :
    IsCyclicSpectral A ↔ ∃ Λ : Finset (ZMod N), IsCyclicSpectralPair A Λ :=
  Iff.rfl

/-- Pontryagin self-duality on $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$): the multiplicative shift map
$u \mapsto (x \mapsto \mathrm{stdAddChar}(u x))$ is a bijection from $\mathbb{Z}/N\mathbb{Z}$ onto
$\mathrm{AddChar}(\mathbb{Z}/N\mathbb{Z}, \mathbb{C})$. -/
theorem bijective_stdAddChar_mulShift {N : ℕ} [NeZero N] :
    Function.Bijective (ZMod.stdAddChar (N := N)).mulShift := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar N),
    AddChar.card_eq.symm⟩

/-- Under Pontryagin self-duality on $\mathbb{Z}/N\mathbb{Z}$, $(A, \Lambda)$ is a cyclic spectral
pair if and only if $(A, \mathrm{mulShift}(\Lambda))$ is an abelian spectral pair. -/
theorem isCyclicSpectralPair_iff_isAbelianSpectralPair_image {N : ℕ} [NeZero N]
    (A Λ : Finset (ZMod N)) :
    IsCyclicSpectralPair A Λ ↔
      IsAbelianSpectralPair A (Λ.image (ZMod.stdAddChar (N := N)).mulShift) := by
  have hinj : Function.Injective (ZMod.stdAddChar (N := N)).mulShift :=
    bijective_stdAddChar_mulShift.injective
  have hequiv := spectralPair_iff_of_equiv (Equiv.refl A) (finsetImageEquiv hinj Λ)
    (M₁ := cyclicCharMatrix A Λ)
    (M₂ := abelianCharMatrix A (Λ.image (ZMod.stdAddChar (N := N)).mulShift))
    fun a l ↦ by simp [mul_comm]
  simpa only [isCyclicSpectralPair_def, isAbelianSpectralPair_def, Finset.nonempty_coe_sort,
    Fintype.card_coe] using hequiv

/-- Equivalence of cyclic spectrality and general finite-abelian spectrality on
$\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$). -/
theorem isCyclicSpectral_iff_isAbelianSpectral {N : ℕ} [NeZero N] (A : Finset (ZMod N)) :
    IsCyclicSpectral A ↔ IsAbelianSpectral A := by
  let e : ZMod N ≃ AddChar (ZMod N) ℂ :=
    Equiv.ofBijective _ bijective_stdAddChar_mulShift
  refine ⟨fun ⟨Λ, hΛ⟩ ↦ ⟨Λ.image e,
      (isCyclicSpectralPair_iff_isAbelianSpectralPair_image A Λ).mp hΛ⟩,
    fun ⟨Λ', hΛ'⟩ ↦ ⟨Λ'.image e.symm, ?_⟩⟩
  rw [isCyclicSpectralPair_iff_isAbelianSpectralPair_image]
  have himg : (Λ'.image e.symm).image (ZMod.stdAddChar (N := N)).mulShift = Λ' := by
    ext χ
    simp only [Finset.mem_image]
    refine ⟨?_, fun hχ ↦ ⟨e.symm χ, ⟨χ, hχ, rfl⟩, e.apply_symm_apply χ⟩⟩
    rintro ⟨u, ⟨ψ, hψ, rfl⟩, hχ⟩
    have heq : (ZMod.stdAddChar (N := N)).mulShift (e.symm ψ) = e (e.symm ψ) := rfl
    rw [heq, e.apply_symm_apply] at hχ
    exact hχ ▸ hψ
  rwa [himg]

/-- Any singleton pair $(\{a\}, \{l\})$ in $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) is a cyclic
spectral pair. -/
theorem isCyclicSpectralPair_singleton {N : ℕ} [NeZero N] (a l : ZMod N) :
    IsCyclicSpectralPair {a} {l} := by
  rw [isCyclicSpectralPair_iff_mul_conjTranspose]
  refine ⟨Finset.singleton_nonempty a, by simp, Matrix.ext fun i j ↦ ?_⟩
  have hi : i = ⟨a, Finset.mem_singleton_self a⟩ := Subsingleton.elim _ _
  have hj : j = ⟨a, Finset.mem_singleton_self a⟩ := Subsingleton.elim _ _
  subst hi hj
  rw [cyclicCharMatrix_mul_conjTranspose_apply]
  simp

/-- The full group $(\mathbb{Z}/N\mathbb{Z}, \mathbb{Z}/N\mathbb{Z})$ ($N \ne 0$) forms an
$N$-point cyclic spectral pair. -/
theorem isCyclicSpectralPair_univ {N : ℕ} [NeZero N] :
    IsCyclicSpectralPair (Finset.univ : Finset (ZMod N)) (Finset.univ : Finset (ZMod N)) := by
  rw [isCyclicSpectralPair_iff_mul_conjTranspose]
  refine ⟨Finset.univ_nonempty, rfl, Matrix.ext fun a₁ a₂ ↦ ?_⟩
  rw [cyclicCharMatrix_mul_conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have hsum : (∑ l : (Finset.univ : Finset (ZMod N)), ZMod.stdAddChar ((a₁.1 - a₂.1) * l.1)) =
      ∑ l : ZMod N, (ZMod.stdAddChar.mulShift (a₁.1 - a₂.1)) l := by
    refine Finset.sum_bij (fun l _ ↦ l.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x _ ↦ ⟨⟨x, Finset.mem_univ x⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [hsum]
  split_ifs with heq
  · have hsub : a₁.1 - a₂.1 = 0 := sub_eq_zero.mpr (congrArg Subtype.val heq)
    simp [hsub]
  · have hne : a₁.1 - a₂.1 ≠ 0 := sub_ne_zero.mpr (Subtype.ext_iff.not.mp heq)
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hne)

/-- A finite subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ tiles $\mathbb{Z}/N\mathbb{Z}$ if
`ZMod.IsTiling A B` holds for some finite subset $B \subseteq \mathbb{Z}/N\mathbb{Z}$. -/
def TilesCyclic {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∃ B : Finset (ZMod N), ZMod.IsTiling A B

theorem tilesCyclic_def {N : ℕ} (A : Finset (ZMod N)) :
    TilesCyclic A = (∃ B : Finset (ZMod N), ZMod.IsTiling A B) :=
  rfl

@[simp, grind =]
theorem tilesCyclic_iff {N : ℕ} {A : Finset (ZMod N)} :
    TilesCyclic A ↔ ∃ B : Finset (ZMod N), ZMod.IsTiling A B :=
  Iff.rfl

/-- `TilesCyclic` agrees with `TilesGroup` on $\mathbb{Z}/N\mathbb{Z}$. -/
theorem tilesCyclic_iff_tilesGroup {N : ℕ} {A : Finset (ZMod N)} :
    TilesCyclic A ↔ TilesGroup A :=
  Iff.rfl

/-- The subgroup $m\mathbb{Z}_N = \{m x : x \in \mathbb{Z}/N\mathbb{Z}\}$ of multiples of $m$ in
$\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$). -/
def subgroupMultiples (N m : ℕ) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.image (fun x : ZMod N ↦ (m : ZMod N) * x)

theorem subgroupMultiples_def (N m : ℕ) [NeZero N] :
    subgroupMultiples N m = Finset.univ.image (fun x : ZMod N ↦ (m : ZMod N) * x) :=
  rfl

@[simp, grind =]
theorem mem_subgroupMultiples_iff {N m : ℕ} [NeZero N] {y : ZMod N} :
    y ∈ subgroupMultiples N m ↔ ∃ x : ZMod N, (m : ZMod N) * x = y := by
  simp [subgroupMultiples_def]

/-- `subgroupMultiples N m` always contains $0$ and is therefore nonempty. -/
theorem subgroupMultiples_nonempty (N m : ℕ) [NeZero N] :
    (subgroupMultiples N m).Nonempty :=
  ⟨0, mem_subgroupMultiples_iff.mpr ⟨0, mul_zero _⟩⟩

/-- The canonical cyclic spectrum $(N / m)\{0, 1, \dots, m - 1\} \subseteq \mathbb{Z}/N\mathbb{Z}$.
-/
def standardCyclicSpectrum (N m : ℕ) : Finset (ZMod N) :=
  (Finset.range m).image (fun j : ℕ ↦ (((N / m) * j : ℕ) : ZMod N))

theorem standardCyclicSpectrum_def (N m : ℕ) :
    standardCyclicSpectrum N m =
      (Finset.range m).image (fun j : ℕ ↦ (((N / m) * j : ℕ) : ZMod N)) :=
  rfl

@[simp, grind =]
theorem mem_standardCyclicSpectrum_iff {N m : ℕ} {y : ZMod N} :
    y ∈ standardCyclicSpectrum N m ↔ ∃ j < m, (((N / m) * j : ℕ) : ZMod N) = y := by
  simp [standardCyclicSpectrum_def]

/-- When $m \mid N$ and $N \ne 0$, `standardCyclicSpectrum N m` has cardinality $m$. -/
theorem card_standardCyclicSpectrum {N m : ℕ} [NeZero N] (hm : m ∣ N) :
    (standardCyclicSpectrum N m).card = m := by
  rw [standardCyclicSpectrum_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hNpos : 0 < N := NeZero.pos N
  have hq_mul : (N / m) * m = N := Nat.div_mul_cancel hm
  have hq_pos : 0 < N / m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hq_mul; exact hNpos.ne' hq_mul.symm
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this hj₂ hj₁ heq.symm (Nat.le_of_not_le hle)).symm
  have hdvd_sub : N ∣ (N / m) * (j₂ - j₁) := by
    have hcast : ((((N / m) * (j₂ - j₁) : ℕ)) : ZMod N) = 0 := by
      rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left _ hle), heq, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hdvd' : (N / m) * m ∣ (N / m) * (j₂ - j₁) := by
    rwa [hq_mul]
  rw [mul_dvd_mul_iff_left hq_pos.ne'] at hdvd'
  have hlt : j₂ - j₁ < m := Nat.lt_of_le_of_lt (Nat.sub_le j₂ j₁) hj₂
  have hsub_zero : j₂ - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
  omega

end AbelianAndCyclicSpectral

/-! ### 4. Product pairings and Chinese Remainder spatial/frequency equivalences -/

section ProductAndCRT

/-- Product additive character on $H \times \mathbb{Z}/P\mathbb{Z}$ ($P \ne 0$) associated to
$(\chi, j) \in \widehat{H} \times \mathbb{Z}/P\mathbb{Z}$, sending
$(x, i) \mapsto \chi(x) \, \mathrm{stdAddChar}(i j)$. -/
noncomputable def abelianProdAddChar {H : Type*} [AddCommGroup H] {P : ℕ} [NeZero P]
    (p : AddChar H ℂ × ZMod P) : AddChar (H × ZMod P) ℂ where
  toFun x := p.1 x.1 * ZMod.stdAddChar (x.2 * p.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul, add_mul]
    ring

@[simp, grind =]
theorem abelianProdAddChar_apply {H : Type*} [AddCommGroup H] {P : ℕ} [NeZero P]
    (p : AddChar H ℂ × ZMod P) (x : H × ZMod P) :
    abelianProdAddChar p x = p.1 x.1 * ZMod.stdAddChar (x.2 * p.2) :=
  rfl

/-- The product character parametrization
$\widehat{H} \times \mathbb{Z}/P\mathbb{Z} \to \widehat{H \times \mathbb{Z}/P\mathbb{Z}}$ is
injective. -/
theorem abelianProdAddChar_injective {H : Type*} [AddCommGroup H] {P : ℕ} [NeZero P] :
    Function.Injective (abelianProdAddChar (H := H) (P := P)) := by
  intro p q hpq
  refine Prod.ext (AddChar.ext _ _ fun x ↦ ?_) ?_
  · have h := DFunLike.congr_fun hpq (x, 0)
    simpa using h
  · apply bijective_stdAddChar_mulShift.injective
    ext i
    have h := DFunLike.congr_fun hpq (0, i)
    simpa [mul_comm] using h

/-- Character matrix on $H \times \mathbb{Z}/P\mathbb{Z}$ ($P \ne 0$) under the product pairing
$((x, i), (\chi, j)) \mapsto \chi(x) \, \mathrm{stdAddChar}(i j)$. -/
noncomputable def abelianProdCharMatrix {H : Type*} [AddCommGroup H] {P : ℕ} [NeZero P]
    (A : Finset (H × ZMod P)) (Λ : Finset (AddChar H ℂ × ZMod P)) : Matrix A Λ ℂ :=
  fun a l ↦ l.1.1 a.1.1 * ZMod.stdAddChar (a.1.2 * l.1.2)

theorem abelianProdCharMatrix_def {H : Type*} [AddCommGroup H] {P : ℕ} [NeZero P]
    (A : Finset (H × ZMod P)) (Λ : Finset (AddChar H ℂ × ZMod P)) :
    abelianProdCharMatrix A Λ = fun a l ↦ l.1.1 a.1.1 * ZMod.stdAddChar (a.1.2 * l.1.2) :=
  rfl

@[simp, grind =]
theorem abelianProdCharMatrix_apply {H : Type*} [AddCommGroup H] {P : ℕ} [NeZero P]
    (A : Finset (H × ZMod P)) (Λ : Finset (AddChar H ℂ × ZMod P)) (a : A) (l : Λ) :
    abelianProdCharMatrix A Λ a l = l.1.1 a.1.1 * ZMod.stdAddChar (a.1.2 * l.1.2) :=
  rfl

/-- Entrywise formula for $F F^*$ of `abelianProdCharMatrix A Λ` when $H$ is finite. -/
theorem abelianProdCharMatrix_mul_conjTranspose_apply {H : Type*} [AddCommGroup H] [Finite H]
    {P : ℕ} [NeZero P] (A : Finset (H × ZMod P)) (Λ : Finset (AddChar H ℂ × ZMod P))
    (a₁ a₂ : A) :
    (abelianProdCharMatrix A Λ * (abelianProdCharMatrix A Λ)ᴴ) a₁ a₂ =
      ∑ l : Λ, l.1.1 (a₁.1.1 - a₂.1.1) * ZMod.stdAddChar ((a₁.1.2 - a₂.1.2) * l.1.2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, abelianProdCharMatrix_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_mul', mul_mul_mul_comm, star_addChar_apply, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    stdAddChar_mul_star_stdAddChar]

/-- Spectral-pair predicate on $H \times \mathbb{Z}/P\mathbb{Z}$ ($P \ne 0$) with frequency labels
in $\widehat{H} \times \mathbb{Z}/P\mathbb{Z}$ under the product pairing. -/
def IsAbelianProdSpectralPair {H : Type*} [AddCommGroup H] [DecidableEq H] {P : ℕ} [NeZero P]
    (A : Finset (H × ZMod P)) (Λ : Finset (AddChar H ℂ × ZMod P)) : Prop :=
  A.Nonempty ∧ A.card = Λ.card ∧
    abelianProdCharMatrix A Λ * (abelianProdCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
    (abelianProdCharMatrix A Λ)ᴴ * abelianProdCharMatrix A Λ = (Λ.card : ℂ) • 1

theorem isAbelianProdSpectralPair_def {H : Type*} [AddCommGroup H] [DecidableEq H]
    {P : ℕ} [NeZero P] (A : Finset (H × ZMod P)) (Λ : Finset (AddChar H ℂ × ZMod P)) :
    IsAbelianProdSpectralPair A Λ =
      (A.Nonempty ∧ A.card = Λ.card ∧
        abelianProdCharMatrix A Λ * (abelianProdCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
        (abelianProdCharMatrix A Λ)ᴴ * abelianProdCharMatrix A Λ = (Λ.card : ℂ) • 1) :=
  rfl

/-- Row-orthogonality characterization of `IsAbelianProdSpectralPair`. -/
theorem isAbelianProdSpectralPair_iff_mul_conjTranspose {H : Type*} [AddCommGroup H] [DecidableEq H]
    {P : ℕ} [NeZero P] {A : Finset (H × ZMod P)} {Λ : Finset (AddChar H ℂ × ZMod P)} :
    IsAbelianProdSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        abelianProdCharMatrix A Λ * (abelianProdCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 :=
  spectralPair_iff_mul_conjTranspose A Λ (abelianProdCharMatrix A Λ)

/-- Column-orthogonality characterization of `IsAbelianProdSpectralPair`. -/
theorem isAbelianProdSpectralPair_iff_conjTranspose_mul {H : Type*} [AddCommGroup H] [DecidableEq H]
    {P : ℕ} [NeZero P] {A : Finset (H × ZMod P)} {Λ : Finset (AddChar H ℂ × ZMod P)} :
    IsAbelianProdSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        (abelianProdCharMatrix A Λ)ᴴ * abelianProdCharMatrix A Λ = (Λ.card : ℂ) • 1 :=
  spectralPair_iff_conjTranspose_mul A Λ (abelianProdCharMatrix A Λ)

/-- `IsAbelianProdSpectralPair A Λ` holds if and only if $(A, \mathrm{abelianProdAddChar}(\Lambda))$
is an abelian spectral pair in $H \times \mathbb{Z}/P\mathbb{Z}$. -/
theorem isAbelianProdSpectralPair_iff_isAbelianSpectralPair_image {H : Type*} [AddCommGroup H]
    [DecidableEq H] {P : ℕ} [NeZero P] (A : Finset (H × ZMod P))
    (Λ : Finset (AddChar H ℂ × ZMod P)) :
    IsAbelianProdSpectralPair A Λ ↔ IsAbelianSpectralPair A (Λ.image abelianProdAddChar) := by
  have hequiv := spectralPair_iff_of_equiv (Equiv.refl A)
    (finsetImageEquiv abelianProdAddChar_injective Λ)
    (M₁ := abelianProdCharMatrix A Λ)
    (M₂ := abelianCharMatrix A (Λ.image abelianProdAddChar))
    fun a l ↦ by simp
  simpa only [isAbelianProdSpectralPair_def, isAbelianSpectralPair_def, Finset.nonempty_coe_sort,
    Fintype.card_coe] using hequiv

/-- Product character matrix on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$
($n \ne 0$, $P \ne 0$) with entries $\mathrm{stdAddChar}(x u) \, \mathrm{stdAddChar}(i j)$. -/
noncomputable def prodCharMatrix {n P : ℕ} [NeZero n] [NeZero P]
    (A Λ : Finset (ZMod n × ZMod P)) : Matrix A Λ ℂ :=
  fun a l ↦ ZMod.stdAddChar (a.1.1 * l.1.1) * ZMod.stdAddChar (a.1.2 * l.1.2)

theorem prodCharMatrix_def {n P : ℕ} [NeZero n] [NeZero P] (A Λ : Finset (ZMod n × ZMod P)) :
    prodCharMatrix A Λ =
      fun a l ↦ ZMod.stdAddChar (a.1.1 * l.1.1) * ZMod.stdAddChar (a.1.2 * l.1.2) :=
  rfl

@[simp, grind =]
theorem prodCharMatrix_apply {n P : ℕ} [NeZero n] [NeZero P] (A Λ : Finset (ZMod n × ZMod P))
    (a : A) (l : Λ) :
    prodCharMatrix A Λ a l = ZMod.stdAddChar (a.1.1 * l.1.1) * ZMod.stdAddChar (a.1.2 * l.1.2) :=
  rfl

/-- Entrywise formula for $F F^*$ of `prodCharMatrix A Λ`. -/
theorem prodCharMatrix_mul_conjTranspose_apply {n P : ℕ} [NeZero n] [NeZero P]
    (A Λ : Finset (ZMod n × ZMod P)) (a₁ a₂ : A) :
    (prodCharMatrix A Λ * (prodCharMatrix A Λ)ᴴ) a₁ a₂ =
      ∑ l : Λ, ZMod.stdAddChar ((a₁.1.1 - a₂.1.1) * l.1.1) *
        ZMod.stdAddChar ((a₁.1.2 - a₂.1.2) * l.1.2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prodCharMatrix_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_mul', mul_mul_mul_comm, stdAddChar_mul_star_stdAddChar, stdAddChar_mul_star_stdAddChar]

/-- Entrywise formula for $F^* F$ of `prodCharMatrix A Λ`. -/
theorem conjTranspose_mul_prodCharMatrix_apply {n P : ℕ} [NeZero n] [NeZero P]
    (A Λ : Finset (ZMod n × ZMod P)) (l₁ l₂ : Λ) :
    ((prodCharMatrix A Λ)ᴴ * prodCharMatrix A Λ) l₁ l₂ =
      ∑ a : A, ZMod.stdAddChar (a.1.1 * (l₂.1.1 - l₁.1.1)) *
        ZMod.stdAddChar (a.1.2 * (l₂.1.2 - l₁.1.2)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prodCharMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_mul', mul_mul_mul_comm, star_stdAddChar_mul_stdAddChar, star_stdAddChar_mul_stdAddChar]

/-- Spectral-pair predicate on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$
($n \ne 0$, $P \ne 0$) under the product pairing. -/
def IsProdSpectralPair {n P : ℕ} [NeZero n] [NeZero P] (A Λ : Finset (ZMod n × ZMod P)) : Prop :=
  A.Nonempty ∧ A.card = Λ.card ∧
    prodCharMatrix A Λ * (prodCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
    (prodCharMatrix A Λ)ᴴ * prodCharMatrix A Λ = (Λ.card : ℂ) • 1

theorem isProdSpectralPair_def {n P : ℕ} [NeZero n] [NeZero P] (A Λ : Finset (ZMod n × ZMod P)) :
    IsProdSpectralPair A Λ =
      (A.Nonempty ∧ A.card = Λ.card ∧
        prodCharMatrix A Λ * (prodCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 ∧
        (prodCharMatrix A Λ)ᴴ * prodCharMatrix A Λ = (Λ.card : ℂ) • 1) :=
  rfl

/-- Row-orthogonality characterization of `IsProdSpectralPair`. -/
theorem isProdSpectralPair_iff_mul_conjTranspose {n P : ℕ} [NeZero n] [NeZero P]
    {A Λ : Finset (ZMod n × ZMod P)} :
    IsProdSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        prodCharMatrix A Λ * (prodCharMatrix A Λ)ᴴ = (A.card : ℂ) • 1 :=
  spectralPair_iff_mul_conjTranspose A Λ (prodCharMatrix A Λ)

/-- Column-orthogonality characterization of `IsProdSpectralPair`. -/
theorem isProdSpectralPair_iff_conjTranspose_mul {n P : ℕ} [NeZero n] [NeZero P]
    {A Λ : Finset (ZMod n × ZMod P)} :
    IsProdSpectralPair A Λ ↔
      A.Nonempty ∧ A.card = Λ.card ∧
        (prodCharMatrix A Λ)ᴴ * prodCharMatrix A Λ = (Λ.card : ℂ) • 1 :=
  spectralPair_iff_conjTranspose_mul A Λ (prodCharMatrix A Λ)

/-- Symmetry of product spectral pairs on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$. -/
theorem IsProdSpectralPair.symm {n P : ℕ} [NeZero n] [NeZero P]
    {A Λ : Finset (ZMod n × ZMod P)} (h : IsProdSpectralPair A Λ) :
    IsProdSpectralPair Λ A := by
  rcases h with ⟨hA, hcard, _, hcol⟩
  rw [isProdSpectralPair_iff_mul_conjTranspose]
  have hΛ : Λ.Nonempty := Finset.card_pos.mp (hcard ▸ hA.card_pos)
  have htr : prodCharMatrix Λ A = (prodCharMatrix A Λ)ᵀ :=
    Matrix.ext fun l a ↦ by simp [mul_comm]
  have hconj : (prodCharMatrix A Λ)ᵀᴴ = (prodCharMatrix A Λ)ᴴᵀ := by
    ext a l
    rfl
  have hmul : prodCharMatrix Λ A * (prodCharMatrix Λ A)ᴴ =
      ((prodCharMatrix A Λ)ᴴ * prodCharMatrix A Λ)ᵀ := by
    rw [htr, hconj, ← Matrix.transpose_mul]
  refine ⟨hΛ, hcard.symm, ?_⟩
  rw [hmul, hcol, Matrix.transpose_smul, Matrix.transpose_one]

/-- Equivalence between `IsProdSpectralPair` on
$\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$ and `IsAbelianProdSpectralPair` via
Pontryagin self-duality on the first factor. -/
theorem isProdSpectralPair_iff_isAbelianProdSpectralPair {n P : ℕ} [NeZero n] [NeZero P]
    (A Λ : Finset (ZMod n × ZMod P)) :
    IsProdSpectralPair A Λ ↔
      IsAbelianProdSpectralPair A (Λ.image (Prod.map (ZMod.stdAddChar (N := n)).mulShift id)) := by
  have hinj : Function.Injective (Prod.map (ZMod.stdAddChar (N := n)).mulShift
      (id : ZMod P → ZMod P)) :=
    bijective_stdAddChar_mulShift.injective.prodMap Function.injective_id
  have hequiv := spectralPair_iff_of_equiv (Equiv.refl A) (finsetImageEquiv hinj Λ)
    (M₁ := prodCharMatrix A Λ)
    (M₂ := abelianProdCharMatrix A (Λ.image (Prod.map (ZMod.stdAddChar (N := n)).mulShift id)))
    fun a l ↦ by simp [mul_comm]
  simpa only [isProdSpectralPair_def, isAbelianProdSpectralPair_def, Finset.nonempty_coe_sort,
    Fintype.card_coe] using hequiv

/-- Projection bridge to `IsAbelianSpectralPair`: if `Prod.fst` is injective on $A$ and $\Lambda$
and the deleted-factor character matrix $W_{a, l} = \chi(x)$ satisfies $W W^* = |A| I$, then
$(\pi_1(A), \pi_1(\Lambda))$ is an abelian spectral pair. -/
theorem isAbelianSpectralPair_image_fst_of_injOn {H α β : Type*} [AddCommGroup H] [DecidableEq H]
    [DecidableEq α] {A : Finset (H × α)} {Λ : Finset (AddChar H ℂ × β)} (hA : A.Nonempty)
    (hcard : A.card = Λ.card) (hinjA : Set.InjOn Prod.fst (A : Set (H × α)))
    (hinjΛ : Set.InjOn Prod.fst (Λ : Set (AddChar H ℂ × β)))
    (hWW : (Matrix.of fun (a : A) (l : Λ) ↦ l.1.1 a.1.1) *
        (Matrix.of fun (a : A) (l : Λ) ↦ l.1.1 a.1.1)ᴴ =
      (A.card : ℂ) • (1 : Matrix A A ℂ)) :
    IsAbelianSpectralPair (A.image Prod.fst) (Λ.image Prod.fst) := by
  rw [isAbelianSpectralPair_iff_mul_conjTranspose]
  have hcardA : (A.image Prod.fst).card = A.card := Finset.card_image_of_injOn hinjA
  have hcardΛ : (Λ.image Prod.fst).card = Λ.card := Finset.card_image_of_injOn hinjΛ
  refine ⟨hA.image _, by rw [hcardA, hcardΛ, hcard], ?_⟩
  rw [hcardA]
  exact (submatrix_mul_conjTranspose_eq_smul_one_iff (finsetImageFstEquiv A hinjA)
    (finsetImageFstEquiv Λ hinjΛ)
    (M₁ := Matrix.of fun (a : A) (l : Λ) ↦ l.1.1 a.1.1)
    (M₂ := abelianCharMatrix (A.image Prod.fst) (Λ.image Prod.fst))
    (fun _ _ ↦ rfl) (A.card : ℂ)).mp hWW

/-- Projection bridge to `IsCyclicSpectralPair`: if `Prod.fst` is injective on $A$ and $\Lambda$
and the deleted-factor character matrix $W_{a, l} = \mathrm{stdAddChar}(x u)$ satisfies
$W W^* = |A| I$, then $(\pi_1(A), \pi_1(\Lambda))$ is a cyclic spectral pair in
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem isCyclicSpectralPair_image_fst_of_injOn {n : ℕ} [NeZero n] {α β : Type*} [DecidableEq α]
    {A : Finset (ZMod n × α)} {Λ : Finset (ZMod n × β)} (hA : A.Nonempty)
    (hcard : A.card = Λ.card) (hinjA : Set.InjOn Prod.fst (A : Set (ZMod n × α)))
    (hinjΛ : Set.InjOn Prod.fst (Λ : Set (ZMod n × β)))
    (hWW : (Matrix.of fun (a : A) (l : Λ) ↦ ZMod.stdAddChar (a.1.1 * l.1.1)) *
        (Matrix.of fun (a : A) (l : Λ) ↦ ZMod.stdAddChar (a.1.1 * l.1.1))ᴴ =
      (A.card : ℂ) • (1 : Matrix A A ℂ)) :
    IsCyclicSpectralPair (A.image Prod.fst) (Λ.image Prod.fst) := by
  rw [isCyclicSpectralPair_iff_mul_conjTranspose]
  have hcardA : (A.image Prod.fst).card = A.card := Finset.card_image_of_injOn hinjA
  have hcardΛ : (Λ.image Prod.fst).card = Λ.card := Finset.card_image_of_injOn hinjΛ
  refine ⟨hA.image _, by rw [hcardA, hcardΛ, hcard], ?_⟩
  rw [hcardA]
  exact (submatrix_mul_conjTranspose_eq_smul_one_iff (finsetImageFstEquiv A hinjA)
    (finsetImageFstEquiv Λ hinjΛ)
    (M₁ := Matrix.of fun (a : A) (l : Λ) ↦ ZMod.stdAddChar (a.1.1 * l.1.1))
    (M₂ := cyclicCharMatrix (A.image Prod.fst) (Λ.image Prod.fst))
    (fun _ _ ↦ rfl) (A.card : ℂ)).mp hWW

/-- The spatial Chinese Remainder ring isomorphism
$\mathbb{Z}/(n P)\mathbb{Z} \simeq+* \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$ for
coprime $n$ and $P$, sending $a \mapsto (a \bmod n, a \bmod P)$. -/
def crtSpatialEquiv {n P : ℕ} (hcop : Nat.Coprime n P) : ZMod (n * P) ≃+* ZMod n × ZMod P :=
  ZMod.chineseRemainder hcop

theorem crtSpatialEquiv_def {n P : ℕ} (hcop : Nat.Coprime n P) :
    crtSpatialEquiv hcop = ZMod.chineseRemainder hcop :=
  rfl

@[simp, grind =]
theorem fst_crtSpatialEquiv {n P : ℕ} (hcop : Nat.Coprime n P) (a : ZMod (n * P)) :
    (crtSpatialEquiv hcop a).1 = ZMod.castHom (dvd_mul_right n P) (ZMod n) a := by
  have hhom : (RingHom.fst (ZMod n) (ZMod P)).comp (crtSpatialEquiv hcop).toRingHom =
      ZMod.castHom (dvd_mul_right n P) (ZMod n) := RingHom.ext_zmod _ _
  exact RingHom.congr_fun hhom a

@[simp, grind =]
theorem snd_crtSpatialEquiv {n P : ℕ} (hcop : Nat.Coprime n P) (a : ZMod (n * P)) :
    (crtSpatialEquiv hcop a).2 = ZMod.castHom (dvd_mul_left P n) (ZMod P) a := by
  have hhom : (RingHom.snd (ZMod n) (ZMod P)).comp (crtSpatialEquiv hcop).toRingHom =
      ZMod.castHom (dvd_mul_left P n) (ZMod P) := RingHom.ext_zmod _ _
  exact RingHom.congr_fun hhom a

/-- The frequency Chinese Remainder additive isomorphism
$\mathbb{Z}/(n P)\mathbb{Z} \simeq+ \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$ for
coprime $n$ and $P$, sending $\lambda \mapsto (P^{-1} \lambda \bmod n, n^{-1} \lambda \bmod P)$. -/
def crtFreqEquiv {n P : ℕ} (hcop : Nat.Coprime n P) : ZMod (n * P) ≃+ ZMod n × ZMod P where
  toFun l :=
    ((((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) *
        ZMod.castHom (dvd_mul_right n P) (ZMod n) l,
      (((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P) *
        ZMod.castHom (dvd_mul_left P n) (ZMod P) l)
  invFun p :=
    (crtSpatialEquiv hcop).symm
      (((ZMod.unitOfCoprime P hcop.symm : (ZMod n)ˣ) : ZMod n) * p.1,
        ((ZMod.unitOfCoprime n hcop : (ZMod P)ˣ) : ZMod P) * p.2)
  left_inv l := by
    have hfst :
        ((ZMod.unitOfCoprime P hcop.symm : (ZMod n)ˣ) : ZMod n) *
            ((((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) *
              ZMod.castHom (dvd_mul_right n P) (ZMod n) l) =
          (crtSpatialEquiv hcop l).1 := by
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        fst_crtSpatialEquiv]
    have hsnd :
        ((ZMod.unitOfCoprime n hcop : (ZMod P)ˣ) : ZMod P) *
            ((((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P) *
              ZMod.castHom (dvd_mul_left P n) (ZMod P) l) =
          (crtSpatialEquiv hcop l).2 := by
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        snd_crtSpatialEquiv]
    have hpair :
        (((ZMod.unitOfCoprime P hcop.symm : (ZMod n)ˣ) : ZMod n) *
            ((((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) *
              ZMod.castHom (dvd_mul_right n P) (ZMod n) l),
          ((ZMod.unitOfCoprime n hcop : (ZMod P)ˣ) : ZMod P) *
            ((((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P) *
              ZMod.castHom (dvd_mul_left P n) (ZMod P) l)) =
          crtSpatialEquiv hcop l :=
      Prod.ext hfst hsnd
    dsimp only
    rw [hpair, RingEquiv.symm_apply_apply]
  right_inv p := by
    let q : ZMod n × ZMod P :=
      (((ZMod.unitOfCoprime P hcop.symm : (ZMod n)ˣ) : ZMod n) * p.1,
        ((ZMod.unitOfCoprime n hcop : (ZMod P)ˣ) : ZMod P) * p.2)
    have hfst : ZMod.castHom (dvd_mul_right n P) (ZMod n) ((crtSpatialEquiv hcop).symm q) =
        ((ZMod.unitOfCoprime P hcop.symm : (ZMod n)ˣ) : ZMod n) * p.1 := by
      rw [← fst_crtSpatialEquiv hcop, RingEquiv.apply_symm_apply]
    have hsnd : ZMod.castHom (dvd_mul_left P n) (ZMod P) ((crtSpatialEquiv hcop).symm q) =
        ((ZMod.unitOfCoprime n hcop : (ZMod P)ˣ) : ZMod P) * p.2 := by
      rw [← snd_crtSpatialEquiv hcop, RingEquiv.apply_symm_apply]
    ext
    · dsimp only
      rw [hfst, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · dsimp only
      rw [hsnd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  map_add' l₁ l₂ := by
    ext <;> simp [mul_add]

theorem crtFreqEquiv_apply {n P : ℕ} (hcop : Nat.Coprime n P) (l : ZMod (n * P)) :
    crtFreqEquiv hcop l =
      ((((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) *
          ZMod.castHom (dvd_mul_right n P) (ZMod n) l,
        (((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P) *
          ZMod.castHom (dvd_mul_left P n) (ZMod P) l) :=
  rfl

@[simp, grind =]
theorem fst_crtFreqEquiv {n P : ℕ} (hcop : Nat.Coprime n P) (l : ZMod (n * P)) :
    (crtFreqEquiv hcop l).1 =
      (((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) *
        ZMod.castHom (dvd_mul_right n P) (ZMod n) l :=
  rfl

@[simp, grind =]
theorem snd_crtFreqEquiv {n P : ℕ} (hcop : Nat.Coprime n P) (l : ZMod (n * P)) :
    (crtFreqEquiv hcop l).2 =
      (((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P) *
        ZMod.castHom (dvd_mul_left P n) (ZMod P) l :=
  rfl

private lemma stdAddChar_left_mul {n P : ℕ} [NeZero n] [NeZero P] (u : ZMod n) :
    ZMod.stdAddChar u = ZMod.stdAddChar (((P * u.val : ℕ) : ZMod (n * P))) := by
  have hcast₁ : u = ((u.val : ℤ) : ZMod n) := by simp
  have hcast₂ : ((P * u.val : ℕ) : ZMod (n * P)) = (((P * u.val : ℕ) : ℤ) : ZMod (n * P)) := by
    simp
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  conv_lhs => rw [hcast₁]
  rw [hcast₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  calc
    2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) / (n : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ)) * (P : ℂ) / ((n : ℂ) * (P : ℂ)) :=
      (mul_div_mul_right _ _ hP).symm
    _ = 2 * (Real.pi : ℂ) * Complex.I * ((P : ℂ) * (u.val : ℂ)) / ((n : ℂ) * (P : ℂ)) := by ring

private lemma stdAddChar_right_mul {n P : ℕ} [NeZero n] [NeZero P] (v : ZMod P) :
    ZMod.stdAddChar v = ZMod.stdAddChar (((n * v.val : ℕ) : ZMod (n * P))) := by
  have hcast₁ : v = ((v.val : ℤ) : ZMod P) := by simp
  have hcast₂ : ((n * v.val : ℕ) : ZMod (n * P)) = (((n * v.val : ℕ) : ℤ) : ZMod (n * P)) := by
    simp
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  conv_lhs => rw [hcast₁]
  rw [hcast₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  calc
    2 * (Real.pi : ℂ) * Complex.I * (v.val : ℂ) / (P : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (v.val : ℂ)) / ((n : ℂ) * (P : ℂ)) :=
      (mul_div_mul_left _ _ hn).symm
    _ = 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (v.val : ℂ)) / ((n : ℂ) * (P : ℂ)) := by ring

/-- Under the Chinese Remainder spatial and frequency isomorphisms for coprime $n$ and $P$, the
cyclic pairing $\mathrm{stdAddChar}(a \lambda)$ on $\mathbb{Z}/(n P)\mathbb{Z}$ factors into the
product pairing on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$. -/
theorem stdAddChar_mul_eq_prod_crt {n P : ℕ} [NeZero n] [NeZero P] (hcop : Nat.Coprime n P)
    (a l : ZMod (n * P)) :
    ZMod.stdAddChar (a * l) =
      ZMod.stdAddChar ((crtSpatialEquiv hcop a).1 * (crtFreqEquiv hcop l).1) *
        ZMod.stdAddChar ((crtSpatialEquiv hcop a).2 * (crtFreqEquiv hcop l).2) := by
  let u : ZMod n := (crtSpatialEquiv hcop a).1 * (crtFreqEquiv hcop l).1
  let v : ZMod P := (crtSpatialEquiv hcop a).2 * (crtFreqEquiv hcop l).2
  change ZMod.stdAddChar (a * l) = ZMod.stdAddChar u * ZMod.stdAddChar v
  rw [stdAddChar_left_mul (P := P) u, stdAddChar_right_mul (n := n) v, ← AddChar.map_add_eq_mul]
  congr 1
  apply (crtSpatialEquiv hcop).injective
  ext
  · rw [map_mul, map_add, Prod.fst_mul, Prod.fst_add, fst_crtSpatialEquiv, fst_crtSpatialEquiv,
      fst_crtSpatialEquiv, fst_crtSpatialEquiv, map_natCast, map_natCast, Nat.cast_mul,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    dsimp only [u]
    rw [fst_crtSpatialEquiv, fst_crtFreqEquiv]
    have hunit : (P : ZMod n) * (((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 :=
      Units.mul_inv (ZMod.unitOfCoprime P hcop.symm)
    calc
      ZMod.castHom (dvd_mul_right n P) (ZMod n) a * ZMod.castHom (dvd_mul_right n P) (ZMod n) l =
          ZMod.castHom (dvd_mul_right n P) (ZMod n) a *
            (((P : ZMod n) * (((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n)) *
              ZMod.castHom (dvd_mul_right n P) (ZMod n) l) := by rw [hunit, one_mul]
      _ = (P : ZMod n) * (ZMod.castHom (dvd_mul_right n P) (ZMod n) a *
            ((((ZMod.unitOfCoprime P hcop.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) *
              ZMod.castHom (dvd_mul_right n P) (ZMod n) l)) := by ring
  · rw [map_mul, map_add, Prod.snd_mul, Prod.snd_add, snd_crtSpatialEquiv, snd_crtSpatialEquiv,
      snd_crtSpatialEquiv, snd_crtSpatialEquiv, map_natCast, map_natCast, Nat.cast_mul,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
    dsimp only [v]
    rw [snd_crtSpatialEquiv, snd_crtFreqEquiv]
    have hunit : (n : ZMod P) * (((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P) = 1 :=
      Units.mul_inv (ZMod.unitOfCoprime n hcop)
    calc
      ZMod.castHom (dvd_mul_left P n) (ZMod P) a * ZMod.castHom (dvd_mul_left P n) (ZMod P) l =
          ZMod.castHom (dvd_mul_left P n) (ZMod P) a *
            (((n : ZMod P) * (((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P)) *
              ZMod.castHom (dvd_mul_left P n) (ZMod P) l) := by rw [hunit, one_mul]
      _ = (n : ZMod P) * (ZMod.castHom (dvd_mul_left P n) (ZMod P) a *
            ((((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod P)ˣ) : ZMod P) *
              ZMod.castHom (dvd_mul_left P n) (ZMod P) l)) := by ring

/-- Chinese Remainder equivalence between cyclic spectral pairs in $\mathbb{Z}/(n P)\mathbb{Z}$ and
product spectral pairs in $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/P\mathbb{Z}$ for coprime
nonzero $n$ and $P$. -/
theorem isCyclicSpectralPair_iff_isProdSpectralPair_crt {n P : ℕ} [NeZero n] [NeZero P]
    (hcop : Nat.Coprime n P) (A Λ : Finset (ZMod (n * P))) :
    IsCyclicSpectralPair A Λ ↔
      IsProdSpectralPair (A.image (crtSpatialEquiv hcop)) (Λ.image (crtFreqEquiv hcop)) := by
  have hequiv := spectralPair_iff_of_equiv
    (finsetImageEquiv (crtSpatialEquiv hcop).injective A)
    (finsetImageEquiv (crtFreqEquiv hcop).injective Λ)
    (M₁ := cyclicCharMatrix A Λ)
    (M₂ := prodCharMatrix (A.image (crtSpatialEquiv hcop)) (Λ.image (crtFreqEquiv hcop)))
    fun a l ↦ by
      simp only [cyclicCharMatrix_apply, prodCharMatrix_apply, finsetImageEquiv_coe]
      exact stdAddChar_mul_eq_prod_crt hcop a.1 l.1
  simpa only [isCyclicSpectralPair_def, isProdSpectralPair_def, Finset.nonempty_coe_sort,
    Fintype.card_coe] using hequiv

end ProductAndCRT

end Papers.arxiv_2610_02218
