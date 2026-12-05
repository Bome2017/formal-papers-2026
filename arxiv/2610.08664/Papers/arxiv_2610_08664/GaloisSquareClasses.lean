module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import Papers.arxiv_2610_08664.TotalOrthogonality

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Zify

/-!
# Galois LCD Codes, Galois Dehulling, and Galois Square Classes

Over a finite field extension $K / F$ of odd characteristic and degree $d = \dim_F K$, the
arithmetic invariant theory of linear codes extends from Euclidean hulls and Gram determinants to
the $\phi_i$-sesquilinear Galois inner products $\langle x, y \rangle_{\phi_i}$ ($i \in
\mathbb{Z}_d$). Because $|F|^i + 1$ is even in odd characteristic, every norm-like product
$a \phi_i(a)$ with $a \in K^\times$ is a nonzero square in $K$. Consequently, for full-row-rank
generator matrices $A, B \in K^{k \times n}$ presenting signed-permutation-equivalent Galois LCD
codes with respect to $\phi_i$, the quadratic character $\chi_K(\det(A \phi_i(A^\top))) \in
\{\pm 1\}$ is invariant under left basis changes in $\mathrm{GL}_k(K)$ and right multiplication by
signed permutation matrices in $\mathrm{O}_n(\mathbb{Z})$.

For non-LCD codes satisfying $\mathrm{Hull}_{\phi_i}(C) = \mathrm{Hull}_{\phi_{-i}}(C)$, lifting a
basis of $C / \mathrm{Hull}_{\phi_i}(C)$ produces a Galois LCD complement $T \le C$ with
$C = \mathrm{Hull}_{\phi_i}(C) \oplus T$, and the *Galois square class* $\chi_{C, \phi_i} \in
\{\pm 1\}$ is well-defined independently of $T$ and its generator matrix, invariant under
`TauCeti.signedEquiv`, symmetric under $i \mapsto -i$, and identically $1$ in the Hermitian case
($d$ even, $i = d / 2$). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.08664».isSquare_mul_galoisAut`,
  `Papers.«arxiv-2610.08664».quadraticChar_mul_galoisAut`,
  `Papers.«arxiv-2610.08664».isSquare_galoisAut_iff`,
  `Papers.«arxiv-2610.08664».quadraticChar_galoisAut`.
* `Papers.«arxiv-2610.08664».IsGaloisLCD`, `Papers.«arxiv-2610.08664».isGaloisLCD_neg_iff`,
  `Papers.«arxiv-2610.08664».galoisGram`, `Papers.«arxiv-2610.08664».isUnit_galoisGram_iff`,
  `Papers.«arxiv-2610.08664».det_galoisGram_ne_zero_iff`.
* `Papers.«arxiv-2610.08664».signedPermMatrix`,
  `Papers.«arxiv-2610.08664».generatedBy_mul_signedPermMatrix`,
  `Papers.«arxiv-2610.08664».quadraticChar_det_galoisGram_eq_of_signedEquiv`.
* `Papers.«arxiv-2610.08664».IsGaloisLCDComplement`,
  `Papers.«arxiv-2610.08664».IsGaloisLCDComplement.isGaloisLCD`,
  `Papers.«arxiv-2610.08664».dehullGaloisMatrix`,
  `Papers.«arxiv-2610.08664».dehullGaloisMatrices`.
* `Papers.«arxiv-2610.08664».galoisSquareClass`,
  `Papers.«arxiv-2610.08664».quadraticChar_det_galoisGram_eq_galoisSquareClass`,
  `Papers.«arxiv-2610.08664».galoisSquareClass_eq_one_or_neg_one`,
  `Papers.«arxiv-2610.08664».galoisSquareClassOfMatrix`,
  `Papers.«arxiv-2610.08664».galoisSquareClassOfMatrix_eq_galoisSquareClass`,
  `Papers.«arxiv-2610.08664».galoisSquareClass_map_signedEquiv`,
  `Papers.«arxiv-2610.08664».galoisSquareClassOfMatrix_eq_of_signedEquiv`,
  `Papers.«arxiv-2610.08664».galoisSquareClass_neg`,
  `Papers.«arxiv-2610.08664».galoisHullCode_half_finrank_sym`,
  `Papers.«arxiv-2610.08664».galoisSquareClass_half_finrank_eq_one`,
  `Papers.«arxiv-2610.08664».f9_galoisSquareClass_witnesses`,
  `Papers.«arxiv-2610.08664».f27_galoisSquareClass_distinguisher_witness`.

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`,
  `\label{sec:total:arith}`): `\label{prop:galois:sqclass}`, `\label{prop:galois:sqclassmat}`,
  `\label{prop:galois:dehull}`, `\label{fig:galois:dehull}`, `\label{def:galois:sqclass}`,
  `\label{prop:galois:sqclass:comput}`, `\label{cor:invariant:galois}`,
  `\label{prop:galois:sqclass:sym}`, and `\label{prop:hermitian:sqclass}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix
open TauCeti (LinearCode)

/-! ### 1. Galois Norm-Like Products and Quadratic Characters -/

private theorem two_ne_zero_of_invertible (R : Type*) [Semiring R] [Nontrivial R]
    [Invertible (2 : R)] : (2 : R) ≠ 0 := fun h0 ↦ by
  have h1 : (2 : R) * ⅟(2 : R) = 0 * ⅟(2 : R) := congrArg (· * ⅟(2 : R)) h0
  rw [mul_invOf_self, zero_mul] at h1
  exact one_ne_zero h1

private theorem ringChar_ne_two_of_invertible (R : Type*) [Semiring R] [Nontrivial R]
    [Invertible (2 : R)] : ringChar R ≠ 2 := fun h ↦ by
  have h0 : ((2 : ℕ) : R) = 0 := h ▸ ringChar.Nat.cast_ringChar
  exact two_ne_zero_of_invertible R (by exact_mod_cast h0)

private theorem odd_card_base_of_invertible (F K : Type*) [Field F] [Fintype F] [Field K]
    [Invertible (2 : K)] [Algebra F K] : Odd (Fintype.card F) := by
  refine Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (F := F) fun hF ↦ ?_)
  have h0 : ((2 : ℕ) : F) = 0 := hF ▸ ringChar.Nat.cast_ringChar
  have hK : algebraMap F K ((2 : ℕ) : F) = 0 := by rw [h0, map_zero]
  rw [map_natCast] at hK
  exact two_ne_zero_of_invertible K (by exact_mod_cast hK)

private theorem even_card_pow_add_one (F K : Type*) [Field F] [Fintype F] [Field K]
    [Invertible (2 : K)] [Algebra F K] (m : ℕ) : Even (Fintype.card F ^ m + 1) :=
  ((odd_card_base_of_invertible F K).pow).add_odd odd_one

section GaloisSqClass

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- In odd characteristic, `a * galoisAut F K i a = a ^ (|F| ^ i.val + 1)` is a square in `K` for
every `i ∈ ZMod (Module.finrank F K)` and `a ∈ K`. -/
theorem isSquare_mul_galoisAut [Invertible (2 : K)] (i : ZMod (Module.finrank F K)) (a : K) :
    IsSquare (a * galoisAut F K i a) := by
  rw [galoisAut_apply, ← pow_succ']
  obtain ⟨r, hr⟩ := even_card_pow_add_one F K i.val
  exact ⟨a ^ r, by rw [hr, pow_add]⟩

/-- For every `i ∈ ZMod (Module.finrank F K)` and nonzero `a ∈ K^\times` over a finite extension of
odd characteristic, `a * galoisAut F K i a` has quadratic character `1`. -/
theorem quadraticChar_mul_galoisAut [DecidableEq K] [Invertible (2 : K)]
    (i : ZMod (Module.finrank F K)) {a : K} (ha : a ≠ 0) :
    quadraticChar K (a * galoisAut F K i a) = 1 := by
  have hne : a * galoisAut F K i a ≠ 0 := mul_ne_zero ha ((map_ne_zero (galoisAut F K i)).mpr ha)
  exact (quadraticChar_one_iff_isSquare hne).mpr (isSquare_mul_galoisAut F K i a)

/-- Every Galois automorphism `galoisAut F K i` preserves and reflects squares in `K`. -/
theorem isSquare_galoisAut_iff (i : ZMod (Module.finrank F K)) (a : K) :
    IsSquare (galoisAut F K i a) ↔ IsSquare a := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨galoisAut F K (-i) r, (galoisAut F K i).injective ?_⟩,
    fun ⟨r, hr⟩ ↦ ⟨galoisAut F K i r, hr ▸ map_mul (galoisAut F K i) r r⟩⟩
  rw [hr, map_mul, galoisAut_comp_apply, add_neg_cancel, galoisAut_zero, RingEquiv.refl_apply]

/-- The quadratic character `quadraticChar K` is invariant under every Galois automorphism
`galoisAut F K i`, for all `a ∈ K` (including `0`). -/
theorem quadraticChar_galoisAut [DecidableEq K] (i : ZMod (Module.finrank F K)) (a : K) :
    quadraticChar K (galoisAut F K i a) = quadraticChar K a := by
  by_cases ha : a = 0
  · simp [ha]
  · have hϕ : galoisAut F K i a ≠ 0 := (map_ne_zero (galoisAut F K i)).mpr ha
    by_cases hsq : IsSquare a
    · rw [(quadraticChar_one_iff_isSquare ha).mpr hsq,
        (quadraticChar_one_iff_isSquare hϕ).mpr ((isSquare_galoisAut_iff F K i a).mpr hsq)]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq,
        quadraticChar_neg_one_iff_not_isSquare.mpr (mt (isSquare_galoisAut_iff F K i a).mp hsq)]

end GaloisSqClass

/-! ### 2. Galois LCD Codes and Skewed Gram Matrices -/

private theorem det_map_ringEquiv {R S κ : Type*} [CommRing R] [CommRing S] [Fintype κ]
    [DecidableEq κ] (e : R ≃+* S) (M : Matrix κ κ R) :
    (M.map e).det = e M.det := by
  rw [← RingEquiv.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

section GaloisLCD

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- A linear code `C ≤ K^n` is *Galois LCD* with respect to `ϕ_i` when it is disjoint from its
`i`-th Galois dual `galoisDualCode F K i C`. -/
def IsGaloisLCD {n : ℕ} (i : ZMod (Module.finrank F K)) (C : LinearCode K (Fin n)) : Prop :=
  Disjoint C (galoisDualCode F K i C)

/-- Explicit unfolding of `IsGaloisLCD` as `Disjoint C (galoisDualCode F K i C)`. -/
theorem isGaloisLCD_def {n : ℕ} (i : ZMod (Module.finrank F K)) (C : LinearCode K (Fin n)) :
    IsGaloisLCD F K i C ↔ Disjoint C (galoisDualCode F K i C) :=
  Iff.rfl

/-- A linear code is Galois LCD with respect to `ϕ_i` if and only if its `i`-th Galois hull
`galoisHullCode F K i C` is trivial (`⊥`). -/
theorem isGaloisLCD_iff_galoisHullCode_eq_bot {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    IsGaloisLCD F K i C ↔ galoisHullCode F K i C = ⊥ := by
  rw [isGaloisLCD_def, disjoint_iff, galoisHullCode_def]

/-- At `i = 0`, `IsGaloisLCD` coincides with Euclidean `Submodule.IsLCD`. -/
@[simp] theorem isGaloisLCD_zero {n : ℕ} (C : LinearCode K (Fin n)) :
    IsGaloisLCD F K 0 C ↔ C.IsLCD := by
  rw [isGaloisLCD_def, Submodule.isLCD_def, galoisDualCode_zero]

/-- The zero code is Galois LCD for every index `i`. -/
@[simp] theorem isGaloisLCD_bot {n : ℕ} (i : ZMod (Module.finrank F K)) :
    IsGaloisLCD F K i (⊥ : LinearCode K (Fin n)) :=
  disjoint_bot_left

/-- The ambient space `⊤` is Galois LCD for every index `i`. -/
@[simp] theorem isGaloisLCD_top {n : ℕ} (i : ZMod (Module.finrank F K)) :
    IsGaloisLCD F K i (⊤ : LinearCode K (Fin n)) := by
  rw [isGaloisLCD_def, galoisDualCode_def, RingEquiv.galoisDual_top]
  exact disjoint_bot_right

/-- A linear code `C` is Galois LCD with respect to `ϕ_i` if and only if `C` and
`galoisDualCode F K i C` span `K^n`. -/
theorem isGaloisLCD_iff_sup_eq_top {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    IsGaloisLCD F K i C ↔ C ⊔ galoisDualCode F K i C = ⊤ := by
  have hsum : Module.finrank K ↥(C ⊔ galoisDualCode F K i C) +
      Module.finrank K ↥(galoisHullCode F K i C) = n := by
    rw [galoisHullCode_def]
    exact (Submodule.finrank_sup_add_finrank_inf_eq C (galoisDualCode F K i C)).trans
      (finrank_add_finrank_galoisDualCode F K i C)
  rw [isGaloisLCD_iff_galoisHullCode_eq_bot]
  constructor
  · intro hbot
    rw [hbot, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq
      (hsum.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
  · intro hsup
    rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)

/-- Conjugate-index symmetry of the Galois LCD property: `C` is Galois LCD with respect to `ϕ_{-i}`
if and only if `C` is Galois LCD with respect to `ϕ_i`. -/
theorem isGaloisLCD_neg_iff {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    IsGaloisLCD F K (-i) C ↔ IsGaloisLCD F K i C := by
  have haux : ∀ j : ZMod (Module.finrank F K),
      IsGaloisLCD F K j C → IsGaloisLCD F K (-j) C := fun j hj ↦ by
    have hd := congrArg (galoisDualCode F K (-j)) ((isGaloisLCD_iff_sup_eq_top F K j C).mp hj)
    simp only [galoisDualCode_def, RingEquiv.galoisDual_sup, RingEquiv.galoisDual_top,
      galoisAut_neg, RingEquiv.galoisDual_symm_galoisDual, inf_comm] at hd
    rw [isGaloisLCD_iff_galoisHullCode_eq_bot, galoisHullCode_def, galoisDualCode_def,
      galoisAut_neg]
    exact hd
  exact ⟨fun h ↦ neg_neg i ▸ haux (-i) h, haux i⟩

/-- The skewed (`ϕ_i`-Galois) Gram matrix `A * (A.map (galoisAut F K i))ᵀ` of `A`. -/
def galoisGram {κ : Type*} {n : ℕ} (i : ZMod (Module.finrank F K))
    (A : Matrix κ (Fin n) K) : Matrix κ κ K :=
  A * (A.map (galoisAut F K i))ᵀ

/-- Explicit unfolding of `galoisGram`. -/
theorem galoisGram_def {κ : Type*} {n : ℕ} (i : ZMod (Module.finrank F K))
    (A : Matrix κ (Fin n) K) :
    galoisGram F K i A = A * (A.map (galoisAut F K i))ᵀ := by rfl

/-- The `(r, s)`-entry of `galoisGram F K i A` is `galoisInner F K i (A.row r) (A.row s)`. -/
@[simp, grind =] theorem galoisGram_apply {κ : Type*} {n : ℕ} (i : ZMod (Module.finrank F K))
    (A : Matrix κ (Fin n) K) (r s : κ) :
    galoisGram F K i A r s = galoisInner F K i (A.row r) (A.row s) := by
  simp [galoisGram_def, Matrix.mul_apply, galoisInner_def]

/-- At `i = 0`, `galoisGram` reduces to the Euclidean Gram matrix `A * Aᵀ`. -/
@[simp] theorem galoisGram_zero {κ : Type*} {n : ℕ} (A : Matrix κ (Fin n) K) :
    galoisGram F K 0 A = A * Aᵀ := by
  ext r s; simp [galoisGram_apply, Matrix.mul_apply, dotProduct]

/-- Row reindexing commutes with `galoisGram`. -/
theorem galoisGram_submatrix_rows {κ₁ κ₂ : Type*} {n : ℕ} (i : ZMod (Module.finrank F K))
    (A : Matrix κ₁ (Fin n) K) (f : κ₂ → κ₁) :
    galoisGram F K i (A.submatrix f id) = (galoisGram F K i A).submatrix f f := by rfl

/-- Conjugate-transpose relation between opposite indices:
`galoisGram F K i A = ((galoisGram F K (-i) A)ᵀ).map (galoisAut F K i)`. -/
theorem galoisGram_eq_map_transpose_neg {κ : Type*} {n : ℕ} (i : ZMod (Module.finrank F K))
    (A : Matrix κ (Fin n) K) :
    galoisGram F K i A = ((galoisGram F K (-i) A)ᵀ).map (galoisAut F K i) := by
  ext r s
  simp only [Matrix.map_apply, Matrix.transpose_apply, galoisGram_apply]
  exact galoisInner_conj_symm F K i (A.row r) (A.row s)

/-- Determinant relation between opposite indices:
`(galoisGram F K i A).det = galoisAut F K i (galoisGram F K (-i) A).det`. -/
theorem det_galoisGram_eq_galoisAut_neg {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (i : ZMod (Module.finrank F K)) (A : Matrix κ (Fin n) K) :
    (galoisGram F K i A).det = galoisAut F K i (galoisGram F K (-i) A).det := by
  rw [galoisGram_eq_map_transpose_neg, det_map_ringEquiv, Matrix.det_transpose]

/-- Skewed Massey Gram criterion (unit form): `galoisGram F K i A` is a unit in `Matrix κ κ K`
if and only if `A` has linearly independent rows and `A.generatedBy` is Galois LCD with respect to
`ϕ_i`. -/
theorem isUnit_galoisGram_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (i : ZMod (Module.finrank F K)) (A : Matrix κ (Fin n) K) :
    IsUnit (galoisGram F K i A) ↔ LinearIndependent K A.row ∧ IsGaloisLCD F K i A.generatedBy := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  have hbij : (∀ b : κ → K, (galoisGram F K i A).mulVecLin b = 0 → b = 0) ↔
      (∀ a : κ → K, (galoisGram F K i A).mulVecLin (galoisAut F K i ∘ a) = 0 → a = 0) := by
    refine ⟨fun h a ha ↦ funext fun r ↦
        (map_eq_zero (galoisAut F K i)).mp (congrFun (h (galoisAut F K i ∘ a) ha) r),
      fun h b hb ↦ ?_⟩
    have hcomp : galoisAut F K i ∘ (galoisAut F K i).symm ∘ b = b :=
      funext fun r ↦ (galoisAut F K i).apply_symm_apply (b r)
    exact funext fun r ↦ (map_eq_zero (galoisAut F K i).symm).mp
      (congrFun (h ((galoisAut F K i).symm ∘ b) (by rw [hcomp]; exact hb)) r)
  rw [hbij]
  have hker : ∀ a : κ → K, (galoisGram F K i A).mulVecLin (galoisAut F K i ∘ a) = 0 ↔
      a ᵥ* A ∈ galoisDualCode F K i A.generatedBy := fun a ↦ by
    rw [Matrix.mulVecLin_apply, funext_iff, mem_galoisDualCode_iff, A.generatedBy_eq_span_rows]
    have hspan : (∀ x ∈ Submodule.span K (Set.range A.row), galoisInner F K i x (a ᵥ* A) = 0) ↔
        ∀ r : κ, galoisInner F K i (A.row r) (a ᵥ* A) = 0 := by
      refine ⟨fun h r ↦ h (A.row r) (Submodule.subset_span ⟨r, rfl⟩), fun h x hx ↦ ?_⟩
      refine Submodule.span_induction ?_ (galoisInner_zero_left F K i (a ᵥ* A)) ?_ ?_ hx
      · rintro _ ⟨r, rfl⟩; exact h r
      · intro u v _ _ hu hv; rw [galoisInner_add_left, hu, hv, add_zero]
      · intro c u _ hu; rw [galoisInner_smul_left, hu, mul_zero]
    rw [hspan]
    refine forall_congr' fun r ↦ ?_
    have heq : ((galoisGram F K i A) *ᵥ (galoisAut F K i ∘ a)) r =
        galoisInner F K i (A.row r) (a ᵥ* A) := by
      have hvec : a ᵥ* A = fun j ↦ ∑ s, a s * A s j := by
        ext j; simp only [Matrix.vecMul, dotProduct]
      change (∑ s, galoisGram F K i A r s * galoisAut F K i (a s)) = _
      rw [hvec]
      simp only [galoisGram_apply, galoisInner_def, Matrix.row_apply', map_sum, map_mul]
      calc
        ∑ s, (∑ j, A r j * galoisAut F K i (A s j)) * galoisAut F K i (a s)
            = ∑ s, ∑ j, A r j * (galoisAut F K i (a s) * galoisAut F K i (A s j)) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j, ∑ s, A r j * (galoisAut F K i (a s) * galoisAut F K i (A s j)) := Finset.sum_comm
        _ = ∑ j, A r j * ∑ s, galoisAut F K i (a s) * galoisAut F K i (A s j) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq, Pi.zero_apply]
  simp_rw [hker]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
      exact fun a ha ↦ h a ((Matrix.vecMulLinear_apply A a ▸ ha).symm ▸ zero_mem _)
    · rw [isGaloisLCD_iff_galoisHullCode_eq_bot, galoisHullCode_def, eq_bot_iff]
      rintro x ⟨hx, hx'⟩
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      rw [h a hx', Matrix.zero_vecMul]; exact zero_mem _
  · rintro ⟨hli, hLCD⟩ a ha
    have hzero : a ᵥ* A = 0 :=
      (Submodule.mem_bot K).mp (hLCD.le_bot ⟨Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, ha⟩)
    exact (Matrix.vecMul_injective_iff.mpr hli) (hzero.trans (Matrix.zero_vecMul A).symm)

/-- Skewed Massey Gram criterion (determinant form): `(galoisGram F K i A).det ≠ 0` if and only if
`A` has linearly independent rows and `A.generatedBy` is Galois LCD with respect to `ϕ_i`. -/
theorem det_galoisGram_ne_zero_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (i : ZMod (Module.finrank F K)) (A : Matrix κ (Fin n) K) :
    (galoisGram F K i A).det ≠ 0 ↔
      LinearIndependent K A.row ∧ IsGaloisLCD F K i A.generatedBy := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_galoisGram_iff]

end GaloisLCD

/-! ### 3. Signed Permutations and Skewed Gram Invariance -/

private theorem matrix_map_mul {H R S α β γ : Type*} [Semiring R] [Semiring S] [Fintype β]
    [FunLike H R S] [RingHomClass H R S] (f : H) (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).map f = M.map f * N.map f := by
  ext r c; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private theorem units_int_cast_mul_self (R : Type*) [Ring R] (u : ℤˣ) :
    (u : R) * (u : R) = 1 := by
  calc (u : R) * (u : R) = (((u : ℤ) ^ 2 : ℤ) : R) := by push_cast; rw [← sq]
    _ = 1 := by simp only [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]

section SignedPermMatrix

/-- The `n × n` signed permutation matrix over `R` realizing right-multiplication action by
`TauCeti.signedEquiv u σ`. -/
def signedPermMatrix (R : Type*) [CommRing R] {n : ℕ} (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun l j ↦ if σ l = j then (u l : R) else 0

/-- Explicit unfolding of `signedPermMatrix`. -/
theorem signedPermMatrix_def (R : Type*) [CommRing R] {n : ℕ} (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) :
    signedPermMatrix R u σ = Matrix.of fun l j ↦ if σ l = j then (u l : R) else 0 := by rfl

/-- Entry formula for `signedPermMatrix R u σ`. -/
@[simp, grind =] theorem signedPermMatrix_apply (R : Type*) [CommRing R] {n : ℕ}
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) (l j : Fin n) :
    signedPermMatrix R u σ l j = if σ l = j then (u l : R) else 0 := by rfl

/-- Right vector-matrix multiplication by `signedPermMatrix R u σ` agrees with
`TauCeti.signedEquiv u σ`. -/
@[simp] theorem vecMul_signedPermMatrix (R : Type*) [CommRing R] {n : ℕ} (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    x ᵥ* signedPermMatrix R u σ = TauCeti.signedEquiv u σ x := by
  ext j
  rw [Matrix.vecMul, dotProduct, TauCeti.signedEquiv_apply, Finset.sum_eq_single (σ.symm j)]
  · simp [mul_comm]
  · intro l _ hl
    have hne : σ l ≠ j := fun h ↦ hl ((Equiv.eq_symm_apply σ).mpr h)
    simp [hne]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

/-- Every `signedPermMatrix R u σ` is row-orthogonal: `O * Oᵀ = 1`. -/
@[simp] theorem signedPermMatrix_mul_transpose (R : Type*) [CommRing R] {n : ℕ}
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) :
    signedPermMatrix R u σ * (signedPermMatrix R u σ)ᵀ = 1 := by
  ext l₁ l₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ l₁)]
  · simp only [Matrix.transpose_apply, signedPermMatrix_apply, ↓reduceIte, σ.injective.eq_iff]
    by_cases h : l₁ = l₂
    · subst h; simp [units_int_cast_mul_self R (u l₁)]
    · simp [Ne.symm h, h]
  · intro j _ hj; simp [Ne.symm hj]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

/-- Right-multiplying a generator matrix `A` by `signedPermMatrix K u σ` maps its generated code by
`TauCeti.signedEquiv u σ`. -/
theorem generatedBy_mul_signedPermMatrix (K : Type*) [Field K] {κ : Type*} [Fintype κ] {n : ℕ}
    (A : Matrix κ (Fin n) K) (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) :
    (A * signedPermMatrix K u σ).generatedBy =
      A.generatedBy.map (TauCeti.signedEquiv u σ).toLinearMap := by
  ext y
  rw [Matrix.mem_generatedBy_iff, Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* A, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
      (vecMul_signedPermMatrix K u σ (a ᵥ* A)).symm.trans (Matrix.vecMul_vecMul a A _)⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    exact ⟨a, (Matrix.vecMul_vecMul a A _).symm.trans (vecMul_signedPermMatrix K u σ (a ᵥ* A))⟩

/-- Right-multiplication by `signedPermMatrix K u σ` preserves row linear independence. -/
theorem linearIndependent_row_mul_signedPermMatrix (K : Type*) [Field K] {κ : Type*} {n : ℕ}
    {A : Matrix κ (Fin n) K} (hA : LinearIndependent K A.row) (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) :
    LinearIndependent K (A * signedPermMatrix K u σ).row := by
  have hrow : ∀ r : κ, (A * signedPermMatrix K u σ).row r = TauCeti.signedEquiv u σ (A.row r) :=
    fun r ↦ by rw [← vecMul_signedPermMatrix]; rfl
  rw [linearIndependent_iff'] at hA ⊢
  intro s c hc
  simp_rw [hrow, ← map_smul, ← map_sum] at hc
  exact hA s c ((TauCeti.signedEquiv u σ).map_eq_zero_iff.mp hc)

end SignedPermMatrix

private theorem vecMul_of_piSingle {K κ : Type*} [Semiring K] [Fintype κ] [DecidableEq κ]
    (f : (κ → K) →ₗ[K] (κ → K)) (a : κ → K) :
    a ᵥ* Matrix.of (fun r : κ ↦ f (Pi.single r 1)) = f a := by
  have hsum : ∑ r : κ, a r • Pi.single r (1 : K) = a := by ext t; simp [Pi.single_apply]
  have hf : f a = ∑ r : κ, a r • f (Pi.single r 1) := by
    conv_lhs => rw [← hsum]
    rw [map_sum]; simp only [map_smul]
  ext s; rw [hf, Finset.sum_apply]; simp [Matrix.vecMul, dotProduct, smul_eq_mul]

private theorem exists_isUnit_mul_eq_of_generatedBy_eq {K κ : Type*} [Field K] [Fintype κ]
    [DecidableEq κ] {n : ℕ} {M₁ M₂ : Matrix κ (Fin n) K} (h₁ : LinearIndependent K M₁.row)
    (h₂ : LinearIndependent K M₂.row) (hgen : M₂.generatedBy = M₁.generatedBy) :
    ∃ U : Matrix κ κ K, IsUnit U ∧ M₂ = U * M₁ := by
  have hG₁ : M₁.generatedBy.IsGeneratorMatrix M₁ := Matrix.isGeneratorMatrix_generatedBy M₁
  have hG₂ : M₁.generatedBy.IsGeneratorMatrix M₂ :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr hgen
  let e₁ := hG₁.encodingEquiv h₁
  let e₂ := hG₂.encodingEquiv h₂
  let φ : (κ → K) ≃ₗ[K] (κ → K) := e₂.trans e₁.symm
  let U : Matrix κ κ K := Matrix.of fun r ↦ φ.toLinearMap (Pi.single r 1)
  let V : Matrix κ κ K := Matrix.of fun r ↦ φ.symm.toLinearMap (Pi.single r 1)
  have hUV : U * V = 1 := by
    ext r s
    have hrow : Pi.single r (1 : K) ᵥ* (U * V) = Pi.single r 1 := by
      rw [← Matrix.vecMul_vecMul, vecMul_of_piSingle, vecMul_of_piSingle]
      exact φ.symm_apply_apply _
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun hrow s
  have hVU : V * U = 1 := by
    ext r s
    have hrow : Pi.single r (1 : K) ᵥ* (V * U) = Pi.single r 1 := by
      rw [← Matrix.vecMul_vecMul, vecMul_of_piSingle, vecMul_of_piSingle]
      exact φ.apply_symm_apply _
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun hrow s
  refine ⟨U, ⟨⟨U, V, hUV, hVU⟩, rfl⟩, ?_⟩
  ext r j
  have hrow : Pi.single r (1 : K) ᵥ* (U * M₁) = Pi.single r (1 : K) ᵥ* M₂ := by
    rw [← Matrix.vecMul_vecMul, vecMul_of_piSingle]
    have heq : (e₁ (φ (Pi.single r 1)) : Fin n → K) = (e₂ (Pi.single r 1) : Fin n → K) := by
      simp [φ]
    rw [hG₁.coe_encodingEquiv_apply h₁, hG₂.coe_encodingEquiv_apply h₂] at heq
    exact heq
  symm
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun hrow j

section SignedPermGalois

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- Every `signedPermMatrix K u σ` is fixed entrywise by `galoisAut F K i`. -/
@[simp] theorem map_signedPermMatrix {n : ℕ} (i : ZMod (Module.finrank F K)) (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) :
    (signedPermMatrix K u σ).map (galoisAut F K i) = signedPermMatrix K u σ := by
  ext l j
  simp only [Matrix.map_apply, signedPermMatrix_apply]
  split_ifs
  · exact map_intCast (galoisAut F K i) (u l : ℤ)
  · exact map_zero (galoisAut F K i)

/-- Right-multiplying `A` by `signedPermMatrix K u σ` leaves `galoisGram F K i` unchanged. -/
@[simp] theorem galoisGram_mul_signedPermMatrix {κ : Type*} {n : ℕ}
    (i : ZMod (Module.finrank F K)) (A : Matrix κ (Fin n) K) (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) :
    galoisGram F K i (A * signedPermMatrix K u σ) = galoisGram F K i A := by
  have hmap : (A * signedPermMatrix K u σ).map (galoisAut F K i) =
      A.map (galoisAut F K i) * signedPermMatrix K u σ := by
    rw [matrix_map_mul (galoisAut F K i), map_signedPermMatrix]
  rw [galoisGram_def, hmap, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (signedPermMatrix K u σ), signedPermMatrix_mul_transpose, Matrix.one_mul,
    ← galoisGram_def]

/-- `TauCeti.signedEquiv` preserves every Galois inner product `galoisInner F K i`. -/
@[simp] theorem galoisInner_signedEquiv {n : ℕ} (i : ZMod (Module.finrank F K)) (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) (x y : Fin n → K) :
    galoisInner F K i (TauCeti.signedEquiv u σ x) (TauCeti.signedEquiv u σ y) =
      galoisInner F K i x y := by
  simp only [galoisInner_def, TauCeti.signedEquiv_apply, map_mul, map_intCast]
  have hterm : ∀ j : Fin n,
      (u (σ.symm j) : K) * x (σ.symm j) *
          ((u (σ.symm j) : K) * galoisAut F K i (y (σ.symm j))) =
        x (σ.symm j) * galoisAut F K i (y (σ.symm j)) := fun j ↦ by
    calc
      (u (σ.symm j) : K) * x (σ.symm j) *
            ((u (σ.symm j) : K) * galoisAut F K i (y (σ.symm j))) =
          ((u (σ.symm j) : K) * (u (σ.symm j) : K)) *
            (x (σ.symm j) * galoisAut F K i (y (σ.symm j))) := by ring
      _ = x (σ.symm j) * galoisAut F K i (y (σ.symm j)) := by
        rw [units_int_cast_mul_self K (u (σ.symm j)), one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp σ.symm fun l ↦ x l * galoisAut F K i (y l)

/-- `galoisDualCode` commutes with `TauCeti.signedEquiv`. -/
theorem galoisDualCode_map_signedEquiv {n : ℕ} (i : ZMod (Module.finrank F K)) (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) (C : LinearCode K (Fin n)) :
    galoisDualCode F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap) =
      (galoisDualCode F K i C).map (TauCeti.signedEquiv u σ).toLinearMap := by
  ext y
  rw [mem_galoisDualCode_iff, Submodule.mem_map_equiv, mem_galoisDualCode_iff]
  have hy : TauCeti.signedEquiv u σ ((TauCeti.signedEquiv u σ).symm y) = y :=
    (TauCeti.signedEquiv u σ).apply_symm_apply y
  refine ⟨fun h x hx ↦ ?_, fun h x' hx' ↦ ?_⟩
  · rw [← galoisInner_signedEquiv F K i u σ x ((TauCeti.signedEquiv u σ).symm y), hy]
    exact h (TauCeti.signedEquiv u σ x) (Submodule.mem_map_of_mem hx)
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hx'
    change galoisInner F K i (TauCeti.signedEquiv u σ x) y = 0
    rw [← hy, galoisInner_signedEquiv F K i u σ x ((TauCeti.signedEquiv u σ).symm y)]
    exact h x hx

/-- `galoisHullCode` commutes with `TauCeti.signedEquiv`. -/
theorem galoisHullCode_map_signedEquiv {n : ℕ} (i : ZMod (Module.finrank F K)) (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) (C : LinearCode K (Fin n)) :
    galoisHullCode F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap) =
      (galoisHullCode F K i C).map (TauCeti.signedEquiv u σ).toLinearMap := by
  rw [galoisHullCode_def, galoisDualCode_map_signedEquiv,
    ← Submodule.map_inf _ (TauCeti.signedEquiv u σ).injective, ← galoisHullCode_def]

/-- `TauCeti.signedEquiv` preserves and reflects the `IsGaloisLCD` property. -/
@[simp] theorem isGaloisLCD_map_signedEquiv {n : ℕ} (i : ZMod (Module.finrank F K))
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) (C : LinearCode K (Fin n)) :
    IsGaloisLCD F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap) ↔ IsGaloisLCD F K i C := by
  rw [isGaloisLCD_iff_galoisHullCode_eq_bot, isGaloisLCD_iff_galoisHullCode_eq_bot,
    galoisHullCode_map_signedEquiv]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ by rw [h, Submodule.map_bot]⟩
  have hmem : TauCeti.signedEquiv u σ x ∈ (⊥ : LinearCode K (Fin n)) :=
    h ▸ Submodule.mem_map_of_mem hx
  exact (Submodule.mem_bot K).mpr
    ((TauCeti.signedEquiv u σ).map_eq_zero_iff.mp ((Submodule.mem_bot K).mp hmem))

/-- Left basis-change transformation law for `galoisGram`:
`galoisGram F K i (U * A) = U * galoisGram F K i A * (U.map (galoisAut F K i))ᵀ`. -/
theorem galoisGram_mul_left {κ₁ κ₂ : Type*} [Fintype κ₁] {n : ℕ} (i : ZMod (Module.finrank F K))
    (U : Matrix κ₂ κ₁ K) (A : Matrix κ₁ (Fin n) K) :
    galoisGram F K i (U * A) = U * galoisGram F K i A * (U.map (galoisAut F K i))ᵀ := by
  rw [galoisGram_def, matrix_map_mul (galoisAut F K i), Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc U, ← galoisGram_def]

/-- Determinant transformation law under square left multiplication:
`(galoisGram F K i (U * A)).det = (U.det * galoisAut F K i U.det) * (galoisGram F K i A).det`. -/
theorem det_galoisGram_mul_left {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (i : ZMod (Module.finrank F K)) (U : Matrix κ κ K) (A : Matrix κ (Fin n) K) :
    (galoisGram F K i (U * A)).det =
      (U.det * galoisAut F K i U.det) * (galoisGram F K i A).det := by
  rw [galoisGram_mul_left, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_map_ringEquiv]
  ring

/-- General row-type invariance of `quadraticChar K (galoisGram F K i ·).det` for full-row-rank
generator matrices of signed-permutation-equivalent codes over finite extensions of odd
characteristic. -/
theorem quadraticChar_det_galoisGram_eq_of_linearIndependent_of_signedEquiv [DecidableEq K]
    [Invertible (2 : K)] {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] {n : ℕ} (i : ZMod (Module.finrank F K)) {A : Matrix κ₁ (Fin n) K}
    {B : Matrix κ₂ (Fin n) K} (hA : LinearIndependent K A.row) (hB : LinearIndependent K B.row)
    {u : Fin n → ℤˣ} {σ : Equiv.Perm (Fin n)}
    (hgen : B.generatedBy = A.generatedBy.map (TauCeti.signedEquiv u σ).toLinearMap) :
    quadraticChar K (galoisGram F K i A).det = quadraticChar K (galoisGram F K i B).det := by
  let M₁ : Matrix κ₁ (Fin n) K := A * signedPermMatrix K u σ
  have hM₁_li : LinearIndependent K M₁.row := linearIndependent_row_mul_signedPermMatrix K hA u σ
  have hM₁_gen : M₁.generatedBy = B.generatedBy := by rw [generatedBy_mul_signedPermMatrix, hgen]
  have hcard : Fintype.card κ₂ = Fintype.card κ₁ := by
    have hc₁ : Module.finrank K M₁.generatedBy = Fintype.card κ₁ := by
      rw [M₁.generatedBy_eq_span_rows, finrank_span_eq_card hM₁_li]
    have hc₂ : Module.finrank K B.generatedBy = Fintype.card κ₂ := by
      rw [B.generatedBy_eq_span_rows, finrank_span_eq_card hB]
    rw [hM₁_gen] at hc₁
    exact hc₂.symm.trans hc₁
  let e : κ₂ ≃ κ₁ := Fintype.equivOfCardEq hcard
  let M₁' : Matrix κ₂ (Fin n) K := M₁.submatrix e id
  have hM₁'_li : LinearIndependent K M₁'.row := hM₁_li.comp e e.injective
  have hM₁'_gen : B.generatedBy = M₁'.generatedBy := by
    rw [Matrix.generatedBy_submatrix_rows_eq_of_surjective M₁ e e.surjective, hM₁_gen]
  obtain ⟨U, hU, hBM⟩ := exists_isUnit_mul_eq_of_generatedBy_eq hM₁'_li hB hM₁'_gen
  have hUdet : U.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hdetM₁' : (galoisGram F K i M₁').det = (galoisGram F K i A).det := by
    rw [galoisGram_submatrix_rows, Matrix.det_submatrix_equiv_self, galoisGram_mul_signedPermMatrix]
  rw [hBM, det_galoisGram_mul_left, map_mul, quadraticChar_mul_galoisAut F K i hUdet, one_mul,
    hdetM₁']

/-- If `A, B ∈ K^{k × n}` generate signed-permutation-equivalent codes over a finite field
extension `K / F` of odd characteristic, then
`quadraticChar K (galoisGram F K i A).det = quadraticChar K (galoisGram F K i B).det`. -/
theorem quadraticChar_det_galoisGram_eq_of_signedEquiv [DecidableEq K] [Invertible (2 : K)]
    {k n : ℕ} (i : ZMod (Module.finrank F K)) {A B : Matrix (Fin k) (Fin n) K}
    (heq : ∃ (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)),
      B.generatedBy = A.generatedBy.map (TauCeti.signedEquiv u σ).toLinearMap) :
    quadraticChar K (galoisGram F K i A).det = quadraticChar K (galoisGram F K i B).det := by
  obtain ⟨u, σ, hgen⟩ := heq
  have hli_iff : LinearIndependent K A.row ↔ LinearIndependent K B.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin k) = Module.finrank K (Submodule.span K (Set.range A.row)) ↔
      Fintype.card (Fin k) = Module.finrank K (Submodule.span K (Set.range B.row))
    rw [← A.generatedBy_eq_span_rows, ← B.generatedBy_eq_span_rows, hgen,
      LinearEquiv.finrank_map_eq]
  by_cases hA : LinearIndependent K A.row
  · exact quadraticChar_det_galoisGram_eq_of_linearIndependent_of_signedEquiv F K i hA
      (hli_iff.mp hA) hgen
  · have hdetA : (galoisGram F K i A).det = 0 :=
      not_not.mp fun hne ↦ hA ((det_galoisGram_ne_zero_iff F K i A).mp hne).1
    have hdetB : (galoisGram F K i B).det = 0 :=
      not_not.mp fun hne ↦ (mt hli_iff.mpr hA) ((det_galoisGram_ne_zero_iff F K i B).mp hne).1
    rw [hdetA, hdetB]

/-- For a full-row-rank generator matrix `A` of a Galois LCD code with respect to `ϕ_i`,
`quadraticChar K (galoisGram F K i A).det` lies in `{1, -1}`. -/
theorem quadraticChar_det_galoisGram_dichotomy [DecidableEq K] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {n : ℕ} (i : ZMod (Module.finrank F K)) {A : Matrix κ (Fin n) K}
    (hA : LinearIndependent K A.row) (hLCD : IsGaloisLCD F K i A.generatedBy) :
    quadraticChar K (galoisGram F K i A).det = 1 ∨
      quadraticChar K (galoisGram F K i A).det = -1 :=
  quadraticChar_dichotomy ((det_galoisGram_ne_zero_iff F K i A).mpr ⟨hA, hLCD⟩)

end SignedPermGalois

/-! ### 4. Galois Dehulling (`DehullGalois`) -/

section GaloisDehull

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- A subcode `T ≤ K^n` is a *Galois LCD complement* of `C` with respect to `ϕ_i` when `T ≤ C`,
`Disjoint (galoisHullCode F K i C) T`, and `galoisHullCode F K i C ⊔ T = C`. -/
def IsGaloisLCDComplement {n : ℕ} (i : ZMod (Module.finrank F K))
    (C T : LinearCode K (Fin n)) : Prop :=
  T ≤ C ∧ Disjoint (galoisHullCode F K i C) T ∧ galoisHullCode F K i C ⊔ T = C

/-- Explicit unfolding of `IsGaloisLCDComplement`. -/
theorem isGaloisLCDComplement_def {n : ℕ} (i : ZMod (Module.finrank F K))
    (C T : LinearCode K (Fin n)) :
    IsGaloisLCDComplement F K i C T ↔
      T ≤ C ∧ Disjoint (galoisHullCode F K i C) T ∧ galoisHullCode F K i C ⊔ T = C :=
  Iff.rfl

/-- Every Galois LCD complement `T` of `C` has dimension
`Module.finrank K C - Module.finrank K (galoisHullCode F K i C)`. -/
theorem IsGaloisLCDComplement.finrank_eq {n : ℕ} {i : ZMod (Module.finrank F K)}
    {C T : LinearCode K (Fin n)} (hT : IsGaloisLCDComplement F K i C T) :
    Module.finrank K T = Module.finrank K C - Module.finrank K (galoisHullCode F K i C) := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (galoisHullCode F K i C) T
  rw [hT.2.2, disjoint_iff.mp hT.2.1, finrank_bot, add_zero] at hsum
  omega

/-- Under the hull-symmetry condition `galoisHullCode F K i C = galoisHullCode F K (-i) C`, every
Galois LCD complement `T` of `C` is Galois LCD with respect to `ϕ_i`. -/
theorem IsGaloisLCDComplement.isGaloisLCD {n : ℕ} {i : ZMod (Module.finrank F K)}
    {C T : LinearCode K (Fin n)}
    (hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C)
    (hT : IsGaloisLCDComplement F K i C T) :
    IsGaloisLCD F K i T := by
  rw [isGaloisLCD_iff_galoisHullCode_eq_bot, eq_bot_iff]
  intro x hx
  rcases (mem_galoisHullCode_iff F K i T x).mp hx with ⟨hxT, hx_orthT⟩
  have hxC : x ∈ C := hT.1 hxT
  have hxH : x ∈ galoisHullCode F K i C := by
    rw [mem_galoisHullCode_iff]
    refine ⟨hxC, fun y hy ↦ ?_⟩
    rw [← hT.2.2, Submodule.mem_sup] at hy
    rcases hy with ⟨h, hhH, t, htT, rfl⟩
    have horth_xh : galoisInner F K (-i) x h = 0 :=
      (mem_galoisHullCode_iff F K (-i) C h).mp (hSym ▸ hhH) |>.2 x hxC
    have horth_hx : galoisInner F K i h x = 0 := by
      rw [galoisInner_conj_symm, horth_xh, map_zero]
    rw [galoisInner_add_left, horth_hx, hx_orthT t htT, add_zero]
  exact hT.2.1.le_bot ⟨hxH, hxT⟩

private theorem finrank_quotient_hullGaloisMatrix {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    Module.finrank K
      (A.generatedBy ⧸
        (hullGaloisMatrix F K A i).generatedBy.comap A.generatedBy.subtype) =
      Module.finrank K A.generatedBy -
        Module.finrank K (galoisHullCode F K i A.generatedBy) := by
  set C := A.generatedBy
  set H_sub : Submodule K C := (hullGaloisMatrix F K A i).generatedBy.comap C.subtype
  have hle : (hullGaloisMatrix F K A i).generatedBy ≤ C := by
    rw [hullGaloisMatrix_generatedBy, galoisHullCode_def]; exact inf_le_left
  have hmap : H_sub.map C.subtype = (hullGaloisMatrix F K A i).generatedBy := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
  have hfinH : Module.finrank K H_sub = Module.finrank K (galoisHullCode F K i C) := by
    rw [← hullGaloisMatrix_generatedBy, ← hmap]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective C.subtype C.injective_subtype H_sub)
  have hle_fin : Module.finrank K H_sub ≤ Module.finrank K C := Submodule.finrank_le H_sub
  have hquot := Submodule.finrank_quotient_add_finrank H_sub
  omega

/-- Deterministic quotient-lifting matrix `T` produced by `DehullGalois(A, i)`, lifting the
canonical basis of `A.generatedBy ⧸ (hullGaloisMatrix F K A i).generatedBy` back to
`A.generatedBy`. -/
def dehullGaloisMatrix {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    Matrix (Fin (Module.finrank K A.generatedBy -
      Module.finrank K (galoisHullCode F K i A.generatedBy))) (Fin n) K :=
  let H_sub : Submodule K A.generatedBy :=
    (hullGaloisMatrix F K A i).generatedBy.comap A.generatedBy.subtype
  let V := Module.finBasisOfFinrankEq K (A.generatedBy ⧸ H_sub)
    (finrank_quotient_hullGaloisMatrix F K A i)
  Matrix.of fun r ↦ (((Submodule.Quotient.mk_surjective H_sub (V r)).choose : A.generatedBy) :
    Fin n → K)

/-- Deterministic dehulling pair `DehullGalois(A, i) = (T, H)` returning both the lifted quotient
basis matrix `dehullGaloisMatrix F K A i` and the Galois hull generator matrix
`hullGaloisMatrix F K A i`. -/
def dehullGaloisMatrices {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    Matrix (Fin (Module.finrank K A.generatedBy -
      Module.finrank K (galoisHullCode F K i A.generatedBy))) (Fin n) K ×
      Matrix (Fin (Module.finrank K
        (Matrix.fromRows (dualMatrix A) (A.map (galoisAut F K (-i)))).checkedBy)) (Fin n) K :=
  (dehullGaloisMatrix F K A i, hullGaloisMatrix F K A i)

/-- Explicit unfolding of `dehullGaloisMatrices` as `(dehullGaloisMatrix, hullGaloisMatrix)`. -/
theorem dehullGaloisMatrices_def {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    dehullGaloisMatrices F K A i = (dehullGaloisMatrix F K A i, hullGaloisMatrix F K A i) := by
  rfl

/-- The rows of `dehullGaloisMatrix F K A i` are linearly independent over `K`. -/
theorem linearIndependent_dehullGaloisMatrix_row {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    LinearIndependent K (dehullGaloisMatrix F K A i).row := by
  set C := A.generatedBy
  set H_sub : Submodule K C := (hullGaloisMatrix F K A i).generatedBy.comap C.subtype
  set V := Module.finBasisOfFinrankEq K (C ⧸ H_sub) (finrank_quotient_hullGaloisMatrix F K A i)
  set liftVec := fun r ↦ (Submodule.Quotient.mk_surjective H_sub (V r)).choose
  have hmk : ∀ r, H_sub.mkQ (liftVec r) = V r :=
    fun r ↦ (Submodule.Quotient.mk_surjective H_sub (V r)).choose_spec
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hC0 : ∑ r, c r • liftVec r = 0 :=
    Subtype.ext (by simpa [dehullGaloisMatrix, liftVec] using hc)
  have hQ0 : ∑ r, c r • V r = 0 := by
    calc
      ∑ r, c r • V r = ∑ r, c r • H_sub.mkQ (liftVec r) := by simp_rw [hmk]
      _ = H_sub.mkQ (∑ r, c r • liftVec r) := by simp [map_sum, map_smul]
      _ = 0 := by rw [hC0, map_zero]
  exact Fintype.linearIndependent_iff.mp V.linearIndependent c hQ0

/-- `(dehullGaloisMatrix F K A i).generatedBy` is a Galois LCD complement of `A.generatedBy`. -/
theorem isGaloisLCDComplement_dehullGaloisMatrix {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    IsGaloisLCDComplement F K i A.generatedBy (dehullGaloisMatrix F K A i).generatedBy := by
  set C := A.generatedBy
  set T := dehullGaloisMatrix F K A i
  set H_sub : Submodule K C := (hullGaloisMatrix F K A i).generatedBy.comap C.subtype
  set V := Module.finBasisOfFinrankEq K (C ⧸ H_sub) (finrank_quotient_hullGaloisMatrix F K A i)
  set liftVec := fun r ↦ (Submodule.Quotient.mk_surjective H_sub (V r)).choose
  have hmk : ∀ r, H_sub.mkQ (liftVec r) = V r :=
    fun r ↦ (Submodule.Quotient.mk_surjective H_sub (V r)).choose_spec
  have hT_le : T.generatedBy ≤ C := Matrix.generatedBy_le_iff.mpr fun r ↦ (liftVec r).2
  have hdisj : Disjoint (galoisHullCode F K i C) T.generatedBy := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxH, hxT⟩
    obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp hxT
    let xC : C := ∑ r, c r • liftVec r
    have hxC_val : (xC : Fin n → K) = c ᵥ* T := by
      ext j; simp [xC, Matrix.vecMul, dotProduct, T, dehullGaloisMatrix, liftVec, smul_eq_mul]
    have hxC_mem : xC ∈ H_sub := by
      rw [Submodule.mem_comap, Submodule.coe_subtype, hxC_val, hullGaloisMatrix_generatedBy]
      exact hxH
    have hQ0 : ∑ r, c r • V r = 0 := by
      calc
        ∑ r, c r • V r = ∑ r, c r • H_sub.mkQ (liftVec r) := by simp_rw [hmk]
        _ = H_sub.mkQ xC := by simp [xC, map_sum, map_smul]
        _ = 0 := (Submodule.Quotient.mk_eq_zero H_sub).mpr hxC_mem
    have hc_eq : c = 0 := funext (Fintype.linearIndependent_iff.mp V.linearIndependent c hQ0)
    rw [hc_eq, Matrix.zero_vecMul]; exact zero_mem _
  refine ⟨hT_le, hdisj, ?_⟩
  have hH_le : galoisHullCode F K i C ≤ C := by rw [galoisHullCode_def]; exact inf_le_left
  apply Submodule.eq_of_le_of_finrank_eq (sup_le hH_le hT_le)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (galoisHullCode F K i C) T.generatedBy
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsum
  have hfinT : Module.finrank K T.generatedBy =
      Module.finrank K C - Module.finrank K (galoisHullCode F K i C) := by
    rw [T.generatedBy_eq_span_rows,
      finrank_span_eq_card (linearIndependent_dehullGaloisMatrix_row F K A i), Fintype.card_fin]
  have hle_fin : Module.finrank K (galoisHullCode F K i C) ≤ Module.finrank K C :=
    Submodule.finrank_mono hH_le
  omega

/-- Direct-sum decomposition `A.generatedBy = H.generatedBy ⊔ T.generatedBy` for
`(T, H) = dehullGaloisMatrices F K A i`. -/
theorem generatedBy_eq_sup_dehullGaloisMatrices {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    A.generatedBy =
      (dehullGaloisMatrices F K A i).2.generatedBy ⊔
        (dehullGaloisMatrices F K A i).1.generatedBy := by
  rw [dehullGaloisMatrices_def, hullGaloisMatrix_generatedBy]
  exact (isGaloisLCDComplement_dehullGaloisMatrix F K A i).2.2.symm

/-- Under the hull-symmetry condition
`galoisHullCode F K i A.generatedBy = galoisHullCode F K (-i) A.generatedBy`, the matrix
`T = (dehullGaloisMatrices F K A i).1` produced by `DehullGalois` generates a Galois LCD code with
respect to `ϕ_i`. -/
theorem isGaloisLCD_dehullGaloisMatrix {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K))
    (hSym : galoisHullCode F K i A.generatedBy = galoisHullCode F K (-i) A.generatedBy) :
    IsGaloisLCD F K i (dehullGaloisMatrix F K A i).generatedBy :=
  (isGaloisLCDComplement_dehullGaloisMatrix F K A i).isGaloisLCD F K hSym

end GaloisDehull

/-! ### 5. Galois Square Classes, Computation, and Signed-Permutation Invariance -/

private def canonicalBasisMatrix {K : Type*} [Field K] {n : ℕ} (C : LinearCode K (Fin n)) :
    Matrix (Fin (Module.finrank K C)) (Fin n) K :=
  Matrix.of fun r ↦ (Module.finBasis K C r : Fin n → K)

private theorem canonicalBasisMatrix_generatedBy {K : Type*} [Field K] {n : ℕ}
    (C : LinearCode K (Fin n)) : (canonicalBasisMatrix C).generatedBy = C :=
  (TauCeti.LinearCode.isGeneratorMatrix_def C _).mp
    (TauCeti.LinearCode.isGeneratorMatrix_of_basis (Module.finBasis K C))

private theorem isGaloisLCDComplement_canonicalBasisMatrix {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [Algebra F K] {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    IsGaloisLCDComplement F K i C
      (dehullGaloisMatrix F K (canonicalBasisMatrix C) i).generatedBy := by
  have h : ∀ {D T : LinearCode K (Fin n)}, D = C →
      IsGaloisLCDComplement F K i D T → IsGaloisLCDComplement F K i C T := by
    rintro _ _ rfl h; exact h
  exact h (canonicalBasisMatrix_generatedBy C)
    (isGaloisLCDComplement_dehullGaloisMatrix F K (canonicalBasisMatrix C) i)

section GaloisSquareClass

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The *Galois square class* `χ_{C, ϕ_i} ∈ ℤ` of a linear code `C ≤ K^n` with respect to `ϕ_i`:
equal to `1` when `C` is `ϕ_i`-self-orthogonal (`galoisHullCode F K i C = C`), and otherwise equal
to `quadraticChar K (galoisGram F K i T_mat).det` on the Galois LCD complement matrix `T_mat`
obtained by dehulling the canonical basis matrix of `C`. -/
def galoisSquareClass {n : ℕ} (i : ZMod (Module.finrank F K)) (C : LinearCode K (Fin n)) : ℤ :=
  let _ : DecidableEq K := Classical.decEq K
  if galoisHullCode F K i C = C then 1
  else quadraticChar K (galoisGram F K i (dehullGaloisMatrix F K (canonicalBasisMatrix C) i)).det

/-- Explicit unfolding of `galoisSquareClass` under any `[DecidableEq K]` instance. -/
theorem galoisSquareClass_def [DecidableEq K] {n : ℕ} (i : ZMod (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    galoisSquareClass F K i C =
      let A₀ : Matrix (Fin (Module.finrank K C)) (Fin n) K :=
        Matrix.of fun r ↦ (Module.finBasis K C r : Fin n → K)
      if galoisHullCode F K i C = C then 1
      else quadraticChar K (galoisGram F K i (dehullGaloisMatrix F K A₀ i)).det := by
  classical
  rw [galoisSquareClass.eq_def]
  dsimp only [canonicalBasisMatrix]
  split_ifs with h
  · rfl
  · simp only [quadraticChar_apply, quadraticCharFun]
    split_ifs <;> first | rfl | contradiction

/-- When `galoisHullCode F K i C = C` (`h = k`), `galoisSquareClass F K i C = 1`. -/
@[simp] theorem galoisSquareClass_of_galoisHullCode_eq {n : ℕ} (i : ZMod (Module.finrank F K))
    {C : LinearCode K (Fin n)} (hC : galoisHullCode F K i C = C) :
    galoisSquareClass F K i C = 1 := by
  rw [galoisSquareClass.eq_def]; simp only [hC, ↓reduceIte]

/-- **Complement and basis independence of the skewed Gram character**: under
`hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C` in odd characteristic, any two Galois
LCD complements `T₁, T₂` of `C` and any full-row-rank generator matrices `G₁, G₂` of `T₁, T₂` yield
the same quadratic character `quadraticChar K (galoisGram F K i G₁).det =
quadraticChar K (galoisGram F K i G₂).det`. -/
theorem quadraticChar_det_galoisGram_eq_of_isGaloisLCDComplement [DecidableEq K]
    [Invertible (2 : K)] {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] {n : ℕ} {i : ZMod (Module.finrank F K)} {C T₁ T₂ : LinearCode K (Fin n)}
    (hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C)
    (hT₁ : IsGaloisLCDComplement F K i C T₁) (hT₂ : IsGaloisLCDComplement F K i C T₂)
    {G₁ : Matrix κ₁ (Fin n) K} {G₂ : Matrix κ₂ (Fin n) K}
    (hli₁ : LinearIndependent K G₁.row) (hgen₁ : G₁.generatedBy = T₁)
    (hli₂ : LinearIndependent K G₂.row) (hgen₂ : G₂.generatedBy = T₂) :
    quadraticChar K (galoisGram F K i G₁).det = quadraticChar K (galoisGram F K i G₂).det := by
  have hdecomp : ∀ r : κ₂, ∃ h ∈ galoisHullCode F K i C, ∃ t ∈ T₁, G₂.row r = h + t := fun r ↦ by
    have hrC : G₂.row r ∈ galoisHullCode F K i C ⊔ T₁ := by
      rw [hT₁.2.2]; exact hT₂.1 (hgen₂ ▸ G₂.row_mem_generatedBy r)
    rcases Submodule.mem_sup.mp hrC with ⟨y, hy, z, hz, hyz⟩
    exact ⟨y, hy, z, hz, hyz.symm⟩
  choose h hhH t htT₁ hrow_eq using hdecomp
  let G₁' : Matrix κ₂ (Fin n) K := Matrix.of t
  have hgram : galoisGram F K i G₂ = galoisGram F K i G₁' := by
    ext r s
    have hh_rC : h r ∈ C := (mem_galoisHullCode_iff F K i C (h r)).mp (hhH r) |>.1
    have horth_ths : galoisInner F K i (t r) (h s) = 0 :=
      (mem_galoisHullCode_iff F K i C (h s)).mp (hhH s) |>.2 (t r) (hT₁.1 (htT₁ r))
    have horth_hhs : galoisInner F K i (h r) (h s) = 0 :=
      (mem_galoisHullCode_iff F K i C (h s)).mp (hhH s) |>.2 (h r) hh_rC
    have horth_ts_hr : galoisInner F K (-i) (t s) (h r) = 0 :=
      (mem_galoisHullCode_iff F K (-i) C (h r)).mp (hSym ▸ hhH r) |>.2 (t s) (hT₁.1 (htT₁ s))
    have horth_hr_ts : galoisInner F K i (h r) (t s) = 0 := by
      rw [galoisInner_conj_symm, horth_ts_hr, map_zero]
    rw [galoisGram_apply, galoisGram_apply, hrow_eq r, hrow_eq s, galoisInner_add_left,
      galoisInner_add_right, galoisInner_add_right, horth_hhs, horth_hr_ts, horth_ths]
    simp [G₁']
  have hG₁'_li : LinearIndependent K G₁'.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsumG₂ : ∑ r, c r • G₂.row r = ∑ r, c r • h r := by
      have hsplit : ∑ r, c r • G₂.row r = ∑ r, c r • h r + ∑ r, c r • G₁'.row r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hrow_eq r, smul_add]; rfl
      rw [hsplit, hc, add_zero]
    have hmemH : ∑ r, c r • G₂.row r ∈ galoisHullCode F K i C :=
      hsumG₂ ▸ Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (c r) (hhH r)
    have hmemT₂ : ∑ r, c r • G₂.row r ∈ T₂ := by
      rw [← hgen₂, G₂.generatedBy_eq_span_rows]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ (c r) (Submodule.subset_span ⟨r, rfl⟩)
    exact Fintype.linearIndependent_iff.mp hli₂ c (hT₂.2.1.le_bot ⟨hmemH, hmemT₂⟩)
  have hG₁'_gen : G₁'.generatedBy = T₁ := by
    apply Submodule.eq_of_le_of_finrank_eq ((Matrix.generatedBy_le_iff (G := G₁')).mpr htT₁)
    have hc₂ : Fintype.card κ₂ = Module.finrank K T₂ := by
      rw [← hgen₂, G₂.generatedBy_eq_span_rows, finrank_span_eq_card hli₂]
    rw [G₁'.generatedBy_eq_span_rows, finrank_span_eq_card hG₁'_li, hc₂,
      hT₂.finrank_eq F K, ← hT₁.finrank_eq F K]
  have hsign1 : G₁'.generatedBy =
      G₁.generatedBy.map (TauCeti.signedEquiv 1 (Equiv.refl (Fin n))).toLinearMap := by
    rw [TauCeti.signedEquiv_one, Equiv.refl_symm, LinearEquiv.funCongrLeft_id,
      LinearEquiv.refl_toLinearMap, Submodule.map_id, hG₁'_gen, hgen₁]
  rw [hgram]
  exact quadraticChar_det_galoisGram_eq_of_linearIndependent_of_signedEquiv F K i hli₁ hG₁'_li
    hsign1

/-- **Well-definedness of `galoisSquareClass`**: under
`hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C` in odd characteristic, for *every*
Galois LCD complement `T` of `C` and *every* full-row-rank generator matrix `T_mat` of `T`,
`quadraticChar K (galoisGram F K i T_mat).det = galoisSquareClass F K i C`. -/
theorem quadraticChar_det_galoisGram_eq_galoisSquareClass [DecidableEq K] [Invertible (2 : K)]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} {i : ZMod (Module.finrank F K)}
    {C T : LinearCode K (Fin n)} (hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C)
    (hT : IsGaloisLCDComplement F K i C T) {T_mat : Matrix κ (Fin n) K}
    (hli : LinearIndependent K T_mat.row) (hgen : T_mat.generatedBy = T) :
    quadraticChar K (galoisGram F K i T_mat).det = galoisSquareClass F K i C := by
  rw [galoisSquareClass_def]; dsimp only
  change quadraticChar K (galoisGram F K i T_mat).det =
    if galoisHullCode F K i C = C then 1
    else quadraticChar K (galoisGram F K i (dehullGaloisMatrix F K (canonicalBasisMatrix C) i)).det
  split_ifs with hHC
  · have hT_bot : T = ⊥ := le_bot_iff.mp (hT.2.1 (hHC.symm ▸ hT.1) le_rfl)
    have hcard0 : Fintype.card κ = 0 := by
      have hc : Fintype.card κ = Module.finrank K T := by
        rw [← hgen, T_mat.generatedBy_eq_span_rows, finrank_span_eq_card hli]
      rwa [hT_bot, finrank_bot] at hc
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard0
    rw [Matrix.det_isEmpty, map_one]
  · exact (quadraticChar_det_galoisGram_eq_of_isGaloisLCDComplement F K hSym
      (isGaloisLCDComplement_canonicalBasisMatrix i C) hT
      (linearIndependent_dehullGaloisMatrix_row F K (canonicalBasisMatrix C) i) rfl hli hgen).symm

/-- For a Galois LCD code `C = A.generatedBy` with full-row-rank generator matrix `A` in odd
characteristic, `galoisSquareClass F K i A.generatedBy` equals
`quadraticChar K (galoisGram F K i A).det`. -/
theorem galoisSquareClass_of_isGaloisLCD [DecidableEq K] [Invertible (2 : K)]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (i : ZMod (Module.finrank F K))
    {A : Matrix κ (Fin n) K} (hA : LinearIndependent K A.row)
    (hLCD : IsGaloisLCD F K i A.generatedBy) :
    galoisSquareClass F K i A.generatedBy = quadraticChar K (galoisGram F K i A).det := by
  have hH_bot : galoisHullCode F K i A.generatedBy = ⊥ :=
    (isGaloisLCD_iff_galoisHullCode_eq_bot F K i A.generatedBy).mp hLCD
  have hH_neg_bot : galoisHullCode F K (-i) A.generatedBy = ⊥ :=
    (isGaloisLCD_iff_galoisHullCode_eq_bot F K (-i) A.generatedBy).mp
      ((isGaloisLCD_neg_iff F K i A.generatedBy).mpr hLCD)
  have hCompl : IsGaloisLCDComplement F K i A.generatedBy A.generatedBy :=
    ⟨le_rfl, hH_bot ▸ disjoint_bot_left, by rw [hH_bot, bot_sup_eq]⟩
  exact (quadraticChar_det_galoisGram_eq_galoisSquareClass F K (hH_bot.trans hH_neg_bot.symm)
    hCompl hA rfl).symm

/-- Under `hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C`,
`galoisSquareClass F K i C` is always `1` or `-1` (never `0`). -/
theorem galoisSquareClass_eq_one_or_neg_one {n : ℕ}
    {i : ZMod (Module.finrank F K)} {C : LinearCode K (Fin n)}
    (hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C) :
    galoisSquareClass F K i C = 1 ∨ galoisSquareClass F K i C = -1 := by
  classical
  rw [galoisSquareClass_def]; dsimp only
  change (if galoisHullCode F K i C = C then 1
    else quadraticChar K
      (galoisGram F K i (dehullGaloisMatrix F K (canonicalBasisMatrix C) i)).det) = 1 ∨ _
  split_ifs with hHC
  · exact Or.inl rfl
  · have hSymA₀ : galoisHullCode F K i (canonicalBasisMatrix C).generatedBy =
        galoisHullCode F K (-i) (canonicalBasisMatrix C).generatedBy := by
      rw [canonicalBasisMatrix_generatedBy, hSym]
    exact quadraticChar_det_galoisGram_dichotomy F K i
      (linearIndependent_dehullGaloisMatrix_row F K (canonicalBasisMatrix C) i)
      (isGaloisLCD_dehullGaloisMatrix F K (canonicalBasisMatrix C) i hSymA₀)

/-- Deterministic matrix procedure computing the Galois square class `χ^{ϕ_i}(A)` directly from any
generator matrix `A` via `dehullGaloisMatrices F K A i`. -/
def galoisSquareClassOfMatrix {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) : ℤ :=
  let _ : DecidableEq K := Classical.decEq K
  let TH := dehullGaloisMatrices F K A i
  if TH.2.generatedBy = A.generatedBy then 1
  else quadraticChar K (galoisGram F K i TH.1).det

/-- Explicit unfolding of `galoisSquareClassOfMatrix` under any `[DecidableEq K]` instance. -/
theorem galoisSquareClassOfMatrix_def [DecidableEq K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (i : ZMod (Module.finrank F K)) :
    galoisSquareClassOfMatrix F K A i =
      let TH := dehullGaloisMatrices F K A i
      if TH.2.generatedBy = A.generatedBy then 1
      else quadraticChar K (galoisGram F K i TH.1).det := by
  classical
  rw [galoisSquareClassOfMatrix.eq_def]; dsimp only
  split_ifs with h
  · rfl
  · simp only [quadraticChar_apply, quadraticCharFun]; split_ifs <;> rfl

/-- Correctness of matrix computation: for any generator matrix `A` of `C = A.generatedBy` and any
admissible index `i` satisfying `galoisHullCode F K i A.generatedBy =
galoisHullCode F K (-i) A.generatedBy` in odd characteristic,
`galoisSquareClassOfMatrix F K A i = galoisSquareClass F K i A.generatedBy`. -/
theorem galoisSquareClassOfMatrix_eq_galoisSquareClass [Invertible (2 : K)] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (i : ZMod (Module.finrank F K))
    (hSym : galoisHullCode F K i A.generatedBy = galoisHullCode F K (-i) A.generatedBy) :
    galoisSquareClassOfMatrix F K A i = galoisSquareClass F K i A.generatedBy := by
  classical
  rw [galoisSquareClassOfMatrix_def, dehullGaloisMatrices_def]; dsimp only
  rw [hullGaloisMatrix_generatedBy]
  split_ifs with hHC
  · exact (galoisSquareClass_of_galoisHullCode_eq F K i hHC).symm
  · exact quadraticChar_det_galoisGram_eq_galoisSquareClass F K hSym
      (isGaloisLCDComplement_dehullGaloisMatrix F K A i)
      (linearIndependent_dehullGaloisMatrix_row F K A i) rfl

/-- Signed coordinate transformations preserve and reflect the hull-symmetry condition
`galoisHullCode F K i C = galoisHullCode F K (-i) C`. -/
theorem galoisHullCode_sym_iff_map_signedEquiv {n : ℕ} (i : ZMod (Module.finrank F K))
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) (C : LinearCode K (Fin n)) :
    galoisHullCode F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap) =
        galoisHullCode F K (-i) (C.map (TauCeti.signedEquiv u σ).toLinearMap) ↔
      galoisHullCode F K i C = galoisHullCode F K (-i) C := by
  rw [galoisHullCode_map_signedEquiv, galoisHullCode_map_signedEquiv]
  exact (Submodule.map_injective_of_injective (TauCeti.signedEquiv u σ).injective).eq_iff

/-- Signed coordinate transformations carry Galois LCD complements of `C` to Galois LCD complements
of `C.map (TauCeti.signedEquiv u σ)`. -/
theorem isGaloisLCDComplement_map_signedEquiv {n : ℕ} (i : ZMod (Module.finrank F K))
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) {C T : LinearCode K (Fin n)}
    (hT : IsGaloisLCDComplement F K i C T) :
    IsGaloisLCDComplement F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap)
      (T.map (TauCeti.signedEquiv u σ).toLinearMap) := by
  refine ⟨Submodule.map_mono hT.1, ?_, ?_⟩
  · rw [disjoint_iff, galoisHullCode_map_signedEquiv,
      ← Submodule.map_inf _ (TauCeti.signedEquiv u σ).injective,
      disjoint_iff.mp hT.2.1, Submodule.map_bot]
  · rw [galoisHullCode_map_signedEquiv, ← Submodule.map_sup, hT.2.2]

/-- **Signed-permutation invariance of `galoisSquareClass`**: under
`hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C` in odd characteristic,
`galoisSquareClass F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap) =
galoisSquareClass F K i C`. -/
theorem galoisSquareClass_map_signedEquiv [Invertible (2 : K)] {n : ℕ}
    {i : ZMod (Module.finrank F K)} (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n))
    {C : LinearCode K (Fin n)} (hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C) :
    galoisSquareClass F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap) =
      galoisSquareClass F K i C := by
  classical
  let T_mat := dehullGaloisMatrix F K (canonicalBasisMatrix C) i
  have hT_li : LinearIndependent K T_mat.row :=
    linearIndependent_dehullGaloisMatrix_row F K (canonicalBasisMatrix C) i
  have hT_compl : IsGaloisLCDComplement F K i C T_mat.generatedBy :=
    isGaloisLCDComplement_canonicalBasisMatrix i C
  let T_mat' := T_mat * signedPermMatrix K u σ
  have hT'_li : LinearIndependent K T_mat'.row :=
    linearIndependent_row_mul_signedPermMatrix K hT_li u σ
  have hT'_compl : IsGaloisLCDComplement F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap)
      T_mat'.generatedBy := by
    rw [generatedBy_mul_signedPermMatrix]
    exact isGaloisLCDComplement_map_signedEquiv F K i u σ hT_compl
  have hSym' : galoisHullCode F K i (C.map (TauCeti.signedEquiv u σ).toLinearMap) =
      galoisHullCode F K (-i) (C.map (TauCeti.signedEquiv u σ).toLinearMap) :=
    (galoisHullCode_sym_iff_map_signedEquiv F K i u σ C).mpr hSym
  rw [← quadraticChar_det_galoisGram_eq_galoisSquareClass F K hSym' hT'_compl hT'_li rfl,
    ← quadraticChar_det_galoisGram_eq_galoisSquareClass F K hSym hT_compl hT_li rfl,
    galoisGram_mul_signedPermMatrix]

/-- Permutation equivalence (`TauCeti.IsPermutationEquivalent`) preserves `galoisSquareClass` under
the hull-symmetry condition in odd characteristic. -/
theorem galoisSquareClass_eq_of_isPermutationEquivalent [Invertible (2 : K)] {n : ℕ}
    {i : ZMod (Module.finrank F K)} {C D : LinearCode K (Fin n)}
    (hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C)
    (hperm : TauCeti.IsPermutationEquivalent C D) :
    galoisSquareClass F K i C = galoisSquareClass F K i D := by
  obtain ⟨σ, rfl⟩ := TauCeti.isPermutationEquivalent_iff.mp hperm
  rw [← TauCeti.signedEquiv_one σ]
  exact (galoisSquareClass_map_signedEquiv F K 1 σ hSym).symm

/-- Matrix-level invariance of `galoisSquareClassOfMatrix` under signed permutation equivalence:
if `A, B ∈ K^{k × n}` generate signed-permutation-equivalent codes and `i` is admissible for `A`,
then `i` is admissible for `B`, `galoisSquareClassOfMatrix F K A i =
galoisSquareClassOfMatrix F K B i`, and this common value lies in `{1, -1}`. -/
theorem galoisSquareClassOfMatrix_eq_of_signedEquiv [Invertible (2 : K)] {k n : ℕ}
    (i : ZMod (Module.finrank F K)) {A B : Matrix (Fin k) (Fin n) K}
    (hSym : galoisHullCode F K i A.generatedBy = galoisHullCode F K (-i) A.generatedBy)
    (heq : ∃ (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)),
      B.generatedBy = A.generatedBy.map (TauCeti.signedEquiv u σ).toLinearMap) :
    galoisHullCode F K i B.generatedBy = galoisHullCode F K (-i) B.generatedBy ∧
      galoisSquareClassOfMatrix F K A i = galoisSquareClassOfMatrix F K B i ∧
      (galoisSquareClassOfMatrix F K A i = 1 ∨ galoisSquareClassOfMatrix F K A i = -1) := by
  obtain ⟨u, σ, hgen⟩ := heq
  have hSymB : galoisHullCode F K i B.generatedBy = galoisHullCode F K (-i) B.generatedBy := by
    rw [hgen]; exact (galoisHullCode_sym_iff_map_signedEquiv F K i u σ A.generatedBy).mpr hSym
  refine ⟨hSymB, ?_, ?_⟩
  · rw [galoisSquareClassOfMatrix_eq_galoisSquareClass F K A i hSym,
      galoisSquareClassOfMatrix_eq_galoisSquareClass F K B i hSymB, hgen,
      galoisSquareClass_map_signedEquiv F K u σ hSym]
  · rw [galoisSquareClassOfMatrix_eq_galoisSquareClass F K A i hSym]
    exact galoisSquareClass_eq_one_or_neg_one F K hSym

end GaloisSquareClass

/-! ### 6. Conjugate-Index Symmetry and Hermitian Constancy -/

/-- When `Module.finrank F K` is even, the Hermitian index
`((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K))` equals its own negation. -/
theorem neg_half_finrank_eq_self (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hd : Even (Module.finrank F K)) :
    -(((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K))) =
      ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K)) := by
  refine neg_eq_iff_add_eq_zero.mpr ?_
  obtain ⟨m, hm⟩ := hd
  have hsum : Module.finrank F K / 2 + Module.finrank F K / 2 = Module.finrank F K := by omega
  rw [← Nat.cast_add, hsum, ZMod.natCast_self]

section SymmetryAndHermitian

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- **Symmetry of Galois square classes**: for every linear code `C ≤ K^n` over a finite field
extension of odd characteristic, if `galoisHullCode F K i C = galoisHullCode F K (-i) C`, then
`galoisSquareClass F K i C = galoisSquareClass F K (-i) C`. -/
theorem galoisSquareClass_neg [Invertible (2 : K)] {n : ℕ} {i : ZMod (Module.finrank F K)}
    {C : LinearCode K (Fin n)} (hSym : galoisHullCode F K i C = galoisHullCode F K (-i) C) :
    galoisSquareClass F K i C = galoisSquareClass F K (-i) C := by
  classical
  have hSym_neg : galoisHullCode F K (-i) C = galoisHullCode F K (-(-i)) C := by
    rw [neg_neg]; exact hSym.symm
  let T_mat := dehullGaloisMatrix F K (canonicalBasisMatrix C) i
  have hT_li : LinearIndependent K T_mat.row :=
    linearIndependent_dehullGaloisMatrix_row F K (canonicalBasisMatrix C) i
  have hT_compl_i : IsGaloisLCDComplement F K i C T_mat.generatedBy :=
    isGaloisLCDComplement_canonicalBasisMatrix i C
  have hT_compl_neg : IsGaloisLCDComplement F K (-i) C T_mat.generatedBy := by
    rw [isGaloisLCDComplement_def, ← hSym]; exact hT_compl_i
  rw [← quadraticChar_det_galoisGram_eq_galoisSquareClass F K hSym hT_compl_i hT_li rfl,
    ← quadraticChar_det_galoisGram_eq_galoisSquareClass F K hSym_neg hT_compl_neg hT_li rfl,
    det_galoisGram_eq_galoisAut_neg, quadraticChar_galoisAut]

/-- In the Hermitian case (`Even (Module.finrank F K)` and `i = Module.finrank F K / 2`), the
hull-symmetry condition `galoisHullCode F K i C = galoisHullCode F K (-i) C` holds automatically
for every linear code `C`. -/
theorem galoisHullCode_half_finrank_sym {n : ℕ} (hd : Even (Module.finrank F K))
    (C : LinearCode K (Fin n)) :
    let i : ZMod (Module.finrank F K) := ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K))
    galoisHullCode F K i C = galoisHullCode F K (-i) C := by
  dsimp only; rw [neg_half_finrank_eq_self F K hd]

/-- Every nonzero element `a ∈ K^\times` fixed by the Hermitian involution
`galoisAut F K ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K))` over an even-degree
extension of odd characteristic has quadratic character `1` in `K`. -/
theorem quadraticChar_eq_one_of_galoisAut_half_finrank_eq [DecidableEq K] [Invertible (2 : K)]
    (hd : Even (Module.finrank F K)) {a : K} (ha : a ≠ 0)
    (hfix : galoisAut F K ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K)) a = a) :
    quadraticChar K a = 1 := by
  let q₀ : ℕ := Fintype.card F ^ (Module.finrank F K / 2)
  have hq₀ : 1 ≤ q₀ := Nat.one_le_pow _ _ Fintype.card_pos
  have ha_pow : a ^ q₀ = a := by simpa [q₀, galoisAut_natCast, frobEquiv_pow_apply] using hfix
  have ha_unit_pow : a ^ (q₀ - 1) = 1 :=
    mul_right_cancel₀ ha (by rw [← pow_succ, Nat.sub_add_cancel hq₀, ha_pow, one_mul])
  obtain ⟨s, hs⟩ : Even (q₀ + 1) := even_card_pow_add_one F K (Module.finrank F K / 2)
  have hcardK : Fintype.card K = 2 * ((q₀ - 1) * s) + 1 := by
    obtain ⟨m, hm⟩ := hd
    have hd_eq : Module.finrank F K = Module.finrank F K / 2 + Module.finrank F K / 2 := by omega
    have hK_qq : Fintype.card K = q₀ * q₀ := by
      rw [Module.card_eq_pow_finrank (K := F) (V := K)]
      conv_lhs => rw [hd_eq]
      rw [pow_add]
    rw [hK_qq]; zify [hq₀] at hs ⊢; linear_combination (q₀ - 1 : ℤ) * hs
  have hdiv : Fintype.card K / 2 = (q₀ - 1) * s := by omega
  rw [quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two_of_invertible K) ha, hdiv, pow_mul,
    ha_unit_pow, one_pow]
  simp only [↓reduceIte]

/-- **Constancy of Hermitian Galois square classes**: when `Module.finrank F K` is even in odd
characteristic and `i = ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K))`, every linear
code `C ≤ K^n` satisfies `galoisSquareClass F K i C = 1`. -/
theorem galoisSquareClass_half_finrank_eq_one [Invertible (2 : K)] {n : ℕ}
    (hd : Even (Module.finrank F K)) (C : LinearCode K (Fin n)) :
    galoisSquareClass F K
      ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K)) C = 1 := by
  classical
  set i : ZMod (Module.finrank F K) := ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K))
  rw [galoisSquareClass_def]; dsimp only
  change (if galoisHullCode F K i C = C then 1
    else quadraticChar K
      (galoisGram F K i (dehullGaloisMatrix F K (canonicalBasisMatrix C) i)).det) = 1
  split_ifs with hHC
  · rfl
  · let T_mat := dehullGaloisMatrix F K (canonicalBasisMatrix C) i
    have hSymA₀ : galoisHullCode F K i (canonicalBasisMatrix C).generatedBy =
        galoisHullCode F K (-i) (canonicalBasisMatrix C).generatedBy := by
      rw [canonicalBasisMatrix_generatedBy]; exact galoisHullCode_half_finrank_sym F K hd C
    have hdet_ne : (galoisGram F K i T_mat).det ≠ 0 :=
      (det_galoisGram_ne_zero_iff F K i T_mat).mpr
        ⟨linearIndependent_dehullGaloisMatrix_row F K (canonicalBasisMatrix C) i,
          isGaloisLCD_dehullGaloisMatrix F K (canonicalBasisMatrix C) i hSymA₀⟩
    have hfix : galoisAut F K i (galoisGram F K i T_mat).det = (galoisGram F K i T_mat).det := by
      conv_rhs => rw [det_galoisGram_eq_galoisAut_neg F K i T_mat]
      rw [neg_half_finrank_eq_self F K hd]
    exact quadraticChar_eq_one_of_galoisAut_half_finrank_eq F K hd hdet_ne hfix

end SymmetryAndHermitian

/-! ### 7. Concrete Witnesses in Odd Characteristic (`𝔽₉ / 𝔽₃` and `𝔽₂₇ / 𝔽₃`) -/

section Witnesses

/-- Over the quadratic extension `𝔽₉ / 𝔽₃` (`GaloisField 3 2` over `ZMod 3`, odd characteristic `3`,
degree `d = 2`):
1. There exist two `[2, 1]` Euclidean LCD codes `C₁, C₂` realizing both square classes `+1` and
   `-1` at `i = 0`, which are therefore not signed-permutation equivalent;
2. There exists a hollow `[3, 2]` linear code `C` whose Hermitian (`i = 1 = d / 2`) hull has
   dimension `1` (`0 < 1 < 2`, exercising non-trivial `dehullGaloisMatrices`) and whose Hermitian
   Galois square class equals `1`. -/
theorem f9_galoisSquareClass_witnesses :
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    (∃ C₁ C₂ : LinearCode (GaloisField 3 2) (Fin 2),
      Module.finrank (GaloisField 3 2) C₁ = 1 ∧ Module.finrank (GaloisField 3 2) C₂ = 1 ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 2) 0 C₁ ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 2) 0 C₂ ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 2) 0 C₁ = 1 ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 2) 0 C₂ = -1 ∧
      ¬ ∃ (u : Fin 2 → ℤˣ) (σ : Equiv.Perm (Fin 2)),
        C₂ = C₁.map (TauCeti.signedEquiv u σ).toLinearMap) ∧
    (∃ C : LinearCode (GaloisField 3 2) (Fin 3),
      Module.finrank (GaloisField 3 2) C = 2 ∧
      Module.finrank (GaloisField 3 2) (galoisHullCode (ZMod 3) (GaloisField 3 2) 1 C) = 1 ∧
      galoisHullCode (ZMod 3) (GaloisField 3 2) 1 C =
        galoisHullCode (ZMod 3) (GaloisField 3 2) (-1) C ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 2) 1 C = 1) := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  let K := GaloisField 3 2
  have h3zero : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h2ne0 : (2 : K) ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination h3zero - h0 : (1 : K) = 0)
  let _ : Invertible (2 : K) := invertibleOfNonzero h2ne0
  have hcard : Fintype.card K = 9 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 2 (by decide)
  have hdim : Module.finrank (ZMod 3) K = 2 := GaloisField.finrank 3 (by decide)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hg4 : (g : K) ^ 4 = -1 := by
    have hg8 : (g : K) ^ 8 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
    have hg4_ne1 : (g : K) ^ 4 ≠ 1 := fun h1 ↦ by
      have hdvd : 8 ∣ 4 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr
        (Units.ext (by simpa [← Units.val_pow_eq_pow_val] using h1))
      omega
    exact (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hg8)).resolve_left hg4_ne1
  have h1g2_pow4 : (1 + (g : K) ^ 2) ^ 4 = -1 := by
    linear_combination ((g : K) ^ 4 + 4 * (g : K) ^ 2 + 5) * hg4 - h3zero
  have h1g2_ne0 : 1 + (g : K) ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at h1g2_pow4
    exact one_ne_zero (by linear_combination h1g2_pow4 : (1 : K) = 0)
  constructor
  · let A₁ : Matrix (Fin 1) (Fin 2) K := Matrix.of ![![1, 0]]
    let A₂ : Matrix (Fin 1) (Fin 2) K := Matrix.of ![![1, (g : K)]]
    have hdet₁ : (galoisGram (ZMod 3) K 0 A₁).det = 1 := by
      rw [Matrix.det_fin_one]; simp [A₁, galoisGram_apply, galoisInner_zero, dotProduct]
    have hdet₂ : (galoisGram (ZMod 3) K 0 A₂).det = 1 + (g : K) ^ 2 := by
      rw [Matrix.det_fin_one]; simp [A₂, galoisGram_apply, galoisInner_zero, dotProduct, sq]
    have hli_lcd₁ := (det_galoisGram_ne_zero_iff (ZMod 3) K 0 A₁).mp (hdet₁ ▸ one_ne_zero)
    have hli_lcd₂ := (det_galoisGram_ne_zero_iff (ZMod 3) K 0 A₂).mp (hdet₂ ▸ h1g2_ne0)
    have hsq₁ : galoisSquareClass (ZMod 3) K 0 A₁.generatedBy = 1 := by
      rw [galoisSquareClass_of_isGaloisLCD (ZMod 3) K 0 hli_lcd₁.1 hli_lcd₁.2, hdet₁, map_one]
    have hsq₂ : galoisSquareClass (ZMod 3) K 0 A₂.generatedBy = -1 := by
      rw [galoisSquareClass_of_isGaloisLCD (ZMod 3) K 0 hli_lcd₂.1 hli_lcd₂.2, hdet₂,
        quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two_of_invertible K) h1g2_ne0, hcard]
      change (if (1 + (g : K) ^ 2) ^ 4 = 1 then (1 : ℤ) else -1) = -1
      have hne1 : (-1 : K) ≠ 1 := fun h ↦ h2ne0 (by linear_combination -h)
      rw [h1g2_pow4]; simp only [hne1, ↓reduceIte]
    refine ⟨A₁.generatedBy, A₂.generatedBy, ?_, ?_, hli_lcd₁.2, hli_lcd₂.2, hsq₁, hsq₂, ?_⟩
    · rw [A₁.generatedBy_eq_span_rows, finrank_span_eq_card hli_lcd₁.1, Fintype.card_fin]
    · rw [A₂.generatedBy_eq_span_rows, finrank_span_eq_card hli_lcd₂.1, Fintype.card_fin]
    · rintro ⟨u, σ, hmap⟩
      have heq := galoisSquareClass_map_signedEquiv (ZMod 3) K (i := 0) u σ
        (C := A₁.generatedBy) (by simp)
      rw [← hmap, hsq₁, hsq₂] at heq; omega
  · let A : Matrix (Fin 2) (Fin 3) K := Matrix.of ![![1, (g : K), 0], ![0, 0, 1]]
    have hliA : LinearIndependent K A.row := by
      rw [Fintype.linearIndependent_iff]; intro c hc r; rw [Fin.sum_univ_two] at hc
      fin_cases r <;> first | (simpa [A] using congrFun hc 0) | (simpa [A] using congrFun hc 2)
    have hfinC : Module.finrank K A.generatedBy = 2 := by
      rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hliA, Fintype.card_fin]
    have hi_eq : (1 : ZMod (Module.finrank (ZMod 3) K)) =
        ((Module.finrank (ZMod 3) K / 2 : ℕ) : ZMod (Module.finrank (ZMod 3) K)) := by
      rw [hdim]; rfl
    have hhd : Even (Module.finrank (ZMod 3) K) := by rw [hdim]; exact even_two
    have hSym : galoisHullCode (ZMod 3) K 1 A.generatedBy =
        galoisHullCode (ZMod 3) K (-1) A.generatedBy :=
      hi_eq ▸ galoisHullCode_half_finrank_sym (ZMod 3) K hhd A.generatedBy
    have hsq1 : galoisSquareClass (ZMod 3) K 1 A.generatedBy = 1 :=
      hi_eq ▸ galoisSquareClass_half_finrank_eq_one (ZMod 3) K hhd A.generatedBy
    have hg_aut1 : galoisAut (ZMod 3) K 1 (g : K) = (g : K) ^ 3 := by
      rw [galoisAut_one, frobEquiv_apply, ZMod.card]
    have hr0_mem : A.row 0 ∈ galoisHullCode (ZMod 3) K 1 A.generatedBy := by
      rw [mem_galoisHullCode_iff]; refine ⟨A.row_mem_generatedBy 0, fun x hx ↦ ?_⟩
      obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      simp only [galoisInner_def, Fin.sum_univ_three, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.row_apply', map_one, map_zero, hg_aut1]
      linear_combination c 0 * hg4
    have hr1_not_mem : A.row 1 ∉ galoisHullCode (ZMod 3) K 1 A.generatedBy := by
      rw [mem_galoisHullCode_iff]; rintro ⟨_, horth⟩
      have h1 := horth (A.row 1) (A.row_mem_generatedBy 1)
      simp [galoisInner_def, Fin.sum_univ_three, A] at h1
    have hH_le : galoisHullCode (ZMod 3) K 1 A.generatedBy ≤ A.generatedBy := by
      rw [galoisHullCode_def]; exact inf_le_left
    have hfinH : Module.finrank K (galoisHullCode (ZMod 3) K 1 A.generatedBy) = 1 := by
      have hle2 : Module.finrank K (galoisHullCode (ZMod 3) K 1 A.generatedBy) ≤ 2 :=
        (Submodule.finrank_mono hH_le).trans_eq hfinC
      have hne2 : Module.finrank K (galoisHullCode (ZMod 3) K 1 A.generatedBy) ≠ 2 := fun h2 ↦
        hr1_not_mem ((Submodule.eq_of_le_of_finrank_eq hH_le (h2.trans hfinC.symm)).symm ▸
          A.row_mem_generatedBy 1)
      have hne0 : Module.finrank K (galoisHullCode (ZMod 3) K 1 A.generatedBy) ≠ 0 := fun h0 ↦ by
        have hr0_zero : A.row 0 = 0 :=
          (Submodule.mem_bot K).mp ((Submodule.finrank_eq_zero.mp h0) ▸ hr0_mem)
        simpa [A, Matrix.row_apply'] using congrFun hr0_zero 0
      omega
    exact ⟨A.generatedBy, hfinC, hfinH, hSym, hsq1⟩

/-- Over the cubic extension `𝔽₂₇ / 𝔽₃` (`GaloisField 3 3` over `ZMod 3`, odd characteristic `3`,
degree `d = 3`), there exist two `[2, 1]` linear codes `C₁, C₂` that are both Euclidean LCD and
`ϕ₁`-Galois LCD (`h = 0`), share the same Euclidean square class `+1`, yet have opposite
`ϕ₁`-Galois square classes `+1` and `-1`, and are therefore not signed-permutation equivalent. -/
theorem f27_galoisSquareClass_distinguisher_witness :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
    ∃ C₁ C₂ : LinearCode (GaloisField 3 3) (Fin 2),
      Module.finrank (GaloisField 3 3) C₁ = 1 ∧ Module.finrank (GaloisField 3 3) C₂ = 1 ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 3) 0 C₁ ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 3) 0 C₂ ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 3) 1 C₁ ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 3) 1 C₂ ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 0 C₁ = 1 ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 0 C₂ = 1 ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 1 C₁ = 1 ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 1 C₂ = -1 ∧
      ¬ ∃ (u : Fin 2 → ℤˣ) (σ : Equiv.Perm (Fin 2)),
        C₂ = C₁.map (TauCeti.signedEquiv u σ).toLinearMap := by
  classical
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  let K := GaloisField 3 3
  have h3zero : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h2ne0 : (2 : K) ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination h3zero - h0 : (1 : K) = 0)
  let _ : Invertible (2 : K) := invertibleOfNonzero h2ne0
  have hcard : Fintype.card K = 27 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide)
  have hz_exists : ∃ z : K, z ^ 3 = z - 1 := by
    by_contra hno; push Not at hno
    let P : Polynomial K := Polynomial.X ^ 3 - Polynomial.X + 1
    let B : Polynomial K := P ^ 8 + P ^ 2 + 1
    have hdegB : B.natDegree = 24 := by dsimp only [B, P]; compute_degree!
    have hBne : B ≠ 0 := fun h0 ↦ by simp [h0] at hdegB
    have hall : (Finset.univ : Finset K) ⊆ B.roots.toFinset := fun x _ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hBne, Polynomial.IsRoot.def]
      let y : K := x ^ 3 - x + 1
      have hy_ne : y ≠ 0 := fun hy0 ↦ hno x (by linear_combination hy0)
      have hy3 : y ^ 3 = x ^ 9 - x ^ 3 + 1 := by
        dsimp only [y]
        linear_combination (x ^ 6 * (1 - x) + x ^ 3 * (1 - x) ^ 2 + x ^ 2 - x) * h3zero
      have hy9 : y ^ 9 = x ^ 27 - x ^ 9 + 1 := by
        calc y ^ 9 = (x ^ 9 - x ^ 3 + 1) ^ 3 := by rw [← hy3]; ring
          _ = x ^ 27 - x ^ 9 + 1 := by
            linear_combination
              (x ^ 18 * (1 - x ^ 3) + x ^ 9 * (1 - x ^ 3) ^ 2 + x ^ 6 - x ^ 3) * h3zero
      have hx27 : x ^ 27 = x := hcard ▸ FiniteField.pow_card x
      have hmul : y * Polynomial.eval x B = 0 := by
        have heval : Polynomial.eval x B = y ^ 8 + y ^ 2 + 1 := by simp [B, P, y]
        calc y * Polynomial.eval x B = (x ^ 27 - x ^ 9 + 1) + (x ^ 9 - x ^ 3 + 1) + y := by
              rw [heval, ← hy9, ← hy3]; ring
          _ = 0 := by dsimp only [y]; rw [hx27]; linear_combination h3zero
      exact (mul_eq_zero.mp hmul).resolve_left hy_ne
    have h27_le : 27 ≤ 24 :=
      calc 27 = (Finset.univ : Finset K).card := by rw [Finset.card_univ, hcard]
        _ ≤ B.roots.toFinset.card := Finset.card_le_card hall
        _ ≤ B.natDegree := (Multiset.toFinset_card_le B.roots).trans (Polynomial.card_roots' B)
        _ = 24 := hdegB
    omega
  obtain ⟨z, hz3⟩ := hz_exists
  have hz_ne0 : z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide), zero_sub] at hz3
    exact one_ne_zero (neg_eq_zero.mp hz3.symm)
  have hz1_ne0 : z + 1 ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0] at hz3
    exact one_ne_zero (by linear_combination hz3 : (1 : K) = 0)
  have h1z4 : 1 + (z ^ 2) ^ 2 = (z + 1) ^ 2 := by linear_combination z * hz3 - z * h3zero
  have h1z8 : 1 + z ^ 2 * (z ^ 2) ^ 3 = -(z ^ 2) := by
    linear_combination (z ^ 5 + z ^ 3 - z ^ 2 + z - 2) * hz3 + (z ^ 2 - z + 1) * h3zero
  let A₁ : Matrix (Fin 1) (Fin 2) K := Matrix.of ![![1, 0]]
  let A₂ : Matrix (Fin 1) (Fin 2) K := Matrix.of ![![1, z ^ 2]]
  have hdet₁_0 : (galoisGram (ZMod 3) K 0 A₁).det = 1 := by
    rw [Matrix.det_fin_one]; simp [A₁, galoisGram_apply, galoisInner_zero, dotProduct]
  have hdet₂_0 : (galoisGram (ZMod 3) K 0 A₂).det = (z + 1) ^ 2 := by
    rw [Matrix.det_fin_one]
    simpa [A₂, galoisGram_apply, galoisInner_zero, dotProduct, Fin.sum_univ_two, ← sq] using h1z4
  have hdet₁_1 : (galoisGram (ZMod 3) K 1 A₁).det = 1 := by
    rw [Matrix.det_fin_one]; simp [A₁, galoisGram_apply, galoisInner_def]
  have hdet₂_1 : (galoisGram (ZMod 3) K 1 A₂).det = -(z ^ 2) := by
    rw [Matrix.det_fin_one]
    simpa [A₂, galoisGram_apply, galoisInner_def, Fin.sum_univ_two, galoisAut_one, frobEquiv_apply,
      ZMod.card] using h1z8
  have hli₁_0 := (det_galoisGram_ne_zero_iff (ZMod 3) K 0 A₁).mp (hdet₁_0 ▸ one_ne_zero)
  have hli₂_0 := (det_galoisGram_ne_zero_iff (ZMod 3) K 0 A₂).mp
    (hdet₂_0 ▸ pow_ne_zero 2 hz1_ne0)
  have hli₁_1 := (det_galoisGram_ne_zero_iff (ZMod 3) K 1 A₁).mp (hdet₁_1 ▸ one_ne_zero)
  have hli₂_1 := (det_galoisGram_ne_zero_iff (ZMod 3) K 1 A₂).mp
    (hdet₂_1 ▸ neg_ne_zero.mpr (pow_ne_zero 2 hz_ne0))
  have hχ_neg1 : quadraticChar K (-1) = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two (ringChar_ne_two_of_invertible K)
      (neg_ne_zero.mpr one_ne_zero), hcard]
    have hpow : (-1 : K) ^ (27 / 2) = -1 := Odd.neg_one_pow (by decide)
    have hne1 : (-1 : K) ≠ 1 := fun h ↦ h2ne0 (by linear_combination -h)
    rw [hpow]; simp only [hne1, ↓reduceIte]
  have hsq₁_0 : galoisSquareClass (ZMod 3) K 0 A₁.generatedBy = 1 := by
    rw [galoisSquareClass_of_isGaloisLCD (ZMod 3) K 0 hli₁_0.1 hli₁_0.2, hdet₁_0, map_one]
  have hsq₂_0 : galoisSquareClass (ZMod 3) K 0 A₂.generatedBy = 1 := by
    rw [galoisSquareClass_of_isGaloisLCD (ZMod 3) K 0 hli₂_0.1 hli₂_0.2, hdet₂_0,
      quadraticChar_sq_one' hz1_ne0]
  have hsq₁_1 : galoisSquareClass (ZMod 3) K 1 A₁.generatedBy = 1 := by
    rw [galoisSquareClass_of_isGaloisLCD (ZMod 3) K 1 hli₁_1.1 hli₁_1.2, hdet₁_1, map_one]
  have hsq₂_1 : galoisSquareClass (ZMod 3) K 1 A₂.generatedBy = -1 := by
    rw [galoisSquareClass_of_isGaloisLCD (ZMod 3) K 1 hli₂_1.1 hli₂_1.2, hdet₂_1,
      show -(z ^ 2) = (-1 : K) * z ^ 2 by ring, map_mul, hχ_neg1, quadraticChar_sq_one' hz_ne0,
      mul_one]
  refine ⟨A₁.generatedBy, A₂.generatedBy, ?_, ?_, hli₁_0.2, hli₂_0.2, hli₁_1.2, hli₂_1.2,
    hsq₁_0, hsq₂_0, hsq₁_1, hsq₂_1, ?_⟩
  · rw [A₁.generatedBy_eq_span_rows, finrank_span_eq_card hli₁_0.1, Fintype.card_fin]
  · rw [A₂.generatedBy_eq_span_rows, finrank_span_eq_card hli₂_0.1, Fintype.card_fin]
  · rintro ⟨u, σ, hmap⟩
    have hSym₁ : galoisHullCode (ZMod 3) K 1 A₁.generatedBy =
        galoisHullCode (ZMod 3) K (-1) A₁.generatedBy := by
      rw [(isGaloisLCD_iff_galoisHullCode_eq_bot (ZMod 3) K 1 A₁.generatedBy).mp hli₁_1.2,
        (isGaloisLCD_iff_galoisHullCode_eq_bot (ZMod 3) K (-1) A₁.generatedBy).mp
          ((isGaloisLCD_neg_iff (ZMod 3) K 1 A₁.generatedBy).mpr hli₁_1.2)]
    have heq := galoisSquareClass_map_signedEquiv (ZMod 3) K (i := 1) u σ hSym₁
    rw [← hmap, hsq₁_1, hsq₂_1] at heq; omega

end Witnesses

end Papers.arxiv_2610_08664
