module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario J. Bencomo, Joseph Igot, Emma
   Maltes, "Superconvergence of Centered Finite Difference Approximations", arXiv:2609.15831
   (staged source dated 2026-02-07; published 2026-09-14), https://arxiv.org/abs/2609.15831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Centered Stencils, Coefficient Symmetries, and Parity-Moment Identities

This module formalizes the centered finite-difference stencil definitions, coefficient symmetry
classes, balanced stencils, midpoint deletion, and parity-pair summation identities from Section 2.2
of Mario J. Bencomo, Joseph Igot, and Emma Maltes (`arXiv:2609.15831`).

Indices on an `N`-point stencil are represented by `i : Fin N`, ordered from `0` to `N - 1`, so
that reflection about the center corresponds to `i.rev : Fin N` (`N - 1 - i`). For even stencils
`N = 2 * M`, the positive half consists of `(Fin.natAdd M n).cast (two_mul M).symm` for
`n : Fin M`; for odd stencils `N = 2 * M + 1`, the midpoint is `⟨M, by omega⟩` and the positive
half consists of `(Fin.natAdd (M + 1) n).cast (by omega)`.

## Main declarations

- **Centered stencils**: `Papers.arxiv_2609_15831.IsCenteredStencil` ,
  `Papers.arxiv_2609_15831.isCenteredStencil_def` ,
  `Papers.arxiv_2609_15831.isCenteredStencil_iff` ,
  `Papers.arxiv_2609_15831.isCenteredStencil_rev` ,
  `Papers.arxiv_2609_15831.IsCenteredStencil.mid_eq_zero` ,
  `Papers.arxiv_2609_15831.centeredEvenPosNodes` ,
  `Papers.arxiv_2609_15831.centeredEvenPosNodes_def` ,
  `Papers.arxiv_2609_15831.centeredEvenPosNodes_apply` ,
  `Papers.arxiv_2609_15831.strictMono_centeredEvenPosNodes` ,
  `Papers.arxiv_2609_15831.centeredEvenPosNodes_pos` ,
  `Papers.arxiv_2609_15831.centeredOddPosNodes` ,
  `Papers.arxiv_2609_15831.centeredOddPosNodes_def` ,
  `Papers.arxiv_2609_15831.centeredOddPosNodes_apply` ,
  `Papers.arxiv_2609_15831.strictMono_centeredOddPosNodes` ,
  `Papers.arxiv_2609_15831.centeredOddPosNodes_pos` ,
  `Papers.arxiv_2609_15831.isCenteredStencil_even_iff` ,
  `Papers.arxiv_2609_15831.isCenteredStencil_odd_iff`.
- **Symmetric and skew-symmetric coefficients**: `Papers.arxiv_2609_15831.IsSymmetricCoeffs`,
  `Papers.arxiv_2609_15831.isSymmetricCoeffs_def` ,
  `Papers.arxiv_2609_15831.isSymmetricCoeffs_iff` ,
  `Papers.arxiv_2609_15831.isSymmetricCoeffs_rev` ,
  `Papers.arxiv_2609_15831.IsSymmetricCoeffs.smul` ,
  `Papers.arxiv_2609_15831.IsSkewSymmetricCoeffs` ,
  `Papers.arxiv_2609_15831.isSkewSymmetricCoeffs_def` ,
  `Papers.arxiv_2609_15831.isSkewSymmetricCoeffs_iff` ,
  `Papers.arxiv_2609_15831.isSkewSymmetricCoeffs_rev` ,
  `Papers.arxiv_2609_15831.IsSkewSymmetricCoeffs.mid_eq_zero` ,
  `Papers.arxiv_2609_15831.IsSkewSymmetricCoeffs.smul` .
- **Balanced stencils**: `Papers.arxiv_2609_15831.IsBalancedStencil` ,
  `Papers.arxiv_2609_15831.isBalancedStencil_def` ,
  `Papers.arxiv_2609_15831.isBalancedStencil_iff` ,
  `Papers.arxiv_2609_15831.IsCenteredStencil.isBalancedStencil` ,
  `Papers.arxiv_2609_15831.IsBalancedStencil.mean_eq` ,
  `Papers.arxiv_2609_15831.isBalancedStencil_iff_mean_eq` ,
  `Papers.arxiv_2609_15831.balanced_not_centered_witness`.
- **Midpoint deletion**: `Papers.arxiv_2609_15831.removeMidIdx` ,
  `Papers.arxiv_2609_15831.removeMidIdx_def` ,
  `Papers.arxiv_2609_15831.removeMidIdx_apply`, `Papers.arxiv_2609_15831.removeMidIdx_rev`,
  `Papers.arxiv_2609_15831.strictMono_comp_removeMidIdx` ,
  `Papers.arxiv_2609_15831.IsCenteredStencil.comp_removeMidIdx` ,
  `Papers.arxiv_2609_15831.centeredEvenPosNodes_comp_removeMidIdx`,
  `Papers.arxiv_2609_15831.sum_fin_two_mul_add_one_eq_mid_add_removeMidIdx`.
- **Pair-splitting and parity-moment identities**: `Papers.arxiv_2609_15831.sum_fin_two_mul`,
  `Papers.arxiv_2609_15831.sum_fin_two_mul_add_one` ,
  `Papers.arxiv_2609_15831.sum_even_symm_mul_pow_odd` ,
  `Papers.arxiv_2609_15831.sum_even_symm_mul_pow_even` ,
  `Papers.arxiv_2609_15831.sum_even_skew_mul_pow_even` ,
  `Papers.arxiv_2609_15831.sum_even_skew_mul_pow_odd` ,
  `Papers.arxiv_2609_15831.sum_odd_symm_mul_pow_odd` ,
  `Papers.arxiv_2609_15831.sum_odd_symm_mul_pow_zero` ,
  `Papers.arxiv_2609_15831.sum_odd_symm_mul_pow_even_pos` ,
  `Papers.arxiv_2609_15831.sum_odd_skew_mul_pow_even` ,
  `Papers.arxiv_2609_15831.sum_odd_skew_mul_pow_odd` .

## Source correspondence

Anchored to `main.tex` (Section 2.2):

- : `IsCenteredStencil`, `IsCenteredStencil.mid_eq_zero`,
  `centeredEvenPosNodes`, `centeredOddPosNodes`, `isCenteredStencil_even_iff`,
  `isCenteredStencil_odd_iff`.
- : `IsSymmetricCoeffs`, `IsSkewSymmetricCoeffs`,
  `IsSkewSymmetricCoeffs.mid_eq_zero`, `IsSymmetricCoeffs.smul`, `IsSkewSymmetricCoeffs.smul`.
-  and : `IsBalancedStencil`,
  `IsCenteredStencil.isBalancedStencil`, `IsBalancedStencil.mean_eq`,
  `isBalancedStencil_iff_mean_eq`, `balanced_not_centered_witness`.
- Parity-pair splitting and midpoint deletion used in the Taylor-moment linear systems of
  Section 2.2–2.3: `removeMidIdx`, `sum_fin_two_mul`, `sum_fin_two_mul_add_one`,
  `sum_even_symm_mul_pow_odd`, `sum_even_symm_mul_pow_even`, `sum_even_skew_mul_pow_even`,
  `sum_even_skew_mul_pow_odd`, `sum_odd_symm_mul_pow_odd`, `sum_odd_symm_mul_pow_zero`,
  `sum_odd_symm_mul_pow_even_pos`, `sum_odd_skew_mul_pow_even`, `sum_odd_skew_mul_pow_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_15831

section CenteredStencil

/-- A fundamental stencil `a : Fin N → ℝ` is centered if reversing the index negates the node:
`a i.rev = -a i` for all `i : Fin N`. When `N = 2 * M + 1` is odd, this forces the center node
`a ⟨M, _⟩` to be `0`. -/
def IsCenteredStencil {N : ℕ} (a : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, a i.rev = -a i

/-- Definitional equality for `Papers.arxiv_2609_15831.IsCenteredStencil`. -/
lemma isCenteredStencil_def {N : ℕ} (a : Fin N → ℝ) :
    IsCenteredStencil a = ∀ i : Fin N, a i.rev = -a i := rfl

/-- Logical characterization of `Papers.arxiv_2609_15831.IsCenteredStencil`. -/
@[simp, grind =]
lemma isCenteredStencil_iff {N : ℕ} {a : Fin N → ℝ} :
    IsCenteredStencil a ↔ ∀ i : Fin N, a i.rev = -a i := Iff.rfl

/-- Evaluating a centered stencil at the reversed index `i.rev` negates `a i`. -/
theorem isCenteredStencil_rev {N : ℕ} {a : Fin N → ℝ} (ha : IsCenteredStencil a) (i : Fin N) :
    a i.rev = -a i :=
  ha i

/-- On an odd-length stencil `a : Fin (2 * M + 1) → ℝ`, centeredness forces the midpoint node
`a ⟨M, _⟩` to vanish. -/
theorem IsCenteredStencil.mid_eq_zero {M : ℕ} {a : Fin (2 * M + 1) → ℝ}
    (ha : IsCenteredStencil a) : a ⟨M, by omega⟩ = 0 := by
  have hrev : (⟨M, by omega⟩ : Fin (2 * M + 1)).rev = ⟨M, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  have h := ha ⟨M, by omega⟩
  rw [hrev] at h
  linarith

/-- Positive-half nodes `a_{M + n}` of an even-length stencil `a : Fin (2 * M) → ℝ`, indexed by
`n : Fin M`. -/
def centeredEvenPosNodes {M : ℕ} (a : Fin (2 * M) → ℝ) (n : Fin M) : ℝ :=
  a ((Fin.natAdd M n).cast (two_mul M).symm)

/-- Definitional equality for `Papers.arxiv_2609_15831.centeredEvenPosNodes`. -/
lemma centeredEvenPosNodes_def {M : ℕ} (a : Fin (2 * M) → ℝ) (n : Fin M) :
    centeredEvenPosNodes a n = a ((Fin.natAdd M n).cast (two_mul M).symm) := rfl

/-- Evaluation of `Papers.arxiv_2609_15831.centeredEvenPosNodes` at `n : Fin M`. -/
@[simp, grind =]
lemma centeredEvenPosNodes_apply {M : ℕ} (a : Fin (2 * M) → ℝ) (n : Fin M) :
    centeredEvenPosNodes a n = a ((Fin.natAdd M n).cast (two_mul M).symm) := rfl

/-- If an even-length stencil `a` is strictly increasing, then its positive-half restriction
`centeredEvenPosNodes a` is strictly increasing. -/
theorem strictMono_centeredEvenPosNodes {M : ℕ} {a : Fin (2 * M) → ℝ} (ha : StrictMono a) :
    StrictMono (centeredEvenPosNodes a) := by
  intro i j hij
  apply ha
  simp only [Fin.lt_def, Fin.val_cast, Fin.val_natAdd] at hij ⊢
  omega

/-- Every positive-half node of a strictly increasing, even-centered stencil is strictly
positive. -/
theorem centeredEvenPosNodes_pos {M : ℕ} {a : Fin (2 * M) → ℝ}
    (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) (n : Fin M) :
    0 < centeredEvenPosNodes a n := by
  have hlt : ((Fin.natAdd M n).cast (two_mul M).symm).rev <
      (Fin.natAdd M n).cast (two_mul M).symm := by
    simp only [Fin.lt_def, Fin.val_rev, Fin.val_cast, Fin.val_natAdd]
    omega
  have hlt_val := ha_mono hlt
  rw [ha_cent] at hlt_val
  rw [centeredEvenPosNodes_apply]
  linarith

/-- Positive-half nodes `a_{M + 1 + n}` of an odd-length stencil `a : Fin (2 * M + 1) → ℝ`,
indexed by `n : Fin M`. -/
def centeredOddPosNodes {M : ℕ} (a : Fin (2 * M + 1) → ℝ) (n : Fin M) : ℝ :=
  a ((Fin.natAdd (M + 1) n).cast (by omega))

/-- Definitional equality for `Papers.arxiv_2609_15831.centeredOddPosNodes`. -/
lemma centeredOddPosNodes_def {M : ℕ} (a : Fin (2 * M + 1) → ℝ) (n : Fin M) :
    centeredOddPosNodes a n = a ((Fin.natAdd (M + 1) n).cast (by omega)) := rfl

/-- Evaluation of `Papers.arxiv_2609_15831.centeredOddPosNodes` at `n : Fin M`. -/
@[simp, grind =]
lemma centeredOddPosNodes_apply {M : ℕ} (a : Fin (2 * M + 1) → ℝ) (n : Fin M) :
    centeredOddPosNodes a n = a ((Fin.natAdd (M + 1) n).cast (by omega)) := rfl

/-- If an odd-length stencil `a` is strictly increasing, then its positive-half restriction
`centeredOddPosNodes a` is strictly increasing. -/
theorem strictMono_centeredOddPosNodes {M : ℕ} {a : Fin (2 * M + 1) → ℝ} (ha : StrictMono a) :
    StrictMono (centeredOddPosNodes a) := by
  intro i j hij
  apply ha
  simp only [Fin.lt_def, Fin.val_cast, Fin.val_natAdd] at hij ⊢
  omega

/-- Every positive-half node of a strictly increasing, odd-centered stencil is strictly
positive. -/
theorem centeredOddPosNodes_pos {M : ℕ} {a : Fin (2 * M + 1) → ℝ}
    (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) (n : Fin M) :
    0 < centeredOddPosNodes a n := by
  have hlt : (⟨M, by omega⟩ : Fin (2 * M + 1)) < (Fin.natAdd (M + 1) n).cast (by omega) := by
    simp only [Fin.lt_def, Fin.val_cast, Fin.val_natAdd]
    omega
  have hlt_val := ha_mono hlt
  rw [ha_cent.mid_eq_zero] at hlt_val
  simpa [centeredOddPosNodes_apply] using hlt_val

/-- An even-length stencil `a : Fin (2 * M) → ℝ` is centered if and only if each positive-half
index `Fin.natAdd M n` satisfies `a ((Fin.natAdd M n).cast (two_mul M).symm).rev =
-a ((Fin.natAdd M n).cast (two_mul M).symm)`. -/
theorem isCenteredStencil_even_iff {M : ℕ} {a : Fin (2 * M) → ℝ} :
    IsCenteredStencil a ↔
      ∀ n : Fin M,
        a ((Fin.natAdd M n).cast (two_mul M).symm).rev =
          -a ((Fin.natAdd M n).cast (two_mul M).symm) := by
  refine ⟨fun ha n ↦ ha _, fun h i ↦ ?_⟩
  by_cases hi : M ≤ i.val
  · have hi_eq : i = (Fin.natAdd M (⟨i.val - M, by omega⟩ : Fin M)).cast (two_mul M).symm := by
      ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    rw [hi_eq]
    exact h ⟨i.val - M, by omega⟩
  · have hirev_eq :
        i.rev = (Fin.natAdd M (⟨M - 1 - i.val, by omega⟩ : Fin M)).cast (two_mul M).symm := by
      ext
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_natAdd]
      omega
    have hpair := h ⟨M - 1 - i.val, by omega⟩
    rw [← hirev_eq, Fin.rev_rev] at hpair
    linarith

/-- An odd-length stencil `a : Fin (2 * M + 1) → ℝ` is centered if and only if the midpoint node
`a ⟨M, _⟩` vanishes and each positive-half index `Fin.natAdd (M + 1) n` satisfies
`a ((Fin.natAdd (M + 1) n).cast _).rev = -a ((Fin.natAdd (M + 1) n).cast _)`. -/
theorem isCenteredStencil_odd_iff {M : ℕ} {a : Fin (2 * M + 1) → ℝ} :
    IsCenteredStencil a ↔
      a ⟨M, by omega⟩ = 0 ∧
        ∀ n : Fin M,
          a ((Fin.natAdd (M + 1) n).cast (by omega)).rev =
            -a ((Fin.natAdd (M + 1) n).cast (by omega)) := by
  refine ⟨fun ha ↦ ⟨ha.mid_eq_zero, fun n ↦ ha _⟩, fun ⟨hmid, h⟩ i ↦ ?_⟩
  rcases Nat.lt_trichotomy i.val M with hi_lt | hi_eq | hi_gt
  · have hirev_eq :
        i.rev = (Fin.natAdd (M + 1) (⟨M - 1 - i.val, by omega⟩ : Fin M)).cast (by omega) := by
      ext
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_natAdd]
      omega
    have hpair := h ⟨M - 1 - i.val, by omega⟩
    rw [← hirev_eq, Fin.rev_rev] at hpair
    linarith
  · have hi_mid : i = ⟨M, by omega⟩ := Fin.ext hi_eq
    have hrev_mid : (⟨M, by omega⟩ : Fin (2 * M + 1)).rev = ⟨M, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hi_mid, hrev_mid, hmid, neg_zero]
  · have hi_pos :
        i = (Fin.natAdd (M + 1) (⟨i.val - (M + 1), by omega⟩ : Fin M)).cast (by omega) := by
      ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    rw [hi_pos]
    exact h ⟨i.val - (M + 1), by omega⟩

end CenteredStencil

section CoeffSymmetry

/-- A finite-difference coefficient vector `c : Fin N → ℝ` is symmetric if `c i.rev = c i` for
every index `i : Fin N`. -/
def IsSymmetricCoeffs {N : ℕ} (c : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, c i.rev = c i

/-- Definitional equality for `Papers.arxiv_2609_15831.IsSymmetricCoeffs`. -/
lemma isSymmetricCoeffs_def {N : ℕ} (c : Fin N → ℝ) :
    IsSymmetricCoeffs c = ∀ i : Fin N, c i.rev = c i := rfl

/-- Logical characterization of `Papers.arxiv_2609_15831.IsSymmetricCoeffs`. -/
@[simp, grind =]
lemma isSymmetricCoeffs_iff {N : ℕ} {c : Fin N → ℝ} :
    IsSymmetricCoeffs c ↔ ∀ i : Fin N, c i.rev = c i := Iff.rfl

/-- Evaluating symmetric coefficients at the reversed index `i.rev` yields `c i`. -/
theorem isSymmetricCoeffs_rev {N : ℕ} {c : Fin N → ℝ} (hc : IsSymmetricCoeffs c) (i : Fin N) :
    c i.rev = c i :=
  hc i

/-- Scalar multiplication preserves symmetry of finite-difference coefficients. -/
theorem IsSymmetricCoeffs.smul {N : ℕ} {c : Fin N → ℝ} (hc : IsSymmetricCoeffs c) (s : ℝ) :
    IsSymmetricCoeffs (s • c) :=
  fun i ↦ by simp [hc i]

/-- A finite-difference coefficient vector `c : Fin N → ℝ` is skew-symmetric if `c i.rev = -c i`
for every index `i : Fin N`. -/
def IsSkewSymmetricCoeffs {N : ℕ} (c : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, c i.rev = -c i

/-- Definitional equality for `Papers.arxiv_2609_15831.IsSkewSymmetricCoeffs`. -/
lemma isSkewSymmetricCoeffs_def {N : ℕ} (c : Fin N → ℝ) :
    IsSkewSymmetricCoeffs c = ∀ i : Fin N, c i.rev = -c i := rfl

/-- Logical characterization of `Papers.arxiv_2609_15831.IsSkewSymmetricCoeffs`. -/
@[simp, grind =]
lemma isSkewSymmetricCoeffs_iff {N : ℕ} {c : Fin N → ℝ} :
    IsSkewSymmetricCoeffs c ↔ ∀ i : Fin N, c i.rev = -c i := Iff.rfl

/-- Evaluating skew-symmetric coefficients at the reversed index `i.rev` negates `c i`. -/
theorem isSkewSymmetricCoeffs_rev {N : ℕ} {c : Fin N → ℝ}
    (hc : IsSkewSymmetricCoeffs c) (i : Fin N) :
    c i.rev = -c i :=
  hc i

/-- On an odd-length stencil `Fin (2 * M + 1)`, skew-symmetric coefficients vanish at the midpoint
index `⟨M, _⟩`. -/
theorem IsSkewSymmetricCoeffs.mid_eq_zero {M : ℕ} {c : Fin (2 * M + 1) → ℝ}
    (hc : IsSkewSymmetricCoeffs c) : c ⟨M, by omega⟩ = 0 := by
  have hrev : (⟨M, by omega⟩ : Fin (2 * M + 1)).rev = ⟨M, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  have h := hc ⟨M, by omega⟩
  rw [hrev] at h
  linarith

/-- Scalar multiplication preserves skew-symmetry of finite-difference coefficients. -/
theorem IsSkewSymmetricCoeffs.smul {N : ℕ} {c : Fin N → ℝ}
    (hc : IsSkewSymmetricCoeffs c) (s : ℝ) :
    IsSkewSymmetricCoeffs (s • c) :=
  fun i ↦ by simp [hc i]

end CoeffSymmetry

section BalancedStencil

/-- A fundamental stencil `a : Fin N → ℝ` is balanced if its nodes sum to zero:
`∑ i : Fin N, a i = 0`. -/
def IsBalancedStencil {N : ℕ} (a : Fin N → ℝ) : Prop :=
  ∑ i : Fin N, a i = 0

/-- Definitional equality for `Papers.arxiv_2609_15831.IsBalancedStencil`. -/
lemma isBalancedStencil_def {N : ℕ} (a : Fin N → ℝ) :
    IsBalancedStencil a = (∑ i : Fin N, a i = 0) := rfl

/-- Logical characterization of `Papers.arxiv_2609_15831.IsBalancedStencil`. -/
@[simp, grind =]
lemma isBalancedStencil_iff {N : ℕ} {a : Fin N → ℝ} :
    IsBalancedStencil a ↔ ∑ i : Fin N, a i = 0 := Iff.rfl

/-- Every centered fundamental stencil is balanced. -/
theorem IsCenteredStencil.isBalancedStencil {N : ℕ} {a : Fin N → ℝ}
    (ha : IsCenteredStencil a) : IsBalancedStencil a := by
  have hrev : ∑ i : Fin N, a i = ∑ i : Fin N, a i.rev :=
    Fintype.sum_equiv Fin.revPerm a (fun i ↦ a i.rev) fun i ↦ congrArg a (Fin.rev_rev i).symm
  have hneg : ∑ i : Fin N, a i.rev = -∑ i : Fin N, a i := by
    simp_rw [isCenteredStencil_rev ha, Finset.sum_neg_distrib]
  rw [isBalancedStencil_iff]
  linarith

/-- For a balanced stencil `a : Fin N → ℝ` with `0 < N`, the arithmetic mean of the shifted
stencil points `x₀ + a i * h` equals `x₀`. -/
theorem IsBalancedStencil.mean_eq {N : ℕ} {a : Fin N → ℝ} (hN : 0 < N)
    (ha : IsBalancedStencil a) (x₀ h : ℝ) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, (x₀ + a i * h) = x₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, isBalancedStencil_iff.mp ha, zero_mul, add_zero, inv_mul_cancel_left₀ hN_ne]

/-- For `0 < N` and nonzero step size `h ≠ 0`, a fundamental stencil `a : Fin N → ℝ` is balanced
if and only if the arithmetic mean of `x₀ + a i * h` equals `x₀`. -/
theorem isBalancedStencil_iff_mean_eq {N : ℕ} {a : Fin N → ℝ} (hN : 0 < N)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    IsBalancedStencil a ↔ (N : ℝ)⁻¹ * ∑ i : Fin N, (x₀ + a i * h) = x₀ := by
  refine ⟨fun ha ↦ ha.mean_eq hN x₀ h, fun hmean ↦ ?_⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ i : Fin N, (x₀ + a i * h) = (N : ℝ) * x₀ := by
    calc
      ∑ i : Fin N, (x₀ + a i * h)
        = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (x₀ + a i * h)) := by
            rw [mul_inv_cancel_left₀ hN_ne]
      _ = (N : ℝ) * x₀ := by rw [hmean]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at hsum
  have hmul : (∑ i : Fin N, a i) * h = 0 := by linarith
  exact isBalancedStencil_iff.mpr ((mul_eq_zero.mp hmul).resolve_right hh)

/-- The strictly increasing 3-point stencil `![(-3 : ℝ), 1, 2]` is balanced but not centered,
separating the two notions. -/
theorem balanced_not_centered_witness :
    StrictMono ![(-3 : ℝ), 1, 2] ∧
      IsBalancedStencil ![(-3 : ℝ), 1, 2] ∧ ¬ IsCenteredStencil ![(-3 : ℝ), 1, 2] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  · rw [isBalancedStencil_iff, Fin.sum_univ_three]
    norm_num
  · intro hcent
    have hmid := hcent.mid_eq_zero (M := 1)
    simp at hmid

end BalancedStencil

section MidpointDeletion

/-- Embeds `Fin (2 * M)` into `Fin (2 * M + 1)` by skipping the midpoint index `⟨M, _⟩`. -/
def removeMidIdx {M : ℕ} : Fin (2 * M) → Fin (2 * M + 1) :=
  (⟨M, by omega⟩ : Fin (2 * M + 1)).succAbove

/-- Definitional equality for `Papers.arxiv_2609_15831.removeMidIdx`. -/
lemma removeMidIdx_def {M : ℕ} :
    (removeMidIdx : Fin (2 * M) → Fin (2 * M + 1)) =
      (⟨M, by omega⟩ : Fin (2 * M + 1)).succAbove := rfl

/-- Evaluation of `Papers.arxiv_2609_15831.removeMidIdx` at `i : Fin (2 * M)`. -/
@[simp, grind =]
lemma removeMidIdx_apply {M : ℕ} (i : Fin (2 * M)) :
    removeMidIdx i = (⟨M, by omega⟩ : Fin (2 * M + 1)).succAbove i := rfl

/-- `removeMidIdx` commutes with index reversal `Fin.rev`. -/
theorem removeMidIdx_rev {M : ℕ} (i : Fin (2 * M)) :
    (removeMidIdx i).rev = removeMidIdx i.rev := by
  have hmid : (⟨M, by omega⟩ : Fin (2 * M + 1)).rev = ⟨M, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  rw [removeMidIdx_apply, removeMidIdx_apply, Fin.rev_succAbove, hmid]

/-- Deleting the midpoint index preserves strict monotonicity of a stencil. -/
theorem strictMono_comp_removeMidIdx {M : ℕ} {a : Fin (2 * M + 1) → ℝ} (ha : StrictMono a) :
    StrictMono (a ∘ removeMidIdx) :=
  ha.comp (Fin.strictMono_succAbove _)

/-- Deleting the midpoint index from an odd-centered stencil produces an even-centered
stencil. -/
theorem IsCenteredStencil.comp_removeMidIdx {M : ℕ} {a : Fin (2 * M + 1) → ℝ}
    (ha : IsCenteredStencil a) : IsCenteredStencil (a ∘ removeMidIdx) :=
  fun i ↦ by rw [Function.comp_apply, Function.comp_apply, ← removeMidIdx_rev, ha]

/-- Deleting the midpoint index from an odd-length stencil leaves its positive-half nodes
unchanged. -/
theorem centeredEvenPosNodes_comp_removeMidIdx {M : ℕ} (a : Fin (2 * M + 1) → ℝ) :
    centeredEvenPosNodes (a ∘ removeMidIdx) = centeredOddPosNodes a := by
  funext n
  simp only [centeredEvenPosNodes_apply, centeredOddPosNodes_apply, Function.comp_apply,
    removeMidIdx_apply]
  congr 1
  have hle : (⟨M, by omega⟩ : Fin (2 * M + 1)) ≤
      ((Fin.natAdd M n).cast (two_mul M).symm).castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
    omega
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  ext
  simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
  omega

/-- A sum over `Fin (2 * M + 1)` decomposes into the midpoint term `g ⟨M, _⟩` plus the sum over
`Fin (2 * M)` via `removeMidIdx`. -/
theorem sum_fin_two_mul_add_one_eq_mid_add_removeMidIdx {α : Type*} [AddCommMonoid α] {M : ℕ}
    (g : Fin (2 * M + 1) → α) :
    ∑ i : Fin (2 * M + 1), g i = g ⟨M, by omega⟩ + ∑ j : Fin (2 * M), g (removeMidIdx j) := by
  simpa [removeMidIdx_apply] using Fin.sum_univ_succAbove g ⟨M, by omega⟩

end MidpointDeletion

section PairSums

/-- A sum over `Fin (2 * M)` splits into a sum over `n : Fin M` of paired opposite-index terms
`g ((Fin.natAdd M n).cast (two_mul M).symm).rev + g ((Fin.natAdd M n).cast (two_mul M).symm)`. -/
theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] {M : ℕ} (g : Fin (2 * M) → α) :
    ∑ i : Fin (2 * M), g i =
      ∑ n : Fin M,
        (g ((Fin.natAdd M n).cast (two_mul M).symm).rev +
          g ((Fin.natAdd M n).cast (two_mul M).symm)) := by
  have hcast :
      ∑ i : Fin (2 * M), g i = ∑ i : Fin (M + M), g (i.cast (two_mul M).symm) := by
    refine Fintype.sum_equiv (finCongr (two_mul M)) g (fun i ↦ g (i.cast (two_mul M).symm)) ?_
    intro i
    simp
  rw [hcast, Fin.sum_univ_add]
  have hleft :
      ∑ i : Fin M, g ((Fin.castAdd M i).cast (two_mul M).symm) =
        ∑ n : Fin M, g ((Fin.natAdd M n).cast (two_mul M).symm).rev := by
    refine Fintype.sum_equiv Fin.revPerm
      (fun i ↦ g ((Fin.castAdd M i).cast (two_mul M).symm))
      (fun n ↦ g ((Fin.natAdd M n).cast (two_mul M).symm).rev) ?_
    intro i
    congr 1
    ext
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.revPerm_apply, Fin.val_rev, Fin.val_natAdd]
    omega
  rw [hleft, ← Finset.sum_add_distrib]

/-- A sum over `Fin (2 * M + 1)` splits into the midpoint term `g ⟨M, _⟩` plus a sum over
`n : Fin M` of paired opposite-index terms
`g ((Fin.natAdd (M + 1) n).cast _).rev + g ((Fin.natAdd (M + 1) n).cast _)`. -/
theorem sum_fin_two_mul_add_one {α : Type*} [AddCommMonoid α] {M : ℕ}
    (g : Fin (2 * M + 1) → α) :
    ∑ i : Fin (2 * M + 1), g i =
      g ⟨M, by omega⟩ +
        ∑ n : Fin M,
          (g ((Fin.natAdd (M + 1) n).cast (by omega)).rev +
            g ((Fin.natAdd (M + 1) n).cast (by omega))) := by
  rw [sum_fin_two_mul_add_one_eq_mid_add_removeMidIdx, sum_fin_two_mul (fun j ↦ g (removeMidIdx j))]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpos :
      removeMidIdx ((Fin.natAdd M n).cast (two_mul M).symm) =
        (Fin.natAdd (M + 1) n).cast (by omega) := by
    have hle : (⟨M, by omega⟩ : Fin (2 * M + 1)) ≤
        ((Fin.natAdd M n).cast (two_mul M).symm).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd]
      omega
    rw [removeMidIdx_apply, Fin.succAbove_of_le_castSucc _ _ hle]
    ext
    simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
    omega
  rw [← removeMidIdx_rev, hpos]

end PairSums

section ParityMoments

/-- For an even-centered stencil `a` and symmetric coefficients `c`, every odd-power moment
`∑ i : Fin (2 * M), c i * a i ^ m` vanishes. -/
theorem sum_even_symm_mul_pow_odd {M m : ℕ} {a c : Fin (2 * M) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSymmetricCoeffs c) (hm : Odd m) :
    ∑ i : Fin (2 * M), c i * a i ^ m = 0 := by
  rw [sum_fin_two_mul]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

/-- For an even-centered stencil `a` and symmetric coefficients `c`, every even-power moment
`∑ i : Fin (2 * M), c i * a i ^ m` doubles the positive-half sum. -/
theorem sum_even_symm_mul_pow_even {M m : ℕ} {a c : Fin (2 * M) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSymmetricCoeffs c) (hm : Even m) :
    ∑ i : Fin (2 * M), c i * a i ^ m =
      2 * ∑ n : Fin M,
        c ((Fin.natAdd M n).cast (two_mul M).symm) *
          a ((Fin.natAdd M n).cast (two_mul M).symm) ^ m := by
  rw [sum_fin_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

/-- For an even-centered stencil `a` and skew-symmetric coefficients `c`, every even-power moment
`∑ i : Fin (2 * M), c i * a i ^ m` vanishes. -/
theorem sum_even_skew_mul_pow_even {M m : ℕ} {a c : Fin (2 * M) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSkewSymmetricCoeffs c) (hm : Even m) :
    ∑ i : Fin (2 * M), c i * a i ^ m = 0 := by
  rw [sum_fin_two_mul]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

/-- For an even-centered stencil `a` and skew-symmetric coefficients `c`, every odd-power moment
`∑ i : Fin (2 * M), c i * a i ^ m` doubles the positive-half sum. -/
theorem sum_even_skew_mul_pow_odd {M m : ℕ} {a c : Fin (2 * M) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSkewSymmetricCoeffs c) (hm : Odd m) :
    ∑ i : Fin (2 * M), c i * a i ^ m =
      2 * ∑ n : Fin M,
        c ((Fin.natAdd M n).cast (two_mul M).symm) *
          a ((Fin.natAdd M n).cast (two_mul M).symm) ^ m := by
  rw [sum_fin_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

/-- For an odd-centered stencil `a` and symmetric coefficients `c`, every odd-power moment
`∑ i : Fin (2 * M + 1), c i * a i ^ m` vanishes. -/
theorem sum_odd_symm_mul_pow_odd {M m : ℕ} {a c : Fin (2 * M + 1) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSymmetricCoeffs c) (hm : Odd m) :
    ∑ i : Fin (2 * M + 1), c i * a i ^ m = 0 := by
  rw [sum_fin_two_mul_add_one, ha.mid_eq_zero, zero_pow hm.pos.ne', mul_zero, zero_add]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

/-- For an odd-length stencil with symmetric coefficients `c`, the zeroth-power moment
`∑ i : Fin (2 * M + 1), c i * a i ^ 0` equals `c ⟨M, _⟩ + 2 * ∑ n : Fin M, c (...)`. -/
theorem sum_odd_symm_mul_pow_zero {M : ℕ} (a : Fin (2 * M + 1) → ℝ) {c : Fin (2 * M + 1) → ℝ}
    (hc : IsSymmetricCoeffs c) :
    ∑ i : Fin (2 * M + 1), c i * a i ^ 0 =
      c ⟨M, by omega⟩ + 2 * ∑ n : Fin M, c ((Fin.natAdd (M + 1) n).cast (by omega)) := by
  simp only [pow_zero, mul_one]
  rw [sum_fin_two_mul_add_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hc]
  ring

/-- For an odd-centered stencil `a` and symmetric coefficients `c`, every positive even-power
moment `∑ i : Fin (2 * M + 1), c i * a i ^ m` (`0 < m`) doubles the positive-half sum. -/
theorem sum_odd_symm_mul_pow_even_pos {M m : ℕ} {a c : Fin (2 * M + 1) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSymmetricCoeffs c) (hm : Even m) (hm_pos : 0 < m) :
    ∑ i : Fin (2 * M + 1), c i * a i ^ m =
      2 * ∑ n : Fin M,
        c ((Fin.natAdd (M + 1) n).cast (by omega)) *
          a ((Fin.natAdd (M + 1) n).cast (by omega)) ^ m := by
  rw [sum_fin_two_mul_add_one, ha.mid_eq_zero, zero_pow hm_pos.ne', mul_zero, zero_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

/-- For an odd-centered stencil `a` and skew-symmetric coefficients `c`, every even-power moment
`∑ i : Fin (2 * M + 1), c i * a i ^ m` vanishes (including `m = 0`). -/
theorem sum_odd_skew_mul_pow_even {M m : ℕ} {a c : Fin (2 * M + 1) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSkewSymmetricCoeffs c) (hm : Even m) :
    ∑ i : Fin (2 * M + 1), c i * a i ^ m = 0 := by
  rw [sum_fin_two_mul_add_one, hc.mid_eq_zero, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

/-- For an odd-centered stencil `a` and skew-symmetric coefficients `c`, every odd-power moment
`∑ i : Fin (2 * M + 1), c i * a i ^ m` doubles the positive-half sum. -/
theorem sum_odd_skew_mul_pow_odd {M m : ℕ} {a c : Fin (2 * M + 1) → ℝ}
    (ha : IsCenteredStencil a) (hc : IsSkewSymmetricCoeffs c) (hm : Odd m) :
    ∑ i : Fin (2 * M + 1), c i * a i ^ m =
      2 * ∑ n : Fin M,
        c ((Fin.natAdd (M + 1) n).cast (by omega)) *
          a ((Fin.natAdd (M + 1) n).cast (by omega)) ^ m := by
  rw [sum_fin_two_mul_add_one, hc.mid_eq_zero, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hc, ha, hm.neg_pow]
  ring

end ParityMoments

end Papers.arxiv_2609_15831
