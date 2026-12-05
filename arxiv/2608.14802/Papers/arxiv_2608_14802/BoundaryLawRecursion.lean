module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary-Law Recursions, Spin-Flip Kernel, and Root Marginal Lipschitz Bound

Simplex geometry, time-independent and time-dependent boundary-law recursions (`f`, `F`,
`H_t^{[k]}`, `G_t^{[k]}`, `g_t^{[k]}`), the single-site symmetric spin-flip semigroup `P_t`, and
the global `ℓ¹` Lipschitz bound on root conditional probabilities `R_{t,k}` on finite spin
alphabets `S` under standard Lean axioms (`arXiv:2608.14802v1`).

## Main declarations

- **Simplex, `ℓ¹` norm, and transfer operators**: `simplex` (weight range of
  `Convexity.StdSimplex ℝ S`), `simplexRelInterior`, `simplexTangent`, `l1Norm`,
  `IsPosSymmetricTransfer`, `transferLinear`, `minTransfer`, `maxTransfer`.
- **Time-independent recursions (`f`, `F`)**: `IsHomBoundaryLaw`, `homRecursion`,
  `homRecursion_eq_self_iff_isHomBoundaryLaw`, `inhomRecursion`, `inhomRecursion_const`,
  `inhomRecursion_comp_perm`.
- **Spin-flip semigroup and time-dependent recursions**: `spinFlipProb`, `spinFlipOffDiag`,
  `sum_spinFlipProb_mul`, `spinFlipEps`, `spinFlipFieldMap`, `timeDepInhomRecursion`,
  `timeDepHomRecursion`.
- **Root conditional probabilities and Lipschitz bound**: `rootWeight`, `rootPartition`,
  `relativeRootWeight`, `rootMarginal`, `rootMarginal_eq_add_mul_relativeRootWeight`,
  `abs_relativeRootWeight_sub_le`, `abs_rootMarginal_sub_le`.

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{eq: Definition boundary law equation}`, `\label{eq:
Equivalent representation of H_t^{[k]}}`, `\label{eq: Rewrite R_{t,2}}`, and `\label{lem: Upper
bound root marginals}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset Convexity

/-! ### 1. Simplex Geometry, `ℓ¹` Norm, and Transfer Operators -/

/-- Standard probability simplex in `S → ℝ`, realized as the coordinate weight-vector range of
`Convexity.StdSimplex ℝ S`. -/
def simplex (S : Type*) : Set (S → ℝ) := Set.range fun t : StdSimplex ℝ S ↦ ⇑t.weights
theorem simplex_def (S : Type*) : simplex S = Set.range fun t : StdSimplex ℝ S ↦ ⇑t.weights := rfl

theorem mem_simplex_iff {S : Type*} [Fintype S] {v : S → ℝ} :
    v ∈ simplex S ↔ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 := StdSimplex.mem_range_toFun_comp_weights_iff
theorem convex_simplex (S : Type*) : Convex ℝ (simplex S) :=
  StdSimplex.convex_range_toFun_comp_weights ℝ S
theorem isCompact_simplex (S : Type*) [Finite S] : IsCompact (simplex S) :=
  isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuous
theorem nonempty_of_mem_simplex {S : Type*} {v : S → ℝ} (hv : v ∈ simplex S) : Nonempty S := by
  rcases hv with ⟨t, rfl⟩; exact t.nonempty
theorem nonneg_of_mem_simplex {S : Type*} {v : S → ℝ} (hv : v ∈ simplex S) (i : S) : 0 ≤ v i := by
  rcases hv with ⟨t, rfl⟩; exact t.weights_nonneg i
theorem exists_pos_of_mem_simplex {S : Type*} {v : S → ℝ} (hv : v ∈ simplex S) : ∃ i, 0 < v i := by
  rcases hv with ⟨t, rfl⟩; obtain ⟨i, hi⟩ := t.support_weights_nonempty
  exact ⟨i, lt_of_le_of_ne (t.weights_nonneg i) (Finsupp.mem_support_iff.mp hi).symm⟩

/-- Relative interior `{v ∈ simplex S | ∀ i, 0 < v i}` of the standard simplex. -/
def simplexRelInterior (S : Type*) : Set (S → ℝ) := {v ∈ simplex S | ∀ i, 0 < v i}
/-- Defining equation for `simplexRelInterior`. -/
theorem simplexRelInterior_def (S : Type*) :
    simplexRelInterior S = {v ∈ simplex S | ∀ i, 0 < v i} := rfl
/-- Every element of `simplexRelInterior S` belongs to `simplex S`. -/
theorem simplexRelInterior_subset_simplex (S : Type*) :
    simplexRelInterior S ⊆ simplex S := fun _ hv ↦ hv.1
@[simp] theorem mem_simplexRelInterior_iff {S : Type*} {v : S → ℝ} :
    v ∈ simplexRelInterior S ↔ v ∈ simplex S ∧ ∀ i, 0 < v i := Iff.rfl

/-- Zero-sum tangent subspace `{h : S → ℝ | ∑ i, h i = 0}` to the standard simplex. -/
def simplexTangent (S : Type*) [Fintype S] : Submodule ℝ (S → ℝ) where
  carrier := {h : S → ℝ | ∑ i, h i = 0}
  add_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq] at ha hb ⊢; simp [sum_add_distrib, ha, hb]
  zero_mem' := by simp
  smul_mem' c {a} ha := by rw [Set.mem_ofPred_eq] at ha ⊢; simp [← mul_sum, ha]

/-- Predicate stating that `Q : S → S → ℝ` is symmetric and entrywise strictly positive. -/
def IsPosSymmetricTransfer {S : Type*} (Q : S → S → ℝ) : Prop :=
  (∀ i j, Q i j = Q j i) ∧ ∀ i j, 0 < Q i j
@[simp] theorem isPosSymmetricTransfer_iff {S : Type*} {Q : S → S → ℝ} :
    IsPosSymmetricTransfer Q ↔ (∀ i j, Q i j = Q j i) ∧ ∀ i j, 0 < Q i j := Iff.rfl
theorem IsPosSymmetricTransfer.symm {S : Type*} {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) (i j : S) : Q i j = Q j i := hQ.1 i j
theorem IsPosSymmetricTransfer.pos {S : Type*} {Q : S → S → ℝ}
    (hQ : IsPosSymmetricTransfer Q) (i j : S) : 0 < Q i j := hQ.2 i j

section SimplexFintype

variable {S : Type*} [Fintype S]

theorem sum_eq_one_of_mem_simplex {v : S → ℝ} (hv : v ∈ simplex S) : ∑ i, v i = 1 :=
  (mem_simplex_iff.mp hv).2
theorem mem_simplexRelInterior_iff_pos_and_sum {v : S → ℝ} :
    v ∈ simplexRelInterior S ↔ (∀ i, 0 < v i) ∧ ∑ i, v i = 1 :=
  ⟨fun ⟨hv, hpos⟩ ↦ ⟨hpos, sum_eq_one_of_mem_simplex hv⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨mem_simplex_iff.mpr ⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩⟩

/-- `simplexRelInterior S` is relatively open in the affine hyperplane `{v | ∑ i, v i = 1}`. -/
theorem isOpen_affine_preimage_simplexRelInterior :
    IsOpen ((Subtype.val : {v : S → ℝ | ∑ i, v i = 1} → S → ℝ) ⁻¹' simplexRelInterior S) := by
  have hopen : IsOpen {v : S → ℝ | ∀ i, 0 < v i} := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have heq : (Subtype.val : {v : S → ℝ | ∑ i, v i = 1} → S → ℝ) ⁻¹' simplexRelInterior S =
      Subtype.val ⁻¹' {v : S → ℝ | ∀ i, 0 < v i} := by
    ext ⟨v, hv⟩; rw [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_preimage, mem_simplexRelInterior_iff_pos_and_sum, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hv⟩⟩
  exact heq ▸ hopen.preimage continuous_subtype_val

@[simp] theorem mem_simplexTangent_iff {h : S → ℝ} : h ∈ simplexTangent S ↔ ∑ i, h i = 0 := Iff.rfl
theorem sub_mem_simplexTangent {u v : S → ℝ} (hu : u ∈ simplex S) (hv : v ∈ simplex S) :
    u - v ∈ simplexTangent S := by
  simp [sum_sub_distrib, sum_eq_one_of_mem_simplex hu, sum_eq_one_of_mem_simplex hv]

/-- Finite-dimensional `ℓ¹` norm `‖v‖₁ = ∑ i, |v i|` on `S → ℝ`. -/
def l1Norm (v : S → ℝ) : ℝ := ∑ i, |v i|
theorem l1Norm_def (v : S → ℝ) : l1Norm v = ∑ i, |v i| := rfl
theorem l1Norm_nonneg (v : S → ℝ) : 0 ≤ l1Norm v := sum_nonneg fun i _ ↦ abs_nonneg (v i)
@[simp] theorem l1Norm_eq_zero_iff {v : S → ℝ} : l1Norm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp ?_, fun h ↦ by simp [h, l1Norm]⟩
  exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (v j)).mp h i (mem_univ i)
theorem l1Norm_add_le (u v : S → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  rw [l1Norm, l1Norm, l1Norm, ← sum_add_distrib]; exact sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)
theorem l1Norm_smul (c : ℝ) (v : S → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp [l1Norm, abs_mul, mul_sum]
theorem l1Norm_of_nonneg {v : S → ℝ} (hv : ∀ i, 0 ≤ v i) : l1Norm v = ∑ i, v i :=
  sum_congr rfl fun i _ ↦ abs_of_nonneg (hv i)
@[simp] theorem l1Norm_eq_one_of_mem_simplex {v : S → ℝ} (hv : v ∈ simplex S) : l1Norm v = 1 := by
  rw [l1Norm_of_nonneg (nonneg_of_mem_simplex hv), sum_eq_one_of_mem_simplex hv]

/-- Linear action `(Qv)_i = ∑ j, Q i j * v j` of a transfer operator `Q` on `S → ℝ`. -/
def transferLinear (Q : S → S → ℝ) (v : S → ℝ) (i : S) : ℝ := ∑ j, Q i j * v j
@[simp] theorem transferLinear_apply (Q : S → S → ℝ) (v : S → ℝ) (i : S) :
    transferLinear Q v i = ∑ j, Q i j * v j := rfl

/-- Minimum entry `min_{a, b ∈ S} Q a b` of `Q` on a nonempty finite alphabet. -/
def minTransfer [Nonempty S] (Q : S → S → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun p : S × S ↦ Q p.1 p.2
theorem minTransfer_def [Nonempty S] (Q : S → S → ℝ) :
    minTransfer Q = univ.inf' univ_nonempty fun p : S × S ↦ Q p.1 p.2 := rfl

/-- Maximum entry `max_{a, b ∈ S} Q a b` of `Q` on a nonempty finite alphabet. -/
def maxTransfer [Nonempty S] (Q : S → S → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : S × S ↦ Q p.1 p.2
theorem maxTransfer_def [Nonempty S] (Q : S → S → ℝ) :
    maxTransfer Q = univ.sup' univ_nonempty fun p : S × S ↦ Q p.1 p.2 := rfl

theorem minTransfer_le [Nonempty S] (Q : S → S → ℝ) (i j : S) : minTransfer Q ≤ Q i j :=
  inf'_le (fun p : S × S ↦ Q p.1 p.2) (mem_univ (i, j))
theorem le_maxTransfer [Nonempty S] (Q : S → S → ℝ) (i j : S) : Q i j ≤ maxTransfer Q :=
  le_sup' (fun p : S × S ↦ Q p.1 p.2) (mem_univ (i, j))
theorem minTransfer_pos [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ i j, 0 < Q i j) :
    0 < minTransfer Q := (lt_inf'_iff _).mpr fun p _ ↦ hQ p.1 p.2

theorem minTransfer_le_transferLinear [Nonempty S] (Q : S → S → ℝ) {v : S → ℝ}
    (hv : v ∈ simplex S) (i : S) : minTransfer Q ≤ transferLinear Q v i := by
  rw [← mul_one (minTransfer Q), ← sum_eq_one_of_mem_simplex hv, mul_sum]
  exact sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (minTransfer_le Q i j) (nonneg_of_mem_simplex hv j)

theorem transferLinear_le_maxTransfer [Nonempty S] (Q : S → S → ℝ) {v : S → ℝ}
    (hv : v ∈ simplex S) (i : S) : transferLinear Q v i ≤ maxTransfer Q := by
  refine (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (le_maxTransfer Q i j)
    (nonneg_of_mem_simplex hv j)).trans_eq ?_
  rw [← mul_sum, sum_eq_one_of_mem_simplex hv, mul_one]

theorem transferLinear_pos {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b) {v : S → ℝ}
    (hv : v ∈ simplex S) (i : S) : 0 < transferLinear Q v i := by
  have : Nonempty S := nonempty_of_mem_simplex hv
  exact (minTransfer_pos hQ).trans_le (minTransfer_le_transferLinear Q hv i)

/-- Coordinatewise `ℓ¹` Lipschitz estimate `|(Qu)_i - (Qv)_i| ≤ maxTransfer Q * ‖u - v‖₁`. -/
theorem abs_transferLinear_sub_le [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 ≤ Q a b)
    (u v : S → ℝ) (i : S) :
    |transferLinear Q u i - transferLinear Q v i| ≤ maxTransfer Q * l1Norm (u - v) := by
  have hsub : transferLinear Q u i - transferLinear Q v i = ∑ j, Q i j * (u j - v j) := by
    simp [transferLinear, ← sum_sub_distrib, mul_sub]
  rw [hsub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ ?_).trans_eq (mul_sum _ _ _).symm)
  rw [abs_mul, abs_of_nonneg (hQ i j)]
  exact mul_le_mul_of_nonneg_right (le_maxTransfer Q i j) (abs_nonneg _)

/-! ### 2. Time-Independent Boundary-Law Recursions (`f` and `F`) -/

/-- Unnormalized homogeneous boundary-law equation `l_j = c ((Ql)_j)^d` with `l > 0` and `c > 0`. -/
def IsHomBoundaryLaw (Q : S → S → ℝ) (d : ℕ) (l : S → ℝ) : Prop :=
  (∀ i, 0 < l i) ∧ ∃ c > 0, ∀ j, l j = c * (transferLinear Q l j) ^ d
@[simp] theorem isHomBoundaryLaw_iff {Q : S → S → ℝ} {d : ℕ} {l : S → ℝ} :
    IsHomBoundaryLaw Q d l ↔ (∀ i, 0 < l i) ∧ ∃ c > 0, ∀ j, l j = c * (transferLinear Q l j) ^ d :=
  Iff.rfl

/-- Normalized time-independent homogeneous recursion `f(v)_i = ((Qv)_i)^d / ∑ k, ((Qv)_k)^d`. -/
noncomputable def homRecursion (Q : S → S → ℝ) (d : ℕ) (v : S → ℝ) (i : S) : ℝ :=
  (transferLinear Q v i) ^ d / ∑ k, (transferLinear Q v k) ^ d
@[simp] theorem homRecursion_apply (Q : S → S → ℝ) (d : ℕ) (v : S → ℝ) (i : S) :
    homRecursion Q d v i = (transferLinear Q v i) ^ d / ∑ k, (transferLinear Q v k) ^ d := rfl

theorem sum_transferLinear_pow_pos {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b) (d : ℕ)
    {v : S → ℝ} (hv : v ∈ simplex S) : 0 < ∑ k, (transferLinear Q v k) ^ d := by
  have : Nonempty S := nonempty_of_mem_simplex hv
  exact sum_pos (fun k _ ↦ pow_pos (transferLinear_pos hQ hv k) d) univ_nonempty
theorem homRecursion_mem_simplexRelInterior {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b) (d : ℕ)
    {v : S → ℝ} (hv : v ∈ simplex S) : homRecursion Q d v ∈ simplexRelInterior S := by
  have hden := sum_transferLinear_pow_pos hQ d hv
  refine mem_simplexRelInterior_iff_pos_and_sum.mpr
    ⟨fun i ↦ div_pos (pow_pos (transferLinear_pos hQ hv i) d) hden, ?_⟩
  simp_rw [homRecursion_apply, ← sum_div]; exact div_self hden.ne'
theorem homRecursion_mem_simplex {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b) (d : ℕ)
    {v : S → ℝ} (hv : v ∈ simplex S) : homRecursion Q d v ∈ simplex S :=
  (homRecursion_mem_simplexRelInterior hQ d hv).1
theorem mem_simplexRelInterior_of_homRecursion_eq {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} {l : S → ℝ} (hl : l ∈ simplex S) (hfp : homRecursion Q d l = l) :
    l ∈ simplexRelInterior S := hfp ▸ homRecursion_mem_simplexRelInterior hQ d hl
theorem isHomBoundaryLaw_of_homRecursion_eq {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} {l : S → ℝ} (hl : l ∈ simplex S) (hfp : homRecursion Q d l = l) :
    IsHomBoundaryLaw Q d l := by
  have hri := mem_simplexRelInterior_of_homRecursion_eq hQ hl hfp
  refine ⟨hri.2, (∑ k, (transferLinear Q l k) ^ d)⁻¹,
    inv_pos.mpr (sum_transferLinear_pow_pos hQ d hl), fun j ↦ ?_⟩
  have hj := congr_fun hfp j; rwa [homRecursion_apply, div_eq_inv_mul, eq_comm] at hj

/-- Normalizing any solution of `IsHomBoundaryLaw Q d l` yields a fixed point of `homRecursion Q d`
in `simplexRelInterior S`. -/
theorem homRecursion_div_sum_eq_self [Nonempty S] {Q : S → S → ℝ} {d : ℕ} {l : S → ℝ}
    (hl : IsHomBoundaryLaw Q d l) : (fun i ↦ l i / ∑ k, l k) ∈ simplexRelInterior S ∧
      homRecursion Q d (fun i ↦ l i / ∑ k, l k) = fun i ↦ l i / ∑ k, l k := by
  rcases hl with ⟨hlpos, c, hcpos, hceq⟩; let s : ℝ := ∑ k, l k
  have hs : 0 < s := sum_pos (fun k _ ↦ hlpos k) univ_nonempty
  refine ⟨mem_simplexRelInterior_iff_pos_and_sum.mpr
    ⟨fun i ↦ div_pos (hlpos i) hs, by rw [← sum_div]; exact div_self hs.ne'⟩, funext fun i ↦ ?_⟩
  have hpow : ∀ j, (transferLinear Q (fun m ↦ l m / s) j) ^ d = l j / (c * s ^ d) := fun j ↦ by
    have htr : transferLinear Q (fun m ↦ l m / s) j = transferLinear Q l j / s := by
      simp_rw [transferLinear_apply, ← mul_div_assoc, ← sum_div]
    rw [htr, div_pow, show (transferLinear Q l j) ^ d = l j / c by
      rw [hceq j, mul_div_cancel_left₀ _ hcpos.ne'], div_div]
  change homRecursion Q d (fun m ↦ l m / s) i = l i / s
  simp_rw [homRecursion_apply, hpow, ← sum_div]
  change (l i / (c * s ^ d)) / (s / (c * s ^ d)) = l i / s
  have hden_ne : c * s ^ d ≠ 0 := mul_ne_zero hcpos.ne' (pow_ne_zero d hs.ne')
  field_simp [hs.ne', hden_ne]

/-- On `simplex S`, fixed points of `homRecursion Q d` coincide with `IsHomBoundaryLaw Q d`. -/
theorem homRecursion_eq_self_iff_isHomBoundaryLaw {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} {l : S → ℝ} (hl : l ∈ simplex S) : homRecursion Q d l = l ↔ IsHomBoundaryLaw Q d l := by
  refine ⟨isHomBoundaryLaw_of_homRecursion_eq hQ hl, fun hbl ↦ ?_⟩
  have : Nonempty S := nonempty_of_mem_simplex hl
  simpa [sum_eq_one_of_mem_simplex hl] using (homRecursion_div_sum_eq_self hbl).2

/-- Normalized time-independent inhomogeneous recursion
`F(v)_i = (∏ r, (Q v_r)_i) / ∑ k, ∏ r, (Q v_r)_k`. -/
noncomputable def inhomRecursion (Q : S → S → ℝ) {d : ℕ} (v : Fin d → S → ℝ) (i : S) : ℝ :=
  (∏ r : Fin d, transferLinear Q (v r) i) / ∑ k, ∏ r : Fin d, transferLinear Q (v r) k
@[simp] theorem inhomRecursion_apply (Q : S → S → ℝ) {d : ℕ} (v : Fin d → S → ℝ) (i : S) :
    inhomRecursion Q v i =
      (∏ r : Fin d, transferLinear Q (v r) i) / ∑ k, ∏ r : Fin d, transferLinear Q (v r) k := rfl
theorem sum_prod_transferLinear_pos [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} {v : Fin d → S → ℝ} (hv : ∀ r, v r ∈ simplex S) :
    0 < ∑ k, ∏ r : Fin d, transferLinear Q (v r) k :=
  sum_pos (fun k _ ↦ prod_pos fun r _ ↦ transferLinear_pos hQ (hv r) k) univ_nonempty
theorem inhomRecursion_mem_simplexRelInterior [Nonempty S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {d : ℕ} {v : Fin d → S → ℝ} (hv : ∀ r, v r ∈ simplex S) :
    inhomRecursion Q v ∈ simplexRelInterior S := by
  have hden := sum_prod_transferLinear_pos hQ hv
  refine mem_simplexRelInterior_iff_pos_and_sum.mpr
    ⟨fun i ↦ div_pos (prod_pos fun r _ ↦ transferLinear_pos hQ (hv r) i) hden, ?_⟩
  simp_rw [inhomRecursion_apply, ← sum_div]; exact div_self hden.ne'
theorem inhomRecursion_mem_simplex [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} {v : Fin d → S → ℝ} (hv : ∀ r, v r ∈ simplex S) :
    inhomRecursion Q v ∈ simplex S := (inhomRecursion_mem_simplexRelInterior hQ hv).1

/-- Diagonal reduction `F(v, …, v) = f(v)`. -/
@[simp] theorem inhomRecursion_const (Q : S → S → ℝ) (d : ℕ) (v : S → ℝ) :
    inhomRecursion Q (fun _ : Fin d ↦ v) = homRecursion Q d v := by
  ext i; simp [inhomRecursion_apply, homRecursion_apply]

/-- Permutation invariance `F(v ∘ σ) = F(v)` across incoming subtree messages. -/
theorem inhomRecursion_comp_perm (Q : S → S → ℝ) {d : ℕ} (v : Fin d → S → ℝ)
    (σ : Equiv.Perm (Fin d)) : inhomRecursion Q (v ∘ σ) = inhomRecursion Q v := by
  ext i
  have hprod : ∀ k, (∏ r : Fin d, transferLinear Q (v (σ r)) k) =
      ∏ r : Fin d, transferLinear Q (v r) k :=
    fun k ↦ Equiv.prod_comp σ fun r ↦ transferLinear Q (v r) k
  simp only [inhomRecursion_apply, Function.comp_def, hprod]

end SimplexFintype

/-! ### 3. Independent Spin-Flip Kernel `P_t` and Time-Dependent Recursions -/

section SpinFlipDefs
variable (S : Type*) [Fintype S]

/-- Single-site symmetric spin-flip transition kernel
`P_t(i, j) = 1 / q + (δ_{i,j} - 1 / q) exp(-(q / (q - 1)) t)` for `q = |S|`. -/
noncomputable def spinFlipProb (t : ℝ) (i j : S) : ℝ := by
  classical exact 1 / (Fintype.card S : ℝ) +
    ((if i = j then (1 : ℝ) else 0) - 1 / (Fintype.card S : ℝ)) *
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t)

/-- Common off-diagonal transition probability `(1 / q) (1 - exp(-(q / (q - 1)) t))`. -/
noncomputable def spinFlipOffDiag (t : ℝ) : ℝ :=
  1 / (Fintype.card S : ℝ) *
    (1 - Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t))
theorem spinFlipOffDiag_def (t : ℝ) : spinFlipOffDiag S t = 1 / (Fintype.card S : ℝ) *
    (1 - Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t)) := rfl

/-- Relative spin-flip perturbation vector `ε_{t,i}^{[k]} = q P_t(i, k) - 1`. -/
noncomputable def spinFlipEps (t : ℝ) (k i : S) : ℝ :=
  (Fintype.card S : ℝ) * spinFlipProb S t i k - 1
theorem spinFlipEps_def (t : ℝ) (k i : S) :
    spinFlipEps S t k i = (Fintype.card S : ℝ) * spinFlipProb S t i k - 1 := rfl

/-- Local spin-flip field map `H_t^{[k]}(v)_i = P_t(i, k) v_i / ∑ j, P_t(j, k) v_j`. -/
noncomputable def spinFlipFieldMap (t : ℝ) (k : S) (v : S → ℝ) (i : S) : ℝ :=
  (spinFlipProb S t i k * v i) / ∑ j, spinFlipProb S t j k * v j
end SpinFlipDefs

section SpinFlipTheory
variable {S : Type*} [Fintype S]

@[simp] theorem spinFlipProb_self (t : ℝ) (i : S) :
    spinFlipProb S t i i = 1 / (Fintype.card S : ℝ) + (1 - 1 / (Fintype.card S : ℝ)) *
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) := by simp [spinFlipProb]
theorem spinFlipProb_of_ne (t : ℝ) {i j : S} (hij : i ≠ j) :
    spinFlipProb S t i j = spinFlipOffDiag S t := by
  classical rw [spinFlipProb, ite_eq_right_iff.mpr fun h ↦ (hij h).elim, spinFlipOffDiag]; ring

/-- Symmetry `P_t(i, j) = P_t(j, i)` of `spinFlipProb`. -/
theorem spinFlipProb_symm (t : ℝ) (i j : S) : spinFlipProb S t i j = spinFlipProb S t j i := by
  classical by_cases hij : i = j
  · subst hij; rfl
  · rw [spinFlipProb_of_ne t hij, spinFlipProb_of_ne t (Ne.symm hij)]

/-- At time `t = 0`, `spinFlipProb S 0 i i = 1`. -/
theorem spinFlipProb_zero_self (i : S) : spinFlipProb S 0 i i = 1 := by
  rw [spinFlipProb_self]; simp
theorem spinFlipProb_zero_of_ne {i j : S} (hij : i ≠ j) : spinFlipProb S 0 i j = 0 := by
  rw [spinFlipProb_of_ne 0 hij, spinFlipOffDiag]; simp
theorem spinFlipProb_diag_sub_offDiag (t : ℝ) {i j : S} (hij : i ≠ j) :
    spinFlipProb S t i i - spinFlipProb S t i j =
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) := by
  rw [spinFlipProb_self, spinFlipProb_of_ne t hij, spinFlipOffDiag]; ring

private theorem spinFlipRate_pos [Nontrivial S] :
    0 < (Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1) := by
  have hcard : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  exact div_pos (by linarith) (by linarith)
theorem spinFlipProb_self_pos [Nontrivial S] (t : ℝ) (i : S) : 0 < spinFlipProb S t i i := by
  have hcard : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  have h1q : 0 ≤ 1 - 1 / (Fintype.card S : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  rw [spinFlipProb_self]
  exact add_pos_of_pos_of_nonneg (div_pos zero_lt_one (by linarith))
    (mul_nonneg h1q (Real.exp_pos _).le)
theorem spinFlipProb_nonneg [Nontrivial S] {t : ℝ} (ht : 0 ≤ t) (i j : S) :
    0 ≤ spinFlipProb S t i j := by
  classical by_cases hij : i = j
  · exact hij ▸ (spinFlipProb_self_pos t i).le
  · have hrate := spinFlipRate_pos (S := S); rw [spinFlipProb_of_ne t hij, spinFlipOffDiag]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))

/-- Strict positivity `0 < P_t(i, j)` for `t > 0` and `|S| ≥ 2`. -/
theorem spinFlipProb_pos [Nontrivial S] {t : ℝ} (ht : 0 < t) (i j : S) :
    0 < spinFlipProb S t i j := by
  classical by_cases hij : i = j
  · exact hij ▸ spinFlipProb_self_pos t i
  · have hcard : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
    have hrate := spinFlipRate_pos (S := S); rw [spinFlipProb_of_ne t hij, spinFlipOffDiag]
    exact mul_pos (div_pos zero_lt_one (by linarith))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))

/-- Row stochasticity `∑ j, P_t(i, j) = 1`. -/
@[simp] theorem sum_spinFlipProb_right [Nonempty S] (t : ℝ) (i : S) :
    ∑ j : S, spinFlipProb S t i j = 1 := by
  classical
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [spinFlipProb, sum_add_distrib, ← sum_mul, sum_sub_distrib]; simp [hcard]
@[simp] theorem sum_spinFlipProb_left [Nonempty S] (t : ℝ) (k : S) :
    ∑ i : S, spinFlipProb S t i k = 1 := by
  simp_rw [spinFlipProb_symm t _ k]; exact sum_spinFlipProb_right t k

/-- Chapman–Kolmogorov semigroup identity `∑ m, P_s(i, m) P_t(m, j) = P_{s + t}(i, j)`. -/
theorem sum_spinFlipProb_mul [Nonempty S] (s t : ℝ) (i j : S) :
    ∑ m : S, spinFlipProb S s i m * spinFlipProb S t m j = spinFlipProb S (s + t) i j := by
  classical
  have hq : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set α : ℝ := -((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1))
  set es : ℝ := Real.exp (α * s); set et : ℝ := Real.exp (α * t)
  let c : ℝ := 1 / (Fintype.card S : ℝ)
  have hexp : es * et = Real.exp (α * (s + t)) := by rw [← Real.exp_add]; congr 1; ring
  have hterm : ∀ m : S, spinFlipProb S s i m * spinFlipProb S t m j =
      c ^ 2 + (c * es) * ((if i = m then (1 : ℝ) else 0) - c) +
        (c * et) * ((if m = j then (1 : ℝ) else 0) - c) +
        (es * et) * ((if i = m then (1 : ℝ) else 0) * (if m = j then (1 : ℝ) else 0) -
          c * (if i = m then (1 : ℝ) else 0) - c * (if m = j then (1 : ℝ) else 0) + c ^ 2) :=
    fun m ↦ by simp only [spinFlipProb, α, es, et, c]; ring
  have hprod_sum : ∑ m : S, (if i = m then (1 : ℝ) else 0) * (if m = j then (1 : ℝ) else 0) =
      if i = j then (1 : ℝ) else 0 := by
    have hmul : ∀ m : S, (if i = m then (1 : ℝ) else 0) * (if m = j then (1 : ℝ) else 0) =
        if i = m then (if m = j then 1 else 0) else 0 := fun m ↦ by split_ifs <;> ring
    simp_rw [hmul, sum_ite_eq, mem_univ]; split_ifs <;> rfl
  simp_rw [hterm, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    hprod_sum]
  simp only [sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul,
    spinFlipProb, hexp, α, c]
  field_simp [hq]; ring

theorem spinFlipProb_eq_one_div_card_mul [Nonempty S] (t : ℝ) (k i : S) :
    spinFlipProb S t i k = (1 / (Fintype.card S : ℝ)) * (1 + spinFlipEps S t k i) := by
  have hq : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [spinFlipEps]; field_simp [hq]; ring
@[simp] theorem spinFlipEps_self [Nonempty S] (t : ℝ) (k : S) :
    spinFlipEps S t k k = ((Fintype.card S : ℝ) - 1) *
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) := by
  have hq : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [spinFlipEps, spinFlipProb_self]; field_simp [hq]; ring
theorem spinFlipEps_of_ne [Nonempty S] (t : ℝ) {k i : S} (hik : i ≠ k) :
    spinFlipEps S t k i =
      -Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) := by
  have hq : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [spinFlipEps, spinFlipProb_of_ne t hik, spinFlipOffDiag]; field_simp [hq]; ring

/-- Uniform bound `|ε_{t,i}^{[k]}| ≤ (q - 1) exp(-(q / (q - 1)) t)` (attained at `i = k`). -/
theorem abs_spinFlipEps_le [Nontrivial S] (t : ℝ) (k i : S) :
    |spinFlipEps S t k i| ≤ ((Fintype.card S : ℝ) - 1) *
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) := by
  classical
  have hcard : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  have hexp := Real.exp_pos (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t)
  by_cases hik : i = k
  · subst hik; rw [spinFlipEps_self, abs_of_nonneg (mul_nonneg (by linarith) hexp.le)]
  · rw [spinFlipEps_of_ne t hik, abs_neg, abs_of_pos hexp]; nlinarith

@[simp] theorem spinFlipFieldMap_apply (t : ℝ) (k : S) (v : S → ℝ) (i : S) :
    spinFlipFieldMap S t k v i =
      (spinFlipProb S t i k * v i) / ∑ j, spinFlipProb S t j k * v j := rfl
theorem sum_spinFlipProb_mul_pos [Nontrivial S] {t : ℝ} (k : S) {v : S → ℝ}
    (h : (0 < t ∧ v ∈ simplex S) ∨ (0 ≤ t ∧ v ∈ simplexRelInterior S)) :
    0 < ∑ j, spinFlipProb S t j k * v j := by
  rcases h with ⟨ht, hv⟩ | ⟨ht, hv⟩
  · obtain ⟨j₀, hj₀⟩ := exists_pos_of_mem_simplex hv
    exact sum_pos' (fun j _ ↦ mul_nonneg (spinFlipProb_nonneg ht.le j k)
      (nonneg_of_mem_simplex hv j)) ⟨j₀, mem_univ j₀, mul_pos (spinFlipProb_pos ht j₀ k) hj₀⟩
  · exact sum_pos' (fun j _ ↦ mul_nonneg (spinFlipProb_nonneg ht j k) (hv.2 j).le)
      ⟨k, mem_univ k, mul_pos (spinFlipProb_self_pos t k) (hv.2 k)⟩
theorem spinFlipFieldMap_mem_simplex [Nontrivial S] {t : ℝ} (k : S) {v : S → ℝ}
    (h : (0 < t ∧ v ∈ simplex S) ∨ (0 ≤ t ∧ v ∈ simplexRelInterior S)) :
    spinFlipFieldMap S t k v ∈ simplex S := by
  have hden := sum_spinFlipProb_mul_pos k h
  have ht : 0 ≤ t := h.elim (fun h1 ↦ h1.1.le) fun h2 ↦ h2.1
  have hv : v ∈ simplex S := h.elim (fun h1 ↦ h1.2) fun h2 ↦ h2.2.1
  refine mem_simplex_iff.mpr ⟨fun i ↦ div_nonneg
    (mul_nonneg (spinFlipProb_nonneg ht i k) (nonneg_of_mem_simplex hv i)) hden.le, ?_⟩
  simp_rw [spinFlipFieldMap_apply, ← sum_div]; exact div_self hden.ne'
theorem spinFlipFieldMap_mem_simplexRelInterior [Nontrivial S] {t : ℝ} (ht : 0 < t) (k : S)
    {v : S → ℝ} (hv : v ∈ simplexRelInterior S) :
    spinFlipFieldMap S t k v ∈ simplexRelInterior S :=
  ⟨spinFlipFieldMap_mem_simplex k (Or.inr ⟨ht.le, hv⟩), fun i ↦
    div_pos (mul_pos (spinFlipProb_pos ht i k) (hv.2 i))
      (sum_spinFlipProb_mul_pos k (Or.inr ⟨ht.le, hv⟩))⟩
theorem one_add_sum_spinFlipEps_mul {t : ℝ} (k : S) {v : S → ℝ} (hv : v ∈ simplex S) :
    1 + ∑ j, spinFlipEps S t k j * v j =
      (Fintype.card S : ℝ) * ∑ j, spinFlipProb S t j k * v j := by
  simp_rw [spinFlipEps, sub_mul, sum_sub_distrib, one_mul, sum_eq_one_of_mem_simplex hv, mul_assoc,
    ← mul_sum]; ring

/-- Perturbation representation `H_t^{[k]}(v)_i = ((1 + ε_{t,i}^{[k]}) v_i) / (1 + ⟨ε_t^{[k]}, v⟩)`
for `v ∈ simplex S`. -/
theorem spinFlipFieldMap_eq_eps_div (t : ℝ) (k : S) {v : S → ℝ} (hv : v ∈ simplex S) (i : S) :
    spinFlipFieldMap S t k v i =
      ((1 + spinFlipEps S t k i) * v i) / (1 + ∑ j, spinFlipEps S t k j * v j) := by
  have : Nonempty S := nonempty_of_mem_simplex hv
  have hq : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [one_add_sum_spinFlipEps_mul k hv, spinFlipFieldMap_apply,
    show (1 + spinFlipEps S t k i) * v i = (Fintype.card S : ℝ) * (spinFlipProb S t i k * v i) by
      rw [spinFlipEps]; ring,
    mul_div_mul_left _ _ hq]

/-- Time-dependent inhomogeneous normalized recursion `G_t^{[k]}(v) = H_t^{[k]}(F(v))`. -/
noncomputable def timeDepInhomRecursion (Q : S → S → ℝ) {d : ℕ} (t : ℝ) (k : S)
    (v : Fin d → S → ℝ) : S → ℝ := spinFlipFieldMap S t k (inhomRecursion Q v)
@[simp] theorem timeDepInhomRecursion_apply (Q : S → S → ℝ) {d : ℕ} (t : ℝ) (k : S)
    (v : Fin d → S → ℝ) (i : S) :
    timeDepInhomRecursion Q t k v i = spinFlipFieldMap S t k (inhomRecursion Q v) i := rfl
theorem timeDepInhomRecursion_eq_div_l1Norm [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (k : S) {v : Fin d → S → ℝ} (hv : ∀ r, v r ∈ simplex S) (i : S) :
    timeDepInhomRecursion Q t k v i = (spinFlipProb S t i k * inhomRecursion Q v i) /
      l1Norm (fun j ↦ spinFlipProb S t j k * inhomRecursion Q v j) := by
  have hF := inhomRecursion_mem_simplexRelInterior hQ hv
  rw [timeDepInhomRecursion_apply, spinFlipFieldMap_apply,
    l1Norm_of_nonneg fun j ↦ mul_nonneg (spinFlipProb_nonneg ht j k) (hF.2 j).le]
theorem timeDepInhomRecursion_eq_prod_div [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} (t : ℝ) (k : S) {v : Fin d → S → ℝ} (hv : ∀ r, v r ∈ simplex S) (i : S) :
    timeDepInhomRecursion Q t k v i =
      (spinFlipProb S t i k * ∏ r : Fin d, transferLinear Q (v r) i) /
        ∑ j, spinFlipProb S t j k * ∏ r : Fin d, transferLinear Q (v r) j := by
  simp_rw [timeDepInhomRecursion_apply, spinFlipFieldMap_apply, inhomRecursion_apply,
    ← mul_div_assoc, ← sum_div]
  exact div_div_div_cancel_right₀ (sum_prod_transferLinear_pos hQ hv).ne' _ _
theorem timeDepInhomRecursion_mem_simplex [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (k : S) {v : Fin d → S → ℝ} (hv : ∀ r, v r ∈ simplex S) :
    timeDepInhomRecursion Q t k v ∈ simplex S :=
  spinFlipFieldMap_mem_simplex k (Or.inr ⟨ht, inhomRecursion_mem_simplexRelInterior hQ hv⟩)
theorem timeDepInhomRecursion_mem_simplexRelInterior [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {d : ℕ} {t : ℝ} (ht : 0 < t) (k : S) {v : Fin d → S → ℝ}
    (hv : ∀ r, v r ∈ simplex S) : timeDepInhomRecursion Q t k v ∈ simplexRelInterior S :=
  spinFlipFieldMap_mem_simplexRelInterior ht k (inhomRecursion_mem_simplexRelInterior hQ hv)

/-- Time-dependent homogeneous normalized recursion `g_t^{[k]}(v) = G_t^{[k]}(v, …, v)`. -/
noncomputable def timeDepHomRecursion (Q : S → S → ℝ) (d : ℕ) (t : ℝ) (k : S) (v : S → ℝ) :
    S → ℝ := timeDepInhomRecursion Q (d := d) t k (fun _ : Fin d ↦ v)
theorem timeDepHomRecursion_def (Q : S → S → ℝ) (d : ℕ) (t : ℝ) (k : S) (v : S → ℝ) :
    timeDepHomRecursion Q d t k v =
      timeDepInhomRecursion Q (d := d) t k (fun _ : Fin d ↦ v) := rfl
@[simp] theorem timeDepHomRecursion_eq_spinFlipFieldMap_homRecursion (Q : S → S → ℝ) (d : ℕ)
    (t : ℝ) (k : S) (v : S → ℝ) :
    timeDepHomRecursion Q d t k v = spinFlipFieldMap S t k (homRecursion Q d v) := by
  rw [timeDepHomRecursion, timeDepInhomRecursion, inhomRecursion_const]
theorem timeDepHomRecursion_eq_pow_div {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b) (d : ℕ) (t : ℝ)
    (k : S) {v : S → ℝ} (hv : v ∈ simplex S) (i : S) :
    timeDepHomRecursion Q d t k v i = (spinFlipProb S t i k * (transferLinear Q v i) ^ d) /
      ∑ j, spinFlipProb S t j k * (transferLinear Q v j) ^ d := by
  have : Nonempty S := nonempty_of_mem_simplex hv
  simpa using timeDepInhomRecursion_eq_prod_div (d := d) hQ t k (fun _ ↦ hv) i
theorem timeDepHomRecursion_mem_simplex [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : S) {v : S → ℝ} (hv : v ∈ simplex S) :
    timeDepHomRecursion Q d t k v ∈ simplex S :=
  timeDepInhomRecursion_mem_simplex hQ ht k fun _ ↦ hv
theorem timeDepHomRecursion_mem_simplexRelInterior [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (d : ℕ) {t : ℝ} (ht : 0 < t) (k : S) {v : S → ℝ}
    (hv : v ∈ simplex S) : timeDepHomRecursion Q d t k v ∈ simplexRelInterior S :=
  timeDepInhomRecursion_mem_simplexRelInterior hQ ht k fun _ ↦ hv

/-! ### 4. Root Conditional Probability Functional `R_{t,k}` and Lipschitz Bound -/

/-- Unnormalized root spin weight `H_a(l) = ∏ r, ∑ b, Q(a, b) l_r(b)` for `m` incoming messages. -/
def rootWeight (Q : S → S → ℝ) {m : ℕ} (l : Fin m → S → ℝ) (a : S) : ℝ :=
  ∏ r : Fin m, transferLinear Q (l r) a
@[simp] theorem rootWeight_apply (Q : S → S → ℝ) {m : ℕ} (l : Fin m → S → ℝ) (a : S) :
    rootWeight Q l a = ∏ r : Fin m, transferLinear Q (l r) a := rfl
/-- At equal incoming messages `v`, `rootWeight` equals `(transferLinear Q v a) ^ m`. -/
theorem rootWeight_const (Q : S → S → ℝ) (m : ℕ) (v : S → ℝ) (a : S) :
    rootWeight Q (fun _ : Fin m ↦ v) a = (transferLinear Q v a) ^ m := by simp [rootWeight_apply]

/-- Root normalizing constant `Z(l) = ∑ a, H_a(l)`. -/
def rootPartition (Q : S → S → ℝ) {m : ℕ} (l : Fin m → S → ℝ) : ℝ := ∑ a : S, rootWeight Q l a
theorem rootPartition_def (Q : S → S → ℝ) {m : ℕ} (l : Fin m → S → ℝ) :
    rootPartition Q l = ∑ a : S, rootWeight Q l a := rfl

/-- Relative `H_k`-weight `W_k(l) = H_k(l) / Z(l)`. -/
noncomputable def relativeRootWeight (Q : S → S → ℝ) {m : ℕ} (l : Fin m → S → ℝ) (k : S) : ℝ :=
  rootWeight Q l k / rootPartition Q l
@[simp] theorem relativeRootWeight_apply (Q : S → S → ℝ) {m : ℕ} (l : Fin m → S → ℝ) (k : S) :
    relativeRootWeight Q l k = rootWeight Q l k / rootPartition Q l := rfl

/-- Root conditional probability functional `R_{t,k}(l) = (∑ a, P_t(a, k) H_a(l)) / Z(l)`. -/
noncomputable def rootMarginal (Q : S → S → ℝ) {m : ℕ} (t : ℝ) (k : S) (l : Fin m → S → ℝ) : ℝ :=
  (∑ a : S, spinFlipProb S t a k * rootWeight Q l a) / rootPartition Q l
theorem rootMarginal_def (Q : S → S → ℝ) {m : ℕ} (t : ℝ) (k : S) (l : Fin m → S → ℝ) :
    rootMarginal Q t k l =
      (∑ a : S, spinFlipProb S t a k * rootWeight Q l a) / rootPartition Q l := rfl
theorem rootPartition_pos [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ i j, 0 < Q i j) {m : ℕ}
    {l : Fin m → S → ℝ} (hl : ∀ r, l r ∈ simplex S) : 0 < rootPartition Q l :=
  sum_prod_transferLinear_pos hQ hl

private theorem fin_prod_le_prod :
    ∀ {m : ℕ} {f g : Fin m → ℝ}, (∀ r, 0 ≤ f r) → (∀ r, f r ≤ g r) →
      ∏ r : Fin m, f r ≤ ∏ r : Fin m, g r
  | 0, _, _, _, _ => le_rfl
  | n + 1, f, g, hf, hfg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (fin_prod_le_prod (fun r ↦ hf r.succ) fun r ↦ hfg r.succ)
      (prod_nonneg fun r _ ↦ hf r.succ) ((hf 0).trans (hfg 0))

theorem card_mul_minTransfer_pow_le_rootPartition [Nonempty S] {Q : S → S → ℝ}
    (hQ : ∀ i j, 0 < Q i j) {m : ℕ} {l : Fin m → S → ℝ} (hl : ∀ r, l r ∈ simplex S) :
    (Fintype.card S : ℝ) * (minTransfer Q) ^ m ≤ rootPartition Q l := by
  have hmin : 0 ≤ minTransfer Q := (minTransfer_pos hQ).le
  have hle : ∀ a : S, (minTransfer Q) ^ m ≤ rootWeight Q l a := fun a ↦ by
    have hp : (∏ _r : Fin m, minTransfer Q) = (minTransfer Q) ^ m := by simp
    rw [← hp, rootWeight]
    exact fin_prod_le_prod (fun _ ↦ hmin) fun r ↦ minTransfer_le_transferLinear Q (hl r) a
  have hconst : (Fintype.card S : ℝ) * (minTransfer Q) ^ m = ∑ _a : S, (minTransfer Q) ^ m := by
    simp
  rw [hconst, rootPartition]; exact sum_le_sum fun a _ ↦ hle a

theorem rootMarginal_eq_spinFlipOffDiag_add {Q : S → S → ℝ} {m : ℕ} (t : ℝ) (k : S)
    {l : Fin m → S → ℝ} (hZ : rootPartition Q l ≠ 0) :
    rootMarginal Q t k l = spinFlipOffDiag S t +
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) *
        relativeRootWeight Q l k := by
  classical
  set E : ℝ := Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t)
  have hterm : ∀ a : S, spinFlipProb S t a k * rootWeight Q l a =
      spinFlipOffDiag S t * rootWeight Q l a + E * (if a = k then rootWeight Q l a else 0) := by
    intro a; simp only [spinFlipProb, spinFlipOffDiag, E]; split_ifs <;> ring
  rw [rootMarginal, relativeRootWeight_apply]
  simp_rw [hterm, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  rw [← rootPartition, add_div, mul_div_cancel_right₀ _ hZ, mul_div_assoc]

/-- Affine representation `R_{t,k}(l) = P_t(i, k) + (P_t(k, k) - P_t(i, k)) W_k(l)` for `i ≠ k`. -/
theorem rootMarginal_eq_add_mul_relativeRootWeight {Q : S → S → ℝ} {m : ℕ} (t : ℝ) {i k : S}
    (hik : i ≠ k) {l : Fin m → S → ℝ} (hZ : rootPartition Q l ≠ 0) :
    rootMarginal Q t k l = spinFlipProb S t i k +
      (spinFlipProb S t k k - spinFlipProb S t i k) * relativeRootWeight Q l k := by
  rw [rootMarginal_eq_spinFlipOffDiag_add t k hZ, ← spinFlipProb_of_ne t hik,
    spinFlipProb_symm t i k, spinFlipProb_diag_sub_offDiag t hik.symm, spinFlipProb_symm t k i]

theorem rootMarginal_sub_rootMarginal {Q : S → S → ℝ} {m : ℕ} (t : ℝ) (k : S)
    {l₁ l₂ : Fin m → S → ℝ} (hZ₁ : rootPartition Q l₁ ≠ 0) (hZ₂ : rootPartition Q l₂ ≠ 0) :
    rootMarginal Q t k l₁ - rootMarginal Q t k l₂ =
      Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) *
        (relativeRootWeight Q l₁ k - relativeRootWeight Q l₂ k) := by
  rw [rootMarginal_eq_spinFlipOffDiag_add t k hZ₁, rootMarginal_eq_spinFlipOffDiag_add t k hZ₂]
  ring

private theorem abs_prod_sub_prod_le {M : ℝ} (hM : 0 ≤ M) :
    ∀ {m : ℕ} {x y : Fin m → ℝ}, (∀ r, 0 ≤ x r ∧ x r ≤ M) → (∀ r, 0 ≤ y r ∧ y r ≤ M) →
      |∏ r : Fin m, x r - ∏ r : Fin m, y r| ≤ ∑ r : Fin m, M ^ (m - 1) * |x r - y r|
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp
  | n + 2, x, y, hx, hy => by
    rw [Fin.prod_univ_succ x, Fin.prod_univ_succ y, Fin.sum_univ_succ]
    have hsplit : x 0 * (∏ r : Fin (n + 1), x r.succ) - y 0 * (∏ r : Fin (n + 1), y r.succ) =
        (x 0 - y 0) * (∏ r : Fin (n + 1), x r.succ) +
          y 0 * ((∏ r : Fin (n + 1), x r.succ) - ∏ r : Fin (n + 1), y r.succ) := by ring
    have hprod_nonneg : 0 ≤ ∏ r : Fin (n + 1), x r.succ := prod_nonneg fun r _ ↦ (hx r.succ).1
    have hprod_le : (∏ r : Fin (n + 1), x r.succ) ≤ M ^ (n + 1) := by
      have hp : (∏ _r : Fin (n + 1), M) = M ^ (n + 1) := by simp
      rw [← hp]; exact fin_prod_le_prod (fun r ↦ (hx r.succ).1) fun r ↦ (hx r.succ).2
    have ih := abs_prod_sub_prod_le hM (fun r ↦ hx r.succ) fun r ↦ hy r.succ
    calc
      |x 0 * (∏ r : Fin (n + 1), x r.succ) - y 0 * (∏ r : Fin (n + 1), y r.succ)|
          ≤ |x 0 - y 0| * (∏ r : Fin (n + 1), x r.succ) +
              y 0 * |(∏ r : Fin (n + 1), x r.succ) - ∏ r : Fin (n + 1), y r.succ| := by
            rw [hsplit]; refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_of_nonneg hprod_nonneg, abs_mul, abs_of_nonneg (hy 0).1]
      _ ≤ M ^ (n + 1) * |x 0 - y 0| + M * ∑ r : Fin (n + 1), M ^ n * |x r.succ - y r.succ| := by
            refine add_le_add ?_ (mul_le_mul (hy 0).2 ih (abs_nonneg _) hM)
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
      _ = M ^ (n + 1) * |x 0 - y 0| + ∑ r : Fin (n + 1), M ^ (n + 1) * |x r.succ - y r.succ| := by
            rw [mul_sum]; congr 1; exact sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← pow_succ']

theorem abs_rootWeight_sub_le [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ i j, 0 ≤ Q i j) {m : ℕ}
    {l₁ l₂ : Fin m → S → ℝ} (hl₁ : ∀ r, l₁ r ∈ simplex S) (hl₂ : ∀ r, l₂ r ∈ simplex S)
    (a : S) : |rootWeight Q l₁ a - rootWeight Q l₂ a| ≤
      (maxTransfer Q) ^ m * ∑ r : Fin m, l1Norm (l₁ r - l₂ r) := by
  cases m with
  | zero => simp [rootWeight]
  | succ n =>
    let i₀ := Classical.arbitrary S
    have hM : 0 ≤ maxTransfer Q := (hQ i₀ i₀).trans (le_maxTransfer Q i₀ i₀)
    have hbn₁ : ∀ r, 0 ≤ transferLinear Q (l₁ r) a ∧ transferLinear Q (l₁ r) a ≤ maxTransfer Q :=
      fun r ↦ ⟨sum_nonneg fun b _ ↦ mul_nonneg (hQ a b) (nonneg_of_mem_simplex (hl₁ r) b),
        transferLinear_le_maxTransfer Q (hl₁ r) a⟩
    have hbn₂ : ∀ r, 0 ≤ transferLinear Q (l₂ r) a ∧ transferLinear Q (l₂ r) a ≤ maxTransfer Q :=
      fun r ↦ ⟨sum_nonneg fun b _ ↦ mul_nonneg (hQ a b) (nonneg_of_mem_simplex (hl₂ r) b),
        transferLinear_le_maxTransfer Q (hl₂ r) a⟩
    refine (abs_prod_sub_prod_le hM hbn₁ hbn₂).trans ((sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (abs_transferLinear_sub_le hQ (l₁ r) (l₂ r) a)
        (pow_nonneg hM n)).trans_eq ?_)
    rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← pow_succ]

/-- Global `ℓ¹` Lipschitz estimate on relative root weights:
`|W_k(l₁) - W_k(l₂)| ≤ 2 (maxTransfer Q / minTransfer Q)^m ∑ r, ‖l₁ r - l₂ r‖₁`. -/
theorem abs_relativeRootWeight_sub_le [Nonempty S] {Q : S → S → ℝ} (hQ : ∀ i j, 0 < Q i j)
    {m : ℕ} {l₁ l₂ : Fin m → S → ℝ} (hl₁ : ∀ r, l₁ r ∈ simplex S)
    (hl₂ : ∀ r, l₂ r ∈ simplex S) (k : S) : |relativeRootWeight Q l₁ k - relativeRootWeight Q l₂ k|
      ≤ 2 * (maxTransfer Q / minTransfer Q) ^ m * ∑ r : Fin m, l1Norm (l₁ r - l₂ r) := by
  have hZ₁ : 0 < rootPartition Q l₁ := rootPartition_pos hQ hl₁
  have hZ₂ : 0 < rootPartition Q l₂ := rootPartition_pos hQ hl₂
  have hH₂_nonneg : ∀ a, 0 ≤ rootWeight Q l₂ a :=
    fun a ↦ prod_nonneg fun r _ ↦ (transferLinear_pos hQ (hl₂ r) a).le
  have hH₂_le : rootWeight Q l₂ k ≤ rootPartition Q l₂ :=
    single_le_sum (fun a _ ↦ hH₂_nonneg a) (mem_univ k)
  have hsplit : relativeRootWeight Q l₁ k - relativeRootWeight Q l₂ k =
      (rootWeight Q l₁ k - rootWeight Q l₂ k) / rootPartition Q l₁ +
        (rootWeight Q l₂ k / rootPartition Q l₂) *
          ((rootPartition Q l₂ - rootPartition Q l₁) / rootPartition Q l₁) := by
    simp only [relativeRootWeight_apply]; field_simp [hZ₁.ne', hZ₂.ne']; ring
  set Sdiff : ℝ := ∑ a : S, |rootWeight Q l₁ a - rootWeight Q l₂ a|
  have hhk : |rootWeight Q l₁ k - rootWeight Q l₂ k| ≤ Sdiff :=
    single_le_sum (f := fun a ↦ |rootWeight Q l₁ a - rootWeight Q l₂ a|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ k)
  have hZdiff : |rootPartition Q l₂ - rootPartition Q l₁| ≤ Sdiff := by
    rw [abs_sub_comm, rootPartition, rootPartition, ← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  have hstep1 : |relativeRootWeight Q l₁ k - relativeRootWeight Q l₂ k| ≤
      (2 * Sdiff) / rootPartition Q l₁ := by
    rw [hsplit]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hZ₁, abs_mul, abs_of_nonneg (div_nonneg (hH₂_nonneg k) hZ₂.le),
      abs_div, abs_of_pos hZ₁]
    refine (add_le_add (div_le_div_of_nonneg_right hhk hZ₁.le)
      (mul_le_mul ((div_le_one hZ₂).mpr hH₂_le) (div_le_div_of_nonneg_right hZdiff hZ₁.le)
        (div_nonneg (abs_nonneg _) hZ₁.le) zero_le_one)).trans_eq (by ring)
  have hSdiff_le : Sdiff ≤
      (Fintype.card S : ℝ) * ((maxTransfer Q) ^ m * ∑ r : Fin m, l1Norm (l₁ r - l₂ r)) :=
    (sum_le_sum fun a _ ↦ abs_rootWeight_sub_le (fun i j ↦ (hQ i j).le) hl₁ hl₂ a).trans_eq
      (by simp)
  have hmin_pos : 0 < minTransfer Q := minTransfer_pos hQ
  have hcard_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hlow_pos : 0 < (Fintype.card S : ℝ) * (minTransfer Q) ^ m :=
    mul_pos hcard_pos (pow_pos hmin_pos m)
  refine hstep1.trans ((div_le_div_of_nonneg_left (by positivity) hlow_pos
    (card_mul_minTransfer_pow_le_rootPartition hQ hl₁)).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSdiff_le zero_le_two)
      hlow_pos.le).trans_eq ?_))
  rw [div_pow]; field_simp [hcard_pos.ne', (pow_pos hmin_pos m).ne']

/-- Global `ℓ¹` Lipschitz estimate on root conditional probabilities `R_{t,k}` for `t ≥ 0`:
`|R_{t,k}(l₁) - R_{t,k}(l₂)| ≤ 2 (maxTransfer Q / minTransfer Q)^m ∑ r, ‖l₁ r - l₂ r‖₁`
(specializing at `m = d + 1` to incoming boundary messages on a Cayley tree of order `d`). -/
theorem abs_rootMarginal_sub_le [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ i j, 0 < Q i j)
    {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (k : S) {l₁ l₂ : Fin m → S → ℝ}
    (hl₁ : ∀ r, l₁ r ∈ simplex S) (hl₂ : ∀ r, l₂ r ∈ simplex S) :
    |rootMarginal Q t k l₁ - rootMarginal Q t k l₂| ≤
      2 * (maxTransfer Q / minTransfer Q) ^ m * ∑ r : Fin m, l1Norm (l₁ r - l₂ r) := by
  have hZ₁ : rootPartition Q l₁ ≠ 0 := (rootPartition_pos hQ hl₁).ne'
  have hZ₂ : rootPartition Q l₂ ≠ 0 := (rootPartition_pos hQ hl₂).ne'
  have hrate := spinFlipRate_pos (S := S)
  have hexp_le : Real.exp (-((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [rootMarginal_sub_rootMarginal t k hZ₁ hZ₂, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hexp_le).trans
    (abs_relativeRootWeight_sub_le hQ hl₁ hl₂ k)

end SpinFlipTheory

end Papers.arxiv_2608_14802
