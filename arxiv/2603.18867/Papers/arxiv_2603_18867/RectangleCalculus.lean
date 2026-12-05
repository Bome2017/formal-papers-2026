module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael S. Floater, "A divided difference
   identity for a class of multiple integrals", arXiv:2603.18867,
   https://arxiv.org/abs/2603.18867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Rectangle Calculus and Sum-Composition Chain Rule

Formalization of Sections 4 and 5 of Michael S. Floater's *A divided difference identity for a
class of multiple integrals* (`arXiv:2603.18867`), developing within-domain iterated partial
derivatives on `Fin n → ℝ`, the product-and-sum chain rule for elementary mixed-derivative
operators, iterated integration over coordinate boxes, and the boundary reduction for functions
vanishing on adjacent coordinate diagonals, all under standard Lean axioms.

## Main declarations

- **Within-domain partial derivatives and `E_k` operators**:
  `partialDerivWithin`, `partialDerivListWithin`, `contDiffOn_partialDerivListWithin`,
  `partialDerivListWithin_perm`, `subsetPartialWithin`, `diffOpEWithin`,
  `partialDerivListWithin_eq_iteratedFDerivWithin`,
  `partialDerivListWithin_eq_iteratedFDeriv`, `partialDerivListWithin_eq_univ`,
  `diffOpEWithin_eq_univ`.
- **Sum coordinate and product-composition chain rule**:
  `sumCoord`, `partialDerivWithin_comp_sumCoord`,
  `subsetPartialWithin_mul_comp_sumCoord`, `partialDerivListWithin_finPrefix_mul_comp_sumCoord`,
  `diffOpEWithin_mul_comp_sumCoord`.
- **Boxes, iterated rectangle integrals, and boundary formulas**:
  `boxSet`, `uniqueDiffOn_boxSet`, `boxSet_subset_closure_interior`,
  `rectVertex`, `rectVertex_eq_affine`, `epsSum`, `rectIntegral`,
  `rectIntegral_eq_setIntegral`, `rectIntegral_congr`, `rectIntegral_add`,
  `rectIntegral_sub`, `rectIntegral_const_mul`, `rectIntegral_finset_sum`,
  `rectIntegral_partialDerivListWithin_boxSet`, `HasZeroPropertyOn`, `HasZeroProperty`, `seqRect`,
  `seqVertex`, `uniqueDiffOn_seqRect`, `seqRect_subset_closure_interior`,
  `sumCoord_mem_Icc_of_mem_seqRect`,
  `rectIntegral_partialDerivListWithin_seqRect_of_zeroPropertyOn`,
  `rectIntegral_partialDerivListWithin_seqRect_of_zeroProperty`.

## Source correspondence

- `ddvand.tex` Section 4 and Section 5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_18867

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Within-domain partial derivatives and `E_k` operators -/

section PartialDerivWithin

/-- First-order coordinate partial derivative of `φ : (Fin n → ℝ) → ℝ` within a domain `Ω` along
the `i`-th coordinate vector `Pi.single i 1`. -/
def partialDerivWithin {n : ℕ} (Ω : Set (Fin n → ℝ)) (i : Fin n) (φ : (Fin n → ℝ) → ℝ)
    (t : Fin n → ℝ) : ℝ :=
  fderivWithin ℝ φ Ω t (Pi.single i 1)

/-- Unapplied unfolding equation for `partialDerivWithin`. -/
theorem partialDerivWithin_def {n : ℕ} (Ω : Set (Fin n → ℝ)) (i : Fin n) :
    partialDerivWithin Ω i = fun φ t ↦ fderivWithin ℝ φ Ω t (Pi.single i 1) :=
  rfl

/-- Evaluates `partialDerivWithin Ω i φ t` as `fderivWithin ℝ φ Ω t (Pi.single i 1)`. -/
@[simp, grind =]
theorem partialDerivWithin_apply {n : ℕ} (Ω : Set (Fin n → ℝ)) (i : Fin n)
    (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    partialDerivWithin Ω i φ t = fderivWithin ℝ φ Ω t (Pi.single i 1) :=
  rfl

/-- Iterated coordinate partial derivative of `φ` within `Ω` along a list of coordinate indices,
applying each `partialDerivWithin` from the head outward. -/
def partialDerivListWithin {n : ℕ} (Ω : Set (Fin n → ℝ)) :
    List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], φ => φ
  | i :: is, φ => partialDerivWithin Ω i (partialDerivListWithin Ω is φ)

@[simp]
theorem partialDerivListWithin_nil {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    partialDerivListWithin Ω [] φ = φ :=
  rfl

@[simp]
theorem partialDerivListWithin_cons {n : ℕ} (Ω : Set (Fin n → ℝ)) (i : Fin n)
    (is : List (Fin n)) (φ : (Fin n → ℝ) → ℝ) :
    partialDerivListWithin Ω (i :: is) φ =
      partialDerivWithin Ω i (partialDerivListWithin Ω is φ) :=
  rfl

/-- Concatenating index lists composes the corresponding `partialDerivListWithin` operators. -/
theorem partialDerivListWithin_append {n : ℕ} (Ω : Set (Fin n → ℝ))
    (is js : List (Fin n)) (φ : (Fin n → ℝ) → ℝ) :
    partialDerivListWithin Ω (is ++ js) φ =
      partialDerivListWithin Ω is (partialDerivListWithin Ω js φ) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

/-- Congruence for `partialDerivWithin Ω i` under `Set.EqOn` equality on `Ω`. -/
theorem partialDerivWithin_congr {n : ℕ} {Ω : Set (Fin n → ℝ)} (i : Fin n)
    {φ₁ φ₂ : (Fin n → ℝ) → ℝ} (h : Set.EqOn φ₁ φ₂ Ω) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivWithin Ω i φ₁ t = partialDerivWithin Ω i φ₂ t := by
  simp only [partialDerivWithin_apply, fderivWithin_congr' h ht]

/-- Congruence for `partialDerivListWithin Ω is` under `Set.EqOn` equality on `Ω`. -/
theorem partialDerivListWithin_congr {n : ℕ} {Ω : Set (Fin n → ℝ)} (is : List (Fin n))
    {φ₁ φ₂ : (Fin n → ℝ) → ℝ} (h : Set.EqOn φ₁ φ₂ Ω) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivListWithin Ω is φ₁ t = partialDerivListWithin Ω is φ₂ t := by
  induction is generalizing t with
  | nil => exact h ht
  | cons i is ih => exact partialDerivWithin_congr i (fun _ hu ↦ ih hu) ht

private theorem partialDerivWithin_mul {n : ℕ} {Ω : Set (Fin n → ℝ)} {t : Fin n → ℝ}
    (ht : UniqueDiffWithinAt ℝ Ω t) (i : Fin n) {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (h₁ : DifferentiableWithinAt ℝ φ₁ Ω t) (h₂ : DifferentiableWithinAt ℝ φ₂ Ω t) :
    partialDerivWithin Ω i (fun u ↦ φ₁ u * φ₂ u) t =
      partialDerivWithin Ω i φ₁ t * φ₂ t + φ₁ t * partialDerivWithin Ω i φ₂ t := by
  simp only [partialDerivWithin_apply, fderivWithin_fun_mul ht h₁ h₂, add_apply, smul_apply,
    smul_eq_mul]
  ring

private theorem partialDerivWithin_finset_sum {n : ℕ} {Ω : Set (Fin n → ℝ)} {t : Fin n → ℝ}
    (ht : UniqueDiffWithinAt ℝ Ω t) (i : Fin n) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ a ∈ s, DifferentiableWithinAt ℝ (f a) Ω t) :
    partialDerivWithin Ω i (fun u ↦ ∑ a ∈ s, f a u) t =
      ∑ a ∈ s, partialDerivWithin Ω i (f a) t := by
  simp only [partialDerivWithin_apply, fderivWithin_fun_sum ht hf, sum_apply]

/-- Regularity preservation for iterated within-domain partial derivatives. -/
theorem contDiffOn_partialDerivListWithin {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) {m r : ℕ∞ω} {is : List (Fin n)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ m φ Ω) (hm : (is.length : ℕ∞ω) + r ≤ m) :
    ContDiffOn ℝ r (partialDerivListWithin Ω is φ) Ω := by
  induction is generalizing r with
  | nil => exact hφ.of_le (by simpa using hm)
  | cons i is ih =>
    have hm' : (is.length : ℕ∞ω) + (r + 1) ≤ m := by
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℕ∞ω) r]
        using hm
    exact ((ih hm').fderivWithin hΩ le_rfl).clm_apply contDiffOn_const

private theorem partialDerivWithin_comm {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : UniqueDiffOn ℝ Ω)
    (hΩ_int : Ω ⊆ closure (interior Ω)) (i j : Fin n) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivWithin Ω i (partialDerivWithin Ω j φ) t =
      partialDerivWithin Ω j (partialDerivWithin Ω i φ) t := by
  have h1 : DifferentiableWithinAt ℝ (fderivWithin ℝ φ Ω) Ω t :=
    (hφ.fderivWithin hΩ (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn one_ne_zero t ht
  have eval_eq : ∀ u v : Fin n → ℝ,
      fderivWithin ℝ (fun y ↦ fderivWithin ℝ φ Ω y v) Ω t u =
        fderivWithin ℝ (fderivWithin ℝ φ Ω) Ω t u v := fun u v ↦ by
    have hd := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasFDerivWithinAt t
      h1.hasFDerivWithinAt
    simpa [Function.comp_def] using congrFun (congrArg DFunLike.coe (hd.fderivWithin (hΩ t ht))) u
  change fderivWithin ℝ (fun y ↦ fderivWithin ℝ φ Ω y (Pi.single j 1)) Ω t (Pi.single i 1) =
    fderivWithin ℝ (fun y ↦ fderivWithin ℝ φ Ω y (Pi.single i 1)) Ω t (Pi.single j 1)
  rw [eval_eq, eval_eq]
  exact (hφ t ht).isSymmSndFDerivWithinAt (by norm_num) hΩ (hΩ_int ht) ht
    (Pi.single i 1) (Pi.single j 1)

/-- Permuting the list of differentiation variables preserves `partialDerivListWithin` on `Ω` when
`Ω` has unique derivatives and lies in the closure of its interior. -/
theorem partialDerivListWithin_perm {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) (hΩ_int : Ω ⊆ closure (interior Ω))
    {m : ℕ∞ω} {is js : List (Fin n)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ m φ Ω) (hm : (is.length : ℕ∞ω) ≤ m)
    (hperm : is.Perm js) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivListWithin Ω is φ t = partialDerivListWithin Ω js φ t := by
  suffices h : ∀ {l₁ l₂ : List (Fin n)}, l₁.Perm l₂ → (l₁.length : ℕ∞ω) ≤ m →
      ∀ u ∈ Ω, partialDerivListWithin Ω l₁ φ u = partialDerivListWithin Ω l₂ φ u from
    h hperm hm t ht
  intro l₁ l₂ hp
  induction hp with
  | nil => intro _ _ _; rfl
  | @cons x l₁ l₂ hp ih =>
    intro hlen u hu
    have hlen' : (l₁.length : ℕ∞ω) ≤ m := le_trans (by simp) hlen
    exact partialDerivWithin_congr x (fun y hy ↦ ih hlen' y hy) hu
  | @swap x y l =>
    intro hlen u hu
    have hlen' : (l.length : ℕ∞ω) + 2 ≤ m := by
      rw [List.length_cons, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        add_assoc] at hlen
      simpa [one_add_one_eq_two] using hlen
    exact partialDerivWithin_comm hΩ hΩ_int y x
      (contDiffOn_partialDerivListWithin hΩ hφ hlen') hu
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
    intro hlen u hu
    have hlen₂ : (l₂.length : ℕ∞ω) ≤ m := by rwa [← hp₁.length_eq]
    exact (ih₁ hlen u hu).trans (ih₂ hlen₂ u hu)

/-- Mixed partial derivative of `φ` within `Ω` with respect to the coordinates in a `Finset` `S`,
differentiated in ascending coordinate order. -/
def subsetPartialWithin {n : ℕ} (Ω : Set (Fin n → ℝ)) (S : Finset (Fin n))
    (φ : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  partialDerivListWithin Ω (S.sort (· ≤ ·)) φ

theorem subsetPartialWithin_def {n : ℕ} (Ω : Set (Fin n → ℝ)) (S : Finset (Fin n))
    (φ : (Fin n → ℝ) → ℝ) :
    subsetPartialWithin Ω S φ = partialDerivListWithin Ω (S.sort (· ≤ ·)) φ :=
  rfl

@[simp]
theorem subsetPartialWithin_empty {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    subsetPartialWithin Ω ∅ φ = φ := by
  simp [subsetPartialWithin]

@[simp]
theorem subsetPartialWithin_univ {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    subsetPartialWithin Ω Finset.univ φ = partialDerivListWithin Ω (List.finRange n) φ := by
  simp [subsetPartialWithin, Fin.sort_univ]

/-- Regularity preservation for `subsetPartialWithin` along a coordinate subset `S`. -/
theorem contDiffOn_subsetPartialWithin {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) {m r : ℕ∞ω} {S : Finset (Fin n)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ m φ Ω) (hm : (S.card : ℕ∞ω) + r ≤ m) :
    ContDiffOn ℝ r (subsetPartialWithin Ω S φ) Ω :=
  contDiffOn_partialDerivListWithin hΩ hφ (by simpa [Finset.length_sort] using hm)

private theorem perm_sort_insert {n : ℕ} {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S) :
    ((insert j S).sort (· ≤ ·)).Perm (j :: S.sort (· ≤ ·)) := by
  rw [← Multiset.coe_eq_coe]
  change ((insert j S).sort (· ≤ ·) : Multiset (Fin n)) =
    j ::ₘ (S.sort (· ≤ ·) : Multiset (Fin n))
  rw [Finset.sort_eq, Finset.sort_eq, Finset.insert_val_of_notMem hj]

/-- Inserting a fresh coordinate `j ∉ S` into `subsetPartialWithin Ω S` prepends
`partialDerivWithin Ω j` on regular domains. -/
theorem subsetPartialWithin_insert {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) (hΩ_int : Ω ⊆ closure (interior Ω))
    {m : ℕ∞ω} {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ m φ Ω) (hm : (S.card : ℕ∞ω) + 1 ≤ m) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    subsetPartialWithin Ω (insert j S) φ t =
      partialDerivWithin Ω j (subsetPartialWithin Ω S φ) t := by
  have hm' : (((insert j S).sort (· ≤ ·)).length : ℕ∞ω) ≤ m := by
    simpa [Finset.length_sort, Finset.card_insert_of_notMem hj] using hm
  exact partialDerivListWithin_perm hΩ hΩ_int hφ hm' (perm_sort_insert hj) ht

/-- Elementary symmetric mixed-derivative operator `E_k` within `Ω`: sum of all `k`-fold mixed
coordinate partial derivatives of `φ`. -/
def diffOpEWithin {n : ℕ} (Ω : Set (Fin n → ℝ)) (k : ℕ) (φ : (Fin n → ℝ) → ℝ)
    (t : Fin n → ℝ) : ℝ :=
  ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), subsetPartialWithin Ω S φ t

theorem diffOpEWithin_def {n : ℕ} (Ω : Set (Fin n → ℝ)) (k : ℕ) (φ : (Fin n → ℝ) → ℝ)
    (t : Fin n → ℝ) :
    diffOpEWithin Ω k φ t =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), subsetPartialWithin Ω S φ t :=
  rfl

@[simp]
theorem diffOpEWithin_zero {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    diffOpEWithin Ω 0 φ t = φ t := by
  simp [diffOpEWithin]

@[simp]
theorem diffOpEWithin_self {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    diffOpEWithin Ω n φ t = partialDerivListWithin Ω (List.finRange n) φ t := by
  have h : Finset.powersetCard (Finset.univ : Finset (Fin n)).card (Finset.univ : Finset (Fin n)) =
      {Finset.univ} := Finset.powersetCard_self Finset.univ
  rw [Finset.card_fin] at h
  rw [diffOpEWithin, h]
  simp

/-- `diffOpEWithin Ω k` vanishes whenever `k` exceeds the ambient dimension `n`. -/
theorem diffOpEWithin_eq_zero_of_lt {n k : ℕ} (hk : n < k) (Ω : Set (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    diffOpEWithin Ω k φ t = 0 := by
  rw [diffOpEWithin, Finset.powersetCard_eq_empty.mpr (by simpa using hk)]
  simp

/-- Within-domain iterated coordinate partial derivatives coincide with `iteratedFDerivWithin`
applied to the corresponding standard basis vectors. -/
theorem partialDerivListWithin_eq_iteratedFDerivWithin {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) {m : ℕ∞ω} {is : List (Fin n)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ m φ Ω) (hm : (is.length : ℕ∞ω) ≤ m) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivListWithin Ω is φ t =
      iteratedFDerivWithin ℝ is.length φ Ω t (fun k ↦ Pi.single (is.get k) 1) := by
  induction is generalizing t with
  | nil => simp
  | cons i is ih =>
    have hm_lt : (is.length : ℕ∞ω) < m := by
      have hlt : (is.length : ℕ∞ω) < ((is.length + 1 : ℕ) : ℕ∞ω) :=
        Nat.cast_lt.2 (Nat.lt_succ_self _)
      exact lt_of_lt_of_le hlt (by simpa using hm)
    have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ is.length φ Ω) Ω t :=
      hφ.differentiableOn_iteratedFDerivWithin hm_lt hΩ t ht
    have hcongr : Set.EqOn (partialDerivListWithin Ω is φ)
        (fun u ↦ iteratedFDerivWithin ℝ is.length φ Ω u (fun k ↦ Pi.single (is.get k) 1)) Ω :=
      fun u hu ↦ ih (le_of_lt hm_lt) hu
    have heval := fderivWithin_continuousMultilinear_apply_const_apply (hΩ t ht) hdiff
      (fun k : Fin is.length ↦ (Pi.single (is.get k) 1 : Fin n → ℝ)) (Pi.single i (1 : ℝ))
    have htail : Fin.tail
        (fun k : Fin (i :: is).length ↦ (Pi.single ((i :: is).get k) 1 : Fin n → ℝ)) =
        fun k : Fin is.length ↦ (Pi.single (is.get k) 1 : Fin n → ℝ) := by
      ext k j; rfl
    rw [partialDerivListWithin_cons, partialDerivWithin_congr i hcongr ht,
      partialDerivWithin_apply, heval, ← htail]
    exact (iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (f := φ) (s := Ω) (x := t)
      (fun k ↦ (Pi.single ((i :: is).get k) 1 : Fin n → ℝ))).symm

/-- Bridge from within-domain iterated partial derivatives to the global iterated Fréchet
derivative when `φ` is globally `C^m`. -/
theorem partialDerivListWithin_eq_iteratedFDeriv {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) {m : ℕ∞ω} {is : List (Fin n)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ m φ) (hm : (is.length : ℕ∞ω) ≤ m) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivListWithin Ω is φ t =
      iteratedFDeriv ℝ is.length φ t (fun k ↦ Pi.single (is.get k) 1) := by
  rw [partialDerivListWithin_eq_iteratedFDerivWithin hΩ hφ.contDiffOn hm ht,
    iteratedFDerivWithin_eq_iteratedFDeriv hΩ ((hφ.of_le hm).contDiffAt) ht]

/-- For a globally `C^m` function, `partialDerivListWithin Ω` agrees on `Ω` with
`partialDerivListWithin Set.univ`. -/
theorem partialDerivListWithin_eq_univ {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : UniqueDiffOn ℝ Ω)
    {m : ℕ∞ω} {is : List (Fin n)} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ m φ)
    (hm : (is.length : ℕ∞ω) ≤ m) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivListWithin Ω is φ t = partialDerivListWithin Set.univ is φ t := by
  rw [partialDerivListWithin_eq_iteratedFDeriv hΩ hφ hm ht,
    partialDerivListWithin_eq_iteratedFDeriv uniqueDiffOn_univ hφ hm (mem_univ t)]

/-- For a globally `C^m` function, `diffOpEWithin Ω k` agrees on `Ω` with
`diffOpEWithin Set.univ k`. -/
theorem diffOpEWithin_eq_univ {n k : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : UniqueDiffOn ℝ Ω)
    {m : ℕ∞ω} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ m φ) (hk : (k : ℕ∞ω) ≤ m)
    {t : Fin n → ℝ} (ht : t ∈ Ω) :
    diffOpEWithin Ω k φ t = diffOpEWithin Set.univ k φ t := by
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hlen : ((S.sort (· ≤ ·)).length : ℕ∞ω) ≤ m := by
    simpa [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2] using hk
  exact partialDerivListWithin_eq_univ hΩ hφ hlen ht

end PartialDerivWithin

/-! ### 2. The sum function and product-composition chain rule -/

section SumFunction

/-- Sum of coordinates `s(t) = t₁ + ⋯ + tₙ` on `Fin n → ℝ`. -/
def sumCoord {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, t i

theorem sumCoord_def {n : ℕ} :
    sumCoord (n := n) = fun t ↦ ∑ i : Fin n, t i :=
  rfl

@[simp, grind =]
theorem sumCoord_apply {n : ℕ} (t : Fin n → ℝ) :
    sumCoord t = ∑ i : Fin n, t i :=
  rfl

private def sumCoordCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private lemma sumCoordCLM_apply {n : ℕ} (t : Fin n → ℝ) : sumCoordCLM n t = sumCoord t := by
  simp [sumCoordCLM]

private lemma sumCoordCLM_single {n : ℕ} (i : Fin n) : sumCoordCLM n (Pi.single i 1) = 1 := by
  simp [sumCoordCLM]

/-- The coordinate sum map `sumCoord` is smooth of arbitrary order `m`. -/
theorem contDiff_sumCoord {n : ℕ} {m : ℕ∞ω} : ContDiff ℝ m (sumCoord (n := n)) := by
  have heq : (sumCoord (n := n)) = sumCoordCLM n := funext fun t ↦ (sumCoordCLM_apply t).symm
  rw [heq]
  exact (sumCoordCLM n).contDiff

/-- Coordinate partial derivative of the composition `u ↦ f (sumCoord u)` within `Ω` equals
`derivWithin f J (sumCoord t)` whenever `sumCoord '' Ω ⊆ J` and `f` is `C¹` on `J`. -/
theorem partialDerivWithin_comp_sumCoord {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) {J : Set ℝ}
    (hJ : ∀ t ∈ Ω, sumCoord t ∈ J) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f J)
    {t : Fin n → ℝ} (ht : t ∈ Ω) (i : Fin n) :
    partialDerivWithin Ω i (fun u ↦ f (sumCoord u)) t = derivWithin f J (sumCoord t) := by
  have hf_diff : DifferentiableWithinAt ℝ f J (sumCoord t) :=
    (hf (sumCoord t) (hJ t ht)).differentiableWithinAt one_ne_zero
  have hs_diff : HasFDerivWithinAt sumCoord (sumCoordCLM n) Ω t := by
    have heq : (sumCoord (n := n)) = sumCoordCLM n := funext fun u ↦ (sumCoordCLM_apply u).symm
    rw [heq]
    exact (sumCoordCLM n).hasFDerivAt.hasFDerivWithinAt
  have hcomp := (hf_diff.hasFDerivWithinAt.comp t hs_diff hJ).fderivWithin (hΩ t ht)
  rw [partialDerivWithin_apply]
  change fderivWithin ℝ (f ∘ sumCoord) Ω t (Pi.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, sumCoordCLM_single]
  rfl

private lemma contDiffOn_iteratedDerivWithin {k r : ℕ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ((k + r : ℕ) : ℕ∞ω) f J) :
    ContDiffOn ℝ r (iteratedDerivWithin k f J) J := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDerivWithin_succ']
    have hf1 : ContDiffOn ℝ ((k + r : ℕ) : ℕ∞ω) (derivWithin f J) J := by
      refine hf.derivWithin hJ ?_
      exact_mod_cast (by omega : k + r + 1 ≤ k + 1 + r)
    exact ih hf1

/-- Generalized mixed-partial Leibniz-chain identity for `ψ(t) * f(s(t))` over an arbitrary
subset of coordinates `A : Finset (Fin n)`. -/
theorem subsetPartialWithin_mul_comp_sumCoord {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) (hΩ_int : Ω ⊆ closure (interior Ω))
    {J : Set ℝ} (hJ_uniq : UniqueDiffOn ℝ J) (hJ : ∀ t ∈ Ω, sumCoord t ∈ J)
    {A : Finset (Fin n)} {ψ : (Fin n → ℝ) → ℝ} {f : ℝ → ℝ}
    (hψ : ContDiffOn ℝ (A.card : ℕ∞ω) ψ Ω) (hf : ContDiffOn ℝ (A.card : ℕ∞ω) f J)
    {t : Fin n → ℝ} (ht : t ∈ Ω) :
    subsetPartialWithin Ω A (fun u ↦ ψ u * f (sumCoord u)) t =
      ∑ k ∈ Finset.range (A.card + 1),
        (∑ S ∈ A.powersetCard k, subsetPartialWithin Ω S ψ t) *
          iteratedDerivWithin (A.card - k) f J (sumCoord t) := by
  let φ : (Fin n → ℝ) → ℝ := fun u ↦ ψ u * f (sumCoord u)
  suffices hpow : ∀ B : Finset (Fin n),
      ContDiffOn ℝ (B.card : ℕ∞ω) ψ Ω → ContDiffOn ℝ (B.card : ℕ∞ω) f J →
      ∀ u ∈ Ω, subsetPartialWithin Ω B φ u =
        ∑ S ∈ B.powerset, subsetPartialWithin Ω S ψ u *
          iteratedDerivWithin (B.card - S.card) f J (sumCoord u) by
    classical
    rw [hpow A hψ hf t ht, Finset.powerset_card_biUnion,
      Finset.sum_biUnion (fun i _ j _ hij ↦ A.pairwise_disjoint_powersetCard hij)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ _ u _
    simp [φ]
  | @insert j B hj ih =>
    intro hψB hfB u hu
    have hcard : (insert j B).card = B.card + 1 := Finset.card_insert_of_notMem hj
    have hle : (B.card : ℕ∞ω) ≤ ((insert j B).card : ℕ∞ω) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_insert j B)
    have hφB : ContDiffOn ℝ ((insert j B).card : ℕ∞ω) φ Ω :=
      hψB.mul (hfB.comp contDiff_sumCoord.contDiffOn hJ)
    have h_ih : Set.EqOn (subsetPartialWithin Ω B φ)
        (fun v ↦ ∑ S ∈ B.powerset, subsetPartialWithin Ω S ψ v *
          iteratedDerivWithin (B.card - S.card) f J (sumCoord v)) Ω :=
      fun v hv ↦ ih (hψB.of_le hle) (hfB.of_le hle) v hv
    rw [subsetPartialWithin_insert hΩ hΩ_int hj hφB (by rw [hcard]; exact_mod_cast le_rfl) hu,
      partialDerivWithin_congr j h_ih hu]
    have hdiff_ψ : ∀ S ∈ B.powerset,
        DifferentiableWithinAt ℝ (subsetPartialWithin Ω S ψ) Ω u := by
      intro S hS
      have hSc : (S.card : ℕ∞ω) + 1 ≤ ((insert j B).card : ℕ∞ω) := by
        have hleS : S.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcard]
        exact_mod_cast Nat.add_le_add_right hleS 1
      exact (contDiffOn_subsetPartialWithin hΩ hψB hSc).differentiableOn one_ne_zero u hu
    have hf_deriv_C1 : ∀ S ∈ B.powerset,
        ContDiffOn ℝ (1 : ℕ) (iteratedDerivWithin (B.card - S.card) f J) J := by
      intro S hS
      have hleS : (B.card - S.card) + 1 ≤ (insert j B).card := by
        rw [hcard]; omega
      exact contDiffOn_iteratedDerivWithin hJ_uniq
        (hfB.of_le (by exact_mod_cast hleS))
    have hdiff_f : ∀ S ∈ B.powerset,
        DifferentiableWithinAt ℝ
          (fun v ↦ iteratedDerivWithin (B.card - S.card) f J (sumCoord v)) Ω u := by
      intro S hS
      exact ((hf_deriv_C1 S hS).comp contDiff_sumCoord.contDiffOn hJ).differentiableOn
        one_ne_zero u hu
    rw [partialDerivWithin_finset_sum (hΩ u hu) j B.powerset
      (f := fun S v ↦ subsetPartialWithin Ω S ψ v *
        iteratedDerivWithin (B.card - S.card) f J (sumCoord v))
      (fun S hS ↦ (hdiff_ψ S hS).mul (hdiff_f S hS))]
    have hterm : ∀ S ∈ B.powerset,
        partialDerivWithin Ω j (fun v ↦ subsetPartialWithin Ω S ψ v *
          iteratedDerivWithin (B.card - S.card) f J (sumCoord v)) u =
        subsetPartialWithin Ω (insert j S) ψ u *
          iteratedDerivWithin ((insert j B).card - (insert j S).card) f J (sumCoord u) +
        subsetPartialWithin Ω S ψ u *
          iteratedDerivWithin ((insert j B).card - S.card) f J (sumCoord u) := by
      intro S hS
      have hjS : j ∉ S := fun h ↦ hj (Finset.mem_powerset.mp hS h)
      have hSc : (S.card : ℕ∞ω) + 1 ≤ ((insert j B).card : ℕ∞ω) := by
        have hleS : S.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcard]
        exact_mod_cast Nat.add_le_add_right hleS 1
      have hS_le : S.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [partialDerivWithin_mul (hΩ u hu) j (hdiff_ψ S hS) (hdiff_f S hS),
        subsetPartialWithin_insert hΩ hΩ_int hjS hψB hSc hu,
        partialDerivWithin_comp_sumCoord hΩ hJ (hf_deriv_C1 S hS) hu j,
        ← iteratedDerivWithin_succ]
      rw [hcard, Finset.card_insert_of_notMem hjS]
      have hsub1 : B.card + 1 - (S.card + 1) = B.card - S.card := by omega
      have hsub2 : B.card + 1 - S.card = B.card - S.card + 1 := by omega
      rw [hsub1, hsub2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.powerset_insert]
    have hdisj : Disjoint B.powerset (B.powerset.image (insert j)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T))
    rw [Finset.sum_union hdisj, Finset.sum_image, add_comm]
    intro S₁ hS₁ S₂ hS₂ hEq
    have hj₁ : j ∉ S₁ := fun h ↦ hj (Finset.mem_powerset.mp hS₁ h)
    have hj₂ : j ∉ S₂ := fun h ↦ hj (Finset.mem_powerset.mp hS₂ h)
    have h_er := congrArg (fun T ↦ Finset.erase T j) hEq
    simpa [Finset.erase_insert hj₁, Finset.erase_insert hj₂] using h_er

/-- Product-and-sum chain rule for `E_n(ψ · (f ∘ s))` on `Ω`. -/
theorem diffOpEWithin_mul_comp_sumCoord {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) (hΩ_int : Ω ⊆ closure (interior Ω))
    {J : Set ℝ} (hJ_uniq : UniqueDiffOn ℝ J) (hJ : ∀ t ∈ Ω, sumCoord t ∈ J)
    {ψ : (Fin n → ℝ) → ℝ} {f : ℝ → ℝ}
    (hψ : ContDiffOn ℝ n ψ Ω) (hf : ContDiffOn ℝ n f J)
    {t : Fin n → ℝ} (ht : t ∈ Ω) :
    diffOpEWithin Ω n (fun u ↦ ψ u * f (sumCoord u)) t =
      ∑ k ∈ Finset.range (n + 1),
        diffOpEWithin Ω k ψ t * iteratedDerivWithin (n - k) f J (sumCoord t) := by
  have h := subsetPartialWithin_mul_comp_sumCoord hΩ hΩ_int hJ_uniq hJ (A := Finset.univ)
    (by simpa using hψ) (by simpa using hf) ht
  rw [diffOpEWithin_self, ← subsetPartialWithin_univ]
  simpa [diffOpEWithin] using h

/-- Mixed-partial Leibniz-chain rule on the first `m` coordinates (`m ≤ n`). -/
theorem partialDerivListWithin_finPrefix_mul_comp_sumCoord {n m : ℕ} (hm : m ≤ n)
    {Ω : Set (Fin n → ℝ)} (hΩ : UniqueDiffOn ℝ Ω) (hΩ_int : Ω ⊆ closure (interior Ω))
    {J : Set ℝ} (hJ_uniq : UniqueDiffOn ℝ J) (hJ : ∀ t ∈ Ω, sumCoord t ∈ J)
    {ψ : (Fin n → ℝ) → ℝ} {f : ℝ → ℝ}
    (hψ : ContDiffOn ℝ m ψ Ω) (hf : ContDiffOn ℝ m f J)
    {t : Fin n → ℝ} (ht : t ∈ Ω) :
    partialDerivListWithin Ω ((List.finRange m).map (Fin.castLE hm))
        (fun u ↦ ψ u * f (sumCoord u)) t =
      ∑ k ∈ Finset.range (m + 1),
        (∑ S ∈ (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)).powersetCard k,
          subsetPartialWithin Ω S ψ t) *
          iteratedDerivWithin (m - k) f J (sumCoord t) := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < m)
  have hA_sort : A.sort (· ≤ ·) = (List.finRange m).map (Fin.castLE hm) := by
    have hsort : ((List.finRange m).map (Fin.castLE hm)).SortedLT := by
      rw [List.sortedLT_iff_pairwise]
      exact (List.sortedLT_finRange m).pairwise.map (Fin.castLE hm) fun _ _ h ↦ h
    refine A.sortedLT_sort.eq_of_mem_iff hsort fun x ↦ ?_
    simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
      List.mem_finRange, A]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  have hA_card : A.card = m := by
    rw [← Finset.length_sort (· ≤ ·), hA_sort, List.length_map, List.length_finRange]
  have h := subsetPartialWithin_mul_comp_sumCoord hΩ hΩ_int hJ_uniq hJ (A := A)
    (by simpa [hA_card] using hψ) (by simpa [hA_card] using hf) ht
  rw [subsetPartialWithin, hA_sort, hA_card] at h
  exact h

end SumFunction

/-! ### 3. Boxes, iterated rectangle integrals, and boundary formulas -/

section RectangleIntegration

/-- Closed coordinate box `[a₀, b₀] × ⋯ × [aₙ₋₁, bₙ₋₁]` in `Fin n → ℝ`. -/
def boxSet {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i))

theorem boxSet_def {n : ℕ} (a b : Fin n → ℝ) :
    boxSet a b = Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) :=
  rfl

@[simp, grind =]
theorem mem_boxSet_iff {n : ℕ} {a b t : Fin n → ℝ} :
    t ∈ boxSet a b ↔ ∀ i, t i ∈ Set.Icc (a i) (b i) := by
  simp only [boxSet, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- A coordinate box with `a i < b i` in every coordinate has unique derivatives on `ℝⁿ`. -/
theorem uniqueDiffOn_boxSet {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    UniqueDiffOn ℝ (boxSet a b) :=
  UniqueDiffOn.univ_pi fun i ↦ uniqueDiffOn_Icc (hab i)

/-- Every point of a non-degenerate closed box lies in the closure of its interior. -/
theorem boxSet_subset_closure_interior {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    boxSet a b ⊆ closure (interior (boxSet a b)) := by
  rw [boxSet, interior_pi_set Set.finite_univ, closure_pi_set]
  intro t ht
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, interior_Icc] at ht ⊢
  intro i
  rw [closure_Ioo (hab i).ne]
  exact ht i

/-- Corner vertex `v_ε` of the box `[a₀, b₀] × ⋯ × [aₙ₋₁, bₙ₋₁]` indexed by `ε : Fin n → Fin 2`. -/
def rectVertex {n : ℕ} (a b : Fin n → ℝ) (ε : Fin n → Fin 2) (i : Fin n) : ℝ :=
  if ε i = 0 then a i else b i

theorem rectVertex_def {n : ℕ} (a b : Fin n → ℝ) (ε : Fin n → Fin 2) :
    rectVertex a b ε = fun i ↦ if ε i = 0 then a i else b i :=
  rfl

@[simp, grind =]
theorem rectVertex_apply {n : ℕ} (a b : Fin n → ℝ) (ε : Fin n → Fin 2) (i : Fin n) :
    rectVertex a b ε i = if ε i = 0 then a i else b i :=
  rfl

/-- Affine-combination form `rectVertex a b ε i = (1 - ε i) * a i + ε i * b i`. -/
theorem rectVertex_eq_affine {n : ℕ} (a b : Fin n → ℝ) (ε : Fin n → Fin 2) (i : Fin n) :
    rectVertex a b ε i = (1 - (ε i : ℝ)) * a i + (ε i : ℝ) * b i := by
  have h : ε i = 0 ∨ ε i = 1 := by omega
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every corner vertex `rectVertex a b ε` lies in `boxSet a b` whenever `∀ i, a i ≤ b i`. -/
theorem rectVertex_mem_boxSet {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    (ε : Fin n → Fin 2) : rectVertex a b ε ∈ boxSet a b := by
  rw [mem_boxSet_iff]
  intro i
  by_cases h : ε i = 0
  · simp [h, hab i]
  · simp [h, hab i]

/-- Sum of binary coordinates `s(ε) = ε₀ + ⋯ + εₙ₋₁` for `ε : Fin n → Fin 2`. -/
def epsSum {n : ℕ} (ε : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (ε i : ℕ)

theorem epsSum_def {n : ℕ} :
    epsSum (n := n) = fun ε ↦ ∑ i : Fin n, (ε i : ℕ) :=
  rfl

@[simp, grind =]
theorem epsSum_apply {n : ℕ} (ε : Fin n → Fin 2) :
    epsSum ε = ∑ i : Fin n, (ε i : ℕ) :=
  rfl

/-- Bound `epsSum ε ≤ n` for any binary vertex index `ε : Fin n → Fin 2`. -/
theorem epsSum_le {n : ℕ} (ε : Fin n → Fin 2) : epsSum ε ≤ n := by
  calc
    epsSum ε = ∑ i : Fin n, (ε i : ℕ) := rfl
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by omega
    _ = n := by simp

/-- Iterated box integral `∫_{a_{n-1}}^{b_{n-1}} ⋯ ∫_{a_0}^{b_0} φ(t) dt_0 ⋯ dt_{n-1}`. -/
def rectIntegral : ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, _, _, φ => φ 0
  | _ + 1, a, b, φ =>
    rectIntegral (Fin.tail a) (Fin.tail b) (fun w ↦ ∫ t in (a 0)..(b 0), φ (Fin.cons t w))

/-- Evaluation of `rectIntegral` in dimension `0`. -/
theorem rectIntegral_zero (a b : Fin 0 → ℝ) (φ : (Fin 0 → ℝ) → ℝ) :
    rectIntegral a b φ = φ 0 :=
  rfl

/-- Inductive expansion of `rectIntegral` in dimension `n + 1`. -/
theorem rectIntegral_succ {n : ℕ} (a b : Fin (n + 1) → ℝ) (φ : (Fin (n + 1) → ℝ) → ℝ) :
    rectIntegral a b φ =
      rectIntegral (Fin.tail a) (Fin.tail b) (fun w ↦ ∫ t in (a 0)..(b 0), φ (Fin.cons t w)) :=
  rfl

private lemma mem_boxSet_cons_iff {n : ℕ} {a b : Fin (n + 1) → ℝ} {t : ℝ} {w : Fin n → ℝ} :
    Fin.cons t w ∈ boxSet a b ↔
      t ∈ Set.Icc (a 0) (b 0) ∧ w ∈ boxSet (Fin.tail a) (Fin.tail b) := by
  simp only [mem_boxSet_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

private lemma continuousOn_intervalIntegral_boxSet {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : a 0 ≤ b 0) {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : ContinuousOn φ (boxSet a b)) :
    ContinuousOn (fun w ↦ ∫ t in (a 0)..(b 0), φ (Fin.cons t w))
      (boxSet (Fin.tail a) (Fin.tail b)) := by
  let K := Set.Icc (a 0) (b 0)
  let μ : Measure K := Measure.comap Subtype.val volume
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ measurableSet_Icc.subtype_image h)
      _ MeasurableSet.univ, Subtype.coe_image_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let F : (Fin n → ℝ) → K → ℝ := fun w t ↦ φ (Fin.cons (α := fun _ ↦ ℝ) t.1 w)
  have hmap : Continuous (fun p : (Fin n → ℝ) × K ↦
      (Fin.cons (α := fun _ ↦ ℝ) p.2.1 p.1 : Fin (n + 1) → ℝ)) := by
    refine continuous_pi fun i ↦ ?_
    induction i using Fin.cases with
    | zero => exact continuous_subtype_val.comp continuous_snd
    | succ k => exact (continuous_apply k).comp continuous_fst
  have hcont : ContinuousOn F.uncurry
      (boxSet (Fin.tail a) (Fin.tail b) ×ˢ (Set.univ : Set K)) := by
    refine hφ.comp hmap.continuousOn ?_
    intro p hp
    exact mem_boxSet_cons_iff.mpr ⟨p.2.2, hp.1⟩
  have hint := continuousOn_integral_of_compact_support (μ := μ) (k := (Set.univ : Set K))
    isCompact_univ hcont (fun _ x _ hx ↦ (hx (Set.mem_univ x)).elim)
  refine hint.congr fun w _ ↦ ?_
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc (fun t ↦ φ (Fin.cons t w))]

/-- `rectIntegral` agrees with the Bochner set integral over `boxSet a b` with respect to product
Lebesgue measure. -/
theorem rectIntegral_eq_setIntegral {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContinuousOn φ (boxSet a b)) :
    rectIntegral a b φ = ∫ t in boxSet a b, φ t ∂Measure.pi (fun _ ↦ volume) := by
  induction n with
  | zero =>
    have hbox : boxSet a b = Set.univ := by
      ext t; simp
    have hμ : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1 :=
      Measure.pi_empty_univ _
    rw [rectIntegral, hbox, setIntegral_univ, integral_unique, measureReal_def, hμ,
      ENNReal.toReal_one, one_smul]
    exact congrArg φ (Subsingleton.elim _ _)
  | succ n ih =>
    have hmeas : MeasurableSet (boxSet a b) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hintOn : IntegrableOn φ (boxSet a b) (Measure.pi fun _ : Fin (n + 1) ↦ volume) :=
      hφ.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hint : Integrable ((boxSet a b).indicator φ)
        (Measure.pi fun _ : Fin (n + 1) ↦ volume) :=
      (integrable_indicator_iff hmeas).mpr hintOn
    have hint_cons : Integrable
        (fun p : ℝ × (Fin n → ℝ) ↦ (boxSet a b).indicator φ (Fin.cons p.1 p.2))
        (volume.prod (Measure.pi fun _ : Fin n ↦ volume)) := by
      have h0 := TauCeti.integrable_pi_succ (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) hint
      simpa only [fun p : ℝ × (Fin n → ℝ) ↦
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2] using h0
    have hfub := Measure.integral_pi_fin_succ_eq_integral_integral_finCons
      (volume : Measure ℝ) ((boxSet a b).indicator φ) hint_cons
    have hinner : ∀ w : Fin n → ℝ,
        (∫ t : ℝ, (boxSet a b).indicator φ (Fin.cons t w)) =
          (boxSet (Fin.tail a) (Fin.tail b)).indicator
            (fun u ↦ ∫ t in (a 0)..(b 0), φ (Fin.cons t u)) w := by
      intro w
      by_cases hw : w ∈ boxSet (Fin.tail a) (Fin.tail b)
      · have hind : (fun t : ℝ ↦ (boxSet a b).indicator φ (Fin.cons t w)) =
            (Set.Icc (a 0) (b 0)).indicator (fun t ↦ φ (Fin.cons t w)) := by
          ext t
          by_cases ht : t ∈ Set.Icc (a 0) (b 0)
          · have hmem : Fin.cons t w ∈ boxSet a b := mem_boxSet_cons_iff.mpr ⟨ht, hw⟩
            simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
          · have hnot : Fin.cons t w ∉ boxSet a b := by
              rw [mem_boxSet_cons_iff]; exact fun h ↦ ht h.1
            simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnot]
        rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (hab 0), Set.indicator_of_mem hw]
      · have hind : (fun t : ℝ ↦ (boxSet a b).indicator φ (Fin.cons t w)) = 0 := by
          ext t
          have hnot : Fin.cons t w ∉ boxSet a b := by
            rw [mem_boxSet_cons_iff]; exact fun h ↦ hw h.2
          simp [Set.indicator_of_notMem hnot]
        simp [hind, Set.indicator_of_notMem hw]
    have houter_meas : MeasurableSet (boxSet (Fin.tail a) (Fin.tail b)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [← integral_indicator hmeas, hfub]
    simp_rw [hinner]
    rw [integral_indicator houter_meas, rectIntegral]
    exact ih (a := Fin.tail a) (b := Fin.tail b) (fun i ↦ hab i.succ)
      (continuousOn_intervalIntegral_boxSet (hab 0) hφ)

/-- Congruence for `rectIntegral a b` under `Set.EqOn` equality on `boxSet a b` when
`∀ i, a i ≤ b i`. -/
theorem rectIntegral_congr {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {φ₁ φ₂ : (Fin n → ℝ) → ℝ} (h : Set.EqOn φ₁ φ₂ (boxSet a b)) :
    rectIntegral a b φ₁ = rectIntegral a b φ₂ := by
  induction n with
  | zero => exact h (fun i _ ↦ Fin.elim0 i)
  | succ n ih =>
    refine ih (fun i ↦ hab i.succ) fun w hw ↦ ?_
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (hab 0)] at ht
    exact h (mem_boxSet_cons_iff.mpr ⟨ht, hw⟩)

/-- Scalar multiplication pulls out of `rectIntegral`. -/
theorem rectIntegral_const_mul {n : ℕ} (a b : Fin n → ℝ) (c : ℝ) (φ : (Fin n → ℝ) → ℝ) :
    rectIntegral a b (fun t ↦ c * φ t) = c * rectIntegral a b φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rectIntegral]
    rw [← ih]
    refine congrArg (rectIntegral (Fin.tail a) (Fin.tail b)) (funext fun w ↦ ?_)
    exact intervalIntegral.integral_const_mul c (fun t ↦ φ (Fin.cons t w))

/-- Additivity of `rectIntegral` for continuous functions on `boxSet a b` with `∀ i, a i ≤ b i`. -/
theorem rectIntegral_add {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {φ₁ φ₂ : (Fin n → ℝ) → ℝ} (h₁ : ContinuousOn φ₁ (boxSet a b))
    (h₂ : ContinuousOn φ₂ (boxSet a b)) :
    rectIntegral a b (fun t ↦ φ₁ t + φ₂ t) = rectIntegral a b φ₁ + rectIntegral a b φ₂ := by
  have hi₁ : IntegrableOn φ₁ (boxSet a b) (Measure.pi fun _ ↦ volume) :=
    h₁.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hi₂ : IntegrableOn φ₂ (boxSet a b) (Measure.pi fun _ ↦ volume) :=
    h₂.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hadd : ContinuousOn (fun t ↦ φ₁ t + φ₂ t) (boxSet a b) := h₁.add h₂
  rw [rectIntegral_eq_setIntegral hab hadd, rectIntegral_eq_setIntegral hab h₁,
    rectIntegral_eq_setIntegral hab h₂]
  exact integral_add hi₁ hi₂

/-- Linearity with respect to subtraction for `rectIntegral` on `boxSet a b`. -/
theorem rectIntegral_sub {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {φ₁ φ₂ : (Fin n → ℝ) → ℝ} (h₁ : ContinuousOn φ₁ (boxSet a b))
    (h₂ : ContinuousOn φ₂ (boxSet a b)) :
    rectIntegral a b (fun t ↦ φ₁ t - φ₂ t) = rectIntegral a b φ₁ - rectIntegral a b φ₂ := by
  have hi₁ : IntegrableOn φ₁ (boxSet a b) (Measure.pi fun _ ↦ volume) :=
    h₁.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hi₂ : IntegrableOn φ₂ (boxSet a b) (Measure.pi fun _ ↦ volume) :=
    h₂.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsub : ContinuousOn (fun t ↦ φ₁ t - φ₂ t) (boxSet a b) := h₁.sub h₂
  rw [rectIntegral_eq_setIntegral hab hsub, rectIntegral_eq_setIntegral hab h₁,
    rectIntegral_eq_setIntegral hab h₂]
  exact integral_sub hi₁ hi₂

/-- Finite-sum linearity of `rectIntegral` for continuous summands on `boxSet a b`. -/
theorem rectIntegral_finset_sum {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ x ∈ s, ContinuousOn (f x) (boxSet a b)) :
    rectIntegral a b (fun t ↦ ∑ x ∈ s, f x t) = ∑ x ∈ s, rectIntegral a b (f x) := by
  have hsum : ContinuousOn (fun t ↦ ∑ x ∈ s, f x t) (boxSet a b) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
  rw [rectIntegral_eq_setIntegral hab hsum]
  have hi : ∀ x ∈ s, IntegrableOn (f x) (boxSet a b) (Measure.pi fun _ ↦ volume) :=
    fun x hx ↦ (hf x hx).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [integral_finsetSum s hi]
  refine Finset.sum_congr rfl fun x hx ↦ (rectIntegral_eq_setIntegral hab (hf x hx)).symm

private lemma contDiff_cons_left {n : ℕ} (w : Fin n → ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (fun t : ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) t w : Fin (n + 1) → ℝ)) := by
  have heq : (fun t : ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) t w : Fin (n + 1) → ℝ)) =
      fun t ↦ Fin.cons (α := fun _ ↦ ℝ) 0 w + t • Pi.single 0 (1 : ℝ) := by
    ext t i
    cases i using Fin.cases <;> simp
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma hasDerivAt_cons_left {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) u w : Fin (n + 1) → ℝ))
      (Pi.single 0 (1 : ℝ)) t := by
  have heq : (fun u : ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) u w : Fin (n + 1) → ℝ)) =
      fun u ↦ Fin.cons (α := fun _ ↦ ℝ) 0 w + u • Pi.single 0 (1 : ℝ) := by
    ext u i
    cases i using Fin.cases <;> simp
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single 0 (1 : ℝ))).const_add
    (Fin.cons (α := fun _ ↦ ℝ) 0 w)

private lemma intervalIntegral_partialDerivWithin_zero {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) {G : (Fin (n + 1) → ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G (boxSet a b))
    {w : Fin n → ℝ} (hw : w ∈ boxSet (Fin.tail a) (Fin.tail b)) :
    (∫ t in (a 0)..(b 0), partialDerivWithin (boxSet a b) 0 G (Fin.cons t w)) =
      G (Fin.cons (b 0) w) - G (Fin.cons (a 0) w) := by
  let g : ℝ → ℝ := fun t ↦ G (Fin.cons t w)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) t w : Fin (n + 1) → ℝ))
      (Set.Icc (a 0) (b 0)) (boxSet a b) :=
    fun t ht ↦ mem_boxSet_cons_iff.mpr ⟨ht, hw⟩
  have hg : ContDiffOn ℝ 1 g (Set.Icc (a 0) (b 0)) :=
    hG.comp (contDiff_cons_left w).contDiffOn hmaps
  have hderiv : Set.EqOn (fun t ↦ partialDerivWithin (boxSet a b) 0 G (Fin.cons t w))
      (derivWithin g (Set.Icc (a 0) (b 0))) (Set.Icc (a 0) (b 0)) := by
    intro t ht
    have hGd : HasFDerivWithinAt G (fderivWithin ℝ G (boxSet a b) (Fin.cons t w))
        (boxSet a b) (Fin.cons t w) :=
      ((hG (Fin.cons t w) (hmaps ht)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hgd := hGd.comp_hasDerivWithinAt t (hasDerivAt_cons_left w t).hasDerivWithinAt hmaps
    dsimp only
    rw [partialDerivWithin_apply, ← hgd.derivWithin (uniqueDiffOn_Icc (hab 0) t ht)]
    rfl
  rw [intervalIntegral.integral_congr (by
    rw [Set.uIcc_of_le (hab 0).le]
    exact hderiv)]
  exact intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hg (hab 0).le

private lemma contDiff_cons_right {n : ℕ} (u : ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (fun v : Fin n → ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) u v : Fin (n + 1) → ℝ)) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cases 0 (fun j ↦ ContinuousLinearMap.proj j))
  have heq : (fun v : Fin n → ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) u v : Fin (n + 1) → ℝ)) =
      fun v ↦ Fin.cons (α := fun _ ↦ ℝ) u 0 + L v := by
    ext v i
    cases i using Fin.cases <;> simp [L]
  rw [heq]
  exact contDiff_const.add L.contDiff

private lemma partialDerivWithin_succ_cons {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) {K : (Fin (n + 1) → ℝ) → ℝ} (hK : ContDiffOn ℝ 1 K (boxSet a b))
    {u : ℝ} (hu : u ∈ Set.Icc (a 0) (b 0)) {w : Fin n → ℝ}
    (hw : w ∈ boxSet (Fin.tail a) (Fin.tail b)) (j : Fin n) :
    partialDerivWithin (boxSet a b) j.succ K (Fin.cons u w) =
      partialDerivWithin (boxSet (Fin.tail a) (Fin.tail b)) j (fun v ↦ K (Fin.cons u v)) w := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cases 0 (fun k ↦ ContinuousLinearMap.proj k))
  have heq : (fun v : Fin n → ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) u v : Fin (n + 1) → ℝ)) =
      fun v ↦ Fin.cons (α := fun _ ↦ ℝ) u 0 + L v := by
    ext v i
    cases i using Fin.cases <;> simp [L]
  have hL_single : L (Pi.single j (1 : ℝ)) = Pi.single j.succ (1 : ℝ) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [L]
    | succ k => simp [L, Pi.single_apply]
  have hmaps : Set.MapsTo (fun v : Fin n → ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) u v : Fin (n + 1) → ℝ))
      (boxSet (Fin.tail a) (Fin.tail b)) (boxSet a b) :=
    fun v hv ↦ mem_boxSet_cons_iff.mpr ⟨hu, hv⟩
  have hKd : HasFDerivWithinAt K (fderivWithin ℝ K (boxSet a b) (Fin.cons u w))
      (boxSet a b) (Fin.cons u w) :=
    ((hK (Fin.cons u w) (hmaps hw)).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hcons_d : HasFDerivWithinAt
      (fun v : Fin n → ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) u v : Fin (n + 1) → ℝ)) L
      (boxSet (Fin.tail a) (Fin.tail b)) w := by
    rw [heq]
    exact (L.hasFDerivAt.const_add (Fin.cons (α := fun _ ↦ ℝ) u 0)).hasFDerivWithinAt
  have hcomp := (hKd.comp w hcons_d hmaps).fderivWithin
    (uniqueDiffOn_boxSet (fun i ↦ hab i.succ) w hw)
  rw [partialDerivWithin_apply, partialDerivWithin_apply]
  change _ = (fderivWithin ℝ (K ∘ fun v : Fin n → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) u v)
    (boxSet (Fin.tail a) (Fin.tail b)) w) (Pi.single j 1)
  rw [hcomp, ContinuousLinearMap.comp_apply, hL_single]

private lemma partialDerivListWithin_map_succ_cons {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) {js : List (Fin n)} {H : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ∞ω}
    (hH : ContDiffOn ℝ m H (boxSet a b)) (hm : (js.length : ℕ∞ω) ≤ m)
    {u : ℝ} (hu : u ∈ Set.Icc (a 0) (b 0)) {w : Fin n → ℝ}
    (hw : w ∈ boxSet (Fin.tail a) (Fin.tail b)) :
    partialDerivListWithin (boxSet a b) (js.map Fin.succ) H (Fin.cons u w) =
      partialDerivListWithin (boxSet (Fin.tail a) (Fin.tail b)) js
        (fun v ↦ H (Fin.cons u v)) w := by
  induction js generalizing w with
  | nil => rfl
  | cons j js ih =>
    have hm1 : ((js.map Fin.succ).length : ℕ∞ω) + 1 ≤ m := by
      simpa only [List.length_map, List.length_cons, Nat.cast_add, Nat.cast_one] using hm
    have hK : ContDiffOn ℝ 1
        (partialDerivListWithin (boxSet a b) (js.map Fin.succ) H) (boxSet a b) :=
      contDiffOn_partialDerivListWithin (uniqueDiffOn_boxSet hab) hH hm1
    have hcongr : Set.EqOn
        (fun v ↦ partialDerivListWithin (boxSet a b) (js.map Fin.succ) H (Fin.cons u v))
        (partialDerivListWithin (boxSet (Fin.tail a) (Fin.tail b)) js
          (fun v ↦ H (Fin.cons u v)))
        (boxSet (Fin.tail a) (Fin.tail b)) := by
      intro v hv
      exact ih (le_trans (by simp) hm) hv
    rw [List.map_cons, partialDerivListWithin_cons,
      partialDerivWithin_succ_cons hab hK hu hw j]
    exact partialDerivWithin_congr j hcongr hw

private lemma epsSum_cons {n : ℕ} (e : Fin 2) (ε : Fin n → Fin 2) :
    epsSum (Fin.cons e ε) = (e : ℕ) + epsSum ε := by
  simp [Fin.sum_univ_succ]

private lemma rectVertex_cons {n : ℕ} (a b : Fin (n + 1) → ℝ) (e : Fin 2) (ε : Fin n → Fin 2) :
    rectVertex a b (Fin.cons e ε) =
      Fin.cons (if e = 0 then a 0 else b 0) (rectVertex (Fin.tail a) (Fin.tail b) ε) := by
  ext i
  cases i using Fin.cases <;> simp [Fin.tail]

/-- Fundamental theorem of calculus on a coordinate box. -/
theorem rectIntegral_partialDerivListWithin_boxSet {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiffOn ℝ n φ (boxSet a b)) :
    rectIntegral a b (partialDerivListWithin (boxSet a b) (List.finRange n) φ) =
      ∑ ε : Fin n → Fin 2, (-1 : ℝ) ^ (n - epsSum ε) * φ (rectVertex a b ε) := by
  induction n with
  | zero =>
    simp only [List.finRange_zero, partialDerivListWithin_nil, rectIntegral, epsSum_apply,
      Finset.univ_eq_empty, Finset.sum_empty, tsub_zero, pow_zero, one_mul,
      Fintype.sum_unique]
    exact congrArg φ (Subsingleton.elim _ _)
  | succ n ih =>
    have hG_C1 : ContDiffOn ℝ 1
        (partialDerivListWithin (boxSet a b) ((List.finRange n).map Fin.succ) φ) (boxSet a b) := by
      refine contDiffOn_partialDerivListWithin (uniqueDiffOn_boxSet hab) hφ ?_
      simp [Nat.cast_add]
    have hbox_tail : UniqueDiffOn ℝ (boxSet (Fin.tail a) (Fin.tail b)) :=
      uniqueDiffOn_boxSet fun i ↦ hab i.succ
    have hφ_b : ContDiffOn ℝ n (fun v ↦ φ (Fin.cons (b 0) v))
        (boxSet (Fin.tail a) (Fin.tail b)) :=
      hφ.of_le (by exact_mod_cast Nat.le_succ n) |>.comp (contDiff_cons_right (b 0)).contDiffOn
        fun v hv ↦ mem_boxSet_cons_iff.mpr ⟨Set.right_mem_Icc.mpr (hab 0).le, hv⟩
    have hφ_a : ContDiffOn ℝ n (fun v ↦ φ (Fin.cons (a 0) v))
        (boxSet (Fin.tail a) (Fin.tail b)) :=
      hφ.of_le (by exact_mod_cast Nat.le_succ n) |>.comp (contDiff_cons_right (a 0)).contDiffOn
        fun v hv ↦ mem_boxSet_cons_iff.mpr ⟨Set.left_mem_Icc.mpr (hab 0).le, hv⟩
    have hGb_cont : ContinuousOn
        (partialDerivListWithin (boxSet (Fin.tail a) (Fin.tail b)) (List.finRange n)
          (fun v ↦ φ (Fin.cons (b 0) v)))
        (boxSet (Fin.tail a) (Fin.tail b)) :=
      (contDiffOn_partialDerivListWithin hbox_tail hφ_b (r := 0) (by simp)).continuousOn
    have hGa_cont : ContinuousOn
        (partialDerivListWithin (boxSet (Fin.tail a) (Fin.tail b)) (List.finRange n)
          (fun v ↦ φ (Fin.cons (a 0) v)))
        (boxSet (Fin.tail a) (Fin.tail b)) :=
      (contDiffOn_partialDerivListWithin hbox_tail hφ_a (r := 0) (by simp)).continuousOn
    have hinner : Set.EqOn
        (fun w ↦ ∫ t in (a 0)..(b 0),
          partialDerivListWithin (boxSet a b) (List.finRange (n + 1)) φ (Fin.cons t w))
        (fun w ↦
          partialDerivListWithin (boxSet (Fin.tail a) (Fin.tail b)) (List.finRange n)
            (fun v ↦ φ (Fin.cons (b 0) v)) w -
          partialDerivListWithin (boxSet (Fin.tail a) (Fin.tail b)) (List.finRange n)
            (fun v ↦ φ (Fin.cons (a 0) v)) w)
        (boxSet (Fin.tail a) (Fin.tail b)) := by
      intro w hw
      dsimp only
      rw [List.finRange_succ, partialDerivListWithin_cons,
        intervalIntegral_partialDerivWithin_zero hab hG_C1 hw]
      have hlen : ((List.finRange n).length : ℕ∞ω) ≤ ((n + 1 : ℕ) : ℕ∞ω) := by
        simp
      rw [partialDerivListWithin_map_succ_cons hab hφ hlen (Set.right_mem_Icc.mpr (hab 0).le) hw,
        partialDerivListWithin_map_succ_cons hab hφ hlen (Set.left_mem_Icc.mpr (hab 0).le) hw]
    have htail_lt : ∀ i : Fin n, Fin.tail a i < Fin.tail b i := fun i ↦ hab i.succ
    have htail_le : ∀ i : Fin n, Fin.tail a i ≤ Fin.tail b i := fun i ↦ (htail_lt i).le
    have hLHS : rectIntegral a b
          (partialDerivListWithin (boxSet a b) (List.finRange (n + 1)) φ) =
        (∑ ε : Fin n → Fin 2, (-1 : ℝ) ^ (n - epsSum ε) *
          φ (Fin.cons (b 0) (rectVertex (Fin.tail a) (Fin.tail b) ε))) -
        (∑ ε : Fin n → Fin 2, (-1 : ℝ) ^ (n - epsSum ε) *
          φ (Fin.cons (a 0) (rectVertex (Fin.tail a) (Fin.tail b) ε))) := by
      rw [rectIntegral, rectIntegral_congr htail_le hinner,
        rectIntegral_sub htail_le hGb_cont hGa_cont,
        ih htail_lt hφ_b, ih htail_lt hφ_a]
    rw [hLHS]
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)
    have hsum : (∑ ε : Fin (n + 1) → Fin 2, (-1 : ℝ) ^ (n + 1 - epsSum ε) *
          φ (rectVertex a b ε)) =
        ∑ p : Fin 2 × (Fin n → Fin 2),
          (-1 : ℝ) ^ (n + 1 - epsSum (Fin.cons p.1 p.2)) *
            φ (rectVertex a b (Fin.cons p.1 p.2)) := by
      refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
      congr 2
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, sub_eq_add_neg]
    conv_rhs => rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have h1 : ((1 : Fin 2) : ℕ) + epsSum ε = 1 + epsSum ε := rfl
      have hsub : n + 1 - (1 + epsSum ε) = n - epsSum ε := by omega
      rw [epsSum_cons, rectVertex_cons, h1, hsub]
      simp
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have hle : epsSum ε ≤ n := epsSum_le ε
      have h0 : ((0 : Fin 2) : ℕ) + epsSum ε = epsSum ε := zero_add _
      have hsub : n + 1 - epsSum ε = n - epsSum ε + 1 := by omega
      rw [epsSum_cons, rectVertex_cons, h0, hsub, pow_succ]
      simp

/-- The zero property on adjacent coordinate diagonals within a domain `Ω`:
`φ(t) = 0` whenever `t ∈ Ω` and `t_i = t_{i+1}`. -/
def HasZeroPropertyOn {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Ω, ∀ i : Fin (n - 1), t ⟨i.1, by omega⟩ = t ⟨i.1 + 1, by omega⟩ → φ t = 0

/-- Characterization of `HasZeroPropertyOn`. -/
@[simp, grind =]
theorem hasZeroPropertyOn_iff {n : ℕ} (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    HasZeroPropertyOn Ω φ ↔
      ∀ t ∈ Ω, ∀ i : Fin (n - 1), t ⟨i.1, by omega⟩ = t ⟨i.1 + 1, by omega⟩ → φ t = 0 :=
  Iff.rfl

/-- The global zero property on adjacent coordinate diagonals: `φ(t) = 0` whenever `t_i = t_{i+1}`.
-/
def HasZeroProperty {n : ℕ} (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t : Fin n → ℝ, ∀ i : Fin (n - 1), t ⟨i.1, by omega⟩ = t ⟨i.1 + 1, by omega⟩ → φ t = 0

@[simp, grind =]
theorem hasZeroProperty_iff {n : ℕ} (φ : (Fin n → ℝ) → ℝ) :
    HasZeroProperty φ ↔
      ∀ t : Fin n → ℝ, ∀ i : Fin (n - 1), t ⟨i.1, by omega⟩ = t ⟨i.1 + 1, by omega⟩ → φ t = 0 :=
  Iff.rfl

/-- Any function with the global zero property satisfies `HasZeroPropertyOn Ω` on every domain `Ω`.
-/
theorem HasZeroProperty.hasZeroPropertyOn {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hz : HasZeroProperty φ)
    (Ω : Set (Fin n → ℝ)) : HasZeroPropertyOn Ω φ :=
  fun t _ i h ↦ hz t i h

/-- Sequential rectangle `R(x) = [x₀, x₁] × [x₁, x₂] × ⋯ × [xₙ₋₁, xₙ]`. -/
def seqRect {n : ℕ} (x : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  boxSet (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)

theorem seqRect_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    seqRect x = boxSet (fun i ↦ x i.castSucc) (fun i ↦ x i.succ) :=
  rfl

@[simp, grind =]
theorem mem_seqRect_iff {n : ℕ} {x : Fin (n + 1) → ℝ} {t : Fin n → ℝ} :
    t ∈ seqRect x ↔ ∀ i : Fin n, t i ∈ Set.Icc (x i.castSucc) (x i.succ) :=
  mem_boxSet_iff

/-- The `i`-th reduced vertex `v_i` of `R(x)`, omitting `x_{n - i}` (in 0-indexed coordinates). -/
def seqVertex {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (j : Fin n) : ℝ :=
  x (i.rev.succAbove j)

theorem seqVertex_def {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    seqVertex x i = fun j ↦ x (i.rev.succAbove j) :=
  rfl

@[simp, grind =]
theorem seqVertex_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (j : Fin n) :
    seqVertex x i j = x (i.rev.succAbove j) :=
  rfl

/-- Every reduced vertex `seqVertex x i` belongs to `seqRect x` for monotone `x`. -/
theorem seqVertex_mem_seqRect {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x)
    (i : Fin (n + 1)) : seqVertex x i ∈ seqRect x := by
  rw [mem_seqRect_iff]
  intro j
  refine ⟨hx ?_, hx ?_⟩
  · simp [Fin.succAbove]
    split_ifs <;> simp [Fin.le_iff_val_le_val]
  · simp [Fin.succAbove]
    split_ifs <;> simp [Fin.le_iff_val_le_val]

/-- The sequential rectangle `seqRect x` has unique derivatives on `ℝⁿ` for strictly
increasing `x`. -/
theorem uniqueDiffOn_seqRect {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    UniqueDiffOn ℝ (seqRect x) :=
  uniqueDiffOn_boxSet fun i ↦ hx i.castSucc_lt_succ

/-- Every point of `seqRect x` lies in the closure of its interior for strictly increasing `x`. -/
theorem seqRect_subset_closure_interior {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    seqRect x ⊆ closure (interior (seqRect x)) :=
  boxSet_subset_closure_interior fun i ↦ hx i.castSucc_lt_succ

/-- The coordinate sum `sumCoord t` on `seqRect x` lies in `[∑ x_i, ∑ x_{i+1}]`. -/
theorem sumCoord_mem_Icc_of_mem_seqRect {n : ℕ} {x : Fin (n + 1) → ℝ} {t : Fin n → ℝ}
    (ht : t ∈ seqRect x) :
    sumCoord t ∈ Set.Icc (∑ i : Fin n, x i.castSucc) (∑ i : Fin n, x i.succ) := by
  rw [mem_seqRect_iff] at ht
  exact ⟨Finset.sum_le_sum fun i _ ↦ (ht i).1, Finset.sum_le_sum fun i _ ↦ (ht i).2⟩

private def monotoneBitVec {n : ℕ} (i : Fin (n + 1)) (j : Fin n) : Fin 2 :=
  if j.1 < n - i.1 then 0 else 1

private lemma monotoneBitVec_monotone {n : ℕ} (i : Fin (n + 1)) :
    Monotone (monotoneBitVec i) := by
  intro j₁ j₂ hj
  simp only [monotoneBitVec]
  split_ifs <;> omega

private lemma epsSum_monotoneBitVec {n : ℕ} (i : Fin (n + 1)) :
    epsSum (monotoneBitVec i) = i.1 := by
  simp only [epsSum_apply, monotoneBitVec]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((if k < n - i.1 then (0 : Fin 2) else 1 : Fin 2) : ℕ)) n]
  have hcast : ∀ k, ((if k < n - i.1 then (0 : Fin 2) else 1 : Fin 2) : ℕ) =
      if k < n - i.1 then 0 else 1 := fun k ↦ by split_ifs <;> rfl
  simp_rw [hcast, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    mul_one]
  have hfilt : (Finset.range n).filter (fun x ↦ ¬x < n - i.1) = Finset.Ico (n - i.1) n := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, not_lt]
    tauto
  rw [hfilt, Nat.card_Ico]
  omega

private lemma rectVertex_seq_monotoneBitVec {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    rectVertex (fun j ↦ x j.castSucc) (fun j ↦ x j.succ) (monotoneBitVec i) =
      seqVertex x i := by
  ext j
  simp only [rectVertex_apply, monotoneBitVec, seqVertex_apply, Fin.succAbove]
  by_cases hj : j.1 < n - i.1
  · have hlt : j.castSucc < i.rev := Fin.lt_def.mpr (by simpa [Fin.val_rev] using hj)
    simp [hj, hlt]
  · have hnlt : ¬ j.castSucc < i.rev := by
      simpa [Fin.lt_def, Fin.val_rev] using hj
    simp [hj, hnlt]

private lemma exists_monotoneBitVec_of_monotone {n : ℕ} {ε : Fin n → Fin 2} (hε : Monotone ε) :
    ∃ i : Fin (n + 1), monotoneBitVec i = ε := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ε j = 0)
  have hk_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let i : Fin (n + 1) := ⟨n - S.card, by omega⟩
  refine ⟨i, funext fun j ↦ ?_⟩
  have hmem_iff : j ∈ S ↔ j.1 < S.card := by
    constructor
    · intro hj
      have hsub : Finset.Iic j ⊆ S := by
        intro l hl
        rw [Finset.mem_Iic] at hl
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ l, ?_⟩
        have hle := hε hl
        rw [(Finset.mem_filter.mp hj).2] at hle
        omega
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hc
      omega
    · intro hj
      by_contra hnot
      have hsub : S ⊆ Finset.Iio j := by
        intro l hl
        rw [Finset.mem_Iio]
        by_contra hnl
        rw [not_lt] at hnl
        apply hnot
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        have hle := hε hnl
        rw [(Finset.mem_filter.mp hl).2] at hle
        omega
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hc
      omega
  have hni : n - i.1 = S.card := by simp [i]; omega
  simp only [monotoneBitVec, hni]
  by_cases hjS : j ∈ S
  · have hjlt := hmem_iff.mp hjS
    simp only [hjlt, ↓reduceIte]
    exact (Finset.mem_filter.mp hjS).2.symm
  · have hjge : ¬ j.1 < S.card := fun h ↦ hjS (hmem_iff.mpr h)
    simp only [hjge, ↓reduceIte]
    have hne : ε j ≠ 0 := fun h0 ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
    omega

private lemma zeroPropertyOn_rectVertex_of_not_monotone {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) {φ : (Fin n → ℝ) → ℝ} (hz : HasZeroPropertyOn (seqRect x) φ)
    {ε : Fin n → Fin 2} (hε : ¬ Monotone ε) :
    φ (rectVertex (fun j ↦ x j.castSucc) (fun j ↦ x j.succ) ε) = 0 := by
  cases n with
  | zero => exact (hε (fun a b _ ↦ by rw [Subsingleton.elim a b])).elim
  | succ m =>
    rw [Fin.monotone_iff_le_succ, not_forall] at hε
    rcases hε with ⟨k, hk⟩
    have h1 : ε k.castSucc = 1 := by omega
    have h0 : ε k.succ = 0 := by omega
    have hmem : rectVertex (fun j ↦ x j.castSucc) (fun j ↦ x j.succ) ε ∈ seqRect x :=
      rectVertex_mem_boxSet (fun j ↦ hx j.castSucc_le_succ) ε
    refine hz _ hmem k ?_
    have hk1 : (⟨k.1, by omega⟩ : Fin (m + 1)) = k.castSucc := rfl
    have hk2 : (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) = k.succ := rfl
    rw [hk1, hk2]
    simp [h1, h0]

/-- Boundary reduction on a sequential rectangle for functions satisfying the zero property on
`seqRect x`. -/
theorem rectIntegral_partialDerivListWithin_seqRect_of_zeroPropertyOn {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ n φ (seqRect x)) (hz : HasZeroPropertyOn (seqRect x) φ) :
    rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
      (partialDerivListWithin (seqRect x) (List.finRange n) φ) =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (n - i.1) * φ (seqVertex x i) := by
  have hab : ∀ i : Fin n, x i.castSucc < x i.succ := fun i ↦ hx i.castSucc_lt_succ
  rw [seqRect_def, rectIntegral_partialDerivListWithin_boxSet hab
    (by simpa only [← seqRect_def] using hφ)]
  let F : (Fin n → Fin 2) → ℝ := fun ε ↦
    (-1 : ℝ) ^ (n - epsSum ε) * φ (rectVertex (fun j ↦ x j.castSucc) (fun j ↦ x j.succ) ε)
  have hzero : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Fin 2 ↦ ¬ Monotone ε), F ε = 0 := by
    refine Finset.sum_eq_zero fun ε hε ↦ ?_
    rw [Finset.mem_filter] at hε
    simp [F, zeroPropertyOn_rectVertex_of_not_monotone hx.monotone hz hε.2]
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Monotone F, hzero, add_zero]
  refine (Finset.sum_bij (fun i _ ↦ monotoneBitVec i) ?_ ?_ ?_ ?_).symm
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, monotoneBitVec_monotone i⟩
  · intro i₁ _ i₂ _ hEq
    exact Fin.ext <| by simpa only [epsSum_monotoneBitVec] using congrArg epsSum hEq
  · intro ε hε
    obtain ⟨i, hi⟩ := exists_monotoneBitVec_of_monotone (Finset.mem_filter.mp hε).2
    exact ⟨i, Finset.mem_univ i, hi⟩
  · intro i _
    simp only [F, epsSum_monotoneBitVec, rectVertex_seq_monotoneBitVec]

/-- Boundary reduction on a sequential rectangle for functions with the global zero property. -/
theorem rectIntegral_partialDerivListWithin_seqRect_of_zeroProperty {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ n φ (seqRect x)) (hz : HasZeroProperty φ) :
    rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
      (partialDerivListWithin (seqRect x) (List.finRange n) φ) =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (n - i.1) * φ (seqVertex x i) :=
  rectIntegral_partialDerivListWithin_seqRect_of_zeroPropertyOn hx hφ (hz.hasZeroPropertyOn _)

end RectangleIntegration

end Papers.arxiv_2603_18867
