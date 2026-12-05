module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2607_10765.Defs

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asano Contraction, Multilinear Generating Polynomials, and Hurwitz Closure

This module builds the Suzuki-Fisher generating-polynomial and Asano-contraction machinery for
Lemma 1 (`lem:zero_free`) of Chaithanya Rayudu and Jun Takahashi, *"Spectral gap of Lee-Yang
Hamiltonians"* (`arXiv:2607.10765v1`).

## Main declarations

* `Papers.arxiv_2607_10765.openPolydisc`, `IsZeroFreeOnPolydisc`, `IsMultilinear`:
  the open unit polydisc `‖z a‖ < 1`, zero-freeness on it, and multilinear polynomials.
* `Papers.arxiv_2607_10765.contractList`, `contractDeg`, `isZeroFreeOnPolydisc_contractList`,
  `contractList_monomial_eq`, `contractDeg_spec`: Asano contraction preserving zero-freeness.
* `Papers.arxiv_2607_10765.genPoly`, `basisMonomial`, `multilinearSupport`, `pairVar`,
  `isZeroFreeOnPolydisc_genPoly_one`, `isZeroFreeOnPolydisc_genPoly_conjTranspose`,
  `isZeroFreeOnPolydisc_genPoly_mul`: matrix generating polynomials and closure under adjoint
  and matrix multiplication for invertible matrices via Hurwitz's theorem.

## Source correspondence

* `lem:zero_free` (`main.tex:50-64`, `suzuki1971zeros` / `asano1970theorems`): Asano contraction
  and generating-polynomial closure infrastructure.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2607_10765

section PolydiscAndAsano

/-- Open unit polydisc `{z : α → ℂ | ∀ a, ‖z a‖ < 1}`. -/
def openPolydisc (α : Type*) : Set (α → ℂ) :=
  {z | ∀ a, ‖z a‖ < 1}

/-- Definitional unfolding of `openPolydisc`. -/
theorem openPolydisc_def (α : Type*) : openPolydisc α = {z : α → ℂ | ∀ a, ‖z a‖ < 1} := by
  rw [openPolydisc]

/-- Membership characterization for `openPolydisc`. -/
@[simp]
theorem mem_openPolydisc {α : Type*} {z : α → ℂ} :
    z ∈ openPolydisc α ↔ ∀ a, ‖z a‖ < 1 :=
  Iff.rfl

/-- The origin lies in `openPolydisc α`. -/
theorem zero_mem_openPolydisc (α : Type*) : (0 : α → ℂ) ∈ openPolydisc α := by
  intro a
  simp

/-- `openPolydisc α` is open when `α` is finite. -/
theorem isOpen_openPolydisc (α : Type*) [Finite α] : IsOpen (openPolydisc α) := by
  have heq : openPolydisc α = Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [openPolydisc_def]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball

/-- `openPolydisc α` is preconnected (being convex). -/
theorem isPreconnected_openPolydisc (α : Type*) : IsPreconnected (openPolydisc α) := by
  have heq : openPolydisc α = Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [openPolydisc_def]
  rw [heq]
  exact (convex_pi fun _ _ ↦ convex_ball (0 : ℂ) 1).isPreconnected

/-- Predicate stating that `P : MvPolynomial α ℂ` never vanishes on `openPolydisc α`. -/
def IsZeroFreeOnPolydisc {α : Type*} (P : MvPolynomial α ℂ) : Prop :=
  ∀ z ∈ openPolydisc α, MvPolynomial.eval z P ≠ 0

/-- Definitional unfolding of `IsZeroFreeOnPolydisc`. -/
theorem isZeroFreeOnPolydisc_def {α : Type*} (P : MvPolynomial α ℂ) :
    IsZeroFreeOnPolydisc P = ∀ z ∈ openPolydisc α, MvPolynomial.eval z P ≠ 0 := by
  rw [IsZeroFreeOnPolydisc]

/-- Characterization of `IsZeroFreeOnPolydisc`. -/
theorem isZeroFreeOnPolydisc_iff {α : Type*} {P : MvPolynomial α ℂ} :
    IsZeroFreeOnPolydisc P ↔ ∀ z ∈ openPolydisc α, MvPolynomial.eval z P ≠ 0 :=
  Iff.rfl

/-- Predicate stating that every monomial in `P.support` has degree at most `1` in each variable.
-/
def IsMultilinear {α : Type*} (P : MvPolynomial α ℂ) : Prop :=
  ∀ m ∈ P.support, ∀ a : α, m a ≤ 1

/-- Definitional unfolding of `IsMultilinear`. -/
theorem isMultilinear_def {α : Type*} (P : MvPolynomial α ℂ) :
    IsMultilinear P = ∀ m ∈ P.support, ∀ a : α, m a ≤ 1 := by
  rw [IsMultilinear]

/-- Characterization of `IsMultilinear`. -/
theorem isMultilinear_iff {α : Type*} {P : MvPolynomial α ℂ} :
    IsMultilinear P ↔ ∀ m ∈ P.support, ∀ a : α, m a ≤ 1 :=
  Iff.rfl

private lemma asano_scalar {a b c d : ℂ}
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → a + b * u + c * v + d * u * v ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) : a + d * t ≠ 0 := by
  intro had
  by_cases hd : d = 0
  · subst hd
    simp only [zero_mul, add_zero] at had
    exact h 0 0 (by simp) (by simp) (by simp [had])
  · by_cases ha : a = 0
    · subst ha
      exact h 0 0 (by simp) (by simp) (by simp)
    · have had_norm : ‖a‖ < ‖d‖ := by
        have heq : a = -(d * t) := eq_neg_of_add_eq_zero_left had
        rw [heq, norm_neg, norm_mul]
        exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hd) ht
      set Δ : ℂ := (b + c) ^ 2 - 4 * d * a
      set s : ℂ := Δ ^ ((2 : ℕ)⁻¹ : ℂ)
      have hs : s ^ 2 = Δ := Complex.cpow_nat_inv_pow Δ (by norm_num)
      set r₁ : ℂ := (-(b + c) + s) / (2 * d)
      set r₂ : ℂ := (-(b + c) - s) / (2 * d)
      have hd2 : (2 : ℂ) * d ≠ 0 := mul_ne_zero two_ne_zero hd
      have hr₁ : a + b * r₁ + c * r₁ + d * r₁ * r₁ = 0 := by
        have hcalc : (a + b * r₁ + c * r₁ + d * r₁ * r₁) * (4 * d) = s ^ 2 - Δ := by
          dsimp [r₁, Δ]
          field_simp [hd2]
          ring
        rw [hs, sub_self] at hcalc
        exact (mul_eq_zero.mp hcalc).resolve_right (mul_ne_zero (by norm_num) hd)
      have hr₂ : a + b * r₂ + c * r₂ + d * r₂ * r₂ = 0 := by
        have hcalc : (a + b * r₂ + c * r₂ + d * r₂ * r₂) * (4 * d) = s ^ 2 - Δ := by
          dsimp [r₂, Δ]
          field_simp [hd2]
          ring
        rw [hs, sub_self] at hcalc
        exact (mul_eq_zero.mp hcalc).resolve_right (mul_ne_zero (by norm_num) hd)
      have hprod : r₁ * r₂ = a / d := by
        have hcalc : r₁ * r₂ * (4 * d ^ 2) = (-(b + c)) ^ 2 - s ^ 2 := by
          dsimp [r₁, r₂]
          field_simp [hd2]
          ring
        rw [hs] at hcalc
        have hcalc2 : r₁ * r₂ * (4 * d ^ 2) = (a / d) * (4 * d ^ 2) := by
          rw [hcalc]
          dsimp [Δ]
          field_simp [hd]
          ring
        exact mul_right_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) hcalc2
      have hnorm_prod : ‖r₁‖ * ‖r₂‖ < 1 := by
        rw [← norm_mul, hprod, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr hd)).mpr had_norm
      have hlt : ‖r₁‖ < 1 ∨ ‖r₂‖ < 1 := by
        by_contra hge
        push Not at hge
        have h1 := mul_le_mul hge.1 hge.2 zero_le_one (norm_nonneg r₁)
        linarith
      rcases hlt with h1 | h2
      · exact h r₁ r₁ h1 h1 hr₁
      · exact h r₂ r₂ h2 h2 hr₂

/-- Monomial action of single-pair Asano contraction sending `(p, q)` of equal degree to `w`. -/
noncomputable def contractMonomial {α : Type*} (p q w : α) (m : α →₀ ℕ) (c : ℂ) :
    MvPolynomial α ℂ :=
  if m p = 0 ∧ m q = 0 then MvPolynomial.monomial m c
  else if m p = 1 ∧ m q = 1 then
    MvPolynomial.monomial (m - Finsupp.single p 1 - Finsupp.single q 1 + Finsupp.single w 1) c
  else 0

/-- Definitional unfolding of `contractMonomial`. -/
theorem contractMonomial_def {α : Type*} (p q w : α) (m : α →₀ ℕ) (c : ℂ) :
    contractMonomial p q w m c =
      if m p = 0 ∧ m q = 0 then MvPolynomial.monomial m c
      else if m p = 1 ∧ m q = 1 then
        MvPolynomial.monomial
          (m - Finsupp.single p 1 - Finsupp.single q 1 + Finsupp.single w 1) c
      else 0 := by
  rw [contractMonomial]

private lemma contractMonomial_zero {α : Type*} (p q w : α) (m : α →₀ ℕ) :
    contractMonomial p q w m 0 = 0 := by
  rw [contractMonomial_def]
  split_ifs <;> simp

/-- Single-step Asano contraction on a polynomial `P` contracting `(p, q)` into `w`. -/
noncomputable def contractVar {α : Type*} (p q w : α)
    (P : MvPolynomial α ℂ) : MvPolynomial α ℂ :=
  ∑ m ∈ P.support, contractMonomial p q w m (P.coeff m)

/-- Definitional unfolding of `contractVar`. -/
theorem contractVar_def {α : Type*} (p q w : α) (P : MvPolynomial α ℂ) :
    contractVar p q w P = ∑ m ∈ P.support, contractMonomial p q w m (P.coeff m) := by
  rw [contractVar]

private lemma contractVar_eq_sum_of_support_subset {α : Type*} (p q w : α)
    {P : MvPolynomial α ℂ} {S : Finset (α →₀ ℕ)} (hS : P.support ⊆ S) :
    contractVar p q w P = ∑ m ∈ S, contractMonomial p q w m (P.coeff m) := by
  rw [contractVar_def]
  refine Finset.sum_subset hS fun m _ hm ↦ ?_
  have hc : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
  rw [hc, contractMonomial_zero]

private lemma contractVar_zero {α : Type*} (p q w : α) :
    contractVar p q w (0 : MvPolynomial α ℂ) = 0 := by
  simp [contractVar_def]

private lemma contractVar_add {α : Type*} (p q w : α)
    (P Q : MvPolynomial α ℂ) :
    contractVar p q w (P + Q) = contractVar p q w P + contractVar p q w Q := by
  classical
  set S := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ S := MvPolynomial.support_add
  rw [contractVar_eq_sum_of_support_subset p q w hPQ,
    contractVar_eq_sum_of_support_subset p q w Finset.subset_union_left,
    contractVar_eq_sum_of_support_subset p q w Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, contractMonomial_def, contractMonomial_def,
    contractMonomial_def]
  split_ifs <;> simp [map_add]

private lemma contractVar_monomial {α : Type*} (p q w : α)
    (m : α →₀ ℕ) (c : ℂ) :
    contractVar p q w (MvPolynomial.monomial m c) = contractMonomial p q w m c := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [contractVar_zero, contractMonomial_zero]
  · rw [contractVar_def, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
      Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma eval_contractVar_ne_zero {α : Type*} {p q w : α}
    (hpq : p ≠ q) {P : MvPolynomial α ℂ}
    (hP_mult : ∀ m ∈ P.support, m p ≤ 1 ∧ m q ≤ 1 ∧ m w = 0)
    (hP_nz : IsZeroFreeOnPolydisc P) :
    IsZeroFreeOnPolydisc (contractVar p q w P) := by
  classical
  intro z hz
  let mBase : (α →₀ ℕ) → (α →₀ ℕ) := fun m ↦ m - Finsupp.single p (m p) - Finsupp.single q (m q)
  let cBase : (α →₀ ℕ) → ℂ := fun m ↦
    P.coeff m * ((mBase m).prod fun a k ↦ z a ^ k)
  let A : ℂ := ∑ m ∈ P.support, if m p = 0 ∧ m q = 0 then cBase m else 0
  let B : ℂ := ∑ m ∈ P.support, if m p = 1 ∧ m q = 0 then cBase m else 0
  let C : ℂ := ∑ m ∈ P.support, if m p = 0 ∧ m q = 1 then cBase m else 0
  let D : ℂ := ∑ m ∈ P.support, if m p = 1 ∧ m q = 1 then cBase m else 0
  have hmBase_split (m : α →₀ ℕ) :
      m = mBase m + Finsupp.single p (m p) + Finsupp.single q (m q) := by
    ext a
    simp only [mBase, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hap : a = p
    · subst hap; simp [Ne.symm hpq]
    · by_cases haq : a = q
      · subst haq; simp [hpq]
      · simp [Ne.symm hap, Ne.symm haq]
  have hmBase_p (m : α →₀ ℕ) : mBase m p = 0 := by
    simp [mBase, hpq.symm]
  have hmBase_q (m : α →₀ ℕ) : mBase m q = 0 := by
    simp [mBase]
  have hmBase_prod_update (m : α →₀ ℕ) (u v : ℂ) :
      ((mBase m).prod fun a k ↦ (Function.update (Function.update z p u) q v a) ^ k) =
        (mBase m).prod fun a k ↦ z a ^ k := by
    refine Finsupp.prod_congr fun a ha ↦ ?_
    have hap : a ≠ p := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp ha (hmBase_p m)
    have haq : a ≠ q := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp ha (hmBase_q m)
    rw [Function.update_of_ne haq, Function.update_of_ne hap]
  have heval_uv (u v : ℂ) :
      MvPolynomial.eval (Function.update (Function.update z p u) q v) P =
        A + B * u + C * v + D * u * v := by
    rw [P.as_sum, map_sum]
    have hsum :
        (∑ m ∈ P.support, MvPolynomial.eval (Function.update (Function.update z p u) q v)
          (MvPolynomial.monomial m (P.coeff m))) =
        ∑ m ∈ P.support,
          ((if m p = 0 ∧ m q = 0 then cBase m else 0) +
            (if m p = 1 ∧ m q = 0 then cBase m else 0) * u +
            (if m p = 0 ∧ m q = 1 then cBase m else 0) * v +
            (if m p = 1 ∧ m q = 1 then cBase m else 0) * u * v) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hmp, hmq, _⟩ := hP_mult m hm
      let z' := Function.update (Function.update z p u) q v
      have hz'p : z' p = u := by simp [z', hpq]
      have hz'q : z' q = v := by simp [z']
      have hev : MvPolynomial.eval z' (MvPolynomial.monomial m (P.coeff m)) =
          cBase m * u ^ (m p) * v ^ (m q) := by
        rw [MvPolynomial.eval_monomial]
        have hprod_m : m.prod (fun a k ↦ z' a ^ k) =
            (mBase m + Finsupp.single p (m p) + Finsupp.single q (m q)).prod
              (fun a k ↦ z' a ^ k) := by
          rw [← hmBase_split m]
        rw [hprod_m, Finsupp.prod_add_index' (by simp) (by intro a b c; ring),
          Finsupp.prod_add_index' (by simp) (by intro a b c; ring),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
          hmBase_prod_update, hz'p, hz'q]
        dsimp [cBase]
        ring
      rw [hev]
      have hp01 : m p = 0 ∨ m p = 1 := by omega
      have hq01 : m q = 0 ∨ m q = 1 := by omega
      rcases hp01 with hp0 | hp1 <;> rcases hq01 with hq0 | hq1
      · simp [hp0, hq0]
      · simp [hp0, hq1]
      · simp [hp1, hq0]
      · simp [hp1, hq1]
    rw [hsum]
    simp only [A, B, C, D, Finset.sum_add_distrib, Finset.sum_mul]
  have heval_contract : MvPolynomial.eval z (contractVar p q w P) = A + D * z w := by
    rw [contractVar_def, map_sum]
    have hsum :
        (∑ m ∈ P.support, MvPolynomial.eval z (contractMonomial p q w m (P.coeff m))) =
        ∑ m ∈ P.support,
          ((if m p = 0 ∧ m q = 0 then cBase m else 0) +
            (if m p = 1 ∧ m q = 1 then cBase m else 0) * z w) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hmp, hmq, _⟩ := hP_mult m hm
      rw [contractMonomial_def]
      have hp01 : m p = 0 ∨ m p = 1 := by omega
      have hq01 : m q = 0 ∨ m q = 1 := by omega
      rcases hp01 with hp0 | hp1 <;> rcases hq01 with hq0 | hq1
      · simp only [hp0, hq0, and_self, ↓reduceIte, MvPolynomial.eval_monomial]
        have hm_eq : m = mBase m := by
          ext a
          simp [mBase, hp0, hq0]
        dsimp only [cBase]
        rw [← hm_eq]
        simp
      · simp [hp0, hq1]
      · simp [hp1, hq0]
      · simp only [hp1, hq1, and_self, ↓reduceIte, Nat.one_ne_zero,
          MvPolynomial.eval_monomial]
        have hm_eq : m - Finsupp.single p 1 - Finsupp.single q 1 + Finsupp.single w 1 =
            mBase m + Finsupp.single w 1 := by
          simp [mBase, hp1, hq1]
        rw [hm_eq, Finsupp.prod_add_index' (by simp) (by intro a b c; ring),
          Finsupp.prod_single_index (by simp), pow_one]
        dsimp [cBase]
        ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [heval_contract]
  refine @asano_scalar A B C D (fun u v hu hv ↦ ?_) (z w) (hz w)
  rw [← heval_uv]
  refine hP_nz _ (mem_openPolydisc.mpr fun a ↦ ?_)
  by_cases haq : a = q
  · subst haq; simpa
  · by_cases hap : a = p
    · subst hap; simpa [hpq]
    · simp [Function.update_of_ne haq, Function.update_of_ne hap, hz a]

private lemma support_contractVar_subset {α : Type*} (p q w : α)
    (_hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q) {P : MvPolynomial α ℂ}
    (hmult : IsMultilinear P) (hw0 : ∀ m ∈ P.support, m w = 0) :
    (IsMultilinear (contractVar p q w P)) ∧
      (∀ m ∈ (contractVar p q w P).support, m p = 0 ∧ m q = 0) ∧
      (∀ m ∈ (contractVar p q w P).support, m w ≤ 1) ∧
      (∀ a : α, a ≠ p → a ≠ q → a ≠ w →
        (∀ m ∈ P.support, m a = 0) → ∀ m ∈ (contractVar p q w P).support, m a = 0) := by
  classical
  have hmem : ∀ m' ∈ (contractVar p q w P).support,
      ∃ m ∈ P.support,
        (m p = 0 ∧ m q = 0 ∧ m' = m) ∨
        (m p = 1 ∧ m q = 1 ∧
          m' = m - Finsupp.single p 1 - Finsupp.single q 1 + Finsupp.single w 1) := by
    intro m' hm'
    rw [contractVar_def] at hm'
    have hsup := MvPolynomial.support_sum hm'
    rw [Finset.mem_biUnion] at hsup
    rcases hsup with ⟨m, hm, hm'⟩
    refine ⟨m, hm, ?_⟩
    rw [contractMonomial_def] at hm'
    split_ifs at hm' with h00 h11
    · left
      exact ⟨h00.1, h00.2, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')⟩
    · right
      exact ⟨h11.1, h11.2, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')⟩
    · simp at hm'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m' hm' a
    rcases hmem m' hm' with ⟨m, hm, ⟨_, _, hm_eq⟩ | ⟨hp1, hq1, hm_eq⟩⟩
    · rw [hm_eq]; exact hmult m hm a
    · rw [hm_eq]
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      have hma := hmult m hm a
      have hmw := hw0 m hm
      by_cases haw : a = w
      · subst haw
        simp [hmw]
      · rw [show (if w = a then (1 : ℕ) else 0) = 0 from
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm haw]
        split_ifs <;> omega
  · intro m' hm'
    rcases hmem m' hm' with ⟨m, hm, ⟨hp0, hq0, hm_eq⟩ | ⟨hp1, hq1, hm_eq⟩⟩
    · rw [hm_eq]; exact ⟨hp0, hq0⟩
    · rw [hm_eq]; simp [hp1, hq1, hwp, hwq]
  · intro m' hm'
    rcases hmem m' hm' with ⟨m, hm, ⟨_, _, hm_eq⟩ | ⟨_, _, hm_eq⟩⟩
    · rw [hm_eq]; exact (hw0 m hm).le.trans (Nat.zero_le 1)
    · rw [hm_eq]; simp [hw0 m hm]
  · intro a hap haq haw ha0 m' hm'
    rcases hmem m' hm' with ⟨m, hm, ⟨_, _, hm_eq⟩ | ⟨_, _, hm_eq⟩⟩
    · rw [hm_eq]; exact ha0 m hm
    · rw [hm_eq]; simp [hap.symm, haq.symm, haw.symm, ha0 m hm]

/-- Sequential Asano contraction over a list of triples `(p, q, w)`. -/
noncomputable def contractList {α : Type*}
    (L : List (α × α × α)) (P : MvPolynomial α ℂ) : MvPolynomial α ℂ :=
  L.foldl (fun Q t ↦ contractVar t.1 t.2.1 t.2.2 Q) P

/-- Definitional unfolding of `contractList`. -/
theorem contractList_def {α : Type*} (L : List (α × α × α))
    (P : MvPolynomial α ℂ) :
    contractList L P = L.foldl (fun Q t ↦ contractVar t.1 t.2.1 t.2.2 Q) P := by
  rw [contractList]

/-- Contraction along the empty list leaves `P` unchanged. -/
theorem contractList_nil {α : Type*} (P : MvPolynomial α ℂ) :
    contractList [] P = P := by
  rw [contractList_def, List.foldl_nil]

/-- Contraction along `t :: ts` contracts `(t.1, t.2.1, t.2.2)` first, then `ts`. -/
theorem contractList_cons {α : Type*} (t : α × α × α)
    (ts : List (α × α × α)) (P : MvPolynomial α ℂ) :
    contractList (t :: ts) P = contractList ts (contractVar t.1 t.2.1 t.2.2 P) := by
  rw [contractList_def, List.foldl_cons, ← contractList_def]

private lemma contractList_add {α : Type*} (L : List (α × α × α))
    (P Q : MvPolynomial α ℂ) :
    contractList L (P + Q) = contractList L P + contractList L Q := by
  induction L generalizing P Q with
  | nil => simp [contractList_nil]
  | cons t ts ih =>
    simp only [contractList_cons, contractVar_add, ih]

private lemma contractList_zero {α : Type*} (L : List (α × α × α)) :
    contractList L (0 : MvPolynomial α ℂ) = 0 := by
  induction L with
  | nil => simp [contractList_nil]
  | cons t ts ih => simp only [contractList_cons, contractVar_zero, ih]

/-- `contractList` distributes over finite sums. -/
theorem contractList_sum {α ι : Type*} (L : List (α × α × α))
    (s : Finset ι) (f : ι → MvPolynomial α ℂ) :
    contractList L (∑ i ∈ s, f i) = ∑ i ∈ s, contractList L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contractList_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, contractList_add, ih]

private lemma nodup_flatMap_cons {α : Type*} {t : α × α × α} {ts : List (α × α × α)}
    (h : ((t :: ts).flatMap fun x ↦ [x.1, x.2.1, x.2.2]).Nodup) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      (∀ x ∈ ts,
        t.1 ≠ x.1 ∧ t.1 ≠ x.2.1 ∧ t.1 ≠ x.2.2 ∧
        t.2.1 ≠ x.1 ∧ t.2.1 ≠ x.2.1 ∧ t.2.1 ≠ x.2.2 ∧
        t.2.2 ≠ x.1 ∧ t.2.2 ≠ x.2.1 ∧ t.2.2 ≠ x.2.2) ∧
      (ts.flatMap fun x ↦ [x.1, x.2.1, x.2.2]).Nodup := by
  rw [List.flatMap_cons, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append, List.nodup_cons, List.nodup_cons, List.nodup_cons] at h
  obtain ⟨h1, h2, h3, hts⟩ := h
  simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false,
    not_or, not_exists, not_and] at h1 h2 h3
  refine ⟨h1.1, h1.2.1, h2.1, fun x hx ↦ ?_, hts⟩
  have h1x := h1.2.2 x hx
  have h2x := h2.2 x hx
  have h3x := h3 x hx
  exact ⟨h1x.1, h1x.2.1, h1x.2.2, h2x.1, h2x.2.1, h2x.2.2, h3x.1, h3x.2.1, h3x.2.2⟩

/-- Mapping a `Nodup` list through three pairwise-disjoint injective coordinates produces a `Nodup`
flattened list of triples. -/
theorem nodup_flatMap_triple_map {ι α : Type*} {l : List ι} (hl : l.Nodup)
    (f₁ f₂ f₃ : ι → α)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (hf₃ : Function.Injective f₃)
    (h12 : ∀ a b, f₁ a ≠ f₂ b) (h13 : ∀ a b, f₁ a ≠ f₃ b) (h23 : ∀ a b, f₂ a ≠ f₃ b) :
    ((l.map fun i ↦ (f₁ i, f₂ i, f₃ i)).flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup := by
  induction l with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.mem_flatMap, List.mem_map, not_or]
    refine ⟨⟨h12 i i, h13 i i, ?_⟩, ⟨h23 i i, ?_⟩, ?_, ih hl.2⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, hm⟩
      simp only [List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact hl.1 (hf₁.eq_iff.mp h ▸ hj)
      · exact h12 i j h
      · exact h13 i j h
    · rintro ⟨_, ⟨j, hj, rfl⟩, hm⟩
      simp only [List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact (h12 j i).symm h
      · exact hl.1 (hf₂.eq_iff.mp h ▸ hj)
      · exact h23 i j h
    · rintro ⟨_, ⟨j, hj, rfl⟩, hm⟩
      simp only [List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact (h13 j i).symm h
      · exact (h23 j i).symm h
      · exact hl.1 (hf₃.eq_iff.mp h ▸ hj)

/-- Iterated Asano contraction preserves `IsZeroFreeOnPolydisc` when contraction variables are
pairwise distinct and target variables do not appear in the input polynomial. -/
theorem isZeroFreeOnPolydisc_contractList {α : Type*}
    (L : List (α × α × α)) (P : MvPolynomial α ℂ)
    (hnodup : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup)
    (hmult : IsMultilinear P)
    (hw0 : ∀ t ∈ L, ∀ m ∈ P.support, m t.2.2 = 0)
    (hnz : IsZeroFreeOnPolydisc P) :
    IsZeroFreeOnPolydisc (contractList L P) := by
  induction L generalizing P with
  | nil => simpa [contractList_nil] using hnz
  | cons t ts ih =>
    obtain ⟨ht12, ht1w, ht2w, hts_ne, hnodup_ts⟩ := nodup_flatMap_cons hnodup
    have hP_t : ∀ m ∈ P.support, m t.1 ≤ 1 ∧ m t.2.1 ≤ 1 ∧ m t.2.2 = 0 := fun m hm ↦
      ⟨hmult m hm t.1, hmult m hm t.2.1, hw0 t List.mem_cons_self m hm⟩
    have hsup := support_contractVar_subset t.1 t.2.1 t.2.2 ht12 (Ne.symm ht1w) (Ne.symm ht2w)
      hmult (hw0 t List.mem_cons_self)
    refine ih _ hnodup_ts hsup.1 (fun t' ht' ↦ ?_)
      (eval_contractVar_ne_zero ht12 hP_t hnz)
    have hne := hts_ne t' ht'
    exact hsup.2.2.2 t'.2.2 hne.2.2.1.symm hne.2.2.2.2.2.1.symm hne.2.2.2.2.2.2.2.2.symm
      (hw0 t' (List.mem_cons_of_mem t ht'))

/-- Action of `contractList` on monomial multi-indices. -/
noncomputable def contractDeg {α : Type*} (L : List (α × α × α)) (m : α →₀ ℕ) : α →₀ ℕ :=
  L.foldl
    (fun m' t ↦
      if m' t.1 = 1 then
        m' - Finsupp.single t.1 1 - Finsupp.single t.2.1 1 + Finsupp.single t.2.2 1
      else m')
    m

/-- Definitional unfolding of `contractDeg`. -/
theorem contractDeg_def {α : Type*} (L : List (α × α × α)) (m : α →₀ ℕ) :
    contractDeg L m =
      L.foldl
        (fun m' t ↦
          if m' t.1 = 1 then
            m' - Finsupp.single t.1 1 - Finsupp.single t.2.1 1 + Finsupp.single t.2.2 1
          else m')
        m := by
  rw [contractDeg]

/-- Base case of `contractDeg` on the empty list. -/
@[simp]
theorem contractDeg_nil {α : Type*} (m : α →₀ ℕ) :
    contractDeg ([] : List (α × α × α)) m = m := by
  rw [contractDeg_def, List.foldl_nil]

/-- Recursive step of `contractDeg`. -/
@[simp]
theorem contractDeg_cons {α : Type*} (p q w : α) (ts : List (α × α × α)) (m : α →₀ ℕ) :
    contractDeg ((p, q, w) :: ts) m =
      contractDeg ts
        (if m p = 1 then m - Finsupp.single p 1 - Finsupp.single q 1 + Finsupp.single w 1
          else m) := by
  rw [contractDeg_def, List.foldl_cons, ← contractDeg_def]

/-- Action of `contractList` on a multilinear monomial with distinct contraction variables. -/
theorem contractList_monomial_eq {α : Type*}
    (L : List (α × α × α)) (m : α →₀ ℕ) (c : ℂ)
    (hnodup : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup)
    (hm_le : ∀ a, m a ≤ 1)
    (hw0 : ∀ t ∈ L, m t.2.2 = 0) :
    contractList L (MvPolynomial.monomial m c) =
      if ∀ t ∈ L, m t.1 = m t.2.1 then MvPolynomial.monomial (contractDeg L m) c else 0 := by
  classical
  induction L generalizing m with
  | nil => simp [contractList_nil]
  | cons t ts ih =>
    obtain ⟨p, q, w⟩ := t
    obtain ⟨hpq, hpw, hqw, hts_ne, hnodup_ts⟩ := nodup_flatMap_cons hnodup
    rw [contractList_cons, contractVar_monomial]
    by_cases heq : m p = m q
    · have hp01 : m p = 0 ∨ m p = 1 := by have := hm_le p; omega
      rcases hp01 with hp0 | hp1
      · have hq0 : m q = 0 := heq.symm.trans hp0
        have hcm : contractMonomial p q w m c = MvPolynomial.monomial m c := by
          simp [contractMonomial_def, hp0, hq0]
        rw [hcm, ih m hnodup_ts hm_le (fun t' ht' ↦ hw0 t' (List.mem_cons_of_mem _ ht'))]
        have hcd : contractDeg ((p, q, w) :: ts) m = contractDeg ts m := by
          rw [contractDeg_cons, ite_eq_right_iff.mpr fun h ↦ absurd hp0 (by simp [h])]
        have hcond : (∀ t ∈ (p, q, w) :: ts, m t.1 = m t.2.1) ↔
            ∀ t ∈ ts, m t.1 = m t.2.1 := by
          simp [heq]
        rw [hcd]
        by_cases hts : ∀ t ∈ ts, m t.1 = m t.2.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h,
            ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hts) h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts,
            ite_eq_right_iff.mpr fun h ↦ absurd (hcond.mp h) hts]
      · have hq1 : m q = 1 := heq.symm.trans hp1
        let m' := m - Finsupp.single p 1 - Finsupp.single q 1 + Finsupp.single w 1
        have hcm : contractMonomial p q w m c = MvPolynomial.monomial m' c := by
          simp [contractMonomial_def, hp1, hq1, m']
        have hm'_le : ∀ a, m' a ≤ 1 := by
          intro a
          simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          have hmw := hw0 (p, q, w) List.mem_cons_self
          have hma := hm_le a
          by_cases haw : a = w
          · subst haw
            simp [hmw]
          · rw [show (if w = a then (1 : ℕ) else 0) = 0 from
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm haw]
            split_ifs <;> omega
        have hm'_eq : ∀ t' ∈ ts,
            m' t'.1 = m t'.1 ∧ m' t'.2.1 = m t'.2.1 ∧ m' t'.2.2 = m t'.2.2 := by
          intro t' ht'
          have h := hts_ne t' ht'
          simp [m', h.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm,
            h.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm,
            h.2.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.symm]
        rw [hcm, ih m' hnodup_ts hm'_le (fun t' ht' ↦ by
          rw [(hm'_eq t' ht').2.2]
          exact hw0 t' (List.mem_cons_of_mem _ ht'))]
        have hcond : (∀ t' ∈ ts, m' t'.1 = m' t'.2.1) ↔
            (∀ t' ∈ (p, q, w) :: ts, m t'.1 = m t'.2.1) := by
          simp only [List.mem_cons, forall_eq_or_imp, heq, true_and]
          refine forall₂_congr fun t' ht' ↦ ?_
          rw [(hm'_eq t' ht').1, (hm'_eq t' ht').2.1]
        by_cases hts_cond : ∀ t' ∈ (p, q, w) :: ts, m t'.1 = m t'.2.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hts_cond) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hts_cond h, contractDeg_cons,
            ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hts_cond),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hts_cond)]
    · have hp01 : m p = 0 ∨ m p = 1 := by have := hm_le p; omega
      have hq01 : m q = 0 ∨ m q = 1 := by have := hm_le q; omega
      have hcm : contractMonomial p q w m c = 0 := by
        rcases hp01 with hp0 | hp1 <;> rcases hq01 with hq0 | hq1
        · exact absurd (hp0.trans hq0.symm) heq
        · simp [contractMonomial_def, hp0, hq1]
        · simp [contractMonomial_def, hp1, hq0]
        · exact absurd (hp1.trans hq1.symm) heq
      rw [hcm, contractList_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (h (p, q, w) List.mem_cons_self) heq).symm

/-- Specification of `contractDeg`: contracted pairs are zeroed, target variables inherit the
common exponent, and all other variables keep their exponents. -/
theorem contractDeg_spec {α : Type*}
    (L : List (α × α × α)) (m : α →₀ ℕ)
    (hnodup : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup)
    (hm_le : ∀ a, m a ≤ 1)
    (hw0 : ∀ t ∈ L, m t.2.2 = 0)
    (heq : ∀ t ∈ L, m t.1 = m t.2.1) :
    (∀ t ∈ L, contractDeg L m t.1 = 0 ∧ contractDeg L m t.2.1 = 0 ∧
      contractDeg L m t.2.2 = m t.1) ∧
    (∀ a, a ∉ L.flatMap (fun t ↦ [t.1, t.2.1, t.2.2]) → contractDeg L m a = m a) := by
  classical
  induction L generalizing m with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨p, q, w⟩ := t
    obtain ⟨hpq, hpw, hqw, hts_ne, hnodup_ts⟩ := nodup_flatMap_cons hnodup
    have heq_pq : m p = m q := heq (p, q, w) List.mem_cons_self
    have heq_ts : ∀ t' ∈ ts, m t'.1 = m t'.2.1 := fun t' ht' ↦ heq t' (List.mem_cons_of_mem _ ht')
    let m' :=
      if m p = 1 then m - Finsupp.single p 1 - Finsupp.single q 1 + Finsupp.single w 1 else m
    have hm'_p : m' p = 0 := by
      dsimp [m']
      split_ifs with hp1
      · simp [hp1, Ne.symm hpw]
      · have := hm_le p; omega
    have hm'_q : m' q = 0 := by
      dsimp [m']
      split_ifs with hp1
      · have hq1 : m q = 1 := heq_pq.symm.trans hp1
        simp [hq1, Ne.symm hqw]
      · have := hm_le p; omega
    have hm'_w : m' w = m p := by
      dsimp [m']
      have hwz := hw0 (p, q, w) List.mem_cons_self
      split_ifs with hp1
      · simp [hwz, hp1]
      · have := hm_le p
        dsimp at hwz
        omega
    have hm'_other : ∀ a, a ≠ p → a ≠ q → a ≠ w → m' a = m a := by
      intro a hap haq haw
      dsimp [m']
      split_ifs <;> simp [hap.symm, haq.symm, haw.symm]
    have hm'_le : ∀ a, m' a ≤ 1 := by
      intro a
      by_cases hap : a = p
      · subst hap; omega
      · by_cases haq : a = q
        · subst haq; omega
        · by_cases haw : a = w
          · subst haw; rw [hm'_w]; exact hm_le p
          · rw [hm'_other a hap haq haw]; exact hm_le a
    have hm'_eq_ts : ∀ t' ∈ ts,
        m' t'.1 = m t'.1 ∧ m' t'.2.1 = m t'.2.1 ∧ m' t'.2.2 = m t'.2.2 := by
      intro t' ht'
      have h := hts_ne t' ht'
      exact ⟨hm'_other _ h.1.symm h.2.2.2.1.symm h.2.2.2.2.2.2.1.symm,
        hm'_other _ h.2.1.symm h.2.2.2.2.1.symm h.2.2.2.2.2.2.2.1.symm,
        hm'_other _ h.2.2.1.symm h.2.2.2.2.2.1.symm h.2.2.2.2.2.2.2.2.symm⟩
    have hih := ih m' hnodup_ts hm'_le
      (fun t' ht' ↦ (hm'_eq_ts t' ht').2.2.trans (hw0 t' (List.mem_cons_of_mem _ ht')))
      (fun t' ht' ↦ by rw [(hm'_eq_ts t' ht').1, (hm'_eq_ts t' ht').2.1]; exact heq_ts t' ht')
    have hp_not : p ∉ ts.flatMap (fun t ↦ [t.1, t.2.1, t.2.2]) := by
      intro h
      rw [List.mem_flatMap] at h
      rcases h with ⟨t', ht', hm⟩
      have h := hts_ne t' ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp at h
    have hq_not : q ∉ ts.flatMap (fun t ↦ [t.1, t.2.1, t.2.2]) := by
      intro h
      rw [List.mem_flatMap] at h
      rcases h with ⟨t', ht', hm⟩
      have h := hts_ne t' ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp at h
    have hw_not : w ∉ ts.flatMap (fun t ↦ [t.1, t.2.1, t.2.2]) := by
      intro h
      rw [List.mem_flatMap] at h
      rcases h with ⟨t', ht', hm⟩
      have h := hts_ne t' ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp at h
    simp only [contractDeg_cons]
    refine ⟨?_, ?_⟩
    · intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · rw [hih.2 p hp_not, hih.2 q hq_not, hih.2 w hw_not]
        exact ⟨hm'_p, hm'_q, hm'_w⟩
      · have hres := hih.1 t' ht'
        rw [(hm'_eq_ts t' ht').1] at hres
        exact hres
    · intro a ha
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.cons_append,
        List.nil_append, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or] at ha
      obtain ⟨hap, haq, haw, ha_ts⟩ := ha
      rw [hih.2 a ha_ts, hm'_other a hap haq haw]

end PolydiscAndAsano

section GeneratingPolynomial

/-- Variable assignment `(false, i) ↦ u i`, `(true, i) ↦ v i` for `genPoly`. -/
def pairVar {k : ℕ} (u v : Fin k → ℂ) : Bool × Fin k → ℂ :=
  fun p ↦ if p.1 then v p.2 else u p.2

/-- Definitional unfolding of `pairVar`. -/
theorem pairVar_def {k : ℕ} (u v : Fin k → ℂ) :
    pairVar u v = fun p ↦ if p.1 then v p.2 else u p.2 := by
  ext p
  rw [pairVar]

/-- Evaluation of `pairVar` at `(b, i)`. -/
@[simp]
theorem pairVar_apply {k : ℕ} (u v : Fin k → ℂ) (b : Bool) (i : Fin k) :
    pairVar u v (b, i) = if b then v i else u i := by
  rw [pairVar]

/-- `pairVar u v` lies in `openPolydisc` when `‖u i‖ < 1` and `‖v i‖ < 1` for all `i`. -/
theorem pairVar_mem_openPolydisc {k : ℕ} {u v : Fin k → ℂ}
    (hu : ∀ i, ‖u i‖ < 1) (hv : ∀ i, ‖v i‖ < 1) :
    pairVar u v ∈ openPolydisc (Bool × Fin k) := by
  intro ⟨b, i⟩
  cases b <;> simp [hu i, hv i]

/-- Multilinear monomial exponent for bra-ket basis indices `(x, z)` in `Bool × Fin k →₀ ℕ`. -/
noncomputable def basisMonomial {k : ℕ} (x z : Fin k → Bool) : (Bool × Fin k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p ↦ if (if p.1 then z p.2 else x p.2) then 1 else 0

/-- Definitional unfolding of `basisMonomial`. -/
theorem basisMonomial_def {k : ℕ} (x z : Fin k → Bool) :
    basisMonomial x z =
      Finsupp.equivFunOnFinite.symm fun p ↦ if (if p.1 then z p.2 else x p.2) then 1 else 0 := by
  rw [basisMonomial]

/-- Exponent of `(false, i)` in `basisMonomial x z`. -/
@[simp]
theorem basisMonomial_apply_false {k : ℕ} (x z : Fin k → Bool) (i : Fin k) :
    basisMonomial x z (false, i) = if x i then 1 else 0 := by
  rw [basisMonomial_def]
  simp

/-- Exponent of `(true, i)` in `basisMonomial x z`. -/
@[simp]
theorem basisMonomial_apply_true {k : ℕ} (x z : Fin k → Bool) (i : Fin k) :
    basisMonomial x z (true, i) = if z i then 1 else 0 := by
  rw [basisMonomial_def]
  simp

/-- Injectivity of `basisMonomial` in both bitstring arguments. -/
theorem basisMonomial_inj {k : ℕ} {x₁ z₁ x₂ z₂ : Fin k → Bool}
    (h : basisMonomial x₁ z₁ = basisMonomial x₂ z₂) : x₁ = x₂ ∧ z₁ = z₂ := by
  constructor
  · funext i
    have h0 := congrArg (fun f : (Bool × Fin k) →₀ ℕ ↦ f (false, i)) h
    rw [basisMonomial_apply_false, basisMonomial_apply_false] at h0
    cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
  · funext i
    have h1 := congrArg (fun f : (Bool × Fin k) →₀ ℕ ↦ f (true, i)) h
    rw [basisMonomial_apply_true, basisMonomial_apply_true] at h1
    cases hz1 : z₁ i <;> cases hz2 : z₂ i <;> simp_all

/-- Every exponent in `basisMonomial x z` is at most `1`. -/
theorem basisMonomial_le_one {k : ℕ} (x z : Fin k → Bool) (p : Bool × Fin k) :
    basisMonomial x z p ≤ 1 := by
  rcases p with ⟨_ | _, i⟩
  · rw [basisMonomial_apply_false]; split_ifs <;> norm_num
  · rw [basisMonomial_apply_true]; split_ifs <;> norm_num

/-- Finite set of all multilinear basis monomials for `QubitMat k`. -/
noncomputable def multilinearSupport (k : ℕ) : Finset ((Bool × Fin k) →₀ ℕ) :=
  Finset.univ.image fun p : (Fin k → Bool) × (Fin k → Bool) ↦ basisMonomial p.1 p.2

/-- Definitional unfolding of `multilinearSupport`. -/
theorem multilinearSupport_def (k : ℕ) :
    multilinearSupport k =
      Finset.univ.image fun p : (Fin k → Bool) × (Fin k → Bool) ↦ basisMonomial p.1 p.2 := by
  rw [multilinearSupport]

/-- Generating polynomial `∑_{x, z} T_{x, z} ∏_i u_i^{x_i} v_i^{z_i}` of a `k`-qubit matrix `T`.
-/
noncomputable def genPoly {k : ℕ} (T : QubitMat k) : MvPolynomial (Bool × Fin k) ℂ :=
  ∑ x : Fin k → Bool, ∑ z : Fin k → Bool, MvPolynomial.monomial (basisMonomial x z) (T x z)

/-- Definitional unfolding of `genPoly`. -/
theorem genPoly_def {k : ℕ} (T : QubitMat k) :
    genPoly T =
      ∑ x : Fin k → Bool, ∑ z : Fin k → Bool,
        MvPolynomial.monomial (basisMonomial x z) (T x z) := by
  rw [genPoly]

/-- Coefficient of `basisMonomial x z` in `genPoly T`. -/
@[simp]
theorem genPoly_coeff {k : ℕ} (T : QubitMat k) (x z : Fin k → Bool) :
    (genPoly T).coeff (basisMonomial x z) = T x z := by
  rw [genPoly_def, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single x]
  · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single z]
    · simp [MvPolynomial.coeff_monomial]
    · intro z' _ hz'
      rw [MvPolynomial.coeff_monomial]
      have hne : basisMonomial x z' ≠ basisMonomial x z :=
        fun h ↦ hz' (basisMonomial_inj h).2
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hz; exact absurd (Finset.mem_univ z) hz
  · intro x' _ hx'
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    have hne : basisMonomial x' z' ≠ basisMonomial x z :=
      fun h ↦ hx' (basisMonomial_inj h).1
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- `genPoly T = 0` iff `T = 0`. -/
theorem genPoly_eq_zero_iff {k : ℕ} (T : QubitMat k) : genPoly T = 0 ↔ T = 0 := by
  constructor
  · intro h
    ext x z
    have hc := congrArg (fun P : MvPolynomial (Bool × Fin k) ℂ ↦ P.coeff (basisMonomial x z)) h
    simpa [genPoly_coeff] using hc
  · intro h
    subst h
    simp [genPoly_def]

/-- Support of `genPoly T` lies inside `multilinearSupport k`. -/
theorem genPoly_support_subset {k : ℕ} (T : QubitMat k) :
    (genPoly T).support ⊆ multilinearSupport k := by
  intro m hm
  rw [genPoly_def] at hm
  have hx := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rcases hx with ⟨x, _, hm⟩
  have hz := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rcases hz with ⟨z, _, hm⟩
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst heq
  rw [multilinearSupport_def]
  exact Finset.mem_image.mpr ⟨(x, z), Finset.mem_univ _, rfl⟩

/-- Evaluation formula for `genPoly T`. -/
theorem eval_genPoly {k : ℕ} (T : QubitMat k) (y : Bool × Fin k → ℂ) :
    MvPolynomial.eval y (genPoly T) =
      ∑ x : Fin k → Bool, ∑ z : Fin k → Bool,
        T x z * (∏ i : Fin k, if x i then y (false, i) else 1) *
          (∏ i : Fin k, if z i then y (true, i) else 1) := by
  rw [genPoly_def, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (basisMonomial x z).prod (fun p e ↦ y p ^ e) =
      (∏ i : Fin k, if x i then y (false, i) else 1) *
        (∏ i : Fin k, if z i then y (true, i) else 1) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp),
      Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [basisMonomial_apply_false]
      cases x i <;> simp
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [basisMonomial_apply_true]
      cases z i <;> simp
  rw [hprod, mul_assoc]

/-- Evaluation formula for `genPoly T` on paired `(u, v)` variables. -/
theorem eval_genPoly_pair {k : ℕ} (T : QubitMat k) (u v : Fin k → ℂ) :
    MvPolynomial.eval (pairVar u v) (genPoly T) =
      ∑ x : Fin k → Bool, ∑ z : Fin k → Bool,
        T x z * (∏ i : Fin k, if x i then u i else 1) *
          (∏ i : Fin k, if z i then v i else 1) := by
  rw [eval_genPoly]
  simp only [pairVar_apply, Bool.false_eq_true, ↓reduceIte]

/-- Conjugate transpose preserves `IsZeroFreeOnPolydisc (genPoly ·)`. -/
theorem isZeroFreeOnPolydisc_genPoly_conjTranspose {k : ℕ} {T : QubitMat k}
    (hT : IsZeroFreeOnPolydisc (genPoly T)) :
    IsZeroFreeOnPolydisc (genPoly Tᴴ) := by
  intro y hy
  have hy' : (fun p : Bool × Fin k ↦ star (y (!p.1, p.2))) ∈ openPolydisc (Bool × Fin k) := by
    intro ⟨b, i⟩
    simp [hy (!b, i)]
  have hne := hT _ hy'
  have heq : MvPolynomial.eval y (genPoly Tᴴ) =
      star (MvPolynomial.eval (fun p : Bool × Fin k ↦ star (y (!p.1, p.2))) (genPoly T)) := by
    rw [eval_genPoly, eval_genPoly, Finset.sum_comm]
    simp only [star_sum, star_mul', Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Bool.not_false, Bool.not_true]
    have hs1 : star (∏ i : Fin k, if z i then star (y (true, i)) else (1 : ℂ)) =
        ∏ i : Fin k, if z i then y (true, i) else 1 := by
      rw [star_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases z i <;> simp
    have hs2 : star (∏ i : Fin k, if x i then star (y (false, i)) else (1 : ℂ)) =
        ∏ i : Fin k, if x i then y (false, i) else 1 := by
      rw [star_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp
    rw [hs1, hs2]
    ring
  rw [heq]
  exact star_ne_zero.mpr hne

private lemma prod_one_add_eq_sum_fin_bool {k : ℕ} (f : Fin k → ℂ) :
    (∏ i : Fin k, (1 + f i)) = ∑ x : Fin k → Bool, ∏ i : Fin k, if x i then f i else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, ih, Finset.mul_sum]
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun x ↦ (x 0, Fin.tail x)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ by
          ext i
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp [Fin.tail]
        right_inv := fun ⟨b, x⟩ ↦ by
          ext <;> simp [Fin.tail] }
    symm
    rw [Fintype.sum_equiv e _ (fun p ↦ (if p.1 then f 0 else 1) *
        ∏ j : Fin k, if p.2 j then f j.succ else 1) (fun x ↦ by
      rw [Fin.prod_univ_succ]
      rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    simp_rw [add_mul, one_mul]
    rw [Finset.sum_add_distrib, add_comm]

/-- The identity matrix has a zero-free generating polynomial on the open unit polydisc. -/
theorem isZeroFreeOnPolydisc_genPoly_one (k : ℕ) :
    IsZeroFreeOnPolydisc (genPoly (1 : QubitMat k)) := by
  intro y hy
  rw [eval_genPoly]
  have heq : (∑ x : Fin k → Bool, ∑ z : Fin k → Bool,
      (1 : QubitMat k) x z * (∏ i : Fin k, if x i then y (false, i) else 1) *
        (∏ i : Fin k, if z i then y (true, i) else 1)) =
      ∏ i : Fin k, (1 + y (false, i) * y (true, i)) := by
    rw [prod_one_add_eq_sum_fin_bool]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp only [Matrix.one_apply_eq, one_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp
    · intro z _ hzx
      simp [Matrix.one_apply_ne (Ne.symm hzx)]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [heq, Finset.prod_ne_zero_iff]
  intro i _ h0
  have hnorm : ‖y (false, i) * y (true, i)‖ < 1 :=
    calc
      ‖y (false, i) * y (true, i)‖ = ‖y (false, i)‖ * ‖y (true, i)‖ := norm_mul _ _
      _ ≤ 1 * ‖y (true, i)‖ := mul_le_mul_of_nonneg_right (hy (false, i)).le (norm_nonneg _)
      _ < 1 := by simpa using hy (true, i)
  have hneg : y (false, i) * y (true, i) = -1 := eq_neg_of_add_eq_zero_right h0
  rw [hneg, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private def mulIdxMap₁ (k : ℕ) (p : Bool × Fin k) : Fin 5 × Fin k :=
  if p.1 then (1, p.2) else (0, p.2)

private def mulIdxMap₂ (k : ℕ) (p : Bool × Fin k) : Fin 5 × Fin k :=
  if p.1 then (3, p.2) else (2, p.2)

private lemma mulIdxMap₁_injective (k : ℕ) : Function.Injective (mulIdxMap₁ k) := by
  intro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  cases b₁ <;> cases b₂ <;>
    simp only [mulIdxMap₁, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
  · exact Prod.ext rfl h.2
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact Prod.ext rfl h.2

private lemma mulIdxMap₂_injective (k : ℕ) : Function.Injective (mulIdxMap₂ k) := by
  intro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  cases b₁ <;> cases b₂ <;>
    simp only [mulIdxMap₂, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
  · exact Prod.ext rfl h.2
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact Prod.ext rfl h.2

private noncomputable def mulJointMonomial {k : ℕ} (x y y' z : Fin k → Bool) :
    (Fin 5 × Fin k) →₀ ℕ :=
  Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) +
    Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z)

private lemma mulJointMonomial_apply_zero {k : ℕ} (x y y' z : Fin k → Bool) (i : Fin k) :
    mulJointMonomial x y y' z (0, i) = if x i then 1 else 0 := by
  have h1 : Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) (0, i) =
      if x i then 1 else 0 := by
    change Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) (mulIdxMap₁ k (false, i)) = _
    rw [Finsupp.mapDomain_apply_of_injective (mulIdxMap₁_injective k), basisMonomial_apply_false]
  have h2 : Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z) (0, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨_ | _, j⟩, h⟩ <;> simp [mulIdxMap₂] at h)
  rw [mulJointMonomial, Finsupp.add_apply, h1, h2, add_zero]

private lemma mulJointMonomial_apply_one {k : ℕ} (x y y' z : Fin k → Bool) (i : Fin k) :
    mulJointMonomial x y y' z (1, i) = if y i then 1 else 0 := by
  have h1 : Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) (1, i) =
      if y i then 1 else 0 := by
    change Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) (mulIdxMap₁ k (true, i)) = _
    rw [Finsupp.mapDomain_apply_of_injective (mulIdxMap₁_injective k), basisMonomial_apply_true]
  have h2 : Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z) (1, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨_ | _, j⟩, h⟩ <;> simp [mulIdxMap₂] at h)
  rw [mulJointMonomial, Finsupp.add_apply, h1, h2, add_zero]

private lemma mulJointMonomial_apply_two {k : ℕ} (x y y' z : Fin k → Bool) (i : Fin k) :
    mulJointMonomial x y y' z (2, i) = if y' i then 1 else 0 := by
  have h1 : Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) (2, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨_ | _, j⟩, h⟩ <;> simp [mulIdxMap₁] at h)
  have h2 : Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z) (2, i) =
      if y' i then 1 else 0 := by
    change Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z) (mulIdxMap₂ k (false, i)) = _
    rw [Finsupp.mapDomain_apply_of_injective (mulIdxMap₂_injective k), basisMonomial_apply_false]
  rw [mulJointMonomial, Finsupp.add_apply, h1, h2, zero_add]

private lemma mulJointMonomial_apply_three {k : ℕ} (x y y' z : Fin k → Bool) (i : Fin k) :
    mulJointMonomial x y y' z (3, i) = if z i then 1 else 0 := by
  have h1 : Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) (3, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨_ | _, j⟩, h⟩ <;> simp [mulIdxMap₁] at h)
  have h2 : Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z) (3, i) =
      if z i then 1 else 0 := by
    change Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z) (mulIdxMap₂ k (true, i)) = _
    rw [Finsupp.mapDomain_apply_of_injective (mulIdxMap₂_injective k), basisMonomial_apply_true]
  rw [mulJointMonomial, Finsupp.add_apply, h1, h2, zero_add]

private lemma mulJointMonomial_apply_four {k : ℕ} (x y y' z : Fin k → Bool) (i : Fin k) :
    mulJointMonomial x y y' z (4, i) = 0 := by
  have h1 : Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y) (4, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨_ | _, j⟩, h⟩ <;> simp [mulIdxMap₁] at h)
  have h2 : Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z) (4, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨_ | _, j⟩, h⟩ <;> simp [mulIdxMap₂] at h)
  rw [mulJointMonomial, Finsupp.add_apply, h1, h2, add_zero]

private lemma mulJointMonomial_le_one {k : ℕ} (x y y' z : Fin k → Bool)
    (a : Fin 5 × Fin k) : mulJointMonomial x y y' z a ≤ 1 := by
  rcases a with ⟨r, i⟩
  fin_cases r
  · change mulJointMonomial x y y' z (0, i) ≤ 1
    rw [mulJointMonomial_apply_zero]; split_ifs <;> norm_num
  · change mulJointMonomial x y y' z (1, i) ≤ 1
    rw [mulJointMonomial_apply_one]; split_ifs <;> norm_num
  · change mulJointMonomial x y y' z (2, i) ≤ 1
    rw [mulJointMonomial_apply_two]; split_ifs <;> norm_num
  · change mulJointMonomial x y y' z (3, i) ≤ 1
    rw [mulJointMonomial_apply_three]; split_ifs <;> norm_num
  · change mulJointMonomial x y y' z (4, i) ≤ 1
    rw [mulJointMonomial_apply_four]; norm_num

private lemma mulJointMonomial_eval_monomial {k : ℕ}
    (L : List ((Fin 5 × Fin k) × (Fin 5 × Fin k) × (Fin 5 × Fin k)))
    (hL_def : L = (List.finRange k).map fun i ↦
      (((1 : Fin 5), i), ((2 : Fin 5), i), ((4 : Fin 5), i)))
    (hL_nodup : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup)
    (x y z : Fin k → Bool) (r : ℝ) (uv : Bool × Fin k → ℂ)
    (w : Fin 5 × Fin k → ℂ)
    (hw0 : ∀ i, w (0, i) = uv (false, i))
    (hw3 : ∀ i, w (3, i) = uv (true, i))
    (hw4 : ∀ i, w (4, i) = (r : ℂ))
    (c : ℂ) :
    MvPolynomial.eval w (MvPolynomial.monomial (contractDeg L (mulJointMonomial x y y z)) c) =
      c * (∏ i : Fin k, if y i then (r : ℂ) else 1) *
        (∏ i : Fin k, if x i then uv (false, i) else 1) *
        (∏ i : Fin k, if z i then uv (true, i) else 1) := by
  have hdeg := contractDeg_spec L (mulJointMonomial x y y z) hL_nodup
    (mulJointMonomial_le_one x y y z)
    (fun t ht ↦ by
      rw [hL_def] at ht
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      exact mulJointMonomial_apply_four x y y z i)
    (fun t ht ↦ by
      rw [hL_def] at ht
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      dsimp
      rw [mulJointMonomial_apply_one, mulJointMonomial_apply_two])
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp),
    Fintype.prod_prod_type, Fin.prod_univ_five]
  have hf_not (s : Fin 5) (hs1 : s ≠ 1) (hs2 : s ≠ 2) (hs4 : s ≠ 4) (i : Fin k) :
      (s, i) ∉ L.flatMap fun t ↦ [t.1, t.2.1, t.2.2] := by
    rw [hL_def]
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    rintro ⟨_, ⟨j, _, rfl⟩, h | h | h⟩
    · exact hs1 (Prod.ext_iff.mp h).1
    · exact hs2 (Prod.ext_iff.mp h).1
    · exact hs4 (Prod.ext_iff.mp h).1
  have h0 : (∏ i : Fin k, w (0, i) ^ contractDeg L (mulJointMonomial x y y z) (0, i)) =
      ∏ i : Fin k, if x i then uv (false, i) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hdeg.2 (0, i) (hf_not 0 (by decide) (by decide) (by decide) i),
      mulJointMonomial_apply_zero, hw0]
    cases x i <;> simp
  have h1 : (∏ i : Fin k, w (1, i) ^ contractDeg L (mulJointMonomial x y y z) (1, i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := (hdeg.1 (((1 : Fin 5), i), ((2 : Fin 5), i), ((4 : Fin 5), i))
      (hL_def ▸ List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).1
    rw [hi, pow_zero]
  have h2 : (∏ i : Fin k, w (2, i) ^ contractDeg L (mulJointMonomial x y y z) (2, i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi := (hdeg.1 (((1 : Fin 5), i), ((2 : Fin 5), i), ((4 : Fin 5), i))
      (hL_def ▸ List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).2.1
    rw [hi, pow_zero]
  have h3 : (∏ i : Fin k, w (3, i) ^ contractDeg L (mulJointMonomial x y y z) (3, i)) =
      ∏ i : Fin k, if z i then uv (true, i) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hdeg.2 (3, i) (hf_not 3 (by decide) (by decide) (by decide) i),
      mulJointMonomial_apply_three, hw3]
    cases z i <;> simp
  have h4 : (∏ i : Fin k, w (4, i) ^ contractDeg L (mulJointMonomial x y y z) (4, i)) =
      ∏ i : Fin k, if y i then (r : ℂ) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := (hdeg.1 (((1 : Fin 5), i), ((2 : Fin 5), i), ((4 : Fin 5), i))
      (hL_def ▸ List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)).2.2
    dsimp at hi
    rw [hi, mulJointMonomial_apply_one, hw4]
    cases y i <;> simp
  rw [h0, h1, h2, h3, h4]
  ring

/-- Matrix multiplication of invertible matrices preserves `IsZeroFreeOnPolydisc (genPoly ·)`. -/
theorem isZeroFreeOnPolydisc_genPoly_mul {k : ℕ} {T₁ T₂ : QubitMat k}
    (hu₁ : IsUnit T₁) (hu₂ : IsUnit T₂)
    (h₁ : IsZeroFreeOnPolydisc (genPoly T₁))
    (h₂ : IsZeroFreeOnPolydisc (genPoly T₂)) :
    IsZeroFreeOnPolydisc (genPoly (T₁ * T₂)) := by
  let P₁ : MvPolynomial (Fin 5 × Fin k) ℂ := MvPolynomial.rename (mulIdxMap₁ k) (genPoly T₁)
  let P₂ : MvPolynomial (Fin 5 × Fin k) ℂ := MvPolynomial.rename (mulIdxMap₂ k) (genPoly T₂)
  have hP12_sum : P₁ * P₂ =
      ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, ∑ y' : Fin k → Bool, ∑ z : Fin k → Bool,
        MvPolynomial.monomial (mulJointMonomial x y y' z) (T₁ x y * T₂ y' z) := by
    have hP1 : P₁ = ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
        MvPolynomial.monomial
          (Finsupp.mapDomain (mulIdxMap₁ k) (basisMonomial x y)) (T₁ x y) := by
      simp only [P₁, genPoly_def, map_sum, MvPolynomial.rename_monomial]
    have hP2 : P₂ = ∑ y' : Fin k → Bool, ∑ z : Fin k → Bool,
        MvPolynomial.monomial
          (Finsupp.mapDomain (mulIdxMap₂ k) (basisMonomial y' z)) (T₂ y' z) := by
      simp only [P₂, genPoly_def, map_sum, MvPolynomial.rename_monomial]
    rw [hP1, hP2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, mulJointMonomial]
  have hP12_mult : IsMultilinear (P₁ * P₂) := by
    intro m hm a
    rw [hP12_sum] at hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨x, _, hm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨y, _, hm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨y', _, hm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨z, _, hm⟩
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst heq
    exact mulJointMonomial_le_one x y y' z a
  have hP12_nz : IsZeroFreeOnPolydisc (P₁ * P₂) := by
    intro w hw
    rw [map_mul]
    refine mul_ne_zero ?_ ?_
    · rw [MvPolynomial.eval_rename]
      exact h₁ _ (mem_openPolydisc.mpr fun p ↦ hw (mulIdxMap₁ k p))
    · rw [MvPolynomial.eval_rename]
      exact h₂ _ (mem_openPolydisc.mpr fun p ↦ hw (mulIdxMap₂ k p))
  let L : List ((Fin 5 × Fin k) × (Fin 5 × Fin k) × (Fin 5 × Fin k)) :=
    (List.finRange k).map fun i ↦ (((1 : Fin 5), i), ((2 : Fin 5), i), ((4 : Fin 5), i))
  have hL_nodup : (L.flatMap fun t ↦ [t.1, t.2.1, t.2.2]).Nodup :=
    nodup_flatMap_triple_map (List.nodup_finRange k)
      (fun i ↦ ((1 : Fin 5), i)) (fun i ↦ ((2 : Fin 5), i)) (fun i ↦ ((4 : Fin 5), i))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
      (by simp) (by simp) (by simp)
  have hL_w0 : ∀ t ∈ L, ∀ m ∈ (P₁ * P₂).support, m t.2.2 = 0 := by
    intro t ht m hm
    rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
    rw [hP12_sum] at hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨x, _, hm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨y, _, hm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨y', _, hm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨z, _, hm⟩
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst heq
    exact mulJointMonomial_apply_four x y y' z i
  let Q := contractList L (P₁ * P₂)
  have hQ_nz : IsZeroFreeOnPolydisc Q :=
    isZeroFreeOnPolydisc_contractList L (P₁ * P₂) hL_nodup hP12_mult hL_w0 hP12_nz
  let Qr (r : ℝ) : MvPolynomial (Bool × Fin k) ℂ :=
    ∑ x : Fin k → Bool, ∑ z : Fin k → Bool,
      MvPolynomial.monomial (basisMonomial x z)
        (∑ y : Fin k → Bool, T₁ x y * T₂ y z * ∏ i : Fin k, if y i then (r : ℂ) else 1)
  have hQ_eq : Q = ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, ∑ y' : Fin k → Bool,
      ∑ z : Fin k → Bool,
        if y = y' then
          MvPolynomial.monomial (contractDeg L (mulJointMonomial x y y' z)) (T₁ x y * T₂ y' z)
        else 0 := by
    dsimp [Q]
    rw [hP12_sum, contractList_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [contractList_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [contractList_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [contractList_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [contractList_monomial_eq L (mulJointMonomial x y y' z) (T₁ x y * T₂ y' z) hL_nodup
      (mulJointMonomial_le_one x y y' z)
      (fun t ht ↦ by
        rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
        exact mulJointMonomial_apply_four x y y' z i)]
    have hcond : (∀ t ∈ L, mulJointMonomial x y y' z t.1 = mulJointMonomial x y y' z t.2.1) ↔
        y = y' := by
      constructor
      · intro h
        funext i
        have hi := h (((1 : Fin 5), i), ((2 : Fin 5), i), ((4 : Fin 5), i))
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        dsimp at hi
        rw [mulJointMonomial_apply_one, mulJointMonomial_apply_two] at hi
        cases hy1 : y i <;> cases hy2 : y' i <;> simp [hy1, hy2] at hi ⊢
      · rintro rfl t ht
        rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
        dsimp
        rw [mulJointMonomial_apply_one, mulJointMonomial_apply_two]
    by_cases hyy' : y = y'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hyy') h,
        ite_eq_left_iff.mpr fun h ↦ absurd hyy' h]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hyy'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hyy')]
  have hQr_nz : ∀ r : ℝ, 0 < r → r < 1 → IsZeroFreeOnPolydisc (Qr r) := by
    intro r hr0 hr1 uv huv
    let w : Fin 5 × Fin k → ℂ := fun ⟨s, i⟩ ↦ match s with
      | 0 => uv (false, i)
      | 1 => 0
      | 2 => 0
      | 3 => uv (true, i)
      | 4 => (r : ℂ)
    have hw : w ∈ openPolydisc (Fin 5 × Fin k) := by
      intro ⟨s, i⟩
      fin_cases s
      · exact huv (false, i)
      · simp [w]
      · simp [w]
      · exact huv (true, i)
      · simpa [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
    have hQr_ev : MvPolynomial.eval uv (Qr r) =
        ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, ∑ z : Fin k → Bool,
          T₁ x y * T₂ y z * (∏ i : Fin k, if y i then (r : ℂ) else 1) *
            (∏ i : Fin k, if x i then uv (false, i) else 1) *
            (∏ i : Fin k, if z i then uv (true, i) else 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [MvPolynomial.eval_monomial]
      have hprod : (basisMonomial x z).prod (fun p e ↦ uv p ^ e) =
          (∏ i : Fin k, if x i then uv (false, i) else 1) *
            (∏ i : Fin k, if z i then uv (true, i) else 1) := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp),
          Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [basisMonomial_apply_false]; cases x i <;> simp
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [basisMonomial_apply_true]; cases z i <;> simp
      rw [hprod, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hQw_ev : MvPolynomial.eval w Q =
        ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, ∑ z : Fin k → Bool,
          MvPolynomial.eval w (MvPolynomial.monomial (contractDeg L (mulJointMonomial x y y z))
            (T₁ x y * T₂ y z)) := by
      rw [hQ_eq, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_sum, Finset.sum_eq_single y]
      · simp only [↓reduceIte, map_sum]
      · intro y' _ hy'
        simp only [hy'.symm, ↓reduceIte, Finset.sum_const_zero, map_zero]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    have heq : MvPolynomial.eval uv (Qr r) = MvPolynomial.eval w Q := by
      rw [hQr_ev, hQw_ev]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun z _ ↦ ?_
      exact (mulJointMonomial_eval_monomial L rfl hL_nodup x y z r uv w
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (T₁ x y * T₂ y z)).symm
    rw [heq]
    exact hQ_nz w hw
  let rSeq : ℕ → ℝ := fun N ↦ 1 - 1 / ((N : ℝ) + 2)
  have hrSeq_pos : ∀ N : ℕ, 0 < rSeq N := fun N ↦ by
    dsimp [rSeq]
    have h : (1 : ℝ) / ((N : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hrSeq_lt : ∀ N : ℕ, rSeq N < 1 := fun N ↦ by
    dsimp [rSeq]
    have h : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    linarith
  have hrSeq_tendsto : Filter.Tendsto rSeq Filter.atTop (𝓝 (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun N ↦ by dsimp; push_cast; ring
    simpa [rSeq] using tendsto_const_nhds.sub h0
  have hQr_sup : ∀ N : ℕ, (Qr (rSeq N)).support ⊆ multilinearSupport k := by
    intro N m hm
    dsimp [Qr] at hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨x, _, hm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨z, _, hm⟩
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst heq
    rw [multilinearSupport_def]
    exact Finset.mem_image.mpr ⟨(x, z), Finset.mem_univ _, rfl⟩
  have hQr_coeff : ∀ m ∈ multilinearSupport k,
      Filter.Tendsto (fun N ↦ (Qr (rSeq N)).coeff m) Filter.atTop
        (𝓝 ((genPoly (T₁ * T₂)).coeff m)) := by
    intro m hm
    rw [multilinearSupport_def] at hm
    rcases Finset.mem_image.mp hm with ⟨⟨x, z⟩, _, rfl⟩
    have hc_N : ∀ N : ℕ, (Qr (rSeq N)).coeff (basisMonomial x z) =
        ∑ y : Fin k → Bool, T₁ x y * T₂ y z * ∏ i : Fin k, if y i then (rSeq N : ℂ) else 1 := by
      intro N
      dsimp [Qr]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single x]
      · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single z]
        · simp [MvPolynomial.coeff_monomial]
        · intro z' _ hz'
          rw [MvPolynomial.coeff_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (basisMonomial_inj h).2 hz'
        · intro hz; exact absurd (Finset.mem_univ z) hz
      · intro x' _ hx'
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun z' _ ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (basisMonomial_inj h).1 hx'
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hc_N]
    rw [genPoly_coeff, Matrix.mul_apply]
    have htend_sum : ∀ s : Finset (Fin k → Bool),
        Filter.Tendsto
          (fun N : ℕ ↦
            ∑ y ∈ s, T₁ x y * T₂ y z * ∏ i : Fin k, if y i then (rSeq N : ℂ) else 1)
          Filter.atTop (𝓝 (∑ y ∈ s, T₁ x y * T₂ y z)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert y s hy ih =>
        simp_rw [Finset.sum_insert hy]
        have htend_prod : ∀ u : Finset (Fin k),
            Filter.Tendsto
              (fun N : ℕ ↦ ∏ i ∈ u, if y i then (rSeq N : ℂ) else 1)
              Filter.atTop (𝓝 1) := by
          intro u
          induction u using Finset.induction_on with
          | empty => simp
          | @insert i u hi ihu =>
            simp_rw [Finset.prod_insert hi]
            have hi_t : Filter.Tendsto
                (fun N : ℕ ↦ if y i then (rSeq N : ℂ) else 1) Filter.atTop (𝓝 1) := by
              cases y i
              · simp
              · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hrSeq_tendsto).congr
                  fun _ ↦ rfl
            simpa using hi_t.mul ihu
        have hterm : Filter.Tendsto
            (fun N : ℕ ↦ T₁ x y * T₂ y z * ∏ i : Fin k, if y i then (rSeq N : ℂ) else 1)
            Filter.atTop (𝓝 (T₁ x y * T₂ y z)) := by
          simpa using tendsto_const_nhds.mul (htend_prod Finset.univ)
        exact hterm.add ih
    exact htend_sum Finset.univ
  have hT_ne : genPoly (T₁ * T₂) ≠ 0 := by
    intro h0
    rw [genPoly_eq_zero_iff] at h0
    have hu : IsUnit (T₁ * T₂) := hu₁.mul hu₂
    have h10 : (1 : QubitMat k) = 0 := by
      rcases hu with ⟨u, hu_eq⟩
      have h1 : (1 : QubitMat k) = (u : QubitMat k) * (u⁻¹ : (QubitMat k)ˣ) := by simp
      rw [h1, hu_eq, h0, zero_mul]
    have h10_entry := congrFun (congrFun h10 (fun _ ↦ false)) (fun _ ↦ false)
    simp at h10_entry
  have hev := MvPolynomial.eq_zero_or_forall_eval_ne_zero_of_support_subset
    (isOpen_openPolydisc (Bool × Fin k)) (isPreconnected_openPolydisc (Bool × Fin k))
    (Filter.Eventually.of_forall hQr_sup) (genPoly_support_subset (T₁ * T₂)) hQr_coeff
    (Filter.Eventually.of_forall fun N ↦ hQr_nz (rSeq N) (hrSeq_pos N) (hrSeq_lt N)).frequently
  exact hev.resolve_left hT_ne

end GeneratingPolynomial

end Papers.arxiv_2607_10765
