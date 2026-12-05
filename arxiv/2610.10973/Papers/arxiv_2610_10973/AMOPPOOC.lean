module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstantWeight
public import Papers.arxiv_2610_10973.GroupDivisiblePackings

import Mathlib.Tactic.Positivity

/-!
# AMOPP and Multidimensional Autocorrelation-Zero Optical Orthogonal Codes

Formalizes second-coordinate optical orthogonal codes (`IsSecondCoordOOC`,
`IsSecondCoordOOCSupport`), optical orthogonal codes with at most one pulse per wavelength
(`IsAMOPPOOC`, `IsAMOPPOOCSupport`), their exact autocorrelation-zero equivalence, the extremal
cardinalities `amoppMaxCard` and `zmodAmoppMaxCard`, the exact packing identity
`amoppMaxCard I T w lam * T = gdPackingNum I T w (lam + 1)`, uniform asymptotic optimality for
two-dimensional and multidimensional AMOPP / autocorrelation-zero OOCs, and concrete witnesses on
`ZMod 3 × ZMod 3`.

All definitions, binary-support equivalences, autocorrelation-zero characterizations, exact
packing identities, non-floor Johnson upper bounds, and concrete `ZMod 3 × ZMod 3` witnesses are
proved under standard Lean axioms; the uniform asymptotic lower bounds (`amoppMaxCard_ge_uniform`,
`amoppMaxCard_asymptotic_uniform`, `zmodAmoppMaxCard_asymptotic_uniform`,
`multidimAmoppMaxCard_asymptotic_uniform`) inherit Kahn's asymptotic chromatic index pillar
through `gdPackingNum_ge_uniform`.

## Main declarations

- `Papers.arxiv_2610_10973.IsSecondCoordOOC`,
  `Papers.arxiv_2610_10973.IsSecondCoordOOCSupport`,
  `Papers.arxiv_2610_10973.isSecondCoordOOC_iff_isSecondCoordOOCSupport`.
- `Papers.arxiv_2610_10973.IsAMOPPOOC`, `Papers.arxiv_2610_10973.IsAMOPPOOCSupport`,
  `Papers.arxiv_2610_10973.isAMOPPOOC_iff_isAMOPPOOCSupport`,
  `Papers.arxiv_2610_10973.isAMOPPOOC_image_binarySupportEquiv_symm_iff`,
  `Papers.arxiv_2610_10973.isAMOPPOOC_iff_isSecondCoordOOC_and_autocorr_zero`,
  `Papers.arxiv_2610_10973.isAMOPPOOCSupport_iff_isSecondCoordOOCSupport_and_autocorr_zero`.
- `Papers.arxiv_2610_10973.amoppMaxCard`, `Papers.arxiv_2610_10973.zmodAmoppMaxCard`,
  `Papers.arxiv_2610_10973.exists_isAMOPPOOCSupport_card_eq`,
  `Papers.arxiv_2610_10973.exists_isAMOPPOOC_card_eq`,
  `Papers.arxiv_2610_10973.IsAMOPPOOCSupport.card_le_amoppMaxCard`,
  `Papers.arxiv_2610_10973.IsAMOPPOOC.card_le_amoppMaxCard`.
- `Papers.arxiv_2610_10973.amoppMaxCard_mul_eq_gdPackingNum`,
  `Papers.arxiv_2610_10973.zmodAmoppMaxCard_mul_eq_gdPackingNum`,
  `Papers.arxiv_2610_10973.amoppMaxCard_le_choose_mul_pow_div`,
  `Papers.arxiv_2610_10973.zmodAmoppMaxCard_le_choose_mul_pow_div`,
  `Papers.arxiv_2610_10973.amoppMaxCard_ge_uniform`,
  `Papers.arxiv_2610_10973.amoppMaxCard_asymptotic_uniform`,
  `Papers.arxiv_2610_10973.zmodAmoppMaxCard_asymptotic_uniform`,
  `Papers.arxiv_2610_10973.multidimAmoppMaxCard_le`,
  `Papers.arxiv_2610_10973.multidimAmoppMaxCard_asymptotic_uniform`.
- `Papers.arxiv_2610_10973.amoppMaxCard_zmod3_three_three_one`,
  `Papers.arxiv_2610_10973.not_isAMOPPOOC_two_pulses_zmod3`,
  `Papers.arxiv_2610_10973.not_isAMOPPOOC_cross_corr_zmod3`.

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Section 5.3 (`sec:gd`):
  AMOPP OOCs, autocorrelation-zero characterization, Corollary 20 (`cor:amopp`), and its
  multidimensional autocorrelation-zero specialization.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction Coding TauCeti
open scoped Finset Pointwise Multiplicative

/-! ### 1. Second-Coordinate and AMOPP Optical Orthogonal Codes -/

section OOCDefs

/-- Binary-word definition of a *(second-coordinate) `(I × ZMod T, w, lam)` OOC*. -/
def IsSecondCoordOOC {I : Type*} [Fintype I] (T w lam : ℕ) [NeZero T]
    (C : Finset ((I × ZMod T) → ZMod 2)) : Prop :=
  (∀ x ∈ C, hammingNorm x = w) ∧
    (∀ x ∈ C, ∀ a : ZMod T, a ≠ 0 → ∑ p : I × ZMod T, (x p).val * (x (p.1, p.2 + a)).val ≤ lam) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod T,
      ∑ p : I × ZMod T, (x p).val * (y (p.1, p.2 + a)).val ≤ lam)

/-- Definitional unfolding of `IsSecondCoordOOC`. -/
lemma isSecondCoordOOC_def {I : Type*} [Fintype I] (T w lam : ℕ) [NeZero T]
    (C : Finset ((I × ZMod T) → ZMod 2)) : IsSecondCoordOOC T w lam C =
      ((∀ x ∈ C, hammingNorm x = w) ∧ (∀ x ∈ C, ∀ a : ZMod T, a ≠ 0 →
        ∑ p : I × ZMod T, (x p).val * (x (p.1, p.2 + a)).val ≤ lam) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod T,
          ∑ p : I × ZMod T, (x p).val * (y (p.1, p.2 + a)).val ≤ lam)) := by rfl

@[simp, grind =] lemma isSecondCoordOOC_iff {I : Type*} [Fintype I] {T w lam : ℕ} [NeZero T]
    {C : Finset ((I × ZMod T) → ZMod 2)} : IsSecondCoordOOC T w lam C ↔
      (∀ x ∈ C, hammingNorm x = w) ∧ (∀ x ∈ C, ∀ a : ZMod T, a ≠ 0 →
        ∑ p : I × ZMod T, (x p).val * (x (p.1, p.2 + a)).val ≤ lam) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod T,
          ∑ p : I × ZMod T, (x p).val * (y (p.1, p.2 + a)).val ≤ lam) := by rfl

/-- Support-family formulation of a *(second-coordinate) `(I × ZMod T, w, lam)` OOC*. -/
def IsSecondCoordOOCSupport {I : Type*} (T w lam : ℕ) (C : Finset (Finset (I × ZMod T))) : Prop :=
  (∀ c ∈ C, #c = w) ∧
    (∀ c ∈ C, ∀ a : ZMod T, a ≠ 0 →
      (by classical exact #(c ∩ (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c)) ≤ lam) ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ a : ZMod T,
      (by classical exact #(c ∩ (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c')) ≤ lam)

/-- Definitional unfolding of `IsSecondCoordOOCSupport`. -/
lemma isSecondCoordOOCSupport_def {I : Type*} (T w lam : ℕ) (C : Finset (Finset (I × ZMod T))) :
    IsSecondCoordOOCSupport T w lam C ↔ (∀ c ∈ C, #c = w) ∧
      (∀ c ∈ C, ∀ a : ZMod T, a ≠ 0 → (by classical exact
        #(c ∩ (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c)) ≤ lam) ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ a : ZMod T, (by classical exact
        #(c ∩ (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c')) ≤ lam) := by rfl

@[simp, grind =] lemma isSecondCoordOOCSupport_iff {I : Type*} [DecidableEq I] {T w lam : ℕ}
    {C : Finset (Finset (I × ZMod T))} : IsSecondCoordOOCSupport T w lam C ↔ (∀ c ∈ C, #c = w) ∧
      (∀ c ∈ C, ∀ a : ZMod T, a ≠ 0 →
        #(c ∩ (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c) ≤ lam) ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ a : ZMod T,
        #(c ∩ (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c') ≤ lam) := by
  rw [isSecondCoordOOCSupport_def]; congr!

private lemma sum_val_mul_shift_eq_card_inter {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    [NeZero T] (x y : (I × ZMod T) → ZMod 2) (a : ZMod T) :
    ∑ p : I × ZMod T, (x p).val * (y (p.1, p.2 + a)).val =
      #(binarySupportEquiv (I × ZMod T) x ∩
        (secondCoordShiftHom I T (Multiplicative.ofAdd (-a))) •
          binarySupportEquiv (I × ZMod T) y) := by
  have himg : (Finset.univ : Finset (I × ZMod T)).filter
      (fun p ↦ x p ≠ 0 ∧ y (p.1, p.2 + a) ≠ 0) =
      binarySupportEquiv (I × ZMod T) x ∩
        (secondCoordShiftHom I T (Multiplicative.ofAdd (-a))) •
          binarySupportEquiv (I × ZMod T) y := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_inter, mem_binarySupportEquiv,
      mem_smul_finset]
    refine ⟨fun ⟨hxp, hyp⟩ ↦
        ⟨hxp, (p.1, p.2 + a), hyp,
          (secondCoordShiftHom_apply I T (-a) (p.1, p.2 + a)).trans
            (Prod.ext rfl (by dsimp only; abel))⟩,
      fun ⟨hxp, q, hqy, hqp⟩ ↦ ?_⟩
    have hqp' : (q.1, (-a) + q.2) = p := (secondCoordShiftHom_apply I T (-a) q).symm.trans hqp
    have hsnd : -a + q.2 = p.2 := congrArg Prod.snd hqp'
    have hq2 : q.2 = p.2 + a := calc q.2 = (-a + q.2) + a := by abel
      _ = p.2 + a := by rw [hsnd]
    exact ⟨hxp, by rwa [show (p.1, p.2 + a) = q from Prod.ext (congrArg Prod.fst hqp').symm
      hq2.symm]⟩
  rw [← himg, Finset.card_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hz : ∀ u v : ZMod 2, u.val * v.val = if u ≠ 0 ∧ v ≠ 0 then 1 else 0 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> decide
  exact hz (x p) (y (p.1, p.2 + a))

/-- Equivalence between `IsSecondCoordOOC` and `IsSecondCoordOOCSupport`. -/
theorem isSecondCoordOOC_iff_isSecondCoordOOCSupport {I : Type*} [Fintype I] [DecidableEq I]
    {T w lam : ℕ} [NeZero T] {C : Finset ((I × ZMod T) → ZMod 2)} :
    IsSecondCoordOOC T w lam C ↔
      IsSecondCoordOOCSupport T w lam (C.image (binarySupportEquiv (I × ZMod T))) := by
  rw [isSecondCoordOOC_iff, isSecondCoordOOCSupport_iff]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    card_binarySupportEquiv]
  exact and_congr_right fun _ ↦ and_congr
    ⟨fun h x hx a ha ↦ (by
        simpa [sum_val_mul_shift_eq_card_inter] using h x hx (-a) (neg_ne_zero.mpr ha)),
      fun h x hx a ha ↦ (sum_val_mul_shift_eq_card_inter x x a).symm ▸
        h x hx (-a) (neg_ne_zero.mpr ha)⟩
    ⟨fun h x hx y hy hne a ↦ (by
        simpa [sum_val_mul_shift_eq_card_inter] using
          h x hx y hy (fun e ↦ hne (congrArg _ e)) (-a)),
      fun h x hx y hy hxy a ↦ (sum_val_mul_shift_eq_card_inter x y a).symm ▸
        h x hx y hy ((binarySupportEquiv (I × ZMod T)).injective.ne hxy) (-a)⟩

/-- Binary-word definition of an *AMOPP `(I × ZMod T, w, lam)` OOC* (at most one pulse per
wavelength `i : I`). -/
def IsAMOPPOOC {I : Type*} [Fintype I] (T w lam : ℕ) [NeZero T]
    (C : Finset ((I × ZMod T) → ZMod 2)) : Prop :=
  IsSecondCoordOOC T w lam C ∧
    ∀ x ∈ C, ∀ i : I, ∀ j₁ j₂ : ZMod T, x (i, j₁) ≠ 0 → x (i, j₂) ≠ 0 → j₁ = j₂

/-- Definitional unfolding of `IsAMOPPOOC`. -/
lemma isAMOPPOOC_def {I : Type*} [Fintype I] (T w lam : ℕ) [NeZero T]
    (C : Finset ((I × ZMod T) → ZMod 2)) : IsAMOPPOOC T w lam C =
      (IsSecondCoordOOC T w lam C ∧
        ∀ x ∈ C, ∀ i : I, ∀ j₁ j₂ : ZMod T, x (i, j₁) ≠ 0 → x (i, j₂) ≠ 0 → j₁ = j₂) := by rfl

@[simp, grind =] lemma isAMOPPOOC_iff {I : Type*} [Fintype I] {T w lam : ℕ} [NeZero T]
    {C : Finset ((I × ZMod T) → ZMod 2)} : IsAMOPPOOC T w lam C ↔
      IsSecondCoordOOC T w lam C ∧
        ∀ x ∈ C, ∀ i : I, ∀ j₁ j₂ : ZMod T, x (i, j₁) ≠ 0 → x (i, j₂) ≠ 0 → j₁ = j₂ := by rfl

/-- Support-family formulation of an AMOPP `(I × ZMod T, w, lam)` OOC. -/
def IsAMOPPOOCSupport {I : Type*} (T w lam : ℕ) (C : Finset (Finset (I × ZMod T))) : Prop :=
  IsSecondCoordOOCSupport T w lam C ∧ ∀ c ∈ C, IsTransversal c

/-- Definitional unfolding of `IsAMOPPOOCSupport`. -/
lemma isAMOPPOOCSupport_def {I : Type*} (T w lam : ℕ) (C : Finset (Finset (I × ZMod T))) :
    IsAMOPPOOCSupport T w lam C =
      (IsSecondCoordOOCSupport T w lam C ∧ ∀ c ∈ C, IsTransversal c) := by rfl

@[simp, grind =] lemma isAMOPPOOCSupport_iff {I : Type*} {T w lam : ℕ}
    {C : Finset (Finset (I × ZMod T))} : IsAMOPPOOCSupport T w lam C ↔
      IsSecondCoordOOCSupport T w lam C ∧ ∀ c ∈ C, IsTransversal c := by rfl

private lemma isTransversal_binarySupport_iff {I : Type*} [Fintype I] [DecidableEq I] {T : ℕ}
    [NeZero T] (x : (I × ZMod T) → ZMod 2) :
    IsTransversal (binarySupportEquiv (I × ZMod T) x) ↔
      ∀ i : I, ∀ j₁ j₂ : ZMod T, x (i, j₁) ≠ 0 → x (i, j₂) ≠ 0 → j₁ = j₂ := by
  rw [isTransversal_iff]
  refine ⟨fun h i j₁ j₂ hj₁ hj₂ ↦ h (mem_binarySupportEquiv.mpr hj₁)
      (mem_binarySupportEquiv.mpr hj₂) rfl, fun h ⟨i₁, j₁⟩ hp ⟨i₂, j₂⟩ hq hfst ↦ ?_⟩
  dsimp only at hfst; subst hfst
  exact h i₁ j₁ j₂ (mem_binarySupportEquiv.mp hp) (mem_binarySupportEquiv.mp hq)

theorem isAMOPPOOC_iff_isAMOPPOOCSupport {I : Type*} [Fintype I] [DecidableEq I] {T w lam : ℕ}
    [NeZero T] {C : Finset ((I × ZMod T) → ZMod 2)} : IsAMOPPOOC T w lam C ↔
      IsAMOPPOOCSupport T w lam (C.image (binarySupportEquiv (I × ZMod T))) := by
  rw [isAMOPPOOC_iff, isAMOPPOOCSupport_iff, isSecondCoordOOC_iff_isSecondCoordOOCSupport]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    isTransversal_binarySupport_iff]

theorem isAMOPPOOC_image_binarySupportEquiv_symm_iff {I : Type*} [Fintype I] [DecidableEq I]
    {T w lam : ℕ} [NeZero T] {C : Finset (Finset (I × ZMod T))} :
    IsAMOPPOOC T w lam (C.image (binarySupportEquiv (I × ZMod T)).symm) ↔
      IsAMOPPOOCSupport T w lam C := by
  have himg : (C.image (binarySupportEquiv (I × ZMod T)).symm).image
      (binarySupportEquiv (I × ZMod T)) = C := by ext S; simp
  rw [isAMOPPOOC_iff_isAMOPPOOCSupport, himg]

/-- Autocorrelation-zero equivalence (binary-word form): AMOPP `(I × ZMod T, w, lam)` OOCs
coincide with second-coordinate `(I × ZMod T, w, lam)` OOCs having autocorrelation zero. -/
theorem isAMOPPOOC_iff_isSecondCoordOOC_and_autocorr_zero {I : Type*} [Fintype I] {T w lam : ℕ}
    [NeZero T] {C : Finset ((I × ZMod T) → ZMod 2)} :
    IsAMOPPOOC T w lam C ↔
      IsSecondCoordOOC T w lam C ∧ ∀ x ∈ C, ∀ a : ZMod T, a ≠ 0 →
        ∑ p : I × ZMod T, (x p).val * (x (p.1, p.2 + a)).val = 0 := by
  classical
  rw [isAMOPPOOC_iff]; refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [← isTransversal_binarySupport_iff, isTransversal_iff_forall_ne_zero_disjoint_smul]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · rw [sum_val_mul_shift_eq_card_inter,
      disjoint_iff_inter_eq_empty.mp (h (-a) (neg_ne_zero.mpr ha)), card_empty]
  · have hsum := h (-a) (neg_ne_zero.mpr ha); rw [sum_val_mul_shift_eq_card_inter, neg_neg] at hsum
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hsum)

/-- Autocorrelation-zero equivalence (support-family form): AMOPP support families coincide
with second-coordinate `(I × ZMod T, w, lam)` OOC support families having autocorrelation zero. -/
theorem isAMOPPOOCSupport_iff_isSecondCoordOOCSupport_and_autocorr_zero {I : Type*}
    [DecidableEq I] {T w lam : ℕ} {C : Finset (Finset (I × ZMod T))} :
    IsAMOPPOOCSupport T w lam C ↔
      IsSecondCoordOOCSupport T w lam C ∧ ∀ c ∈ C, ∀ a : ZMod T, a ≠ 0 →
        #(c ∩ (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c) = 0 := by
  rw [isAMOPPOOCSupport_iff]; refine and_congr_right fun _ ↦ forall₂_congr fun c _ ↦ ?_
  rw [isTransversal_iff_forall_ne_zero_disjoint_smul]
  exact forall₂_congr fun a _ ↦
    ⟨fun h ↦ by rw [disjoint_iff_inter_eq_empty.mp h, card_empty],
      fun h ↦ disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)⟩

end OOCDefs

/-! ### 2. Extremal AMOPP OOC Cardinalities -/

section AMOPPMaxCard

/-- Maximum cardinality $\Phi^*(I \times \mathbb{Z}_T, w, \lambda)$ of an AMOPP
`(I × ZMod T, w, lam)` OOC (`0` when `T = 0`). -/
noncomputable def amoppMaxCard (I : Type*) [Fintype I] [DecidableEq I] (T w lam : ℕ) : ℕ :=
  if hT : T = 0 then 0 else
    let _ : NeZero T := ⟨hT⟩
    (@Finset.filter (Finset (Finset (I × ZMod T))) (fun C ↦ IsAMOPPOOCSupport T w lam C)
      (Classical.decPred _) (transversalPowerset I (ZMod T) w).powerset).sup Finset.card

@[simp] lemma amoppMaxCard_zero (I : Type*) [Fintype I] [DecidableEq I] (w lam : ℕ) :
    amoppMaxCard I 0 w lam = 0 := by rfl

lemma amoppMaxCard_def (I : Type*) [Fintype I] [DecidableEq I] (T w lam : ℕ) [NeZero T] :
    amoppMaxCard I T w lam =
      (@Finset.filter (Finset (Finset (I × ZMod T))) (fun C ↦ IsAMOPPOOCSupport T w lam C)
        (Classical.decPred _) (transversalPowerset I (ZMod T) w).powerset).sup Finset.card := by
  rw [amoppMaxCard, dite_eq_right_of_eq_false (eq_false (NeZero.ne T))]

private lemma isAMOPPOOCSupport_empty {I : Type*} (T w lam : ℕ) :
    IsAMOPPOOCSupport T w lam (∅ : Finset (Finset (I × ZMod T))) := by
  classical
  exact isAMOPPOOCSupport_iff.mpr ⟨isSecondCoordOOCSupport_iff.mpr
    ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h),
      fun _ h ↦ False.elim (notMem_empty _ h)⟩, fun _ h ↦ False.elim (notMem_empty _ h)⟩

theorem exists_isAMOPPOOCSupport_card_eq (I : Type*) [Fintype I] [DecidableEq I] (T w lam : ℕ)
    [NeZero T] : ∃ C : Finset (Finset (I × ZMod T)),
      IsAMOPPOOCSupport T w lam C ∧ #C = amoppMaxCard I T w lam := by
  let S := @Finset.filter (Finset (Finset (I × ZMod T))) (fun C ↦ IsAMOPPOOCSupport T w lam C)
    (Classical.decPred _) (transversalPowerset I (ZMod T) w).powerset
  obtain ⟨C, hC, hsup⟩ := exists_mem_eq_sup S ⟨∅, (@mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨mem_powerset.mpr (empty_subset _), isAMOPPOOCSupport_empty T w lam⟩⟩ card
  rw [@mem_filter _ _ (Classical.decPred _)] at hC
  exact ⟨C, hC.2, hsup.symm.trans (amoppMaxCard_def I T w lam).symm⟩

theorem exists_isAMOPPOOC_card_eq (I : Type*) [Fintype I] [DecidableEq I] (T w lam : ℕ)
    [NeZero T] : ∃ C : Finset ((I × ZMod T) → ZMod 2),
      IsAMOPPOOC T w lam C ∧ #C = amoppMaxCard I T w lam := by
  obtain ⟨C₀, hC₀, hcard⟩ := exists_isAMOPPOOCSupport_card_eq I T w lam
  exact ⟨C₀.image (binarySupportEquiv (I × ZMod T)).symm,
    isAMOPPOOC_image_binarySupportEquiv_symm_iff.mpr hC₀,
    (card_image_of_injective _ (binarySupportEquiv (I × ZMod T)).symm.injective).trans hcard⟩

theorem IsAMOPPOOCSupport.card_le_amoppMaxCard {I : Type*} [Fintype I] [DecidableEq I]
    {T w lam : ℕ} [NeZero T] {C : Finset (Finset (I × ZMod T))}
    (hC : IsAMOPPOOCSupport T w lam C) : #C ≤ amoppMaxCard I T w lam := by
  rw [amoppMaxCard_def]
  have hC' := isAMOPPOOCSupport_iff.mp hC
  have hS' := (isSecondCoordOOCSupport_iff (I := I)).mp hC'.1
  exact le_sup ((@mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨mem_powerset.mpr fun c hc ↦ mem_transversalPowerset_iff.mpr ⟨hS'.1 c hc, hC'.2 c hc⟩, hC⟩)

theorem IsAMOPPOOC.card_le_amoppMaxCard {I : Type*} [Fintype I] [DecidableEq I]
    {T w lam : ℕ} [NeZero T] {C : Finset ((I × ZMod T) → ZMod 2)}
    (hC : IsAMOPPOOC T w lam C) : #C ≤ amoppMaxCard I T w lam := by
  have hS := (isAMOPPOOC_iff_isAMOPPOOCSupport.mp hC).card_le_amoppMaxCard
  rwa [card_image_of_injective _ (binarySupportEquiv (I × ZMod T)).injective] at hS

/-- Maximum size $\Phi^*(\Lambda \times T, w, \lambda)$ of a `ZMod Λ × ZMod T` AMOPP OOC
(`0` when `Λ = 0` or `T = 0`). -/
noncomputable def zmodAmoppMaxCard (Λ T w lam : ℕ) : ℕ :=
  if hΛ : Λ = 0 then 0 else let _ : NeZero Λ := ⟨hΛ⟩; amoppMaxCard (ZMod Λ) T w lam

@[simp] lemma zmodAmoppMaxCard_zero_left (T w lam : ℕ) : zmodAmoppMaxCard 0 T w lam = 0 := by rfl

@[simp] lemma zmodAmoppMaxCard_zero_right (Λ w lam : ℕ) : zmodAmoppMaxCard Λ 0 w lam = 0 := by
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · rfl
  · let _ : NeZero Λ := ⟨hΛ⟩
    rw [zmodAmoppMaxCard, dite_eq_right_of_eq_false (eq_false hΛ)]; exact amoppMaxCard_zero _ _ _

lemma zmodAmoppMaxCard_def (Λ T w lam : ℕ) [NeZero Λ] :
    zmodAmoppMaxCard Λ T w lam = amoppMaxCard (ZMod Λ) T w lam := by
  rw [zmodAmoppMaxCard, dite_eq_right_of_eq_false (eq_false (NeZero.ne Λ))]

end AMOPPMaxCard

/-! ### 3. Exact Packing Identity and Uniform Asymptotic Optimality -/

section AMOPPAsymptotics

private lemma secondCoordShiftHom_eq_mulEquiv_val {I : Type*} [DecidableEq I] [Nonempty I] {T : ℕ}
    (a : ZMod T) (c : Finset (I × ZMod T)) :
    (secondCoordShiftHom I T (Multiplicative.ofAdd a)) • c =
      (secondCoordShiftGroupMulEquiv I T (Multiplicative.ofAdd a)) • c := by
  ext p
  simp only [mem_smul_finset, secondCoordShiftGroupMulEquiv_smul]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  change secondCoordShiftHom I T (Multiplicative.ofAdd a) q = p ↔ _
  rw [secondCoordShiftHom_apply]

/-- Exact packing identity for AMOPP OOCs: for `[Nonempty I]`, `[NeZero T]`, `1 ≤ w`, and
`lam < w`, `amoppMaxCard I T w lam * T = gdPackingNum I T w (lam + 1)`. -/
theorem amoppMaxCard_mul_eq_gdPackingNum (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (T w lam : ℕ) [NeZero T] (hw : 1 ≤ w) (hlw : lam < w) :
    amoppMaxCard I T w lam * T = gdPackingNum I T w (lam + 1) := by
  classical
  let G := secondCoordShiftGroup I T; let _ : Fintype G := Fintype.ofFinite G
  have hGcard : Fintype.card G = T := by
    rw [← Nat.card_eq_fintype_card, natCard_secondCoordShiftGroup]
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hCcard⟩ := exists_isAMOPPOOCSupport_card_eq I T w lam
    have hC' := isAMOPPOOCSupport_iff.mp hC
    have hC_ooc := (isSecondCoordOOCSupport_iff (I := I)).mp hC'.1
    let B : Finset (Finset (I × ZMod T)) := (C ×ˢ (univ : Finset G)).image (fun p ↦ p.2 • p.1)
    have hdisj : ∀ (c₁ c₂ : Finset (I × ZMod T)), c₁ ∈ C → c₂ ∈ C → ∀ g₁ g₂ : G,
        (c₁, g₁) ≠ (c₂, g₂) → #(g₁ • c₁ ∩ g₂ • c₂) ≤ lam := fun c₁ c₂ hc₁ hc₂ g₁ g₂ hne ↦ by
      rw [show g₁ • c₁ ∩ g₂ • c₂ = g₁ • (c₁ ∩ (g₁⁻¹ * g₂) • c₂) by
        rw [smul_finset_inter, ← mul_smul, mul_inv_cancel_left], card_smul_finset]
      let e := secondCoordShiftGroupMulEquiv I T
      obtain ⟨a, ha⟩ : ∃ a : ZMod T, g₁⁻¹ * g₂ = e (Multiplicative.ofAdd a) := by
        obtain ⟨x, hx⟩ := e.surjective (g₁⁻¹ * g₂); exact ⟨x.toAdd, by simpa using hx.symm⟩
      rcases eq_or_ne c₁ c₂ with rfl | hcne
      · rw [disjoint_iff_inter_eq_empty.mp ((hC'.2 c₁ hc₁).disjoint_smul_of_ne_one
          fun h1 ↦ hne (Prod.ext rfl (inv_mul_eq_one.mp h1))), card_empty]; exact Nat.zero_le lam
      · rw [ha]; dsimp only [e]; rw [← secondCoordShiftHom_eq_mulEquiv_val]
        exact hC_ooc.2.2 c₁ hc₁ c₂ hc₂ hcne a
    have hinj : Set.InjOn (fun p : Finset (I × ZMod T) × G ↦ p.2 • p.1)
        (↑(C ×ˢ (univ : Finset G))) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rw [mem_coe, mem_product] at hp₁ hp₂; by_contra hne
      have hle := hdisj p₁.1 p₂.1 hp₁.1 hp₂.1 p₁.2 p₂.2 hne
      dsimp only at heq; rw [heq, inter_self, card_smul_finset, hC_ooc.1 p₂.1 hp₂.1] at hle; omega
    have hBgd : IsGroupDivisibleTPacking I (ZMod T) w (lam + 1) B := by
      rw [isGroupDivisibleTPacking_iff_pairwise_inter_card_lt]
      refine ⟨fun β hβ ↦ ?_, fun β₁ h₁ β₂ h₂ hne ↦ ?_⟩
      · rcases mem_image.mp hβ with ⟨⟨c, g⟩, hcg, rfl⟩
        exact ⟨by rw [card_smul_finset, hC_ooc.1 c (mem_product.mp hcg).1],
          (hC'.2 c (mem_product.mp hcg).1).smul g⟩
      · rcases mem_image.mp h₁ with ⟨⟨c₁, g₁⟩, hcg₁, rfl⟩
        rcases mem_image.mp h₂ with ⟨⟨c₂, g₂⟩, hcg₂, rfl⟩
        exact Nat.lt_succ_of_le (hdisj c₁ c₂ (mem_product.mp hcg₁).1
          (mem_product.mp hcg₂).1 g₁ g₂ fun h ↦ hne (by rw [h]))
    have hBinv : B.IsInvariant G := fun h β hβ ↦ by
      rcases mem_image.mp hβ with ⟨⟨c, g⟩, hcg, rfl⟩
      exact mem_image.mpr ⟨(c, h * g), mem_product.mpr ⟨(mem_product.mp hcg).1, mem_univ _⟩,
        by dsimp only; rw [mul_smul]⟩
    exact (by rw [card_image_of_injOn hinj, card_product, card_univ, hCcard, hGcard] :
      #B = amoppMaxCard I T w lam * T) ▸ hBgd.card_le_gdPackingNum hBinv
  · obtain ⟨B, hB, hinv, hBcard⟩ :=
      exists_isGroupDivisibleTPacking_isInvariant_card_eq I T w (lam + 1)
    have hBfree := hB.isFreeInvariantTPacking hinv hw
    let Q := MulAction.orbitRel.Quotient G hBfree.isInvariant.subMulAction
    have : Finite Q := Quotient.finite _; let _ : Fintype Q := Fintype.ofFinite Q
    let rep : Q → Finset (I × ZMod T) := fun q ↦ (Quotient.out q).1
    have hrep_inj : Function.Injective rep := fun q₁ q₂ h ↦
      (Quotient.out_eq' q₁).symm.trans ((congrArg Quotient.mk'' (Subtype.ext h)).trans
        (Quotient.out_eq' q₂))
    let C : Finset (Finset (I × ZMod T)) := (univ : Finset Q).image rep
    have hCcard : #C = Nat.card Q := by
      rw [card_image_of_injective _ hrep_inj, card_univ, Nat.card_eq_fintype_card]
    have hCamopp : IsAMOPPOOCSupport T w lam C := by
      rw [isAMOPPOOCSupport_iff, isSecondCoordOOCSupport_iff]
      refine ⟨⟨fun c hc ↦ ?_, fun c hc a ha ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne a ↦ ?_⟩, fun c hc ↦ ?_⟩
      · rcases mem_image.mp hc with ⟨q, -, rfl⟩; exact hB.card_block (Quotient.out q).2
      · rcases mem_image.mp hc with ⟨q, -, rfl⟩
        rw [secondCoordShiftHom_eq_mulEquiv_val, disjoint_iff_inter_eq_empty.mp
          ((hB.isTransversal (Quotient.out q).2).disjoint_smul_of_ne_one
            (g := secondCoordShiftGroupMulEquiv I T (Multiplicative.ofAdd a)) fun h1 ↦
              ha (Multiplicative.ofAdd.injective
                ((secondCoordShiftGroupMulEquiv I T).injective (h1.trans (map_one _).symm)))),
          card_empty]
        exact Nat.zero_le lam
      · rcases mem_image.mp hc₁ with ⟨q₁, -, rfl⟩; rcases mem_image.mp hc₂ with ⟨q₂, -, rfl⟩
        let g := secondCoordShiftGroupMulEquiv I T (Multiplicative.ofAdd a)
        have hblk_ne : rep q₁ ≠ g • rep q₂ := fun heq ↦ hne (congrArg rep
          ((Quotient.out_eq' q₁).symm.trans ((Quotient.sound (⟨g, Subtype.ext
            (show g • (Quotient.out q₂).1 = (Quotient.out q₁).1 from heq.symm)⟩ :
            MulAction.orbitRel G hBfree.isInvariant.subMulAction
              (Quotient.out q₁) (Quotient.out q₂))).trans (Quotient.out_eq' q₂))))
        rw [secondCoordShiftHom_eq_mulEquiv_val]
        exact Nat.lt_succ_iff.mp (hB.card_inter_lt_of_ne (Quotient.out q₁).2
          (hinv.smul_mem g (Quotient.out q₂).2) hblk_ne)
      · rcases mem_image.mp hc with ⟨q, -, rfl⟩; exact hB.isTransversal (Quotient.out q).2
    rw [← hBcard, hBfree.card_eq_mul_card_orbits, natCard_secondCoordShiftGroup, ← hCcard, mul_comm]
    exact Nat.mul_le_mul_right T hCamopp.card_le_amoppMaxCard

/-- `ZMod Λ` specialization of the exact AMOPP packing identity. -/
theorem zmodAmoppMaxCard_mul_eq_gdPackingNum (Λ T w lam : ℕ) [NeZero Λ] [NeZero T]
    (hw : 1 ≤ w) (hlw : lam < w) :
    zmodAmoppMaxCard Λ T w lam * T = gdPackingNum (ZMod Λ) T w (lam + 1) := by
  rw [zmodAmoppMaxCard_def]; exact amoppMaxCard_mul_eq_gdPackingNum (ZMod Λ) T w lam hw hlw

/-- Non-floor Johnson upper bound for AMOPP OOCs when `lam < w`. -/
theorem amoppMaxCard_le_choose_mul_pow_div (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)
    {w lam : ℕ} (hlw : lam < w) :
    (amoppMaxCard I T w lam : ℝ) ≤
      ((Fintype.card I).choose (lam + 1) : ℝ) * (T : ℝ) ^ lam / (w.choose (lam + 1) : ℝ) := by
  rcases eq_or_ne T 0 with rfl | hT
  · rw [amoppMaxCard_zero, Nat.cast_zero]; positivity
  · let _ : NeZero T := ⟨hT⟩
    rcases isEmpty_or_nonempty I with hI | hI
    · have hemp : transversalPowerset I (ZMod T) w = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS ↦
        by have hS' := mem_transversalPowerset_iff.mp hS
           have hle := card_le_card_of_isTransversal hS'.2
           rw [hS'.1, Fintype.card_eq_zero] at hle; omega
      rw [show amoppMaxCard I T w lam = 0 by
        rw [amoppMaxCard_def, hemp, powerset_empty]; simp, Nat.cast_zero]; positivity
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      have hgd := gdPackingNum_le_choose_mul_pow_div I T (k := w) (t := lam + 1) (by omega)
      rw [← amoppMaxCard_mul_eq_gdPackingNum I T w lam (by omega) hlw, Nat.cast_mul, pow_succ,
        ← le_div_iff₀ hTpos] at hgd
      refine hgd.trans_eq ?_; field_simp [hTpos.ne']

/-- `ZMod Λ` specialization of the non-floor Johnson upper bound for AMOPP OOCs. -/
theorem zmodAmoppMaxCard_le_choose_mul_pow_div (Λ T : ℕ) [NeZero Λ] {w lam : ℕ} (hlw : lam < w) :
    (zmodAmoppMaxCard Λ T w lam : ℝ) ≤
      (Λ.choose (lam + 1) : ℝ) * (T : ℝ) ^ lam / (w.choose (lam + 1) : ℝ) := by
  rw [zmodAmoppMaxCard_def]
  simpa [ZMod.card] using amoppMaxCard_le_choose_mul_pow_div (ZMod Λ) T hlw

/-- Uniform asymptotic lower bound for AMOPP OOCs. -/
theorem amoppMaxCard_ge_uniform.{u} (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {I : Type u} [Fintype I] [DecidableEq I] {T : ℕ} [NeZero T],
      w ≤ Fintype.card I → N₀ ≤ Fintype.card I * T →
      (1 - ε) * (((Fintype.card I).choose (lam + 1) : ℝ) * (T : ℝ) ^ lam /
        (w.choose (lam + 1) : ℝ)) ≤ (amoppMaxCard I T w lam : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := gdPackingNum_ge_uniform.{u} w (lam + 1) (by omega) (by omega) ε hε
  exact ⟨N₀, fun {I} _ _ {T} _ hwI hNT ↦ by
    have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
    have hgd := hN₀ (I := I) (T := T) hwI hNT
    rw [← amoppMaxCard_mul_eq_gdPackingNum I T w lam (by omega) (by omega), Nat.cast_mul, pow_succ,
      ← div_le_iff₀ hTpos] at hgd
    exact le_trans (by field_simp [hTpos.ne']; rfl) hgd⟩

/-- Uniform asymptotic lower and upper bounds for AMOPP OOCs. -/
theorem amoppMaxCard_asymptotic_uniform.{u} (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {I : Type u} [Fintype I] [DecidableEq I] {T : ℕ} [NeZero T],
      w ≤ Fintype.card I → N₀ ≤ Fintype.card I * T →
      (1 - ε) * (((Fintype.card I).choose (lam + 1) : ℝ) * (T : ℝ) ^ lam /
        (w.choose (lam + 1) : ℝ)) ≤ (amoppMaxCard I T w lam : ℝ) ∧
      (amoppMaxCard I T w lam : ℝ) ≤
        ((Fintype.card I).choose (lam + 1) : ℝ) * (T : ℝ) ^ lam / (w.choose (lam + 1) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := amoppMaxCard_ge_uniform.{u} w lam hlam hw ε hε
  exact ⟨N₀, fun {I} _ _ {T} _ hwI hNT ↦
    ⟨hN₀ hwI hNT, amoppMaxCard_le_choose_mul_pow_div I T (by omega)⟩⟩

/-- Uniform asymptotic bounds for `ZMod Λ × ZMod T` AMOPP OOCs. -/
theorem zmodAmoppMaxCard_asymptotic_uniform (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Λ T : ℕ} [NeZero Λ] [NeZero T], w ≤ Λ → N₀ ≤ Λ * T →
      (1 - ε) * ((Λ.choose (lam + 1) : ℝ) * (T : ℝ) ^ lam / (w.choose (lam + 1) : ℝ)) ≤
        (zmodAmoppMaxCard Λ T w lam : ℝ) ∧ (zmodAmoppMaxCard Λ T w lam : ℝ) ≤
        (Λ.choose (lam + 1) : ℝ) * (T : ℝ) ^ lam / (w.choose (lam + 1) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := amoppMaxCard_asymptotic_uniform.{0} w lam hlam hw ε hε
  exact ⟨N₀, fun {Λ T} _ _ hwΛ hNT ↦ by
    rw [zmodAmoppMaxCard_def]; simpa [ZMod.card] using hN₀ (I := ZMod Λ) (T := T)
      (by simpa [ZMod.card] using hwΛ) (by simpa [ZMod.card] using hNT)⟩

/-- Non-floor Johnson upper bound for multidimensional autocorrelation-zero OOCs. -/
theorem multidimAmoppMaxCard_le {m : ℕ} (Λ : Fin m → ℕ) [∀ i, NeZero (Λ i)] (T : ℕ)
    {w lam : ℕ} (hlw : lam < w) : (amoppMaxCard ((i : Fin m) → ZMod (Λ i)) T w lam : ℝ) ≤
      ((∏ i : Fin m, Λ i).choose (lam + 1) : ℝ) * (T : ℝ) ^ lam / (w.choose (lam + 1) : ℝ) := by
  have hcard : Fintype.card ((i : Fin m) → ZMod (Λ i)) = ∏ i : Fin m, Λ i := by
    simp [Fintype.card_pi, ZMod.card]
  simpa [hcard] using amoppMaxCard_le_choose_mul_pow_div ((i : Fin m) → ZMod (Λ i)) T hlw

/-- Uniform asymptotic bounds for multidimensional autocorrelation-zero OOCs across all dimensions
`m`. -/
theorem multidimAmoppMaxCard_asymptotic_uniform (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {m : ℕ} (Λ : Fin m → ℕ) [∀ i, NeZero (Λ i)] {T : ℕ} [NeZero T],
      w ≤ ∏ i : Fin m, Λ i → N₀ ≤ (∏ i : Fin m, Λ i) * T →
      (1 - ε) * (((∏ i : Fin m, Λ i).choose (lam + 1) : ℝ) * (T : ℝ) ^ lam /
        (w.choose (lam + 1) : ℝ)) ≤ (amoppMaxCard ((i : Fin m) → ZMod (Λ i)) T w lam : ℝ) ∧
      (amoppMaxCard ((i : Fin m) → ZMod (Λ i)) T w lam : ℝ) ≤
        ((∏ i : Fin m, Λ i).choose (lam + 1) : ℝ) * (T : ℝ) ^ lam /
          (w.choose (lam + 1) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := amoppMaxCard_asymptotic_uniform.{0} w lam hlam hw ε hε
  exact ⟨N₀, fun {m} Λ _ {T} _ hwΛ hNT ↦ by
    have hcard : Fintype.card ((i : Fin m) → ZMod (Λ i)) = ∏ i : Fin m, Λ i := by
      simp [Fintype.card_pi, ZMod.card]
    simpa [hcard] using hN₀ (I := (i : Fin m) → ZMod (Λ i)) (T := T)
      (by simpa [hcard] using hwΛ) (by simpa [hcard] using hNT)⟩

end AMOPPAsymptotics

/-! ### 4. Concrete Positive and Negative Witnesses on `ZMod 3 × ZMod 3` -/

section ConcreteWitnesses

private def zmod3Line0 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (2, 0)}
private def zmod3Line1 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 1), (2, 2)}
private def zmod3Line2 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 2), (2, 1)}

private lemma zmod3Lines_shift_inter_le (S₁ S₂ : Finset (ZMod 3 × ZMod 3))
    (h₁ : S₁ = zmod3Line0 ∨ S₁ = zmod3Line1 ∨ S₁ = zmod3Line2)
    (h₂ : S₂ = zmod3Line0 ∨ S₂ = zmod3Line1 ∨ S₂ = zmod3Line2) (a : ZMod 3)
    (hne : S₁ ≠ S₂ ∨ a ≠ 0) : #(S₁ ∩ S₂.image (fun p ↦ (p.1, a + p.2))) ≤ 1 := by
  have ha : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases ha a with rfl | rfl | rfl
  · exfalso; rcases hne with h | h <;> exact h rfl
  all_goals try decide
  · exfalso; rcases hne with h | h <;> exact h rfl
  · exfalso; rcases hne with h | h <;> exact h rfl

/-- The `3` affine lines of slopes `0, 1, 2` on `ZMod 3 × ZMod 3` form an AMOPP `(3 × 3, 3, 1)`
OOC attaining `amoppMaxCard (ZMod 3) 3 3 1 = 3` and `zmodAmoppMaxCard 3 3 3 1 = 3`. -/
theorem amoppMaxCard_zmod3_three_three_one :
    let C₀ : Finset (Finset (ZMod 3 × ZMod 3)) :=
      {({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)),
       {(0, 0), (1, 1), (2, 2)}, {(0, 0), (1, 2), (2, 1)}}
    let C := C₀.image (binarySupportEquiv (ZMod 3 × ZMod 3)).symm
    IsAMOPPOOC 3 3 1 C ∧ #C = 3 ∧
      amoppMaxCard (ZMod 3) 3 3 1 = 3 ∧ zmodAmoppMaxCard 3 3 3 1 = 3 := by
  intro C₀ C
  have hC₀_mem : ∀ c ∈ C₀,
      c = zmod3Line0 ∨ c = zmod3Line1 ∨ c = zmod3Line2 := fun c hc ↦ by
    simpa [C₀, zmod3Line0, zmod3Line1, zmod3Line2] using hc
  have hsmul : ∀ (a : ZMod 3) (S : Finset (ZMod 3 × ZMod 3)),
      (secondCoordShiftHom (ZMod 3) 3 (Multiplicative.ofAdd a)) • S =
        S.image (fun p ↦ (p.1, a + p.2)) := fun a S ↦ by
    ext p; simp only [mem_smul_finset, mem_image]
    refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    change secondCoordShiftHom (ZMod 3) 3 (Multiplicative.ofAdd a) q = p ↔ _
    rw [secondCoordShiftHom_apply]
  have hC₀_amopp : IsAMOPPOOCSupport 3 3 1 C₀ := by
    rw [isAMOPPOOCSupport_iff, isSecondCoordOOCSupport_iff]
    refine ⟨⟨fun c hc ↦ ?_, fun c hc a ha ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne a ↦ ?_⟩, fun c hc ↦ ?_⟩
    · rcases hC₀_mem c hc with rfl | rfl | rfl <;> decide
    · rw [hsmul]
      exact zmod3Lines_shift_inter_le c c (hC₀_mem c hc) (hC₀_mem c hc) a (Or.inr ha)
    · rw [hsmul]
      exact zmod3Lines_shift_inter_le c₁ c₂ (hC₀_mem c₁ hc₁) (hC₀_mem c₂ hc₂) a (Or.inl hne)
    · rcases hC₀_mem c hc with rfl | rfl | rfl <;> decide
  have hC_amopp : IsAMOPPOOC 3 3 1 C := isAMOPPOOC_image_binarySupportEquiv_symm_iff.mpr hC₀_amopp
  have hCcard : #C = 3 := by
    dsimp only [C]
    rw [card_image_of_injective _ (binarySupportEquiv (ZMod 3 × ZMod 3)).symm.injective]; decide
  have hmax : amoppMaxCard (ZMod 3) 3 3 1 = 3 := le_antisymm (by
    have hub := amoppMaxCard_le_choose_mul_pow_div (ZMod 3) 3 (w := 3) (lam := 1) (by decide)
    rw [ZMod.card] at hub; norm_num at hub; exact_mod_cast hub)
    (calc 3 = #C := hCcard.symm
      _ ≤ amoppMaxCard (ZMod 3) 3 3 1 := hC_amopp.card_le_amoppMaxCard)
  exact ⟨hC_amopp, hCcard, hmax, by rw [zmodAmoppMaxCard_def, hmax]⟩

/-- A binary word on `ZMod 3 × ZMod 3` with two pulses at wavelength `0` fails `IsAMOPPOOC`. -/
theorem not_isAMOPPOOC_two_pulses_zmod3 :
    ¬ IsAMOPPOOC 3 3 1
        ({(binarySupportEquiv (ZMod 3 × ZMod 3)).symm {(0, 0), (0, 1), (1, 0)}} :
          Finset ((ZMod 3 × ZMod 3) → ZMod 2)) := by
  rw [isAMOPPOOC_iff]; rintro ⟨-, hamp⟩
  have heq := hamp ((binarySupportEquiv (ZMod 3 × ZMod 3)).symm {(0, 0), (0, 1), (1, 0)})
    (mem_singleton_self _) 0 0 1 (by decide) (by decide)
  revert heq; decide

/-- Two transversal words on `ZMod 3 × ZMod 3` with cross-correlation `2` fail `IsAMOPPOOC 3 3 1`.
-/
theorem not_isAMOPPOOC_cross_corr_zmod3 :
    ¬ IsAMOPPOOC 3 3 1
        (({({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)),
            {(0, 0), (1, 0), (2, 1)}} : Finset (Finset (ZMod 3 × ZMod 3))).image
          (binarySupportEquiv (ZMod 3 × ZMod 3)).symm) := by
  rw [isAMOPPOOC_image_binarySupportEquiv_symm_iff, isAMOPPOOCSupport_iff,
    isSecondCoordOOCSupport_iff]
  rintro ⟨⟨-, -, hcross⟩, -⟩
  have hle := hcross {(0, 0), (1, 0), (2, 0)} (by simp) {(0, 0), (1, 0), (2, 1)} (by simp)
    (by decide) 0
  rw [show (secondCoordShiftHom (ZMod 3) 3 (Multiplicative.ofAdd 0)) •
      ({(0, 0), (1, 0), (2, 1)} : Finset (ZMod 3 × ZMod 3)) =
      ({(0, 0), (1, 0), (2, 1)} : Finset (ZMod 3 × ZMod 3)).image (fun p ↦ (p.1, 0 + p.2)) by
    ext p; simp only [mem_smul_finset, mem_image]
    refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    change secondCoordShiftHom (ZMod 3) 3 (Multiplicative.ofAdd 0) q = p ↔ _
    rw [secondCoordShiftHom_apply]] at hle
  revert hle; decide

end ConcreteWitnesses

end Papers.arxiv_2610_10973
