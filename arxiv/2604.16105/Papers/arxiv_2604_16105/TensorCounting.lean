module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.TensorSliceCounting
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tensor-Rank Counting, Lemma 5.1, Equation (17), and Lemma 5.8

This module formalizes Subsection 5.1 (`\label{sec:RothCodes}`, lines 1352–1370), Lemma 5.8
(`\label{lemma:UBontensorsofrankatmost}`, lines 1472–1474), and Steps 2–5 and the remainder of
Appendix C (`\label{proof:CountingNbTrank2}`,
lines 1958–2056) of Eimear Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for
Tensor Codes"* (`arXiv:2604.16105v1`), building on `Papers.arxiv-2604.16105.TensorSliceCounting`:

1. **Rank-1 Enumeration and Steps 2–5 of Appendix C**:
   - Exact natural-number and rational counts of rank-$1$ rectangular tensors
     (`natCard_rectTensorRank_eq_one`, `natCard_rectTensorRank_eq_one_rat`) and rank-$\le 1$
     cubic tensors (`natCard_tensorRank3_le_one_rat`).
   - Step 2 count `natCard_sliceSpace_finrank_one_rank_two` of $1$-dimensional matrix subspaces
     spanned by a rank-$2$ matrix.
   - Partition `IsRankOneSpan2` and Steps 3–5 counts (`natCard_sliceSpace_rankOnePair_two_two`,
     `natCard_sliceSpace_rankOnePair_two_one`, `natCard_sliceSpace_rankOnePair_one_two`).

2. **Lemma 5.1 and Equation (17)**:
   - Exact rational formula `natCard_rectTensorRank_eq_two` for rank-$2$ tensors in
     $F^k \otimes F^m \otimes F^n$ ($k, m, n \ge 2$).
   - Equation (17) (`natCard_tensorRank3_le_two`) for tensors of rank $\le 2$ in
     $(F^n)^{\otimes 3}$ ($n \ge 2$), plus the Roth-code dimension lower bounds
     `le_finrank_evalRothCode_rothSupport_three` and `le_finrank_evalRothCode_rothSupport_five`.

3. **Lemma 5.8**:
   - Exact $R$-term rank-$1$ decomposition `exists_eq_sum_tensorRank3_eq_one_of_le` for every
     tensor of rank $\le R$ when $n, R \ge 2$ over an arbitrary field $F$.
   - Upper bounds `natCard_tensorRank3_le_le`, `natCard_tensorRank3_le_rat_le`, and matrix
     tensor-rank bounds `natCard_matrixTensorRank_le_le` and
     `natCard_matrixTensorRank_le_rat_le`.

## Main declarations

- `Papers.arxiv_2604_16105.natCard_rectTensorRank_eq_one`,
  `Papers.arxiv_2604_16105.natCard_rectTensorRank_eq_one_rat`,
  `Papers.arxiv_2604_16105.natCard_tensorRank3_le_one_rat`
- `Papers.arxiv_2604_16105.natCard_sliceSpace_finrank_one_rank_two`,
  `Papers.arxiv_2604_16105.IsRankOneSpan2`,
  `Papers.arxiv_2604_16105.natCard_sliceSpace_rankOnePair_two_two`,
  `Papers.arxiv_2604_16105.natCard_sliceSpace_rankOnePair_two_one`,
  `Papers.arxiv_2604_16105.natCard_sliceSpace_rankOnePair_one_two`
- `Papers.arxiv_2604_16105.natCard_rectTensorRank_eq_two`,
  `Papers.arxiv_2604_16105.natCard_tensorRank3_le_two`,
  `Papers.arxiv_2604_16105.le_finrank_evalRothCode_rothSupport_three`,
  `Papers.arxiv_2604_16105.le_finrank_evalRothCode_rothSupport_five`
- `Papers.arxiv_2604_16105.exists_eq_sum_tensorRank3_eq_one_of_le`,
  `Papers.arxiv_2604_16105.natCard_tensorRank3_le_le`,
  `Papers.arxiv_2604_16105.natCard_tensorRank3_le_rat_le`,
  `Papers.arxiv_2604_16105.natCard_matrixTensorRank_le_le`,
  `Papers.arxiv_2604_16105.natCard_matrixTensorRank_le_rat_le`

## Source correspondence

- Subsection 5.1 (`\label{sec:RothCodes}`, lines 1352–1370): Roth-code dimension bounds,
  Equation (17), and Lemma 5.1.
- Subsection 5.4 (`\label{lemma:UBontensorsofrankatmost}`, lines 1472–1474): Lemma 5.8.
- Appendix C (`\label{proof:CountingNbTrank2}`,
  lines 1958–2056): rank-1 count, Steps 2–5 subspace enumeration, and rank-1 decomposition of
  rank-at-most-$R$ tensors.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_16105

open scoped Matrix BigOperators TensorProduct

/-! ### Rank-1 Enumeration and Step 2 of Appendix C -/

section RankOneAndStep2

private lemma natCard_eq_mul_of_fiber {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (c : ℕ) (hc : ∀ b : β, Nat.card {a : α // f a = b} = c) :
    Nat.card α = Nat.card β * c := by
  classical
  cases nonempty_fintype β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

private lemma natCard_subtype_or {α : Type*} [Finite α] (P Q : α → Prop)
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    Nat.card {x : α // P x ∨ Q x} = Nat.card {x : α // P x} + Nat.card {x : α // Q x} := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun x ↦ if h : P x.1 then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, x.2.resolve_left h⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
      left_inv := fun ⟨x, _⟩ ↦ by by_cases h : P x <;> simp [h]
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hnp : ¬ P x := fun hp ↦ hdisj x ⟨hp, hx⟩
          simp [hnp] }

private lemma natCard_pair_ne {α : Type*} [Finite α] :
    Nat.card {p : α × α // p.1 ≠ p.2} = Nat.card α * (Nat.card α - 1) := by
  classical
  have hdisj : ∀ p : α × α, ¬ (p.1 ≠ p.2 ∧ p.1 = p.2) := fun p ⟨hne, heq⟩ ↦ hne heq
  have hpart := natCard_subtype_or (α := α × α) (fun p ↦ p.1 ≠ p.2) (fun p ↦ p.1 = p.2) hdisj
  have hall : Nat.card {p : α × α // p.1 ≠ p.2 ∨ p.1 = p.2} = Nat.card α * Nat.card α := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := Subtype.val
        invFun := fun p ↦ ⟨p, ne_or_eq p.1 p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hdiag : Nat.card {p : α × α // p.1 = p.2} = Nat.card α :=
    Nat.card_congr
      { toFun := fun p ↦ p.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ Subtype.ext (Prod.ext rfl hab)
        right_inv := fun _ ↦ rfl }
  rw [hall, hdiag] at hpart
  have hle : Nat.card α ≤ Nat.card α * Nat.card α := Nat.le_mul_self (Nat.card α)
  rw [Nat.mul_sub_left_distrib, mul_one]
  omega

private lemma qBinom_one_right_sub_one {q m : ℕ} (hm : 1 ≤ m) :
    qBinom q m 1 - 1 = q * qBinom q (m - 1) 1 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, qBinom_succ_succ, qBinom_zero_right, pow_one, Nat.add_sub_cancel]

private lemma qBinom_two_right_mul_add_one {q m : ℕ} (hq : 2 ≤ q) :
    qBinom q m 2 * (q + 1) = qBinom q m 1 * qBinom q (m - 1) 1 := by
  have hstep := qBinom_mul_pow_sub_one q m 1
  have hq2 : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    have : 1 ≤ q := by omega
    zify [this, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hq2, ← qBinom_one_right_mul_sub_one q (m - 1)] at hstep
  have hpos : 0 < q - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc qBinom q m 2 * (q + 1) * (q - 1)
      = qBinom q m 2 * ((q + 1) * (q - 1)) := by ring
    _ = qBinom q m 1 * (qBinom q (m - 1) 1 * (q - 1)) := hstep
    _ = qBinom q m 1 * qBinom q (m - 1) 1 * (q - 1) := by ring

private lemma qBinom_one_right_rat {q : ℕ} (hq : 2 ≤ q) (x : ℕ) :
    ((qBinom q x 1 : ℕ) : ℚ) = ((q : ℚ) ^ x - 1) / ((q : ℚ) - 1) := by
  have hq1 : 1 ≤ q := by omega
  have hqx : 1 ≤ q ^ x := Nat.one_le_pow x q hq1
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (qBinom_one_right_mul_sub_one q x)
  rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub hqx, Nat.cast_pow, Nat.cast_one] at hnat
  have hden : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  exact (eq_div_iff hden).mpr hnat

private lemma qBinom_two_right_rat {q x : ℕ} (hq : 2 ≤ q) :
    ((qBinom q x 2 : ℕ) : ℚ) =
      ((q : ℚ) ^ x - 1) * ((q : ℚ) ^ (x - 1) - 1) / (((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1)) := by
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (qBinom_two_right_mul_add_one (m := x) hq)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    qBinom_one_right_rat hq x, qBinom_one_right_rat hq (x - 1)] at hnat
  have hq1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have hqp : (q : ℚ) + 1 ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hq2 : ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    exact mul_ne_zero hq1 (sub_ne_zero.mpr (by nlinarith))
  have hfac : (q : ℚ) ^ 2 - 1 = ((q : ℚ) - 1) * ((q : ℚ) + 1) := by ring
  have h' : ((qBinom q x 2 : ℕ) : ℚ) =
      (((q : ℚ) ^ x - 1) / ((q : ℚ) - 1)) * (((q : ℚ) ^ (x - 1) - 1) / ((q : ℚ) - 1)) /
        ((q : ℚ) + 1) := (eq_div_iff hqp).mpr hnat
  rw [h', hfac]
  field_simp

private lemma natCard_tensorRank3_eq_rect {F : Type*} [Field F] (n r : ℕ) :
    Nat.card {Γ : Tensor3 n F // tensorRank3 Γ = r} =
      Nat.card {Γ : Tensor3Rect n n n F // rectTensorRank Γ = r} :=
  Nat.card_congr
    { toFun := fun Γ ↦ ⟨Γ.1, (rectTensorRank_eq_tensorRank3 Γ.1).trans Γ.2⟩
      invFun := fun Γ ↦ ⟨Γ.1, (rectTensorRank_eq_tensorRank3 Γ.1).symm.trans Γ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma rectTensorRank_eq_one_iff_sliceSpace {F : Type*} [Field F] {k m n : ℕ}
    (Γ : Tensor3Rect k m n F) :
    rectTensorRank Γ = 1 ↔
      Module.finrank F (rectSliceSpace Γ) = 1 ∧
        ∃ A : Matrix (Fin m) (Fin n) F, rectSliceSpace Γ = F ∙ A ∧ A.rank = 1 := by
  constructor
  · intro h1
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := (rectTensorRank_eq_one_iff Γ).mp h1
    have hsp : rectSliceSpace (elementaryRectTensor a b c) = F ∙ outerRectMatrix b c := by
      refine le_antisymm ?_ ?_
      · rw [rectSliceSpace_def, Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        have hslice : (Matrix.of fun i j ↦ elementaryRectTensor a b c t i j) =
            a t • outerRectMatrix b c := by
          ext i j; simp [elementaryRectTensor_apply, outerRectMatrix_apply, mul_assoc]
        dsimp only
        rw [hslice]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp ha
        change a t₀ ≠ 0 at ht₀
        have hslice : outerRectMatrix b c =
            (a t₀)⁻¹ • (Matrix.of fun i j ↦ elementaryRectTensor a b c t₀ i j) := by
          ext i j
          simp only [outerRectMatrix_apply, Matrix.smul_apply, Matrix.of_apply,
            elementaryRectTensor_apply, smul_eq_mul]
          rw [mul_assoc (a t₀) (b i) (c j), inv_mul_cancel_left₀ ht₀]
        rw [Submodule.span_singleton_le_iff_mem, hslice, rectSliceSpace_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t₀, rfl⟩)
    have hA : (outerRectMatrix b c).rank = 1 := rank_outerRectMatrix_eq_one hb hc
    have hAne : outerRectMatrix b c ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hA; omega
    exact ⟨by rw [hsp, finrank_span_singleton hAne], outerRectMatrix b c, hsp, hA⟩
  · rintro ⟨hdim, A, hAsp, hArank⟩
    obtain ⟨b, c, _, _, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix A).mp hArank
    have hle1 : rectTensorRank Γ ≤ 1 := by
      refine rectTensorRank_le_of_hasRectTensorRankLe
        (hasRectTensorRankLe_of_rectSliceSpace_le_span (fun _ ↦ b) (fun _ ↦ c) ?_)
      rw [hAsp, Set.range_const, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hne0 : Γ ≠ 0 := fun h0 ↦ by
      have hbot : rectSliceSpace (0 : Tensor3Rect k m n F) = ⊥ := by
        rw [rectSliceSpace_def, Submodule.span_eq_bot]
        rintro _ ⟨t, rfl⟩; ext i j; rfl
      rw [h0, hbot, finrank_bot] at hdim
      omega
    have hne : rectTensorRank Γ ≠ 0 := fun h0 ↦ hne0 ((rectTensorRank_eq_zero_iff Γ).mp h0)
    omega

variable {F : Type*} [Field F] [Fintype F]

private lemma fiberCount_rectSliceSpace {k m n : ℕ}
    (P : Submodule F (Matrix (Fin m) (Fin n) F) → Prop) (t : ℕ)
    (ht : ∀ V, P V → Module.finrank F V = t) :
    Nat.card {Γ : Tensor3Rect k m n F // P (rectSliceSpace Γ)} =
      Nat.card {V : Submodule F (Matrix (Fin m) (Fin n) F) // P V} *
        Matrix.rankCount (Fintype.card F) k t t := by
  refine natCard_eq_mul_of_fiber
    (fun Γ : {Γ : Tensor3Rect k m n F // P (rectSliceSpace Γ)} ↦ ⟨rectSliceSpace Γ.1, Γ.2⟩)
    (Matrix.rankCount (Fintype.card F) k t t) fun V ↦ ?_
  rw [← natCard_rectSliceSpace_eq V.1 (ht V.1 V.2)]
  exact Nat.card_congr
    { toFun := fun Γ ↦ ⟨Γ.1.1, congrArg Subtype.val Γ.2⟩
      invFun := fun Γ ↦ ⟨⟨Γ.1, (by rw [Γ.2]; exact V.2)⟩, Subtype.ext Γ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_finrank_one_rank_eq {m n r : ℕ} (hr : 1 ≤ r) :
    Nat.card {V : Submodule F (Matrix (Fin m) (Fin n) F) //
        Module.finrank F V = 1 ∧ ∃ B, V = F ∙ B ∧ B.rank = r} * (Fintype.card F - 1) =
      Matrix.rankCount (Fintype.card F) m n r := by
  classical
  symm
  rw [← Matrix.natCard_fin_rank_eq (F := F) m n r]
  refine natCard_eq_mul_of_fiber
    (fun B : {B : Matrix (Fin m) (Fin n) F // B.rank = r} ↦
      (⟨F ∙ B.1, finrank_span_singleton (fun h0 ↦ by
        have hrk := B.2; rw [h0, Matrix.rank_zero] at hrk; omega), B.1, rfl, B.2⟩ :
        {V : Submodule F (Matrix (Fin m) (Fin n) F) //
          Module.finrank F V = 1 ∧ ∃ B, V = F ∙ B ∧ B.rank = r}))
    (Fintype.card F - 1) fun V ↦ ?_
  rcases V.2 with ⟨_, B₀, hB₀, hrank⟩
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank; omega
  rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, eq_comm]
  refine Nat.card_congr
    { toFun := fun c : Fˣ ↦
        ⟨⟨c.1 • B₀, by
          rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_iff_ne_zero.mpr c.ne_zero), hrank]⟩,
          Subtype.ext (by
            dsimp; rw [hB₀]; exact Submodule.span_singleton_smul_eq c.isUnit B₀)⟩
      invFun := fun B ↦
        let hmem : B.1.1 ∈ F ∙ B₀ := by
          have hV := congrArg Subtype.val B.2
          dsimp at hV; rw [← hB₀, ← hV]
          exact Submodule.subset_span (Set.mem_singleton B.1.1)
        let c := Classical.choose (Submodule.mem_span_singleton.mp hmem)
        have hc : c • B₀ = B.1.1 := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
        Units.mk0 c fun h0 ↦ by
          have hB0 : B.1.1 = 0 := by rw [← hc, h0, zero_smul]
          have hBk := B.1.2
          rw [hB0, Matrix.rank_zero] at hBk; omega
      left_inv := fun c ↦ by
        apply Units.ext
        have hmem : c.1 • B₀ ∈ F ∙ B₀ :=
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        exact smul_left_injective F hB₀_ne
          (Classical.choose_spec (Submodule.mem_span_singleton.mp hmem))
      right_inv := fun B ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hmem : B.1.1 ∈ F ∙ B₀ := by
          have hV := congrArg Subtype.val B.2
          dsimp at hV; rw [← hB₀, ← hV]
          exact Submodule.subset_span (Set.mem_singleton B.1.1)
        exact Classical.choose_spec (Submodule.mem_span_singleton.mp hmem) }

/-- Exact count of rank-$1$ rectangular $3$-tensors in $F^k \otimes F^m \otimes F^n$
(Appendix C, line 1959). -/
theorem natCard_rectTensorRank_eq_one (k m n : ℕ) :
    Nat.card {Γ : Tensor3Rect k m n F // rectTensorRank Γ = 1} =
      qBinom (Fintype.card F) k 1 * qBinom (Fintype.card F) m 1 * (Fintype.card F ^ n - 1) := by
  let P : Submodule F (Matrix (Fin m) (Fin n) F) → Prop :=
    fun V ↦ Module.finrank F V = 1 ∧ ∃ A, V = F ∙ A ∧ A.rank = 1
  have heq : Nat.card {Γ : Tensor3Rect k m n F // rectTensorRank Γ = 1} =
      Nat.card {Γ : Tensor3Rect k m n F // P (rectSliceSpace Γ)} :=
    Nat.card_congr
      { toFun := fun Γ ↦ ⟨Γ.1, (rectTensorRank_eq_one_iff_sliceSpace Γ.1).mp Γ.2⟩
        invFun := fun Γ ↦ ⟨Γ.1, (rectTensorRank_eq_one_iff_sliceSpace Γ.1).mpr Γ.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, fiberCount_rectSliceSpace P 1 (fun _ h ↦ h.1)]
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpos : 0 < q - 1 := by omega
  have hmul : Nat.card {V // P V} * Matrix.rankCount q k 1 1 * (q - 1) =
      (qBinom q k 1 * qBinom q m 1 * (q ^ n - 1)) * (q - 1) := by
    have hrk1 : Matrix.rankCount q k 1 1 = qBinom q k 1 * (q - 1) := by
      rw [Matrix.rankCount_def, qBinom_self, mul_one, Matrix.cardGL_one]
    have hrmn : Matrix.rankCount q m n 1 = qBinom q m 1 * (q ^ n - 1) := by
      rw [Matrix.rankCount_def, Matrix.cardGL_one, mul_assoc, qBinom_one_right_mul_sub_one]
    calc Nat.card {V // P V} * Matrix.rankCount q k 1 1 * (q - 1)
        = (Nat.card {V // P V} * (q - 1)) * Matrix.rankCount q k 1 1 := by ring
      _ = Matrix.rankCount q m n 1 * (qBinom q k 1 * (q - 1)) := by
            rw [natCard_finrank_one_rank_eq (F := F) (m := m) (n := n) (r := 1) le_rfl, hrk1]
      _ = (qBinom q k 1 * qBinom q m 1 * (q ^ n - 1)) * (q - 1) := by rw [hrmn]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Rational count of rank-$1$ rectangular $3$-tensors in $F^k \otimes F^m \otimes F^n$
(Subsection 5.1, line 1353; Appendix C, line 1959). -/
theorem natCard_rectTensorRank_eq_one_rat (k m n : ℕ) :
    (Nat.card {Γ : Tensor3Rect k m n F // rectTensorRank Γ = 1} : ℚ) =
      ((Fintype.card F : ℚ) ^ k - 1) * ((Fintype.card F : ℚ) ^ m - 1) *
        ((Fintype.card F : ℚ) ^ n - 1) / ((Fintype.card F : ℚ) - 1) ^ 2 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hqn : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n _ hq1
  rw [natCard_rectTensorRank_eq_one, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hqn, Nat.cast_pow, Nat.cast_one,
    qBinom_one_right_rat hq k, qBinom_one_right_rat hq m]
  have hden : (Fintype.card F : ℚ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card F ≠ 1))
  field_simp

/-- Rational count of tensors in $(F^n)^{\otimes 3}$ of tensor-rank at most $1$
(Subsection 5.1, line 1353). -/
theorem natCard_tensorRank3_le_one_rat (n : ℕ) :
    (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1} : ℚ) =
      ((Fintype.card F : ℚ) ^ n - 1) ^ 3 / ((Fintype.card F : ℚ) - 1) ^ 2 + 1 := by
  have hpart : Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1} =
      Nat.card {Γ : Tensor3 n F // tensorRank3 Γ = 1} + 1 := by
    have hdisj : ∀ Γ : Tensor3 n F, ¬ (tensorRank3 Γ = 1 ∧ tensorRank3 Γ = 0) :=
      fun _ ⟨h1, h0⟩ ↦ by omega
    have h01 : Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1} =
        Nat.card {Γ : Tensor3 n F // tensorRank3 Γ = 1 ∨ tensorRank3 Γ = 0} :=
      Nat.card_congr
        { toFun := fun Γ ↦ ⟨Γ.1, by omega⟩
          invFun := fun Γ ↦ ⟨Γ.1, by rcases Γ.2 with h | h <;> omega⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have h0 : Nat.card {Γ : Tensor3 n F // tensorRank3 Γ = 0} = 1 :=
      (Nat.card_congr
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨0, tensorRank3_zero⟩
          left_inv := fun Γ ↦ Subtype.ext ((tensorRank3_eq_zero_iff Γ.1).mp Γ.2).symm
          right_inv := fun _ ↦ rfl }).trans Nat.card_unique
    rw [h01, natCard_subtype_or _ _ hdisj, h0]
  rw [hpart, Nat.cast_add, Nat.cast_one, natCard_tensorRank3_eq_rect n 1,
    natCard_rectTensorRank_eq_one_rat]
  ring

/-- Step 2 of Appendix C (`\label{proof:CountingNbTrank2}`, lines 1968–1969): the number of
$1$-dimensional subspaces of $F^{m \times n}$ spanned by a rank-$2$ matrix. -/
theorem natCard_sliceSpace_finrank_one_rank_two (m n : ℕ) :
    Nat.card {V : Submodule F (Matrix (Fin m) (Fin n) F) //
        Module.finrank F V = 1 ∧ ∃ B, V = F ∙ B ∧ B.rank = 2} =
      qBinom (Fintype.card F) m 2 * qBinom (Fintype.card F) n 2 *
        Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpos : 0 < q - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [natCard_finrank_one_rank_eq (F := F) (m := m) (n := n) (r := 2) (by omega),
    Matrix.rankCount_def, Matrix.cardGL_def, Finset.prod_range_succ, Finset.prod_range_one,
    pow_zero, pow_one]
  have hqq : q ^ 2 - q = q * (q - 1) := by
    have : 1 ≤ q := by omega
    zify [this, show q ≤ q ^ 2 by nlinarith]
    ring
  rw [hqq]
  ring

end RankOneAndStep2

/-! ### Steps 3–5: Enumeration of 2-Dimensional Rank-1-Generated Matrix Subspaces -/

section RankOneSpan2Props

variable {F : Type*} [Field F]

/-- Predicate that a $2$-dimensional matrix subspace $V \le F^{m \times n}$ is spanned by two
rank-$1$ matrices (Appendix C, lines 1971–1993). -/
def IsRankOneSpan2 {m n : ℕ} (V : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  Module.finrank F V = 2 ∧
    ∃ A₁ A₂ : Matrix (Fin m) (Fin n) F,
      A₁.rank = 1 ∧ A₂.rank = 1 ∧ V = Submodule.span F {A₁, A₂}

theorem isRankOneSpan2_def {m n : ℕ} (V : Submodule F (Matrix (Fin m) (Fin n) F)) :
    IsRankOneSpan2 V ↔
      Module.finrank F V = 2 ∧
        ∃ A₁ A₂ : Matrix (Fin m) (Fin n) F,
          A₁.rank = 1 ∧ A₂.rank = 1 ∧ V = Submodule.span F {A₁, A₂} := by
  rfl

private lemma finrank_subspaceCol_row_of_isRankOneSpan2 {m n : ℕ}
    {V : Submodule F (Matrix (Fin m) (Fin n) F)} (hV : IsRankOneSpan2 V) :
    (Module.finrank F (subspaceColSpace V) = 2 ∧
        Module.finrank F (subspaceRowSpace V) = 2) ∨
      (Module.finrank F (subspaceColSpace V) = 2 ∧
        Module.finrank F (subspaceRowSpace V) = 1) ∨
      (Module.finrank F (subspaceColSpace V) = 1 ∧
        Module.finrank F (subspaceRowSpace V) = 2) := by
  rcases hV with ⟨hdim2, A₁, A₂, hA₁, hA₂, rfl⟩
  obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix A₁).mp hA₁
  obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix A₂).mp hA₂
  let U₁ : Submodule F (Fin m → F) := F ∙ u₁
  let U₂ : Submodule F (Fin m → F) := F ∙ u₂
  let V₁ : Submodule F (Fin n → F) := F ∙ v₁
  let V₂ : Submodule F (Fin n → F) := F ∙ v₂
  have hcol : subspaceColSpace (Submodule.span F {outerRectMatrix u₁ v₁, outerRectMatrix u₂ v₂}) =
      U₁ ⊔ U₂ := by
    rw [subspaceColSpace_span_pair, matColSpace_outerRectMatrix u₁ hv₁,
      matColSpace_outerRectMatrix u₂ hv₂]
  have hrow : subspaceRowSpace (Submodule.span F {outerRectMatrix u₁ v₁, outerRectMatrix u₂ v₂}) =
      V₁ ⊔ V₂ := by
    rw [subspaceRowSpace_span_pair, matRowSpace_outerRectMatrix hu₁ v₁,
      matRowSpace_outerRectMatrix hu₂ v₂]
  have hcol_le : Module.finrank F ↥(U₁ ⊔ U₂) ≤ 2 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    rw [finrank_span_singleton hu₁, finrank_span_singleton hu₂] at this
    omega
  have hcol_ge : 1 ≤ Module.finrank F ↥(U₁ ⊔ U₂) := by
    calc 1 = Module.finrank F U₁ := (finrank_span_singleton hu₁).symm
      _ ≤ _ := Submodule.finrank_mono le_sup_left
  have hrow_le : Module.finrank F ↥(V₁ ⊔ V₂) ≤ 2 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [finrank_span_singleton hv₁, finrank_span_singleton hv₂] at this
    omega
  have hrow_ge : 1 ≤ Module.finrank F ↥(V₁ ⊔ V₂) := by
    calc 1 = Module.finrank F V₁ := (finrank_span_singleton hv₁).symm
      _ ≤ _ := Submodule.finrank_mono le_sup_left
  rw [hcol, hrow]
  have hnot11 : ¬ (Module.finrank F ↥(U₁ ⊔ U₂) = 1 ∧ Module.finrank F ↥(V₁ ⊔ V₂) = 1) := by
    rintro ⟨hcu, hrv⟩
    have hu_eq : U₂ ≤ U₁ := by
      have h1 : U₁ = U₁ ⊔ U₂ :=
        Submodule.eq_of_le_of_finrank_eq le_sup_left
          (by rw [finrank_span_singleton hu₁, hcu])
      rw [h1]; exact le_sup_right
    have hv_eq : V₂ ≤ V₁ := by
      have h1 : V₁ = V₁ ⊔ V₂ :=
        Submodule.eq_of_le_of_finrank_eq le_sup_left
          (by rw [finrank_span_singleton hv₁, hrv])
      rw [h1]; exact le_sup_right
    have hsp_le : Submodule.span F {outerRectMatrix u₁ v₁, outerRectMatrix u₂ v₂} ≤
        lineMatrixSubspace U₁ V₁ := by
      rw [Submodule.span_le]
      rintro M (rfl | rfl)
      · exact outerRectMatrix_mem_lineMatrixSubspace
          (Submodule.subset_span (Set.mem_singleton _))
          (Submodule.subset_span (Set.mem_singleton _))
      · exact outerRectMatrix_mem_lineMatrixSubspace
          (hu_eq (Submodule.subset_span (Set.mem_singleton _)))
          (hv_eq (Submodule.subset_span (Set.mem_singleton _)))
    have hle1 : Module.finrank F
        (Submodule.span F {outerRectMatrix u₁ v₁, outerRectMatrix u₂ v₂}) ≤ 1 := by
      refine (Submodule.finrank_mono hsp_le).trans ?_
      rw [lineMatrixSubspace_span_singleton hv₁]
      exact (finrank_span_le_card _).trans (by simp)
    omega
  omega

end RankOneSpan2Props

private lemma pair_set_eq_range {α : Type*} (x y : α) :
    ({x, y} : Set α) = Set.range ![x, y] := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

section RankOneSpan2Enumeration

variable {F : Type*} [Field F] [Fintype F]

/-- Step 3 of Appendix C (`\label{proof:CountingNbTrank2}`, lines 1971–1977): the number of
$2$-dimensional subspaces of $F^{m \times n}$ spanned by two rank-$1$ matrices with $2$-dimensional
column and row spaces satisfies $2 \cdot N_{(2,2)} = q^2 \binom{m}{1}_q \binom{n}{1}_q
\binom{m-1}{1}_q \binom{n-1}{1}_q$ for $m, n \ge 1$. -/
theorem natCard_sliceSpace_rankOnePair_two_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card {V : Submodule F (Matrix (Fin m) (Fin n) F) //
        IsRankOneSpan2 V ∧
          Module.finrank F (subspaceColSpace V) = 2 ∧
          Module.finrank F (subspaceRowSpace V) = 2} * 2 =
      Fintype.card F ^ 2 * qBinom (Fintype.card F) m 1 * qBinom (Fintype.card F) n 1 *
        qBinom (Fintype.card F) (m - 1) 1 * qBinom (Fintype.card F) (n - 1) 1 := by
  let LineM := {L : Submodule F (Fin m → F) // Module.finrank F L = 1}
  let LineN := {M : Submodule F (Fin n → F) // Module.finrank F M = 1}
  let Pair := {p : LineM × LineM // p.1 ≠ p.2} × {r : LineN × LineN // r.1 ≠ r.2}
  let Target := {V : Submodule F (Matrix (Fin m) (Fin n) F) //
    IsRankOneSpan2 V ∧
      Module.finrank F (subspaceColSpace V) = 2 ∧
      Module.finrank F (subspaceRowSpace V) = 2}
  have hPair_card : Nat.card Pair =
      Fintype.card F ^ 2 * qBinom (Fintype.card F) m 1 * qBinom (Fintype.card F) n 1 *
        qBinom (Fintype.card F) (m - 1) 1 * qBinom (Fintype.card F) (n - 1) 1 := by
    rw [Nat.card_prod, natCard_pair_ne, natCard_pair_ne,
      Submodule.natCard_finrank_eq (F := F) (V := Fin m → F) 1,
      Submodule.natCard_finrank_eq (F := F) (V := Fin n → F) 1,
      Nat.card_eq_fintype_card, Module.finrank_fin_fun, Module.finrank_fin_fun,
      qBinom_one_right_sub_one hm, qBinom_one_right_sub_one hn]
    ring
  have hpair_props : ∀ p : Pair,
      IsRankOneSpan2 (lineMatrixSubspace p.1.1.1.1 p.2.1.1.1 ⊔
        lineMatrixSubspace p.1.1.2.1 p.2.1.2.1) ∧
      Module.finrank F (subspaceColSpace (lineMatrixSubspace p.1.1.1.1 p.2.1.1.1 ⊔
        lineMatrixSubspace p.1.1.2.1 p.2.1.2.1)) = 2 ∧
      Module.finrank F (subspaceRowSpace (lineMatrixSubspace p.1.1.1.1 p.2.1.1.1 ⊔
        lineMatrixSubspace p.1.1.2.1 p.2.1.2.1)) = 2 ∧
      (∀ M : Matrix (Fin m) (Fin n) F,
        M ∈ lineMatrixSubspace p.1.1.1.1 p.2.1.1.1 ⊔
          lineMatrixSubspace p.1.1.2.1 p.2.1.2.1 → M.rank = 1 →
        (matColSpace M = p.1.1.1.1 ∧ matRowSpace M = p.2.1.1.1) ∨
        (matColSpace M = p.1.1.2.1 ∧ matRowSpace M = p.2.1.2.1)) := by
    rintro ⟨⟨⟨L₁, L₂⟩, hLne⟩, ⟨⟨M₁, M₂⟩, hMne⟩⟩
    obtain ⟨u₁, hu₁, hL₁⟩ := exists_span_singleton_of_finrank_eq_one L₁.2
    obtain ⟨u₂, hu₂, hL₂⟩ := exists_span_singleton_of_finrank_eq_one L₂.2
    obtain ⟨v₁, hv₁, hM₁⟩ := exists_span_singleton_of_finrank_eq_one M₁.2
    obtain ⟨v₂, hv₂, hM₂⟩ := exists_span_singleton_of_finrank_eq_one M₂.2
    have hLne' : F ∙ u₁ ≠ F ∙ u₂ := fun h ↦ hLne (Subtype.ext (hL₁.trans (h.trans hL₂.symm)))
    have hMne' : F ∙ v₁ ≠ F ∙ v₂ := fun h ↦ hMne (Subtype.ext (hM₁.trans (h.trans hM₂.symm)))
    have hu_li := linearIndependent_pair_of_finrank_eq_one_ne hu₁ hu₂ hLne'
    have hv_li := linearIndependent_pair_of_finrank_eq_one_ne hv₁ hv₂ hMne'
    let A₁ := outerRectMatrix u₁ v₁
    let A₂ := outerRectMatrix u₂ v₂
    have hA₁ : A₁.rank = 1 := rank_outerRectMatrix_eq_one hu₁ hv₁
    have hA₂ : A₂.rank = 1 := rank_outerRectMatrix_eq_one hu₂ hv₂
    have hV : lineMatrixSubspace L₁.1 M₁.1 ⊔ lineMatrixSubspace L₂.1 M₂.1 =
        Submodule.span F {A₁, A₂} := by
      rw [hL₁, hM₁, hL₂, hM₂, lineMatrixSubspace_span_singleton hv₁,
        lineMatrixSubspace_span_singleton hv₂, ← Submodule.span_union, Set.singleton_union]
    have hA_li : LinearIndependent F ![A₁, A₂] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg a ↦ ?_
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hg0 : g 0 = 0
      · have hg1 : g 1 = 0 := by
          by_contra h1
          have hrk : (g 1 • A₂).rank = 0 := by
            rw [← zero_add (g 1 • A₂), ← zero_smul F A₁, ← hg0, hg, Matrix.rank_zero]
          rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_iff_ne_zero.mpr h1), hA₂] at hrk; omega
        fin_cases a <;> assumption
      · by_cases hg1 : g 1 = 0
        · have hrk : (g 0 • A₁).rank = 0 := by
            rw [← add_zero (g 0 • A₁), ← zero_smul F A₂, ← hg1, hg, Matrix.rank_zero]
          rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_iff_ne_zero.mpr hg0), hA₁] at hrk; omega
        · have hrk := rank_linearCombination_eq_two hu_li hv_li hg0 hg1
          change (g 0 • A₁ + g 1 • A₂).rank = 2 at hrk
          rw [hg, Matrix.rank_zero] at hrk; omega
    have hdim2 : Module.finrank F (Submodule.span F {A₁, A₂}) = 2 := by
      rw [pair_set_eq_range A₁ A₂, finrank_span_eq_card hA_li, Fintype.card_fin]
    have hcol2 : Module.finrank F (subspaceColSpace (Submodule.span F {A₁, A₂})) = 2 := by
      rw [subspaceColSpace_span_pair, matColSpace_outerRectMatrix u₁ hv₁,
        matColSpace_outerRectMatrix u₂ hv₂, ← Submodule.span_union, Set.singleton_union,
        pair_set_eq_range u₁ u₂, finrank_span_eq_card hu_li, Fintype.card_fin]
    have hrow2 : Module.finrank F (subspaceRowSpace (Submodule.span F {A₁, A₂})) = 2 := by
      rw [subspaceRowSpace_span_pair, matRowSpace_outerRectMatrix hu₁ v₁,
        matRowSpace_outerRectMatrix hu₂ v₂, ← Submodule.span_union, Set.singleton_union,
        pair_set_eq_range v₁ v₂, finrank_span_eq_card hv_li, Fintype.card_fin]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hV]; exact ⟨hdim2, A₁, A₂, hA₁, hA₂, rfl⟩
    · rw [hV]; exact hcol2
    · rw [hV]; exact hrow2
    · rw [hV]
      intro M hM hMrank
      rw [Submodule.mem_span_pair] at hM
      rcases hM with ⟨c₁, c₂, rfl⟩
      by_cases hc₁ : c₁ = 0
      · have hc₂ : c₂ ≠ 0 := fun h ↦ by
          rw [hc₁, h, zero_smul, zero_smul, add_zero, Matrix.rank_zero] at hMrank; omega
        right
        rw [hc₁, zero_smul, zero_add, matColSpace_smul hc₂, matColSpace_outerRectMatrix u₂ hv₂,
          matRowSpace_smul hc₂, matRowSpace_outerRectMatrix hu₂ v₂]
        exact ⟨hL₂.symm, hM₂.symm⟩
      · by_cases hc₂ : c₂ = 0
        · left
          rw [hc₂, zero_smul, add_zero, matColSpace_smul hc₁, matColSpace_outerRectMatrix u₁ hv₁,
            matRowSpace_smul hc₁, matRowSpace_outerRectMatrix hu₁ v₁]
          exact ⟨hL₁.symm, hM₁.symm⟩
        · have hrk := rank_linearCombination_eq_two hu_li hv_li hc₁ hc₂
          change (c₁ • A₁ + c₂ • A₂).rank = 2 at hrk
          omega
  let Φ : Pair → Target := fun p ↦
    ⟨lineMatrixSubspace p.1.1.1.1 p.2.1.1.1 ⊔ lineMatrixSubspace p.1.1.2.1 p.2.1.2.1,
      (hpair_props p).1, (hpair_props p).2.1, (hpair_props p).2.2.1⟩
  let swap : Pair → Pair := fun p ↦
    (⟨(p.1.1.2, p.1.1.1), p.1.2.symm⟩, ⟨(p.2.1.2, p.2.1.1), p.2.2.symm⟩)
  rw [← hPair_card]
  symm
  refine natCard_eq_mul_of_fiber Φ 2 fun V₀ ↦ ?_
  have hsurj : ∃ p₀ : Pair, Φ p₀ = V₀ := by
    rcases V₀.2.1 with ⟨_, A₁, A₂, hA₁, hA₂, hV₀⟩
    obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix A₁).mp hA₁
    obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := (rank_eq_one_iff_exists_outerRectMatrix A₂).mp hA₂
    let L₁ : LineM := ⟨F ∙ u₁, finrank_span_singleton hu₁⟩
    let L₂ : LineM := ⟨F ∙ u₂, finrank_span_singleton hu₂⟩
    let M₁ : LineN := ⟨F ∙ v₁, finrank_span_singleton hv₁⟩
    let M₂ : LineN := ⟨F ∙ v₂, finrank_span_singleton hv₂⟩
    have hLne : L₁ ≠ L₂ := fun h ↦ by
      have hu : F ∙ u₁ = F ∙ u₂ := congrArg Subtype.val h
      have hcol := V₀.2.2.1
      rw [hV₀, subspaceColSpace_span_pair, matColSpace_outerRectMatrix u₁ hv₁,
        matColSpace_outerRectMatrix u₂ hv₂, ← hu, sup_idem,
        finrank_span_singleton hu₁] at hcol
      omega
    have hMne : M₁ ≠ M₂ := fun h ↦ by
      have hv : F ∙ v₁ = F ∙ v₂ := congrArg Subtype.val h
      have hrow := V₀.2.2.2
      rw [hV₀, subspaceRowSpace_span_pair, matRowSpace_outerRectMatrix hu₁ v₁,
        matRowSpace_outerRectMatrix hu₂ v₂, ← hv, sup_idem,
        finrank_span_singleton hv₁] at hrow
      omega
    refine ⟨(⟨(L₁, L₂), hLne⟩, ⟨(M₁, M₂), hMne⟩), Subtype.ext ?_⟩
    change lineMatrixSubspace (F ∙ u₁) (F ∙ v₁) ⊔ lineMatrixSubspace (F ∙ u₂) (F ∙ v₂) = V₀.1
    rw [lineMatrixSubspace_span_singleton hv₁, lineMatrixSubspace_span_singleton hv₂,
      ← Submodule.span_union, Set.singleton_union, ← hV₀]
  obtain ⟨p₀, hp₀⟩ := hsurj
  have hswap_eq : Φ (swap p₀) = V₀ := by
    rw [← hp₀]; exact Subtype.ext (sup_comm _ _)
  have hswap_ne : swap p₀ ≠ p₀ := fun h ↦ p₀.1.2 (congrArg (fun x ↦ x.1.1.1) h).symm
  have hfiber_dich : ∀ p : Pair, Φ p = V₀ → p = p₀ ∨ p = swap p₀ := by
    intro p hp
    have hmem_pair : ∀ (L : LineM) (M : LineN),
        lineMatrixSubspace L.1 M.1 ≤ (Φ p₀).1 →
        (L.1 = p₀.1.1.1.1 ∧ M.1 = p₀.2.1.1.1) ∨
        (L.1 = p₀.1.1.2.1 ∧ M.1 = p₀.2.1.2.1) := fun L M hle ↦ by
      obtain ⟨u, hu, hL⟩ := exists_span_singleton_of_finrank_eq_one L.2
      obtain ⟨v, hv, hM⟩ := exists_span_singleton_of_finrank_eq_one M.2
      have hB_mem : outerRectMatrix u v ∈ (Φ p₀).1 := hle (by
        rw [hL, hM]; exact outerRectMatrix_mem_lineMatrixSubspace
          (Submodule.subset_span (Set.mem_singleton _))
          (Submodule.subset_span (Set.mem_singleton _)))
      have hB_rk : (outerRectMatrix u v).rank = 1 := rank_outerRectMatrix_eq_one hu hv
      have hres := (hpair_props p₀).2.2.2 (outerRectMatrix u v) hB_mem hB_rk
      rw [matColSpace_outerRectMatrix u hv, matRowSpace_outerRectMatrix hu v, ← hL, ← hM] at hres
      exact hres
    have h1 := hmem_pair p.1.1.1 p.2.1.1 (by
      rw [← congrArg Subtype.val (hp.trans hp₀.symm)]; exact le_sup_left)
    have h2 := hmem_pair p.1.1.2 p.2.1.2 (by
      rw [← congrArg Subtype.val (hp.trans hp₀.symm)]; exact le_sup_right)
    rcases h1 with ⟨hL1, hM1⟩ | ⟨hL1, hM1⟩ <;> rcases h2 with ⟨hL2, hM2⟩ | ⟨hL2, hM2⟩
    · exact absurd (Subtype.ext (hL1.trans hL2.symm)) p.1.2
    · left
      rcases p with ⟨⟨⟨a₁, a₂⟩, _⟩, ⟨⟨b₁, b₂⟩, _⟩⟩
      rcases p₀ with ⟨⟨⟨c₁, c₂⟩, _⟩, ⟨⟨d₁, d₂⟩, _⟩⟩
      simp only at hL1 hM1 hL2 hM2
      congr 1 <;>
        exact Subtype.ext
          (Prod.ext (Subtype.ext (by assumption)) (Subtype.ext (by assumption)))
    · right
      rcases p with ⟨⟨⟨a₁, a₂⟩, _⟩, ⟨⟨b₁, b₂⟩, _⟩⟩
      rcases p₀ with ⟨⟨⟨c₁, c₂⟩, _⟩, ⟨⟨d₁, d₂⟩, _⟩⟩
      simp only [swap] at hL1 hM1 hL2 hM2 ⊢
      congr 1 <;>
        exact Subtype.ext
          (Prod.ext (Subtype.ext (by assumption)) (Subtype.ext (by assumption)))
    · exact absurd (Subtype.ext (hL1.trans hL2.symm)) p.1.2
  have heq2 : Nat.card {p : Pair // Φ p = V₀} = Nat.card (Fin 2) := by
    refine (Nat.card_congr (α := Fin 2) (β := {p : Pair // Φ p = V₀})
      { toFun := fun i ↦ if i = 0 then ⟨p₀, hp₀⟩ else ⟨swap p₀, hswap_eq⟩
        invFun := fun p ↦ if p.1 = p₀ then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hswap_ne]
        right_inv := fun ⟨p, hp⟩ ↦ by
          rcases hfiber_dich p hp with rfl | rfl
          · simp
          · simp [hswap_ne] }).symm
  rw [heq2, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Step 4 of Appendix C (`\label{proof:CountingNbTrank2}`, lines 1978–1986): the number of
$2$-dimensional subspaces of $F^{m \times n}$ spanned by two rank-$1$ matrices with $2$-dimensional
column space and $1$-dimensional row space equals $\binom{m}{2}_q \binom{n}{1}_q$. -/
theorem natCard_sliceSpace_rankOnePair_two_one (m n : ℕ) :
    Nat.card {V : Submodule F (Matrix (Fin m) (Fin n) F) //
        IsRankOneSpan2 V ∧
          Module.finrank F (subspaceColSpace V) = 2 ∧
          Module.finrank F (subspaceRowSpace V) = 1} =
      qBinom (Fintype.card F) m 2 * qBinom (Fintype.card F) n 1 := by
  let Target := {V : Submodule F (Matrix (Fin m) (Fin n) F) //
    IsRankOneSpan2 V ∧
      Module.finrank F (subspaceColSpace V) = 2 ∧
      Module.finrank F (subspaceRowSpace V) = 1}
  let PM := {P : Submodule F (Fin m → F) // Module.finrank F P = 2} ×
    {M : Submodule F (Fin n → F) // Module.finrank F M = 1}
  have hbuild : ∀ (P : {P : Submodule F (Fin m → F) // Module.finrank F P = 2})
      (M : {M : Submodule F (Fin n → F) // Module.finrank F M = 1}),
      IsRankOneSpan2 (lineMatrixSubspace P.1 M.1) ∧
      Module.finrank F (subspaceColSpace (lineMatrixSubspace P.1 M.1)) = 2 ∧
      Module.finrank F (subspaceRowSpace (lineMatrixSubspace P.1 M.1)) = 1 := by
    intro P M
    obtain ⟨v, hv, hM⟩ := exists_span_singleton_of_finrank_eq_one M.2
    let bP := Module.finBasisOfFinrankEq F P.1 P.2
    let u₁ : Fin m → F := (bP 0).1
    let u₂ : Fin m → F := (bP 1).1
    have hu₁ : u₁ ≠ 0 := Subtype.coe_ne_coe.mpr (bP.ne_zero 0)
    have hu₂ : u₂ ≠ 0 := Subtype.coe_ne_coe.mpr (bP.ne_zero 1)
    let A₁ := outerRectMatrix u₁ v
    let A₂ := outerRectMatrix u₂ v
    have hA₁ : A₁.rank = 1 := rank_outerRectMatrix_eq_one hu₁ hv
    have hA₂ : A₂.rank = 1 := rank_outerRectMatrix_eq_one hu₂ hv
    have hspP : (F ∙ u₁) ⊔ (F ∙ u₂) = P.1 := by
      refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bP 0).2))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bP 1).2))) ?_
      intro x hx
      have hrep := bP.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_two] at hrep
      have hx_eq : x = bP.repr ⟨x, hx⟩ 0 • u₁ + bP.repr ⟨x, hx⟩ 1 • u₂ :=
        (congrArg Subtype.val hrep).symm
      rw [hx_eq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
        (Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    have hV_eq : lineMatrixSubspace P.1 M.1 = Submodule.span F {A₁, A₂} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · intro A hA
        rw [mem_lineMatrixSubspace, hM] at hA
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
        change v j₀ ≠ 0 at hj₀
        let u : Fin m → F := (v j₀)⁻¹ • A.col j₀
        have hj₀_mem : A.col j₀ ∈ matColSpace A := by
          rw [matColSpace_def]; exact Submodule.subset_span ⟨j₀, rfl⟩
        have huP : u ∈ P.1 := Submodule.smul_mem P.1 _ (hA.1 hj₀_mem)
        have hAu : A = outerRectMatrix u v := by
          ext i j
          have hi_mem : A.row i ∈ matRowSpace A := by
            rw [matRowSpace_def]; exact Submodule.subset_span ⟨i, rfl⟩
          have hrow : A.row i ∈ F ∙ v := hA.2 hi_mem
          rcases Submodule.mem_span_singleton.mp hrow with ⟨c, hc⟩
          have hj₀_val : A i j₀ = c * v j₀ := by
            have := congr_fun hc j₀; simpa [smul_eq_mul] using this.symm
          have hj_val : A i j = c * v j := by
            have := congr_fun hc j; simpa [smul_eq_mul] using this.symm
          rw [outerRectMatrix_apply]
          simp only [u, Pi.smul_apply, smul_eq_mul]
          change A i j = (v j₀)⁻¹ * A i j₀ * v j
          rw [hj₀_val, hj_val, mul_comm c (v j₀), ← mul_assoc, inv_mul_cancel₀ hj₀, one_mul]
        have hrep := bP.sum_repr ⟨u, huP⟩
        rw [Fin.sum_univ_two] at hrep
        have hu_eq : u = bP.repr ⟨u, huP⟩ 0 • u₁ + bP.repr ⟨u, huP⟩ 1 • u₂ :=
          (congrArg Subtype.val hrep).symm
        have hA_comb : A = bP.repr ⟨u, huP⟩ 0 • A₁ + bP.repr ⟨u, huP⟩ 1 • A₂ := by
          conv_lhs => rw [hAu, hu_eq]
          ext i j; simp [A₁, A₂, outerRectMatrix_apply]; ring
        rw [hA_comb]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rintro M' (rfl | rfl)
        · exact outerRectMatrix_mem_lineMatrixSubspace (bP 0).2
            (by rw [hM]; exact Submodule.subset_span (Set.mem_singleton _))
        · exact outerRectMatrix_mem_lineMatrixSubspace (bP 1).2
            (by rw [hM]; exact Submodule.subset_span (Set.mem_singleton _))
    have hdim2 : Module.finrank F (lineMatrixSubspace P.1 M.1) = 2 := by
      rw [hM, ← (lineMatrixSubspace_eq_equiv P.1 hv).finrank_eq, P.2]
    refine ⟨⟨hdim2, A₁, A₂, hA₁, hA₂, hV_eq⟩, ?_, ?_⟩
    · rw [hV_eq, subspaceColSpace_span_pair, matColSpace_outerRectMatrix u₁ hv,
        matColSpace_outerRectMatrix u₂ hv, hspP, P.2]
    · rw [hV_eq, subspaceRowSpace_span_pair, matRowSpace_outerRectMatrix hu₁ v,
        matRowSpace_outerRectMatrix hu₂ v, sup_idem, ← hM, M.2]
  have hcol_row_eq : ∀ (P : {P : Submodule F (Fin m → F) // Module.finrank F P = 2})
      (M : {M : Submodule F (Fin n → F) // Module.finrank F M = 1}),
      subspaceColSpace (lineMatrixSubspace P.1 M.1) = P.1 ∧
      subspaceRowSpace (lineMatrixSubspace P.1 M.1) = M.1 := by
    intro P M
    obtain ⟨v, hv, hM⟩ := exists_span_singleton_of_finrank_eq_one M.2
    let bP := Module.finBasisOfFinrankEq F P.1 P.2
    let u₁ : Fin m → F := (bP 0).1
    let u₂ : Fin m → F := (bP 1).1
    have hu₁ : u₁ ≠ 0 := Subtype.coe_ne_coe.mpr (bP.ne_zero 0)
    have hcol_le : subspaceColSpace (lineMatrixSubspace P.1 M.1) ≤ P.1 := by
      rw [subspaceColSpace_def]
      exact iSup₂_le fun A hA ↦ ((mem_lineMatrixSubspace _ _ _).mp hA).1
    have hrow_le : subspaceRowSpace (lineMatrixSubspace P.1 M.1) ≤ M.1 := by
      rw [subspaceRowSpace_def]
      exact iSup₂_le fun A hA ↦ ((mem_lineMatrixSubspace _ _ _).mp hA).2
    have hcol_ge : P.1 ≤ subspaceColSpace (lineMatrixSubspace P.1 M.1) := by
      rw [subspaceColSpace_def]
      intro x hx
      have hrep := bP.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_two] at hrep
      have hx_eq : x = bP.repr ⟨x, hx⟩ 0 • u₁ + bP.repr ⟨x, hx⟩ 1 • u₂ :=
        (congrArg Subtype.val hrep).symm
      have hu₁_mem : u₁ ∈ ⨆ A ∈ lineMatrixSubspace P.1 M.1, matColSpace A := by
        have hu₁_col : u₁ ∈ matColSpace (outerRectMatrix u₁ v) := by
          rw [matColSpace_outerRectMatrix u₁ hv]
          exact Submodule.subset_span (Set.mem_singleton _)
        exact le_iSup₂ (f := fun A _ ↦ matColSpace A) (outerRectMatrix u₁ v)
          (outerRectMatrix_mem_lineMatrixSubspace (bP 0).2
            (by rw [hM]; exact Submodule.subset_span (Set.mem_singleton _)))
          hu₁_col
      have hu₂_mem : u₂ ∈ ⨆ A ∈ lineMatrixSubspace P.1 M.1, matColSpace A := by
        have hu₂_col : u₂ ∈ matColSpace (outerRectMatrix u₂ v) := by
          rw [matColSpace_outerRectMatrix u₂ hv]
          exact Submodule.subset_span (Set.mem_singleton _)
        exact le_iSup₂ (f := fun A _ ↦ matColSpace A) (outerRectMatrix u₂ v)
          (outerRectMatrix_mem_lineMatrixSubspace (bP 1).2
            (by rw [hM]; exact Submodule.subset_span (Set.mem_singleton _)))
          hu₂_col
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu₁_mem) (Submodule.smul_mem _ _ hu₂_mem)
    have hrow_ge : M.1 ≤ subspaceRowSpace (lineMatrixSubspace P.1 M.1) := by
      rw [subspaceRowSpace_def, hM, Submodule.span_singleton_le_iff_mem]
      have hv_row : v ∈ matRowSpace (outerRectMatrix u₁ v) := by
        rw [matRowSpace_outerRectMatrix hu₁ v]
        exact Submodule.subset_span (Set.mem_singleton _)
      exact le_iSup₂ (f := fun A _ ↦ matRowSpace A) (outerRectMatrix u₁ v)
        (outerRectMatrix_mem_lineMatrixSubspace (bP 0).2
          (Submodule.subset_span (Set.mem_singleton _)))
        hv_row
    exact ⟨le_antisymm hcol_le hcol_ge, le_antisymm hrow_le hrow_ge⟩
  let e : Target ≃ PM :=
    { toFun := fun V ↦ (⟨subspaceColSpace V.1, V.2.2.1⟩, ⟨subspaceRowSpace V.1, V.2.2.2⟩)
      invFun := fun p ↦ ⟨lineMatrixSubspace p.1.1 p.2.1, hbuild p.1 p.2⟩
      left_inv := fun V ↦ Subtype.ext (by
        have hle : V.1 ≤ lineMatrixSubspace (subspaceColSpace V.1) (subspaceRowSpace V.1) :=
          fun A hA ↦ (mem_lineMatrixSubspace _ _ _).mpr
            ⟨by rw [subspaceColSpace_def]
                exact le_iSup₂ (f := fun X _ ↦ matColSpace X) A hA,
              by rw [subspaceRowSpace_def]
                 exact le_iSup₂ (f := fun X _ ↦ matRowSpace X) A hA⟩
        have hdim := (hbuild ⟨subspaceColSpace V.1, V.2.2.1⟩ ⟨subspaceRowSpace V.1, V.2.2.2⟩).1.1
        exact (Submodule.eq_of_le_of_finrank_eq hle (V.2.1.1.trans hdim.symm)).symm)
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (hcol_row_eq p.1 p.2).1)
        (Subtype.ext (hcol_row_eq p.1 p.2).2) }
  rw [Nat.card_congr e, Nat.card_prod,
    Submodule.natCard_finrank_eq (F := F) (V := Fin m → F) 2,
    Submodule.natCard_finrank_eq (F := F) (V := Fin n → F) 1,
    Nat.card_eq_fintype_card, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- Step 5 of Appendix C (`\label{proof:CountingNbTrank2}`, lines 1987–1993): the number of
$2$-dimensional subspaces of $F^{m \times n}$ spanned by two rank-$1$ matrices with $1$-dimensional
column space and $2$-dimensional row space equals $\binom{m}{1}_q \binom{n}{2}_q$. -/
theorem natCard_sliceSpace_rankOnePair_one_two (m n : ℕ) :
    Nat.card {V : Submodule F (Matrix (Fin m) (Fin n) F) //
        IsRankOneSpan2 V ∧
          Module.finrank F (subspaceColSpace V) = 1 ∧
          Module.finrank F (subspaceRowSpace V) = 2} =
      qBinom (Fintype.card F) m 1 * qBinom (Fintype.card F) n 2 := by
  let T : Matrix (Fin m) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin m) F :=
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun _ _ ↦ rfl }
  let T' : Matrix (Fin n) (Fin m) F ≃ₗ[F] Matrix (Fin m) (Fin n) F := T.symm
  have hT_lin : ∀ A : Matrix (Fin m) (Fin n) F, T.toLinearMap A = Aᵀ := fun _ ↦ rfl
  have hT'_lin : ∀ B : Matrix (Fin n) (Fin m) F, T'.toLinearMap B = Bᵀ := fun _ ↦ rfl
  have hcol_T : ∀ A : Matrix (Fin m) (Fin n) F, matColSpace Aᵀ = matRowSpace A := by
    intro A; rw [matColSpace_def, matRowSpace_def]; rfl
  have hrow_T : ∀ A : Matrix (Fin m) (Fin n) F, matRowSpace Aᵀ = matColSpace A := by
    intro A; rw [matRowSpace_def, matColSpace_def]; rfl
  have hsubCol_T : ∀ V : Submodule F (Matrix (Fin m) (Fin n) F),
      subspaceColSpace (V.map T.toLinearMap) = subspaceRowSpace V := by
    intro V
    rw [subspaceColSpace_def, subspaceRowSpace_def]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · rintro _ ⟨A, hA, rfl⟩
      rw [hT_lin, hcol_T A]; exact le_iSup₂ (f := fun X _ ↦ matRowSpace X) A hA
    · intro A hA
      rw [← hcol_T A, ← hT_lin A]
      exact le_iSup₂ (f := fun X _ ↦ matColSpace X) (T.toLinearMap A)
        (Submodule.mem_map_of_mem hA)
  have hsubRow_T : ∀ V : Submodule F (Matrix (Fin m) (Fin n) F),
      subspaceRowSpace (V.map T.toLinearMap) = subspaceColSpace V := by
    intro V
    rw [subspaceRowSpace_def, subspaceColSpace_def]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · rintro _ ⟨A, hA, rfl⟩
      rw [hT_lin, hrow_T A]; exact le_iSup₂ (f := fun X _ ↦ matColSpace X) A hA
    · intro A hA
      rw [← hrow_T A, ← hT_lin A]
      exact le_iSup₂ (f := fun X _ ↦ matRowSpace X) (T.toLinearMap A)
        (Submodule.mem_map_of_mem hA)
  have hisRank_T : ∀ V : Submodule F (Matrix (Fin m) (Fin n) F),
      IsRankOneSpan2 V → IsRankOneSpan2 (V.map T.toLinearMap) := by
    rintro V ⟨hdim, A₁, A₂, hA₁, hA₂, rfl⟩
    refine ⟨?_, T.toLinearMap A₁, T.toLinearMap A₂, ?_, ?_, ?_⟩
    · rw [(Submodule.equivMapOfInjective _ T.injective _).symm.finrank_eq, hdim]
    · rw [hT_lin, Matrix.rank_transpose, hA₁]
    · rw [hT_lin, Matrix.rank_transpose, hA₂]
    · rw [Submodule.map_span, Set.image_pair]
  have hisRank_T' : ∀ W : Submodule F (Matrix (Fin n) (Fin m) F),
      IsRankOneSpan2 W → IsRankOneSpan2 (W.map T'.toLinearMap) := by
    rintro W ⟨hdim, B₁, B₂, hB₁, hB₂, rfl⟩
    refine ⟨?_, T'.toLinearMap B₁, T'.toLinearMap B₂, ?_, ?_, ?_⟩
    · rw [(Submodule.equivMapOfInjective _ T'.injective _).symm.finrank_eq, hdim]
    · rw [hT'_lin, Matrix.rank_transpose, hB₁]
    · rw [hT'_lin, Matrix.rank_transpose, hB₂]
    · rw [Submodule.map_span, Set.image_pair]
  have hmap_comp : ∀ V : Submodule F (Matrix (Fin m) (Fin n) F),
      (V.map T.toLinearMap).map T'.toLinearMap = V := by
    intro V; ext A
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, T', T]
    exact ⟨fun ⟨_, ⟨B, hB, rfl⟩, h⟩ ↦ by simpa [Matrix.transpose_transpose] using h ▸ hB,
      fun hA ↦ ⟨Aᵀ, ⟨A, hA, rfl⟩, Matrix.transpose_transpose A⟩⟩
  have hmap_comp' : ∀ W : Submodule F (Matrix (Fin n) (Fin m) F),
      (W.map T'.toLinearMap).map T.toLinearMap = W := by
    intro W; ext B
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, T', T]
    exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, h⟩ ↦ by simpa [Matrix.transpose_transpose] using h ▸ hA,
      fun hB ↦ ⟨Bᵀ, ⟨B, hB, rfl⟩, Matrix.transpose_transpose B⟩⟩
  let e :
      {V : Submodule F (Matrix (Fin m) (Fin n) F) //
        IsRankOneSpan2 V ∧
          Module.finrank F (subspaceColSpace V) = 1 ∧
          Module.finrank F (subspaceRowSpace V) = 2} ≃
      {W : Submodule F (Matrix (Fin n) (Fin m) F) //
        IsRankOneSpan2 W ∧
          Module.finrank F (subspaceColSpace W) = 2 ∧
          Module.finrank F (subspaceRowSpace W) = 1} :=
    { toFun := fun V ↦ ⟨V.1.map T.toLinearMap, hisRank_T V.1 V.2.1,
        by rw [hsubCol_T, V.2.2.2], by rw [hsubRow_T, V.2.2.1]⟩
      invFun := fun W ↦ ⟨W.1.map T'.toLinearMap, hisRank_T' W.1 W.2.1,
        by
          have hW : W.1 = (W.1.map T'.toLinearMap).map T.toLinearMap := (hmap_comp' W.1).symm
          have h := W.2.2.2
          rw [hW, hsubRow_T] at h; exact h,
        by
          have hW : W.1 = (W.1.map T'.toLinearMap).map T.toLinearMap := (hmap_comp' W.1).symm
          have h := W.2.2.1
          rw [hW, hsubCol_T] at h; exact h⟩
      left_inv := fun V ↦ Subtype.ext (hmap_comp V.1)
      right_inv := fun W ↦ Subtype.ext (hmap_comp' W.1) }
  rw [Nat.card_congr e, natCard_sliceSpace_rankOnePair_two_one, mul_comm]

end RankOneSpan2Enumeration

/-! ### Lemma 5.1, Equation (17), and Roth-Code Dimension Bounds (§5.1) -/

section Lemma5_1AndEq14

variable {F : Type*} [Field F] [Fintype F]

private lemma rankCount_two_two_rat {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (Matrix.rankCount q k 2 2 : ℚ) = ((q : ℚ) ^ k - 1) * ((q : ℚ) ^ k - (q : ℚ)) := by
  rw [Matrix.rankCount_rat_eq_prod_div hq, Finset.prod_range_succ, Finset.prod_range_one]
  have hq1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have h21 : (q : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    nlinarith
  have h2q : (q : ℚ) ^ 2 - (q : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    nlinarith
  field_simp

private lemma rankCount_one_one_rat {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (Matrix.rankCount q k 1 1 : ℚ) = (q : ℚ) ^ k - 1 := by
  rw [Matrix.rankCount_rat_eq_prod_div hq, Finset.prod_range_one]
  have hq1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  field_simp

private lemma alg_rectTensorRank_eq_two {q A B C : ℚ}
    (hq0 : q ≠ 0) (hqm1 : q - 1 ≠ 0) (hqp1 : q + 1 ≠ 0) :
    ((q * B - 1) * (B - 1) / ((q - 1) * (q ^ 2 - 1))) *
        ((q * C - 1) * (C - 1) / ((q - 1) * (q ^ 2 - 1))) *
        q * (q ^ 2 - 1) * (q * A - 1) +
      (q ^ 2 * ((q * B - 1) / (q - 1)) * ((q * C - 1) / (q - 1)) *
          ((B - 1) / (q - 1)) * ((C - 1) / (q - 1)) / 2 +
        (((q * B - 1) * (B - 1) / ((q - 1) * (q ^ 2 - 1))) * ((q * C - 1) / (q - 1)) +
          ((q * B - 1) / (q - 1)) * ((q * C - 1) * (C - 1) / ((q - 1) * (q ^ 2 - 1))))) *
        ((q * A - 1) * (q * A - q)) =
      q * (q * C - 1) * (q * B - 1) * (q * A - 1) / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
        ((C - 1) * (B - 1) * (A - 1) * q ^ 2 * (q + 1) / 2 +
          (q - 1) * ((q ^ 2 * (C * B) + q ^ 2 * (A * C) + q ^ 2 * (A * B)) / q ^ 2 -
            2 * (q * A + q * B + q * C) / q + 3)) := by
  have hqsq_fac : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
  have hqsq : q ^ 2 - 1 ≠ 0 := hqsq_fac ▸ mul_ne_zero hqm1 hqp1
  have h1 :
      ((q * B - 1) * (B - 1) / ((q - 1) * (q ^ 2 - 1))) *
          ((q * C - 1) * (C - 1) / ((q - 1) * (q ^ 2 - 1))) *
          q * (q ^ 2 - 1) * (q * A - 1) =
        q * (q * C - 1) * (q * B - 1) * (q * A - 1) / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
          ((q - 1) * ((B - 1) * (C - 1))) := by
    field_simp
  have h2 :
      (q ^ 2 * ((q * B - 1) / (q - 1)) * ((q * C - 1) / (q - 1)) *
          ((B - 1) / (q - 1)) * ((C - 1) / (q - 1)) / 2) *
          ((q * A - 1) * (q * A - q)) =
        q * (q * C - 1) * (q * B - 1) * (q * A - 1) / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
          ((C - 1) * (B - 1) * (A - 1) * q ^ 2 * (q + 1) / 2) := by
    rw [hqsq_fac]; field_simp
  have h3 :
      (((q * B - 1) * (B - 1) / ((q - 1) * (q ^ 2 - 1))) * ((q * C - 1) / (q - 1)) +
          ((q * B - 1) / (q - 1)) * ((q * C - 1) * (C - 1) / ((q - 1) * (q ^ 2 - 1)))) *
          ((q * A - 1) * (q * A - q)) =
        q * (q * C - 1) * (q * B - 1) * (q * A - 1) / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
          ((q - 1) * ((A - 1) * ((B - 1) + (C - 1)))) := by
    field_simp
  have h4 :
      (q ^ 2 * (C * B) + q ^ 2 * (A * C) + q ^ 2 * (A * B)) / q ^ 2 -
          2 * (q * A + q * B + q * C) / q + 3 =
        (B - 1) * (C - 1) + (A - 1) * ((B - 1) + (C - 1)) := by
    field_simp; ring
  rw [add_mul, h1, h2, h3, h4]
  ring

private lemma alg_tensorRank3_le_two {q A : ℚ} (hq0 : q ≠ 0) :
    (q * A - 1) ^ 3 / (q - 1) ^ 2 + 1 +
      q * (q * A - 1) * (q * A - 1) * (q * A - 1) / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
        ((A - 1) * (A - 1) * (A - 1) * q ^ 2 * (q + 1) / 2 +
          (q - 1) * ((q ^ 2 * A ^ 2 + q ^ 2 * A ^ 2 + q ^ 2 * A ^ 2) / q ^ 2 -
            2 * (q * A + q * A + q * A) / q + 3)) =
      q * (q * A - 1) ^ 3 * (A - 1) ^ 2 / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
        ((1 / 2 : ℚ) * q ^ 2 * (q + 1) * (A - 1) + 3 * (q - 1)) +
        (q * A - 1) ^ 3 / (q - 1) ^ 2 + 1 := by
  have hmid :
      (q ^ 2 * A ^ 2 + q ^ 2 * A ^ 2 + q ^ 2 * A ^ 2) / q ^ 2 -
          2 * (q * A + q * A + q * A) / q + 3 =
        3 * (A - 1) ^ 2 := by
    field_simp; ring
  rw [hmid]
  ring

/-- **Lemma 5.1 (`\label{lemma:CountingNbTrank2}`, lines 1366–1369)**: for $k, m, n \ge 2$, the
number of rectangular $3$-tensors in $F^k \otimes F^m \otimes F^n$ of tensor-rank $2$ equals
$$\frac{q(q^n-1)(q^m-1)(q^k-1)}{(q-1)^3(q^2-1)}
\left(\frac{(q^{n-1}-1)(q^{m-1}-1)(q^{k-1}-1)q^2(q+1)}{2} +
(q-1)\left(\frac{q^{n+m}+q^{k+n}+q^{k+m}}{q^2} - 2\frac{q^k+q^m+q^n}{q} + 3\right)\right).$$ -/
theorem natCard_rectTensorRank_eq_two {k m n : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Nat.card {Γ : Tensor3Rect k m n F // rectTensorRank Γ = 2} : ℚ) =
      let q : ℚ := Fintype.card F
      q * (q ^ n - 1) * (q ^ m - 1) * (q ^ k - 1) / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
        ((q ^ (n - 1) - 1) * (q ^ (m - 1) - 1) * (q ^ (k - 1) - 1) * q ^ 2 * (q + 1) / 2 +
          (q - 1) * ((q ^ (n + m) + q ^ (k + n) + q ^ (k + m)) / q ^ 2 -
            2 * (q ^ k + q ^ m + q ^ n) / q + 3)) := by
  dsimp only
  let P₁ : Submodule F (Matrix (Fin m) (Fin n) F) → Prop :=
    fun V ↦ Module.finrank F V = 1 ∧ ∃ B, V = F ∙ B ∧ B.rank = 2
  let P₂ : Submodule F (Matrix (Fin m) (Fin n) F) → Prop := IsRankOneSpan2
  have hiff : ∀ Γ : Tensor3Rect k m n F,
      rectTensorRank Γ = 2 ↔ P₁ (rectSliceSpace Γ) ∨ P₂ (rectSliceSpace Γ) :=
    fun Γ ↦ rectTensorRank_eq_two_iff Γ
  have hpartΓ : Nat.card {Γ : Tensor3Rect k m n F // rectTensorRank Γ = 2} =
      Nat.card {Γ : Tensor3Rect k m n F // P₁ (rectSliceSpace Γ)} +
      Nat.card {Γ : Tensor3Rect k m n F // P₂ (rectSliceSpace Γ)} := by
    have hdisj : ∀ Γ : Tensor3Rect k m n F, ¬ (P₁ (rectSliceSpace Γ) ∧ P₂ (rectSliceSpace Γ)) :=
      fun _ ⟨h1, h2⟩ ↦ by have := h1.1.symm.trans h2.1; omega
    calc Nat.card {Γ : Tensor3Rect k m n F // rectTensorRank Γ = 2}
        = Nat.card {Γ : Tensor3Rect k m n F // P₁ (rectSliceSpace Γ) ∨ P₂ (rectSliceSpace Γ)} :=
          Nat.card_congr
            { toFun := fun Γ ↦ ⟨Γ.1, (hiff Γ.1).mp Γ.2⟩
              invFun := fun Γ ↦ ⟨Γ.1, (hiff Γ.1).mpr Γ.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
      _ = _ := natCard_subtype_or _ _ hdisj
  rw [hpartΓ, fiberCount_rectSliceSpace P₁ 1 (fun _ h ↦ h.1),
    fiberCount_rectSliceSpace P₂ 2 (fun _ h ↦ h.1)]
  let T22 : Submodule F (Matrix (Fin m) (Fin n) F) → Prop :=
    fun V ↦ P₂ V ∧ Module.finrank F (subspaceColSpace V) = 2 ∧
      Module.finrank F (subspaceRowSpace V) = 2
  let T21 : Submodule F (Matrix (Fin m) (Fin n) F) → Prop :=
    fun V ↦ P₂ V ∧ Module.finrank F (subspaceColSpace V) = 2 ∧
      Module.finrank F (subspaceRowSpace V) = 1
  let T12 : Submodule F (Matrix (Fin m) (Fin n) F) → Prop :=
    fun V ↦ P₂ V ∧ Module.finrank F (subspaceColSpace V) = 1 ∧
      Module.finrank F (subspaceRowSpace V) = 2
  have hpartV : Nat.card {V // P₂ V} =
      Nat.card {V // T22 V} + (Nat.card {V // T21 V} + Nat.card {V // T12 V}) := by
    have hd1 : ∀ V, ¬ (T22 V ∧ (T21 V ∨ T12 V)) := by
      rintro V ⟨h1, h2 | h2⟩ <;> omega
    have hd2 : ∀ V, ¬ (T21 V ∧ T12 V) := fun _ ⟨h1, h2⟩ ↦ by omega
    calc Nat.card {V // P₂ V}
        = Nat.card {V // T22 V ∨ (T21 V ∨ T12 V)} :=
          Nat.card_congr
            { toFun := fun V ↦ ⟨V.1, by
                rcases finrank_subspaceCol_row_of_isRankOneSpan2 V.2 with
                  ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
                · exact Or.inl ⟨V.2, hc, hr⟩
                · exact Or.inr (Or.inl ⟨V.2, hc, hr⟩)
                · exact Or.inr (Or.inr ⟨V.2, hc, hr⟩)⟩
              invFun := fun V ↦ ⟨V.1, by rcases V.2 with h | h | h <;> exact h.1⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
      _ = Nat.card {V // T22 V} + Nat.card {V // T21 V ∨ T12 V} := natCard_subtype_or _ _ hd1
      _ = _ := by rw [natCard_subtype_or _ _ hd2]
  have h22 := natCard_sliceSpace_rankOnePair_two_two (F := F) (by omega : 1 ≤ m) (by omega : 1 ≤ n)
  have h21 := natCard_sliceSpace_rankOnePair_two_one (F := F) m n
  have h12 := natCard_sliceSpace_rankOnePair_one_two (F := F) m n
  have hp1 := natCard_sliceSpace_finrank_one_rank_two (F := F) m n
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h22_rat : (Nat.card {V // T22 V} : ℚ) =
      (Fintype.card F : ℚ) ^ 2 * ((qBinom (Fintype.card F) m 1 : ℕ) : ℚ) *
        ((qBinom (Fintype.card F) n 1 : ℕ) : ℚ) * ((qBinom (Fintype.card F) (m - 1) 1 : ℕ) : ℚ) *
        ((qBinom (Fintype.card F) (n - 1) 1 : ℕ) : ℚ) / 2 := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) h22
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mpr hcast
  have hp1_rat : (Nat.card {V // P₁ V} : ℚ) =
      ((qBinom (Fintype.card F) m 2 : ℕ) : ℚ) * ((qBinom (Fintype.card F) n 2 : ℕ) : ℚ) *
        (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) ^ 2 - 1) := by
    have h1 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
    rw [hp1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow,
      Nat.cast_one]
  rw [hpartV, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
    hp1_rat, h22_rat, h21, h12]
  simp only [Nat.cast_mul]
  rw [rankCount_one_one_rat hq_nat k, rankCount_two_two_rat hq_nat k,
    qBinom_two_right_rat hq_nat, qBinom_two_right_rat hq_nat,
    qBinom_one_right_rat hq_nat m, qBinom_one_right_rat hq_nat n,
    qBinom_one_right_rat hq_nat (m - 1), qBinom_one_right_rat hq_nat (n - 1)]
  set q : ℚ := (Fintype.card F : ℚ)
  have hq2 : (2 : ℚ) ≤ q := by dsimp [q]; exact_mod_cast hq_nat
  have hq0 : q ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hqp1 : q + 1 ≠ 0 := by linarith
  have hpow : ∀ x, 2 ≤ x → q ^ x = q * q ^ (x - 1) := fun x hx ↦ by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hk_pow := hpow k hk; have hm_pow := hpow m hm; have hn_pow := hpow n hn
  have hnm_pow : q ^ (n + m) = q ^ 2 * (q ^ (n - 1) * q ^ (m - 1)) := by
    rw [pow_add, hn_pow, hm_pow]; ring
  have hkn_pow : q ^ (k + n) = q ^ 2 * (q ^ (k - 1) * q ^ (n - 1)) := by
    rw [pow_add, hk_pow, hn_pow]; ring
  have hkm_pow : q ^ (k + m) = q ^ 2 * (q ^ (k - 1) * q ^ (m - 1)) := by
    rw [pow_add, hk_pow, hm_pow]; ring
  rw [hnm_pow, hkn_pow, hkm_pow, hk_pow, hm_pow, hn_pow]
  exact alg_rectTensorRank_eq_two (A := q ^ (k - 1)) (B := q ^ (m - 1)) (C := q ^ (n - 1))
    hq0 hqm1 hqp1

/-- **Equation (17) (`\label{eq:NbTrk2}`, lines 1356–1358)**: for $n \ge 2$, the number of
tensors in $(F^n)^{\otimes 3}$ of tensor-rank at most $2$ equals
$$\frac{q(q^n-1)^3(q^{n-1}-1)^2}{(q-1)^3(q^2-1)}
\left(\frac{1}{2}q^2(q+1)(q^{n-1}-1) + 3(q-1)\right) + \frac{(q^n-1)^3}{(q-1)^2} + 1.$$ -/
theorem natCard_tensorRank3_le_two {n : ℕ} (hn : 2 ≤ n) :
    (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 2} : ℚ) =
      let q : ℚ := Fintype.card F
      q * (q ^ n - 1) ^ 3 * (q ^ (n - 1) - 1) ^ 2 / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
          ((1 / 2 : ℚ) * q ^ 2 * (q + 1) * (q ^ (n - 1) - 1) + 3 * (q - 1)) +
        (q ^ n - 1) ^ 3 / (q - 1) ^ 2 + 1 := by
  dsimp only
  have hpart : Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 2} =
      Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1} +
      Nat.card {Γ : Tensor3 n F // tensorRank3 Γ = 2} := by
    have hdisj : ∀ Γ : Tensor3 n F, ¬ (tensorRank3 Γ ≤ 1 ∧ tensorRank3 Γ = 2) :=
      fun _ ⟨h1, h2⟩ ↦ by omega
    calc Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 2}
        = Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1 ∨ tensorRank3 Γ = 2} :=
          Nat.card_congr
            { toFun := fun Γ ↦ ⟨Γ.1, by omega⟩
              invFun := fun Γ ↦ ⟨Γ.1, by rcases Γ.2 with h | h <;> omega⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
      _ = _ := natCard_subtype_or _ _ hdisj
  rw [hpart, Nat.cast_add, natCard_tensorRank3_eq_rect n 2, natCard_tensorRank3_le_one_rat,
    natCard_rectTensorRank_eq_two hn hn hn]
  dsimp only
  set q : ℚ := (Fintype.card F : ℚ)
  have hq2 : (2 : ℚ) ≤ q := by
    dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card F)
  have hq0 : q ≠ 0 := by linarith
  have hn_pow : q ^ n = q * q ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hnn_pow : q ^ (n + n) = q ^ 2 * (q ^ (n - 1)) ^ 2 := by
    rw [pow_add, hn_pow, mul_mul_mul_comm, ← sq, ← sq]
  rw [hnn_pow, hn_pow]
  exact alg_tensorRank3_le_two (A := q ^ (n - 1)) hq0

/-- Subsection 5.1 (line 1353): for any $F$-basis $\alpha$ of $L$, the evaluation code
$\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_3)$ has $L$-dimension at least $n^2 - 3$. -/
theorem le_finrank_evalRothCode_rothSupport_three {n : ℕ} [NeZero n] {L : Type*} [Field L]
    [Algebra F L] (α : Module.Basis (Fin n) F L) :
    n ^ 2 - 3 ≤ Module.finrank L (evalRothCode α (rothSupport F n 3)) := by
  classical
  rw [finrank_evalRothCode, rothSupport_def, Finset.card_sdiff]
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hle := card_rothParityPairs_le (F := F) n 3
  have hch : Nat.choose 3 2 = 3 := rfl
  rw [hch] at hle
  rw [sq]; omega

/-- Subsection 5.1 (line 1354): for any $F$-basis $\alpha$ of $L$, the evaluation code
$\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_5)$ has $L$-dimension at least $n^2 - 10$. -/
theorem le_finrank_evalRothCode_rothSupport_five {n : ℕ} [NeZero n] {L : Type*} [Field L]
    [Algebra F L] (α : Module.Basis (Fin n) F L) :
    n ^ 2 - 10 ≤ Module.finrank L (evalRothCode α (rothSupport F n 5)) := by
  classical
  rw [finrank_evalRothCode, rothSupport_def, Finset.card_sdiff]
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hle := card_rothParityPairs_le (F := F) n 5
  have hch : Nat.choose 5 2 = 10 := rfl
  rw [hch] at hle
  rw [sq]; omega

end Lemma5_1AndEq14

/-! ### Lemma 5.8 (`\label{lemma:UBontensorsofrankatmost}`, Appendix C lines 2013–2056) -/

section Lemma5_7

private lemma tensorRank3_elementaryTensor3_eq_one {F : Type*} [Field F] {n : ℕ}
    {a b c : Fin n → F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    tensorRank3 (elementaryTensor3 a b c) = 1 := by
  rw [← rectTensorRank_eq_tensorRank3, rectTensorRank_eq_one_iff]
  exact ⟨a, b, c, ha, hb, hc, by
    ext i₁ i₂ i₃; simp [elementaryTensor3_apply, elementaryRectTensor_apply]⟩

private lemma hasTensorRankLe_sum {F : Type*} [Field F] {n R : ℕ} (Γs : Fin R → Tensor3 n F)
    (h1 : ∀ t : Fin R, tensorRank3 (Γs t) = 1) :
    HasTensorRankLe (∑ t : Fin R, Γs t) R := by
  have hex : ∀ t : Fin R, ∃ (a b c : Fin n → F), Γs t = elementaryTensor3 a b c := by
    intro t
    have ht : rectTensorRank (Γs t : Tensor3Rect n n n F) = 1 :=
      (rectTensorRank_eq_tensorRank3 (Γs t)).trans (h1 t)
    obtain ⟨a, b, c, _, _, _, hEq⟩ := (rectTensorRank_eq_one_iff (Γs t)).mp ht
    refine ⟨a, b, c, ?_⟩
    ext i₁ i₂ i₃
    have hval := congr_fun (congr_fun (congr_fun hEq i₁) i₂) i₃
    simpa [elementaryTensor3_apply, elementaryRectTensor_apply] using hval
  choose a b c hEq using hex
  exact ⟨a, b, c, Finset.sum_congr rfl fun t _ ↦ hEq t⟩

/-- **Lemma 5.8, Part 1 (`\label{lemma:UBontensorsofrankatmost}`, lines 1472–1473 & 2013–2056)**:
for $n \ge 2$ and $R \ge 2$ over an arbitrary field $F$, every $3$-tensor $\Gamma \in
(F^n)^{\otimes 3}$ of tensor-rank at most $R$ can be written as a sum of exactly $R$ tensors of
tensor-rank $1$. -/
theorem exists_eq_sum_tensorRank3_eq_one_of_le {F : Type*} [Field F] {n R : ℕ}
    (hn : 2 ≤ n) (hR : 2 ≤ R) {Γ : Tensor3 n F} (hΓ : tensorRank3 Γ ≤ R) :
    ∃ Γs : Fin R → Tensor3 n F,
      (∀ t : Fin R, tensorRank3 (Γs t) = 1) ∧ Γ = ∑ t : Fin R, Γs t := by
  classical
  let r := tensorRank3 Γ
  have hr : r ≤ R := hΓ
  obtain ⟨a, b, c, hdecomp⟩ := hasTensorRankLe_tensorRank3 Γ
  let Δ : Fin r → Tensor3 n F := fun t ↦ elementaryTensor3 (a t) (b t) (c t)
  have hΔ1 : ∀ t : Fin r, tensorRank3 (Δ t) = 1 := by
    intro t
    have hne : Δ t ≠ 0 := by
      intro h0
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos t).ne'
      let t' : Fin (r' + 1) := t.cast hr'
      have hdrop : Γ = ∑ s : Fin r', Δ ((t'.succAbove s).cast hr'.symm) := by
        rw [hdecomp]
        have hs : (∑ x : Fin r, Δ x) = ∑ x : Fin (r' + 1), Δ (x.cast hr'.symm) :=
          (Fin.sum_congr' Δ hr'.symm).symm
        rw [hs, Fin.sum_univ_succAbove _ t']
        have ht0 : Δ (t'.cast hr'.symm) = 0 := by simpa [t'] using h0
        rw [ht0, zero_add]
      have hle_drop : HasTensorRankLe Γ r' :=
        ⟨fun s ↦ a ((t'.succAbove s).cast hr'.symm),
         fun s ↦ b ((t'.succAbove s).cast hr'.symm),
         fun s ↦ c ((t'.succAbove s).cast hr'.symm), hdrop⟩
      have hle := tensorRank3_le_of_hasTensorRankLe hle_drop
      change r ≤ r' at hle
      omega
    have ha : a t ≠ 0 := fun h ↦ hne (by ext i₁ i₂ i₃; simp [Δ, elementaryTensor3_apply, h])
    have hb : b t ≠ 0 := fun h ↦ hne (by ext i₁ i₂ i₃; simp [Δ, elementaryTensor3_apply, h])
    have hc : c t ≠ 0 := fun h ↦ hne (by ext i₁ i₂ i₃; simp [Δ, elementaryTensor3_apply, h])
    exact tensorRank3_elementaryTensor3_eq_one ha hb hc
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  let e₀ : Fin n → F := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h i₀
  let G : Tensor3 n F := elementaryTensor3 e₀ e₀ e₀
  have hG : tensorRank3 G = 1 := tensorRank3_elementaryTensor3_eq_one he₀ he₀ he₀
  let pad : ∀ d : ℕ, Fin (d * 2) → Tensor3 n F := fun d s ↦
    if (finProdFinEquiv.symm s).2 = 0 then G else -G
  have hpad_rk : ∀ (d : ℕ) (s : Fin (d * 2)), tensorRank3 (pad d s) = 1 := fun d s ↦ by
    dsimp only [pad]; split_ifs
    · exact hG
    · rw [tensorRank3_neg, hG]
  have hpad_sum : ∀ d : ℕ, ∑ s : Fin (d * 2), pad d s = 0 := fun d ↦ by
    dsimp only [pad]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp [Equiv.symm_apply_apply]
  by_cases hev : (R - r) % 2 = 0
  · let d := (R - r) / 2
    have hR_eq : r + d * 2 = R := by omega
    refine ⟨(Fin.append Δ (pad d)) ∘ (finCongr hR_eq.symm), fun t ↦ ?_, ?_⟩
    · dsimp only [Function.comp_apply]
      refine Fin.addCases (motive := fun x ↦ tensorRank3 (Fin.append Δ (pad d) x) = 1)
        (fun i ↦ by rw [Fin.append_left]; exact hΔ1 i)
        (fun j ↦ by rw [Fin.append_right]; exact hpad_rk d j) ((finCongr hR_eq.symm) t)
    · simp only [Function.comp_apply]
      rw [(finCongr hR_eq.symm).sum_comp (Fin.append Δ (pad d)), Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hpad_sum d, add_zero, hdecomp, Δ]
      rfl
  · by_cases hge3 : 3 ≤ R - r
    · let d := (R - r - 3) / 2
      have hR_eq : r + (3 + d * 2) = R := by omega
      let e01 : Fin n → F := Pi.single i₀ 1 + Pi.single i₁ 1
      let em0 : Fin n → F := Pi.single i₀ (-1)
      let em1 : Fin n → F := Pi.single i₁ (-1)
      have he01 : e01 ≠ 0 := fun h ↦ by
        have hv := congr_fun h i₀; simp [e01, hi₀₁.symm] at hv
      have hem0 : em0 ≠ 0 := fun h ↦ by simpa [em0] using congr_fun h i₀
      have hem1 : em1 ≠ 0 := fun h ↦ by simpa [em1] using congr_fun h i₁
      let trip : Fin 3 → Tensor3 n F :=
        ![elementaryTensor3 e01 e₀ e₀, elementaryTensor3 em0 e₀ e₀,
          elementaryTensor3 em1 e₀ e₀]
      have htrip_rk : ∀ j : Fin 3, tensorRank3 (trip j) = 1 := fun j ↦ by
        fin_cases j
        · exact tensorRank3_elementaryTensor3_eq_one he01 he₀ he₀
        · exact tensorRank3_elementaryTensor3_eq_one hem0 he₀ he₀
        · exact tensorRank3_elementaryTensor3_eq_one hem1 he₀ he₀
      have htrip_sum : ∑ j : Fin 3, trip j = 0 := by
        rw [Fin.sum_univ_three]
        ext p q s
        simp [trip, e01, em0, em1, elementaryTensor3_apply, Pi.single_apply]
        split_ifs <;> ring
      let tail := Fin.append trip (pad d)
      refine ⟨(Fin.append Δ tail) ∘ (finCongr hR_eq.symm), fun t ↦ ?_, ?_⟩
      · dsimp only [Function.comp_apply]
        refine Fin.addCases (motive := fun x ↦ tensorRank3 (Fin.append Δ tail x) = 1)
          (fun i ↦ by rw [Fin.append_left]; exact hΔ1 i)
          (fun j ↦ by
            rw [Fin.append_right]
            exact Fin.addCases
              (motive := fun x ↦ tensorRank3 (Fin.append trip (pad d) x) = 1)
              (fun a ↦ by rw [Fin.append_left]; exact htrip_rk a)
              (fun b ↦ by rw [Fin.append_right]; exact hpad_rk d b) j)
          ((finCongr hR_eq.symm) t)
      · simp only [Function.comp_apply]
        rw [(finCongr hR_eq.symm).sum_comp (Fin.append Δ tail), Fin.sum_univ_add]
        simp only [tail, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
          htrip_sum, hpad_sum d, add_zero, hdecomp, Δ]
        rfl
    · have hr1 : R - r = 1 := by omega
      have hr_pos : 0 < r := by omega
      let t₀ : Fin r := ⟨0, hr_pos⟩
      have ht₀_rk := hΔ1 t₀
      have hne0 : Δ t₀ ≠ 0 := fun h ↦ by rw [h, tensorRank3_zero] at ht₀_rk; omega
      have ha₀ : a t₀ ≠ 0 := fun h ↦ hne0 (by ext p q s; simp [Δ, elementaryTensor3_apply, h])
      have hb₀ : b t₀ ≠ 0 := fun h ↦ hne0 (by ext p q s; simp [Δ, elementaryTensor3_apply, h])
      have hc₀ : c t₀ ≠ 0 := fun h ↦ hne0 (by ext p q s; simp [Δ, elementaryTensor3_apply, h])
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha₀
      change a t₀ j₀ ≠ 0 at hj₀
      let j₂ : Fin n := if j₀ = i₀ then i₁ else i₀
      have hj₂₀ : j₂ ≠ j₀ := by
        dsimp only [j₂]; split_ifs with h
        · rw [h]; exact hi₀₁.symm
        · exact Ne.symm h
      let a₁ : Fin n → F := a t₀ + Pi.single j₂ 1
      let a₂ : Fin n → F := Pi.single j₂ (-1)
      have ha₁ : a₁ ≠ 0 := fun h ↦ hj₀ (by
        have hv := congr_fun h j₀; simpa [a₁, hj₂₀] using hv)
      have ha₂ : a₂ ≠ 0 := fun h ↦ by simpa [a₂] using congr_fun h j₂
      let D₁ := elementaryTensor3 a₁ (b t₀) (c t₀)
      let D₂ := elementaryTensor3 a₂ (b t₀) (c t₀)
      have hD₁ : tensorRank3 D₁ = 1 := tensorRank3_elementaryTensor3_eq_one ha₁ hb₀ hc₀
      have hD₂ : tensorRank3 D₂ = 1 := tensorRank3_elementaryTensor3_eq_one ha₂ hb₀ hc₀
      have hD_sum : D₁ + D₂ = Δ t₀ := by
        ext p q s
        simp [D₁, D₂, Δ, a₁, a₂, elementaryTensor3_apply, Pi.single_apply]
        split_ifs <;> ring
      have hR_eq : 2 + (r - 1) = R := by omega
      let rest : Fin (r - 1) → Tensor3 n F := fun s ↦ Δ ⟨s.1 + 1, by omega⟩
      refine ⟨(Fin.append ![D₁, D₂] rest) ∘ (finCongr hR_eq.symm), fun t ↦ ?_, ?_⟩
      · dsimp only [Function.comp_apply]
        refine Fin.addCases (motive := fun x ↦ tensorRank3 (Fin.append ![D₁, D₂] rest x) = 1)
          (fun i ↦ by rw [Fin.append_left]; fin_cases i <;> assumption)
          (fun j ↦ by rw [Fin.append_right]; exact hΔ1 ⟨j.1 + 1, by omega⟩)
          ((finCongr hR_eq.symm) t)
      · simp only [Function.comp_apply]
        rw [(finCongr hR_eq.symm).sum_comp (Fin.append ![D₁, D₂] rest),
          Fin.sum_univ_add, Fin.sum_univ_two]
        simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hrsum : ∑ i : Fin r, Δ i = Δ t₀ + ∑ s : Fin (r - 1), rest s := by
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
          rw [← Fin.sum_congr' Δ hr'.symm, Fin.sum_univ_succ]
          refine congrArg₂ (· + ·) (congrArg Δ (Fin.ext rfl)) ?_
          refine (Finset.sum_congr rfl fun s _ ↦ congrArg Δ (Fin.ext rfl)).trans ?_
          exact Fin.sum_congr' rest (by omega : r' = r - 1)
        rw [hD_sum, ← hrsum, ← hdecomp]

/-- **Lemma 5.8, Part 2 (integer cardinality form)**: for $n, R \ge 2$ over a finite field $F$,
$|\{\Gamma \in (F^n)^{\otimes 3} \mid \mathrm{trank}(\Gamma) \le R\}| \le
|\{\Delta \in (F^n)^{\otimes 3} \mid \mathrm{trank}(\Delta) = 1\}|^R$. -/
theorem natCard_tensorRank3_le_le {F : Type*} [Field F] [Finite F] {n R : ℕ}
    (hn : 2 ≤ n) (hR : 2 ≤ R) :
    Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ R} ≤
      Nat.card {Δ : Tensor3 n F // tensorRank3 Δ = 1} ^ R := by
  classical
  cases nonempty_fintype F
  let f : (Fin R → {Δ : Tensor3 n F // tensorRank3 Δ = 1}) →
      {Γ : Tensor3 n F // tensorRank3 Γ ≤ R} := fun g ↦
    ⟨∑ t : Fin R, (g t).1,
      tensorRank3_le_of_hasTensorRankLe (hasTensorRankLe_sum (fun t ↦ (g t).1) fun t ↦ (g t).2)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨Γ, hΓ⟩
    obtain ⟨Γs, h1, hsum⟩ := exists_eq_sum_tensorRank3_eq_one_of_le hn hR hΓ
    refine ⟨fun t ↦ ⟨Γs t, h1 t⟩, Subtype.ext hsum.symm⟩
  have hle := Fintype.card_le_of_surjective f hsurj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hle ⊢
  exact hle

/-- **Lemma 5.8, Part 2 (`\label{lemma:UBontensorsofrankatmost}`, line 1473)**: for $n, R \ge 2$
over a finite field $F$ of order $q$, the number of tensors in $(F^n)^{\otimes 3}$ of
tensor-rank at most $R$ is at most $\frac{(q^n - 1)^{3R}}{(q - 1)^{2R}}$. -/
theorem natCard_tensorRank3_le_rat_le {F : Type*} [Field F] [Fintype F] {n R : ℕ}
    (hn : 2 ≤ n) (hR : 2 ≤ R) :
    (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ R} : ℚ) ≤
      ((Fintype.card F : ℚ) ^ n - 1) ^ (3 * R) / ((Fintype.card F : ℚ) - 1) ^ (2 * R) := by
  have hnat : (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ R} : ℚ) ≤
      (Nat.card {Δ : Tensor3 n F // tensorRank3 Δ = 1} : ℚ) ^ R := by
    exact_mod_cast natCard_tensorRank3_le_le (F := F) hn hR
  rw [natCard_tensorRank3_eq_rect n 1, natCard_rectTensorRank_eq_one_rat] at hnat
  refine hnat.trans_eq ?_
  rw [show ((Fintype.card F : ℚ) ^ n - 1) * ((Fintype.card F : ℚ) ^ n - 1) *
      ((Fintype.card F : ℚ) ^ n - 1) = ((Fintype.card F : ℚ) ^ n - 1) ^ 3 by ring,
    div_pow, ← pow_mul, ← pow_mul]

private lemma natCard_matrixTensorRank_le_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n R : ℕ} (α : Module.Basis (Fin n) F L) :
    Nat.card {T : Matrix (Fin n) (Fin n) L // matrixTensorRank F T ≤ R} =
      Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ R} :=
  Nat.card_congr
    { toFun := fun T ↦ ⟨(tensorToMatrixEquiv α).symm T.1, by
        rw [← matrixTensorRank_eq_tensorRank3 α T.1]; exact T.2⟩
      invFun := fun Γ ↦ ⟨tensorToMatrixEquiv α Γ.1, by
        rw [matrixTensorRank_eq_tensorRank3 α, LinearEquiv.symm_apply_apply]; exact Γ.2⟩
      left_inv := fun T ↦ Subtype.ext ((tensorToMatrixEquiv α).apply_symm_apply T.1)
      right_inv := fun Γ ↦ Subtype.ext ((tensorToMatrixEquiv α).symm_apply_apply Γ.1) }

/-- Matrix-space form of Lemma 5.8 (integer bound): for $n, R \ge 2$ and any $F$-basis $\alpha$
of $L$, $|\{T \in L^{n \times n} \mid \mathrm{trank}_F(T) \le R\}| \le
|\{\Delta \in (F^n)^{\otimes 3} \mid \mathrm{trank}(\Delta) = 1\}|^R$. -/
theorem natCard_matrixTensorRank_le_le {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L]
    {n R : ℕ} (α : Module.Basis (Fin n) F L) (hn : 2 ≤ n) (hR : 2 ≤ R) :
    Nat.card {T : Matrix (Fin n) (Fin n) L // matrixTensorRank F T ≤ R} ≤
      Nat.card {Δ : Tensor3 n F // tensorRank3 Δ = 1} ^ R := by
  rw [natCard_matrixTensorRank_le_eq α]
  exact natCard_tensorRank3_le_le hn hR

/-- Matrix-space form of Lemma 5.8 (rational bound): for $n, R \ge 2$ and an $F$-basis $\alpha$
of $L$, $|\{T \in L^{n \times n} \mid \mathrm{trank}_F(T) \le R\}| \le
\frac{(q^n - 1)^{3R}}{(q - 1)^{2R}}$. -/
theorem natCard_matrixTensorRank_le_rat_le {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {n R : ℕ} (α : Module.Basis (Fin n) F L) (hn : 2 ≤ n) (hR : 2 ≤ R) :
    (Nat.card {T : Matrix (Fin n) (Fin n) L // matrixTensorRank F T ≤ R} : ℚ) ≤
      ((Fintype.card F : ℚ) ^ n - 1) ^ (3 * R) / ((Fintype.card F : ℚ) - 1) ^ (2 * R) := by
  rw [natCard_matrixTensorRank_le_eq α]
  exact natCard_tensorRank3_le_rat_le hn hR

end Lemma5_7

end Papers.arxiv_2604_16105
