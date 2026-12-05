module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas H Hamel, "Extended real number
   arithmetics via Dedekind cuts", arXiv:2601.02229, https://arxiv.org/abs/2601.02229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02229.Addition
public import Papers.arxiv_2601_02229.Cuts
public import Papers.arxiv_2601_02229.InteriorOperators
public import Papers.arxiv_2601_02229.Order

import Mathlib.Tactic.Linarith

/-!
# Negatives and Additive Opposites on Extended Dedekind Cuts

This module formalizes Section 6 of Andreas H. Hamel, *Extended real number arithmetics via
Dedekind cuts* (`arXiv:2601.02229`):

- **Negative rational scaling (Proposition 6.1)**: elementwise multiplication by $-1$ (and more
  generally by any negative rational $q < 0$) as an additive and order-reversing isomorphism
  between $\mathcal{L}$ and $\mathcal{U}$ sending $\emptyset$ to $\emptyset$ and $\mathbb{Q}$ to
  $\mathbb{Q}$.
- **Additive opposites $A^*$ and $B^*$**: the operations $A^* = I(-\mathbb{Q} \setminus A)$ on
  $\mathcal{L}$ and $B^* = J(-\mathbb{Q} \setminus B)$ on $\mathcal{U}$, satisfying
  $A + A^* = N_L$ and $B + B^* = N_U$ for ordinary cuts, $(A^*)^* = A$, $(B^*)^* = B$,
  $\emptyset^* = \mathbb{Q}$, $\mathbb{Q}^* = \emptyset$, and commuting with negation on
  $\overline{\mathbb{R}}$.

## Main declarations

- `Papers.arxiv_2601_02229.ratMulSet`,
  `Papers.arxiv_2601_02229.negRatMulLower`, `Papers.arxiv_2601_02229.negRatMulUpper`,
  `Papers.arxiv_2601_02229.negRatMulLowerToUpper`,
  `Papers.arxiv_2601_02229.negOneLowerToUpper`,
  `Papers.arxiv_2601_02229.negOneUpperToLower`
- `Papers.arxiv_2601_02229.negOne_lower_add`, `Papers.arxiv_2601_02229.negOne_upper_add`,
  `Papers.arxiv_2601_02229.negOne_lower_le_iff`, `Papers.arxiv_2601_02229.negOne_upper_le_iff`
- `Papers.arxiv_2601_02229.LowerCut.opp`, `Papers.arxiv_2601_02229.UpperCut.opp`,
  `Papers.arxiv_2601_02229.LowerCut.add_opp_of_isOrdinary`,
  `Papers.arxiv_2601_02229.UpperCut.add_opp_of_isOrdinary`,
  `Papers.arxiv_2601_02229.lowerCutOrderIsoEReal_opp`,
  `Papers.arxiv_2601_02229.upperCutOrderIsoEReal_opp`

## Source correspondence

From `ExtendedDedekind01-26.tex`:

- `\label{PropNegatives}`: `ratMulSet`, `negRatMulLower`, `negRatMulUpper`,
  `negRatMulLowerToUpper`, `negOneLowerToUpper`, `negOneUpperToLower`, `negOne_lower_add`,
  `negOne_upper_add`, `negOne_lower_le_iff`, `negOne_upper_le_iff`
- Section 6 (opposites $A^*, B^*$): `LowerCut.opp`, `UpperCut.opp`, `LowerCut.opp_bot`,
  `LowerCut.opp_top`, `LowerCut.opp_opp`, `LowerCut.add_opp_of_isOrdinary`, `UpperCut.opp_bot`,
  `UpperCut.opp_top`, `UpperCut.opp_opp`, `UpperCut.add_opp_of_isOrdinary`,
  `lowerCutOrderIsoEReal_opp`, `upperCutOrderIsoEReal_opp`

## Formalization Notes

None in Section 6.
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped Pointwise

noncomputable section

section NegativesAndOpposites

/-- Elementwise rational scaling $q X = \{q x \mid x \in X\}$ for $q \in \mathbb{Q}$ and
$X \subseteq \mathbb{Q}$ (with $q \emptyset = \emptyset$). -/
def ratMulSet (q : ℚ) (X : Set ℚ) : Set ℚ :=
  {y : ℚ | ∃ x ∈ X, q * x = y}

private lemma mem_ratMulSet_iff_div_mem {q : ℚ} (hq : q ≠ 0) (X : Set ℚ) (y : ℚ) :
    y ∈ ratMulSet q X ↔ y / q ∈ X := by
  refine ⟨?_, fun hy ↦ ⟨y / q, hy, mul_div_cancel₀ y hq⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [mul_div_cancel_left₀ x hq]

private lemma ratMulSet_add (q : ℚ) (X Y : Set ℚ) :
    ratMulSet q (X + Y) = ratMulSet q X + ratMulSet q Y := by
  ext z
  simp only [ratMulSet, Set.mem_add, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨q * x, ⟨x, hx, rfl⟩, q * y, ⟨y, hy, rfl⟩, (mul_add q x y).symm⟩
  · rintro ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, mul_add q x y⟩

private lemma div_lt_div_of_neg_right' {a b q : ℚ} (hab : a < b) (hq : q < 0) :
    b / q < a / q := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right hab (inv_lt_zero.2 hq)

/-- Multiplication by a negative rational $q < 0$ maps $\mathcal{L}$ into $\mathcal{U}$ via
$A \mapsto q \cdot A = \{q a \mid a \in A\}$. -/
def negRatMulLower (q : ℚ) (hq : q < 0) (A : LowerCut) : UpperCut where
  carrier := ratMulSet q A
  upward b b' hbb' hb := by
    rw [mem_ratMulSet_iff_div_mem hq.ne] at hb ⊢
    exact A.downward (div_lt_div_of_neg_right' hbb' hq) hb
  no_least b hb := by
    rw [mem_ratMulSet_iff_div_mem hq.ne] at hb
    obtain ⟨a', ha'A, hba'⟩ := A.no_greatest (b / q) hb
    refine ⟨q * a', ?_, ?_⟩
    · rw [mem_ratMulSet_iff_div_mem hq.ne, mul_div_cancel_left₀ a' hq.ne]
      exact ha'A
    · calc q * a' < q * (b / q) := mul_lt_mul_of_neg_left hba' hq
        _ = b := mul_div_cancel₀ b hq.ne

/-- Multiplication by a negative rational $q < 0$ maps $\mathcal{U}$ into $\mathcal{L}$ via
$B \mapsto q \cdot B = \{q b \mid b \in B\}$. -/
def negRatMulUpper (q : ℚ) (hq : q < 0) (B : UpperCut) : LowerCut where
  carrier := ratMulSet q B
  downward a a' ha'a ha := by
    rw [mem_ratMulSet_iff_div_mem hq.ne] at ha ⊢
    exact B.upward (div_lt_div_of_neg_right' ha'a hq) ha
  no_greatest a ha := by
    rw [mem_ratMulSet_iff_div_mem hq.ne] at ha
    obtain ⟨b', hb'B, hb'a⟩ := B.no_least (a / q) ha
    refine ⟨q * b', ?_, ?_⟩
    · rw [mem_ratMulSet_iff_div_mem hq.ne, mul_div_cancel_left₀ b' hq.ne]
      exact hb'B
    · calc a = q * (a / q) := (mul_div_cancel₀ a hq.ne).symm
        _ < q * b' := mul_lt_mul_of_neg_left hb'a hq

/-- Proposition `\label{PropNegatives}` (general $q < 0$): multiplication by $q < 0$ is an
order-reversing isomorphism $\mathcal{L} \simeq_o \mathcal{U}^{\partial}$. -/
def negRatMulLowerToUpper (q : ℚ) (hq : q < 0) : LowerCut ≃o UpperCutᵒᵈ where
  toFun A := OrderDual.toDual (negRatMulLower q hq A)
  invFun B := negRatMulUpper q⁻¹ (inv_lt_zero.2 hq) (OrderDual.ofDual B)
  left_inv A := by
    refine SetLike.ext fun x ↦ ?_
    change x ∈ ratMulSet q⁻¹ (ratMulSet q A) ↔ x ∈ A
    rw [mem_ratMulSet_iff_div_mem (inv_ne_zero hq.ne),
      mem_ratMulSet_iff_div_mem hq.ne, div_inv_eq_mul, mul_div_cancel_right₀ x hq.ne]
    exact Iff.rfl
  right_inv B := by
    change OrderDual.toDual (negRatMulLower q hq
      (negRatMulUpper q⁻¹ (inv_lt_zero.2 hq) (OrderDual.ofDual B))) =
      OrderDual.toDual (OrderDual.ofDual B)
    congr 1
    refine SetLike.ext fun x ↦ ?_
    change x ∈ ratMulSet q (ratMulSet q⁻¹ ((OrderDual.ofDual B : UpperCut) : Set ℚ)) ↔
      x ∈ (OrderDual.ofDual B : UpperCut)
    rw [mem_ratMulSet_iff_div_mem hq.ne, mem_ratMulSet_iff_div_mem (inv_ne_zero hq.ne),
      div_inv_eq_mul, div_mul_cancel₀ x hq.ne]
    exact Iff.rfl
  map_rel_iff' {A A'} := by
    change OrderDual.toDual (negRatMulLower q hq A) ≤ OrderDual.toDual (negRatMulLower q hq A') ↔
      A ≤ A'
    rw [OrderDual.toDual_le_toDual, UpperCut.le_iff_superset, LowerCut.le_iff_subset]
    refine ⟨fun h x hxA ↦ ?_, fun h x hx ↦ ?_⟩
    · have hqx : q * x ∈ ratMulSet q (A : Set ℚ) := ⟨x, hxA, rfl⟩
      have hqx' : q * x ∈ ratMulSet q (A' : Set ℚ) := h hqx
      rw [mem_ratMulSet_iff_div_mem hq.ne, mul_div_cancel_left₀ x hq.ne] at hqx'
      exact hqx'
    · change x ∈ ratMulSet q (A : Set ℚ) at hx
      change x ∈ ratMulSet q (A' : Set ℚ)
      rw [mem_ratMulSet_iff_div_mem hq.ne] at hx ⊢
      exact h hx

/-- Multiplication by $-1$ as an order-reversing isomorphism
$\mathcal{L} \simeq_o \mathcal{U}^{\partial}$. -/
def negOneLowerToUpper : LowerCut ≃o UpperCutᵒᵈ :=
  negRatMulLowerToUpper (-1) (by norm_num)

/-- Multiplication by $-1$ as an order-reversing isomorphism
$\mathcal{U} \simeq_o \mathcal{L}^{\partial}$. -/
def negOneUpperToLower : UpperCut ≃o LowerCutᵒᵈ where
  toFun B := OrderDual.toDual (negRatMulUpper (-1) (by norm_num) B)
  invFun A := negRatMulLower (-1) (by norm_num) (OrderDual.ofDual A)
  left_inv B := by
    refine SetLike.ext fun x ↦ ?_
    change x ∈ ratMulSet (-1) (ratMulSet (-1) B) ↔ x ∈ B
    have hneg : (-1 : ℚ) ≠ 0 := by norm_num
    rw [mem_ratMulSet_iff_div_mem hneg, mem_ratMulSet_iff_div_mem hneg]
    ring_nf
    exact Iff.rfl
  right_inv A := by
    change OrderDual.toDual (negRatMulUpper (-1) (by norm_num)
      (negRatMulLower (-1) (by norm_num) (OrderDual.ofDual A))) =
      OrderDual.toDual (OrderDual.ofDual A)
    congr 1
    refine SetLike.ext fun x ↦ ?_
    change x ∈ ratMulSet (-1) (ratMulSet (-1) ((OrderDual.ofDual A : LowerCut) : Set ℚ)) ↔
      x ∈ (OrderDual.ofDual A : LowerCut)
    have hneg : (-1 : ℚ) ≠ 0 := by norm_num
    rw [mem_ratMulSet_iff_div_mem hneg, mem_ratMulSet_iff_div_mem hneg]
    ring_nf
    exact Iff.rfl
  map_rel_iff' {B B'} := by
    change OrderDual.toDual (negRatMulUpper (-1) (by norm_num) B) ≤
      OrderDual.toDual (negRatMulUpper (-1) (by norm_num) B') ↔ B ≤ B'
    rw [OrderDual.toDual_le_toDual, LowerCut.le_iff_subset, UpperCut.le_iff_superset]
    have hneg : (-1 : ℚ) ≠ 0 := by norm_num
    refine ⟨fun h x hxB' ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmx : (-1) * x ∈ ratMulSet (-1) (B' : Set ℚ) := ⟨x, hxB', rfl⟩
      have hmx' : (-1) * x ∈ ratMulSet (-1) (B : Set ℚ) := h hmx
      rw [mem_ratMulSet_iff_div_mem hneg, mul_div_cancel_left₀ x hneg] at hmx'
      exact hmx'
    · change x ∈ ratMulSet (-1) (B' : Set ℚ) at hx
      change x ∈ ratMulSet (-1) (B : Set ℚ)
      rw [mem_ratMulSet_iff_div_mem hneg] at hx ⊢
      exact h hx

/-- Proposition `\label{PropNegatives}` (additivity on $\mathcal{L}$):
$(-1)(A + A') = (-1)A + (-1)A'$. -/
theorem negOne_lower_add (A A' : LowerCut) :
    negRatMulLower (-1) (by norm_num) (A + A') =
      negRatMulLower (-1) (by norm_num) A + negRatMulLower (-1) (by norm_num) A' :=
  SetLike.coe_injective (ratMulSet_add (-1) A A')

/-- Proposition `\label{PropNegatives}` (additivity on $\mathcal{U}$):
$(-1)(B + B') = (-1)B + (-1)B'$. -/
theorem negOne_upper_add (B B' : UpperCut) :
    negRatMulUpper (-1) (by norm_num) (B + B') =
      negRatMulUpper (-1) (by norm_num) B + negRatMulUpper (-1) (by norm_num) B' :=
  SetLike.coe_injective (ratMulSet_add (-1) B B')

/-- Proposition `\label{PropNegatives}` (order reversal on $\mathcal{L}$):
$A \leq A' \iff (-1)A' \leq (-1)A$. -/
theorem negOne_lower_le_iff (A A' : LowerCut) :
    A ≤ A' ↔ negRatMulLower (-1) (by norm_num) A' ≤ negRatMulLower (-1) (by norm_num) A := by
  have h := negOneLowerToUpper.map_rel_iff' (a := A) (b := A')
  dsimp [negOneLowerToUpper, negRatMulLowerToUpper] at h
  rw [OrderDual.toDual_le_toDual] at h
  exact h.symm

/-- Proposition `\label{PropNegatives}` (order reversal on $\mathcal{U}$):
$B \leq B' \iff (-1)B' \leq (-1)B$. -/
theorem negOne_upper_le_iff (B B' : UpperCut) :
    B ≤ B' ↔ negRatMulUpper (-1) (by norm_num) B' ≤ negRatMulUpper (-1) (by norm_num) B := by
  have h := negOneUpperToLower.map_rel_iff' (a := B) (b := B')
  dsimp [negOneUpperToLower] at h
  rw [OrderDual.toDual_le_toDual] at h
  exact h.symm

/-- The additive opposite $A^* = I(-\mathbb{Q} \setminus A)$ of a lower cut $A \in \mathcal{L}$. -/
def LowerCut.opp (A : LowerCut) : LowerCut :=
  lowerInterior
    ⟨ratMulSet (-1) (A : Set ℚ)ᶜ, fun a a' ha'a ha ↦ by
      have hneg : (-1 : ℚ) ≠ 0 := by norm_num
      rw [mem_ratMulSet_iff_div_mem hneg, Set.mem_compl_iff] at ha ⊢
      intro ha'A
      apply ha
      apply A.downward _ ha'A
      linarith⟩

/-- Membership characterization for $A^*$: $q \in A^* \iff \exists y \notin A,\ y < -q$. -/
theorem LowerCut.mem_opp (A : LowerCut) (q : ℚ) :
    q ∈ A.opp ↔ ∃ y : ℚ, y ∉ A ∧ y < -q := by
  change q ∈ lowerInterior _ ↔ _
  rw [mem_lowerInterior]
  have hneg : (-1 : ℚ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hqa⟩
    change a ∈ ratMulSet (-1) (A : Set ℚ)ᶜ at ha
    rw [mem_ratMulSet_iff_div_mem hneg, Set.mem_compl_iff] at ha
    refine ⟨a / (-1), ha, ?_⟩
    linarith
  · rintro ⟨y, hyA, hyq⟩
    refine ⟨(-1) * y, ?_, by linarith⟩
    change (-1) * y ∈ ratMulSet (-1) (A : Set ℚ)ᶜ
    rw [mem_ratMulSet_iff_div_mem hneg, mul_div_cancel_left₀ y hneg]
    exact hyA

theorem LowerCut.opp_bot : (⊥ : LowerCut).opp = ⊤ := by
  refine SetLike.ext fun q ↦ ?_
  rw [LowerCut.mem_opp]
  exact ⟨fun _ ↦ Set.mem_univ q, fun _ ↦ ⟨-q - 1, fun h ↦ h.elim, by linarith⟩⟩

theorem LowerCut.opp_top : (⊤ : LowerCut).opp = ⊥ := by
  refine SetLike.ext fun q ↦ ?_
  rw [LowerCut.mem_opp]
  exact ⟨fun ⟨y, hy, _⟩ ↦ (hy (Set.mem_univ y)).elim, fun h ↦ h.elim⟩

theorem LowerCut.opp_zero : (0 : LowerCut).opp = 0 := by
  refine SetLike.ext fun q ↦ ?_
  rw [LowerCut.mem_opp, LowerCut.zero_eq, LowerCut.mem_zero]
  refine ⟨?_, fun hq ↦ ⟨0, fun h0 ↦ lt_irrefl (0 : ℚ) h0, by linarith⟩⟩
  rintro ⟨y, hy, hyq⟩
  have hy0 : 0 ≤ y := not_lt.1 hy
  linarith

@[simp]
theorem LowerCut.opp_opp (A : LowerCut) : A.opp.opp = A := by
  refine SetLike.ext fun q ↦ ?_
  rw [LowerCut.mem_opp]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy_opp, hyq⟩
    by_contra hqA
    exact hy_opp ((LowerCut.mem_opp A y).2 ⟨q, hqA, by linarith⟩)
  · intro hqA
    obtain ⟨q', hq'A, hqq'⟩ := A.no_greatest q hqA
    refine ⟨-q', fun h_opp ↦ ?_, by linarith⟩
    obtain ⟨z, hzA, hzq'⟩ := (LowerCut.mem_opp A (-q')).1 h_opp
    rw [neg_neg] at hzq'
    exact hzA (A.downward hzq' hq'A)

theorem LowerCut.opp_le_opp_iff (A A' : LowerCut) : A.opp ≤ A'.opp ↔ A' ≤ A := by
  refine ⟨fun h q hqA' ↦ ?_, fun h q hq ↦ ?_⟩
  · by_contra hqA
    obtain ⟨q', hq'A', hqq'⟩ := A'.no_greatest q hqA'
    have h1 : -q' ∈ A.opp := (LowerCut.mem_opp A (-q')).2 ⟨q, hqA, by linarith⟩
    have h2 : -q' ∈ A'.opp := h h1
    obtain ⟨z, hzA', hzq'⟩ := (LowerCut.mem_opp A' (-q')).1 h2
    rw [neg_neg] at hzq'
    exact hzA' (A'.downward hzq' hq'A')
  · obtain ⟨y, hyA, hyq⟩ := (LowerCut.mem_opp A q).1 hq
    exact (LowerCut.mem_opp A' q).2 ⟨y, fun hyA' ↦ hyA (h hyA'), hyq⟩

/-- Section 6: for every ordinary $A \in \mathcal{L} \setminus \{\emptyset, \mathbb{Q}\}$,
$A + A^* = N_L$. -/
theorem LowerCut.add_opp_of_isOrdinary {A : LowerCut} (hA : A.IsOrdinary) :
    A + A.opp = 0 := by
  refine SetLike.ext fun q ↦ ?_
  change (∃ x ∈ (A : Set ℚ), ∃ y ∈ (A.opp : Set ℚ), x + y = q) ↔ q ∈ (0 : LowerCut)
  rw [LowerCut.zero_eq, LowerCut.mem_zero]
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨a, haA, x, hx_opp, rfl⟩
    obtain ⟨y, hyA, hyx⟩ := (LowerCut.mem_opp A x).1 hx_opp
    have hay : a < y := by
      by_contra! hya
      rcases eq_or_lt_of_le hya with rfl | hlt
      · exact hyA haA
      · exact hyA (A.downward hlt haA)
    linarith
  · have hAne : (A : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hA.1 (SetLike.coe_injective h))
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨b₀, hb₀⟩ : ∃ b : ℚ, b ∉ A := by
      by_contra! hall
      exact hA.2 (SetLike.ext fun x ↦ ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ hall x⟩)
    set δ : ℚ := (-q) / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((b₀ - a₀) / δ)
    have hN_not : a₀ + (N : ℚ) * δ ∉ A := by
      intro hmem
      have h1 : b₀ - a₀ < (N : ℚ) * δ := (div_lt_iff₀ hδ).1 hN
      exact hb₀ (A.downward (by linarith) hmem)
    have hex : ∃ k : ℕ, a₀ + ((k + 1 : ℕ) : ℚ) * δ ∉ A := ⟨N, by
      intro hmem
      apply hN_not
      apply A.downward _ hmem
      push_cast
      linarith⟩
    classical
    let k := Nat.find hex
    have hk_not : a₀ + ((k + 1 : ℕ) : ℚ) * δ ∉ A := Nat.find_spec hex
    have hk_in : a₀ + (k : ℚ) * δ ∈ A := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simpa [hk0] using ha₀
      · have hlt : k - 1 < k := Nat.sub_lt hkpos Nat.one_pos
        have hfind := Nat.find_min hex hlt
        push Not at hfind
        have hsub : ((k - 1 + 1 : ℕ) : ℚ) = (k : ℚ) := by
          rw [Nat.sub_add_cancel hkpos]
        rwa [hsub] at hfind
    set a := a₀ + (k : ℚ) * δ
    set y := a₀ + ((k + 1 : ℕ) : ℚ) * δ
    refine ⟨a, hk_in, q - a, (LowerCut.mem_opp A (q - a)).2 ⟨y, hk_not, ?_⟩, add_sub_cancel a q⟩
    dsimp [a, y, δ]
    push_cast
    linarith

/-- The additive opposite $B^* = J(-\mathbb{Q} \setminus B)$ of an upper cut $B \in \mathcal{U}$. -/
def UpperCut.opp (B : UpperCut) : UpperCut :=
  upperInterior
    ⟨ratMulSet (-1) (B : Set ℚ)ᶜ, fun b b' hbb' hb ↦ by
      have hneg : (-1 : ℚ) ≠ 0 := by norm_num
      rw [mem_ratMulSet_iff_div_mem hneg, Set.mem_compl_iff] at hb ⊢
      intro hb'B
      apply hb
      apply B.upward _ hb'B
      linarith⟩

/-- Membership characterization for $B^*$: $q \in B^* \iff \exists y \notin B,\ -q < y$. -/
theorem UpperCut.mem_opp (B : UpperCut) (q : ℚ) :
    q ∈ B.opp ↔ ∃ y : ℚ, y ∉ B ∧ -q < y := by
  change q ∈ upperInterior _ ↔ _
  rw [mem_upperInterior]
  have hneg : (-1 : ℚ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb, hbq⟩
    change b ∈ ratMulSet (-1) (B : Set ℚ)ᶜ at hb
    rw [mem_ratMulSet_iff_div_mem hneg, Set.mem_compl_iff] at hb
    refine ⟨b / (-1), hb, ?_⟩
    linarith
  · rintro ⟨y, hyB, hqy⟩
    refine ⟨(-1) * y, ?_, by linarith⟩
    change (-1) * y ∈ ratMulSet (-1) (B : Set ℚ)ᶜ
    rw [mem_ratMulSet_iff_div_mem hneg, mul_div_cancel_left₀ y hneg]
    exact hyB

theorem UpperCut.opp_bot : (⊥ : UpperCut).opp = ⊤ := by
  refine SetLike.ext fun q ↦ ?_
  rw [UpperCut.mem_opp]
  exact ⟨fun ⟨y, hy, _⟩ ↦ (hy (Set.mem_univ y)).elim, fun h ↦ h.elim⟩

theorem UpperCut.opp_top : (⊤ : UpperCut).opp = ⊥ := by
  refine SetLike.ext fun q ↦ ?_
  rw [UpperCut.mem_opp]
  exact ⟨fun _ ↦ Set.mem_univ q, fun _ ↦ ⟨-q + 1, fun h ↦ h.elim, by linarith⟩⟩

theorem UpperCut.opp_zero : (0 : UpperCut).opp = 0 := by
  refine SetLike.ext fun q ↦ ?_
  rw [UpperCut.mem_opp, UpperCut.zero_eq, UpperCut.mem_zero]
  refine ⟨?_, fun hq ↦ ⟨0, fun h0 ↦ lt_irrefl (0 : ℚ) h0, by linarith⟩⟩
  rintro ⟨y, hy, hqy⟩
  have hy0 : y ≤ 0 := not_lt.1 hy
  linarith

@[simp]
theorem UpperCut.opp_opp (B : UpperCut) : B.opp.opp = B := by
  refine SetLike.ext fun q ↦ ?_
  rw [UpperCut.mem_opp]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy_opp, hqy⟩
    by_contra hqB
    exact hy_opp ((UpperCut.mem_opp B y).2 ⟨q, hqB, by linarith⟩)
  · intro hqB
    obtain ⟨q', hq'B, hq'q⟩ := B.no_least q hqB
    refine ⟨-q', fun h_opp ↦ ?_, by linarith⟩
    obtain ⟨z, hzB, hq'z⟩ := (UpperCut.mem_opp B (-q')).1 h_opp
    rw [neg_neg] at hq'z
    exact hzB (B.upward hq'z hq'B)

theorem UpperCut.opp_le_opp_iff (B B' : UpperCut) : B.opp ≤ B'.opp ↔ B' ≤ B := by
  refine ⟨fun h q hqB ↦ ?_, fun h q hq' ↦ ?_⟩
  · by_contra hqB'
    obtain ⟨q', hq'B, hq'q⟩ := B.no_least q hqB
    have h1 : -q' ∈ B'.opp := (UpperCut.mem_opp B' (-q')).2 ⟨q, hqB', by linarith⟩
    have h2 : -q' ∈ B.opp := h h1
    obtain ⟨z, hzB, hq'z⟩ := (UpperCut.mem_opp B (-q')).1 h2
    rw [neg_neg] at hq'z
    exact hzB (B.upward hq'z hq'B)
  · obtain ⟨y, hyB', hqy⟩ := (UpperCut.mem_opp B' q).1 hq'
    exact (UpperCut.mem_opp B q).2 ⟨y, fun hyB ↦ hyB' (h hyB), hqy⟩

/-- Section 6: for every ordinary $B \in \mathcal{U} \setminus \{\emptyset, \mathbb{Q}\}$,
$B + B^* = N_U$. -/
theorem UpperCut.add_opp_of_isOrdinary {B : UpperCut} (hB : B.IsOrdinary) :
    B + B.opp = 0 := by
  refine SetLike.ext fun q ↦ ?_
  change (∃ x ∈ (B : Set ℚ), ∃ y ∈ (B.opp : Set ℚ), x + y = q) ↔ q ∈ (0 : UpperCut)
  rw [UpperCut.zero_eq, UpperCut.mem_zero]
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨b, hbB, x, hx_opp, rfl⟩
    obtain ⟨y, hyB, hxy⟩ := (UpperCut.mem_opp B x).1 hx_opp
    have hyb : y < b := by
      by_contra! hby
      rcases eq_or_lt_of_le hby with rfl | hlt
      · exact hyB hbB
      · exact hyB (B.upward hlt hbB)
    linarith
  · have hBne : (B : Set ℚ).Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun h ↦ hB.2 (SetLike.coe_injective h))
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨a₀, ha₀⟩ : ∃ a : ℚ, a ∉ B := by
      by_contra! hall
      exact hB.1 (SetLike.ext fun x ↦ ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ hall x⟩)
    set δ : ℚ := q / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((b₀ - a₀) / δ)
    have hN_not : b₀ - (N : ℚ) * δ ∉ B := by
      intro hmem
      have h1 : b₀ - a₀ < (N : ℚ) * δ := (div_lt_iff₀ hδ).1 hN
      exact ha₀ (B.upward (by linarith) hmem)
    have hex : ∃ k : ℕ, b₀ - ((k + 1 : ℕ) : ℚ) * δ ∉ B := ⟨N, by
      intro hmem
      apply hN_not
      apply B.upward _ hmem
      push_cast
      linarith⟩
    classical
    let k := Nat.find hex
    have hk_not : b₀ - ((k + 1 : ℕ) : ℚ) * δ ∉ B := Nat.find_spec hex
    have hk_in : b₀ - (k : ℚ) * δ ∈ B := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simpa [hk0] using hb₀
      · have hlt : k - 1 < k := Nat.sub_lt hkpos Nat.one_pos
        have hfind := Nat.find_min hex hlt
        push Not at hfind
        have hsub : ((k - 1 + 1 : ℕ) : ℚ) = (k : ℚ) := by
          rw [Nat.sub_add_cancel hkpos]
        rwa [hsub] at hfind
    set b := b₀ - (k : ℚ) * δ
    set y := b₀ - ((k + 1 : ℕ) : ℚ) * δ
    refine ⟨b, hk_in, q - b, (UpperCut.mem_opp B (q - b)).2 ⟨y, hk_not, ?_⟩, add_sub_cancel b q⟩
    dsimp [b, y, δ]
    push_cast
    linarith

private theorem erealToLowerCut_neg (x : EReal) :
    erealToLowerCut (-x) = (erealToLowerCut x).opp := by
  refine SetLike.ext fun q ↦ ?_
  rw [mem_erealToLowerCut, LowerCut.mem_opp]
  induction x using EReal.rec with
  | bot =>
    rw [EReal.neg_bot]
    refine ⟨fun _ ↦ ⟨-q - 1, fun h ↦ (not_lt_bot ((mem_erealToLowerCut ⊥ _).1 h)).elim,
      by linarith⟩, fun _ ↦ EReal.coe_lt_top _⟩
  | coe r =>
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    refine ⟨fun hq ↦ ?_, fun ⟨y, hy, hyq⟩ ↦ ?_⟩
    · obtain ⟨z, ⟨hqz, hzr⟩⟩ := exists_rat_btwn hq
      refine ⟨-z, fun hnz ↦ ?_, by linarith [Rat.cast_lt (K := ℝ).1 hqz]⟩
      have h1 := EReal.coe_lt_coe_iff.1 ((mem_erealToLowerCut (r : EReal) (-z)).1 hnz)
      push_cast at h1
      linarith
    · have hry : r ≤ (y : ℝ) := by
        by_contra! hlt
        exact hy (EReal.coe_lt_coe_iff.2 hlt)
      have hyq' : (y : ℝ) < -(q : ℝ) := by
        simpa using Rat.cast_lt (K := ℝ).2 hyq
      linarith
  | top =>
    rw [EReal.neg_top]
    refine ⟨fun h ↦ (not_lt_bot h).elim, fun ⟨y, hy, _⟩ ↦
      (hy (EReal.coe_lt_top ((y : ℚ) : ℝ))).elim⟩

/-- The opposite operation $A \mapsto A^*$ corresponds to negation on $\overline{\mathbb{R}}$. -/
theorem lowerCutOrderIsoEReal_opp (A : LowerCut) :
    lowerCutOrderIsoEReal A.opp = -lowerCutOrderIsoEReal A := by
  conv_lhs => rw [← lowerCutOrderIsoEReal.symm_apply_apply A]
  change lowerCutOrderIsoEReal (erealToLowerCut (lowerCutOrderIsoEReal A)).opp =
    -lowerCutOrderIsoEReal A
  rw [← erealToLowerCut_neg]
  exact lowerCutOrderIsoEReal.apply_symm_apply _

private lemma mem_symm_lowerCutOrderIsoUpperCut_iff (B : UpperCut) (y : ℚ) :
    y ∈ lowerCutOrderIsoUpperCut.symm B ↔ ∃ b ∉ B, y < b := by
  change y ∈ lowerInterior _ ↔ _
  rw [mem_lowerInterior]
  rfl

/-- The opposite operation $B \mapsto B^*$ corresponds to negation on $\overline{\mathbb{R}}$. -/
theorem upperCutOrderIsoEReal_opp (B : UpperCut) :
    upperCutOrderIsoEReal B.opp = -upperCutOrderIsoEReal B := by
  have hsymm : (lowerCutOrderIsoUpperCut.symm B).opp = lowerCutOrderIsoUpperCut.symm B.opp := by
    refine SetLike.ext fun q ↦ ?_
    rw [LowerCut.mem_opp, mem_symm_lowerCutOrderIsoUpperCut_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy_not, hyq⟩
      rw [mem_symm_lowerCutOrderIsoUpperCut_iff] at hy_not
      push Not at hy_not
      set a := (y + (-q)) / 2
      refine ⟨-a, fun ha_opp ↦ ?_, by dsimp [a]; linarith⟩
      obtain ⟨w, hwB, haw⟩ := (UpperCut.mem_opp B (-a)).1 ha_opp
      rw [neg_neg] at haw
      have hwy : w ≤ y := hy_not w hwB
      dsimp [a] at haw
      linarith
    · rintro ⟨a, ha_opp, hqa⟩
      refine ⟨-a, fun ha_in ↦ ?_, by linarith⟩
      obtain ⟨b, hbB, hab⟩ := (mem_symm_lowerCutOrderIsoUpperCut_iff B (-a)).1 ha_in
      exact ha_opp ((UpperCut.mem_opp B a).2 ⟨b, hbB, by linarith⟩)
  change lowerCutOrderIsoEReal (lowerCutOrderIsoUpperCut.symm B.opp) =
    -lowerCutOrderIsoEReal (lowerCutOrderIsoUpperCut.symm B)
  rw [← hsymm, lowerCutOrderIsoEReal_opp]

end NegativesAndOpposites

end

end Papers.arxiv_2601_02229
