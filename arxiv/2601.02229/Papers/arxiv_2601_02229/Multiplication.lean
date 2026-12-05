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

public import PaperLib.Data.EReal.Scaling
public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2601_02229.Addition
public import Papers.arxiv_2601_02229.Cuts
public import Papers.arxiv_2601_02229.InteriorOperators
public import Papers.arxiv_2601_02229.Negatives
public import Papers.arxiv_2601_02229.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplication by Positive Cuts and Conlinear Spaces on Extended Reals

Formalization of Section 7 of Andreas H. Hamel, *Extended real number arithmetics via Dedekind
cuts* (`arXiv:2601.02229`): positive cones $\mathcal{L}_+, \mathcal{L}_+', \mathcal{U}_+,
\mathcal{U}_+'$, multiplication by finite non-negative cuts (`LowerCut.posMul`,
`UpperCut.posMul`), involution identities on ordinary cuts, bridge isomorphisms to `EReal`
multiplication, Theorem `\label{ThmMultiplicationLower}` and its dual on $\mathcal{U}$, and
Corollary 7.2 (`IsConlinearSpace` on $\mathcal{L}$, $\mathcal{U}$, and $\overline{\mathbb{R}}$).

## Formalization Notes

In Section 7 (display after $\mathcal{L}_+'$, before `\label{ThmMultiplicationLower}`), the
source defines $S \cdot A = \{sa \mid s \in S, a \in A \text{ and } (s \ge 0, a \ge 0 \text{ or }
sa < 0)\}$ and states $N_L \cdot A = N_L$ for all $A \in \mathcal{L}_+$. At $S = N_L, A = N_L$,
every $s \in S, a \in A$ satisfy $sa > 0$, so the set-builder expression is $\emptyset$ rather
than $N_L$. `LowerCut.posMul` implements $N_L \cup \{sa \mid s \in S, a \in A, 0 \le s, 0 \le a\}$,
which agrees whenever $S \ne N_L$ or $A \ne N_L$ and satisfies $N_L \cdot N_L = N_L$; see
`ErrataWitnesses.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_02229

open Set
open scoped NNReal

noncomputable section

/-! ### Positive cones $\mathcal{L}_+, \mathcal{L}_+', \mathcal{U}_+, \mathcal{U}_+'$ -/

section PositiveCones

/-- The positive cone $\mathcal{L}_+ = \{S \in \mathcal{L} \mid N_L \subseteq S\}$. -/
def LowerCut.IsNonneg (A : LowerCut) : Prop := (0 : LowerCut) ≤ A

/-- Definitional unfolding of `LowerCut.IsNonneg`. -/
theorem LowerCut.isNonneg_def (A : LowerCut) : A.IsNonneg = ((0 : LowerCut) ≤ A) := rfl

/-- Logical characterization of `LowerCut.IsNonneg`. -/
@[simp, grind =]
theorem LowerCut.isNonneg_iff {A : LowerCut} : A.IsNonneg ↔ (0 : LowerCut) ≤ A := Iff.rfl

/-- The finite positive cone $\mathcal{L}_+' = \mathcal{L}_+ \setminus \{\mathbb{Q}\}$. -/
def LowerCut.IsFiniteNonneg (S : LowerCut) : Prop := S.IsNonneg ∧ S ≠ ⊤

/-- Definitional unfolding of `LowerCut.IsFiniteNonneg`. -/
theorem LowerCut.isFiniteNonneg_def (S : LowerCut) : S.IsFiniteNonneg = (S.IsNonneg ∧ S ≠ ⊤) := rfl

/-- Logical characterization of `LowerCut.IsFiniteNonneg`. -/
@[simp, grind =]
theorem LowerCut.isFiniteNonneg_iff {S : LowerCut} :
    S.IsFiniteNonneg ↔ S.IsNonneg ∧ S ≠ ⊤ := Iff.rfl

/-- The positive cone $\mathcal{U}_+ = \{T \in \mathcal{U} \mid N_U \supseteq T\}$. -/
def UpperCut.IsNonneg (B : UpperCut) : Prop := (0 : UpperCut) ≤ B

/-- Definitional unfolding of `UpperCut.IsNonneg`. -/
theorem UpperCut.isNonneg_def (B : UpperCut) : B.IsNonneg = ((0 : UpperCut) ≤ B) := rfl

/-- Logical characterization of `UpperCut.IsNonneg`. -/
@[simp, grind =]
theorem UpperCut.isNonneg_iff {B : UpperCut} : B.IsNonneg ↔ (0 : UpperCut) ≤ B := Iff.rfl

/-- The finite positive cone $\mathcal{U}_+' = \mathcal{U}_+ \setminus \{\emptyset\}$. -/
def UpperCut.IsFiniteNonneg (T : UpperCut) : Prop := T.IsNonneg ∧ T ≠ ⊤

/-- Definitional unfolding of `UpperCut.IsFiniteNonneg`. -/
theorem UpperCut.isFiniteNonneg_def (T : UpperCut) : T.IsFiniteNonneg = (T.IsNonneg ∧ T ≠ ⊤) := rfl

/-- Logical characterization of `UpperCut.IsFiniteNonneg`. -/
@[simp, grind =]
theorem UpperCut.isFiniteNonneg_iff {T : UpperCut} :
    T.IsFiniteNonneg ↔ T.IsNonneg ∧ T ≠ ⊤ := Iff.rfl

/-- The zero lower cut $N_L$ belongs to $\mathcal{L}_+'$. -/
theorem LowerCut.isFiniteNonneg_zero : (0 : LowerCut).IsFiniteNonneg :=
  ⟨le_rfl, fun h ↦ by
    have h0 : (0 : ℚ) ∈ (0 : LowerCut) := by rw [h]; exact Set.mem_univ 0
    exact lt_irrefl (0 : ℚ) h0⟩

/-- The unit lower cut $O_L$ belongs to $\mathcal{L}_+'$. -/
theorem LowerCut.isFiniteNonneg_one : LowerCut.one.IsFiniteNonneg :=
  ⟨fun q hq ↦ by change q < 0 at hq; change q < 1; linarith,
   fun h ↦ by
    have h1 : (1 : ℚ) ∈ LowerCut.one := by rw [h]; exact Set.mem_univ 1
    exact lt_irrefl (1 : ℚ) h1⟩

/-- The zero upper cut $N_U$ belongs to $\mathcal{U}_+'$. -/
theorem UpperCut.isFiniteNonneg_zero : (0 : UpperCut).IsFiniteNonneg :=
  ⟨le_rfl, fun h ↦ by
    have h1 : (1 : ℚ) ∈ (0 : UpperCut) := by change (0 : ℚ) < 1; norm_num
    rw [h] at h1; exact h1.elim⟩

/-- The unit upper cut $O_U$ belongs to $\mathcal{U}_+'$. -/
theorem UpperCut.isFiniteNonneg_one : UpperCut.one.IsFiniteNonneg :=
  ⟨fun q hq ↦ by change 1 < q at hq; change (0 : ℚ) < q; linarith,
   fun h ↦ by
    have h2 : (2 : ℚ) ∈ UpperCut.one := by change (1 : ℚ) < 2; norm_num
    rw [h] at h2; exact h2.elim⟩

end PositiveCones

/-! ### Multiplication by finite non-negative cuts -/

section CutMultiplication

/-- If $A \notin \mathcal{L}_+$, then $A^* \in \mathcal{L}_+$. -/
lemma lowerCut_opp_isNonneg_of_not_isNonneg {A : LowerCut} (hA : ¬A.IsNonneg) : A.opp.IsNonneg := by
  obtain ⟨a₀, ha₀0, ha₀A⟩ : ∃ a₀ : ℚ, a₀ < 0 ∧ a₀ ∉ A := by
    by_contra! hall; exact hA fun q hq ↦ hall q hq
  intro q hq; change q < 0 at hq
  exact (LowerCut.mem_opp A q).2 ⟨-q / 2, fun hm ↦ ha₀A (A.downward (by linarith) hm), by linarith⟩

/-- If $B \notin \mathcal{U}_+$, then $B^* \in \mathcal{U}_+$. -/
lemma upperCut_opp_isNonneg_of_not_isNonneg {B : UpperCut} (hB : ¬B.IsNonneg) : B.opp.IsNonneg := by
  obtain ⟨b₀, hb₀B, hb₀0⟩ : ∃ b₀ ∈ B, b₀ ≤ 0 := by by_contra! hall; exact hB fun q hq ↦ hall q hq
  intro q hq
  obtain ⟨y, hyB, hqy⟩ := (UpperCut.mem_opp B q).1 hq
  have hy_le : y ≤ b₀ := by by_contra hlt; exact hyB (B.upward (not_le.1 hlt) hb₀B)
  change (0 : ℚ) < q; linarith

/-- Auxiliary non-negative multiplication on $\mathcal{L}_+' \times \mathcal{L}_+$. -/
def LowerCut.posMulNonneg (S : LowerCut) (hS : S.IsFiniteNonneg)
    (A : LowerCut) (hA : A.IsNonneg) : LowerCut where
  carrier := {q : ℚ | q < 0} ∪ {q : ℚ | ∃ s ∈ S, ∃ a ∈ A, 0 ≤ s ∧ 0 ≤ a ∧ s * a = q}
  downward q q' hq'q hq := by
    rcases hq with hneg | ⟨s, hsS, a, haA, hs0, ha0, rfl⟩
    · exact Or.inl (hq'q.trans hneg)
    · by_cases hq'neg : q' < 0
      · exact Or.inl hq'neg
      · have hq'0 : 0 ≤ q' := not_lt.1 hq'neg
        have hsa_pos : 0 < s * a := lt_of_le_of_lt hq'0 hq'q
        have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦ by
          rw [← h0, zero_mul] at hsa_pos; exact lt_irrefl 0 hsa_pos
        exact Or.inr ⟨s, hsS, q' / s,
          A.downward ((div_lt_iff₀ hs_pos).2 (by simpa [mul_comm] using hq'q)) haA,
          hs0, div_nonneg hq'0 hs0, mul_div_cancel₀ q' hs_pos.ne'⟩
  no_greatest q hq := by
    rcases hq with hneg | ⟨s, hsS, a, haA, hs0, ha0, rfl⟩
    · have hq0 : q < 0 := hneg
      exact ⟨q / 2, Or.inl (by change q / 2 < 0; linarith), by linarith⟩
    · by_cases ha_eq : a = 0
      · subst ha_eq; rw [mul_zero]
        have hzero_mem : ∀ {X : LowerCut}, (0 : LowerCut) ≤ X → X ≠ 0 → (0 : ℚ) ∈ X := by
          intro X hX0 hXne; by_contra h0
          refine hXne (SetLike.ext fun p ↦ ⟨fun hpX ↦ ?_, fun hp0 ↦ hX0 hp0⟩)
          by_contra hp_not; change ¬p < 0 at hp_not
          rcases eq_or_lt_of_le (not_lt.1 hp_not) with rfl | hpos
          exacts [h0 hpX, h0 (X.downward hpos hpX)]
        have hS0 : S ≠ 0 := fun h0 ↦ lt_irrefl 0
          (lt_of_le_of_lt hs0 (by rw [h0] at hsS; exact hsS))
        have hA0 : A ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℚ) (by rw [h0] at haA; exact haA)
        obtain ⟨s', hs'S, hs'0⟩ := S.no_greatest 0 (hzero_mem hS.1 hS0)
        obtain ⟨a', ha'A, ha'0⟩ := A.no_greatest 0 (hzero_mem hA hA0)
        exact ⟨s' * a', Or.inr ⟨s', hs'S, a', ha'A, hs'0.le, ha'0.le, rfl⟩, mul_pos hs'0 ha'0⟩
      · obtain ⟨s', hs'S, hss'⟩ := S.no_greatest s hsS
        exact ⟨s' * a, Or.inr ⟨s', hs'S, a, haA, hs0.trans hss'.le, ha0, rfl⟩,
          mul_lt_mul_of_pos_right hss' (lt_of_le_of_ne ha0 (Ne.symm ha_eq))⟩

/-- Section 7 multiplication $S \cdot A$ on $\mathcal{L}$ for $S \in \mathcal{L}_+'$ and
$A \in \mathcal{L}$. -/
def LowerCut.posMul (S : LowerCut) (hS : S.IsFiniteNonneg) (A : LowerCut) : LowerCut := by
  classical
  exact if hA : A.IsNonneg then LowerCut.posMulNonneg S hS A hA
  else (LowerCut.posMulNonneg S hS A.opp (lowerCut_opp_isNonneg_of_not_isNonneg hA)).opp

private theorem LowerCut.posMul_of_isNonneg (S : LowerCut) (hS : S.IsFiniteNonneg)
    {A : LowerCut} (hA : A.IsNonneg) : S.posMul hS A = LowerCut.posMulNonneg S hS A hA := by
  dsimp [LowerCut.posMul]; classical split_ifs; rfl
private theorem LowerCut.posMul_of_not_isNonneg (S : LowerCut) (hS : S.IsFiniteNonneg)
    {A : LowerCut} (hA : ¬A.IsNonneg) : S.posMul hS A =
      (LowerCut.posMulNonneg S hS A.opp (lowerCut_opp_isNonneg_of_not_isNonneg hA)).opp := by
  dsimp [LowerCut.posMul]; classical split_ifs; rfl

/-- Auxiliary non-negative multiplication on $\mathcal{U}_+' \times \mathcal{U}_+$. -/
def UpperCut.posMulNonneg (T : UpperCut) (hT : T.IsFiniteNonneg)
    (B : UpperCut) (hB : B.IsNonneg) : UpperCut where
  carrier := {q : ℚ | ∃ t ∈ T, ∃ b ∈ B, t * b = q}
  upward q q' hq'q hq := by
    rcases hq with ⟨t, htT, b, hbB, rfl⟩
    have ht_pos : 0 < t := hT.1 htT
    exact ⟨t, htT, q' / t,
      B.upward ((lt_div_iff₀ ht_pos).2 (by simpa [mul_comm] using hq'q)) hbB,
      mul_div_cancel₀ q' ht_pos.ne'⟩
  no_least q hq := by
    rcases hq with ⟨t, htT, b, hbB, rfl⟩
    obtain ⟨t', ht'T, ht't⟩ := T.no_least t htT
    exact ⟨t' * b, ⟨t', ht'T, b, hbB, rfl⟩, mul_lt_mul_of_pos_right ht't (hB hbB)⟩

/-- Section 7 multiplication $T \cdot B$ on $\mathcal{U}$ for $T \in \mathcal{U}_+'$ and
$B \in \mathcal{U}$ (incorporating $N_U \cdot \emptyset = N_U$). -/
def UpperCut.posMul (T : UpperCut) (hT : T.IsFiniteNonneg) (B : UpperCut) : UpperCut := by
  classical
  exact if hT0 : T = 0 then 0
  else if hB : B.IsNonneg then UpperCut.posMulNonneg T hT B hB
  else (UpperCut.posMulNonneg T hT B.opp (upperCut_opp_isNonneg_of_not_isNonneg hB)).opp

private theorem UpperCut.posMul_zero (h0 : (0 : UpperCut).IsFiniteNonneg) (B : UpperCut) :
    (0 : UpperCut).posMul h0 B = 0 := by
  dsimp [UpperCut.posMul]; classical split_ifs with h1
  · rfl
  all_goals exact absurd rfl h1
private theorem UpperCut.posMul_of_ne_zero_of_isNonneg {T : UpperCut} (hT : T.IsFiniteNonneg)
    (hT0 : T ≠ 0) {B : UpperCut} (hB : B.IsNonneg) :
    T.posMul hT B = UpperCut.posMulNonneg T hT B hB := by
  dsimp [UpperCut.posMul]; classical split_ifs with h1; · exact absurd h1 hT0
  · rfl
private theorem UpperCut.posMul_of_ne_zero_of_not_isNonneg {T : UpperCut} (hT : T.IsFiniteNonneg)
    (hT0 : T ≠ 0) {B : UpperCut} (hB : ¬B.IsNonneg) : T.posMul hT B =
      (UpperCut.posMulNonneg T hT B.opp (upperCut_opp_isNonneg_of_not_isNonneg hB)).opp := by
  dsimp [UpperCut.posMul]; classical split_ifs with h1; · exact absurd h1 hT0
  · rfl

/-! #### Bridge between cut multiplication and `EReal` multiplication -/

private theorem upperCutToEReal_eq_iInf (B : UpperCut) :
    upperCutToEReal B = ⨅ q ∈ (B : Set ℚ), ((q : ℝ) : EReal) := rfl

private theorem infAdd_eq (x y : EReal) : infAdd x y = -((-x) + (-y)) := rfl

private lemma lowerCut_toReal_of_isFiniteNonneg {S : LowerCut} (hS : S.IsFiniteNonneg) :
    ∃ s : ℝ, 0 ≤ s ∧ (s : EReal) = lowerCutOrderIsoEReal S := by
  have hs0 : (0 : EReal) ≤ lowerCutOrderIsoEReal S :=
    lowerCutOrderIsoEReal_zero ▸ lowerCutOrderIsoEReal.monotone hS.1
  have hcoe : ((lowerCutOrderIsoEReal S).toReal : EReal) = lowerCutOrderIsoEReal S :=
    EReal.coe_toReal (fun h ↦ hS.2 (lowerCutOrderIsoEReal.injective
      (h.trans lowerCutOrderIsoEReal_top.symm)))
      (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hs0))
  exact ⟨_, EReal.coe_nonneg.1 (hcoe.symm ▸ hs0), hcoe⟩

private lemma upperCut_toReal_of_isFiniteNonneg {T : UpperCut} (hT : T.IsFiniteNonneg) :
    ∃ t : ℝ, 0 ≤ t ∧ (t : EReal) = upperCutOrderIsoEReal T := by
  have ht0 : (0 : EReal) ≤ upperCutOrderIsoEReal T :=
    upperCutOrderIsoEReal_zero ▸ upperCutOrderIsoEReal.monotone hT.1
  have hcoe : ((upperCutOrderIsoEReal T).toReal : EReal) = upperCutOrderIsoEReal T :=
    EReal.coe_toReal (fun h ↦ hT.2 (upperCutOrderIsoEReal.injective
      (h.trans upperCutOrderIsoEReal_top.symm)))
      (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht0))
  exact ⟨_, EReal.coe_nonneg.1 (hcoe.symm ▸ ht0), hcoe⟩

private lemma lowerCut_pos_of_isFiniteNonneg_ne_zero {S : LowerCut}
    (hS : S.IsFiniteNonneg) (hS0 : S ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (s : EReal) = lowerCutOrderIsoEReal S := by
  obtain ⟨s, hs0, hs_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS
  exact ⟨s, lt_of_le_of_ne hs0 fun h0 ↦ hS0 (lowerCutOrderIsoEReal.injective
    (hs_coe.symm.trans (by rw [← h0, EReal.coe_zero, lowerCutOrderIsoEReal_zero]))), hs_coe⟩

private lemma upperCut_pos_of_isFiniteNonneg_ne_zero {T : UpperCut}
    (hT : T.IsFiniteNonneg) (hT0 : T ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (t : EReal) = upperCutOrderIsoEReal T := by
  obtain ⟨t, ht0, ht_coe⟩ := upperCut_toReal_of_isFiniteNonneg hT
  exact ⟨t, lt_of_le_of_ne ht0 fun h0 ↦ hT0 (upperCutOrderIsoEReal.injective
    (ht_coe.symm.trans (by rw [← h0, EReal.coe_zero, upperCutOrderIsoEReal_zero]))), ht_coe⟩

private theorem ereal_mul_neg_of_nonneg_of_ne_top {x : EReal}
    (hx0 : (0 : EReal) ≤ x) (hxtop : x ≠ ⊤) (y : EReal) : x * -y = -(x * y) := by
  have hr_coe : (x.toReal : EReal) = x :=
    EReal.coe_toReal hxtop (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hx0))
  have hr0 : 0 ≤ x.toReal := EReal.coe_nonneg.1 (hr_coe.symm ▸ hx0)
  rw [← hr_coe]
  induction y using EReal.rec with
  | bot => rcases eq_or_lt_of_le hr0 with h0 | hp
           · rw [← h0]; simp
           · rw [EReal.neg_bot, EReal.coe_mul_top_of_pos hp, EReal.coe_mul_bot_of_pos hp,
               EReal.neg_bot]
  | coe s => rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_neg,
               EReal.coe_eq_coe_iff]; ring
  | top => rcases eq_or_lt_of_le hr0 with h0 | hp
           · rw [← h0]; simp
           · rw [EReal.neg_top, EReal.coe_mul_bot_of_pos hp, EReal.coe_mul_top_of_pos hp,
               EReal.neg_top]

private lemma mem_lowerCut_iff_lt_lowerCutOrderIsoEReal (A : LowerCut) (q : ℚ) :
    q ∈ A ↔ ((q : ℝ) : EReal) < lowerCutOrderIsoEReal A := by
  have h : q ∈ lowerCutOrderIsoEReal.symm (lowerCutOrderIsoEReal A) ↔
      ((q : ℝ) : EReal) < lowerCutOrderIsoEReal A := mem_erealToLowerCut _ q
  rwa [lowerCutOrderIsoEReal.symm_apply_apply] at h

private theorem posMulNonneg_eq_erealToLowerCut (S : LowerCut) (hS : S.IsFiniteNonneg)
    (A : LowerCut) (hA : A.IsNonneg) :
    LowerCut.posMulNonneg S hS A hA =
      erealToLowerCut (lowerCutOrderIsoEReal S * lowerCutOrderIsoEReal A) := by
  obtain ⟨s, hs0, hs_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS
  refine SetLike.ext fun q ↦ ?_
  rw [mem_erealToLowerCut, ← hs_coe]
  change (q < 0 ∨ ∃ u ∈ S, ∃ v ∈ A, 0 ≤ u ∧ 0 ≤ v ∧ u * v = q) ↔
    ((q : ℝ) : EReal) < (s : EReal) * lowerCutOrderIsoEReal A
  by_cases hA_top : A = ⊤
  · subst hA_top; rw [lowerCutOrderIsoEReal_top]
    rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
    · have hS0 : S = 0 := lowerCutOrderIsoEReal.injective
        (hs_coe.symm.trans (by rw [← hs_eq, EReal.coe_zero, lowerCutOrderIsoEReal_zero]))
      subst hS0; rw [← hs_eq, EReal.coe_zero, zero_mul, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      refine ⟨?_, fun hq ↦ Or.inl (by exact_mod_cast hq)⟩
      rintro (hq | ⟨u, hu0, _, _, hu_ge, _, _⟩)
      · exact_mod_cast hq
      · change u < 0 at hu0; linarith
    · rw [EReal.coe_mul_top_of_pos hs_pos]
      refine ⟨fun _ ↦ EReal.coe_lt_top _, fun _ ↦ ?_⟩
      by_cases hq0 : q < 0
      · exact Or.inl hq0
      · have hq_ge : 0 ≤ q := not_lt.1 hq0
        have h0S : (0 : ℚ) ∈ S := by
          have h0lt : (0 : LowerCut) < S := lowerCutOrderIsoEReal.lt_iff_lt.1
            (by rw [lowerCutOrderIsoEReal_zero, ← hs_coe]; exact EReal.coe_lt_coe_iff.2 hs_pos)
          by_contra h0; apply h0lt.not_ge; intro p hpS
          by_contra hp_not; change ¬p < 0 at hp_not
          rcases eq_or_lt_of_le (not_lt.1 hp_not) with rfl | hp_pos
          exacts [h0 hpS, h0 (S.downward hp_pos hpS)]
        obtain ⟨u, huS, hu_pos⟩ := S.no_greatest 0 h0S
        exact Or.inr ⟨u, huS, q / u, Set.mem_univ _, hu_pos.le, div_nonneg hq_ge hu_pos.le,
          mul_div_cancel₀ q hu_pos.ne'⟩
  · obtain ⟨a, ha0, ha_coe⟩ := lowerCut_toReal_of_isFiniteNonneg ⟨hA, hA_top⟩
    rw [← ha_coe, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    refine ⟨?_, ?_⟩
    · rintro (hq | ⟨u, huS, v, hvA, hu0, hv0, rfl⟩)
      · exact lt_of_lt_of_le (by exact_mod_cast hq) (mul_nonneg hs0 ha0)
      · push_cast
        have hus : (u : ℝ) < s := EReal.coe_lt_coe_iff.1
          (hs_coe ▸ (mem_lowerCut_iff_lt_lowerCutOrderIsoEReal S u).1 huS)
        have hva : (v : ℝ) < a := EReal.coe_lt_coe_iff.1
          (ha_coe ▸ (mem_lowerCut_iff_lt_lowerCutOrderIsoEReal A v).1 hvA)
        nlinarith [show (0 : ℝ) ≤ (u : ℝ) by exact_mod_cast hu0,
          show (0 : ℝ) ≤ (v : ℝ) by exact_mod_cast hv0]
    · intro hq_lt
      by_cases hq0 : q < 0
      · exact Or.inl hq0
      · have hq_ge : 0 ≤ q := not_lt.1 hq0
        have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
        have hsa_pos : 0 < s * a := lt_of_le_of_lt hq_nonneg hq_lt
        have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦ by
          rw [← h0, zero_mul] at hsa_pos; exact lt_irrefl 0 hsa_pos
        have ha_pos : 0 < a := lt_of_le_of_ne ha0 fun h0 ↦ by
          rw [← h0, mul_zero] at hsa_pos; exact lt_irrefl 0 hsa_pos
        obtain ⟨u, ⟨hu_gt, hu_lt⟩⟩ := exists_rat_btwn ((div_lt_iff₀ ha_pos).2 hq_lt)
        have hu0_real : (0 : ℝ) < (u : ℝ) := lt_of_le_of_lt (div_nonneg hq_nonneg ha0) hu_gt
        have hu0 : (0 : ℚ) < u := by exact_mod_cast hu0_real
        have huS : u ∈ S := (mem_lowerCut_iff_lt_lowerCutOrderIsoEReal S u).2
          (hs_coe ▸ EReal.coe_lt_coe_iff.2 hu_lt)
        have hqu_lt : (q / u : ℚ) ∈ A := by
          refine (mem_lowerCut_iff_lt_lowerCutOrderIsoEReal A (q / u)).2 ?_
          rw [← ha_coe, EReal.coe_lt_coe_iff]; push_cast
          rw [div_lt_iff₀ hu0_real]; linarith [(div_lt_iff₀ ha_pos).1 hu_gt]
        exact Or.inr ⟨u, huS, q / u, hqu_lt, hu0.le, div_nonneg hq_ge hu0.le,
          mul_div_cancel₀ q hu0.ne'⟩

/-- The order isomorphism `lowerCutOrderIsoEReal : LowerCut ≃o EReal` carries `LowerCut.posMul`
to left multiplication in `EReal`. -/
theorem lowerCutOrderIsoEReal_posMul (S : LowerCut) (hS : S.IsFiniteNonneg) (A : LowerCut) :
    lowerCutOrderIsoEReal (S.posMul hS A) =
      lowerCutOrderIsoEReal S * lowerCutOrderIsoEReal A := by
  obtain ⟨s, hs0, hs_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS
  by_cases hA : A.IsNonneg
  · rw [LowerCut.posMul_of_isNonneg S hS hA, posMulNonneg_eq_erealToLowerCut]
    exact lowerCutOrderIsoEReal.apply_symm_apply _
  · rw [LowerCut.posMul_of_not_isNonneg S hS hA, lowerCutOrderIsoEReal_opp,
      posMulNonneg_eq_erealToLowerCut, lowerCutOrderIsoEReal_opp, ← hs_coe,
      ereal_mul_neg_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hs0) (EReal.coe_ne_top _)]
    change -lowerCutOrderIsoEReal (lowerCutOrderIsoEReal.symm
      (-((s : EReal) * lowerCutOrderIsoEReal A))) = _
    rw [lowerCutOrderIsoEReal.apply_symm_apply, neg_neg]

private lemma mem_upperCut_iff_lt_upperCutOrderIsoEReal (B : UpperCut) (q : ℚ) :
    q ∈ B ↔ upperCutOrderIsoEReal B < ((q : ℝ) : EReal) := by
  refine ⟨fun hq ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨q', hq'B, hq'q⟩ := B.no_least q hq
    rw [upperCutOrderIsoEReal_apply, upperCutToEReal_eq_iInf]
    exact lt_of_le_of_lt (iInf₂_le q' hq'B)
      (EReal.coe_lt_coe_iff.2 (Rat.cast_lt (K := ℝ).2 hq'q))
  · rw [upperCutOrderIsoEReal_apply, upperCutToEReal_eq_iInf] at hlt
    by_contra hnot
    refine not_lt_of_ge (le_iInf₂ fun p hpB ↦ EReal.coe_le_coe_iff.2
      (Rat.cast_le (K := ℝ).2 ?_)) hlt
    by_contra hpq; exact hnot (B.upward (not_le.1 hpq) hpB)

private theorem exists_rat_btwn_ereal' {x y : EReal} (hxy : x < y) :
    ∃ q : ℚ, x < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < y := by
  induction x using EReal.rec with
  | bot => induction y using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hxy).elim
    | coe s => obtain ⟨q, hqs⟩ := exists_rat_lt s
               exact ⟨q, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 hqs⟩
    | top => exact ⟨0, EReal.bot_lt_coe ((0 : ℚ) : ℝ), EReal.coe_lt_top ((0 : ℚ) : ℝ)⟩
  | coe r => induction y using EReal.rec with
    | bot => exact (not_lt_bot hxy).elim
    | coe s => obtain ⟨q, ⟨hrq, hqs⟩⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hxy)
               exact ⟨q, EReal.coe_lt_coe_iff.2 hrq, EReal.coe_lt_coe_iff.2 hqs⟩
    | top => obtain ⟨q, hrq⟩ := exists_rat_gt r
             exact ⟨q, EReal.coe_lt_coe_iff.2 hrq, EReal.coe_lt_top _⟩
  | top => exact (not_top_lt hxy).elim

/-- The order isomorphism `upperCutOrderIsoEReal : UpperCut ≃o EReal` carries `UpperCut.posMul`
to left multiplication in `EReal` (matching `0 * ⊤ = 0` at $T = N_U, B = \emptyset$). -/
theorem upperCutOrderIsoEReal_posMul (T : UpperCut) (hT : T.IsFiniteNonneg) (B : UpperCut) :
    upperCutOrderIsoEReal (T.posMul hT B) =
      upperCutOrderIsoEReal T * upperCutOrderIsoEReal B := by
  by_cases hT0 : T = 0
  · subst hT0; rw [UpperCut.posMul_zero, upperCutOrderIsoEReal_zero, zero_mul]
  · obtain ⟨t, ht_pos, ht_coe⟩ := upperCut_pos_of_isFiniteNonneg_ne_zero hT hT0
    have haux : ∀ (Y : UpperCut) (hY : Y.IsNonneg),
        upperCutOrderIsoEReal (UpperCut.posMulNonneg T hT Y hY) =
          upperCutOrderIsoEReal T * upperCutOrderIsoEReal Y := by
      intro Y hY
      by_cases hY_top : Y = ⊤
      · subst hY_top
        have hmul_top : UpperCut.posMulNonneg T hT ⊤ hY = ⊤ := by
          refine SetLike.ext fun q ↦ ?_
          change (∃ u ∈ T, ∃ v ∈ (⊤ : UpperCut), u * v = q) ↔ q ∈ (⊤ : UpperCut)
          exact ⟨fun ⟨_, _, _, hv, _⟩ ↦ hv, fun h ↦ h.elim⟩
        rw [hmul_top, upperCutOrderIsoEReal_top, ← ht_coe, EReal.coe_mul_top_of_pos ht_pos]
      · obtain ⟨y, hy0, hy_coe⟩ := upperCut_toReal_of_isFiniteNonneg ⟨hY, hY_top⟩
        rw [← ht_coe, ← hy_coe, ← EReal.coe_mul]
        apply le_antisymm
        · by_contra! hlt
          obtain ⟨q, ⟨hq_gt, hq_lt⟩⟩ := exists_rat_btwn_ereal' hlt
          obtain ⟨v, ⟨hv_gt, hv_lt⟩⟩ := exists_rat_btwn
            ((lt_div_iff₀ ht_pos).2 (mul_comm t y ▸ EReal.coe_lt_coe_iff.1 hq_gt))
          have hv_pos_real : 0 < (v : ℝ) := lt_of_le_of_lt hy0 hv_gt
          have hvY : v ∈ Y := (mem_upperCut_iff_lt_upperCutOrderIsoEReal Y v).2
            (hy_coe ▸ EReal.coe_lt_coe_iff.2 hv_gt)
          obtain ⟨u, ⟨hu_gt, hu_lt⟩⟩ := exists_rat_btwn
            ((lt_div_iff₀ (a := t) (b := (q : ℝ)) (c := (v : ℝ)) hv_pos_real).2
              (by linarith [(lt_div_iff₀ ht_pos).1 hv_lt]))
          have huT : u ∈ T := (mem_upperCut_iff_lt_upperCutOrderIsoEReal T u).2
            (ht_coe ▸ EReal.coe_lt_coe_iff.2 hu_gt)
          have huv_lt : u * v < q := by
            rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact (lt_div_iff₀ hv_pos_real).1 hu_lt
          exact not_lt_of_ge ((mem_upperCut_iff_lt_upperCutOrderIsoEReal _ q).1
            ((UpperCut.posMulNonneg T hT Y hY).upward huv_lt ⟨u, huT, v, hvY, rfl⟩)).le hq_lt
        · rw [upperCutOrderIsoEReal_apply, upperCutToEReal_eq_iInf]
          refine le_iInf₂ fun q ⟨u, huT, v, hvY, hq⟩ ↦ ?_; subst hq
          have htu : t < (u : ℝ) := EReal.coe_lt_coe_iff.1
            (ht_coe ▸ (mem_upperCut_iff_lt_upperCutOrderIsoEReal T u).1 huT)
          have hyv : y < (v : ℝ) := EReal.coe_lt_coe_iff.1
            (hy_coe ▸ (mem_upperCut_iff_lt_upperCutOrderIsoEReal Y v).1 hvY)
          rw [EReal.coe_le_coe_iff]; push_cast; nlinarith
    by_cases hB : B.IsNonneg
    · rw [UpperCut.posMul_of_ne_zero_of_isNonneg hT hT0 hB]; exact haux B hB
    · rw [UpperCut.posMul_of_ne_zero_of_not_isNonneg hT hT0 hB, upperCutOrderIsoEReal_opp,
        haux B.opp (upperCut_opp_isNonneg_of_not_isNonneg hB), upperCutOrderIsoEReal_opp, ← ht_coe,
        ereal_mul_neg_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht_pos.le) (EReal.coe_ne_top _),
        neg_neg]

/-- Section 7: for every ordinary $A \in \mathcal{L} \setminus \{\emptyset, \mathbb{Q}\}$ and
$S \in \mathcal{L}_+'$, $S \cdot A = (S \cdot A^*)^*$. -/
theorem LowerCut.posMul_eq_opp_mul_opp_of_isOrdinary (S : LowerCut) (hS : S.IsFiniteNonneg)
    {A : LowerCut} (_ : A.IsOrdinary) : S.posMul hS A = (S.posMul hS A.opp).opp := by
  obtain ⟨s, hs0, hs_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS
  exact lowerCutOrderIsoEReal.injective (by
    rw [lowerCutOrderIsoEReal_posMul, lowerCutOrderIsoEReal_opp, lowerCutOrderIsoEReal_posMul,
      lowerCutOrderIsoEReal_opp, ← hs_coe,
      ereal_mul_neg_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hs0) (EReal.coe_ne_top _), neg_neg])

/-- Section 7: for every ordinary $B \in \mathcal{U} \setminus \{\emptyset, \mathbb{Q}\}$ and
$T \in \mathcal{U}_+'$, $T \cdot B = (T \cdot B^*)^*$. -/
theorem UpperCut.posMul_eq_opp_mul_opp_of_isOrdinary (T : UpperCut) (hT : T.IsFiniteNonneg)
    {B : UpperCut} (_ : B.IsOrdinary) : T.posMul hT B = (T.posMul hT B.opp).opp := by
  obtain ⟨t, ht0, ht_coe⟩ := upperCut_toReal_of_isFiniteNonneg hT
  exact upperCutOrderIsoEReal.injective (by
    rw [upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal_opp, upperCutOrderIsoEReal_posMul,
      upperCutOrderIsoEReal_opp, ← ht_coe,
      ereal_mul_neg_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht0) (EReal.coe_ne_top _), neg_neg])

/-! #### Boundary, unit, zero, and Theorem `\label{ThmMultiplicationLower}` laws -/

/-- Theorem `\label{ThmMultiplicationLower}` (d): $N_L \cdot A = N_L$ for $A \in \mathcal{L}$. -/
theorem lowerCut_zero_mul (h0 : (0 : LowerCut).IsFiniteNonneg) (A : LowerCut) :
    (0 : LowerCut).posMul h0 A = 0 := lowerCutOrderIsoEReal.injective
  (by rw [lowerCutOrderIsoEReal_posMul, lowerCutOrderIsoEReal_zero, zero_mul])

/-- Theorem `\label{ThmMultiplicationLower}` (c): $O_L \cdot A = A$ for $A \in \mathcal{L}$. -/
theorem lowerCut_one_mul (h1 : LowerCut.one.IsFiniteNonneg) (A : LowerCut) :
    LowerCut.one.posMul h1 A = A := lowerCutOrderIsoEReal.injective
  (by rw [lowerCutOrderIsoEReal_posMul, lowerCutOrderIsoEReal_one, one_mul])

/-- Section 7 boundary law on $\mathcal{L}$: $S \cdot \emptyset = \emptyset$ for all
$S \in \mathcal{L}_+' \setminus \{N_L\}$. -/
theorem lowerCut_mul_bot_of_ne_zero {S : LowerCut} (hS : S.IsFiniteNonneg) (hS0 : S ≠ 0) :
    S.posMul hS ⊥ = ⊥ := by
  obtain ⟨s, hs_pos, hs_coe⟩ := lowerCut_pos_of_isFiniteNonneg_ne_zero hS hS0
  exact lowerCutOrderIsoEReal.injective (by
    rw [lowerCutOrderIsoEReal_posMul, lowerCutOrderIsoEReal_bot, ← hs_coe,
      EReal.coe_mul_bot_of_pos hs_pos])

/-- Section 7 boundary law on $\mathcal{L}$: $S \cdot \mathbb{Q} = \mathbb{Q}$ for all
$S \in \mathcal{L}_+' \setminus \{N_L\}$. -/
theorem lowerCut_mul_top_of_ne_zero {S : LowerCut} (hS : S.IsFiniteNonneg) (hS0 : S ≠ 0) :
    S.posMul hS ⊤ = ⊤ := by
  obtain ⟨s, hs_pos, hs_coe⟩ := lowerCut_pos_of_isFiniteNonneg_ne_zero hS hS0
  exact lowerCutOrderIsoEReal.injective (by
    rw [lowerCutOrderIsoEReal_posMul, lowerCutOrderIsoEReal_top, ← hs_coe,
      EReal.coe_mul_top_of_pos hs_pos])

/-- Dual of Theorem `\label{ThmMultiplicationLower}` (d) on $\mathcal{U}$: $N_U \cdot B = N_U$
for all $B \in \mathcal{U}$. -/
theorem upperCut_zero_mul (h0 : (0 : UpperCut).IsFiniteNonneg) (B : UpperCut) :
    (0 : UpperCut).posMul h0 B = 0 := upperCutOrderIsoEReal.injective
  (by rw [upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal_zero, zero_mul])

/-- Dual of Theorem `\label{ThmMultiplicationLower}` (c) on $\mathcal{U}$: $O_U \cdot B = B$
for all $B \in \mathcal{U}$. -/
theorem upperCut_one_mul (h1 : UpperCut.one.IsFiniteNonneg) (B : UpperCut) :
    UpperCut.one.posMul h1 B = B := upperCutOrderIsoEReal.injective
  (by rw [upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal_one, one_mul])

/-- Section 7 boundary law on $\mathcal{U}$: $T \cdot \emptyset = \emptyset$ for all
$T \in \mathcal{U}_+' \setminus \{N_U\}$. -/
theorem upperCut_mul_top_of_ne_zero {T : UpperCut} (hT : T.IsFiniteNonneg) (hT0 : T ≠ 0) :
    T.posMul hT ⊤ = ⊤ := by
  obtain ⟨t, ht_pos, ht_coe⟩ := upperCut_pos_of_isFiniteNonneg_ne_zero hT hT0
  exact upperCutOrderIsoEReal.injective (by
    rw [upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal_top, ← ht_coe,
      EReal.coe_mul_top_of_pos ht_pos])

/-- Section 7 boundary law on $\mathcal{U}$: $T \cdot \mathbb{Q} = \mathbb{Q}$ for all
$T \in \mathcal{U}_+' \setminus \{N_U\}$. -/
theorem upperCut_mul_bot_of_ne_zero {T : UpperCut} (hT : T.IsFiniteNonneg) (hT0 : T ≠ 0) :
    T.posMul hT ⊥ = ⊥ := by
  obtain ⟨t, ht_pos, ht_coe⟩ := upperCut_pos_of_isFiniteNonneg_ne_zero hT hT0
  exact upperCutOrderIsoEReal.injective (by
    rw [upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal_bot, ← ht_coe,
      EReal.coe_mul_bot_of_pos ht_pos])

/-- Theorem `\label{ThmMultiplicationLower}` (a): $S \cdot (A_1 + A_2) = (S \cdot A_1) +
(S \cdot A_2)$ for $S \in \mathcal{L}_+'$ and $A_1, A_2 \in \mathcal{L}$. -/
theorem lowerCut_mul_add (S : LowerCut) (hS : S.IsFiniteNonneg) (A₁ A₂ : LowerCut) :
    S.posMul hS (A₁ + A₂) = S.posMul hS A₁ + S.posMul hS A₂ := by
  obtain ⟨s, hs0, hs_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS
  have hadd : ∀ X Y : LowerCut,
      lowerCutOrderIsoEReal (X + Y) = lowerCutOrderIsoEReal X + lowerCutOrderIsoEReal Y :=
    lowerCutAddEquivEReal.map_add
  exact lowerCutOrderIsoEReal.injective (by
    rw [lowerCutOrderIsoEReal_posMul, hadd, hadd, lowerCutOrderIsoEReal_posMul,
      lowerCutOrderIsoEReal_posMul, ← hs_coe]
    exact EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hs0) (EReal.coe_ne_top _) _ _)

/-- Closure of $\mathcal{L}_+'$ under multiplication. -/
theorem LowerCut.isFiniteNonneg_posMul {S₁ S₂ : LowerCut}
    (hS₁ : S₁.IsFiniteNonneg) (hS₂ : S₂.IsFiniteNonneg) :
    (S₁.posMul hS₁ S₂).IsFiniteNonneg := by
  obtain ⟨s₁, hs₁0, hs₁_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS₁
  obtain ⟨s₂, hs₂0, hs₂_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS₂
  refine ⟨?_, fun htop ↦ EReal.coe_ne_top (s₁ * s₂) ?_⟩
  · rw [LowerCut.IsNonneg, ← lowerCutOrderIsoEReal.le_iff_le, lowerCutOrderIsoEReal_zero,
      lowerCutOrderIsoEReal_posMul, ← hs₁_coe, ← hs₂_coe, ← EReal.coe_mul]
    exact EReal.coe_nonneg.2 (mul_nonneg hs₁0 hs₂0)
  · rw [EReal.coe_mul, hs₁_coe, hs₂_coe, ← lowerCutOrderIsoEReal_posMul S₁ hS₁ S₂, htop,
      lowerCutOrderIsoEReal_top]

/-- Theorem `\label{ThmMultiplicationLower}` (b): $S_1 \cdot (S_2 \cdot A) =
(S_1 \cdot S_2) \cdot A$ for $S_1, S_2 \in \mathcal{L}_+'$ and $A \in \mathcal{L}$. -/
theorem lowerCut_mul_assoc (S₁ S₂ : LowerCut) (hS₁ : S₁.IsFiniteNonneg) (hS₂ : S₂.IsFiniteNonneg)
    (A : LowerCut) : S₁.posMul hS₁ (S₂.posMul hS₂ A) =
      (S₁.posMul hS₁ S₂).posMul (LowerCut.isFiniteNonneg_posMul hS₁ hS₂) A :=
  lowerCutOrderIsoEReal.injective (by simp only [lowerCutOrderIsoEReal_posMul, mul_assoc])

/-- Theorem `\label{ThmMultiplicationLower}` (monotonicity): $A_1 \leq A_2 \implies
S \cdot A_1 \leq S \cdot A_2$ for $S \in \mathcal{L}_+'$ and $A_1, A_2 \in \mathcal{L}$. -/
theorem lowerCut_mul_mono (S : LowerCut) (hS : S.IsFiniteNonneg) {A₁ A₂ : LowerCut}
    (hA : A₁ ≤ A₂) : S.posMul hS A₁ ≤ S.posMul hS A₂ := by
  obtain ⟨s, hs0, hs_coe⟩ := lowerCut_toReal_of_isFiniteNonneg hS
  rw [← lowerCutOrderIsoEReal.le_iff_le, lowerCutOrderIsoEReal_posMul,
    lowerCutOrderIsoEReal_posMul, ← hs_coe]
  exact mul_le_mul_of_nonneg_left (lowerCutOrderIsoEReal.monotone hA) (EReal.coe_nonneg.2 hs0)

/-- Dual of Theorem `\label{ThmMultiplicationLower}` (a) on $\mathcal{U}$:
$T \cdot (B_1 + B_2) = (T \cdot B_1) + (T \cdot B_2)$ for $T \in \mathcal{U}_+'$ and
$B_1, B_2 \in \mathcal{U}$. -/
theorem upperCut_mul_add (T : UpperCut) (hT : T.IsFiniteNonneg) (B₁ B₂ : UpperCut) :
    T.posMul hT (B₁ + B₂) = T.posMul hT B₁ + T.posMul hT B₂ := by
  obtain ⟨t, ht0, ht_coe⟩ := upperCut_toReal_of_isFiniteNonneg hT
  have ht_nonneg : (0 : EReal) ≤ (t : EReal) := EReal.coe_nonneg.2 ht0
  exact upperCutOrderIsoEReal.injective (by
    rw [upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal_add, upperCutOrderIsoEReal_add,
      upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal_posMul, infAdd_eq, infAdd_eq, ← ht_coe,
      ereal_mul_neg_of_nonneg_of_ne_top ht_nonneg (EReal.coe_ne_top _),
      EReal.left_distrib_of_nonneg_of_ne_top ht_nonneg (EReal.coe_ne_top _),
      ereal_mul_neg_of_nonneg_of_ne_top ht_nonneg (EReal.coe_ne_top _),
      ereal_mul_neg_of_nonneg_of_ne_top ht_nonneg (EReal.coe_ne_top _)])

/-- Closure of $\mathcal{U}_+'$ under multiplication. -/
theorem UpperCut.isFiniteNonneg_posMul {T₁ T₂ : UpperCut}
    (hT₁ : T₁.IsFiniteNonneg) (hT₂ : T₂.IsFiniteNonneg) :
    (T₁.posMul hT₁ T₂).IsFiniteNonneg := by
  obtain ⟨t₁, ht₁0, ht₁_coe⟩ := upperCut_toReal_of_isFiniteNonneg hT₁
  obtain ⟨t₂, ht₂0, ht₂_coe⟩ := upperCut_toReal_of_isFiniteNonneg hT₂
  refine ⟨?_, fun htop ↦ EReal.coe_ne_top (t₁ * t₂) ?_⟩
  · rw [UpperCut.IsNonneg, ← upperCutOrderIsoEReal.le_iff_le, upperCutOrderIsoEReal_zero,
      upperCutOrderIsoEReal_posMul, ← ht₁_coe, ← ht₂_coe, ← EReal.coe_mul]
    exact EReal.coe_nonneg.2 (mul_nonneg ht₁0 ht₂0)
  · rw [EReal.coe_mul, ht₁_coe, ht₂_coe, ← upperCutOrderIsoEReal_posMul T₁ hT₁ T₂, htop,
      upperCutOrderIsoEReal_top]

/-- Dual of Theorem `\label{ThmMultiplicationLower}` (b) on $\mathcal{U}$:
$T_1 \cdot (T_2 \cdot B) = (T_1 \cdot T_2) \cdot B$ for $T_1, T_2 \in \mathcal{U}_+'$ and
$B \in \mathcal{U}$. -/
theorem upperCut_mul_assoc (T₁ T₂ : UpperCut) (hT₁ : T₁.IsFiniteNonneg) (hT₂ : T₂.IsFiniteNonneg)
    (B : UpperCut) : T₁.posMul hT₁ (T₂.posMul hT₂ B) =
      (T₁.posMul hT₁ T₂).posMul (UpperCut.isFiniteNonneg_posMul hT₁ hT₂) B :=
  upperCutOrderIsoEReal.injective (by simp only [upperCutOrderIsoEReal_posMul, mul_assoc])

/-- Dual of Theorem `\label{ThmMultiplicationLower}` (monotonicity) on $\mathcal{U}$:
$B_1 \leq B_2 \implies T \cdot B_1 \leq T \cdot B_2$ for $T \in \mathcal{U}_+'$ and
$B_1, B_2 \in \mathcal{U}$. -/
theorem upperCut_mul_mono (T : UpperCut) (hT : T.IsFiniteNonneg) {B₁ B₂ : UpperCut}
    (hB : B₁ ≤ B₂) : T.posMul hT B₁ ≤ T.posMul hT B₂ := by
  obtain ⟨t, ht0, ht_coe⟩ := upperCut_toReal_of_isFiniteNonneg hT
  rw [← upperCutOrderIsoEReal.le_iff_le, upperCutOrderIsoEReal_posMul,
    upperCutOrderIsoEReal_posMul, ← ht_coe]
  exact mul_le_mul_of_nonneg_left (upperCutOrderIsoEReal.monotone hB) (EReal.coe_nonneg.2 ht0)

end CutMultiplication

/-! ### Corollary 7.2: Conlinear spaces -/

section ConlinearSpaces

/-- Hamel's (2005) conlinear space structure over $\mathbb{R}_+$ (`ℝ≥0`): a commutative monoid
`(Z, add, zero)` equipped with a non-negative real scalar multiplication `smul : ℝ≥0 → Z → Z`
satisfying distributivity over both addition laws, associativity, unit action, and zero
annihilation. -/
def IsConlinearSpace (Z : Type*) (add : Z → Z → Z) (zero : Z) (smul : ℝ≥0 → Z → Z) : Prop :=
  (∀ z₁ z₂ z₃ : Z, add (add z₁ z₂) z₃ = add z₁ (add z₂ z₃)) ∧
    (∀ z₁ z₂ : Z, add z₁ z₂ = add z₂ z₁) ∧ (∀ z : Z, add zero z = z) ∧ (∀ z : Z, add z zero = z) ∧
    (∀ (s t : ℝ≥0) (z z₁ z₂ : Z),
      smul s (add z₁ z₂) = add (smul s z₁) (smul s z₂) ∧
      smul (s + t) z = add (smul s z) (smul t z) ∧
      smul (s * t) z = smul s (smul t z) ∧ smul 1 z = z ∧ smul 0 z = zero)

/-- Definitional unfolding of `IsConlinearSpace`. -/
theorem isConlinearSpace_def (Z : Type*) (add : Z → Z → Z) (zero : Z) (smul : ℝ≥0 → Z → Z) :
    IsConlinearSpace Z add zero smul =
      ((∀ z₁ z₂ z₃ : Z, add (add z₁ z₂) z₃ = add z₁ (add z₂ z₃)) ∧
        (∀ z₁ z₂ : Z, add z₁ z₂ = add z₂ z₁) ∧
        (∀ z : Z, add zero z = z) ∧ (∀ z : Z, add z zero = z) ∧
        (∀ (s t : ℝ≥0) (z z₁ z₂ : Z),
          smul s (add z₁ z₂) = add (smul s z₁) (smul s z₂) ∧
          smul (s + t) z = add (smul s z) (smul t z) ∧
          smul (s * t) z = smul s (smul t z) ∧ smul 1 z = z ∧ smul 0 z = zero)) := rfl

/-- Logical characterization of `IsConlinearSpace`. -/
@[simp, grind =]
theorem isConlinearSpace_iff {Z : Type*} {add : Z → Z → Z} {zero : Z} {smul : ℝ≥0 → Z → Z} :
    IsConlinearSpace Z add zero smul ↔
      (∀ z₁ z₂ z₃ : Z, add (add z₁ z₂) z₃ = add z₁ (add z₂ z₃)) ∧
        (∀ z₁ z₂ : Z, add z₁ z₂ = add z₂ z₁) ∧
        (∀ z : Z, add zero z = z) ∧ (∀ z : Z, add z zero = z) ∧
        (∀ (s t : ℝ≥0) (z z₁ z₂ : Z),
          smul s (add z₁ z₂) = add (smul s z₁) (smul s z₂) ∧
          smul (s + t) z = add (smul s z) (smul t z) ∧
          smul (s * t) z = smul s (smul t z) ∧ smul 1 z = z ∧ smul 0 z = zero) := Iff.rfl

private theorem IsConlinearSpace.ofEquiv {Z Z' : Type*} {add : Z → Z → Z} {zero : Z}
    {smul : ℝ≥0 → Z → Z} (h : IsConlinearSpace Z add zero smul)
    (e : Z ≃ Z') {add' : Z' → Z' → Z'} {zero' : Z'} {smul' : ℝ≥0 → Z' → Z'}
    (hzero : e zero = zero') (hadd : ∀ a b : Z, e (add a b) = add' (e a) (e b))
    (hsmul : ∀ (s : ℝ≥0) (a : Z), e (smul s a) = smul' s (e a)) :
    IsConlinearSpace Z' add' zero' smul' := by
  obtain ⟨hassoc, hcomm, hzero_l, hzero_r, hlaws⟩ := h
  refine ⟨fun x₁ x₂ x₃ ↦ ?_, fun x₁ x₂ ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun s t x x₁ x₂ ↦ ?_⟩
  · simpa only [hadd, e.apply_symm_apply] using
      congrArg e (hassoc (e.symm x₁) (e.symm x₂) (e.symm x₃))
  · simpa only [hadd, e.apply_symm_apply] using congrArg e (hcomm (e.symm x₁) (e.symm x₂))
  · simpa only [hzero, hadd, e.apply_symm_apply] using congrArg e (hzero_l (e.symm x))
  · simpa only [hzero, hadd, e.apply_symm_apply] using congrArg e (hzero_r (e.symm x))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hlaws s t (e.symm x) (e.symm x₁) (e.symm x₂)
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply x₁, ← e.apply_symm_apply x₂]
    simp only [← hadd, ← hsmul, ← hzero, h1, h2, h3, h4, h5, and_self]

private theorem nnreal_add_coe_mul_ereal (s t : ℝ≥0) (x : EReal) :
    (((s + t : ℝ≥0) : ℝ) : EReal) * x = ((s : ℝ) : EReal) * x + ((t : ℝ) : EReal) * x := by
  rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hspos
  · obtain rfl := NNReal.coe_eq_zero.1 hs0.symm; simp
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | htpos
  · obtain rfl := NNReal.coe_eq_zero.1 ht0.symm; simp
  induction x using EReal.rec with
  | bot => rw [NNReal.coe_add, EReal.coe_mul_bot_of_pos (add_pos hspos htpos),
      EReal.coe_mul_bot_of_pos hspos, EReal.coe_mul_bot_of_pos htpos, EReal.bot_add]
  | coe r => rw [NNReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  | top => rw [NNReal.coe_add, EReal.coe_mul_top_of_pos (add_pos hspos htpos),
      EReal.coe_mul_top_of_pos hspos, EReal.coe_mul_top_of_pos htpos, EReal.top_add_top]

/-- Every $s \in \mathbb{R}_+$ induces a cut in $\mathcal{L}_+'$. -/
theorem LowerCut.isFiniteNonneg_of_nnreal (s : ℝ≥0) :
    (erealToLowerCut ((s : ℝ) : EReal)).IsFiniteNonneg := by
  have heq : lowerCutOrderIsoEReal (erealToLowerCut ((s : ℝ) : EReal)) = ((s : ℝ) : EReal) :=
    lowerCutOrderIsoEReal.apply_symm_apply _
  refine ⟨?_, fun htop ↦ EReal.coe_ne_top (s : ℝ) ?_⟩
  · rw [LowerCut.IsNonneg, ← lowerCutOrderIsoEReal.le_iff_le, lowerCutOrderIsoEReal_zero, heq]
    exact EReal.coe_nonneg.2 s.coe_nonneg
  · rw [← heq, htop, lowerCutOrderIsoEReal_top]

/-- Non-negative real scalar multiplication on $\mathcal{L}$ induced by `LowerCut.posMul`. -/
def LowerCut.nnrealSmul (s : ℝ≥0) (A : LowerCut) : LowerCut :=
  (erealToLowerCut ((s : ℝ) : EReal)).posMul (LowerCut.isFiniteNonneg_of_nnreal s) A

private theorem lowerCutOrderIsoEReal_nnrealSmul (s : ℝ≥0) (A : LowerCut) :
    lowerCutOrderIsoEReal (LowerCut.nnrealSmul s A) =
      ((s : ℝ) : EReal) * lowerCutOrderIsoEReal A := by
  rw [LowerCut.nnrealSmul, lowerCutOrderIsoEReal_posMul]
  exact congrArg (· * lowerCutOrderIsoEReal A)
    (lowerCutOrderIsoEReal.apply_symm_apply ((s : ℝ) : EReal))

/-- Every $t \in \mathbb{R}_+$ induces a cut in $\mathcal{U}_+'$. -/
theorem UpperCut.isFiniteNonneg_of_nnreal (t : ℝ≥0) :
    (upperCutOrderIsoEReal.symm ((t : ℝ) : EReal)).IsFiniteNonneg := by
  have heq : upperCutOrderIsoEReal (upperCutOrderIsoEReal.symm ((t : ℝ) : EReal)) =
      ((t : ℝ) : EReal) := upperCutOrderIsoEReal.apply_symm_apply _
  refine ⟨?_, fun htop ↦ EReal.coe_ne_top (t : ℝ) ?_⟩
  · rw [UpperCut.IsNonneg, ← upperCutOrderIsoEReal.le_iff_le, upperCutOrderIsoEReal_zero, heq]
    exact EReal.coe_nonneg.2 t.coe_nonneg
  · rw [← heq, htop, upperCutOrderIsoEReal_top]

/-- Non-negative real scalar multiplication on $\mathcal{U}$ induced by `UpperCut.posMul`. -/
def UpperCut.nnrealSmul (t : ℝ≥0) (B : UpperCut) : UpperCut :=
  (upperCutOrderIsoEReal.symm ((t : ℝ) : EReal)).posMul (UpperCut.isFiniteNonneg_of_nnreal t) B

private theorem upperCutOrderIsoEReal_nnrealSmul (t : ℝ≥0) (B : UpperCut) :
    upperCutOrderIsoEReal (UpperCut.nnrealSmul t B) =
      ((t : ℝ) : EReal) * upperCutOrderIsoEReal B := by
  rw [UpperCut.nnrealSmul, upperCutOrderIsoEReal_posMul, upperCutOrderIsoEReal.apply_symm_apply]

/-- $(\mathcal{L}, +, \cdot)$ is a conlinear space over $\mathbb{R}_+$. -/
theorem lowerCut_isConlinearSpace : IsConlinearSpace LowerCut (· + ·) 0 LowerCut.nnrealSmul := by
  have hadd : ∀ X Y : LowerCut,
      lowerCutOrderIsoEReal (X + Y) = lowerCutOrderIsoEReal X + lowerCutOrderIsoEReal Y :=
    lowerCutAddEquivEReal.map_add
  refine ⟨add_assoc, add_comm, zero_add, add_zero, fun s t A A₁ A₂ ↦
    ⟨lowerCut_mul_add _ _ A₁ A₂, lowerCutOrderIsoEReal.injective ?_,
     lowerCutOrderIsoEReal.injective (by simp [lowerCutOrderIsoEReal_nnrealSmul, mul_assoc]),
     lowerCutOrderIsoEReal.injective (by simp [lowerCutOrderIsoEReal_nnrealSmul]),
     lowerCutOrderIsoEReal.injective ?_⟩⟩
  · dsimp only; rw [lowerCutOrderIsoEReal_nnrealSmul, hadd, lowerCutOrderIsoEReal_nnrealSmul,
      lowerCutOrderIsoEReal_nnrealSmul]; exact nnreal_add_coe_mul_ereal s t _
  · simp only [lowerCutOrderIsoEReal_nnrealSmul, NNReal.coe_zero, EReal.coe_zero, zero_mul]
    exact lowerCutOrderIsoEReal_zero.symm

/-- $(\mathcal{U}, +, \cdot)$ is a conlinear space over $\mathbb{R}_+$. -/
theorem upperCut_isConlinearSpace : IsConlinearSpace UpperCut (· + ·) 0 UpperCut.nnrealSmul := by
  refine ⟨add_assoc, add_comm, zero_add, add_zero, fun s t B B₁ B₂ ↦
    ⟨upperCut_mul_add _ _ B₁ B₂, upperCutOrderIsoEReal.injective ?_,
     upperCutOrderIsoEReal.injective (by simp [upperCutOrderIsoEReal_nnrealSmul, mul_assoc]),
     upperCutOrderIsoEReal.injective (by simp [upperCutOrderIsoEReal_nnrealSmul]),
     upperCutOrderIsoEReal.injective ?_⟩⟩
  · dsimp only; rw [upperCutOrderIsoEReal_nnrealSmul, upperCutOrderIsoEReal_add,
      upperCutOrderIsoEReal_nnrealSmul, upperCutOrderIsoEReal_nnrealSmul, infAdd_eq,
      ← ereal_mul_neg_of_nonneg_of_ne_top (EReal.coe_nonneg.2 s.coe_nonneg) (EReal.coe_ne_top _),
      ← ereal_mul_neg_of_nonneg_of_ne_top (EReal.coe_nonneg.2 t.coe_nonneg) (EReal.coe_ne_top _),
      ← nnreal_add_coe_mul_ereal s t, ereal_mul_neg_of_nonneg_of_ne_top
        (EReal.coe_nonneg.2 (s + t).coe_nonneg) (EReal.coe_ne_top _), neg_neg]
  · simp only [upperCutOrderIsoEReal_nnrealSmul, NNReal.coe_zero, EReal.coe_zero, zero_mul]
    exact upperCutOrderIsoEReal_zero.symm

/-- Corollary 7.2 (sup-addition case): $(\overline{\mathbb{R}}, \ssum, \cdot)$ equipped with
non-negative real scalar multiplication is a conlinear space over $\mathbb{R}_+$, transported
from $(\mathcal{L}, +, \cdot)$ via `lowerCutOrderIsoEReal`. -/
theorem ereal_supAdd_isConlinearSpace :
    IsConlinearSpace EReal (· + ·) 0 (fun s x ↦ ((s : ℝ) : EReal) * x) :=
  lowerCut_isConlinearSpace.ofEquiv lowerCutOrderIsoEReal.toEquiv lowerCutOrderIsoEReal_zero
    lowerCutAddEquivEReal.map_add lowerCutOrderIsoEReal_nnrealSmul

/-- Corollary 7.2 (inf-addition case): $(\overline{\mathbb{R}}, \isum, \cdot)$ equipped with
non-negative real scalar multiplication is a conlinear space over $\mathbb{R}_+$, transported
from $(\mathcal{U}, +, \cdot)$ via `upperCutOrderIsoEReal`. -/
theorem ereal_infAdd_isConlinearSpace :
    IsConlinearSpace EReal infAdd 0 (fun s x ↦ ((s : ℝ) : EReal) * x) :=
  upperCut_isConlinearSpace.ofEquiv upperCutOrderIsoEReal.toEquiv upperCutOrderIsoEReal_zero
    upperCutOrderIsoEReal_add upperCutOrderIsoEReal_nnrealSmul

end ConlinearSpaces

end

end Papers.arxiv_2601_02229
