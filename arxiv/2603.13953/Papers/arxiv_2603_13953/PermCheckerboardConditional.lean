module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13953.PermLevelPartitionCard
public import Mathlib.Probability.ConditionalProbability

/-!
# Conditional Distribution of the Random Permutation Checkerboard Copula

This module establishes the five joint corner conditional probabilities `p_{ij\ell}^1 .. p^5`
given `X_k(i/k, j/k) = ℓ/k`, the five-atom conditional distribution of `\widehat{X}_k(u, v)`,
its local and global support sets `M_{st\ell}` and `M_{uv}`, the unconditional point-mass
formulas across all three non-degenerate regimes (`t ≠ s, t + s ≠ 1`; `t = s ≠ 1/2`; `t ≠ s,
t + s = 1`), and all seven marginal corner conditional probabilities under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».permLevelEvent`, `Papers.«arxiv-2603.13953».permCondProb1`, ...,
  `Papers.«arxiv-2603.13953».permCondProb5`, `Papers.«arxiv-2603.13953».condProb_permCorners_one`,
  ..., `Papers.«arxiv-2603.13953».condProb_permCorners_five`: conditioning event and five joint
  corner conditional probabilities.
* `Papers.«arxiv-2603.13953».condProb_randomPermCheckerboard_eq`,
  `Papers.«arxiv-2603.13953».prob_randomPermCheckerboard_eq_sum`: five-atom conditional
  distribution and total-probability expansion of `\widehat{X}_k(u, v)`.
* `Papers.«arxiv-2603.13953».permCheckerboardSupportLocal`,
  `Papers.«arxiv-2603.13953».permCheckerboardSupport`,
  `Papers.«arxiv-2603.13953».ae_randomPermCheckerboard_mem_support`: supports `M_{st\ell}`,
  `M_{uv}`, cardinality/disjointness, and unconditional formulas across all three regimes.
* `Papers.«arxiv-2603.13953».condProb_rightCorner_eq`, ...,
  `Papers.«arxiv-2603.13953».condProb_diagCorner_add_two`: seven marginal corner probabilities.

## Source correspondence

* Section 5 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`):
  `p_{ij\ell}^1 .. p_{ij\ell}^5`, conditional and unconditional distribution of
  `\widehat{X}_k(u, v)`, supports `M_{st\ell}` and `M_{uv}`, and seven marginal corner formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Finset Function MeasureTheory ProbabilityTheory Set

/-! ### 1. Conditioning Event and Five Joint Corner Conditional Probabilities -/

section ConditionalCornerProbs

/-- The level event `{C | X_k(i/k, j/k)(C) = ℓ / k}` on `DiscreteCopula k`. -/
def permLevelEvent (k : ℕ) [NeZero k] (i j : Fin k) (ℓ : ℕ) : Set (DiscreteCopula k) :=
  {C | randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) C =
    (ℓ : ℝ) / k}
/-- Definitional unfolding of `permLevelEvent`. -/
theorem permLevelEvent_def (k : ℕ) [NeZero k] (i j : Fin k) (ℓ : ℕ) : permLevelEvent k i j ℓ =
    {C | randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) C =
      (ℓ : ℝ) / k} := (rfl)
/-- Membership characterization for `permLevelEvent`. -/
@[simp] theorem mem_permLevelEvent_iff {k : ℕ} [NeZero k] {i j : Fin k} {ℓ : ℕ}
    {C : DiscreteCopula k} : C ∈ permLevelEvent k i j ℓ ↔
      randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) C =
        (ℓ : ℝ) / k := Iff.rfl
/-- `C_π` belongs to `permLevelEvent k i j ℓ` iff `π ∈ permLevelSet k i j ℓ`. -/
theorem discreteCopulaPerm_mem_permLevelEvent_iff {k : ℕ} [NeZero k] (i j : Fin k) (ℓ : ℕ)
    (π : Equiv.Perm (Fin k)) :
    discreteCopulaPerm k π ∈ permLevelEvent k i j ℓ ↔ π ∈ permLevelSet k i j ℓ := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [mem_permLevelEvent_iff, randomPermCopula_copulaGridPoint, discreteCopulaPerm_apply,
    Fin.val_castSucc, Fin.val_castSucc, div_left_inj₀ hk, Nat.cast_inj, mem_permLevelSet_iff]
/-- Probability of `permLevelEvent k i j ℓ` under `permCopulaMeasure k` as `|L_{ij\ell}| / k!`. -/
theorem permCopulaMeasure_real_permLevelEvent {k : ℕ} [NeZero k] (i j : Fin k) (ℓ : ℕ) :
    (permCopulaMeasure k).real (permLevelEvent k i j ℓ) =
      ((permLevelSet k i j ℓ).card : ℝ) / (k.factorial : ℝ) := by
  classical
  rw [show permLevelEvent k i j ℓ = {C | C ∈ permLevelEvent k i j ℓ} from rfl,
    permCopulaMeasure_real_setOf]
  congr 2; congr 1; ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    discreteCopulaPerm_mem_permLevelEvent_iff]
/-- Within Fréchet–Hoeffding index bounds, `permLevelEvent k i j ℓ` has positive probability. -/
theorem permCopulaMeasure_level_pos {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    0 < (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  rw [permCopulaMeasure_real_permLevelEvent]
  exact div_pos
    (Nat.cast_pos.mpr (card_permLevelSet_pos_of_bounds i.isLt.le j.isLt.le hℓi hℓj hij))
    (Nat.cast_pos.mpr (Nat.factorial_pos k))
/-- Outside Fréchet–Hoeffding index bounds, `permLevelEvent k i j ℓ` has probability zero. -/
theorem permCopulaMeasure_level_eq_zero_of_not_bounds {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hb : ¬ (ℓ ≤ (i : ℕ) ∧ ℓ ≤ (j : ℕ) ∧ (i : ℕ) + j ≤ k + ℓ)) :
    (permCopulaMeasure k).real (permLevelEvent k i j ℓ) = 0 := by
  rw [permCopulaMeasure_real_permLevelEvent,
    permLevelSet_eq_empty_of_not_bounds i.isLt.le j.isLt.le hb,
    Finset.card_empty, Nat.cast_zero, zero_div]

/-- First conditional corner probability `p_{ij\ell}^1 = (i - ℓ)(j - ℓ) / ((k - i)(k - j))`. -/
def permCondProb1 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : ℝ :=
  ((i : ℝ) - ℓ) * ((j : ℝ) - ℓ) / (((k : ℝ) - i) * ((k : ℝ) - j))
/-- Second conditional corner probability `p_{ij\ell}^2`. -/
def permCondProb2 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : ℝ :=
  ((j : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j) / (((k : ℝ) - i) * ((k : ℝ) - j))
/-- Third conditional corner probability `p_{ij\ell}^3`. -/
def permCondProb3 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : ℝ :=
  ((i : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j) / (((k : ℝ) - i) * ((k : ℝ) - j))
/-- Fourth conditional corner probability `p_{ij\ell}^4`. -/
def permCondProb4 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : ℝ :=
  ((k : ℝ) + ℓ - i - j) * ((k : ℝ) + ℓ - i - j - 1) / (((k : ℝ) - i) * ((k : ℝ) - j))
/-- Fifth conditional corner probability `p_{ij\ell}^5 = (k + ℓ - i - j) / ((k - i)(k - j))`. -/
def permCondProb5 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : ℝ :=
  ((k : ℝ) + ℓ - i - j) / (((k : ℝ) - i) * ((k : ℝ) - j))
/-- Definitional unfolding of `permCondProb1`. -/
theorem permCondProb1_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permCondProb1 k i j ℓ =
    ((i : ℝ) - ℓ) * ((j : ℝ) - ℓ) / (((k : ℝ) - i) * ((k : ℝ) - j)) := (rfl)
/-- Definitional unfolding of `permCondProb2`. -/
theorem permCondProb2_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permCondProb2 k i j ℓ =
    ((j : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j) / (((k : ℝ) - i) * ((k : ℝ) - j)) := (rfl)
/-- Definitional unfolding of `permCondProb3`. -/
theorem permCondProb3_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permCondProb3 k i j ℓ =
    ((i : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j) / (((k : ℝ) - i) * ((k : ℝ) - j)) := (rfl)
/-- Definitional unfolding of `permCondProb4`. -/
theorem permCondProb4_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permCondProb4 k i j ℓ =
    ((k : ℝ) + ℓ - i - j) * ((k : ℝ) + ℓ - i - j - 1) / (((k : ℝ) - i) * ((k : ℝ) - j)) := (rfl)
/-- Definitional unfolding of `permCondProb5`. -/
theorem permCondProb5_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permCondProb5 k i j ℓ =
    ((k : ℝ) + ℓ - i - j) / (((k : ℝ) - i) * ((k : ℝ) - j)) := (rfl)

private lemma sub_fin_pos_real {k : ℕ} (i : Fin k) : (0 : ℝ) < (k : ℝ) - i := by
  have h : (i : ℝ) < k := Nat.cast_lt.mpr i.isLt; linarith
/-- Normalization: the five conditional corner probabilities sum to `1`. -/
theorem permCondProb_sum_eq_one {k : ℕ} (i j : Fin k) (ℓ : ℕ) :
    permCondProb1 k i j ℓ + permCondProb2 k i j ℓ + permCondProb3 k i j ℓ +
        permCondProb4 k i j ℓ + permCondProb5 k i j ℓ = 1 := by
  have hi := (sub_fin_pos_real i).ne'; have hj := (sub_fin_pos_real j).ne'
  simp only [permCondProb1_def, permCondProb2_def, permCondProb3_def, permCondProb4_def,
    permCondProb5_def]; field_simp [hi, hj]; ring

private lemma card_permLevelPart_div {k : ℕ} (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permLevelPart1 k i j ℓ).card : ℝ) / ((permLevelSet k i j ℓ).card : ℝ) =
        permCondProb1 k i j ℓ ∧
      ((permLevelPart2 k i j ℓ).card : ℝ) / ((permLevelSet k i j ℓ).card : ℝ) =
        permCondProb2 k i j ℓ ∧
      ((permLevelPart3 k i j ℓ).card : ℝ) / ((permLevelSet k i j ℓ).card : ℝ) =
        permCondProb3 k i j ℓ ∧
      ((permLevelPart4 k i j ℓ).card : ℝ) / ((permLevelSet k i j ℓ).card : ℝ) =
        permCondProb4 k i j ℓ ∧
      ((permLevelPart5 k i j ℓ).card : ℝ) / ((permLevelSet k i j ℓ).card : ℝ) =
        permCondProb5 k i j ℓ := by
  have hL : ((permLevelSet k i j ℓ).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_permLevelSet_pos_of_bounds i.isLt.le j.isLt.le hℓi hℓj hij)).ne'
  have hrat {a b : ℕ} (hmul : a * ((k - i) * (k - j)) = (permLevelSet k i j ℓ).card * b) {r : ℝ}
      (hr : (b : ℝ) = r) :
      (a : ℝ) / ((permLevelSet k i j ℓ).card : ℝ) = r / (((k : ℝ) - i) * ((k : ℝ) - j)) := by
    have hm := congrArg (Nat.cast (R := ℝ)) hmul
    push_cast [Nat.cast_sub i.isLt.le, Nat.cast_sub j.isLt.le] at hm
    rw [div_eq_div_iff hL (mul_ne_zero (sub_fin_pos_real i).ne' (sub_fin_pos_real j).ne'), ← hr]
    linarith
  have hi1 : (i : ℕ) ≤ k + ℓ := by omega
  have hj1 : (j : ℕ) ≤ k + ℓ - i := by omega
  refine ⟨hrat (card_permLevelPart1_mul_sub i j hℓi hℓj hij)
      (by simp [Nat.cast_sub hℓi, Nat.cast_sub hℓj]),
    hrat (card_permLevelPart2_mul_sub i j hℓi hℓj hij)
      (by simp [Nat.cast_sub hℓj, Nat.cast_sub hj1, Nat.cast_sub hi1]),
    hrat (card_permLevelPart3_mul_sub i j hℓi hℓj hij)
      (by simp [Nat.cast_sub hℓi, Nat.cast_sub hj1, Nat.cast_sub hi1]),
    hrat (card_permLevelPart4_mul_sub i j hℓi hℓj hij) ?_,
    hrat (card_permLevelPart5_mul_sub i j hℓi hℓj hij)
      (by simp [Nat.cast_sub hj1, Nat.cast_sub hi1])⟩
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hr0 : (k : ℝ) + ℓ - i - j = 0 := by
      have : ((i : ℕ) + j : ℝ) = ((k + ℓ : ℕ) : ℝ) := by exact_mod_cast heq
      push_cast at this; linarith
    simp [show k + ℓ - (i : ℕ) - j = 0 by omega, hr0]
  · simp [Nat.cast_sub (show 1 ≤ k + ℓ - (i : ℕ) - j by omega),
      Nat.cast_sub hj1, Nat.cast_sub hi1]

private lemma cond_permLevelEvent_real_eq {k : ℕ} [NeZero k] (i j : Fin k) (ℓ : ℕ)
    (P : DiscreteCopula k → Prop) [DecidablePred P] :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real {C | P C} =
      (((permLevelSet k i j ℓ).filter fun π ↦ P (discreteCopulaPerm k π)).card : ℝ) /
        ((permLevelSet k i j ℓ).card : ℝ) := by
  classical
  have hm : MeasurableSet (permLevelEvent k i j ℓ) := MeasurableSet.of_discrete
  rw [measureReal_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, inv_mul_eq_div, permCopulaMeasure_real_permLevelEvent]
  have hinter : (permCopulaMeasure k).real (permLevelEvent k i j ℓ ∩ {C | P C}) =
      (((permLevelSet k i j ℓ).filter fun π ↦ P (discreteCopulaPerm k π)).card : ℝ) /
        (k.factorial : ℝ) := by
    rw [show permLevelEvent k i j ℓ ∩ {C | P C} = {C | C ∈ permLevelEvent k i j ℓ ∧ P C} from rfl,
      permCopulaMeasure_real_setOf]
    congr 2; congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      discreteCopulaPerm_mem_permLevelEvent_iff]
  rw [hinter, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')]

private lemma condProb_permLevelEvent_of_parts {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ)
    (P : DiscreteCopula k → Prop) (b₁ b₂ b₃ b₄ b₅ : Prop)
    [Decidable b₁] [Decidable b₂] [Decidable b₃] [Decidable b₄] [Decidable b₅]
    (h1 : ∀ π ∈ permLevelPart1 k i j ℓ, P (discreteCopulaPerm k π) ↔ b₁)
    (h2 : ∀ π ∈ permLevelPart2 k i j ℓ, P (discreteCopulaPerm k π) ↔ b₂)
    (h3 : ∀ π ∈ permLevelPart3 k i j ℓ, P (discreteCopulaPerm k π) ↔ b₃)
    (h4 : ∀ π ∈ permLevelPart4 k i j ℓ, P (discreteCopulaPerm k π) ↔ b₄)
    (h5 : ∀ π ∈ permLevelPart5 k i j ℓ, P (discreteCopulaPerm k π) ↔ b₅) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real {C | P C} =
      (if b₁ then permCondProb1 k i j ℓ else 0) + (if b₂ then permCondProb2 k i j ℓ else 0) +
        (if b₃ then permCondProb3 k i j ℓ else 0) + (if b₄ then permCondProb4 k i j ℓ else 0) +
        (if b₅ then permCondProb5 k i j ℓ else 0) := by
  classical
  let Q : Equiv.Perm (Fin k) → Prop := fun π ↦ P (discreteCopulaPerm k π)
  have hpart (S : Finset (Equiv.Perm (Fin k))) (b : Prop) [Decidable b] (hb : ∀ π ∈ S, Q π ↔ b) :
      (S.filter Q).card = if b then S.card else 0 := by
    by_cases h : b
    · simp only [h, ↓reduceIte]; rw [Finset.filter_true_of_mem fun x hx ↦ (hb x hx).mpr h]
    · simp only [h, ↓reduceIte]; rw [Finset.filter_false_of_mem fun x hx ↦ mt (hb x hx).mp h]; simp
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    pairwiseDisjoint_permLevelPart k i j ℓ
  have hdf {A B : Finset (Equiv.Perm (Fin k))} (h : Disjoint A B) :
      Disjoint (A.filter Q) (B.filter Q) :=
    h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [cond_permLevelEvent_real_eq]
  change (((permLevelSet k i j ℓ).filter Q).card : ℝ) / _ = _
  rw [← union_permLevelPart_eq k i j ℓ, Finset.filter_union, Finset.filter_union,
    Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (by simp [hdf d15, hdf d25, hdf d35, hdf d45]),
    Finset.card_union_of_disjoint (by simp [hdf d14, hdf d24, hdf d34]),
    Finset.card_union_of_disjoint (by simp [hdf d13, hdf d23]),
    Finset.card_union_of_disjoint (hdf d12), hpart _ b₁ h1, hpart _ b₂ h2, hpart _ b₃ h3,
    hpart _ b₄ h4, hpart _ b₅ h5, union_permLevelPart_eq k i j ℓ]
  push_cast; simp only [add_div]
  obtain ⟨r1, r2, r3, r4, r5⟩ := card_permLevelPart_div i j hℓi hℓj hij
  have hdiv (n : ℕ) (b : Prop) [Decidable b] (p : ℝ)
      (h : (n : ℝ) / ((permLevelSet k i j ℓ).card : ℝ) = p) :
      (if b then (n : ℝ) else 0) / ((permLevelSet k i j ℓ).card : ℝ) = if b then p else 0 := by
    split_ifs <;> simp [h]
  rw [hdiv _ b₁ _ r1, hdiv _ b₂ _ r2, hdiv _ b₃ _ r3, hdiv _ b₄ _ r4, hdiv _ b₅ _ r5]

private lemma corners_of_part {k : ℕ} [NeZero k] {i j : Fin k} {ℓ : ℕ} {π : Equiv.Perm (Fin k)} :
    (π ∈ permLevelPart1 k i j ℓ →
      discreteCopulaPerm k π i.succ j.castSucc = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 2 : ℕ) : ℝ) / k) ∧
    (π ∈ permLevelPart2 k i j ℓ →
      discreteCopulaPerm k π i.succ j.castSucc = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 1 : ℕ) : ℝ) / k) ∧
    (π ∈ permLevelPart3 k i j ℓ →
      discreteCopulaPerm k π i.succ j.castSucc = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 1 : ℕ) : ℝ) / k) ∧
    (π ∈ permLevelPart4 k i j ℓ →
      discreteCopulaPerm k π i.succ j.castSucc = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = (ℓ : ℝ) / k) ∧
    (π ∈ permLevelPart5 k i j ℓ →
      discreteCopulaPerm k π i.succ j.castSucc = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 1 : ℕ) : ℝ) / k) :=
  ⟨fun h ↦ (mem_permLevelPart1_iff_corners i j (mem_permLevelPart1_iff.mp h).1).mp h,
   fun h ↦ (mem_permLevelPart2_iff_corners i j (mem_permLevelPart2_iff.mp h).1).mp h,
   fun h ↦ (mem_permLevelPart3_iff_corners i j (mem_permLevelPart3_iff.mp h).1).mp h,
   fun h ↦ (mem_permLevelPart4_iff_corners i j (mem_permLevelPart4_iff.mp h).1).mp h,
   fun h ↦ (mem_permLevelPart5_iff_corners i j (mem_permLevelPart5_iff.mp h).1).mp h⟩

private lemma condProb_corner_triple {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) (a b c : ℕ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
      {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
            (a : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
            (b : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
            (c : ℝ) / k} =
      (if ℓ + 1 = a ∧ ℓ + 1 = b ∧ ℓ + 2 = c then permCondProb1 k i j ℓ else 0) +
        (if ℓ + 1 = a ∧ ℓ = b ∧ ℓ + 1 = c then permCondProb2 k i j ℓ else 0) +
        (if ℓ = a ∧ ℓ + 1 = b ∧ ℓ + 1 = c then permCondProb3 k i j ℓ else 0) +
        (if ℓ = a ∧ ℓ = b ∧ ℓ = c then permCondProb4 k i j ℓ else 0) +
        (if ℓ = a ∧ ℓ = b ∧ ℓ + 1 = c then permCondProb5 k i j ℓ else 0) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  refine condProb_permLevelEvent_of_parts i j hℓi hℓj hij _ _ _ _ _ _
    (fun π h ↦ ?_) (fun π h ↦ ?_) (fun π h ↦ ?_) (fun π h ↦ ?_) (fun π h ↦ ?_)
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.1 h
    simp only [randomPermCopula_copulaGridPoint, c1, c2, c3, div_left_inj₀ hk, Nat.cast_inj]
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.1 h
    simp only [randomPermCopula_copulaGridPoint, c1, c2, c3, div_left_inj₀ hk, Nat.cast_inj]
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.2.1 h
    simp only [randomPermCopula_copulaGridPoint, c1, c2, c3, div_left_inj₀ hk, Nat.cast_inj]
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.2.2.1 h
    simp only [randomPermCopula_copulaGridPoint, c1, c2, c3, div_left_inj₀ hk, Nat.cast_inj]
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.2.2.2 h
    simp only [randomPermCopula_copulaGridPoint, c1, c2, c3, div_left_inj₀ hk, Nat.cast_inj]

/-- First joint conditional corner probability formula for `p_{ij\ell}^1`. -/
theorem condProb_permCorners_one {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
      {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
            ((ℓ + 1 : ℕ) : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
            ((ℓ + 1 : ℕ) : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
            ((ℓ + 2 : ℕ) : ℝ) / k} = permCondProb1 k i j ℓ := by
  rw [condProb_corner_triple i j hℓi hℓj hij]; simp
/-- Second joint conditional corner probability formula for `p_{ij\ell}^2`. -/
theorem condProb_permCorners_two {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
      {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
            ((ℓ + 1 : ℕ) : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
            (ℓ : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
            ((ℓ + 1 : ℕ) : ℝ) / k} = permCondProb2 k i j ℓ := by
  rw [condProb_corner_triple i j hℓi hℓj hij]; simp
/-- Third joint conditional corner probability formula for `p_{ij\ell}^3`. -/
theorem condProb_permCorners_three {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
      {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
            (ℓ : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
            ((ℓ + 1 : ℕ) : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
            ((ℓ + 1 : ℕ) : ℝ) / k} = permCondProb3 k i j ℓ := by
  rw [condProb_corner_triple i j hℓi hℓj hij]; simp
/-- Fourth joint conditional corner probability formula for `p_{ij\ell}^4`. -/
theorem condProb_permCorners_four {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
      {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
            (ℓ : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
            (ℓ : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
            (ℓ : ℝ) / k} = permCondProb4 k i j ℓ := by
  rw [condProb_corner_triple i j hℓi hℓj hij]; simp
/-- Fifth joint conditional corner probability formula for `p_{ij\ell}^5`. -/
theorem condProb_permCorners_five {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
      {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
            (ℓ : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
            (ℓ : ℝ) / k ∧
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
            ((ℓ + 1 : ℕ) : ℝ) / k} = permCondProb5 k i j ℓ := by
  rw [condProb_corner_triple i j hℓi hℓj hij]; simp

end ConditionalCornerProbs

/-! ### 2. Conditional Distribution and Total-Probability Formula for `\widehat{X}_k(u, v)` -/

section CheckerboardConditionalDist

private lemma checkerboard_on_parts {k : ℕ} [NeZero k] (u v : unitInterval) (ℓ : ℕ)
    (π : Equiv.Perm (Fin k)) :
    let i := finCellIndex k u; let j := finCellIndex k v
    let t := finCellFrac k u; let s := finCellFrac k v
    (π ∈ permLevelPart1 k i j ℓ →
        randomPermCheckerboard k u v (discreteCopulaPerm k π) = ((ℓ : ℝ) + t + s) / k) ∧
      (π ∈ permLevelPart2 k i j ℓ →
        randomPermCheckerboard k u v (discreteCopulaPerm k π) = ((ℓ : ℝ) + t) / k) ∧
      (π ∈ permLevelPart3 k i j ℓ →
        randomPermCheckerboard k u v (discreteCopulaPerm k π) = ((ℓ : ℝ) + s) / k) ∧
      (π ∈ permLevelPart4 k i j ℓ →
        randomPermCheckerboard k u v (discreteCopulaPerm k π) = (ℓ : ℝ) / k) ∧
      (π ∈ permLevelPart5 k i j ℓ →
        randomPermCheckerboard k u v (discreteCopulaPerm k π) = ((ℓ : ℝ) + t * s) / k) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have heval (hπ : π ∈ permLevelSet k (finCellIndex k u) (finCellIndex k v) ℓ) {a b c : ℝ}
      (ha : discreteCopulaPerm k π (finCellIndex k u).succ (finCellIndex k v).castSucc = a / k)
      (hb : discreteCopulaPerm k π (finCellIndex k u).castSucc (finCellIndex k v).succ = b / k)
      (hc : discreteCopulaPerm k π (finCellIndex k u).succ (finCellIndex k v).succ = c / k) :
      randomPermCheckerboard k u v (discreteCopulaPerm k π) =
        ((1 - finCellFrac k u) * (1 - finCellFrac k v) * ℓ +
          finCellFrac k u * (1 - finCellFrac k v) * a +
          (1 - finCellFrac k u) * finCellFrac k v * b +
          finCellFrac k u * finCellFrac k v * c) / k := by
    have h0 : discreteCopulaPerm k π (finCellIndex k u).castSucc (finCellIndex k v).castSucc =
        (ℓ : ℝ) / k := by
      have := (discreteCopulaPerm_mem_permLevelEvent_iff (finCellIndex k u) (finCellIndex k v) ℓ
        π).mpr hπ
      simpa [mem_permLevelEvent_iff, randomPermCopula_copulaGridPoint] using this
    rw [randomPermCheckerboard_eq_bilinear]
    simp only [randomPermCopula_copulaGridPoint, h0, ha, hb, hc]; field_simp [hk]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.1 h
    rw [heval (mem_permLevelPart1_iff.mp h).1 c1 c2 c3]; congr 1; push_cast; ring
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.1 h
    rw [heval (mem_permLevelPart2_iff.mp h).1 c1 c2 c3]; congr 1; push_cast; ring
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.2.1 h
    rw [heval (mem_permLevelPart3_iff.mp h).1 c1 c2 c3]; congr 1; push_cast; ring
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.2.2.1 h
    rw [heval (mem_permLevelPart4_iff.mp h).1 c1 c2 c3]; congr 1; ring
  · obtain ⟨c1, c2, c3⟩ := corners_of_part.2.2.2.2 h
    rw [heval (mem_permLevelPart5_iff.mp h).1 c1 c2 c3]; congr 1; push_cast; ring

/-- **Five-atom conditional distribution of `\widehat{X}_k(u, v)`** given `X_k(i/k, j/k) = ℓ/k`,
handling both distinct and colliding atoms uniformly via indicator sums. -/
theorem condProb_randomPermCheckerboard_eq {k : ℕ} [NeZero k] (u v : unitInterval) {ℓ : ℕ}
    (hℓi : ℓ ≤ finCellIndex k u) (hℓj : ℓ ≤ finCellIndex k v)
    (hij : (finCellIndex k u : ℕ) + finCellIndex k v ≤ k + ℓ) (z : ℝ) :
    let i := finCellIndex k u; let j := finCellIndex k v
    let t := finCellFrac k u; let s := finCellFrac k v
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCheckerboard k u v C = z} =
      (if ((ℓ : ℝ) + t + s) / k = z then permCondProb1 k i j ℓ else 0) +
        (if ((ℓ : ℝ) + t) / k = z then permCondProb2 k i j ℓ else 0) +
        (if ((ℓ : ℝ) + s) / k = z then permCondProb3 k i j ℓ else 0) +
        (if (ℓ : ℝ) / k = z then permCondProb4 k i j ℓ else 0) +
        (if ((ℓ : ℝ) + t * s) / k = z then permCondProb5 k i j ℓ else 0) := by
  classical
  exact condProb_permLevelEvent_of_parts (finCellIndex k u) (finCellIndex k v) hℓi hℓj hij _
    _ _ _ _ _ (fun π h ↦ by rw [(checkerboard_on_parts u v ℓ π).1 h])
    (fun π h ↦ by rw [(checkerboard_on_parts u v ℓ π).2.1 h])
    (fun π h ↦ by rw [(checkerboard_on_parts u v ℓ π).2.2.1 h])
    (fun π h ↦ by rw [(checkerboard_on_parts u v ℓ π).2.2.2.1 h])
    (fun π h ↦ by rw [(checkerboard_on_parts u v ℓ π).2.2.2.2 h])

/-- On the diagonal `0 < t = s < 1`, the atoms `(ℓ + t)/k` and `(ℓ + s)/k` collapse with
combined conditional probability `p_{ij\ell}^2 + p_{ij\ell}^3`. -/
theorem condProb_randomPermCheckerboard_eq_diag {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (ht : 0 < finCellFrac k u) (hts : finCellFrac k u = finCellFrac k v)
    {ℓ : ℕ} (hℓi : ℓ ≤ finCellIndex k u) (hℓj : ℓ ≤ finCellIndex k v)
    (hij : (finCellIndex k u : ℕ) + finCellIndex k v ≤ k + ℓ) :
    let i := finCellIndex k u; let j := finCellIndex k v; let t := finCellFrac k u
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCheckerboard k u v C = ((ℓ : ℝ) + t) / k} =
      permCondProb2 k i j ℓ + permCondProb3 k i j ℓ := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [condProb_randomPermCheckerboard_eq u v hℓi hℓj hij, ← hts]
  simp only [div_left_inj₀ hk]
  simp [show (ℓ : ℝ) + finCellFrac k u + finCellFrac k u ≠ (ℓ : ℝ) + finCellFrac k u by linarith,
    show (ℓ : ℝ) ≠ (ℓ : ℝ) + finCellFrac k u by linarith,
    show (ℓ : ℝ) + finCellFrac k u * finCellFrac k u ≠ (ℓ : ℝ) + finCellFrac k u by nlinarith]

/-- **Law of total probability for `\widehat{X}_k(u, v)`** expanded over all valid levels `ℓ`. -/
theorem prob_randomPermCheckerboard_eq_sum {k : ℕ} [NeZero k] (u v : unitInterval) (z : ℝ) :
    let i := finCellIndex k u; let j := finCellIndex k v
    let t := finCellFrac k u; let s := finCellFrac k v
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = z} =
      ∑ ℓ ∈ Finset.Icc ((i : ℕ) + j - k) (min (i : ℕ) j),
        ((if ((ℓ : ℝ) + t + s) / k = z then permCondProb1 k i j ℓ else 0) +
          (if ((ℓ : ℝ) + t) / k = z then permCondProb2 k i j ℓ else 0) +
          (if ((ℓ : ℝ) + s) / k = z then permCondProb3 k i j ℓ else 0) +
          (if (ℓ : ℝ) / k = z then permCondProb4 k i j ℓ else 0) +
          (if ((ℓ : ℝ) + t * s) / k = z then permCondProb5 k i j ℓ else 0)) *
        (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  classical
  dsimp only
  let P : DiscreteCopula k → Prop := fun C ↦ randomPermCheckerboard k u v C = z
  let g : Equiv.Perm (Fin k) → ℕ := fun π ↦
    (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < finCellIndex k u ∧
      (π a : ℕ) < finCellIndex k v).card
  let S : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter fun π ↦ P (discreteCopulaPerm k π)
  have hmaps : ∀ π ∈ S, g π ∈ Finset.Icc ((finCellIndex k u : ℕ) + finCellIndex k v - k)
      (min (finCellIndex k u : ℕ) (finCellIndex k v)) := fun π _ ↦ by
    have q := quadrant_cards_of_mem_permLevelSet (finCellIndex k u).isLt.le
      (finCellIndex k v).isLt.le (mem_permLevelSet_iff.mpr (rfl : g π = g π))
    simp only [Finset.mem_Icc, le_min_iff]; omega
  have hcard : S.card = ∑ ℓ ∈ Finset.Icc ((finCellIndex k u : ℕ) + finCellIndex k v - k)
      (min (finCellIndex k u : ℕ) (finCellIndex k v)),
      ((permLevelSet k (finCellIndex k u) (finCellIndex k v) ℓ).filter
        fun π ↦ P (discreteCopulaPerm k π)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]; congr 1; ext π
    simp only [S, g, Finset.mem_filter, Finset.mem_univ, true_and, mem_permLevelSet_iff, and_comm]
  rw [permCopulaMeasure_real_setOf k P]; change (S.card : ℝ) / (k.factorial : ℝ) = _
  rw [hcard, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ' := Finset.mem_Icc.mp hℓ
  have hL : ((permLevelSet k (finCellIndex k u) (finCellIndex k v) ℓ).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_permLevelSet_pos_of_bounds (finCellIndex k u).isLt.le
      (finCellIndex k v).isLt.le (hℓ'.2.trans (min_le_left _ _))
      (hℓ'.2.trans (min_le_right _ _)) (by omega))).ne'
  rw [← condProb_randomPermCheckerboard_eq u v (hℓ'.2.trans (min_le_left _ _))
      (hℓ'.2.trans (min_le_right _ _)) (by omega),
    cond_permLevelEvent_real_eq _ _ ℓ P, permCopulaMeasure_real_permLevelEvent]
  field_simp [hL]

end CheckerboardConditionalDist

/-! ### 3. Local and Global Support Sets `M_{st\ell}` and `M_{uv}` -/

section SupportSets

/-- The local five-value support set `M_{st\ell}` at level `ℓ` and cell fractions `(t, s)`. -/
def permCheckerboardSupportLocal (k : ℕ) (t s : ℝ) (ℓ : ℕ) : Set ℝ :=
  {((ℓ : ℝ) + t + s) / k, ((ℓ : ℝ) + t) / k, ((ℓ : ℝ) + s) / k,
    (ℓ : ℝ) / k, ((ℓ : ℝ) + t * s) / k}
/-- Definitional unfolding of `permCheckerboardSupportLocal`. -/
theorem permCheckerboardSupportLocal_def (k : ℕ) (t s : ℝ) (ℓ : ℕ) :
    permCheckerboardSupportLocal k t s ℓ =
      {((ℓ : ℝ) + t + s) / k, ((ℓ : ℝ) + t) / k, ((ℓ : ℝ) + s) / k,
        (ℓ : ℝ) / k, ((ℓ : ℝ) + t * s) / k} := (rfl)
/-- Membership characterization for `permCheckerboardSupportLocal`. -/
@[simp] theorem mem_permCheckerboardSupportLocal_iff {k : ℕ} {t s : ℝ} {ℓ : ℕ} {z : ℝ} :
    z ∈ permCheckerboardSupportLocal k t s ℓ ↔
      z = ((ℓ : ℝ) + t + s) / k ∨ z = ((ℓ : ℝ) + t) / k ∨ z = ((ℓ : ℝ) + s) / k ∨
        z = (ℓ : ℝ) / k ∨ z = ((ℓ : ℝ) + t * s) / k := by simp [permCheckerboardSupportLocal_def]
/-- Finiteness of the local support set `M_{st\ell}`. -/
theorem finite_permCheckerboardSupportLocal (k : ℕ) (t s : ℝ) (ℓ : ℕ) :
    (permCheckerboardSupportLocal k t s ℓ).Finite := by
  rw [permCheckerboardSupportLocal_def]; exact Set.toFinite _
/-- The global support set `M_{uv} = ⋃_{ℓ = max{0, i+j-k}}^{min{i,j}} M_{st\ell}`. -/
def permCheckerboardSupport (k : ℕ) [NeZero k] (u v : unitInterval) : Set ℝ :=
  ⋃ ℓ ∈ Finset.Icc ((finCellIndex k u : ℕ) + finCellIndex k v - k)
      (min (finCellIndex k u : ℕ) (finCellIndex k v)),
    permCheckerboardSupportLocal k (finCellFrac k u) (finCellFrac k v) ℓ
/-- Definitional unfolding of `permCheckerboardSupport`. -/
theorem permCheckerboardSupport_def (k : ℕ) [NeZero k] (u v : unitInterval) :
    permCheckerboardSupport k u v =
      ⋃ ℓ ∈ Finset.Icc ((finCellIndex k u : ℕ) + finCellIndex k v - k)
          (min (finCellIndex k u : ℕ) (finCellIndex k v)),
        permCheckerboardSupportLocal k (finCellFrac k u) (finCellFrac k v) ℓ := (rfl)
/-- Membership characterization for `permCheckerboardSupport`. -/
@[simp] theorem mem_permCheckerboardSupport_iff {k : ℕ} [NeZero k] {u v : unitInterval} {z : ℝ} :
    z ∈ permCheckerboardSupport k u v ↔
      ∃ ℓ ∈ Finset.Icc ((finCellIndex k u : ℕ) + finCellIndex k v - k)
        (min (finCellIndex k u : ℕ) (finCellIndex k v)),
        z ∈ permCheckerboardSupportLocal k (finCellFrac k u) (finCellFrac k v) ℓ := by
  simp [permCheckerboardSupport_def]
/-- Finiteness of the global support set `M_{uv}`. -/
theorem finite_permCheckerboardSupport (k : ℕ) [NeZero k] (u v : unitInterval) :
    (permCheckerboardSupport k u v).Finite := by
  rw [permCheckerboardSupport_def]
  exact (Finset.finite_toSet _).biUnion fun ℓ _ ↦ finite_permCheckerboardSupportLocal k _ _ ℓ
/-- Every permutation copula `C ∈ \mathcal{P}_k` evaluates `\widehat{X}_k(u, v)(C)` in `M_{uv}`. -/
theorem randomPermCheckerboard_mem_support_of_mem {k : ℕ} [NeZero k] (u v : unitInterval)
    {C : DiscreteCopula k} (hC : C ∈ permDiscreteCopulaSet k) :
    randomPermCheckerboard k u v C ∈ permCheckerboardSupport k u v := by
  rw [permDiscreteCopulaSet_def] at hC; obtain ⟨π, rfl⟩ := hC
  let i := finCellIndex k u; let j := finCellIndex k v
  let ℓ := (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card
  have hπ : π ∈ permLevelSet k i j ℓ := mem_permLevelSet_iff.mpr rfl
  have q := quadrant_cards_of_mem_permLevelSet i.isLt.le j.isLt.le hπ
  rw [mem_permCheckerboardSupport_iff]
  refine ⟨ℓ, by simp only [Finset.mem_Icc, le_min_iff]; omega, ?_⟩
  have hU : π ∈ permLevelPart1 k i j ℓ ∪ permLevelPart2 k i j ℓ ∪ permLevelPart3 k i j ℓ ∪
      permLevelPart4 k i j ℓ ∪ permLevelPart5 k i j ℓ := (union_permLevelPart_eq k i j ℓ).symm ▸ hπ
  have hvals := checkerboard_on_parts u v ℓ π
  simp only [Finset.mem_union] at hU; rw [mem_permCheckerboardSupportLocal_iff]
  rcases hU with ((((h | h) | h) | h) | h)
  · exact Or.inl (hvals.1 h)
  · exact Or.inr (Or.inl (hvals.2.1 h))
  · exact Or.inr (Or.inr (Or.inl (hvals.2.2.1 h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hvals.2.2.2.1 h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hvals.2.2.2.2 h))))
/-- Almost surely under `permCopulaMeasure k`, `\widehat{X}_k(u, v)` takes values in `M_{uv}`. -/
theorem ae_randomPermCheckerboard_mem_support (k : ℕ) [NeZero k] (u v : unitInterval) :
    ∀ᵐ C ∂permCopulaMeasure k, randomPermCheckerboard k u v C ∈ permCheckerboardSupport k u v := by
  have hadd := uniformOn_compl (permDiscreteCopulaSet k) (finite_permDiscreteCopulaSet k)
    (nonempty_permDiscreteCopulaSet k)
  rw [uniformOn_self (finite_permDiscreteCopulaSet k) (nonempty_permDiscreteCopulaSet k),
    ← permCopulaMeasure_def] at hadd
  have hsupp : permCopulaMeasure k (permDiscreteCopulaSet k)ᶜ = 0 :=
    (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  exact ae_iff.mpr (measure_mono_null (s := {C | randomPermCheckerboard k u v C ∉ _})
    (t := (permDiscreteCopulaSet k)ᶜ)
    (fun _ hC hmem ↦ hC (randomPermCheckerboard_mem_support_of_mem u v hmem)) hsupp)

end SupportSets

/-! ### 4. Support Geometry and Three Unconditional Distribution Regimes -/

section UnconditionalRegimes

private lemma frac_strict_order {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < t * s ∧ t * s < t ∧ t * s < s ∧ t < t + s ∧ s < t + s ∧ t + s < 1 + t * s :=
  ⟨mul_pos ht0 hs0, by nlinarith, by nlinarith, by linarith, by linarith, by nlinarith⟩

/-- When `0 < t, s < 1` and `t ≠ s`, the local support set `M_{st\ell}` has cardinality `5`. -/
theorem ncard_permCheckerboardSupportLocal_eq_five {k : ℕ} [NeZero k] {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) (hne : t ≠ s) (ℓ : ℕ) :
    (permCheckerboardSupportLocal k t s ℓ).ncard = 5 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨h0ts, htst, htss, htts, hsts, _⟩ := frac_strict_order ht0 ht1 hs0 hs1
  have h1 : ((ℓ : ℝ) + t + s) / k ∉
      ({((ℓ : ℝ) + t) / k, ((ℓ : ℝ) + s) / k, (ℓ : ℝ) / k, ((ℓ : ℝ) + t * s) / k} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, div_left_inj₀ hk, not_or]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h2 : ((ℓ : ℝ) + t) / k ∉
      ({((ℓ : ℝ) + s) / k, (ℓ : ℝ) / k, ((ℓ : ℝ) + t * s) / k} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, div_left_inj₀ hk, not_or]
    exact ⟨fun h ↦ hne (by linarith), by linarith, by linarith⟩
  have h3 : ((ℓ : ℝ) + s) / k ∉ ({(ℓ : ℝ) / k, ((ℓ : ℝ) + t * s) / k} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, div_left_inj₀ hk, not_or]
    exact ⟨by linarith, by linarith⟩
  have h4 : (ℓ : ℝ) / k ∉ ({((ℓ : ℝ) + t * s) / k} : Set ℝ) := by
    simp only [Set.mem_singleton_iff, div_left_inj₀ hk]; linarith
  rw [permCheckerboardSupportLocal_def, Set.ncard_insert_of_notMem h1 (Set.toFinite _),
    Set.ncard_insert_of_notMem h2 (Set.toFinite _), Set.ncard_insert_of_notMem h3 (Set.toFinite _),
    Set.ncard_insert_of_notMem h4 (Set.toFinite _), Set.ncard_singleton]

/-- When `0 < t < 1` and `s = t`, the local support set `M_{tt\ell}` has cardinality `4`. -/
theorem ncard_permCheckerboardSupportLocal_diag_eq_four {k : ℕ} [NeZero k] {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (ℓ : ℕ) :
    (permCheckerboardSupportLocal k t t ℓ).ncard = 4 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨h0ts, htst, _, htts, _, _⟩ := frac_strict_order ht0 ht1 ht0 ht1
  have hcol : permCheckerboardSupportLocal k t t ℓ =
      {((ℓ : ℝ) + t + t) / k, ((ℓ : ℝ) + t) / k, (ℓ : ℝ) / k, ((ℓ : ℝ) + t * t) / k} := by
    ext z; simp [permCheckerboardSupportLocal_def]
  have h1 : ((ℓ : ℝ) + t + t) / k ∉
      ({((ℓ : ℝ) + t) / k, (ℓ : ℝ) / k, ((ℓ : ℝ) + t * t) / k} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, div_left_inj₀ hk, not_or]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h2 : ((ℓ : ℝ) + t) / k ∉ ({(ℓ : ℝ) / k, ((ℓ : ℝ) + t * t) / k} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, div_left_inj₀ hk, not_or]
    exact ⟨by linarith, by linarith⟩
  have h3 : (ℓ : ℝ) / k ∉ ({((ℓ : ℝ) + t * t) / k} : Set ℝ) := by
    simp only [Set.mem_singleton_iff, div_left_inj₀ hk]; linarith
  rw [hcol, Set.ncard_insert_of_notMem h1 (Set.toFinite _),
    Set.ncard_insert_of_notMem h2 (Set.toFinite _), Set.ncard_insert_of_notMem h3 (Set.toFinite _),
    Set.ncard_singleton]

private lemma local_support_eq_of_lt {k : ℕ} [NeZero k] {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hs0 : 0 < s) (hs1 : s < 1) {ℓ₁ ℓ₂ : ℕ} (hlt : ℓ₁ < ℓ₂) {z : ℝ}
    (hz1 : z ∈ permCheckerboardSupportLocal k t s ℓ₁)
    (hz2 : z ∈ permCheckerboardSupportLocal k t s ℓ₂) :
    ℓ₂ = ℓ₁ + 1 ∧ t + s = 1 ∧ z = (ℓ₂ : ℝ) / k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨h0ts, htst, htss, _, _, hsum_lt⟩ := frac_strict_order ht0 ht1 hs0 hs1
  have h12 : (ℓ₁ : ℝ) + 1 ≤ (ℓ₂ : ℝ) := by exact_mod_cast hlt
  simp only [mem_permCheckerboardSupportLocal_iff] at hz1 hz2
  have hmul {ℓ : ℕ} (h : z = ((ℓ : ℝ) + t + s) / k ∨ z = ((ℓ : ℝ) + t) / k ∨
      z = ((ℓ : ℝ) + s) / k ∨ z = (ℓ : ℝ) / k ∨ z = ((ℓ : ℝ) + t * s) / k) :
      z * k = (ℓ : ℝ) + t + s ∨ z * k = (ℓ : ℝ) + t ∨ z * k = (ℓ : ℝ) + s ∨
        z * k = (ℓ : ℝ) ∨ z * k = (ℓ : ℝ) + t * s := by
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [div_mul_cancel₀ _ hk]
  rcases hmul hz1 with h1 | h1 | h1 | h1 | h1
  · rcases hmul hz2 with h2 | h2 | h2 | h2 | h2
    · linarith
    · linarith
    · linarith
    · have hle2 : ℓ₂ ≤ ℓ₁ + 1 := by
        by_contra hgt
        have : (ℓ₁ : ℝ) + 2 ≤ (ℓ₂ : ℝ) := by exact_mod_cast (show ℓ₁ + 2 ≤ ℓ₂ by omega)
        linarith
      have heq : ℓ₂ = ℓ₁ + 1 := by omega
      have hr : (ℓ₂ : ℝ) = (ℓ₁ : ℝ) + 1 := by exact_mod_cast heq
      exact ⟨heq, by linarith, (eq_div_iff hk).mpr h2⟩
    · linarith
  all_goals rcases hmul hz2 with h2 | h2 | h2 | h2 | h2 <;> linarith

/-- When `0 < t, s < 1` and `t + s ≠ 1`, the local support sets `M_{st\ell}` are pairwise disjoint
across distinct levels `ℓ₁ ≠ ℓ₂`. -/
theorem disjoint_permCheckerboardSupportLocal {k : ℕ} [NeZero k] {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) (hsum : t + s ≠ 1)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≠ ℓ₂) :
    Disjoint (permCheckerboardSupportLocal k t s ℓ₁) (permCheckerboardSupportLocal k t s ℓ₂) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  rcases lt_or_gt_of_ne hℓ with hlt | hgt
  · exact hsum (local_support_eq_of_lt ht0 ht1 hs0 hs1 hlt hz1 hz2).2.1
  · exact hsum (local_support_eq_of_lt ht0 ht1 hs0 hs1 hgt hz2 hz1).2.1

/-- When `0 < t, s < 1` and `t + s = 1`, adjacent local support sets overlap at `{(ℓ + 1) / k}`. -/
theorem inter_permCheckerboardSupportLocal_succ {k : ℕ} [NeZero k] {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) (hsum : t + s = 1) (ℓ : ℕ) :
    permCheckerboardSupportLocal k t s ℓ ∩ permCheckerboardSupportLocal k t s (ℓ + 1) =
      {((ℓ + 1 : ℕ) : ℝ) / k} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ (local_support_eq_of_lt ht0 ht1 hs0 hs1 (Nat.lt_succ_self ℓ) h1 h2).2.2,
    fun hz ↦ ?_⟩
  subst hz; simp only [mem_permCheckerboardSupportLocal_iff]
  refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inr (Or.inl trivial)))⟩
  congr 1; push_cast; linarith

private lemma prob_checkerboard_single_level {k : ℕ} [NeZero k] (u v : unitInterval) (ℓ : ℕ)
    (z c : ℝ)
    (heq : (if ((ℓ : ℝ) + finCellFrac k u + finCellFrac k v) / k = z then
          permCondProb1 k (finCellIndex k u) (finCellIndex k v) ℓ else 0) +
        (if ((ℓ : ℝ) + finCellFrac k u) / k = z then
          permCondProb2 k (finCellIndex k u) (finCellIndex k v) ℓ else 0) +
        (if ((ℓ : ℝ) + finCellFrac k v) / k = z then
          permCondProb3 k (finCellIndex k u) (finCellIndex k v) ℓ else 0) +
        (if (ℓ : ℝ) / k = z then
          permCondProb4 k (finCellIndex k u) (finCellIndex k v) ℓ else 0) +
        (if ((ℓ : ℝ) + finCellFrac k u * finCellFrac k v) / k = z then
          permCondProb5 k (finCellIndex k u) (finCellIndex k v) ℓ else 0) = c)
    (hout : ∀ m, m ≠ ℓ → z ∉ permCheckerboardSupportLocal k (finCellFrac k u) (finCellFrac k v) m) :
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = z} =
      c * (permCopulaMeasure k).real
        (permLevelEvent k (finCellIndex k u) (finCellIndex k v) ℓ) := by
  let I := Finset.Icc ((finCellIndex k u : ℕ) + finCellIndex k v - k)
    (min (finCellIndex k u : ℕ) (finCellIndex k v))
  rw [prob_randomPermCheckerboard_eq_sum]
  rw [Finset.sum_subset (Finset.subset_insert ℓ I) fun m _ hmI ↦ by
    have hnb : ¬ (m ≤ (finCellIndex k u : ℕ) ∧ m ≤ (finCellIndex k v : ℕ) ∧
        (finCellIndex k u : ℕ) + finCellIndex k v ≤ k + m) := fun ⟨h1, h2, h3⟩ ↦
      hmI (Finset.mem_Icc.mpr ⟨by omega, le_min h1 h2⟩)
    rw [permCopulaMeasure_level_eq_zero_of_not_bounds _ _ hnb, mul_zero]]
  rw [Finset.sum_eq_single ℓ
    (fun m _ hm ↦ by
      have hnm := hout m hm
      simp only [mem_permCheckerboardSupportLocal_iff, not_or] at hnm
      obtain ⟨h1, h2, h3, h4, h5⟩ := hnm
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5])
    (fun h ↦ absurd (Finset.mem_insert_self ℓ I) h), heq]

private lemma notMem_supportLocal_of_ne_int {k : ℕ} [NeZero k] {t s : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) {ℓ m : ℕ} (hm : m ≠ ℓ) {z : ℝ}
    (hz : z ∈ permCheckerboardSupportLocal k t s ℓ) (hni : ∀ n : ℕ, z ≠ (n : ℝ) / k) :
    z ∉ permCheckerboardSupportLocal k t s m := fun hzm ↦ by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact hni ℓ (local_support_eq_of_lt ht0 ht1 hs0 hs1 hlt hzm hz).2.2
  · exact hni m (local_support_eq_of_lt ht0 ht1 hs0 hs1 hgt hz hzm).2.2

/-- Unconditional probability of `\widehat{X}_k(u, v) = (ℓ + t + s) / k` when `0 < t, s < 1`
and `t + s ≠ 1` (covers both non-collapsing and diagonal `t = s ≠ 1/2` regimes). -/
theorem prob_randomPermCheckerboard_eq_sum_frac {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) (ht : 0 < finCellFrac k u) (hs : 0 < finCellFrac k v)
    (hsum : finCellFrac k u + finCellFrac k v ≠ 1) (ℓ : ℕ) :
    let i := finCellIndex k u; let j := finCellIndex k v
    let t := finCellFrac k u; let s := finCellFrac k v
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = ((ℓ : ℝ) + t + s) / k} =
      permCondProb1 k i j ℓ * (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu; have hs1 := finCellFrac_lt_one_of_lt_one k hv
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨_, htst, _, _, _, _⟩ := frac_strict_order ht ht1 hs hs1
  refine prob_checkerboard_single_level u v ℓ _ _ ?_ fun m hm ↦ Set.disjoint_right.mp
    (disjoint_permCheckerboardSupportLocal ht ht1 hs hs1 hsum hm)
    (mem_permCheckerboardSupportLocal_iff.mpr (Or.inl rfl))
  simp only [div_left_inj₀ hk]
  simp [show (ℓ : ℝ) + finCellFrac k u ≠ (ℓ : ℝ) + finCellFrac k u + finCellFrac k v by linarith,
    show (ℓ : ℝ) + finCellFrac k v ≠ (ℓ : ℝ) + finCellFrac k u + finCellFrac k v by linarith,
    show (ℓ : ℝ) ≠ (ℓ : ℝ) + finCellFrac k u + finCellFrac k v by linarith,
    show (ℓ : ℝ) + finCellFrac k u * finCellFrac k v ≠
      (ℓ : ℝ) + finCellFrac k u + finCellFrac k v by linarith]

/-- Unconditional probability of `\widehat{X}_k(u, v) = (ℓ + t) / k` when `0 < t, s < 1`
and `t ≠ s` (covers both `t + s ≠ 1` and `t + s = 1` regimes). -/
theorem prob_randomPermCheckerboard_eq_left_frac {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) (ht : 0 < finCellFrac k u) (hs : 0 < finCellFrac k v)
    (hne : finCellFrac k u ≠ finCellFrac k v) (ℓ : ℕ) :
    let i := finCellIndex k u; let j := finCellIndex k v; let t := finCellFrac k u
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = ((ℓ : ℝ) + t) / k} =
      permCondProb2 k i j ℓ * (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu; have hs1 := finCellFrac_lt_one_of_lt_one k hv
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨_, htst, _, _, _, _⟩ := frac_strict_order ht ht1 hs hs1
  refine prob_checkerboard_single_level u v ℓ _ _ ?_ fun m hm ↦
    notMem_supportLocal_of_ne_int ht ht1 hs hs1 hm
      (mem_permCheckerboardSupportLocal_iff.mpr (Or.inr (Or.inl rfl))) fun n h ↦ by
        rw [div_left_inj₀ hk] at h
        have hlt : ℓ < n := by exact_mod_cast (show (ℓ : ℝ) < n by linarith)
        have : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        linarith
  simp only [div_left_inj₀ hk]
  simp [show (ℓ : ℝ) + finCellFrac k u + finCellFrac k v ≠ (ℓ : ℝ) + finCellFrac k u by linarith,
    show (ℓ : ℝ) + finCellFrac k v ≠ (ℓ : ℝ) + finCellFrac k u from fun h ↦ hne (by linarith),
    show (ℓ : ℝ) ≠ (ℓ : ℝ) + finCellFrac k u by linarith,
    show (ℓ : ℝ) + finCellFrac k u * finCellFrac k v ≠ (ℓ : ℝ) + finCellFrac k u by linarith]

/-- Unconditional probability of `\widehat{X}_k(u, v) = (ℓ + s) / k` when `0 < t, s < 1`
and `t ≠ s` (covers both `t + s ≠ 1` and `t + s = 1` regimes). -/
theorem prob_randomPermCheckerboard_eq_right_frac {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) (ht : 0 < finCellFrac k u) (hs : 0 < finCellFrac k v)
    (hne : finCellFrac k u ≠ finCellFrac k v) (ℓ : ℕ) :
    let i := finCellIndex k u; let j := finCellIndex k v; let s := finCellFrac k v
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = ((ℓ : ℝ) + s) / k} =
      permCondProb3 k i j ℓ * (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu; have hs1 := finCellFrac_lt_one_of_lt_one k hv
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨_, _, htss, _, _, _⟩ := frac_strict_order ht ht1 hs hs1
  refine prob_checkerboard_single_level u v ℓ _ _ ?_ fun m hm ↦
    notMem_supportLocal_of_ne_int ht ht1 hs hs1 hm
      (mem_permCheckerboardSupportLocal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) fun n h ↦ by
        rw [div_left_inj₀ hk] at h
        have hlt : ℓ < n := by exact_mod_cast (show (ℓ : ℝ) < n by linarith)
        have : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        linarith
  simp only [div_left_inj₀ hk]
  simp [show (ℓ : ℝ) + finCellFrac k u + finCellFrac k v ≠ (ℓ : ℝ) + finCellFrac k v by linarith,
    show (ℓ : ℝ) + finCellFrac k u ≠ (ℓ : ℝ) + finCellFrac k v from fun h ↦ hne (by linarith),
    show (ℓ : ℝ) ≠ (ℓ : ℝ) + finCellFrac k v by linarith,
    show (ℓ : ℝ) + finCellFrac k u * finCellFrac k v ≠ (ℓ : ℝ) + finCellFrac k v by linarith]

/-- Unconditional probability of `\widehat{X}_k(u, v) = ℓ / k` when `0 < t, s < 1`
and `t + s ≠ 1` (covers both non-collapsing and diagonal `t = s ≠ 1/2` regimes). -/
theorem prob_randomPermCheckerboard_eq_level {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) (ht : 0 < finCellFrac k u) (hs : 0 < finCellFrac k v)
    (hsum : finCellFrac k u + finCellFrac k v ≠ 1) (ℓ : ℕ) :
    let i := finCellIndex k u; let j := finCellIndex k v
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = (ℓ : ℝ) / k} =
      permCondProb4 k i j ℓ * (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu; have hs1 := finCellFrac_lt_one_of_lt_one k hv
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨h0ts, _, _, _, _, _⟩ := frac_strict_order ht ht1 hs hs1
  refine prob_checkerboard_single_level u v ℓ _ _ ?_ fun m hm ↦ Set.disjoint_right.mp
    (disjoint_permCheckerboardSupportLocal ht ht1 hs hs1 hsum hm)
    (mem_permCheckerboardSupportLocal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  simp only [div_left_inj₀ hk]
  simp [show (ℓ : ℝ) + finCellFrac k u + finCellFrac k v ≠ (ℓ : ℝ) by linarith,
    show (ℓ : ℝ) + finCellFrac k u ≠ (ℓ : ℝ) by linarith,
    show (ℓ : ℝ) + finCellFrac k v ≠ (ℓ : ℝ) by linarith,
    show (ℓ : ℝ) + finCellFrac k u * finCellFrac k v ≠ (ℓ : ℝ) by linarith]

/-- Unconditional probability of `\widehat{X}_k(u, v) = (ℓ + t s) / k` whenever `0 < t, s < 1`
(covers all three regimes simultaneously). -/
theorem prob_randomPermCheckerboard_eq_mul_frac {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) (ht : 0 < finCellFrac k u) (hs : 0 < finCellFrac k v)
    (ℓ : ℕ) :
    let i := finCellIndex k u; let j := finCellIndex k v
    let t := finCellFrac k u; let s := finCellFrac k v
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = ((ℓ : ℝ) + t * s) / k} =
      permCondProb5 k i j ℓ * (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu; have hs1 := finCellFrac_lt_one_of_lt_one k hv
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨h0ts, htst, htss, _, _, _⟩ := frac_strict_order ht ht1 hs hs1
  refine prob_checkerboard_single_level u v ℓ _ _ ?_ fun m hm ↦
    notMem_supportLocal_of_ne_int ht ht1 hs hs1 hm
      (mem_permCheckerboardSupportLocal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      fun n h ↦ by
        rw [div_left_inj₀ hk] at h
        have hlt : ℓ < n := by exact_mod_cast (show (ℓ : ℝ) < n by linarith)
        have : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        linarith
  simp only [div_left_inj₀ hk]
  simp [show (ℓ : ℝ) + finCellFrac k u + finCellFrac k v ≠
      (ℓ : ℝ) + finCellFrac k u * finCellFrac k v by linarith,
    show (ℓ : ℝ) + finCellFrac k u ≠ (ℓ : ℝ) + finCellFrac k u * finCellFrac k v by linarith,
    show (ℓ : ℝ) + finCellFrac k v ≠ (ℓ : ℝ) + finCellFrac k u * finCellFrac k v by linarith,
    show (ℓ : ℝ) ≠ (ℓ : ℝ) + finCellFrac k u * finCellFrac k v by linarith]

/-- Unconditional probability in the diagonal regime `0 < t = s < 1`: the collapsed atom
`(ℓ + t) / k` carries mass `(p_{ij\ell}^2 + p_{ij\ell}^3) \mathbb{P}[X_k(i/k, j/k) = ℓ/k]`. -/
theorem prob_randomPermCheckerboard_case2_mid {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (ht : 0 < finCellFrac k u) (hts : finCellFrac k u = finCellFrac k v)
    (ℓ : ℕ) :
    let i := finCellIndex k u; let j := finCellIndex k v; let t := finCellFrac k u
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = ((ℓ : ℝ) + t) / k} =
      (permCondProb2 k i j ℓ + permCondProb3 k i j ℓ) *
        (permCopulaMeasure k).real (permLevelEvent k i j ℓ) := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨_, htst, _, _, _, _⟩ := frac_strict_order ht ht1 ht ht1
  refine prob_checkerboard_single_level u v ℓ _ _ ?_ fun m hm ↦
    notMem_supportLocal_of_ne_int ht ht1 (hts ▸ ht) (hts ▸ ht1) hm
      (mem_permCheckerboardSupportLocal_iff.mpr (Or.inr (Or.inl rfl))) fun n h ↦ by
        rw [div_left_inj₀ hk] at h
        have hlt : ℓ < n := by exact_mod_cast (show (ℓ : ℝ) < n by linarith)
        have : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        linarith
  simp only [← hts, div_left_inj₀ hk]
  simp [show (ℓ : ℝ) + finCellFrac k u + finCellFrac k u ≠ (ℓ : ℝ) + finCellFrac k u by linarith,
    show (ℓ : ℝ) ≠ (ℓ : ℝ) + finCellFrac k u by linarith,
    show (ℓ : ℝ) + finCellFrac k u * finCellFrac k u ≠ (ℓ : ℝ) + finCellFrac k u by linarith]

/-- Unconditional probability in the complementary regime `0 < t, s < 1`, `t + s = 1`: the shared
atom `(ℓ + 1) / k` merges contributions from levels `ℓ` and `ℓ + 1`. -/
theorem prob_randomPermCheckerboard_case3_overlap {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) (ht : 0 < finCellFrac k u) (hs : 0 < finCellFrac k v)
    (hsum : finCellFrac k u + finCellFrac k v = 1) (ℓ : ℕ) :
    let i := finCellIndex k u; let j := finCellIndex k v
    (permCopulaMeasure k).real {C | randomPermCheckerboard k u v C = ((ℓ + 1 : ℕ) : ℝ) / k} =
      permCondProb1 k i j ℓ * (permCopulaMeasure k).real (permLevelEvent k i j ℓ) +
        permCondProb4 k i j (ℓ + 1) *
          (permCopulaMeasure k).real (permLevelEvent k i j (ℓ + 1)) := by
  dsimp only
  have ht1 := finCellFrac_lt_one_of_lt_one k hu; have hs1 := finCellFrac_lt_one_of_lt_one k hv
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  obtain ⟨h0ts, htst, _, _, _, _⟩ := frac_strict_order ht ht1 hs hs1
  let I := Finset.Icc ((finCellIndex k u : ℕ) + finCellIndex k v - k)
    (min (finCellIndex k u : ℕ) (finCellIndex k v))
  rw [prob_randomPermCheckerboard_eq_sum,
    Finset.sum_subset (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _))
      fun m _ hmI ↦ by
        have hnb : ¬ (m ≤ (finCellIndex k u : ℕ) ∧ m ≤ (finCellIndex k v : ℕ) ∧
            (finCellIndex k u : ℕ) + finCellIndex k v ≤ k + m) := fun ⟨h1, h2, h3⟩ ↦
          hmI (Finset.mem_Icc.mpr ⟨by omega, le_min h1 h2⟩)
        rw [permCopulaMeasure_level_eq_zero_of_not_bounds _ _ hnb, mul_zero],
    Finset.sum_eq_add ℓ (ℓ + 1) (Nat.ne_of_lt (Nat.lt_succ_self ℓ))
      (by rintro m _ ⟨hm1, hm2⟩
          have hnm : ((ℓ + 1 : ℕ) : ℝ) / k ∉
              permCheckerboardSupportLocal k (finCellFrac k u) (finCellFrac k v) m := fun hzm ↦ by
            have hmem : ((ℓ + 1 : ℕ) : ℝ) / k ∈
                permCheckerboardSupportLocal k (finCellFrac k u) (finCellFrac k v) (ℓ + 1) :=
              mem_permCheckerboardSupportLocal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            rcases lt_or_gt_of_ne hm2 with hlt | hgt
            · have := (local_support_eq_of_lt ht ht1 hs hs1 hlt hzm hmem).1; omega
            · have := (local_support_eq_of_lt ht ht1 hs hs1 hgt hmem hzm).2.2
              rw [div_left_inj₀ hk, Nat.cast_inj] at this; exact hm2 this.symm
          simp only [mem_permCheckerboardSupportLocal_iff, Nat.cast_add, Nat.cast_one, not_or]
            at hnm
          obtain ⟨h1, h2, h3, h4, h5⟩ := hnm
          simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5])
      (fun h ↦ absurd (Finset.mem_insert_self ℓ _) h)
      (fun h ↦ absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self (ℓ + 1) I)) h)]
  simp only [div_left_inj₀ hk, Nat.cast_add, Nat.cast_one]
  simp [show (ℓ : ℝ) + finCellFrac k u + finCellFrac k v = (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) + finCellFrac k u ≠ (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) + finCellFrac k v ≠ (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) ≠ (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) + finCellFrac k u * finCellFrac k v ≠ (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) + 1 + finCellFrac k u + finCellFrac k v ≠ (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) + 1 + finCellFrac k u ≠ (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) + 1 + finCellFrac k v ≠ (ℓ : ℝ) + 1 by linarith,
    show (ℓ : ℝ) + 1 + finCellFrac k u * finCellFrac k v ≠ (ℓ : ℝ) + 1 by linarith]

end UnconditionalRegimes

/-! ### 5. Seven Marginal Conditional Probabilities for Neighboring Cell Corners -/

section MarginalCondProbs

private lemma condProb_singleCorner_nat {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) (p q : Fin (k + 1))
    (v₁ v₂ v₃ v₄ v₅ m : ℕ)
    (h1 : ∀ π ∈ permLevelPart1 k i j ℓ, discreteCopulaPerm k π p q = (v₁ : ℝ) / k)
    (h2 : ∀ π ∈ permLevelPart2 k i j ℓ, discreteCopulaPerm k π p q = (v₂ : ℝ) / k)
    (h3 : ∀ π ∈ permLevelPart3 k i j ℓ, discreteCopulaPerm k π p q = (v₃ : ℝ) / k)
    (h4 : ∀ π ∈ permLevelPart4 k i j ℓ, discreteCopulaPerm k π p q = (v₄ : ℝ) / k)
    (h5 : ∀ π ∈ permLevelPart5 k i j ℓ, discreteCopulaPerm k π p q = (v₅ : ℝ) / k) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k p) (copulaGridPoint k q) C = (m : ℝ) / k} =
      (if v₁ = m then permCondProb1 k i j ℓ else 0) +
        (if v₂ = m then permCondProb2 k i j ℓ else 0) +
        (if v₃ = m then permCondProb3 k i j ℓ else 0) +
        (if v₄ = m then permCondProb4 k i j ℓ else 0) +
        (if v₅ = m then permCondProb5 k i j ℓ else 0) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  exact condProb_permLevelEvent_of_parts i j hℓi hℓj hij _ _ _ _ _ _
    (fun π h ↦ by
      simp only [randomPermCopula_copulaGridPoint, h1 π h, div_left_inj₀ hk, Nat.cast_inj])
    (fun π h ↦ by
      simp only [randomPermCopula_copulaGridPoint, h2 π h, div_left_inj₀ hk, Nat.cast_inj])
    (fun π h ↦ by
      simp only [randomPermCopula_copulaGridPoint, h3 π h, div_left_inj₀ hk, Nat.cast_inj])
    (fun π h ↦ by
      simp only [randomPermCopula_copulaGridPoint, h4 π h, div_left_inj₀ hk, Nat.cast_inj])
    (fun π h ↦ by
      simp only [randomPermCopula_copulaGridPoint, h5 π h, div_left_inj₀ hk, Nat.cast_inj])

/-- Marginal conditional probability
`\mathbb{P}[X_k((i+1)/k, j/k) = ℓ/k | X_k(i/k, j/k) = ℓ/k]`. -/
theorem condProb_rightCorner_eq {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
          (ℓ : ℝ) / k} = ((k : ℝ) + ℓ - i - j) / ((k : ℝ) - i) := by
  have hi := (sub_fin_pos_real i).ne'; have hj := (sub_fin_pos_real j).ne'
  rw [condProb_singleCorner_nat i j hℓi hℓj hij _ _ (ℓ + 1) (ℓ + 1) ℓ ℓ ℓ ℓ
    (fun _ h ↦ (corners_of_part.1 h).1) (fun _ h ↦ (corners_of_part.2.1 h).1)
    (fun _ h ↦ (corners_of_part.2.2.1 h).1) (fun _ h ↦ (corners_of_part.2.2.2.1 h).1)
    (fun _ h ↦ (corners_of_part.2.2.2.2 h).1)]
  simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte, zero_add, permCondProb3_def,
    permCondProb4_def, permCondProb5_def]; field_simp [hi, hj]; ring

/-- Marginal conditional probability
`\mathbb{P}[X_k((i+1)/k, j/k) = (ℓ+1)/k | X_k(i/k, j/k) = ℓ/k]`. -/
theorem condProb_rightCorner_add_one {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C =
          ((ℓ + 1 : ℕ) : ℝ) / k} = ((j : ℝ) - ℓ) / ((k : ℝ) - i) := by
  have hi := (sub_fin_pos_real i).ne'; have hj := (sub_fin_pos_real j).ne'
  rw [condProb_singleCorner_nat i j hℓi hℓj hij _ _ (ℓ + 1) (ℓ + 1) ℓ ℓ ℓ (ℓ + 1)
    (fun _ h ↦ (corners_of_part.1 h).1) (fun _ h ↦ (corners_of_part.2.1 h).1)
    (fun _ h ↦ (corners_of_part.2.2.1 h).1) (fun _ h ↦ (corners_of_part.2.2.2.1 h).1)
    (fun _ h ↦ (corners_of_part.2.2.2.2 h).1)]
  simp only [Nat.left_eq_add, one_ne_zero, ↓reduceIte, add_zero, permCondProb1_def,
    permCondProb2_def]; field_simp [hi, hj]; ring

/-- Marginal conditional probability
`\mathbb{P}[X_k(i/k, (j+1)/k) = ℓ/k | X_k(i/k, j/k) = ℓ/k]`. -/
theorem condProb_upCorner_eq {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
          (ℓ : ℝ) / k} = ((k : ℝ) + ℓ - i - j) / ((k : ℝ) - j) := by
  have hi := (sub_fin_pos_real i).ne'; have hj := (sub_fin_pos_real j).ne'
  rw [condProb_singleCorner_nat i j hℓi hℓj hij _ _ (ℓ + 1) ℓ (ℓ + 1) ℓ ℓ ℓ
    (fun _ h ↦ (corners_of_part.1 h).2.1) (fun _ h ↦ (corners_of_part.2.1 h).2.1)
    (fun _ h ↦ (corners_of_part.2.2.1 h).2.1) (fun _ h ↦ (corners_of_part.2.2.2.1 h).2.1)
    (fun _ h ↦ (corners_of_part.2.2.2.2 h).2.1)]
  simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte, zero_add, add_zero, permCondProb2_def,
    permCondProb4_def, permCondProb5_def]; field_simp [hi, hj]; ring

/-- Marginal conditional probability
`\mathbb{P}[X_k(i/k, (j+1)/k) = (ℓ+1)/k | X_k(i/k, j/k) = ℓ/k]`. -/
theorem condProb_upCorner_add_one {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C =
          ((ℓ + 1 : ℕ) : ℝ) / k} = ((i : ℝ) - ℓ) / ((k : ℝ) - j) := by
  have hi := (sub_fin_pos_real i).ne'; have hj := (sub_fin_pos_real j).ne'
  rw [condProb_singleCorner_nat i j hℓi hℓj hij _ _ (ℓ + 1) ℓ (ℓ + 1) ℓ ℓ (ℓ + 1)
    (fun _ h ↦ (corners_of_part.1 h).2.1) (fun _ h ↦ (corners_of_part.2.1 h).2.1)
    (fun _ h ↦ (corners_of_part.2.2.1 h).2.1) (fun _ h ↦ (corners_of_part.2.2.2.1 h).2.1)
    (fun _ h ↦ (corners_of_part.2.2.2.2 h).2.1)]
  simp only [Nat.left_eq_add, one_ne_zero, ↓reduceIte, add_zero, permCondProb1_def,
    permCondProb3_def]; field_simp [hi, hj]; ring

/-- Marginal conditional probability
`\mathbb{P}[X_k((i+1)/k, (j+1)/k) = ℓ/k | X_k(i/k, j/k) = ℓ/k]`. -/
theorem condProb_diagCorner_eq {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
          (ℓ : ℝ) / k} =
      ((k : ℝ) + ℓ - i - j) * ((k : ℝ) + ℓ - i - j - 1) / (((k : ℝ) - i) * ((k : ℝ) - j)) := by
  rw [condProb_singleCorner_nat i j hℓi hℓj hij _ _ (ℓ + 2) (ℓ + 1) (ℓ + 1) ℓ (ℓ + 1) ℓ
    (fun _ h ↦ (corners_of_part.1 h).2.2) (fun _ h ↦ (corners_of_part.2.1 h).2.2)
    (fun _ h ↦ (corners_of_part.2.2.1 h).2.2) (fun _ h ↦ (corners_of_part.2.2.2.1 h).2.2)
    (fun _ h ↦ (corners_of_part.2.2.2.2 h).2.2), ← permCondProb4_def]
  simp

/-- Marginal conditional probability
`\mathbb{P}[X_k((i+1)/k, (j+1)/k) = (ℓ+1)/k | X_k(i/k, j/k) = ℓ/k]`. -/
theorem condProb_diagCorner_add_one {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
          ((ℓ + 1 : ℕ) : ℝ) / k} =
      ((k : ℝ) + ℓ - i - j) * ((i : ℝ) + j + 1 - 2 * ℓ) / (((k : ℝ) - i) * ((k : ℝ) - j)) := by
  have hi := (sub_fin_pos_real i).ne'; have hj := (sub_fin_pos_real j).ne'
  rw [condProb_singleCorner_nat i j hℓi hℓj hij _ _ (ℓ + 2) (ℓ + 1) (ℓ + 1) ℓ (ℓ + 1) (ℓ + 1)
    (fun _ h ↦ (corners_of_part.1 h).2.2) (fun _ h ↦ (corners_of_part.2.1 h).2.2)
    (fun _ h ↦ (corners_of_part.2.2.1 h).2.2) (fun _ h ↦ (corners_of_part.2.2.2.1 h).2.2)
    (fun _ h ↦ (corners_of_part.2.2.2.2 h).2.2)]
  simp only [show ℓ + 2 ≠ ℓ + 1 by omega, show ℓ ≠ ℓ + 1 by omega, ↓reduceIte, zero_add, add_zero,
    permCondProb2_def, permCondProb3_def, permCondProb5_def]; field_simp [hi, hj]; ring

/-- Marginal conditional probability
`\mathbb{P}[X_k((i+1)/k, (j+1)/k) = (ℓ+2)/k | X_k(i/k, j/k) = ℓ/k]`. -/
theorem condProb_diagCorner_add_two {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    (hℓi : ℓ ≤ i) (hℓj : ℓ ≤ j) (hij : (i : ℕ) + j ≤ k + ℓ) :
    ((permCopulaMeasure k)[|permLevelEvent k i j ℓ]).real
        {C | randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C =
          ((ℓ + 2 : ℕ) : ℝ) / k} =
      ((i : ℝ) - ℓ) * ((j : ℝ) - ℓ) / (((k : ℝ) - i) * ((k : ℝ) - j)) := by
  rw [condProb_singleCorner_nat i j hℓi hℓj hij _ _ (ℓ + 2) (ℓ + 1) (ℓ + 1) ℓ (ℓ + 1) (ℓ + 2)
    (fun _ h ↦ (corners_of_part.1 h).2.2) (fun _ h ↦ (corners_of_part.2.1 h).2.2)
    (fun _ h ↦ (corners_of_part.2.2.1 h).2.2) (fun _ h ↦ (corners_of_part.2.2.2.1 h).2.2)
    (fun _ h ↦ (corners_of_part.2.2.2.2 h).2.2), ← permCondProb1_def]
  simp

end MarginalCondProbs

end Papers.arxiv_2603_13953
