module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2609_19728.HeightFunctions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Path Range Envelope, Generating-Function Comparison, and Parity Budgets

Formalizes Section 3 and Section 5.3 of Yinfeng Zhu, "Paths maximize the expected range of
graph-indexed random walks" (`arXiv:2609.19728`): increment and concavity laws for `b_m`
(`walkExpectedRange_succ_sub`, `walkExpectedRange_concave`), the positive-kernel upper envelope
`B_m` and parity error `a_m = B_m - b_m` (`walkEnvelope`, `parityError`, `envelopeStep`), the
forest-bound generating-function and range comparisons (`pgf_of_forest_bound`,
`comparison_of_forest_bound`), and the Gamma/Beta parity-error budgets
(`binomialParityError_div_envelopeStep_lt`, `binomialParityError_half_lt`,
`binomialParityError_two_thirds_lt`).

## Source correspondence

- `main.tex`, Section 3 (`\label{lem:pgf}`,
  `\label{lem:envelope}`, `\label{prop:comparison}`, `\label{lem:budget}`).
- `lnr_corollary.tex`, Section 5.3 (`\label{lem:lazy-budget}`).

-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2609_19728

/-! ### Part A: Simple Random Walk Increments, Monotonicity, and Concavity -/

section WalkIncrements

private lemma walkPartialSum_neg {m : ℕ} (s : Fin m → Bool) (k : ℕ) :
    walkPartialSum (fun i ↦ !(s i)) k = -walkPartialSum s k := by
  rw [walkPartialSum_def, walkPartialSum_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : (i : ℕ) < k <;> cases hsi : s i <;> simp [hi]
private noncomputable def walkMax {m : ℕ} (s : Fin m → Bool) : ℤ :=
  (Finset.univ.image (fun v : Fin (m + 1) ↦ walkPartialSum s v.val)).max' (by simp)
private noncomputable def walkMin {m : ℕ} (s : Fin m → Bool) : ℤ :=
  (Finset.univ.image (fun v : Fin (m + 1) ↦ walkPartialSum s v.val)).min' (by simp)
private lemma walkPartialSum_le_walkMax {m : ℕ} (s : Fin m → Bool) {k : ℕ} (hk : k ≤ m) :
    walkPartialSum s k ≤ walkMax s :=
  Finset.le_max' (Finset.univ.image (fun v : Fin (m + 1) ↦ walkPartialSum s v.val))
    (walkPartialSum s k) (Finset.mem_image.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, rfl⟩)
private lemma walkMax_le_iff {m : ℕ} (s : Fin m → Bool) (z : ℤ) :
    walkMax s ≤ z ↔ ∀ k ≤ m, walkPartialSum s k ≤ z := by
  refine ⟨fun h k hk ↦ (walkPartialSum_le_walkMax s hk).trans h,
    fun h ↦ Finset.max'_le _ _ z fun y hy ↦ ?_⟩
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy; exact h v.val (Nat.lt_succ_iff.mp v.2)
private lemma walkMin_neg {m : ℕ} (s : Fin m → Bool) : walkMin (fun i ↦ !(s i)) = -walkMax s := by
  let S := Finset.univ.image (fun v : Fin (m + 1) ↦ walkPartialSum (fun i ↦ !(s i)) v.val)
  refine le_antisymm ?_ (Finset.le_min' S (by simp [S]) (-walkMax s) fun y hy ↦ ?_)
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp ((Finset.univ.image
      (fun v : Fin (m + 1) ↦ walkPartialSum s v.val)).max'_mem
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
    have hle : walkMin (fun i ↦ !(s i)) ≤ walkPartialSum (fun i ↦ !(s i)) v.val :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    rwa [walkPartialSum_neg, (hv : walkPartialSum s v.val = walkMax s)] at hle
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    rw [walkPartialSum_neg, neg_le_neg_iff]
    exact walkPartialSum_le_walkMax s (Nat.lt_succ_iff.mp v.2)
private lemma sum_walkRange_eq_two_mul_sum_walkMax (m : ℕ) :
    (∑ s : Fin m → Bool, (walkRange s : ℝ)) = 2 * ∑ s : Fin m → Bool, (walkMax s : ℝ) := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    ⟨fun s i ↦ !(s i), fun s i ↦ !(s i), fun s ↦ by ext i; simp, fun s ↦ by ext i; simp⟩
  have hneg : (∑ s : Fin m → Bool, (walkMin s : ℝ)) = -∑ s : Fin m → Bool, (walkMax s : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv e (fun s ↦ (walkMin s : ℝ)) (fun s ↦ -(walkMax s : ℝ)) fun s ↦ ?_
    have h := walkMin_neg (fun i ↦ !(s i))
    rw [show (fun i ↦ !(!(s i))) = s from funext fun i ↦ Bool.not_not (s i)] at h
    change (walkMin s : ℝ) = -(walkMax (fun i ↦ !(s i)) : ℝ); rw [h, Int.cast_neg]
  rw [show (∑ s : Fin m → Bool, (walkRange s : ℝ)) =
      (∑ s : Fin m → Bool, (walkMax s : ℝ)) - ∑ s : Fin m → Bool, (walkMin s : ℝ) from by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact_mod_cast (by rw [walkRange_def, natCast_heightRange, intHeightRange_def,
      walkMax, walkMin] : (walkRange s : ℤ) = walkMax s - walkMin s), hneg]; ring
private lemma walkPartialSum_snoc_of_le {m : ℕ} (s : Fin m → Bool) (b : Bool) {k : ℕ}
    (hk : k ≤ m) : walkPartialSum (Fin.snoc s b) k = walkPartialSum s k := by
  rw [walkPartialSum_def, walkPartialSum_def, Fin.sum_univ_castSucc,
    ite_eq_right (by rw [Fin.val_last]; omega), add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc, Fin.val_castSucc]
private lemma walkMax_snoc {m : ℕ} (s : Fin m → Bool) (b : Bool) :
    walkMax (Fin.snoc s b) = max (walkMax s) (walkPartialSum s m + if b then 1 else -1) := by
  have hsucc : walkPartialSum (Fin.snoc s b)
    (m + 1) = walkPartialSum s m + if b then 1 else -1 := by
    rw [walkPartialSum_succ_of_lt _ (Nat.lt_succ_self m), walkPartialSum_snoc_of_le s b le_rfl]
    exact congrArg (walkPartialSum s m + if · then (1 : ℤ) else -1)
      (@Fin.snoc_last m (fun _ ↦ Bool) b s)
  refine le_antisymm ((walkMax_le_iff _ _).mpr fun k hk ↦ ?_) (max_le ((walkMax_le_iff _ _).mpr
      fun k hk ↦ (walkPartialSum_snoc_of_le s b hk) ▸
        walkPartialSum_le_walkMax _ (Nat.le_succ_of_le hk))
    (hsucc ▸ walkPartialSum_le_walkMax _ le_rfl))
  rcases eq_or_lt_of_le hk with rfl | hk'
  · exact hsucc ▸ le_max_right _ _
  · rw [walkPartialSum_snoc_of_le s b (Nat.lt_succ_iff.mp hk')]
    exact (walkPartialSum_le_walkMax s (Nat.lt_succ_iff.mp hk')).trans (le_max_left _ _)
private lemma sum_walkMax_succ (m : ℕ) :
    (∑ s : Fin (m + 1) → Bool, (walkMax s : ℝ)) = 2 * (∑ s : Fin m → Bool, (walkMax s : ℝ)) +
      ((Finset.univ.filter
        (fun s : Fin m → Bool ↦ walkPartialSum s m = walkMax s)).card : ℝ) := by
  let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool := ⟨fun s ↦ (Fin.init s, s (Fin.last m)),
    fun p ↦ Fin.snoc p.1 p.2, Fin.snoc_init_self, fun p ↦ by ext <;> simp⟩
  rw [Fintype.sum_equiv e _ (fun p ↦ (walkMax (Fin.snoc p.1 p.2) : ℝ))
    (fun s ↦ by simp [e, Fin.snoc_init_self]), Fintype.sum_prod_type]
  dsimp only; simp_rw [Fintype.sum_bool]
  have hpoint : (∑ s : Fin m → Bool,
        ((walkMax (Fin.snoc s true) : ℝ) + (walkMax (Fin.snoc s false) : ℝ))) =
      ∑ s : Fin m → Bool,
        (2 * (walkMax s : ℝ) + if walkPartialSum s m = walkMax s then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_; have hle := walkPartialSum_le_walkMax s le_rfl
    have hz : walkMax (Fin.snoc s true) + walkMax (Fin.snoc s false) =
        2 * walkMax s + if walkPartialSum s m = walkMax s then 1 else 0 := by
      rw [walkMax_snoc, walkMax_snoc]
      by_cases heq : walkPartialSum s m = walkMax s <;> simp [heq] <;> omega
    rw [show (walkMax (Fin.snoc s true) : ℝ) + (walkMax (Fin.snoc s false) : ℝ) =
      2 * (walkMax s : ℝ) + ((if walkPartialSum s m = walkMax s then (1 : ℤ) else 0) : ℝ) from
      by exact_mod_cast hz]; split_ifs <;> simp
  rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
private lemma walkPartialSum_rev {m : ℕ} (s : Fin m → Bool) {k : ℕ} (hk : k ≤ m) :
    walkPartialSum (fun i : Fin m ↦ s (Fin.rev i)) k =
      walkPartialSum s m - walkPartialSum s (m - k) := by
  rw [walkPartialSum_def, walkPartialSum_def, walkPartialSum_def, ← Finset.sum_sub_distrib]
  refine Fintype.sum_equiv (Fin.revPerm : Fin m ≃ Fin m) _ _ fun i ↦ ?_
  have hrev : ((Fin.rev i : Fin m) : ℕ) = m - 1 - (i : ℕ) := by rw [Fin.val_rev]; omega
  rw [Fin.revPerm_apply, hrev, ite_eq_left (by omega : m - 1 - (i : ℕ) < m)]
  by_cases hik : (i : ℕ) < k
  · rw [ite_eq_left hik, ite_eq_right (by omega : ¬ (m - 1 - (i : ℕ) < m - k)), sub_zero]
  · rw [ite_eq_right hik, ite_eq_left (by omega : m - 1 - (i : ℕ) < m - k), sub_self]
private lemma card_end_eq_walkMax (m : ℕ) :
    (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = walkMax s)).card =
      (Finset.univ.filter (fun s : Fin m → Bool ↦ ∀ k ≤ m, 0 ≤ walkPartialSum s k)).card := by
  refine Finset.card_bij (fun s _ i ↦ s (Fin.rev i)) (fun s hs ↦ ?_)
    (fun s₁ _ s₂ _ h ↦ by ext i; simpa using congr_fun h (Fin.rev i))
    (fun s' hs' ↦ ⟨fun i ↦ s' (Fin.rev i), ?_, by ext i; simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact fun k hk ↦ (sub_nonneg.mpr (walkPartialSum_le_walkMax s (Nat.sub_le m k))).trans_eq
      (by rw [walkPartialSum_rev s hk, hs])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
    refine le_antisymm (walkPartialSum_le_walkMax _ le_rfl) ((walkMax_le_iff _ _).mpr fun k hk ↦ ?_)
    rw [walkPartialSum_rev s' hk, walkPartialSum_rev s' le_rfl, Nat.sub_self,
      walkPartialSum_zero, sub_zero]
    linarith [hs' (m - k) (Nat.sub_le m k)]
private lemma walkPartialSum_abs_le {m : ℕ} (s : Fin m → Bool) (k : ℕ) :
    |walkPartialSum s k| ≤ (m : ℤ) := by
  calc |walkPartialSum s k|
      = |∑ i : Fin m, if (i : ℕ) < k then (if s i then (1 : ℤ) else -1) else 0| := by
        rw [walkPartialSum_def]
    _ ≤ ∑ i : Fin m, |if (i : ℕ) < k then (if s i then (1 : ℤ) else -1) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
    _ = (m : ℤ) := by simp
private noncomputable def firstNegTime {m : ℕ} (s : Fin m → Bool)
    (hs : ∃ k ≤ m, walkPartialSum s k < 0) : ℕ := by classical exact Nat.find hs
private lemma firstNegTime_spec {m : ℕ} (s : Fin m → Bool)
    (hs : ∃ k ≤ m, walkPartialSum s k < 0) :
    1 ≤ firstNegTime s hs ∧ firstNegTime s hs ≤ m ∧ walkPartialSum s (firstNegTime s hs) = -1 ∧
      ∀ k < firstNegTime s hs, 0 ≤ walkPartialSum s k := by
  classical dsimp only [firstNegTime]
  have hle := (Nat.find_spec hs).1; have hneg := (Nat.find_spec hs).2
  have hpos : 1 ≤ Nat.find hs := by
    by_contra h0; rw [show Nat.find hs = 0 by omega, walkPartialSum_zero] at hneg; omega
  have hnonneg : ∀ k < Nat.find hs, 0 ≤ walkPartialSum s k := fun k hk ↦ by
    by_contra hlt; exact Nat.find_min hs hk ⟨by omega, by omega⟩
  have hprev := hnonneg (Nat.find hs - 1) (by omega)
  have hstep : |walkPartialSum s (Nat.find hs - 1 + 1) - walkPartialSum s (Nat.find hs - 1)| ≤ 1 :=
    by rw [walkPartialSum_succ]; split_ifs <;> simp
  rw [Nat.sub_add_cancel hpos] at hstep; obtain ⟨hs1, hs2⟩ := abs_le.mp hstep
  exact ⟨hpos, hle, by omega, hnonneg⟩
private noncomputable def reflectWalk {m : ℕ} (s : Fin m → Bool)
    (hs : ∃ k ≤ m, walkPartialSum s k < 0) : Fin m → Bool :=
  fun i ↦ if (i : ℕ) < firstNegTime s hs then s i else !(s i)
private lemma walkPartialSum_reflectWalk_add {m : ℕ} (s : Fin m → Bool)
    (hs : ∃ k ≤ m, walkPartialSum s k < 0) {k : ℕ} (hk : firstNegTime s hs ≤ k) :
    walkPartialSum (reflectWalk s hs) k + walkPartialSum s k = -2 := by
  obtain ⟨_, _, hτ_val, _⟩ := firstNegTime_spec s hs
  rw [walkPartialSum_def, walkPartialSum_def, ← Finset.sum_add_distrib]
  have hsum : (∑ i : Fin m, ((if (i : ℕ) < k then (if reflectWalk s hs i then (1 : ℤ) else -1)
        else 0) + (if (i : ℕ) < k then (if s i then (1 : ℤ) else -1) else 0))) =
      2 * walkPartialSum s (firstNegTime s hs) := by
    rw [walkPartialSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [reflectWalk]; by_cases hi1 : (i : ℕ) < firstNegTime s hs
    · have hi2 := lt_of_lt_of_le hi1 hk; simp only [hi1, ↓reduceIte, hi2]; ring
    · by_cases hi2 : (i : ℕ) < k
      · simp only [hi1, ↓reduceIte, hi2]; cases s i <;> rfl
      · simp [hi1, hi2]
  rw [hsum, hτ_val]; ring
private lemma walkPartialSum_reflectWalk_of_le {m : ℕ} (s : Fin m → Bool)
    (hs : ∃ k ≤ m, walkPartialSum s k < 0) {k : ℕ} (hk : k ≤ firstNegTime s hs) :
    walkPartialSum (reflectWalk s hs) k = walkPartialSum s k := by
  rw [walkPartialSum_def, walkPartialSum_def]; exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hik : (i : ℕ) < k
    · simp [reflectWalk, hik, lt_of_lt_of_le hik hk]
    · simp [hik]
private lemma reflectWalk_has_neg {m : ℕ} (s : Fin m → Bool)
    (hs : ∃ k ≤ m, walkPartialSum s k < 0) : ∃ k ≤ m, walkPartialSum (reflectWalk s hs) k < 0 := by
  obtain ⟨_, hτ_le, hτ_val, _⟩ := firstNegTime_spec s hs; exact ⟨firstNegTime s hs, hτ_le,
    by rw [walkPartialSum_reflectWalk_of_le s hs le_rfl, hτ_val]; omega⟩
private lemma reflectWalk_invol {m : ℕ} (s : Fin m → Bool) (hs : ∃ k ≤ m, walkPartialSum s k < 0) :
    reflectWalk (reflectWalk s hs) (reflectWalk_has_neg s hs) = s := by
  classical obtain ⟨_, hτ_le, hτ_val, hnonneg⟩ := firstNegTime_spec s hs
  have hτ : firstNegTime (reflectWalk s hs) (reflectWalk_has_neg s hs) = firstNegTime s hs := by
    refine le_antisymm (Nat.find_le ⟨hτ_le,
      by rw [walkPartialSum_reflectWalk_of_le s hs le_rfl, hτ_val]; omega⟩) ?_
    by_contra hlt; have hlt' := Nat.lt_of_not_ge hlt
    obtain ⟨_, _, hτ'_val, _⟩ := firstNegTime_spec (reflectWalk s hs) (reflectWalk_has_neg s hs)
    rw [walkPartialSum_reflectWalk_of_le s hs hlt'.le] at hτ'_val
    exact absurd (hnonneg _ hlt') (by omega)
  ext i; change (if (i : ℕ) < firstNegTime (reflectWalk s hs) (reflectWalk_has_neg s hs) then
    reflectWalk s hs i else !(reflectWalk s hs i)) = s i
  rw [hτ]; dsimp only [reflectWalk]; split_ifs <;> simp
private lemma card_bad_eq_card_end_neg (m j : ℕ) : (Finset.univ.filter (fun s : Fin m → Bool ↦
        (∃ k ≤ m, walkPartialSum s k < 0) ∧ walkPartialSum s m = (j : ℤ))).card =
      (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = -2 - (j : ℤ))).card := by
  classical
  refine Finset.card_bij (fun s hs ↦ reflectWalk s (Finset.mem_filter.mp hs).2.1)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun s' hs' ↦ ?_)
  · obtain ⟨hneg, hval⟩ := (Finset.mem_filter.mp hs).2
    have hadd := walkPartialSum_reflectWalk_add s hneg (firstNegTime_spec s hneg).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · obtain ⟨hneg₁, _⟩ := (Finset.mem_filter.mp hs₁).2
    obtain ⟨hneg₂, _⟩ := (Finset.mem_filter.mp hs₂).2
    exact (reflectWalk_invol s₁ hneg₁).symm.trans ((by congr 1 : reflectWalk (reflectWalk s₁ hneg₁)
      (reflectWalk_has_neg s₁ hneg₁) = reflectWalk (reflectWalk s₂ hneg₂)
      (reflectWalk_has_neg s₂ hneg₂)).trans (reflectWalk_invol s₂ hneg₂))
  · have hval' : walkPartialSum s' m = -2 - (j : ℤ) := (Finset.mem_filter.mp hs').2
    have hneg' : ∃ k ≤ m, walkPartialSum s' k < 0 := ⟨m, le_rfl, by omega⟩
    have hadd := walkPartialSum_reflectWalk_add s' hneg' (firstNegTime_spec s' hneg').2.1
    exact ⟨reflectWalk s' hneg', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      reflectWalk_has_neg s' hneg', by omega⟩, reflectWalk_invol s' hneg'⟩
private lemma card_end_neg_eq (m : ℕ) (r : ℤ) :
    (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = -r)).card =
      (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = r)).card :=
  Finset.card_bij (fun s _ i ↦ !(s i)) (fun s hs ↦ by simp_all [walkPartialSum_neg])
    (fun s₁ _ s₂ _ h ↦ funext fun i ↦ by simpa using congr_fun h i)
    (fun s' hs' ↦ ⟨fun i ↦ !(s' i), by simp_all [walkPartialSum_neg], funext fun i ↦ by simp⟩)
private lemma sum_sub_add_two (f : ℤ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (f j - f (j + 2)) = (f 0 + f 1) - (f (m + 1) + f (m + 2)) := by
  induction m with | zero => simp; ring | succ k ih =>
    rw [Finset.sum_range_succ, ih]; simp only [Nat.cast_add, Nat.cast_one]; ring_nf
private lemma card_nonneg_walks_eq_sum (m : ℕ) :
    (Finset.univ.filter (fun s : Fin m → Bool ↦ ∀ k ≤ m, 0 ≤ walkPartialSum s k)).card =
      (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 0)).card +
        (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 1)).card := by
  classical
  let E : ℤ → Finset (Fin m → Bool) := fun r ↦
    Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = r)
  let N : ℤ → ℤ := fun r ↦ ((E r).card : ℤ)
  let G := Finset.univ.filter (fun s : Fin m → Bool ↦ ∀ k ≤ m, 0 ≤ walkPartialSum s k)
  have hpoint : ∀ j : ℕ, ((G.filter (fun s : Fin m → Bool ↦
      walkPartialSum s m = (j : ℤ))).card : ℤ) = N j - N (j + 2) := fun j ↦ by
    have hsplit := (E (j : ℤ)).card_filter_add_card_filter_not
      (fun s : Fin m → Bool ↦ ∀ k ≤ m, 0 ≤ walkPartialSum s k)
    rw [show (E (j : ℤ)).filter (fun s : Fin m → Bool ↦ ∀ k ≤ m, 0 ≤ walkPartialSum s k) =
        G.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = (j : ℤ)) from by
        ext s; simp only [E, G, Finset.mem_filter, Finset.mem_univ, true_and]; tauto,
      show (E (j : ℤ)).filter (fun s : Fin m → Bool ↦ ¬ ∀ k ≤ m, 0 ≤ walkPartialSum s k) =
        Finset.univ.filter (fun s : Fin m → Bool ↦ (∃ k ≤ m, walkPartialSum s k < 0) ∧
          walkPartialSum s m = (j : ℤ)) from by
        ext s; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
        tauto,
      card_bad_eq_card_end_neg m j, show (-2 - (j : ℤ)) = -((j : ℤ) + 2) by ring,
      card_end_neg_eq m ((j : ℤ) + 2)] at hsplit
    have hsplit_z : ((G.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = (j : ℤ))).card : ℤ) +
        N (j + 2) = N j := by dsimp only [N, E, G]; exact_mod_cast hsplit
    omega
  have hpart : G.card = ∑ j ∈ Finset.range (m + 1),
      (G.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = (j : ℤ))).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext s
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      refine ⟨fun h ↦ ?_, fun ⟨_, _, h, _⟩ ↦ h⟩
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (h m le_rfl)
      exact ⟨j, Nat.lt_succ_of_le (Int.ofNat_le.mp (hj ▸ (abs_le.mp
        (walkPartialSum_abs_le s m)).2)), h, hj⟩
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ hne (Int.ofNat.inj (h1.symm.trans h2))
  have hvanish : ∀ r : ℕ, m < r → N (r : ℤ) = 0 := fun r hr ↦ by
    dsimp only [N]; rw [show E (r : ℤ) = ∅ from Finset.filter_eq_empty_iff.mpr fun s _ hval ↦ by
      have hm := (abs_le.mp (walkPartialSum_abs_le s m)).2; omega]; simp
  have hsum_z : (G.card : ℤ) = N 0 + N 1 := by
    rw [hpart, Nat.cast_sum]; simp_rw [hpoint]; rw [sum_sub_add_two N m,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by omega,
      hvanish (m + 1) (by omega), hvanish (m + 2) (by omega)]; ring
  dsimp only [N, G] at hsum_z; exact_mod_cast hsum_z
private lemma card_end_zero_add_one (m : ℕ) :
    (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 0)).card +
      (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m =
        1)).card = Nat.choose m (m / 2) := by
  let T : (Fin m → Bool) → Finset (Fin m) := fun s ↦ Finset.univ.filter (fun i ↦ s i = true)
  have hdisj : Disjoint (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 0))
      (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 1)) :=
    Finset.disjoint_filter.mpr fun s _ h0 h1 ↦ by omega
  have hsum_eq : ∀ s : Fin m → Bool, walkPartialSum s m = 2 * ((T s).card : ℤ) - (m : ℤ) :=
    fun s ↦ by
      rw [walkPartialSum_def, show (∑ i : Fin m, if (i : ℕ) < m then
        (if s i then (1 : ℤ) else -1) else 0) = ∑ i : Fin m,
        ((if s i = true then (2 : ℤ) else 0) - 1) from Finset.sum_congr rfl fun i _ ↦ by
          cases hsi : s i <;> simp [i.2],
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_filter]; simp [T, Finset.sum_const, mul_comm]
  rw [← Finset.card_union_of_disjoint hdisj, show
    (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 0)) ∪
      (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 1)) =
    Finset.univ.filter (fun s : Fin m → Bool ↦ (T s).card = (m + 1) / 2) from by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hsum_eq s]
    omega,
    Finset.card_bij (fun s _ ↦ T s)
      (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun s₁ _ s₂ _ h ↦ funext fun i ↦ Bool.eq_iff_iff.mpr
        (by simpa [T] using Finset.ext_iff.mp h i))
      (fun A hA ↦ ⟨fun i ↦ decide (i ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [T, Finset.filter_mem_eq_inter] using (Finset.mem_powersetCard.mp hA).2⟩, by
        ext i; simp [T]⟩),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.choose_symm (by omega : (m + 1) / 2 ≤ m), show m - (m + 1) / 2 = m / 2 by omega]
/-- Exact increment identity for `walkExpectedRange`. -/
theorem walkExpectedRange_succ_sub (m : ℕ) : walkExpectedRange (m + 1) - walkExpectedRange m =
      (2 : ℝ)⁻¹ ^ m * (Nat.choose m (m / 2) : ℝ) := by
  rw [walkExpectedRange_def, walkExpectedRange_def,
    sum_walkRange_eq_two_mul_sum_walkMax (m + 1), sum_walkRange_eq_two_mul_sum_walkMax m,
    sum_walkMax_succ m, card_end_eq_walkMax m, card_nonneg_walks_eq_sum m,
    card_end_zero_add_one m, pow_succ']; ring
/-- `walkExpectedRange` is strictly increasing. -/
theorem walkExpectedRange_strictMono : StrictMono walkExpectedRange :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [← sub_pos, walkExpectedRange_succ_sub m]
    exact mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self m 2)))
/-- `walkExpectedRange` is monotone increasing. -/
theorem walkExpectedRange_monotone : Monotone walkExpectedRange :=
  walkExpectedRange_strictMono.monotone
/-- Discrete concavity of `walkExpectedRange`. -/
theorem walkExpectedRange_concave (m : ℕ) :
    walkExpectedRange (m + 2) - walkExpectedRange (m + 1) ≤
      walkExpectedRange (m + 1) - walkExpectedRange m := by
  rw [walkExpectedRange_succ_sub (m + 1), walkExpectedRange_succ_sub m]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega]
    have hch : (r + 1) * Nat.choose (r + r + 1) r = (r + r + 1) * Nat.choose (r + r) r := by
      have hsucc := Nat.add_one_mul_choose_eq (r + r) r
      rw [show Nat.choose (r + r + 1) (r + 1) = Nat.choose (r + r + 1) r from by
        rw [← Nat.choose_symm (by omega : r + 1 ≤ r + r + 1)]; congr 1; omega] at hsucc; linarith
    have h1' : ((r + 1 : ℕ) : ℝ) * (Nat.choose (r + r + 1) r : ℝ) =
        ((r + r + 1 : ℕ) : ℝ) * (Nat.choose (r + r) r : ℝ) := by exact_mod_cast hch
    have hchR : (Nat.choose (r + r + 1) r : ℝ) =
        ((r + r + 1 : ℝ) / (r + 1)) * (Nat.choose (r + r) r : ℝ) := by
      push_cast at h1' ⊢; field_simp; linarith
    rw [hchR, pow_succ, show (2 : ℝ)⁻¹ ^ (r + r) * (2 : ℝ)⁻¹ *
        (((r + r + 1 : ℝ) / (r + 1)) * (Nat.choose (r + r) r : ℝ)) =
      ((r + r + 1 : ℝ) / (2 * (r + 1))) * ((2 : ℝ)⁻¹ ^ (r + r) * (Nat.choose (r + r) r : ℝ))
      from by field_simp]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      ((div_le_one (by positivity : (0 : ℝ) < 2 * (r + 1))).mpr (by linarith)) (by positivity)
  · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega]
    have hch : Nat.choose (2 * r + 1 + 1) (r + 1) = 2 * Nat.choose (2 * r + 1) r := by
      have hsucc := Nat.add_one_mul_choose_eq (2 * r + 1) r
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring] at hsucc ⊢
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) (by linarith)
    rw [show (Nat.choose (2 * r + 1 + 1) (r + 1) : ℝ) = 2 * (Nat.choose (2 * r + 1) r : ℝ) from
      by exact_mod_cast hch, pow_succ]; exact le_of_eq (by ring)
end WalkIncrements
/-! ### Part B: Positive-Kernel Upper Envelope -/
section PositiveKernelEnvelope
/-- Constant `α = 4 / π - 1` appearing in `walkEnvelope`. -/
noncomputable def envelopeAlpha : ℝ := 4 / Real.pi - 1
/-- Unfolding lemma for `envelopeAlpha`. -/
theorem envelopeAlpha_def : envelopeAlpha = 4 / Real.pi - 1 := rfl
/-- Positivity of `envelopeAlpha`. -/
theorem envelopeAlpha_pos : 0 < envelopeAlpha := by
  rw [envelopeAlpha_def, sub_pos, one_lt_div Real.pi_pos]; exact Real.pi_lt_four
/-- Positive kernel `ν(s) = 4 s / (π (1 - s^2)^(3/2))` defining `walkEnvelope`. -/
noncomputable def envelopeKernel (s : ℝ) : ℝ := 4 * s / (Real.pi * (1 - s ^ 2) ^ ((3 : ℝ) / 2))
/-- Unfolding lemma for `envelopeKernel`. -/
theorem envelopeKernel_def (s : ℝ) :
    envelopeKernel s = 4 * s / (Real.pi * (1 - s ^ 2) ^ ((3 : ℝ) / 2)) := rfl
/-- Nonnegativity of `envelopeKernel` for `0 ≤ s`. -/
theorem envelopeKernel_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ envelopeKernel s := by
  rw [envelopeKernel_def]
  have hpow : 0 ≤ (1 - s ^ 2) ^ ((3 : ℝ) / 2) := by
    by_cases h1 : s ≤ 1
    · exact Real.rpow_nonneg (by nlinarith) _
    · rw [Real.rpow_def_of_neg (by nlinarith),
        show ((3 : ℝ) / 2) * Real.pi = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
  exact div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le hpow)
/-- Positive-kernel upper envelope `B_m` for `walkExpectedRange m`. -/
noncomputable def walkEnvelope (m : ℕ) : ℝ :=
  if m = 0 then 0 else envelopeAlpha + ∫ s in (0 : ℝ)..1, (1 - s ^ m) * envelopeKernel s
/-- Unfolding lemma for `walkEnvelope`. -/
theorem walkEnvelope_def (m : ℕ) : walkEnvelope m =
    if m = 0 then 0 else envelopeAlpha + ∫ s in (0 : ℝ)..1, (1 - s ^ m) * envelopeKernel s := rfl
/-- At `m = 0`, `walkEnvelope 0 = 0`. -/
@[simp] theorem walkEnvelope_zero : walkEnvelope 0 = 0 := ite_eq_left rfl
/-- At `m + 1`, `walkEnvelope (m + 1) = envelopeAlpha + ∫ s in 0..1, (1 - s^(m+1)) * ν(s)`. -/
theorem walkEnvelope_succ (m : ℕ) : walkEnvelope (m + 1) =
    envelopeAlpha + ∫ s in (0 : ℝ)..1, (1 - s ^ (m + 1)) * envelopeKernel s := by
  simp [walkEnvelope_def]
/-- Unified formula `B_m = α (1 - 0^m) + ∫ s in 0..1, (1 - s^m) ν(s)` for all `m : ℕ`. -/
theorem walkEnvelope_eq_unified (m : ℕ) : walkEnvelope m =
    envelopeAlpha * (1 - (0 : ℝ) ^ m) + ∫ s in (0 : ℝ)..1, (1 - s ^ m) * envelopeKernel s := by
  cases m <;> simp [walkEnvelope_zero, walkEnvelope_succ]
/-- Parity error `a_m = B_m - b_m` between `walkEnvelope` and `walkExpectedRange`. -/
noncomputable def parityError (m : ℕ) : ℝ := walkEnvelope m - walkExpectedRange m
/-- Unfolding lemma for `parityError`. -/
theorem parityError_def (m : ℕ) : parityError m = walkEnvelope m - walkExpectedRange m := rfl
/-- Envelope increment `J_d = B_d - B_{d - 1}`. -/
noncomputable def envelopeStep (d : ℕ) : ℝ := walkEnvelope d - walkEnvelope (d - 1)
/-- Unfolding lemma for `envelopeStep`. -/
theorem envelopeStep_def (d : ℕ) : envelopeStep d = walkEnvelope d - walkEnvelope (d - 1) := rfl
private lemma one_sub_pow_eq_mul_sum (s : ℝ) (m : ℕ) :
    1 - s ^ m = (1 - s) * ∑ j ∈ Finset.range m, s ^ j := by
  induction m with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring
private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx zero_le_one
    (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
private lemma continuousOn_parity_weight : ContinuousOn
    (fun s : ℝ ↦ Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) (Set.Icc 0 1) :=
  ContinuousOn.div (continuousOn_const.sub continuousOn_id).sqrt
    ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    fun s hs ↦ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hs.1) _).ne'
private lemma intervalIntegrable_div_sqrt_one_sub {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IntervalIntegrable (fun s : ℝ ↦ f s / Real.sqrt (1 - s)) volume 0 1 := by
  have hbeta := @TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
    1 (1 / 2) zero_lt_one (by norm_num) 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  refine (hbeta.mul_continuousOn (hf.mono (Set.uIcc_of_le zero_le_one).subset)).congr_uIoo
    fun s hs ↦ ?_
  rw [Set.uIoo_of_le zero_le_one] at hs; have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hpow : (1 - s) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (1 - s))⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg h1s.le, Real.sqrt_eq_rpow]
  dsimp only; rw [sub_self, Real.rpow_zero, one_mul, hpow, div_eq_mul_inv, mul_comm]
/-- Interval integrability of `(1 - s ^ m) * envelopeKernel s` on `[0, 1]`. -/
theorem intervalIntegrable_one_sub_pow_mul_envelopeKernel (m : ℕ) :
    IntervalIntegrable (fun s ↦ (1 - s ^ m) * envelopeKernel s) volume 0 1 := by
  have hf : ContinuousOn (fun s : ℝ ↦
      (4 * s / (Real.pi * (1 + s) ^ ((3 : ℝ) / 2))) * ∑ j ∈ Finset.range m, s ^ j)
      (Set.Icc 0 1) :=
    (ContinuousOn.div (by fun_prop) (ContinuousOn.mul continuousOn_const
      ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num)))
      fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ mul_ne_zero Real.pi_pos.ne'
        (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hs.1) _).ne').mul (by fun_prop)
  refine (intervalIntegrable_div_sqrt_one_sub hf).congr_uIoo fun s hs ↦ ?_
  rw [Set.uIoo_of_le zero_le_one] at hs
  have h1s_sub := sub_pos.mpr hs.2; have h1s_add : 0 < 1 + s := by linarith [hs.1]
  rw [envelopeKernel_def, one_sub_pow_eq_mul_sum s m, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring,
    Real.mul_rpow h1s_sub.le h1s_add.le, rpow_three_halves_eq_mul_sqrt h1s_sub.le]
  have h1 := (Real.sqrt_pos.mpr h1s_sub).ne'; have h2 := Real.pi_pos.ne'
  have h3 := (Real.rpow_pos_of_pos h1s_add ((3 : ℝ) / 2)).ne'; field_simp
private lemma integral_cos_pow_pi_odd (r : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * r + 1) = 0 := by
  induction r with | zero => simp | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, @integral_cos_pow 0 Real.pi (2 * k + 1), ih]
    simp
private lemma integral_cos_pow_pi_even (r : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * r) =
      Real.pi * (4 : ℝ)⁻¹ ^ r * (Nat.choose (2 * r) r : ℝ) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, @integral_cos_pow 0 Real.pi (2 * k), ih]
    simp only [Real.sin_pi, mul_zero, Real.sin_zero, sub_zero, zero_div, zero_add]
    have hch1 : ((2 * k + 2 : ℕ) : ℝ) * (Nat.choose (2 * k + 1) k : ℝ) =
        (Nat.choose (2 * k + 2) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [show 2 * k + 1 + 1 = 2 * k + 2 by ring] using
        Nat.add_one_mul_choose_eq (2 * k + 1) k :
        (2 * k + 2) * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 2) (k + 1) * (k + 1))
    have hch2 : ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) =
        (Nat.choose (2 * k + 1) k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (2 * k) k
      rw [show Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k from by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega] at h
      exact_mod_cast h
    have hchR : ((2 * k + 1 : ℝ) / (2 * k + 2)) * (Nat.choose (2 * k) k : ℝ) =
        (4 : ℝ)⁻¹ * (Nat.choose (2 * k + 2) (k + 1) : ℝ) := by
      push_cast at hch1 hch2 ⊢; have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; nlinarith
    push_cast; rw [pow_succ']; linear_combination Real.pi * (4 : ℝ)⁻¹ ^ k * hchR
private lemma integral_cos_pow_add_succ (m : ℕ) :
    (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ ^ m + Real.cos θ ^ (m + 1)) =
      (2 : ℝ)⁻¹ ^ m * (Nat.choose m (m / 2) : ℝ) := by
  have hi1 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ m) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  have hi2 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ (m + 1)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_add hi1 hi2]; have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show r + r = 2 * r by ring, integral_cos_pow_pi_even r, integral_cos_pow_pi_odd r,
      add_zero, show (2 * r) / 2 = r by omega,
      show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul, mul_comm 2 r]; field_simp
  · rw [integral_cos_pow_pi_odd r, zero_add, show 2 * r + 1 + 1 = 2 * (r + 1) by ring,
      integral_cos_pow_pi_even (r + 1)]
    have hchR : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) = 2 * (Nat.choose (2 * r + 1) r : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (2 * r + 1) r
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring] at h
      exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) (by linarith)
    rw [show (2 * r + 1) / 2 = r by omega, hchR, show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num,
      ← pow_mul, show 2 * (r + 1) = (2 * r + 1) + 1 by ring, pow_succ']; field_simp
/-- Integral representation (in angular coordinates) of
`walkExpectedRange m`. -/
theorem walkExpectedRange_eq_integral_cos (m : ℕ) : walkExpectedRange m = (Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos θ) * ∑ j ∈ Finset.range m, Real.cos θ ^ j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show walkExpectedRange (k + 1) = walkExpectedRange k +
      (2 : ℝ)⁻¹ ^ k * (Nat.choose k (k / 2) : ℝ) by linarith [walkExpectedRange_succ_sub k],
      ih, ← integral_cos_pow_add_succ k, ← mul_add, ← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Finset.sum_range_succ, pow_succ]; ring
private lemma envelopeAlpha_eq_integral : envelopeAlpha =
      (Real.pi)⁻¹ * ∫ s in (0 : ℝ)..1, 2 * (Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) := by
  let F : ℝ → ℝ := fun s ↦ Real.arccos s - 2 * Real.sqrt ((1 - s) / (1 + s))
  have hcont : ContinuousOn F (Set.Icc 0 1) :=
    Real.continuous_arccos.continuousOn.sub (continuousOn_const.mul
      (ContinuousOn.div (continuousOn_const.sub continuousOn_id)
        (continuousOn_const.add continuousOn_id) fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦
          (add_pos_of_pos_of_nonneg zero_lt_one hs.1).ne').sqrt)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) s := fun s ⟨hs0, hs1⟩ ↦ by
    have h1s_sub : 0 < 1 - s := sub_pos.mpr hs1; have h1s_add : 0 < 1 + s := by linarith
    have hd1 := Real.hasDerivAt_arccos (by linarith : s ≠ -1) (by linarith : s ≠ 1)
    have hd_quot : HasDerivAt (fun x : ℝ ↦ (1 - x) / (1 + x))
        ((-1 * (1 + s) - (1 - s) * 1) / (1 + s) ^ 2) s :=
      ((hasDerivAt_id s).const_sub 1).div ((hasDerivAt_id s).const_add 1) h1s_add.ne'
    have hdiv_ne : (1 - s) / (1 + s) ≠ 0 := div_ne_zero h1s_sub.ne' h1s_add.ne'
    refine (hd1.sub ((HasDerivAt.comp s (Real.hasDerivAt_sqrt hdiv_ne) hd_quot).const_mul
      (2 : ℝ))).congr_deriv ?_
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, Real.sqrt_mul h1s_sub.le,
      Real.sqrt_div h1s_sub.le, rpow_three_halves_eq_mul_sqrt h1s_add.le]
    have h1 := (Real.sqrt_pos.mpr h1s_sub).ne'; have h2 := (Real.sqrt_pos.mpr h1s_add).ne'
    have h3 := h1s_add.ne'; have hsq1 := Real.sq_sqrt h1s_sub.le
    have hsq2 := Real.sq_sqrt h1s_add.le; field_simp; rw [hsq1, hsq2]; ring
  have hpi := Real.pi_pos.ne'
  rw [intervalIntegral.integral_const_mul, show (∫ s in (0 : ℝ)..1,
      Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) = 2 - Real.pi / 2 from by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      (continuousOn_parity_weight.intervalIntegrable_of_Icc zero_le_one)]; dsimp only [F]; norm_num,
    envelopeAlpha_def]; field_simp; ring
private lemma intervalIntegral_zero_one_eq_cos (h : ℝ → ℝ) : ∫ s in (0 : ℝ)..1, h s =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * h (Real.cos θ) := by
  have himg : Real.cos '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) 1 := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact ⟨Real.cos_pi_div_two ▸ Real.strictAntiOn_cos ⟨h0.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpi,
        Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨h0.le, by linarith [Real.pi_pos]⟩ h0⟩
    · rintro ⟨hs0, hs1⟩; exact ⟨Real.arccos s, ⟨Real.arccos_pos.mpr hs1,
        Real.arccos_lt_pi_div_two.mpr hs0⟩, Real.cos_arccos (by linarith) hs1.le⟩
  have hinj : Set.InjOn Real.cos (Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
    Real.strictAntiOn_cos.injOn.mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])))
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    ← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt) hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ ⟨h0, hpi⟩ ↦ ?_
  rw [smul_eq_mul, abs_neg,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))]
private lemma sin_and_cos_on_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ ∧ Real.cos θ < 1 ∧ -1 < Real.cos θ ∧ Real.sqrt (1 - Real.cos θ ^ 2) =
      Real.sin θ := by
  have h0 := hθ.1; have hpi : θ < Real.pi := lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  exact ⟨hsin,
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0,
    Real.cos_pi ▸ Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi,
    by rw [← Real.sin_sq θ, Real.sqrt_sq hsin.le]⟩
private lemma walkExpectedRange_eq_integral_zero_one (m : ℕ) : walkExpectedRange m = (Real.pi)⁻¹ *
        ((∫ s in (0 : ℝ)..1, ((1 + s) / (1 - s)) * (1 - s ^ m) / Real.sqrt (1 - s ^ 2)) +
         (∫ s in (0 : ℝ)..1, ((1 - s) / (1 + s)) * (1 - (-s) ^ m) / Real.sqrt (1 - s ^ 2))) := by
  rw [walkExpectedRange_eq_integral_cos m]
  let F : ℝ → ℝ := fun θ ↦ (1 + Real.cos θ) * ∑ j ∈ Finset.range m, Real.cos θ ^ j
  have hFcont : Continuous F := by fun_prop
  rw [(intervalIntegral.integral_add_adjacent_intervals
      (hFcont.intervalIntegrable 0 (Real.pi / 2))
      (hFcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm,
    show (∫ θ in (Real.pi / 2)..Real.pi, F θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), F (Real.pi - θ) from by
      have hcomp := intervalIntegral.integral_comp_sub_left F Real.pi (a := 0) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp; exact hcomp.symm,
    intervalIntegral_zero_one_eq_cos
      (fun s ↦ ((1 + s) / (1 - s)) * (1 - s ^ m) / Real.sqrt (1 - s ^ 2)),
    intervalIntegral_zero_one_eq_cos
      (fun s ↦ ((1 - s) / (1 + s)) * (1 - (-s) ^ m) / Real.sqrt (1 - s ^ 2))]
  congr 1; congr 1
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    obtain ⟨hsin, hcos_lt, _, hsqrt⟩ := sin_and_cos_on_Ioc hθ
    dsimp only [F]; rw [hsqrt, one_sub_pow_eq_mul_sum (Real.cos θ) m]
    have h1c := sub_ne_zero.mpr hcos_lt.ne'; have hsin_ne := hsin.ne'; field_simp
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    obtain ⟨hsin, _, hcos_gt, hsqrt⟩ := sin_and_cos_on_Ioc hθ
    dsimp only [F]; rw [Real.cos_pi_sub, hsqrt, one_sub_pow_eq_mul_sum (-Real.cos θ) m]
    have h1c : 1 + Real.cos θ ≠ 0 := by linarith
    have hsin_ne := hsin.ne'; field_simp; ring
private lemma intervalIntegrable_walkExpectedRange_part1 (m : ℕ) :
    IntervalIntegrable (fun s :
      ℝ ↦ ((1 + s) / (1 - s)) * (1 - s ^ m) / Real.sqrt (1 - s ^ 2)) volume 0 1 := by
  have hf : ContinuousOn
      (fun s : ℝ ↦ ((1 + s) / Real.sqrt (1 + s)) * ∑ j ∈ Finset.range m, s ^ j) (Set.Icc 0 1) :=
    (ContinuousOn.div (by fun_prop) (continuousOn_const.add continuousOn_id).sqrt
      fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ (Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg zero_lt_one hs.1)).ne').mul (by fun_prop)
  refine (intervalIntegrable_div_sqrt_one_sub hf).congr_uIoo fun s hs ↦ ?_
  rw [Set.uIoo_of_le zero_le_one] at hs
  have h1s_sub := sub_pos.mpr hs.2; have h1s_add : 0 < 1 + s := by linarith [hs.1]
  rw [one_sub_pow_eq_mul_sum s m, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring,
    Real.sqrt_mul h1s_sub.le]
  have h1 := (Real.sqrt_pos.mpr h1s_sub).ne'; have h2 := (Real.sqrt_pos.mpr h1s_add).ne'
  have h3 := h1s_sub.ne'; field_simp
private lemma intervalIntegrable_walkExpectedRange_part2 (m : ℕ) :
    IntervalIntegrable (fun s :
      ℝ ↦ ((1 - s) / (1 + s)) * (1 - (-s) ^ m) / Real.sqrt (1 - s ^ 2)) volume 0 1 := by
  have hcont : ContinuousOn
      (fun s : ℝ ↦ (Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) * (1 - (-s) ^ m))
      (Set.Icc 0 1) := continuousOn_parity_weight.mul (by fun_prop)
  refine (hcont.intervalIntegrable_of_Icc zero_le_one).congr_uIoo fun s hs ↦ ?_
  rw [Set.uIoo_of_le zero_le_one] at hs
  have h1s_sub := sub_pos.mpr hs.2; have h1s_add : 0 < 1 + s := by linarith [hs.1]
  have hrpow := rpow_three_halves_eq_mul_sqrt h1s_add.le
  dsimp only; rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, Real.sqrt_mul h1s_sub.le, hrpow]
  have hsq := Real.sq_sqrt h1s_sub.le; have h1 := (Real.sqrt_pos.mpr h1s_sub).ne'
  have h2 := (Real.sqrt_pos.mpr h1s_add).ne'; have h3 := h1s_add.ne'; field_simp; rw [hsq]
/-- Unified integral representation of `parityError m`. -/
theorem parityError_eq_unified (m : ℕ) : parityError m = (Real.pi)⁻¹ * ∫ s in (0 : ℝ)..1,
        (Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) * (s ^ m + (-s) ^ m - 2 * (0 : ℝ) ^ m) := by
  cases m with
  | zero =>
    rw [parityError_def, walkEnvelope_zero, walkExpectedRange_zero, sub_self]
    simp_rw [show ∀ s : ℝ, s ^ 0 + (-s) ^ 0 - 2 * (0 : ℝ) ^ 0 = 0 from fun _ ↦ by norm_num,
      mul_zero, intervalIntegral.integral_zero, mul_zero]
  | succ k =>
    rw [parityError_def, walkEnvelope_succ, envelopeAlpha_eq_integral,
      walkExpectedRange_eq_integral_zero_one]
    have hi1 := (intervalIntegrable_one_sub_pow_mul_envelopeKernel (k + 1)).const_mul Real.pi
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ 2 * (Real.sqrt (1 - s) / (1 + s) ^
      ((3 : ℝ) / 2))) volume 0 1 :=
      (continuousOn_const.mul continuousOn_parity_weight).intervalIntegrable_of_Icc zero_le_one
    have hi3 := intervalIntegrable_walkExpectedRange_part1 (k + 1)
    have hi4 := intervalIntegrable_walkExpectedRange_part2 (k + 1)
    rw [show (∫ s in (0 : ℝ)..1, (1 - s ^ (k + 1)) * envelopeKernel s) =
        (Real.pi)⁻¹ * ∫ s in (0 : ℝ)..1, Real.pi * ((1 - s ^ (k + 1)) * envelopeKernel s) from
        by rw [intervalIntegral.integral_const_mul, inv_mul_cancel_left₀ Real.pi_pos.ne'],
      ← mul_add, ← intervalIntegral.integral_add hi2 hi1, ← intervalIntegral.integral_add hi3 hi4,
      ← mul_sub, ← intervalIntegral.integral_sub (hi2.add hi1) (hi3.add hi4)]
    congr 1; refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hs; rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp [envelopeKernel_def]
    · have h1s_sub : 0 < 1 - s := sub_pos.mpr hs1; have h1s_add : 0 < 1 + s := by linarith [hs.1]
      rw [envelopeKernel_def, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring,
        Real.mul_rpow h1s_sub.le h1s_add.le, Real.sqrt_mul h1s_sub.le,
        rpow_three_halves_eq_mul_sqrt h1s_sub.le, rpow_three_halves_eq_mul_sqrt h1s_add.le]
      have ha := (Real.sqrt_pos.mpr h1s_sub).ne'; have hb := (Real.sqrt_pos.mpr h1s_add).ne'
      have hc := h1s_sub.ne'; have hd := h1s_add.ne'; have hsq1 := Real.sq_sqrt h1s_sub.le
      simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero]; field_simp; rw [hsq1]; ring
/-- At `m = 0`, `parityError 0 = 0`. -/
@[simp] theorem parityError_zero : parityError 0 = 0 := by
  rw [parityError_def, walkEnvelope_zero, walkExpectedRange_zero, sub_self]
/-- For odd `m`, `parityError m = 0`. -/
theorem parityError_odd {m : ℕ} (hm : Odd m) : parityError m = 0 := by
  rw [parityError_eq_unified m]; simp [hm.pos.ne', fun s : ℝ ↦ hm.neg_pow s]
/-- Positive-even integral formula for `parityError m`. -/
theorem parityError_even {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    parityError m = (2 / Real.pi) * ∫ s in (0 :
      ℝ)..1, (Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) * s ^ m := by
  rw [parityError_eq_unified m]
  simp_rw [fun s : ℝ ↦ hm.neg_pow s, zero_pow hm0.ne', mul_zero, sub_zero, ← two_mul,
    mul_left_comm _ (2 : ℝ), intervalIntegral.integral_const_mul]; ring
/-- Nonnegativity of `parityError m` for all `m : ℕ`. -/
theorem parityError_nonneg (m : ℕ) : 0 ≤ parityError m := by
  rcases Nat.even_or_odd m with hm | hm
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [parityError_even hm (Nat.pos_of_ne_zero hm0)]
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ by
        have h1s : 0 ≤ 1 + s := by linarith [hs.1]
        exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1s _))
          (pow_nonneg hs.1 _))
  · rw [parityError_odd hm]
/-- Strict positivity of `parityError m` for positive even `m`. -/
theorem parityError_pos_of_even {m : ℕ} (hm : Even m) (hm0 : 0 < m) : 0 < parityError m := by
  rw [parityError_even hm hm0]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos zero_lt_one
    (continuousOn_parity_weight.mul (by fun_prop)) (fun s hs ↦ by
      have h1s : 0 ≤ 1 + s := by linarith [hs.1]
      exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1s _))
        (pow_nonneg hs.1.le _)) ⟨1 / 2, by norm_num, ?_⟩)
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.rpow_pos_of_pos (by norm_num) _)) (pow_pos (by norm_num) _)
private lemma envelopeStep_integral_sub (k : ℕ) : envelopeStep (k + 2) =
      ∫ s in (0 : ℝ)..1, (1 - s ^ (k + 2)) * envelopeKernel s -
        (1 - s ^ (k + 1)) * envelopeKernel s := by
  rw [envelopeStep_def, show k + 2 - 1 = k + 1 by omega, walkEnvelope_succ, walkEnvelope_succ,
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_one_sub_pow_mul_envelopeKernel (k + 2))
      (intervalIntegrable_one_sub_pow_mul_envelopeKernel (k + 1))]
/-- Integral formula for `envelopeStep d` when `d ≥ 2`. -/
theorem envelopeStep_eq_integral {d : ℕ} (hd : 2 ≤ d) :
    envelopeStep d = (4 / Real.pi) * ∫ s in (0 :
      ℝ)..1, s ^ d / ((1 + s) ^ ((3 : ℝ) / 2) * Real.sqrt (1 - s)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [envelopeStep_integral_sub k, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at hs; rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · simp [envelopeKernel_def]
  · have h1s_sub : 0 < 1 - s := sub_pos.mpr hs1; have h1s_add : 0 < 1 + s := by linarith [hs.1]
    rw [envelopeKernel_def, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring,
      Real.mul_rpow h1s_sub.le h1s_add.le, rpow_three_halves_eq_mul_sqrt h1s_sub.le,
      show s ^ (k + 2) = s ^ k * s ^ 2 by ring, show s ^ (k + 1) = s ^ k * s by ring]
    have ha := (Real.sqrt_pos.mpr h1s_sub).ne'
    have hb := (Real.rpow_pos_of_pos h1s_add ((3 : ℝ) / 2)).ne'
    have hc := h1s_sub.ne'; have hpi := Real.pi_pos.ne'; field_simp; ring
private lemma envelopeStep_ge_beta (d : ℕ) (hd : 2 ≤ d) :
    (√2 / Real.pi) * ProbabilityTheory.beta (d + 1) (1 / 2) ≤ envelopeStep d := by
  rw [envelopeStep_eq_integral hd]; have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hbeta_eq : ProbabilityTheory.beta (d + 1) (1 / 2) =
      ∫ s in (0 : ℝ)..1, s ^ (d : ℝ) / Real.sqrt (1 - s) := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow hd_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hs; rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · rw [sub_self, Real.zero_rpow (by norm_num), mul_zero, Real.sqrt_zero, div_zero]
    · have h1s := sub_pos.mpr hs1
      rw [add_sub_cancel_right, show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num,
        Real.rpow_neg h1s.le, Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  rw [hbeta_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hi1 := (intervalIntegrable_div_sqrt_one_sub
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (Nat.cast_nonneg d))).const_mul (√2 / Real.pi)
  have hi2 := (intervalIntegrable_div_sqrt_one_sub (continuousOn_const.mul (ContinuousOn.div
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ d) (Set.Icc 0 1))
    ((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    fun s hs ↦ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hs.1) _).ne'))).congr
    fun s _ ↦ (by ring : (4 / Real.pi) * (s ^ d / (1 + s) ^ ((3 : ℝ) / 2)) / Real.sqrt (1 - s) =
      (4 / Real.pi) * (s ^ d / ((1 + s) ^ ((3 : ℝ) / 2) * Real.sqrt (1 - s))))
  refine intervalIntegral.integral_mono_on zero_le_one hi1 hi2 fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [Real.zero_rpow (Nat.cast_ne_zero.mpr (by omega)), zero_pow (by omega)]; simp
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp
    · have h1s_add : 0 < 1 + s := by linarith
      have hpow_le : (1 + s) ^ ((3 : ℝ) / 2) ≤ 2 * √2 :=
        (Real.rpow_le_rpow h1s_add.le (by linarith) (by norm_num)).trans_eq
          (rpow_three_halves_eq_mul_sqrt (by norm_num))
      have hle : √2 / Real.pi ≤ (4 / Real.pi) / (1 + s) ^ ((3 : ℝ) / 2) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos h1s_add _)).mpr
          ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by
            have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
            linear_combination (2 / Real.pi) * h2))
      rw [Real.rpow_natCast s d]
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
/-- Strict positivity of `envelopeStep d` for `d ≥ 2`. -/
theorem envelopeStep_pos {d : ℕ} (hd : 2 ≤ d) : 0 < envelopeStep d := by
  have hpi := Real.pi_pos; have hg1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d + 1)
  have hg2 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hg3 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1 + 1 / 2)
  have hge := envelopeStep_ge_beta d hd; rw [ProbabilityTheory.beta] at hge
  exact (by positivity : 0 < (√2 / Real.pi) * (Real.Gamma ((d : ℝ) + 1) * Real.Gamma (1 / 2) /
      Real.Gamma (((d : ℝ) + 1) + 1 / 2))).trans_le hge
/-- Exact value `walkExpectedRange 2 = 3 / 2`. -/
theorem walkExpectedRange_two : walkExpectedRange 2 = 3 / 2 := by
  have h := walkExpectedRange_succ_sub 1; rw [walkExpectedRange_one] at h; norm_num at h; linarith
/-- Exact value `walkExpectedRange 3 = 2`. -/
theorem walkExpectedRange_three : walkExpectedRange 3 = 2 := by
  have h := walkExpectedRange_succ_sub 2; rw [walkExpectedRange_two] at h; norm_num at h; linarith
/-- Exact value `walkEnvelope 1 = 1`. -/
theorem walkEnvelope_one : walkEnvelope 1 = 1 :=
  (sub_eq_zero.mp (parityError_odd (by decide : Odd 1))).trans walkExpectedRange_one
/-- Exact value `walkEnvelope 2 = 8 / π - 1`. -/
theorem walkEnvelope_two : walkEnvelope 2 = 8 / Real.pi - 1 := by
  rw [walkEnvelope_succ 1, envelopeAlpha_def, show (∫ s in (0 : ℝ)..1,
      (1 - s ^ 2) * envelopeKernel s) = (4 / Real.pi) *
      ∫ s in (0 : ℝ)..1, s / Real.sqrt (1 - s ^ 2) from by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hs; rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp [envelopeKernel_def]
    · have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
      rw [envelopeKernel_def, rpow_three_halves_eq_mul_sqrt h1s.le]
      have h1 := h1s.ne'; have h2 := (Real.sqrt_pos.mpr h1s).ne'; have hpi := Real.pi_pos.ne'
      field_simp]
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -Real.sqrt (1 - x ^ 2)) (s / Real.sqrt (1 - s ^ 2)) s := by
    intro s ⟨hs0, hs1⟩; have h1s : 0 < 1 - s ^ 2 := by nlinarith
    refine (HasDerivAt.comp s (Real.hasDerivAt_sqrt h1s.ne')
      (by simpa using ((hasDerivAt_id s).pow 2).const_sub 1)).neg.congr_deriv ?_
    have h2 := (Real.sqrt_pos.mpr h1s).ne'; field_simp
  have hi : IntervalIntegrable (fun s : ℝ ↦ s / Real.sqrt (1 - s ^ 2)) volume 0 1 :=
    (intervalIntegrable_div_sqrt_one_sub (ContinuousOn.div continuousOn_id
      (continuousOn_const.add continuousOn_id).sqrt fun s hs ↦
        (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one hs.1)).ne')).congr_uIoo
      fun s hs ↦ by
        rw [Set.uIoo_of_le zero_le_one] at hs
        change (s / Real.sqrt (1 + s)) / Real.sqrt (1 - s) = s / Real.sqrt (1 - s ^ 2)
        rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, Real.sqrt_mul (sub_pos.mpr hs.2).le,
          div_div, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt.neg hderiv hi]
  norm_num; ring
/-- Exact value `walkEnvelope 3 = 2`. -/
theorem walkEnvelope_three : walkEnvelope 3 = 2 :=
  (sub_eq_zero.mp (parityError_odd (by decide : Odd 3))).trans walkExpectedRange_three
/-- Exact value `envelopeStep 2 = 8 / π - 2`. -/
theorem envelopeStep_two : envelopeStep 2 = 8 / Real.pi - 2 := by
  rw [envelopeStep_def, show 2 - 1 = 1 by rfl, walkEnvelope_two, walkEnvelope_one]; ring
/-- Exact value `envelopeStep 3 = 3 - 8 / π`. -/
theorem envelopeStep_three : envelopeStep 3 = 3 - 8 / Real.pi := by
  rw [envelopeStep_def, show 3 - 1 = 2 by rfl, walkEnvelope_three, walkEnvelope_two]; ring
end PositiveKernelEnvelope
/-! ### Part C: Generating-Function Inequality and Comparison -/
section GeneratingFunctionComparison
/-- Graphic rank `|V| - k(A)` of the spanning subgraph on `V` generated by `A`. -/
noncomputable def edgeRank (V : Type*) [Fintype V] (A : Finset (Sym2 V)) : ℕ :=
  Fintype.card V - Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent
/-- Unfolding lemma for `edgeRank`. -/
@[simp] theorem edgeRank_def (V : Type*) [Fintype V] (A : Finset (Sym2 V)) : edgeRank V A =
    Fintype.card V - Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := rfl
private lemma edgeRank_mono {V : Type*} [Fintype V] {A B : Finset (Sym2 V)} (hAB : A ⊆ B) :
    edgeRank V A ≤ edgeRank V B := by
  rw [edgeRank_def, edgeRank_def]
  have hle : SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤
      SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) :=
    SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hAB)
  have hcard : Nat.card (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).ConnectedComponent ≤
      Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := by
    refine Nat.card_le_card_of_surjective
      (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)) fun C ↦ ?_
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact ⟨(SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).connectedComponentMk v, rfl⟩
  omega
private lemma exists_spanning_tree_edgeFinset {V : Type*} [Fintype V]
    (S : SimpleGraph V) [Fintype S.edgeSet] (hS : S.Connected) (d : ℕ)
    (hd_card : Fintype.card V = d + 1) :
    ∃ E_T : Finset (Sym2 V), E_T ⊆ S.edgeFinset ∧ E_T.card = d ∧ ∀ F ⊆ E_T,
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ∧ edgeRank V F = F.card := by
  classical
  obtain ⟨T, hTS, hTacyc, hTreach⟩ := S.exists_isAcyclic_reachable_eq_le
  refine ⟨T.edgeFinset, fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
    (SimpleGraph.edgeSet_mono hTS (SimpleGraph.mem_edgeFinset.mp he)), ?_, fun F hFE ↦ ?_⟩
  · have hTconn : T.Connected :=
      { preconnected := fun u v ↦ hTreach ▸ hS.preconnected u v, nonempty := hS.nonempty }
    have hcomp : Nat.card T.ConnectedComponent = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨T.connectedComponentMk hS.nonempty.some, fun c ↦ by
        obtain ⟨v, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.eq.mpr (hTconn.preconnected _ v).symm⟩
    have h := hTacyc.ncard_edgeSet_add_card_connectedComponent
    rw [← T.coe_edgeFinset, Set.ncard_coe_finset, hcomp,
      Nat.card_eq_fintype_card (α := V), hd_card] at h; omega
  · have hle : SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) ≤ T := by
      rw [← SimpleGraph.fromEdgeSet_edgeSet T]
      exact SimpleGraph.fromEdgeSet_mono fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hFE he)
    have hFacyc := hTacyc.anti hle
    have hedge : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) :=
      (SimpleGraph.edgeSet_fromEdgeSet _).trans (sdiff_eq_left.mpr (Set.disjoint_left.mpr
        fun e he ↦ T.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hFE he))))
    have h := hFacyc.ncard_edgeSet_add_card_connectedComponent
    rw [hedge, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V)] at h
    exact ⟨hFacyc, by rw [edgeRank_def]; omega⟩
private lemma pmf_sum_powerset_eq_one {V : Type*} (S : SimpleGraph V) [Fintype S.edgeSet]
    (μ : PMF (Finset (Sym2 V))) (hsupp : ∀ A ∈ μ.support, A ⊆ S.edgeFinset) :
    ∑ A ∈ S.edgeFinset.powerset, (μ A).toReal = 1 := by classical
  have hfin : ∑ A ∈ S.edgeFinset.powerset, μ A = 1 :=
    (tsum_eq_sum fun A hA ↦ by
      rw [Finset.mem_powerset] at hA; by_contra hne
      exact hA (hsupp A ((PMF.mem_support_iff μ A).mpr hne))).symm.trans μ.tsum_coe
  rw [← ENNReal.toReal_sum fun A _ ↦ PMF.apply_ne_top μ A, hfin, ENNReal.toReal_one]
private lemma pow_sub_pow_ge {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {x u d : ℕ} (hxu : x ≤ u) (hud : u ≤ d) :
    ((u - x : ℕ) : ℝ) * (1 - s) * s ^ (d - 1) ≤ s ^ x - s ^ u := by
  obtain ⟨r, rfl⟩ : ∃ r, u = x + r := ⟨u - x, by omega⟩; rw [show x + r - x = r by omega]
  have hid : ∀ k : ℕ, s ^ x - s ^ (x + k) = (1 - s) * ∑ j ∈ Finset.range k, s ^ (x + j) :=
    fun k ↦ by induction k with | zero => simp | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, show x + (j + 1) = (x + j) + 1 by ring, pow_succ]
      ring
  rw [hid r]
  have hsum : (r : ℝ) * s ^ (d - 1) ≤ ∑ k ∈ Finset.range r, s ^ (x + k) := by
    simpa [Finset.sum_const] using (Finset.sum_le_sum fun k hk ↦ pow_le_pow_of_le_one hs0 hs1
      (by rw [Finset.mem_range] at hk; omega) : ∑ _k ∈ Finset.range r, s ^ (d - 1) ≤ _)
  exact (by ring : (r : ℝ) * (1 - s) * s ^ (d - 1) = (1 - s) * ((r : ℝ) * s ^ (d - 1))) ▸
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hs1)
private lemma tree_subset_expansion {V : Type*} [DecidableEq V]
    (S : SimpleGraph V) [Fintype S.edgeSet] (E_T : Finset (Sym2 V)) (d : ℕ) (hETcard : E_T.card = d)
    (μ : PMF (Finset (Sym2 V))) (p s : ℝ) :
    let U : Finset (Sym2 V) → ℕ := fun A ↦ d - (A ∩ E_T).card
    (∑ A ∈ S.edgeFinset.powerset, (μ A).toReal * s ^ U A) - (1 - p + p * s) ^ d =
      ∑ F ∈ E_T.powerset, (1 - s) ^ F.card * s ^ (d - F.card) *
        ((∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ F ⊆ A), (μ A).toReal) -
          (1 - p) ^ F.card) := by
  intro U
  have hU_expand : ∀ A, s ^ U A = ∑ F ∈ E_T.powerset,
      (if F ⊆ A then (1 : ℝ) else 0) * (1 - s) ^ F.card * s ^ (d - F.card) := fun A ↦ by
    have hprod : s ^ U A = ∏ e ∈ E_T, ((if e ∈ A then (1 - s) else 0) + s) := by
      rw [Finset.prod_congr rfl (fun e _ ↦ show ((if e ∈ A then (1 - s) else 0) + s) =
        if e ∈ A then (1 : ℝ) else s from by split_ifs <;> ring), Finset.prod_ite,
        Finset.prod_const_one, one_mul, Finset.prod_const]; congr 1
      have hpart := E_T.card_filter_add_card_filter_not (fun e ↦ e ∈ A)
      rw [show E_T.filter (fun e ↦ e ∈ A) = A ∩ E_T from by ext e; simp [and_comm], hETcard]
        at hpart; dsimp only [U]; omega
    rw [hprod, Finset.prod_add]; refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [Finset.mem_powerset] at hF
    rw [show (∏ e ∈ F, if e ∈ A then (1 - s) else 0) = (if F ⊆ A then (1 : ℝ) else 0) *
      (1 - s) ^ F.card from by
      by_cases hFA : F ⊆ A
      · rw [ite_eq_left hFA, one_mul, Finset.prod_congr rfl (fun e he ↦ ite_eq_left (hFA he)),
          Finset.prod_const]
      · obtain ⟨e, heF, heA⟩ := Finset.not_subset.mp hFA
        rw [ite_eq_right hFA, zero_mul, Finset.prod_eq_zero heF (ite_eq_right heA)],
      Finset.prod_const, Finset.card_sdiff_of_subset hF, hETcard]
  have hY_expand : (1 - p + p * s) ^ d =
      ∑ F ∈ E_T.powerset, (1 - p) ^ F.card * (1 - s) ^ F.card * s ^ (d - F.card) := by
    rw [show (1 - p + p * s) ^ d = ∏ _e ∈ E_T, ((1 - s) * (1 - p) + s) from by
      rw [Finset.prod_const, hETcard]; congr 1; ring, Finset.prod_add]
    refine Finset.sum_congr rfl fun F hF ↦ ?_; rw [Finset.mem_powerset] at hF
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hF, hETcard,
      mul_pow]; ring
  simp_rw [hU_expand, Finset.mul_sum]; rw [Finset.sum_comm, hY_expand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [show (∑ A ∈ S.edgeFinset.powerset, (μ A).toReal * ((if F ⊆ A then (1 : ℝ) else 0) *
      (1 - s) ^ F.card * s ^ (d - F.card))) = (1 - s) ^ F.card * s ^ (d - F.card) *
      ∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ F ⊆ A), (μ A).toReal from by
    rw [Finset.mul_sum]
    simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ ↦ by ring]; ring
/-- Generating-function inequality retaining the mean rank surplus `Δ`. -/
theorem pgf_of_forest_bound {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [Fintype S.edgeSet] (hS : S.Connected)
    (d : ℕ) (hd_card : Fintype.card V = d + 1) (hd : 1 ≤ d)
    (μ : PMF (Finset (Sym2 V))) (hsupp : ∀ A ∈ μ.support, A ⊆ S.edgeFinset)
    (p : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hforest : ∀ F : Finset (Sym2 V), F ⊆ S.edgeFinset →
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic → (1 - p) ^ F.card ≤
        ∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ F ⊆ A), (μ A).toReal) :
    let q : Finset (Sym2 V) → ℕ := edgeRank V; let X : Finset (Sym2 V) → ℕ := fun A ↦ d - q A
    let Δ : ℝ := (∑ A ∈ S.edgeFinset.powerset, (μ A).toReal * (q A : ℝ)) - (1 - p) * d
    0 ≤ Δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Δ * (1 - s) * s ^ (d - 1) ≤
        (∑ A ∈ S.edgeFinset.powerset, (μ A).toReal * s ^ X A) - (1 - p + p * s) ^ d := by
  classical
  intro q X Δ
  obtain ⟨E_T, hETS, hETcard, hETforest⟩ := exists_spanning_tree_edgeFinset S hS d hd_card
  have hsum_mu := pmf_sum_powerset_eq_one S μ hsupp; let P := S.edgeFinset.powerset
  let μR : Finset (Sym2 V) → ℝ := fun A ↦ (μ A).toReal
  let Z : Finset (Sym2 V) → ℕ := fun A ↦ (A ∩ E_T).card
  let U : Finset (Sym2 V) → ℕ := fun A ↦ d - Z A
  have hZq : ∀ A, Z A ≤ q A := fun A ↦ by
    dsimp only [Z, q]; rw [← (hETforest (A ∩ E_T) Finset.inter_subset_right).2]
    exact edgeRank_mono Finset.inter_subset_left
  have hqd : ∀ A, q A ≤ d := fun A ↦ by
    dsimp only [q]; rw [edgeRank_def, hd_card]
    have : Finite (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent :=
      Finite.of_surjective _ Quot.mk_surjective
    have : Nonempty (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent :=
      ⟨_root_.Quot.mk _ hS.nonempty.some⟩
    have := Nat.card_pos (α := (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent)
    omega
  have hZ_sum : (∑ A ∈ P, μR A * (Z A : ℝ)) =
      ∑ e ∈ E_T, ∑ A ∈ P.filter (fun A ↦ ({e} : Finset (Sym2 V)) ⊆ A), μR A := by
    have hcard : ∀ A, (Z A : ℝ) = ∑ e ∈ E_T, if e ∈ A then (1 : ℝ) else 0 := fun A ↦ by
      dsimp only [Z]; rw [show A ∩ E_T = E_T.filter (fun e ↦ e ∈ A) from by ext e; simp [and_comm],
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; congr 1; ext A; simp
  have hΔ_ge : 0 ≤ Δ := by
    have hle := Finset.sum_le_sum (s := P) fun A _ ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hZq A)) (ENNReal.toReal_nonneg (a := μ A))
    have hΔZ : (1 - p) * d ≤ ∑ A ∈ P, μR A * (Z A : ℝ) := by
      rw [hZ_sum, show (1 - p) * d = ∑ _e ∈ E_T, (1 - p) from by
        rw [Finset.sum_const, hETcard, nsmul_eq_mul, mul_comm]]
      exact Finset.sum_le_sum fun e he ↦ by
        have hsub := Finset.singleton_subset_iff.mpr he
        simpa [P, μR] using hforest {e} (hsub.trans hETS) (hETforest {e} hsub).1
    dsimp only [Δ, P, μR] at hle hΔZ ⊢; linarith
  refine ⟨hΔ_ge, fun s hs0 hs1 ↦ ?_⟩; have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hpart1 : (∑ A ∈ P, μR A * ((q A : ℝ) - (Z A : ℝ))) * (1 - s) * s ^ (d - 1) ≤
      (∑ A ∈ P, μR A * s ^ X A) - (∑ A ∈ P, μR A * s ^ U A) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun A _ ↦ ?_; have hZqA := hZq A; have hqdA := hqd A
    have hpow := pow_sub_pow_ge hs0 hs1 (Nat.sub_le_sub_left hZqA d) (Nat.sub_le d (Z A))
    rw [show ((U A - X A : ℕ) : ℝ) = (q A : ℝ) - (Z A : ℝ) from by
      dsimp only [U, X]; rw [show d - Z A -
        (d - q A) = q A - Z A by omega, Nat.cast_sub hZqA]] at hpow
    dsimp only [U, X]; rw [← mul_sub, mul_assoc (μR A), mul_assoc (μR A)]
    exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
  have hpart2 : ((∑ A ∈ P, μR A * (Z A : ℝ)) - (1 - p) * d) * (1 - s) * s ^ (d - 1) ≤
      (∑ A ∈ P, μR A * s ^ U A) - (1 - p + p * s) ^ d := by
    rw [tree_subset_expansion S E_T d hETcard μ p s]
    let term : Finset (Sym2 V) → ℝ := fun F ↦ (1 - s) ^ F.card * s ^ (d - F.card) *
      ((∑ A ∈ P.filter (fun A ↦ F ⊆ A), μR A) - (1 - p) ^ F.card)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun e he ↦
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he)) fun F hF _ ↦ by
      rw [Finset.mem_powerset] at hF
      exact mul_nonneg (mul_nonneg (pow_nonneg h1s _) (pow_nonneg hs0 _))
        (sub_nonneg.mpr (hforest F (hF.trans hETS) (hETforest F hF).1))).trans_eq' ?_
    rw [Finset.sum_image (fun e₁ _ e₂ _ h ↦ Finset.singleton_injective h),
      Finset.sum_congr rfl (fun e _ ↦ show term {e} = ((∑ A ∈ P.filter (fun A ↦ ({e} :
        Finset (Sym2 V)) ⊆ A), μR A) - (1 - p)) * (1 - s) * s ^ (d - 1) from by
        dsimp only [term]; simp; ring), ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, hETcard, nsmul_eq_mul, hZ_sum, mul_comm (d : ℝ)]
  rw [show Δ * (1 - s) * s ^ (d - 1) = (∑ A ∈ P, μR A * ((q A : ℝ) - (Z A : ℝ))) *
      (1 - s) * s ^ (d - 1) + ((∑ A ∈ P, μR A * (Z A : ℝ)) - (1 - p) * d) * (1 - s) *
      s ^ (d - 1) from by
    rw [show ∑ A ∈ P, μR A * ((q A : ℝ) - (Z A : ℝ)) = (∑ A ∈ P, μR A * (q A : ℝ)) -
      ∑ A ∈ P, μR A * (Z A : ℝ) from by simp_rw [mul_sub, Finset.sum_sub_distrib]]
    dsimp only [Δ, P, μR]; ring]; linarith
/-- Binomial mixture `E[b_{Bin(d, p)}]` of `walkExpectedRange`. -/
noncomputable def binomialExpectedWalkRange (d : ℕ) (p : ℝ) : ℝ := ∑ k ∈ Finset.range (d + 1),
    (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) * walkExpectedRange k
/-- Unfolding lemma for `binomialExpectedWalkRange`. -/
theorem binomialExpectedWalkRange_def (d : ℕ) (p : ℝ) : binomialExpectedWalkRange d p =
    ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) *
      walkExpectedRange k := rfl
/-- Binomial mixture `E[a_{Bin(d, p)}]` of `parityError`. -/
noncomputable def binomialParityError (d : ℕ) (p : ℝ) : ℝ := ∑ k ∈ Finset.range (d + 1),
    (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) * parityError k
/-- Unfolding lemma for `binomialParityError`. -/
theorem binomialParityError_def (d : ℕ) (p : ℝ) : binomialParityError d p =
    ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) *
      parityError k := rfl
private lemma binomialParityError_nonneg (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialParityError d p := by
  rw [binomialParityError_def]; have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (parityError_nonneg k)
private lemma binomial_weights_sum_one (d : ℕ) (p : ℝ) : ∑ k ∈ Finset.range (d + 1),
      (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) = 1 :=
  ((Finset.sum_congr rfl fun k _ ↦ (by ring : (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) =
    p ^ k * (1 - p) ^ (d - k) * (Nat.choose d k : ℝ))).trans (add_pow p (1 - p) d).symm).trans
    (by simp)
private lemma binomial_pgf_eq (d : ℕ) (p s : ℝ) : ∑ k ∈ Finset.range (d + 1),
      (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) * s ^ k = (1 - p + p * s) ^ d :=
  ((Finset.sum_congr rfl fun k _ ↦ (by rw [mul_pow]; ring : (Nat.choose d k : ℝ) * p ^ k *
    (1 - p) ^ (d - k) * s ^ k = (p * s) ^ k * (1 - p) ^ (d - k) * (Nat.choose d k : ℝ))).trans
    (add_pow (p * s) (1 - p) d).symm).trans (by ring)
private lemma binomial_zero_pow_sum (d : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) * (0 : ℝ) ^ k =
      (1 - p) ^ d := by
  rw [binomial_pgf_eq, mul_zero, add_zero]
private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical induction s using Finset.induction with | empty => simp | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical induction s using Finset.induction with | empty => simp | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]; rw [← ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    exact intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma weighted_one_sub_pow_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (m : ι → ℕ) (x : ℝ) :
    ∑ i ∈ s, w i * (1 - x ^ m i) = 1 - ∑ i ∈ s, w i * x ^ m i := by
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw]
private lemma sum_weighted_walkEnvelope {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (m : ι → ℕ) :
    ∑ i ∈ s, w i * walkEnvelope (m i) = envelopeAlpha * (1 - ∑ i ∈ s, w i * (0 : ℝ) ^ m i) +
        ∫ x in (0 : ℝ)..1, ∑ i ∈ s, w i * ((1 - x ^ m i) * envelopeKernel x) := by
  simp_rw [walkEnvelope_eq_unified, mul_add, Finset.sum_add_distrib]; congr 1
  · have h1 : ∀ i, w i * (envelopeAlpha * (1 - (0 : ℝ) ^ m i)) =
        envelopeAlpha * (w i * (1 - (0 : ℝ) ^ m i)) := fun _ ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, weighted_one_sub_pow_sum s w hw m 0]
  · simp_rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral_finset_sum s (fun i x ↦ w i * ((1 - x ^ m i) * envelopeKernel x))
      0 1 fun i _ ↦ (intervalIntegrable_one_sub_pow_mul_envelopeKernel (m i)).const_mul _).symm
/-- Envelope comparison converting a forest bound into an expected
walk range comparison. -/
theorem comparison_of_forest_bound {V : Type*} [Fintype V] [DecidableEq V]
    (S : SimpleGraph V) [Fintype S.edgeSet] (hS : S.Connected)
    (d : ℕ) (hd_card : Fintype.card V = d + 1) (hd2 : 2 ≤ d)
    (μ : PMF (Finset (Sym2 V))) (hsupp : ∀ A ∈ μ.support, A ⊆ S.edgeFinset)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hforest : ∀ F : Finset (Sym2 V), F ⊆ S.edgeFinset →
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic → (1 - p) ^ F.card ≤
        ∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ F ⊆ A), (μ A).toReal) :
    let q : Finset (Sym2 V) → ℕ := edgeRank V; let X : Finset (Sym2 V) → ℕ := fun A ↦ d - q A
    let Δ : ℝ := (∑ A ∈ S.edgeFinset.powerset, (μ A).toReal * (q A : ℝ)) - (1 - p) * d
    ∑ A ∈ S.edgeFinset.powerset, (μ A).toReal * walkExpectedRange (X A) -
        binomialExpectedWalkRange d p ≤
      binomialParityError d p - Δ * envelopeStep d -
        ∑ A ∈ S.edgeFinset.powerset, (μ A).toReal * parityError (X A) := by
  intro q X Δ
  obtain ⟨_, hpgf⟩ := pgf_of_forest_bound S hS d hd_card (by omega) μ hsupp p hp0 hp1 hforest
  have hsum_mu := pmf_sum_powerset_eq_one S μ hsupp; have hsum_bin := binomial_weights_sum_one d p
  let P := S.edgeFinset.powerset; let μR : Finset (Sym2 V) → ℝ := fun A ↦ (μ A).toReal
  let w : ℕ → ℝ := fun k ↦ (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k)
  have hzero_atom : 0 ≤ (∑ A ∈ P, μR A * (0 : ℝ) ^ X A) - (1 - p) ^ d := by
    have h0 := hpgf 0 le_rfl zero_le_one; dsimp only [X] at h0 ⊢
    simp only [sub_zero, mul_zero, add_zero, zero_pow (by omega : d - 1 ≠ 0)] at h0
    exact h0
  have hint_mu := intervalIntegrable_finset_sum P (fun A s ↦ μR A * ((1 - s ^ X A) *
    envelopeKernel s)) 0 1 fun A _ ↦
      (intervalIntegrable_one_sub_pow_mul_envelopeKernel _).const_mul _
  have hint_bin := intervalIntegrable_finset_sum (Finset.range (d + 1)) (fun k s ↦ w k *
    ((1 - s ^ k) * envelopeKernel s)) 0 1 fun k _ ↦
      (intervalIntegrable_one_sub_pow_mul_envelopeKernel k).const_mul _
  have hpoint_kern : ∀ s : ℝ, (∑ k ∈ Finset.range (d + 1), w k * ((1 - s ^ k) * envelopeKernel s)) -
      (∑ A ∈ P, μR A * ((1 - s ^ X A) * envelopeKernel s)) =
      ((∑ A ∈ P, μR A * s ^ X A) - (1 - p + p * s) ^ d) * envelopeKernel s := fun s ↦ by
    have hw1 := weighted_one_sub_pow_sum (Finset.range (d + 1)) w hsum_bin (fun k : ℕ ↦ k) s
    have hw2 := weighted_one_sub_pow_sum P μR hsum_mu X s
    simp_rw [← mul_assoc, ← Finset.sum_mul]; rw [hw1, hw2]; dsimp only [w]; rw [binomial_pgf_eq]
    ring
  have hint_mono : Δ * envelopeStep d ≤
      ∫ s in (0 : ℝ)..1, ((∑ A ∈ P, μR A * s ^ X A) - (1 - p + p * s) ^ d) * envelopeKernel s := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    rw [envelopeStep_integral_sub k, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((intervalIntegrable_one_sub_pow_mul_envelopeKernel (k + 2)).sub
        (intervalIntegrable_one_sub_pow_mul_envelopeKernel (k + 1))).const_mul Δ)
      ((hint_bin.sub hint_mu).congr fun s _ ↦ hpoint_kern s) fun s hs ↦ ?_
    have hpow : Δ * ((1 - s ^ (k + 2)) * envelopeKernel s - (1 - s ^ (k + 1)) * envelopeKernel s) =
        (Δ * (1 - s) * s ^ (k + 2 - 1)) * envelopeKernel s := by
      rw [show k + 2 - 1 = k + 1 by omega, show s ^ (k + 2) = s ^ (k + 1) * s by rw [pow_succ]]
      ring
    rw [hpow]; exact mul_le_mul_of_nonneg_right (hpgf s hs.1 hs.2) (envelopeKernel_nonneg hs.1)
  have hexp_mu := sum_weighted_walkEnvelope P μR hsum_mu X
  have hexp_bin := (sum_weighted_walkEnvelope (Finset.range (d + 1)) w hsum_bin
    (fun k : ℕ ↦ k)).trans (by rw [binomial_zero_pow_sum d p])
  have hint_eq := (intervalIntegral.integral_sub hint_bin hint_mu).symm.trans
    (intervalIntegral.integral_congr fun s _ ↦ hpoint_kern s)
  have hΔ_env : Δ * envelopeStep d ≤ (∑ k ∈ Finset.range (d + 1), w k * walkEnvelope k) -
      (∑ A ∈ P, μR A * walkEnvelope (X A)) :=
    by have hnonneg_a := mul_nonneg envelopeAlpha_pos.le hzero_atom; linarith
  have hwalk : ∀ m : ℕ, walkEnvelope m = walkExpectedRange m + parityError m :=
    fun m ↦ (sub_add_cancel (walkEnvelope m) (walkExpectedRange m)).symm.trans (add_comm _ _)
  simp_rw [hwalk, mul_add, Finset.sum_add_distrib] at hΔ_env
  rw [binomialExpectedWalkRange_def, binomialParityError_def]; linarith
end GeneratingFunctionComparison
/-! ### Part D: Beta/Gamma Parity-Error Budget Bounds -/
section ParityBudgetBounds
private lemma binomialParityError_eq_integral (d : ℕ) (p : ℝ) : binomialParityError d p =
      (Real.pi)⁻¹ * ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) *
          ((1 - p + p * s) ^ d + (1 - p - p * s) ^ d - 2 * (1 - p) ^ d) := by
  rw [binomialParityError_def]
  let w : ℕ → ℝ := fun k ↦ (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k)
  change ∑ k ∈ Finset.range (d + 1), w k * parityError k = _
  simp_rw [show ∀ k : ℕ, w k * parityError k = (Real.pi)⁻¹ * (w k * ∫ s in (0 : ℝ)..1,
    (Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)) * (s ^ k + (-s) ^ k - 2 * (0 : ℝ) ^ k))
    from fun k ↦ by rw [parityError_eq_unified k]; ring]
  rw [← Finset.mul_sum]; congr 1
  let K : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)
  have hint : ∀ k : ℕ, IntervalIntegrable
      (fun s : ℝ ↦ K s * (s ^ k + (-s) ^ k - 2 * (0 : ℝ) ^ k)) volume 0 1 :=
    fun k ↦ (continuousOn_parity_weight.mul (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
  rw [Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_const_mul _ _).symm,
    ← intervalIntegral_finset_sum (Finset.range (d + 1)) (fun k s ↦
      w k * (K s * (s ^ k + (-s) ^ k - 2 * (0 : ℝ) ^ k))) 0 1 fun k _ ↦ (hint k).const_mul _]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h1 : ∑ k ∈ Finset.range (d + 1), w k * s ^ k = (1 - p + p * s) ^ d := binomial_pgf_eq d p s
  have h2 : ∑ k ∈ Finset.range (d + 1), w k * (-s) ^ k = (1 - p - p * s) ^ d :=
    by dsimp only [w]; simpa [sub_eq_add_neg, mul_neg] using binomial_pgf_eq d p (-s)
  have h3 : ∑ k ∈ Finset.range (d + 1), w k * (0 : ℝ) ^ k = (1 - p) ^ d :=
    binomial_zero_pow_sum d p
  rw [Finset.sum_congr rfl fun k _ ↦ (by ring : w k * (K s * (s ^ k + (-s) ^ k -
      2 * (0 : ℝ) ^ k)) = K s * (w k * s ^ k) + K s * (w k * (-s) ^ k) -
      2 * (K s * (w k * (0 : ℝ) ^ k))), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]; rw [h1, h2, h3]; ring
private lemma integral_tail_le_beta (d : ℕ) (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 / 2 ≤ p)
    (hp2 : p ≤ 2 / 3) :
    (∫ t in (1 - p)..1, (Real.sqrt (1 - t) / (t + 2 * p - 1) ^ ((3 : ℝ) / 2)) * t ^ d) ≤
      (2 * p) ^ (-(3 : ℝ) / 2) * ProbabilityTheory.beta (d - 1 / 2) (3 / 2) := by
  have hp_pos : 0 < p := by linarith
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha_pos : (0 : ℝ) < (d : ℝ) - 1 / 2 := by linarith
  have hbeta_eq : ProbabilityTheory.beta (d - 1 / 2) (3 / 2) =
      ∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) - 3 / 2) * (1 - t) ^ ((1 : ℝ) / 2) :=
    (TauCeti.integral_rpow_mul_one_sub_rpow ha_pos (by norm_num : (0 : ℝ) < 3 / 2)).symm.trans
      (intervalIntegral.integral_congr fun t _ ↦ by ring_nf)
  rw [hbeta_eq, ← intervalIntegral.integral_const_mul]
  let B_f : ℝ → ℝ :=
    fun t ↦ (2 * p) ^ (-(3 : ℝ) / 2) * (t ^ ((d : ℝ) - 3 / 2) * (1 - t) ^ ((1 : ℝ) / 2))
  let T_f : ℝ → ℝ := fun t ↦ (Real.sqrt (1 - t) / (t + 2 * p - 1) ^ ((3 : ℝ) / 2)) * t ^ d
  have hi_beta : IntervalIntegrable B_f volume 0 1 :=
    ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha_pos (by norm_num : (0 : ℝ) < 3 / 2)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul ((2 * p) ^ (-(3 : ℝ) / 2))).congr
      fun t _ ↦ by dsimp only [B_f]; ring_nf
  have hi_sub : IntervalIntegrable T_f volume (1 - p) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : 1 - p ≤ 1)).mpr
      (ContinuousOn.integrableOn_Icc (ContinuousOn.mul (ContinuousOn.div
        (continuousOn_const.sub continuousOn_id).sqrt
        (((continuousOn_id.add continuousOn_const).sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr (by norm_num))
        fun t ht ↦ (Real.rpow_pos_of_pos (by linarith [ht.1]) _).ne') (by fun_prop)))
  have hsub1 : Set.uIcc (1 - p) 1 ⊆ Set.uIcc 0 1 :=
    Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; constructor <;> linarith) (by simp)
  have hsub0 : Set.uIcc 0 (1 - p) ⊆ Set.uIcc 0 1 :=
    Set.uIcc_subset_uIcc (by simp) (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
  have hle1 : (∫ t in (1 - p)..1, T_f t) ≤ ∫ t in (1 - p)..1, B_f t := by
    refine intervalIntegral.integral_mono_on (by linarith : 1 - p ≤ 1) hi_sub
      (hi_beta.mono_set hsub1) fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hprod_nn := mul_nonneg h1t (by linarith : 0 ≤ 2 * p - 1)
    have hlin : 2 * p * t ≤ t + 2 * p - 1 := by linarith
    have hpow_ge : (2 * p) ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2) ≤
        (t + 2 * p - 1) ^ ((3 : ℝ) / 2) :=
      (Real.mul_rpow (by positivity) ht_pos.le).symm.trans_le
        (Real.rpow_le_rpow (by positivity) hlin (by norm_num))
    have htd : t ^ d = t ^ ((d : ℝ) - 3 / 2) * t ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast t d, ← Real.rpow_add ht_pos]; congr 1; ring
    dsimp only [T_f, B_f]; rw [Real.sqrt_eq_rpow, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), htd]
    refine ((by gcongr : (1 - t) ^ ((1 : ℝ) / 2) / (t + 2 * p - 1) ^ ((3 : ℝ) / 2) *
        (t ^ ((d : ℝ) - 3 / 2) * t ^ ((3 : ℝ) / 2)) ≤ (1 - t) ^ ((1 : ℝ) / 2) /
        ((2 * p) ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2)) *
        (t ^ ((d : ℝ) - 3 / 2) * t ^ ((3 : ℝ) / 2)))).trans_eq ?_
    have ht32 : t ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    field_simp
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hi_beta.mono_set hsub0) (hi_beta.mono_set hsub1)
  have hleft_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 - p), B_f t :=
    intervalIntegral.integral_nonneg (by linarith : 0 ≤ 1 - p) fun t ht ↦ mul_nonneg
      (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _))
  dsimp only [T_f, B_f] at hle1 hadj hleft_nonneg; linarith
private lemma binomialParityError_lt_beta (d : ℕ) (hd : 2 ≤ d) {p : ℝ}
    (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 2 / 3) : binomialParityError d p <
      ProbabilityTheory.beta (d - 1 / 2) (3 / 2) / (Real.pi * (2 * p) ^ ((3 : ℝ) / 2)) := by
  rw [binomialParityError_eq_integral d p]; have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  let K : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s) / (1 + s) ^ ((3 : ℝ) / 2)
  let P_f : ℝ → ℝ := fun s ↦ (1 - p + p * s) ^ d; have hK := continuousOn_parity_weight
  have hP : ContinuousOn P_f (Set.Icc 0 1) := by dsimp only [P_f]; fun_prop
  have hdrop : ∫ s in (0 : ℝ)..1, K s * (P_f s + (1 - p - p * s) ^ d - 2 * (1 - p) ^ d) <
      ∫ s in (0 : ℝ)..1, K s * P_f s := by
    have hpow_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - p - p * s) ^ d ≤ (1 - p) ^ d := fun s hs ↦
      (le_abs_self ((1 - p - p * s) ^ d)).trans ((abs_pow (1 - p - p * s) d).symm ▸
        pow_le_pow_left₀ (abs_nonneg (1 - p - p * s)) (abs_le.mpr
          ⟨by linarith [mul_le_of_le_one_right hp_pos.le hs.2],
           by linarith [mul_nonneg hp_pos.le hs.1]⟩) d)
    have hBcont : ContinuousOn (fun s : ℝ ↦ P_f s + (1 - p - p * s) ^ d - 2 * (1 - p) ^ d)
        (Set.Icc 0 1) := (hP.add (by fun_prop)).sub continuousOn_const
    rw [← sub_pos, ← intervalIntegral.integral_sub
      ((hK.mul hP).intervalIntegrable_of_Icc zero_le_one :
        IntervalIntegrable (fun s ↦ K s * P_f s) volume 0 1)
      ((hK.mul hBcont).intervalIntegrable_of_Icc zero_le_one :
        IntervalIntegrable (fun s ↦ K s * (P_f s + (1 - p - p * s) ^ d - 2 * (1 - p) ^ d))
          volume 0 1)]
    refine intervalIntegral.integral_pos zero_lt_one ((hK.mul hP).sub (hK.mul hBcont))
      (fun s (hs : s ∈ Set.Ioc (0 : ℝ) 1) ↦ ?_) ⟨1 / 2, by norm_num, ?_⟩
    · have h1s : 0 ≤ 1 + s := by linarith [hs.1]
      exact (by ring : K s * P_f s - K s * (P_f s + (1 - p - p * s) ^ d - 2 * (1 - p) ^ d) = K s *
        (2 * (1 - p) ^ d - (1 - p - p * s) ^ d)) ▸ mul_nonneg (by positivity)
        (by linarith [hpow_le s ⟨hs.1.le, hs.2⟩, pow_nonneg h1p_pos.le d])
    · have hpos_pow := pow_pos h1p_pos d
      have hden := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 + (1 / 2 : ℝ)) ((3 : ℝ) / 2)
      have hdiff_pos : 0 < 2 * (1 - p) ^ d - (1 - p - p * (1 / 2)) ^ d := by
        linarith [hpow_le (1 / 2) (by norm_num), hpos_pow]
      exact (by ring : K (1 / 2) * P_f (1 / 2) - K (1 / 2) * (P_f (1 / 2) + (1 - p -
        p * (1 / 2)) ^ d - 2 * (1 - p) ^ d) = K (1 / 2) * (2 * (1 - p) ^ d -
        (1 - p - p * (1 / 2)) ^ d)) ▸ mul_pos (by positivity) hdiff_pos
  have hsub_t : ∫ s in (0 : ℝ)..1, K s * P_f s =
      ∫ t in (1 - p)..1, (Real.sqrt (1 - t) / (t + 2 * p - 1) ^ ((3 : ℝ) / 2)) * t ^ d := by
    let g : ℝ → ℝ := fun t ↦ (Real.sqrt ((1 - t) / p) / ((t + 2 * p - 1) / p) ^
      ((3 : ℝ) / 2)) * t ^ d
    have hcomp := intervalIntegral.integral_comp_mul_add g hp_pos.ne' (1 - p) (a := 0) (b := 1)
    simp only [mul_zero, zero_add, mul_one, add_sub_cancel] at hcomp
    rw [intervalIntegral.integral_congr (fun s _ ↦ show K s * P_f s = g (p * s + (1 - p)) from by
      dsimp only [g, K, P_f]; rw [show 1 - (p * s + (1 - p)) = p * (1 - s) by ring,
        show p * s + (1 - p) + 2 * p - 1 = p * (1 + s) by ring,
        mul_div_cancel_left₀ _ hp_pos.ne', mul_div_cancel_left₀ _ hp_pos.ne']; ring),
      hcomp, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by linarith : 1 - p ≤ 1)] at ht
    have hden_pos : 0 < t + 2 * p - 1 := by linarith [ht.1]
    dsimp only [g]; rw [Real.sqrt_div (sub_nonneg.mpr ht.2), Real.div_rpow hden_pos.le hp_pos.le,
      rpow_three_halves_eq_mul_sqrt hp_pos.le]
    have hp_ne := hp_pos.ne'; have hsp_ne := (Real.sqrt_pos.mpr hp_pos).ne'
    have hden_ne := (Real.rpow_pos_of_pos hden_pos ((3 : ℝ) / 2)).ne'
    have hsp := Real.mul_self_sqrt hp_pos.le; field_simp
  refine (mul_lt_mul_of_pos_left (hdrop.trans_le (hsub_t ▸ integral_tail_le_beta d hd hp1 hp2))
    (inv_pos.mpr Real.pi_pos)).trans_eq ?_
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]; ring
/-- General Gamma/Beta parity-error budget bound for
`1 / 2 ≤ p ≤ 2 / 3` and `d ≥ 2`. -/
theorem binomialParityError_div_envelopeStep_lt {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 / 2 ≤ p)
    (hp2 : p ≤ 2 / 3) : binomialParityError d p / envelopeStep d < (1 / (8 * p ^ ((3 : ℝ) / 2))) *
        (Real.Gamma (d - 1 / 2) * Real.Gamma (d + 3 / 2) / Real.Gamma (d + 1) ^ 2) := by
  have hp_pos : 0 < p := by linarith
  have hnum := binomialParityError_lt_beta d hd hp1 hp2; have hden := envelopeStep_ge_beta d hd
  have hbeta1 : ProbabilityTheory.beta (d - 1 / 2) (3 / 2) =
      (1 / 2) * (Real.Gamma (d - 1 / 2) * Real.sqrt Real.pi / Real.Gamma (d + 1)) := by
    rw [ProbabilityTheory.beta, show (d : ℝ) - 1 / 2 + 3 / 2 = d + 1 by ring,
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hbeta2 : ProbabilityTheory.beta (d + 1) (1 / 2) =
      Real.Gamma (d + 1) * Real.sqrt Real.pi / Real.Gamma (d + 3 / 2) :=
    (show (d : ℝ) + 1 + 1 / 2 = d + 3 / 2 by ring) ▸
      (by rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq])
  have hden_pos : 0 < (√2 / Real.pi) * ProbabilityTheory.beta (d + 1) (1 / 2) := by
    rw [hbeta2]; have hg1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d + 1)
    have hg2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d + 3 / 2)
    have hpi := Real.pi_pos; positivity
  refine ((div_le_div_of_nonneg_left (binomialParityError_nonneg d p hp_pos.le (by linarith))
    hden_pos hden).trans_lt (div_lt_div_of_pos_right hnum hden_pos)).trans_eq ?_
  rw [hbeta1, hbeta2, Real.mul_rpow (by norm_num) hp_pos.le,
    rpow_three_halves_eq_mul_sqrt (by norm_num)]
  have hpi_ne := Real.pi_pos.ne'; have hsqrt_pi_ne := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt2_ne : √2 ≠ 0 := by norm_num
  have hp_pow_ne := (Real.rpow_pos_of_pos hp_pos ((3 : ℝ) / 2)).ne'
  have hg1_ne := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d + 1)).ne'
  have hg2_ne := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d + 3 / 2)).ne'
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
private noncomputable def gammaRatio (d : ℕ) : ℝ :=
  d * (Real.Gamma (d - 1 / 2) * Real.Gamma (d + 3 / 2) / Real.Gamma (d + 1) ^ 2)
private lemma gammaRatio_succ_eq {d : ℕ} (hd : 1 ≤ d) : gammaRatio (d + 1) =
      (((d :
        ℝ) + 1) * ((d :
          ℝ) - 1 / 2) * ((d : ℝ) + 3 / 2) / ((d : ℝ) + 1) ^ 2) * (gammaRatio d / d) := by
  dsimp only [gammaRatio]; push_cast; have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm : (0 : ℝ) < (d : ℝ) - 1 / 2 := by linarith
  have hG1 : Real.Gamma ((d : ℝ) + 1 - 1 / 2) = ((d : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) - 1 / 2) :=
    (show (d : ℝ) + 1 - 1 / 2 = ((d : ℝ) - 1 / 2) + 1 by ring) ▸ Real.Gamma_add_one hdm.ne'
  have hG2 : Real.Gamma ((d : ℝ) + 1 + 3 / 2) = ((d : ℝ) + 3 / 2) * Real.Gamma ((d : ℝ) + 3 / 2) :=
    (show (d : ℝ) + 1 + 3 / 2 = ((d : ℝ) + 3 / 2) + 1 by ring) ▸ Real.Gamma_add_one (by positivity)
  have hG3 : Real.Gamma ((d : ℝ) + 1 + 1) = ((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1) :=
    Real.Gamma_add_one (by positivity)
  rw [hG1, hG2, hG3]; have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hg1 := (Real.Gamma_pos_of_pos hdm).ne'
  have hg2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d + 3 / 2)).ne'
  have hg3 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < d + 1)).ne'; field_simp
private lemma gammaRatio_antitone_add (a k : ℕ) (ha : 1 ≤ a) :
    gammaRatio (k + a) ≤ gammaRatio a := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + a = (j + a) + 1 by ring, gammaRatio_succ_eq (by omega)]
    have hja : 1 ≤ j + a := by omega
    have hja_real : (1 : ℝ) ≤ (j + a : ℕ) := by exact_mod_cast hja
    have hja_pos : (0 : ℝ) < (j + a : ℕ) := by positivity
    have hnonneg : 0 ≤ gammaRatio (j + a) / (j + a : ℕ) := by
      dsimp only [gammaRatio]
      have h1 := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < (j + a : ℕ) - 1 / 2)).le
      have h2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (j + a : ℕ) + 3 / 2)).le
      positivity
    have hrat : (((j + a : ℕ) : ℝ) + 1) * (((j + a : ℕ) : ℝ) - 1 / 2) *
        (((j + a : ℕ) : ℝ) + 3 / 2) / (((j + a : ℕ) : ℝ) + 1) ^ 2 ≤ (j + a : ℕ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact ((mul_le_mul_of_nonneg_right hrat hnonneg).trans_eq
      (mul_div_cancel₀ _ hja_pos.ne')).trans ih
private lemma gammaRatio_three : gammaRatio 3 = (105 / 256) * Real.pi := by
  dsimp only [gammaRatio]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hG52 : Real.Gamma ((3 : ℝ) - 1 / 2) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) - 1 / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]
    ring
  have hG92 : Real.Gamma ((3 : ℝ) + 3 / 2) = (105 / 16) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) + 3 / 2 = (7 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 2 : ℝ) = (5 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]; ring
  have hG4 : Real.Gamma ((3 : ℝ) + 1) = 6 := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) = (2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one]; norm_num
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hG52, hG92, hG4]
  exact ((by ring : 3 * ((3 / 4 * Real.sqrt Real.pi) * (105 / 16 * Real.sqrt Real.pi) / 6 ^ 2) =
    (105 / 256) * Real.sqrt Real.pi ^ 2)).trans (by rw [Real.sq_sqrt Real.pi_pos.le])
private lemma gammaRatio_four : gammaRatio 4 = (1575 / 4096) * Real.pi := by
  rw [show 4 = 3 + 1 by rfl, gammaRatio_succ_eq (by omega), gammaRatio_three]; norm_num; ring
private lemma parityError_two : parityError 2 = 8 / Real.pi - 5 / 2 := by
  rw [parityError_def, walkEnvelope_two, walkExpectedRange_two]; ring
private lemma binomialParityError_budget_of_le {a k : ℕ} (ha : 1 ≤ a) (ha2 : 2 ≤ k + a) {p c q : ℝ}
    (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 2 / 3) (hc : 1 / (8 * p ^ ((3 : ℝ) / 2)) ≤ c)
    (hq :
      c * gammaRatio a < q) :
        binomialParityError (k + a) p < q * envelopeStep (k + a) / (k + a : ℕ) := by
  have hd_pos : (0 : ℝ) < (k + a : ℕ) := by positivity
  have hstep_pos := envelopeStep_pos ha2
  have hka_real : (2 : ℝ) ≤ (k + a : ℕ) := by exact_mod_cast ha2
  have hc_nonneg : 0 ≤ c := (by positivity : 0 ≤ 1 / (8 * p ^ ((3 : ℝ) / 2))).trans hc
  have hgr_nonneg : 0 ≤ gammaRatio (k + a) := by
    dsimp only [gammaRatio]
    have h1 := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < (k + a : ℕ) - 1 / 2)).le
    have h2 := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k + a : ℕ) + 3 / 2)).le
    positivity
  have h1' : ((k + a : ℕ) : ℝ) * (binomialParityError (k + a) p / envelopeStep (k + a)) <
      c * gammaRatio (k + a) := ((mul_lt_mul_of_pos_left
    (binomialParityError_div_envelopeStep_lt ha2 hp1 hp2) hd_pos).trans_eq
    (by dsimp only [gammaRatio]; ring)).trans_le (mul_le_mul_of_nonneg_right hc hgr_nonneg)
  have hprod_lt : ((k + a : ℕ) : ℝ) * (binomialParityError (k + a) p / envelopeStep (k + a)) < q :=
    lt_trans h1'
      ((mul_le_mul_of_nonneg_left (gammaRatio_antitone_add a k ha) hc_nonneg).trans_lt hq)
  rw [lt_div_iff₀ hd_pos]; exact (mul_lt_mul_of_pos_right hprod_lt hstep_pos).trans_eq'
    (by have hs_ne := hstep_pos.ne'; field_simp)
/-- Parity-error budget bound at `p = 1 / 2` for `d ≥ 2`. -/
theorem binomialParityError_half_lt {d : ℕ} (hd : 2 ≤ d) :
    binomialParityError d (1 / 2) < envelopeStep d / (2 * d) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [binomialParityError_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [parityError_odd (by decide : Odd 1), parityError_two, envelopeStep_two]; norm_num
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
    have hc : 1 / (8 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ≤ √2 / 4 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        rpow_three_halves_eq_mul_sqrt (by norm_num)]
      have h2 : √2 ≠ 0 := by norm_num
      exact le_of_eq (by field_simp; ring)
    have hq : (√2 / 4) * gammaRatio 3 < 1 / 2 := by
      rw [gammaRatio_three]
      have hsqrt2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_lt_d2
        (by norm_num : (0 : ℝ) < 105 / 256)) (by positivity : (0 : ℝ) < √2 / 4)
      have h2 := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hsqrt2
        (by norm_num : (0 : ℝ) < 4)) (by norm_num : (0 : ℝ) < (105 / 256) * 3.15); linarith
    refine (binomialParityError_budget_of_le (a := 3) (k := k) (by omega) (by omega)
      le_rfl (by norm_num) hc hq).trans_eq (by field_simp)
/-- Parity-error budget bound at `p = 2 / 3` for `d ≥ 2`. -/
theorem binomialParityError_two_thirds_lt {d : ℕ} (hd : 2 ≤ d) :
    binomialParityError d (2 / 3) < 2 * envelopeStep d / (7 * d) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [binomialParityError_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [parityError_odd (by decide : Odd 1), parityError_two, envelopeStep_two]
    have hpi_inv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3.14) Real.pi_gt_d2
    norm_num; simp only [div_eq_mul_inv]; linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd3) with rfl | hd4
    · rw [binomialParityError_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [parityError_odd (by decide : Odd 1), parityError_two,
        parityError_odd (by decide : Odd 3), envelopeStep_three]
      have hpi_inv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3.14) Real.pi_gt_d2
      norm_num; simp only [div_eq_mul_inv]; linarith
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
      have hc : 1 / (8 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2)) ≤ (3 * √6) / 32 := by
        rw [Real.div_rpow (by norm_num) (by norm_num), rpow_three_halves_eq_mul_sqrt (by norm_num),
          rpow_three_halves_eq_mul_sqrt (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
          Real.sqrt_mul (by norm_num)]
        have h2ne : √2 ≠ 0 := by norm_num
        have h3ne : √3 ≠ 0 := by norm_num
        exact le_of_eq (by field_simp; rw [Real.sq_sqrt (by norm_num)]; ring)
      have hq : ((3 * √6) / 32) * gammaRatio 4 < 2 / 7 := by
        rw [gammaRatio_four]
        have hsqrt6 : √6 < 2.45 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_lt_d2
          (by norm_num : (0 : ℝ) < 1575 / 4096)) (by positivity : (0 : ℝ) < (3 * √6) / 32)
        have h2 := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left hsqrt6 (by norm_num : (0 : ℝ) < 3)) (by norm_num : (0 : ℝ) < 32))
          (by norm_num : (0 : ℝ) < (1575 / 4096) * 3.15); linarith
      refine (binomialParityError_budget_of_le (a := 4) (k := k) (by omega) (by omega)
        (by norm_num) le_rfl hc hq).trans_eq (by field_simp)
end ParityBudgetBounds
end Papers.arxiv_2609_19728
end
