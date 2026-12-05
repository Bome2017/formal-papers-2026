module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.Model

import PaperLib.InformationTheory.Coding.ReedSolomon
import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Generalized Random Access Problem for Linear Codes: General Bounds

Formalizes under standard Lean axioms the minimal recovering sets, coupon-collector identities,
pointwise recovery bounds, universal rate-sensitive and combinatorial lower bounds, extremal
bounds, and disjoint minimal recovering set inclusion-exclusion formula from Section 4 of Gruica,
Petrillo, and Zullo, "The Generalized Random Access Problem for Linear Codes"
(`arXiv:2608.20152v1`).

## Main declarations

- **Minimal recovering sets and coupon-collector identities** (Section 4):
  `minimalRecoveringSets`, `minRecoveringSize`, `maxMinRecoveringSize`, `collectionTimeENat`,
  `distinctColTimeENat`, `expected_collectionTimeENat`, `expected_distinctColTimeENat`.
- **General pointwise, universal, extremal, and disjoint-set bounds** (Section 4):
  `pointwise_bounds_minRecoveringSize`, `pointwise_bounds_of_card_eq`,
  `maxExpectedRecoveryTime_le_harmonic_maxMinRecoveringSize`, `IsSystematic.minRecoveringSize_eq`,
  `IsSystematic.maxExpectedRecoveryTime_le`, `universalLowerBound`, `universal_lower_bounds`,
  `universalLowerBound_one_eq_sum_div`, `universalLowerBound_one_eq_sub`,
  `singleton_combinatorial_lower_bound`, `universalLowerBound_self`,
  `maxExpectedRecoveryTime_self_eq_avgExpectedRecoveryTime`, `extremal_general_bounds`,
  `expectedRecoveryTime_of_minimalRecoveringSets_pairwise_disjoint`,
  `expectedRecoveryTime_of_minimalRecoveringSets_unique`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 4: `\label{def:minimal-recovering-sets}`
    (`minimalRecoveringSets`, `minRecoveringSize`, `maxMinRecoveringSize`,
    `card_le_minRecoveringSize`, `minRecoveringSize_le`), `\label{prop:pointwise-bounds}`
    (`pointwise_bounds_minRecoveringSize`, `pointwise_bounds_of_card_eq`,
    `maxExpectedRecoveryTime_le_harmonic_maxMinRecoveringSize`,
    `IsSystematic.minRecoveringSize_eq`, `IsSystematic.maxExpectedRecoveryTime_le`),
    `\label{thm:universal-lower-bounds}` (`universalLowerBound`, `universal_lower_bounds`),
    `\label{rem:bounds-extremes}` (`universalLowerBound_one_eq_sum_div`,
    `universalLowerBound_one_eq_sub`, `singleton_combinatorial_lower_bound`,
    `universalLowerBound_self`, `maxExpectedRecoveryTime_self_eq_avgExpectedRecoveryTime`),
    `\label{cor:extremal-general-bounds}` (`extremal_general_bounds`), and
    `\label{prop:disjoint-recovering-sets}`
    (`expectedRecoveryTime_of_minimalRecoveringSets_pairwise_disjoint`,
    `expectedRecoveryTime_of_minimalRecoveringSets_unique`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Section 4: Minimal Recovering Sets and Coupon-Collector Identities -/

section MinimalRecoveringSets
variable {F : Type*} [Field F] {k n : ℕ}

/-- The family `𝒟_I(G)` of minimal `I`-recovering column subsets of `G`. -/
noncomputable def minimalRecoveringSets (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) : Finset (Finset (Fin n)) :=
  let _ := Classical.decPred fun A : Finset (Fin n) ↦
    IsRecoveringSet G I A ∧ ∀ B ⊂ A, ¬ IsRecoveringSet G I B
  (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦
    IsRecoveringSet G I A ∧ ∀ B ⊂ A, ¬ IsRecoveringSet G I B

/-- Definitional unfolding of `minimalRecoveringSets`. -/
theorem minimalRecoveringSets_def (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    [DecidablePred fun A : Finset (Fin n) ↦
      IsRecoveringSet G I A ∧ ∀ B ⊂ A, ¬ IsRecoveringSet G I B] :
    minimalRecoveringSets G I = (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦
      IsRecoveringSet G I A ∧ ∀ B ⊂ A, ¬ IsRecoveringSet G I B := by
  dsimp [minimalRecoveringSets]; rw [@Finset.filter_congr_decidable _ _ _ (Classical.decPred _) _]

/-- Membership in `minimalRecoveringSets G I`. -/
@[simp, grind =]
theorem mem_minimalRecoveringSets (G : Matrix (Fin k) (Fin n) F)
    (I : Finset (Fin k)) (A : Finset (Fin n)) :
    A ∈ minimalRecoveringSets G I ↔ IsRecoveringSet G I A ∧ ∀ B ⊂ A, ¬ IsRecoveringSet G I B := by
  classical
  simp [minimalRecoveringSets_def]

/-- Every `I`-recovering subset contains a minimal `I`-recovering subset. -/
theorem exists_subset_mem_minimalRecoveringSets (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} {S : Finset (Fin n)} (hS : IsRecoveringSet G I S) :
    ∃ A ∈ minimalRecoveringSets G I, A ⊆ S := by
  classical
  let P : Finset (Finset (Fin n)) := S.powerset.filter fun B ↦ IsRecoveringSet G I B
  obtain ⟨A, hAP, hmin⟩ := Finset.exists_min_image P Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hS⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hAP
  refine ⟨A, (mem_minimalRecoveringSets G I A).mpr ⟨hAP.2, fun B hBA hB ↦ ?_⟩, hAP.1⟩
  exact (Finset.card_lt_card hBA).not_ge
    (hmin B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hBA.subset.trans hAP.1), hB⟩))

/-- The minimum size `ρ_I(G)` of an `I`-recovering subset of columns of `G`. -/
noncomputable def minRecoveringSize (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) : ℕ :=
  sInf ((Finset.card : Finset (Fin n) → ℕ) '' minimalRecoveringSets G I)

/-- Definitional unfolding of `minRecoveringSize`. -/
theorem minRecoveringSize_def (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) :
    minRecoveringSize G I =
      sInf ((Finset.card : Finset (Fin n) → ℕ) '' minimalRecoveringSets G I) := rfl

/-- Any `I`-recovering subset `S` satisfies `minRecoveringSize G I ≤ S.card`. -/
theorem minRecoveringSize_le_of_isRecoveringSet (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} {S : Finset (Fin n)} (hS : IsRecoveringSet G I S) :
    minRecoveringSize G I ≤ S.card := by
  obtain ⟨A, hA, hAS⟩ := exists_subset_mem_minimalRecoveringSets G hS
  exact (Nat.sInf_le (Set.mem_image_of_mem _ hA)).trans (Finset.card_le_card hAS)

/-- When `G` has full row rank `k`, `minRecoveringSize G I` is attained by some
`A ∈ minimalRecoveringSets G I`. -/
theorem exists_mem_minimalRecoveringSets_card_eq (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (I : Finset (Fin k)) :
    ∃ A ∈ minimalRecoveringSets G I, A.card = minRecoveringSize G I := by
  obtain ⟨A₀, hA₀, _⟩ :=
    exists_subset_mem_minimalRecoveringSets G (isRecoveringSet_univ_of_rank_eq G hG I)
  exact Nat.sInf_mem ⟨A₀.card, Set.mem_image_of_mem _ hA₀⟩

/-- The maximum `ρ_max^{(m)}(G)` of `minRecoveringSize G I` over `m`-subsets `I` of `[k]`. -/
noncomputable def maxMinRecoveringSize (G : Matrix (Fin k) (Fin n) F) (m : ℕ) : ℕ :=
  sSup ((fun I ↦ minRecoveringSize G I) ''
    (Finset.powersetCard m (Finset.univ : Finset (Fin k)) : Set (Finset (Fin k))))

/-- Definitional unfolding of `maxMinRecoveringSize`. -/
theorem maxMinRecoveringSize_def (G : Matrix (Fin k) (Fin n) F) (m : ℕ) :
    maxMinRecoveringSize G m = sSup ((fun I ↦ minRecoveringSize G I) ''
      (Finset.powersetCard m (Finset.univ : Finset (Fin k)) : Set (Finset (Fin k)))) := rfl

/-- For `I.card = m`, `minRecoveringSize G I ≤ maxMinRecoveringSize G m`. -/
theorem minRecoveringSize_le_maxMinRecoveringSize (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} {m : ℕ} (hI : I.card = m) :
    minRecoveringSize G I ≤ maxMinRecoveringSize G m :=
  le_csSup ((Finset.finite_toSet _).image _).bddAbove
    (Set.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩))

/-- Upper bound criterion for `maxMinRecoveringSize G m` when `m ≤ k`. -/
theorem maxMinRecoveringSize_le (G : Matrix (Fin k) (Fin n) F) {m : ℕ} (hm : m ≤ k) {c : ℕ}
    (hc : ∀ I : Finset (Fin k), I.card = m → minRecoveringSize G I ≤ c) :
    maxMinRecoveringSize G m ≤ c := by
  rw [maxMinRecoveringSize_def]
  obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp (by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos hm :
    0 < ((Finset.univ : Finset (Fin k)).powersetCard m).card)
  exact csSup_le ⟨minRecoveringSize G I₀, Set.mem_image_of_mem _ hI₀⟩
    (Set.forall_mem_image.mpr fun I hI ↦ hc I (Finset.mem_powersetCard.mp hI).2)

/-- Every `I`-recovering column subset has cardinality at least `I.card`. -/
theorem card_le_of_isRecoveringSet (G : Matrix (Fin k) (Fin n) F)
    {I : Finset (Fin k)} {S : Finset (Fin n)} (hS : IsRecoveringSet G I S) :
    I.card ≤ S.card := by
  classical
  rw [isRecoveringSet_iff] at hS
  let p : Submodule F (Fin k → F) := Submodule.span F (G.col '' (S : Set (Fin n)))
  have _ : Module.Finite F p := Module.Finite.span_of_finite F (S.finite_toSet.image G.col)
  have hli : LinearIndependent F (fun i : I ↦ (⟨Pi.single i.1 (1 : F), hS i.1 i.2⟩ : p)) :=
    LinearIndependent.of_comp p.subtype
      ((Pi.linearIndependent_single_one (Fin k) F).comp Subtype.val Subtype.val_injective)
  have hrng : Set.range (fun x : S ↦ G.col x.1) = G.col '' (S : Set (Fin n)) := by ext v; simp
  have hp_eq : p = Submodule.span F (Set.range fun x : S ↦ G.col x.1) := by dsimp [p]; rw [hrng]
  exact ((Fintype.card_coe I).symm.trans_le hli.fintype_card_le_finrank).trans
    (hp_eq ▸ (finrank_range_le_card (fun x : S ↦ G.col x.1)).trans_eq (Fintype.card_coe S))

/-- For full-rank `G`, `I.card ≤ minRecoveringSize G I`. -/
theorem card_le_minRecoveringSize (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (I : Finset (Fin k)) : I.card ≤ minRecoveringSize G I := by
  obtain ⟨A, hA, hcard⟩ := exists_mem_minimalRecoveringSets_card_eq G hG I
  exact hcard ▸ card_le_of_isRecoveringSet G ((mem_minimalRecoveringSets G I A).mp hA).1

/-- For full-rank `G`, `minRecoveringSize G I ≤ k`. -/
theorem minRecoveringSize_le (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (I : Finset (Fin k)) : minRecoveringSize G I ≤ k := by
  obtain ⟨S, hS, hle⟩ := exists_isRecoveringSet_card_le_rank G I hG
  exact (minRecoveringSize_le_of_isRecoveringSet G hS).trans (hle.trans_eq hG)

/-- For full-rank `G` and `m ≤ k`, `maxMinRecoveringSize G m ≤ k`. -/
theorem maxMinRecoveringSize_le_height (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) {m : ℕ} (hm : m ≤ k) : maxMinRecoveringSize G m ≤ k :=
  maxMinRecoveringSize_le G hm fun I _ ↦ minRecoveringSize_le G hG I

end MinimalRecoveringSets

section CouponCollectorIdentities

private lemma harmonic_sub_harmonic_eq_sum_range (j n : ℕ) (hjn : j ≤ n) :
    (harmonic n : ℝ) - (harmonic (n - j) : ℝ) = ∑ a ∈ Finset.range j, ((n - a : ℕ) : ℝ)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsucc : (harmonic (n - j) : ℝ) = (harmonic (n - (j + 1)) : ℝ) + ((n - j : ℕ) : ℝ)⁻¹ := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, harmonic_succ,
        Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [Finset.sum_range_succ, ← ih (by omega), hsucc]; ring

private lemma harmonic_mono_real {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) :=
  Rat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    fun _ _ _ ↦ by positivity)

private lemma choose_div_choose_pred_eq {n s : ℕ} (hs : s < n) :
    (n.choose s : ℝ) / ((n - 1).choose s : ℝ) = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
  have hid := Nat.choose_mul_succ_eq (n - 1) s; rw [show n - 1 + 1 = n by omega] at hid
  have hidR : ((n - 1).choose s : ℝ) * (n : ℝ) = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
    exact_mod_cast hid
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (Nat.cast_ne_zero.mpr (by omega)), ← hidR, mul_comm]

private lemma sum_Ico_choose_div_choose_pred_eq {k n : ℕ} (hk : k ≤ n) :
    ∑ s ∈ Finset.Ico k n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic (n - k) : ℝ) := by
  rw [Finset.sum_congr rfl fun s hs ↦ choose_div_choose_pred_eq (Finset.mem_Ico.mp hs).2]
  have hbij : ∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n - s : ℕ) : ℝ) =
      ∑ t ∈ Finset.range (n - k), (n : ℝ) * ((t + 1 : ℕ) : ℝ)⁻¹ :=
    Finset.sum_bij (fun s _ ↦ n - 1 - s)
      (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
      (fun _ hs₁ _ hs₂ h ↦ by have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
      (fun t ht ↦ ⟨n - 1 - t, Finset.mem_Ico.mpr
        ⟨by have := Finset.mem_range.mp ht; omega, by have := Finset.mem_range.mp ht; omega⟩,
        by have := Finset.mem_range.mp ht; omega⟩)
      (fun s hs ↦ by
        have := Finset.mem_Ico.mp hs; rw [show n - s = n - 1 - s + 1 by omega, div_eq_mul_inv])
  rw [hbij, ← Finset.mul_sum, harmonic, Rat.cast_sum]
  exact congrArg ((n : ℝ) * ·) (Finset.sum_congr rfl fun t _ ↦ by simp)

private lemma card_powersetCard_filter_subset {n : ℕ} (U : Finset (Fin n)) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦ U ⊆ S] :
    (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S ↦ U ⊆ S)).card =
      if U.card ≤ s then (n - U.card).choose (s - U.card) else 0 := by
  split_ifs with hUs
  · rw [← show ((Finset.univ \ U).powersetCard (s - U.card)).card =
        (n - U.card).choose (s - U.card) by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_bij (fun S _ ↦ S \ U)
      (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S)
        Subset.rfl, by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]⟩)
      (fun _ hS₁ _ hS₂ h ↦ by rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
        h, Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2])
      (fun T hT ↦ ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_union_of_disjoint (Disjoint.mono_left
          (Finset.mem_powersetCard.mp hT).1 disjoint_sdiff_self_left),
          (Finset.mem_powersetCard.mp hT).2, Nat.sub_add_cancel hUs]⟩, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right
          (Disjoint.mono_left (Finset.mem_powersetCard.mp hT).1 disjoint_sdiff_self_left)⟩)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun S hS hUS ↦ hUs ((Finset.card_le_card hUS).trans_eq (Finset.mem_powersetCard.mp hS).2)

private lemma sum_Ico_alphaCount_eq_of_eq_ite {F : Type*} [Field F] {k n a : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) (ha1 : 1 ≤ a) (han : a ≤ n)
    (f : ℕ → ℕ) (hf : ∀ s, alphaCount M I s = if a ≤ s then f s else 0) :
    ∑ s ∈ Finset.Ico 1 n, (alphaCount M I s : ℝ) / ((n - 1).choose s : ℝ) =
      ∑ s ∈ Finset.Ico a n, (f s : ℝ) / ((n - 1).choose s : ℝ) := by
  rw [← Finset.sum_Ico_consecutive _ ha1 han, Finset.sum_eq_zero (fun s hs ↦ by
      have hsa : ¬ (a ≤ s) := by have := Finset.mem_Ico.mp hs; omega
      rw [hf s, ite_eq_right_iff.mpr (fun h ↦ (hsa h).elim), Nat.cast_zero, zero_div]), zero_add]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [hf s, ite_eq_left (Finset.mem_Ico.mp hs).1]

/-- The number of random column queries needed to collect every index in `A`. -/
noncomputable def collectionTimeENat {n : ℕ} (A : Finset (Fin n)) (ω : ℕ → Fin n) : ℕ∞ :=
  if A = ∅ then 0 else ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : A ⊆ observedSet ω r), (r : ℕ∞)

/-- Definitional unfolding of `collectionTimeENat`. -/
theorem collectionTimeENat_def {n : ℕ} (A : Finset (Fin n)) (ω : ℕ → Fin n) :
    collectionTimeENat A ω =
      if A = ∅ then 0 else ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : A ⊆ observedSet ω r), (r : ℕ∞) := rfl

private lemma succ_le_collectionTimeENat_iff {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (ω : ℕ → Fin n) (r : ℕ) :
    ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat A ω ↔ ¬ (A ⊆ observedSet ω r) := by
  have hAne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hA
  refine ⟨fun hle hsub ↦ ?_, fun hnot ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [observedSet_zero, Finset.subset_empty] at hsub; exact hAne hsub
    · have hle' : collectionTimeENat A ω ≤ (r : ℕ∞) := by
        rw [collectionTimeENat_def, ite_eq_right_iff.mpr (fun h ↦ (hAne h).elim)]
        exact iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le hsub le_rfl))
      have hnat : r + 1 ≤ r := Nat.cast_le.mp (hle.trans hle'); omega
  · rw [collectionTimeENat_def, ite_eq_right_iff.mpr (fun h ↦ (hAne h).elim)]
    refine le_iInf fun s ↦ le_iInf fun _ ↦ le_iInf fun hsub ↦ Nat.cast_le.mpr ?_
    by_contra hle; exact hnot (hsub.trans (observedSet_mono ω (Nat.le_of_not_lt hle)))

private lemma exists_matrix_collectionTimeENat {n a : ℕ} (A : Finset (Fin n))
    (ha : A.card = a) (ha_pos : 0 < a) :
    ∃ M : Matrix (Fin a) (Fin n) ℚ, M.rank = a ∧
      (∀ S : Finset (Fin n), IsRecoveringSet M Finset.univ S ↔ A ⊆ S) ∧
      ∀ ω : ℕ → Fin n, collectionTimeENat A ω = recoveryTimeENat M Finset.univ ω := by
  classical
  let e : Fin a ≃ A := (Finset.equivFinOfCardEq ha).symm
  let M : Matrix (Fin a) (Fin n) ℚ :=
    Matrix.of fun i j ↦ if h : j ∈ A then if e.symm ⟨j, h⟩ = i then 1 else 0 else 0
  have hcol_mem : ∀ (j : Fin n) (hj : j ∈ A), M.col j = Pi.single (e.symm ⟨j, hj⟩) (1 : ℚ) :=
    fun j hj ↦ funext fun i ↦ by simp [M, hj, Pi.single_apply, eq_comm]
  have hcol_notMem : ∀ (j : Fin n), j ∉ A → M.col j = 0 := fun j hj ↦ funext fun i ↦ by simp [M, hj]
  have hrank : M.rank = a := by
    refine le_antisymm (Matrix.rank_le_height M) ?_
    have hsub : (1 : Matrix (Fin a) (Fin a) ℚ) = M.submatrix id (fun i ↦ (e i).1) := by
      ext i j; simp [M, Matrix.one_apply, (e j).2, eq_comm]
    calc a = (1 : Matrix (Fin a) (Fin a) ℚ).rank := by simp
      _ = (M.submatrix id (fun i ↦ (e i).1)).rank := by rw [hsub]
      _ ≤ M.rank := Matrix.rank_submatrix_le M id (fun i ↦ (e i).1)
  have hrec : ∀ S : Finset (Fin n), IsRecoveringSet M Finset.univ S ↔ A ⊆ S := by
    intro S; rw [isRecoveringSet_iff]; refine ⟨fun hS j hj ↦ ?_, fun hAS i _ ↦ ?_⟩
    · let i : Fin a := e.symm ⟨j, hj⟩; by_contra hjS
      have hzero : ∀ v ∈ Submodule.span ℚ (M.col '' (S : Set (Fin n))), v i = 0 := by
        intro v hv; induction hv using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j', hj', rfl⟩ := hy
          by_cases hj'A : j' ∈ A
          · rw [hcol_mem j' hj'A]
            have hne : e.symm ⟨j', hj'A⟩ ≠ i := fun heq ↦ hjS (by
              have hjj' : (⟨j', hj'A⟩ : A).1 = (⟨j, hj⟩ : A).1 :=
                congrArg Subtype.val (e.symm.injective heq)
              change (⟨j, hj⟩ : A).1 ∈ S; rw [← hjj']; exact hj')
            simp [hne]
          · rw [hcol_notMem j' hj'A, Pi.zero_apply]
        | zero => simp
        | add _ _ _ _ hu hw => simp [hu, hw]
        | smul c _ _ hu => simp [hu]
      have h1 : (Pi.single i (1 : ℚ) : Fin a → ℚ) i = 0 := hzero _ (hS i (Finset.mem_univ i))
      simp at h1
    · exact (by simpa using hcol_mem (e i).1 (e i).2 :
        M.col (e i).1 = Pi.single i (1 : ℚ)) ▸ Submodule.subset_span ⟨(e i).1, hAS (e i).2, rfl⟩
  have hAne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (ha ▸ ha_pos))
  refine ⟨M, hrank, hrec, fun ω ↦ ?_⟩
  rw [collectionTimeENat_def, ite_eq_right_iff.mpr (fun h ↦ (hAne h).elim), recoveryTimeENat_def]
  simp_rw [hrec]

private lemma measurable_collectionTimeENat {n : ℕ} (A : Finset (Fin n)) :
    Measurable (collectionTimeENat A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact (funext fun _ ↦ by simp [collectionTimeENat_def] :
      collectionTimeENat ∅ = fun _ ↦ 0) ▸ measurable_const
  · obtain ⟨M, _, _, htau⟩ := exists_matrix_collectionTimeENat A rfl hA.card_pos
    exact (funext htau : collectionTimeENat A = recoveryTimeENat M Finset.univ) ▸
      measurable_recoveryTimeENat M Finset.univ

private lemma lintegral_collectionTimeENat_ne_top {n : ℕ} (A : Finset (Fin n)) :
    ∫⁻ ω, (collectionTimeENat A ω).toENNReal ∂(samplingMeasure n) ≠ ⊤ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [collectionTimeENat_def]
  · obtain ⟨M, hM, _, htau⟩ := exists_matrix_collectionTimeENat A rfl hA.card_pos; simp_rw [htau]
    exact lintegral_recoveryTimeENat_ne_top M hM Finset.univ ⟨⟨0, hA.card_pos⟩, Finset.mem_univ _⟩

/-- Coupon-collector identity for a fixed target set `A`: the expected number of uniform column
samples needed to collect all elements of `A` equals `n * H_{|A|}`. -/
theorem expected_collectionTimeENat {n a : ℕ} (A : Finset (Fin n)) (ha : A.card = a) :
    (∫⁻ ω, (collectionTimeENat A ω).toENNReal ∂(samplingMeasure n)).toReal =
      (n : ℝ) * (harmonic a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · obtain rfl : A = ∅ := Finset.card_eq_zero.mp ha; simp [collectionTimeENat_def, harmonic]
  · obtain ⟨M, hM, hrec, htau⟩ := exists_matrix_collectionTimeENat A ha ha_pos
    have ha_le : a ≤ n := (ha ▸ Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    simp_rw [htau]; rw [← expectedRecoveryTime_def,
      expectedRecoveryTime_eq M hM Finset.univ ⟨⟨0, ha_pos⟩, Finset.mem_univ _⟩]
    have halpha : ∀ s : ℕ, alphaCount M Finset.univ s =
        if a ≤ s then (n - a).choose (s - a) else 0 := fun s ↦ by
      classical
      rw [alphaCount_def]; simp_rw [hrec, card_powersetCard_filter_subset A s, ha]
    rw [sum_Ico_alphaCount_eq_of_eq_ite M Finset.univ ha_pos ha_le _ halpha,
      sum_choose_div_choose_pred ha_pos ha_le]; ring

/-- The number of random column queries needed to observe `j` distinct columns among `n`. -/
noncomputable def distinctColTimeENat (j n : ℕ) (ω : ℕ → Fin n) : ℕ∞ :=
  if j = 0 then 0 else ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : j ≤ (observedSet ω r).card), (r : ℕ∞)

/-- Definitional unfolding of `distinctColTimeENat`. -/
theorem distinctColTimeENat_def (j n : ℕ) (ω : ℕ → Fin n) :
    distinctColTimeENat j n ω =
      if j = 0 then 0 else ⨅ (r : ℕ) (_ : 1 ≤ r) (_ : j ≤ (observedSet ω r).card), (r : ℕ∞) := rfl

private lemma exists_matrix_distinctColTimeENat {j n : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∃ M : Matrix (Fin j) (Fin n) ℚ, M.rank = j ∧
      (∀ S : Finset (Fin n), IsRecoveringSet M Finset.univ S ↔ j ≤ S.card) ∧
      ∀ ω : ℕ → Fin n, distinctColTimeENat j n ω = recoveryTimeENat M Finset.univ ω := by
  let α : Fin n → ℚ := fun i ↦ (i : ℚ)
  have hα : Function.Injective α := Nat.cast_injective.comp Fin.val_injective
  let M : Matrix (Fin j) (Fin n) ℚ := TauCeti.grsVandermonde α (1 : Fin n → ℚˣ) j
  have hn_card : j ≤ Fintype.card (Fin n) := by simpa using hjn
  have hgen := TauCeti.isGeneratorMatrix_reedSolomonCode α j
  have hdim := TauCeti.finrank_reedSolomonCode hα hn_card
  have hrank : M.rank = j := by
    rw [← Matrix.finrank_generatedBy, (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hgen, hdim]
  have hrec : ∀ S : Finset (Fin n), IsRecoveringSet M Finset.univ S ↔ j ≤ S.card := by
    refine fun S ↦ ⟨fun hS ↦ by simpa using card_le_of_isRecoveringSet M hS, fun hjS ↦ ?_⟩
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hjS
    have hli := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      (TauCeti.reedSolomonCode_def α j ▸ TauCeti.grsCode_ne_bot hα 1 hj1 hn_card) hgen
      (TauCeti.linearIndependent_row_grsVandermonde hα 1 hn_card)).mp
      (TauCeti.isMDS_reedSolomonCode hα hj1 hn_card) (T : Set (Fin n))
      (by rw [Set.ncard_coe_finset, hT, hdim])
    have hrng : Set.range (fun x : T ↦ M.col x.1) = M.col '' (T : Set (Fin n)) := by ext v; simp
    have hcard_eq : Fintype.card T =
        Module.finrank ℚ (Submodule.span ℚ (Set.range fun x : T ↦ M.col x.1)) :=
      linearIndependent_iff_card_eq_finrank_span.mp hli
    have htop_T : Submodule.span ℚ (M.col '' (T : Set (Fin n))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [← hrng, ← hcard_eq, Fintype.card_coe, hT, Module.finrank_fin_fun])
    have htop_S : Submodule.span ℚ (M.col '' (S : Set (Fin n))) = ⊤ :=
      top_unique (htop_T ▸ Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hTS)))
    rw [isRecoveringSet_iff]; intro i _; rw [htop_S]; exact Submodule.mem_top
  refine ⟨M, hrank, hrec, fun ω ↦ ?_⟩
  rw [distinctColTimeENat_def, ite_eq_right_iff.mpr (by omega), recoveryTimeENat_def]
  simp_rw [hrec]

private lemma measurable_distinctColTimeENat (j n : ℕ) (hjn : j ≤ n) :
    Measurable (distinctColTimeENat j n) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact (funext fun _ ↦ by simp [distinctColTimeENat_def] :
      distinctColTimeENat 0 n = fun _ ↦ 0) ▸ measurable_const
  · obtain ⟨M, _, _, htau⟩ := exists_matrix_distinctColTimeENat hj1 hjn
    exact (funext htau : distinctColTimeENat j n = recoveryTimeENat M Finset.univ) ▸
      measurable_recoveryTimeENat M Finset.univ

private lemma lintegral_distinctColTimeENat_ne_top (j n : ℕ) (hjn : j ≤ n) :
    ∫⁻ ω, (distinctColTimeENat j n ω).toENNReal ∂(samplingMeasure n) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp [distinctColTimeENat_def]
  · obtain ⟨M, hM, _, htau⟩ := exists_matrix_distinctColTimeENat hj1 hjn; simp_rw [htau]
    exact lintegral_recoveryTimeENat_ne_top M hM Finset.univ ⟨⟨0, hj1⟩, Finset.mem_univ _⟩

/-- Coupon-collector identity for distinct columns: for `j ≤ n` (`0 < n`), the expected number of
uniform column samples needed to observe `j` distinct columns equals `n * (H_n - H_{n - j})`. -/
theorem expected_distinctColTimeENat {j n : ℕ} (hn : 0 < n) (hjn : j ≤ n) :
    (∫⁻ ω, (distinctColTimeENat j n ω).toENNReal ∂(samplingMeasure n)).toReal =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp [distinctColTimeENat_def]
  · obtain ⟨M, hM, hrec, htau⟩ := exists_matrix_distinctColTimeENat hj1 hjn
    simp_rw [htau]; rw [← expectedRecoveryTime_def,
      expectedRecoveryTime_eq M hM Finset.univ ⟨⟨0, hj1⟩, Finset.mem_univ _⟩]
    have halpha : ∀ s : ℕ, alphaCount M Finset.univ s =
        if j ≤ s then (m + 1).choose s else 0 := fun s ↦ by
      classical
      rw [alphaCount_def]; simp_rw [hrec]; split_ifs with hjs
      · rw [Finset.filter_true_of_mem (fun S hS ↦ (Finset.mem_powersetCard.mp hS).2 ▸ hjs),
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun S hS ↦ (Finset.mem_powersetCard.mp hS).2 ▸ hjs
    rw [sum_Ico_alphaCount_eq_of_eq_ite M Finset.univ hj1 hjn _ halpha,
      sum_Ico_choose_div_choose_pred_eq hjn]; ring

end CouponCollectorIdentities

/-! ### Section 4: General Bounds and Disjoint Minimal Recovering Sets -/

section GeneralBounds
variable {F : Type*} [Field F] {k n : ℕ}

/-- Pointwise bounds on `𝔼[τ_I(G)]` in terms of `ρ_I(G)`:
`n * (H_n - H_{n - ρ_I(G)}) ≤ 𝔼[τ_I(G)] ≤ n * H_{ρ_I(G)}`. -/
theorem pointwise_bounds_minRecoveringSize (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) {I : Finset (Fin k)} (hI : I.Nonempty) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - minRecoveringSize G I) : ℝ)) ≤
        expectedRecoveryTime G I ∧
      expectedRecoveryTime G I ≤ (n : ℝ) * (harmonic (minRecoveringSize G I) : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hI; have hn : 0 < n := (Fin.pos i₀).trans_le (hG ▸ Matrix.rank_le_width G)
  have hρ_ge : 1 ≤ minRecoveringSize G I := Nat.succ_le_of_lt
    ((Finset.Nonempty.card_pos ⟨i₀, hi₀⟩).trans_le (card_le_minRecoveringSize G hG I))
  have hρ_le : minRecoveringSize G I ≤ n :=
    (minRecoveringSize_le G hG I).trans (hG ▸ Matrix.rank_le_width G)
  constructor
  · have hpt : ∀ ω : ℕ → Fin n,
        distinctColTimeENat (minRecoveringSize G I) n ω ≤ recoveryTimeENat G I ω := fun ω ↦ by
      rw [distinctColTimeENat_def, ite_eq_right_iff.mpr (by omega), recoveryTimeENat_def]
      exact le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hrec ↦ iInf_le_of_le r
        (iInf_le_of_le hr (iInf_le_of_le (minRecoveringSize_le_of_isRecoveringSet G hrec) le_rfl))
    rw [← expected_distinctColTimeENat hn hρ_le, expectedRecoveryTime_def]
    exact ENNReal.toReal_mono (lintegral_recoveryTimeENat_ne_top G hG I ⟨i₀, hi₀⟩)
      (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hpt ω))
  · obtain ⟨A, hA, hcard⟩ := exists_mem_minimalRecoveringSets_card_eq G hG I
    have hArec : IsRecoveringSet G I A := ((mem_minimalRecoveringSets G I A).mp hA).1
    have hAne : A ≠ ∅ := fun hemp ↦ not_isRecoveringSet_empty_right G ⟨i₀, hi₀⟩ (hemp ▸ hArec)
    have hpt : ∀ ω : ℕ → Fin n, recoveryTimeENat G I ω ≤ collectionTimeENat A ω := fun ω ↦ by
      rw [collectionTimeENat_def, ite_eq_right_iff.mpr (fun h ↦ (hAne h).elim),
        recoveryTimeENat_def]
      exact le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hsub ↦
        iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le (hArec.mono hsub) le_rfl))
    rw [← hcard, ← expected_collectionTimeENat A rfl, expectedRecoveryTime_def]
    exact ENNReal.toReal_mono (lintegral_collectionTimeENat_ne_top A)
      (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hpt ω))

/-- Pointwise cardinality bounds on `𝔼[τ_I(G)]` when `|I| = m`:
`n * (H_n - H_{n - m}) ≤ 𝔼[τ_I(G)] ≤ n * H_k`. -/
theorem pointwise_bounds_of_card_eq (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) {I : Finset (Fin k)} (hI : I.Nonempty) {m : ℕ} (hm : I.card = m) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - m) : ℝ)) ≤ expectedRecoveryTime G I ∧
      expectedRecoveryTime G I ≤ (n : ℝ) * (harmonic k : ℝ) := by
  have ⟨hlb, hub⟩ := pointwise_bounds_minRecoveringSize G hG hI
  have hmρ : m ≤ minRecoveringSize G I := hm ▸ card_le_minRecoveringSize G hG I
  exact ⟨le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (harmonic_mono_real (Nat.sub_le_sub_left hmρ n)) _) (Nat.cast_nonneg n)) hlb,
    hub.trans (mul_le_mul_of_nonneg_left
      (harmonic_mono_real (minRecoveringSize_le G hG I)) (Nat.cast_nonneg n))⟩

/-- Upper bounds on worst-case expected recovery time `T_max^{(m)}(G)`:
`T_max^{(m)}(G) ≤ n * H_{ρ_max^{(m)}(G)} ≤ n * H_k`. -/
theorem maxExpectedRecoveryTime_le_harmonic_maxMinRecoveringSize
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    maxExpectedRecoveryTime G m ≤ (n : ℝ) * (harmonic (maxMinRecoveringSize G m) : ℝ) ∧
      (n : ℝ) * (harmonic (maxMinRecoveringSize G m) : ℝ) ≤ (n : ℝ) * (harmonic k : ℝ) := by
  refine ⟨maxExpectedRecoveryTime_le G hmk fun I hI ↦ ?_, mul_le_mul_of_nonneg_left
    (harmonic_mono_real (maxMinRecoveringSize_le_height G hG hmk)) (Nat.cast_nonneg n)⟩
  have ⟨_, hub⟩ := pointwise_bounds_minRecoveringSize G hG (Finset.card_pos.mp (hI ▸ hm1))
  exact hub.trans (mul_le_mul_of_nonneg_left
    (harmonic_mono_real (minRecoveringSize_le_maxMinRecoveringSize G hI)) (Nat.cast_nonneg n))

/-- For a systematic generator matrix `G`, every `I` has `ρ_I(G) = |I|`. -/
theorem IsSystematic.minRecoveringSize_eq {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic G) (I : Finset (Fin k)) : minRecoveringSize G I = I.card :=
  le_antisymm ((minRecoveringSize_le_of_isRecoveringSet G
    (hsys.isRecoveringSet_of_subset Subset.rfl)).trans Finset.card_image_le)
    (card_le_minRecoveringSize G hsys.rank_eq I)

/-- For a systematic generator matrix `G` and `1 ≤ m ≤ k`, `T_max^{(m)}(G) ≤ n * H_m`. -/
theorem IsSystematic.maxExpectedRecoveryTime_le {G : Matrix (Fin k) (Fin n) F}
    (hsys : IsSystematic G) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    maxExpectedRecoveryTime G m ≤ (n : ℝ) * (harmonic m : ℝ) := by
  obtain ⟨hub, _⟩ := maxExpectedRecoveryTime_le_harmonic_maxMinRecoveringSize G hsys.rank_eq hm1 hmk
  exact hub.trans (mul_le_mul_of_nonneg_left (harmonic_mono_real
    (maxMinRecoveringSize_le G hmk fun I hI ↦ by rw [hsys.minRecoveringSize_eq I, hI]))
    (Nat.cast_nonneg n))

/-- The universal rate-sensitive lower bound `L(n, k, m)`. -/
noncomputable def universalLowerBound (n k m : ℕ) : ℝ :=
  ((n : ℝ) / (k.choose m : ℝ)) * ∑ j ∈ Finset.Icc m k,
    ((j - 1).choose (m - 1) : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ))

/-- Definitional unfolding of `universalLowerBound`. -/
theorem universalLowerBound_def (n k m : ℕ) :
    universalLowerBound n k m = ((n : ℝ) / (k.choose m : ℝ)) * ∑ j ∈ Finset.Icc m k,
      ((j - 1).choose (m - 1) : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ)) := rfl

private lemma measurable_ENat_toENNReal : Measurable ENat.toENNReal := measurable_of_countable _

private lemma lintegral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_powersetCard_sup_monotone {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    {g : Fin k → ℕ∞} (hg : Monotone g) :
    ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m, (I.sup g).toENNReal =
      ∑ j : Fin k, (((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) * (g j).toENNReal := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le hm1 hmk
  let f : Finset (Fin k) → Fin k := fun I ↦ if h : I.Nonempty then I.max' h else ⟨0, hk0⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin k)))
    (fun I _ ↦ Finset.mem_univ (f I)) _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let S : Finset (Finset (Fin k)) :=
    ((Finset.univ : Finset (Fin k)).powersetCard m).filter (fun I ↦ f I = j)
  have hS : ∀ I ∈ S, ∃ hIne : I.Nonempty, I.max' hIne = j ∧ I.card = m := fun I hI ↦ by
    have h1 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1
    have hIne : I.Nonempty := Finset.card_pos.mp (h1.2 ▸ hm1)
    exact ⟨hIne, by simpa [f, hIne] using (Finset.mem_filter.mp hI).2, h1.2⟩
  have hinner : ∑ I ∈ S, (I.sup g).toENNReal = ∑ _I ∈ S, (g j).toENNReal :=
    Finset.sum_congr rfl fun I hI ↦ by
      obtain ⟨hIne, hmax, _⟩ := hS I hI
      rw [le_antisymm (Finset.sup_le fun i hi ↦ hg (hmax ▸ Finset.le_max' I i hi))
        (hmax ▸ Finset.le_sup (Finset.max'_mem I hIne))]
  rw [hinner, Finset.sum_const, nsmul_eq_mul]; congr 1
  have hcard : S.card = ((Finset.Iio j).powersetCard (m - 1)).card :=
    Finset.card_bij (fun I _ ↦ I.erase j) (fun I hI ↦ by
        obtain ⟨hIne, hmax, hcm⟩ := hS I hI
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by
          rw [Finset.card_erase_of_mem (hmax ▸ Finset.max'_mem I hIne), hcm]⟩
        rw [Finset.mem_erase] at hx
        exact Finset.mem_Iio.mpr (lt_of_le_of_ne (hmax ▸ Finset.le_max' I x hx.2) hx.1))
      (fun I₁ hI₁ I₂ hI₂ h ↦ by
        obtain ⟨hIne1, hmax1, _⟩ := hS I₁ hI₁; obtain ⟨hIne2, hmax2, _⟩ := hS I₂ hI₂
        have hj1 : j ∈ I₁ := hmax1 ▸ Finset.max'_mem I₁ hIne1
        have hj2 : j ∈ I₂ := hmax2 ▸ Finset.max'_mem I₂ hIne2
        rw [← Finset.insert_erase hj1, h, Finset.insert_erase hj2])
      (fun J hJ ↦ by
        rw [Finset.mem_powersetCard] at hJ
        have hjJ : j ∉ J := fun hj ↦ (lt_irrefl j) (Finset.mem_Iio.mp (hJ.1 hj))
        have hins_ne : (insert j J).Nonempty := Finset.insert_nonempty j J
        have hmax : (insert j J).max' hins_ne = j :=
          le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_insert.mp hx).elim
            (fun h ↦ h ▸ le_rfl) (fun hxJ ↦ (Finset.mem_Iio.mp (hJ.1 hxJ)).le))
            (Finset.le_max' _ j (Finset.mem_insert_self j J))
        exact ⟨insert j J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_insert_of_notMem hjJ, hJ.2, Nat.sub_add_cancel hm1]⟩,
          by simp [f, hins_ne, hmax]⟩, Finset.erase_insert hjJ⟩)
  rw [hcard, Finset.card_powersetCard, Fin.card_Iio]

private lemma order_stat_ge_distinctColTime (G : Matrix (Fin k) (Fin n) F)
    (ω : ℕ → Fin n) (j : Fin k) :
    distinctColTimeENat (j.1 + 1) n ω ≤
      recoveryTimeENat G {Tuple.sort (fun i : Fin k ↦ recoveryTimeENat G {i} ω) j} ω := by
  let τ : Fin k → ℕ∞ := fun i ↦ recoveryTimeENat G {i} ω
  let σ : Equiv.Perm (Fin k) := Tuple.sort τ
  change distinctColTimeENat (j.1 + 1) n ω ≤ τ (σ j)
  cases hτ : τ (σ j) with
  | top => exact le_top
  | coe r =>
    have hr1 : 1 ≤ r := by
      have h1 := one_le_recoveryTimeENat G {σ j} ω
      change 1 ≤ τ (σ j) at h1; rw [hτ] at h1; exact Nat.cast_le.mp h1
    have hrec_all : ∀ i : Fin k, i ≤ j → IsRecoveringSet G {σ i} (observedSet ω r) := by
      intro i hij; have hle : τ (σ i) ≤ (r : ℕ∞) := hτ ▸ Tuple.monotone_sort τ hij
      by_contra hnot
      have hsucc := (succ_le_recoveryTimeENat_iff_not_isRecoveringSet G
        (Finset.singleton_nonempty (σ i)) ω r).mpr hnot
      change ((r + 1 : ℕ) : ℕ∞) ≤ τ (σ i) at hsucc
      have hnat : r + 1 ≤ r := Nat.cast_le.mp (hsucc.trans hle); omega
    have hJrec : IsRecoveringSet G ((Finset.Iic j).image σ) (observedSet ω r) := by
      rw [isRecoveringSet_iff]; intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      exact hrec_all i (Finset.mem_Iic.mp hi) (σ i) (Finset.mem_singleton_self (σ i))
    have hcard : j.1 + 1 ≤ (observedSet ω r).card :=
      (Finset.card_image_of_injective _ σ.injective ▸ Fin.card_Iic j) ▸
        card_le_of_isRecoveringSet G hJrec
    rw [distinctColTimeENat_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j.1))]
    exact iInf_le_of_le r (iInf_le_of_le hr1 (iInf_le_of_le hcard le_rfl))

private lemma sum_Icc_choose_mul_eq (m k : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∑ j ∈ Finset.Icc m k, (j - 1).choose (m - 1) * j = m * (k + 1).choose (m + 1) := by
  induction k, hmk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, one_mul, Nat.choose_self, mul_one]
  | succ k hmk ih =>
    have hnot : k + 1 ∉ Finset.Icc m k := fun h ↦ by have := (Finset.mem_Icc.mp h).2; omega
    have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hid := Nat.add_one_mul_choose_eq k (m - 1); rw [show (m - 1) + 1 = m by omega] at hid
    rw [hIcc, Finset.sum_insert hnot, ih, show (k + 1) - 1 = k by omega,
      mul_comm (k.choose (m - 1)), hid, mul_comm ((k + 1).choose m), ← mul_add,
      Nat.choose_succ_succ (k + 1) m]

/-- Universal lower bounds on average and worst-case expected recovery time:
for full-rank `G` and `1 ≤ m ≤ k`,
`m * (k + 1) / (m + 1) ≤ L(n, k, m) ≤ T_avg^{(m)}(G) ≤ T_max^{(m)}(G)`. -/
theorem universal_lower_bounds (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (universalLowerBound n k m ≤ avgExpectedRecoveryTime G m ∧
        avgExpectedRecoveryTime G m ≤ maxExpectedRecoveryTime G m) ∧
      ((m * (k + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ universalLowerBound n k m := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le hm1 hmk
  have hkn : k ≤ n := hG ▸ Matrix.rank_le_width G; have hn : 0 < n := hk0.trans_le hkn
  have hprob : IsProbabilityMeasure (samplingMeasure n) := isProbabilityMeasure_samplingMeasure hn
  have hpt : ∀ ω : ℕ → Fin n, ∑ j : Fin k, (((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
        (distinctColTimeENat (j.1 + 1) n ω).toENNReal ≤
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
        (recoveryTimeENat G I ω).toENNReal := fun ω ↦ by
    let τ : Fin k → ℕ∞ := fun i ↦ recoveryTimeENat G {i} ω
    let σ : Equiv.Perm (Fin k) := Tuple.sort τ
    have h1 : ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
        (recoveryTimeENat G J ω).toENNReal =
        ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m, (I.sup (τ ∘ σ)).toENNReal :=
      (Finset.sum_bij (fun I _ ↦ I.image σ)
        (fun I hI ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective I σ.injective).trans (Finset.mem_powersetCard.mp hI).2⟩)
        (fun _ _ _ _ h ↦ Finset.image_injective σ.injective h)
        (fun J hJ ↦ ⟨J.image σ.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective J σ.symm.injective).trans
            (Finset.mem_powersetCard.mp hJ).2⟩, by rw [Finset.image_image]; simp⟩)
        (fun I hI ↦ by
          have hne : (I.image σ).Nonempty := Finset.Nonempty.image
            (Finset.card_pos.mp ((Finset.mem_powersetCard.mp hI).2 ▸ hm1)) σ
          rw [recoveryTimeENat_eq_sup_singleton G hne ω, Finset.sup_image])).symm
    rw [h1, sum_powersetCard_sup_monotone hm1 hmk (Tuple.monotone_sort τ)]
    exact Finset.sum_le_sum fun j _ ↦ by gcongr; exact order_stat_ge_distinctColTime G ω j
  have hm_meas : ∀ j : Fin k, Measurable fun ω ↦ (distinctColTimeENat (j.1 + 1) n ω).toENNReal :=
    fun j ↦ measurable_ENat_toENNReal.comp (measurable_distinctColTimeENat (j.1 + 1) n (by omega))
  have hint : ∑ j : Fin k, (((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
      ∫⁻ ω, (distinctColTimeENat (j.1 + 1) n ω).toENNReal ∂(samplingMeasure n) ≤
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
        ∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n) := by
    calc ∑ j : Fin k, (((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
          ∫⁻ ω, (distinctColTimeENat (j.1 + 1) n ω).toENNReal ∂(samplingMeasure n)
        = ∑ j : Fin k, ∫⁻ ω, (((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
            (distinctColTimeENat (j.1 + 1) n ω).toENNReal ∂(samplingMeasure n) :=
          Finset.sum_congr rfl fun j _ ↦ (lintegral_const_mul _ (hm_meas j)).symm
      _ = ∫⁻ ω, ∑ j : Fin k, (((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
            (distinctColTimeENat (j.1 + 1) n ω).toENNReal ∂(samplingMeasure n) :=
          (lintegral_finset_sum_aux _ _ _ fun j _ ↦ (hm_meas j).const_mul _).symm
      _ ≤ ∫⁻ ω, ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
            (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n) := lintegral_mono hpt
      _ = ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
            ∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n) :=
          lintegral_finset_sum_aux _ _ _ fun I _ ↦
            measurable_ENat_toENNReal.comp (measurable_recoveryTimeENat G I)
  have hfin_lhs : ∀ j ∈ (Finset.univ : Finset (Fin k)), (((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
        ∫⁻ ω, (distinctColTimeENat (j.1 + 1) n ω).toENNReal ∂(samplingMeasure n) ≠ ⊤ := fun j _ ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (lintegral_distinctColTimeENat_ne_top (j.1 + 1) n (by omega))
  have hfin_rhs : ∀ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
      ∫⁻ ω, (recoveryTimeENat G I ω).toENNReal ∂(samplingMeasure n) ≠ ⊤ := fun I hI ↦
    lintegral_recoveryTimeENat_ne_top G hG I
      (Finset.card_pos.mp ((Finset.mem_powersetCard.mp hI).2 ▸ hm1))
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_rhs) hint
  rw [ENNReal.toReal_sum hfin_lhs, ENNReal.toReal_sum hfin_rhs] at hreal
  have hL_eq : ∑ j : Fin k, ((((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
        ∫⁻ ω, (distinctColTimeENat (j.1 + 1) n ω).toENNReal ∂(samplingMeasure n)).toReal =
      (n : ℝ) * ∑ j ∈ Finset.Icc m k,
        ((j - 1).choose (m - 1) : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ)) := by
    have hcongr : ∑ j : Fin k, ((((j : ℕ).choose (m - 1) : ℕ) : ℝ≥0∞) *
          ∫⁻ ω, (distinctColTimeENat (j.1 + 1) n ω).toENNReal ∂(samplingMeasure n)).toReal =
        ∑ j : Fin k, (n : ℝ) * (((j : ℕ).choose (m - 1) : ℝ) *
          ((harmonic n : ℝ) - (harmonic (n - (j.1 + 1)) : ℝ))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, expected_distinctColTimeENat hn (by omega)]
        ring
    rw [hcongr, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j.choose (m - 1) : ℝ) *
        ((harmonic n : ℝ) - (harmonic (n - (j + 1)) : ℝ))) k]
    congr 1
    have hbij : ∑ j ∈ Finset.range k,
        ((j : ℕ).choose (m - 1) : ℝ) * ((harmonic n : ℝ) - (harmonic (n - (j + 1)) : ℝ)) =
        ∑ j ∈ Finset.Ico 1 (k + 1),
          ((j - 1).choose (m - 1) : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ)) :=
      Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, Nat.succ_lt_succ (Finset.mem_range.mp hj)⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
          by have := Finset.mem_Ico.mp hj; omega⟩) (fun _ _ ↦ by simp)
    rw [hbij, ← Finset.sum_Ico_consecutive _ hm1 (by omega : m ≤ k + 1),
      Finset.sum_eq_zero (fun j hj ↦ by
        have hjm : j - 1 < m - 1 := by have := Finset.mem_Ico.mp hj; omega
        rw [Nat.choose_eq_zero_of_lt hjm, Nat.cast_zero, zero_mul]), zero_add,
      show Finset.Ico m (k + 1) = Finset.Icc m k from by ext x; simp]
  change _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard m, expectedRecoveryTime G I at hreal
  rw [hL_eq] at hreal
  have hcho_pos : (0 : ℝ) < (k.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmk)
  refine ⟨⟨?_, avgExpectedRecoveryTime_le_maxExpectedRecoveryTime G m⟩, ?_⟩
  · rw [universalLowerBound_def, avgExpectedRecoveryTime_def, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hreal hcho_pos.le
  have hterm : ∀ j ∈ Finset.Icc m k,
      (j : ℝ) ≤ (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ)) := fun j hj ↦ by
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans hkn
    rw [harmonic_sub_harmonic_eq_sum_range j n hjn]
    have hle_sum : (j : ℝ) * (n : ℝ)⁻¹ ≤ ∑ a ∈ Finset.range j, ((n - a : ℕ) : ℝ)⁻¹ := by
      have hconst : (j : ℝ) * (n : ℝ)⁻¹ = ∑ _a ∈ Finset.range j, (n : ℝ)⁻¹ := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine Finset.sum_le_sum fun a ha ↦ ?_; have ha' := Finset.mem_range.mp ha
      exact inv_anti₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < ((n - a : ℕ) : ℝ))
        (by exact_mod_cast (by omega : n - a ≤ n) : ((n - a : ℕ) : ℝ) ≤ (n : ℝ))
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc (j : ℝ) = (n : ℝ) * ((j : ℝ) * (n : ℝ)⁻¹) := by field_simp
      _ ≤ (n : ℝ) * ∑ a ∈ Finset.range j, ((n - a : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg n)
  have hidR : ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc m k, ((j - 1).choose (m - 1) : ℝ) * (j : ℝ) =
      ((m * (k + 1) : ℕ) : ℝ) * (k.choose m : ℝ) := by
    exact_mod_cast (by rw [sum_Icc_choose_mul_eq m k hm1 hmk, mul_assoc, mul_comm (m + 1),
      Nat.add_one_mul_choose_eq k m]; ring :
      (m + 1) * ∑ j ∈ Finset.Icc m k, (j - 1).choose (m - 1) * j = m * (k + 1) * k.choose m)
  have hsum_le : ∑ j ∈ Finset.Icc m k, ((j - 1).choose (m - 1) : ℝ) * (j : ℝ) ≤
      ∑ j ∈ Finset.Icc m k, ((j - 1).choose (m - 1) : ℝ) *
        ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ))) :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
  have hpull : ∑ j ∈ Finset.Icc m k, ((j - 1).choose (m - 1) : ℝ) *
      ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ))) =
      (n : ℝ) * ∑ j ∈ Finset.Icc m k, ((j - 1).choose (m - 1) : ℝ) *
        ((harmonic n : ℝ) - (harmonic (n - j) : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [div_le_iff₀' (Nat.cast_pos.mpr (Nat.succ_pos m))]
  calc ((m * (k + 1) : ℕ) : ℝ)
      = (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc m k, ((j - 1).choose (m - 1) : ℝ) * (j : ℝ)) *
          (k.choose m : ℝ)⁻¹ := by rw [hidR, mul_inv_cancel_right₀ hcho_pos.ne']
    _ ≤ (((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc m k, ((j - 1).choose (m - 1) : ℝ) *
          ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - j) : ℝ)))) *
          (k.choose m : ℝ)⁻¹ := by gcongr
    _ = ((m + 1 : ℕ) : ℝ) * universalLowerBound n k m := by
          rw [hpull, universalLowerBound_def]; ring

/-- Singleton (`m = 1`) sum-of-reciprocals form of `universalLowerBound`:
`L(n, k, 1) = (n / k) * ∑ a ∈ range k, (k - a) / (n - a)`. -/
theorem universalLowerBound_one_eq_sum_div {n k : ℕ} (hkn : k ≤ n) :
    universalLowerBound n k 1 =
      ((n : ℝ) / (k : ℝ)) * ∑ a ∈ Finset.range k, ((k - a : ℕ) : ℝ) / ((n - a : ℕ) : ℝ) := by
  rw [universalLowerBound_def]
  simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  congr 1; rw [Finset.sum_congr rfl fun j hj ↦
    harmonic_sub_harmonic_eq_sum_range j n ((Finset.mem_Icc.mp hj).2.trans hkn)]
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 k).sigma Finset.range
  have hS1 : ∑ j ∈ Finset.Icc 1 k, ∑ a ∈ Finset.range j, ((n - a : ℕ) : ℝ)⁻¹ =
      ∑ p ∈ S, ((n - p.2 : ℕ) : ℝ)⁻¹ :=
    Finset.sum_sigma' (Finset.Icc 1 k) Finset.range fun _ a ↦ ((n - a : ℕ) : ℝ)⁻¹
  have hS2 : ∑ a ∈ Finset.range k, ((k - a : ℕ) : ℝ) / ((n - a : ℕ) : ℝ) =
      ∑ p ∈ S, ((n - p.2 : ℕ) : ℝ)⁻¹ := by
    have hfib : ∑ p ∈ S, ((n - p.2 : ℕ) : ℝ)⁻¹ =
        ∑ a ∈ Finset.range k, ∑ _p ∈ S.filter (fun p ↦ p.2 = a), ((n - a : ℕ) : ℝ)⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range k) (g := Sigma.snd)]
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p hp ↦
          by rw [(Finset.mem_filter.mp hp).2]
      · rintro ⟨j, a⟩ hp; rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
        exact Finset.mem_range.mpr (by omega)
    rw [hfib]; refine Finset.sum_congr rfl fun a ha ↦ ?_; have ha' := Finset.mem_range.mp ha
    have hcard : (S.filter (fun p ↦ p.2 = a)).card = k - a := by
      rw [← show (Finset.Icc (a + 1) k).card = k - a by rw [Nat.card_Icc]; omega]
      refine Finset.card_bij (fun p _ ↦ p.1) (fun ⟨j, b⟩ hp ↦ by
          rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
          exact Finset.mem_Icc.mpr ⟨by omega, hp.1.1.2⟩)
        (fun ⟨j₁, b₁⟩ hp₁ ⟨j₂, b₂⟩ hp₂ h ↦ by
          dsimp only at h
          have hb1 : b₁ = a := (Finset.mem_filter.mp hp₁).2
          have hb2 : b₂ = a := (Finset.mem_filter.mp hp₂).2; subst h; subst hb1; subst hb2; rfl)
        (fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨haj, hjk⟩
          refine ⟨⟨j, a⟩, Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
          rw [Finset.mem_sigma]; change j ∈ Finset.Icc 1 k ∧ a ∈ Finset.range j
          rw [Finset.mem_Icc, Finset.mem_range]; exact ⟨⟨by omega, hjk⟩, by omega⟩)
    rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
  rw [hS1, hS2]

/-- Singleton (`m = 1`) harmonic form of `universalLowerBound`:
`L(n, k, 1) = n - (n * (n - k) / k) * (H_n - H_{n - k})`. -/
theorem universalLowerBound_one_eq_sub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    universalLowerBound n k 1 = (n : ℝ) - ((n * (n - k) : ℕ) : ℝ) / (k : ℝ) *
        ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  rw [universalLowerBound_one_eq_sum_div hkn]
  have hterm : ∀ a ∈ Finset.range k, ((k - a : ℕ) : ℝ) / ((n - a : ℕ) : ℝ) =
      1 - ((n - k : ℕ) : ℝ) * ((n - a : ℕ) : ℝ)⁻¹ := fun a ha ↦ by
    have ha' := Finset.mem_range.mp ha
    have hna : ((n - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((k - a : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) - ((n - k : ℕ) : ℝ) := by
      have hR : ((k - a : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (k - a) + (n - k) = n - a)
      linarith
    rw [hsub]; field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← harmonic_sub_harmonic_eq_sum_range k n hkn]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [Nat.cast_mul]; field_simp

/-- Rate-insensitive singleton lower bound `T_max^{(1)}(G) ≥ (k + 1) / 2`. -/
theorem singleton_combinatorial_lower_bound (G : Matrix (Fin k) (Fin n) F)
    (hG : G.rank = k) (hk1 : 1 ≤ k) : ((k + 1 : ℕ) : ℝ) / 2 ≤ maxExpectedRecoveryTime G 1 := by
  have ⟨⟨hlb, hle⟩, hcomb⟩ := universal_lower_bounds G hG (m := 1) le_rfl hk1
  exact (by norm_num : ((1 * (k + 1) : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) / 2) ▸
    hcomb.trans (hlb.trans hle)

/-- Full-recovery (`m = k`) value of `universalLowerBound`:
`L(n, k, k) = n * (H_n - H_{n - k})`. -/
theorem universalLowerBound_self (n k : ℕ) :
    universalLowerBound n k k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  rw [universalLowerBound_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.choose_self, Nat.cast_one, div_one, one_mul]

/-- For full recovery (`m = k`), worst-case and average expected recovery times coincide. -/
theorem maxExpectedRecoveryTime_self_eq_avgExpectedRecoveryTime (G : Matrix (Fin k) (Fin n) F) :
    maxExpectedRecoveryTime G k = avgExpectedRecoveryTime G k := by
  have hp : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin k))
  rw [maxExpectedRecoveryTime_def, avgExpectedRecoveryTime_def, hp, Finset.coe_singleton,
    Set.image_singleton, csSup_singleton, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    div_one]

end GeneralBounds

/-- General bounds on the extremal parameters `T_F^{avg}(n, k, m)` and `T_F^{max}(n, k, m)`:
`L(n, k, m) ≤ T_F^{avg}(n, k, m) ≤ T_F^{max}(n, k, m) ≤ n * H_m`. -/
theorem extremal_general_bounds (F : Type*) [Field F] {n k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n) :
    universalLowerBound n k m ≤ extremalAvgRecoveryTime F n k m ∧
      extremalAvgRecoveryTime F n k m ≤ extremalMaxRecoveryTime F n k m ∧
      extremalMaxRecoveryTime F n k m ≤ (n : ℝ) * (harmonic m : ℝ) := by
  refine ⟨le_extremalAvgRecoveryTime F hkn m fun G hG ↦ (universal_lower_bounds G hG hm1 hmk).1.1,
    extremalAvgRecoveryTime_le_extremalMaxRecoveryTime F hkn m, ?_⟩
  let G₀ : Matrix (Fin k) (Fin n) F := Matrix.of fun i j ↦ if (j : ℕ) = i then (1 : F) else 0
  have hsys : IsSystematic G₀ :=
    ⟨hkn, by ext i j; simp [G₀, Matrix.one_apply, Fin.ext_iff, eq_comm]⟩
  exact (extremalMaxRecoveryTime_le G₀ hsys.rank_eq m).trans
    (hsys.maxExpectedRecoveryTime_le hm1 hmk)

section DisjointMinimalRecoveringSets
variable {F : Type*} [Field F] {k n : ℕ}

private lemma enat_toENNReal_eq_tsum_indicator (x : ℕ∞) : x.toENNReal =
    ∑' k : ℕ, Set.indicator {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y} (fun _ ↦ 1) x := by
  cases x with
  | top => simp_rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr le_top) (fun _ ↦ (1 : ℝ≥0∞))]; simp
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ Set.indicator_of_notMem
      (fun hle ↦ (Finset.mem_range.not.mp hk) (Nat.cast_le.mp (Set.mem_ofPred_eq.mp hle))) _]
    rw [Finset.sum_congr rfl (fun k hk ↦ Set.indicator_of_mem (Set.mem_ofPred_eq.mpr
        (Nat.cast_le.mpr (Finset.mem_range.mp hk))) (fun _ ↦ (1 : ℝ≥0∞))),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ENat.toENNReal_coe]

private lemma toReal_lintegral_enat_eq_tsum {n : ℕ} {τ : (ℕ → Fin n) → ℕ∞}
    (hτ : Measurable τ) (hne : ∫⁻ ω, (τ ω).toENNReal ∂(samplingMeasure n) ≠ ⊤) :
    (Summable fun r : ℕ ↦ ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ τ ω}).toReal) ∧
      (∫⁻ ω, (τ ω).toENNReal ∂(samplingMeasure n)).toReal =
        ∑' r : ℕ, ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ τ ω}).toReal := by
  have hlin : ∫⁻ ω, (τ ω).toENNReal ∂(samplingMeasure n) =
      ∑' k : ℕ, (samplingMeasure n) {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω} := by
    simp_rw [enat_toENNReal_eq_tsum_indicator]
    have hf : ∀ k : ℕ, AEMeasurable (fun ω ↦ Set.indicator
        {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y} (fun _ ↦ (1 : ℝ≥0∞)) (τ ω))
        (samplingMeasure n) := fun k ↦
      (measurable_const.indicator
        (Set.to_countable {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}).measurableSet).comp_aemeasurable
        hτ.aemeasurable
    rw [lintegral_tsum hf]
    refine tsum_congr fun k ↦ ?_
    have hind : (fun ω ↦ Set.indicator {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}
        (fun _ ↦ (1 : ℝ≥0∞)) (τ ω)) = Set.indicator {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω} 1 := by
      ext ω; simp [Set.indicator_apply]
    rw [hind]; exact lintegral_indicator_one
      (hτ (Set.to_countable {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}).measurableSet)
  rw [hlin] at hne ⊢
  exact ⟨ENNReal.summable_toReal hne, ENNReal.tsum_toReal_eq fun r ↦ ne_top_of_le_ne_top hne
    (le_tsum (fun k : ℕ ↦ (samplingMeasure n) {ω | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω}) r)⟩

/-- Exact inclusion-exclusion formula for `𝔼[τ_I(G)]` when the minimal `I`-recovering sets
`𝒟_I(G) = {A_0, ..., A_{v-1}}` are pairwise disjoint:
`𝔼[τ_I(G)] = n * ∑_{∅ ≠ J ⊆ [v]} (-1)^{|J| + 1} * H_{∑_{j ∈ J} |A_j|}`. -/
theorem expectedRecoveryTime_of_minimalRecoveringSets_pairwise_disjoint
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) {I : Finset (Fin k)} (hI : I.Nonempty)
    {v : ℕ} (A : Fin v → Finset (Fin n)) (hdisj : Pairwise (Disjoint on A))
    (hD : minimalRecoveringSets G I = Finset.univ.image A) :
    expectedRecoveryTime G I = (n : ℝ) *
      ∑ J ∈ (Finset.univ : Finset (Fin v)).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card + 1) * (harmonic (∑ j ∈ J, (A j).card) : ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI; have hn : 0 < n := (Fin.pos i₀).trans_le (hG ▸ Matrix.rank_le_width G)
  have hprob : IsProbabilityMeasure (samplingMeasure n) := isProbabilityMeasure_samplingMeasure hn
  obtain ⟨A₀, hA₀, _⟩ :=
    exists_subset_mem_minimalRecoveringSets G (isRecoveringSet_univ_of_rank_eq G hG I)
  rw [hD, Finset.mem_image] at hA₀; obtain ⟨j₀, _, _⟩ := hA₀
  have hA_ne : ∀ j : Fin v, (A j).Nonempty := fun j ↦
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ not_isRecoveringSet_empty_right G ⟨i₀, hi₀⟩
      (hemp ▸ ((mem_minimalRecoveringSets G I (A j)).mp
        (hD ▸ Finset.mem_image_of_mem A (Finset.mem_univ j))).1)
  have hrec_iff : ∀ S : Finset (Fin n), IsRecoveringSet G I S ↔ ∃ j : Fin v, A j ⊆ S := by
    refine fun S ↦ ⟨fun hS ↦ ?_, fun ⟨j, hjS⟩ ↦ ((mem_minimalRecoveringSets G I (A j)).mp
      (hD ▸ Finset.mem_image_of_mem A (Finset.mem_univ j))).1.mono hjS⟩
    obtain ⟨B, hB, hBS⟩ := exists_subset_mem_minimalRecoveringSets G hS
    rw [hD, Finset.mem_image] at hB; obtain ⟨j, _, rfl⟩ := hB; exact ⟨j, hBS⟩
  let ℱ : Finset (Finset (Fin v)) := (Finset.univ : Finset (Fin v)).powerset.filter Finset.Nonempty
  have hJ_ne : ∀ J ∈ ℱ, (J.biUnion A).Nonempty := fun J hJ ↦
    let ⟨j, hj⟩ := (Finset.mem_filter.mp hJ).2; (hA_ne j).mono (Finset.subset_biUnion_of_mem A hj)
  have hemp : (∅ : Finset (Fin v)) ∈ (Finset.univ : Finset (Fin v)).powerset :=
    Finset.empty_mem_powerset _
  have hfilt : (Finset.univ : Finset (Fin v)).powerset.erase ∅ = ℱ := by
    ext J; simp only [Finset.mem_erase, Finset.mem_powerset, ℱ, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty]; tauto
  have hsum_alt : ∑ J ∈ ℱ, (-1 : ℝ) ^ (J.card + 1) = 1 := by
    have hprod : ∏ _j ∈ (Finset.univ : Finset (Fin v)), (1 - (1 : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_self 1)
    rw [Finset.prod_sub (fun _ : Fin v ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) Finset.univ] at hprod
    simp only [Finset.prod_const_one, mul_one] at hprod
    rw [← Finset.add_sum_erase _ (fun J ↦ (-1 : ℝ) ^ J.card) hemp, hfilt, Finset.card_empty,
      pow_zero] at hprod
    have hcongr : ∑ J ∈ ℱ, (-1 : ℝ) ^ (J.card + 1) = - ∑ J ∈ ℱ, (-1 : ℝ) ^ J.card := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun J _ ↦ by rw [pow_succ]; ring
    linarith
  have hprob_r : ∀ r : ℕ,
      ((samplingMeasure n) {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}).toReal =
      ∑ J ∈ ℱ, (-1 : ℝ) ^ (J.card + 1) * ((samplingMeasure n)
        {ω | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω}).toReal := fun r ↦ by
    have hpt_r : ∀ ω : ℕ → Fin n,
        Set.indicator {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω} (fun _ ↦ (1 : ℝ)) ω =
        ∑ J ∈ ℱ, (-1 : ℝ) ^ (J.card + 1) • Set.indicator
          {ω | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω}
            (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      have hL : Set.indicator {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω}
          (fun _ ↦ (1 : ℝ)) ω =
          ∏ j : Fin v, (1 - if A j ⊆ observedSet ω r then (1 : ℝ) else 0) := by
        rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq,
          succ_le_recoveryTimeENat_iff_not_isRecoveringSet G ⟨i₀, hi₀⟩ ω r, hrec_iff]; push Not
        split_ifs with h
        · exact (Finset.prod_eq_one fun j _ ↦ by simp [h j]).symm
        · push Not at h; obtain ⟨j, hj⟩ := h
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
      rw [hL, Finset.prod_sub (fun _ : Fin v ↦ (1 : ℝ))
        (fun j ↦ if A j ⊆ observedSet ω r then (1 : ℝ) else 0) Finset.univ]
      simp only [Finset.prod_const_one, mul_one]
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin v)).powerset
        (fun J ↦ (-1 : ℝ) ^ J.card * ∏ j ∈ J, if A j ⊆ observedSet ω r then (1 : ℝ) else 0) hemp,
        hfilt, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
      have hprod_J : ∀ J ∈ ℱ,
          (-1 : ℝ) ^ J.card * ∏ j ∈ J, (if A j ⊆ observedSet ω r then (1 : ℝ) else 0) =
          (-1 : ℝ) ^ J.card * (if J.biUnion A ⊆ observedSet ω r then (1 : ℝ) else 0) := by
        refine fun J _ ↦ congrArg ((-1 : ℝ) ^ J.card * ·) ?_; split_ifs with h
        · exact Finset.prod_eq_one fun j hj ↦ by simp [Finset.biUnion_subset.mp h j hj]
        · have hex : ∃ j ∈ J, ¬ (A j ⊆ observedSet ω r) := by
            by_contra hnot; push Not at hnot; exact h (Finset.biUnion_subset.mpr hnot)
          obtain ⟨j, hj, hnot⟩ := hex; exact Finset.prod_eq_zero hj (by simp [hnot])
      have hR : ∑ J ∈ ℱ, (-1 : ℝ) ^ (J.card + 1) • Set.indicator
          {ω' | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω'} (fun _ ↦ (1 : ℝ)) ω =
          (∑ J ∈ ℱ, (-1 : ℝ) ^ (J.card + 1)) + ∑ J ∈ ℱ, (-1 : ℝ) ^ J.card *
            (if J.biUnion A ⊆ observedSet ω r then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [smul_eq_mul, Set.indicator_apply]; simp only [Set.mem_ofPred_eq,
          succ_le_collectionTimeENat_iff (hJ_ne J hJ) ω r, pow_succ]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hprod_J, hR, hsum_alt]
    have hmeas_L : MeasurableSet
        {ω : ℕ → Fin n | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω} :=
      (measurable_recoveryTimeENat G I)
        (Set.to_countable {y : ℕ∞ | ((r + 1 : ℕ) : ℕ∞) ≤ y}).measurableSet
    have hmeas_R : ∀ J ∈ ℱ, MeasurableSet
        {ω : ℕ → Fin n | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω} :=
      fun J _ ↦ (measurable_collectionTimeENat (J.biUnion A))
        (Set.to_countable {y : ℕ∞ | ((r + 1 : ℕ) : ℕ∞) ≤ y}).measurableSet
    have hint_eq : ∫ x, {ω' : ℕ → Fin n | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeENat G I ω'}.indicator
        (1 : (ℕ → Fin n) → ℝ) x ∂(samplingMeasure n) =
        ∫ x, ∑ J ∈ ℱ, (-1 : ℝ) ^ (J.card + 1) •
          {ω' | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω'}.indicator
            (fun _ ↦ (1 : ℝ)) x ∂(samplingMeasure n) :=
      integral_congr_ae (Filter.Eventually.of_forall hpt_r)
    rw [← Measure.real_def, ← integral_indicator_one (μ := samplingMeasure n) hmeas_L, hint_eq,
      integral_finset_sum_aux (samplingMeasure n) ℱ (fun J x ↦ (-1 : ℝ) ^ (J.card + 1) •
        {ω' | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω'}.indicator
          (fun _ ↦ (1 : ℝ)) x)
        (fun J hJ ↦ ((integrable_const (1 : ℝ)).indicator (hmeas_R J hJ)).smul
          ((-1 : ℝ) ^ (J.card + 1)))]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hR_int : ∫ x, {ω' : ℕ → Fin n |
          ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω'}.indicator
          (fun _ ↦ (1 : ℝ)) x ∂(samplingMeasure n) =
          (samplingMeasure n).real
            {ω' | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω'} :=
        integral_indicator_one (μ := samplingMeasure n) (hmeas_R J hJ)
      rw [integral_smul, hR_int, Measure.real_def, smul_eq_mul]
  have htsum_J : ∀ J ∈ ℱ, (Summable fun r : ℕ ↦ ((samplingMeasure n)
        {ω | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω}).toReal) ∧
      (∑' r : ℕ, ((samplingMeasure n)
        {ω | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω}).toReal) =
        (n : ℝ) * (harmonic (∑ j ∈ J, (A j).card) : ℝ) := fun J _ ↦ by
    obtain ⟨hsumm, htsum⟩ := toReal_lintegral_enat_eq_tsum
      (measurable_collectionTimeENat (J.biUnion A))
      (lintegral_collectionTimeENat_ne_top (J.biUnion A))
    exact ⟨hsumm, by rw [← htsum, expected_collectionTimeENat (J.biUnion A) rfl,
      Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij]⟩
  obtain ⟨_, htsum_G⟩ := toReal_lintegral_enat_eq_tsum
    (measurable_recoveryTimeENat G I) (lintegral_recoveryTimeENat_ne_top G hG I ⟨i₀, hi₀⟩)
  rw [expectedRecoveryTime_def, htsum_G]; simp_rw [hprob_r]
  rw [Summable.tsum_finsetSum (fun J hJ ↦ (htsum_J J hJ).1.mul_left _)]
  have hcongr : ∑ J ∈ ℱ, ∑' r : ℕ, (-1 : ℝ) ^ (J.card + 1) * ((samplingMeasure n)
      {ω | ((r + 1 : ℕ) : ℕ∞) ≤ collectionTimeENat (J.biUnion A) ω}).toReal =
      ∑ J ∈ ℱ, (n : ℝ) * ((-1 : ℝ) ^ (J.card + 1) * (harmonic (∑ j ∈ J, (A j).card) : ℝ)) :=
    Finset.sum_congr rfl fun J hJ ↦ by rw [tsum_mul_left, (htsum_J J hJ).2]; ring
  rw [hcongr, ← Finset.mul_sum]

/-- Special case of `expectedRecoveryTime_of_minimalRecoveringSets_pairwise_disjoint` for a
unique minimal `I`-recovering set (`v = 1`): `𝔼[τ_I(G)] = n * H_{|A_0|}`. -/
theorem expectedRecoveryTime_of_minimalRecoveringSets_unique
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) {I : Finset (Fin k)} (hI : I.Nonempty)
    (A : Fin 1 → Finset (Fin n)) (hD : minimalRecoveringSets G I = Finset.univ.image A) :
    expectedRecoveryTime G I = (n : ℝ) * (harmonic (A 0).card : ℝ) := by
  have hdisj : Pairwise (Disjoint on A) := fun i j hij ↦ (hij (Fin.ext (by omega))).elim
  rw [expectedRecoveryTime_of_minimalRecoveringSets_pairwise_disjoint G hG hI A hdisj hD]
  have hfilt : (Finset.univ : Finset (Fin 1)).powerset.filter Finset.Nonempty =
      ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))) := by
    ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton, Finset.nonempty_iff_ne_empty]
    refine ⟨fun hne ↦ ?_, fun h ↦ h ▸ Finset.singleton_ne_empty 0⟩
    ext x; rw [Fin.eq_zero x, Finset.mem_singleton]; refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    by_contra h0; apply hne; ext y; rw [Fin.eq_zero y]; simpa using h0
  rw [hfilt, Finset.sum_singleton, Finset.card_singleton, Finset.sum_singleton]; norm_num

end DisjointMinimalRecoveringSets

end Papers.arxiv_2608_20152
