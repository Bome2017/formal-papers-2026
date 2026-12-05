module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2608_04152.Continuity
import CslibFrontier.Probability.Minimax.Value
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds and Zero-Error Expected Yao Minimax (`arXiv:2608.04152`)

Formalization of Section 4 (`Proof_direct-sum.tex`) of Daiki Suruga, *Zero-error expectation equals
amortized query complexity* (`arXiv:2608.04152`).

## Main results

* `expDistComplexity_sub_le_liminf` (`Prop_Lower-bound`): for `ε ∈ [0, 1)`,
  `D̄^μ_0(f) - ε R̄_0(f) ≤ liminf_{n → ∞} D̄^{μ^n}_ε(f^n) / n`.
* `exists_opt_expRandComplexity_zero`: attainment of `R̄_0(f)` by a zero-error randomized decision
  tree supported on trees of depth at most `Fintype.card ι`.
* `expRandComplexity_zero_eq_iSup_expDistComplexity` (`Lem_Yao_exp`): zero-error expected Yao's
  minimax theorem `R̄_0(f) = ⨆ μ, D̄^μ_0(f)`.
* `one_sub_mul_expRandComplexity_le_liminf` (`Prop_Lower-bound_R`): for `ε ∈ [0, 1)`,
  `(1 - ε) R̄_0(f) ≤ liminf_{n → ∞} R̄_ε(f^n) / n`.
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Filter Finset
open scoped Topology BigOperators

section BoundedHelpers

variable {ι Z : Type*} [Fintype ι]

/-- `n ↦ D̄^{μ^n}_ε(f^n) / n` is bounded below by `0` and above by `Fintype.card ι`. -/
theorem expDistComplexity_pow_div_mem_Icc {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X) {ε : ℝ}
    (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ expDistComplexity (powRel f n) (prodDist n μ) ε / n ∧
      expDistComplexity (powRel f n) (prodDist n μ) ε / n ≤ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    constructor
    · exact div_nonneg (expDistAbortComplexity_nonneg (hμ.prodDist n) (hf.pow n) hε le_rfl) hnR.le
    · rw [div_le_iff₀ hnR]
      have hle := expDistAbortComplexity_le_card (hμ.prodDist n) (hf.pow n) hε le_rfl
      change expDistAbortComplexity (powRel f n) (prodDist n μ) ε 0 ≤ _
      simpa [Fintype.card_prod, Nat.cast_mul, mul_comm] using hle

/-- `n ↦ R̄_ε(f^n) / n` is bounded below by `0` and above by `Fintype.card ι`. -/
theorem expRandComplexity_pow_div_mem_Icc {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ expRandComplexity (powRel f n) (powDomain X n) ε / n ∧
      expRandComplexity (powRel f n) (powDomain X n) ε / n ≤ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    constructor
    · exact div_nonneg (expRandComplexity_nonneg (powDomain_nonempty hX n) (hf.pow n) hε) hnR.le
    · rw [div_le_iff₀ hnR]
      have hle := expRandComplexity_le_card (powDomain_nonempty hX n) (hf.pow n) hε
      simpa [Fintype.card_prod, Nat.cast_mul, mul_comm] using hle

/-- `n ↦ D^{μ^n}_ε(f^n) / n` is bounded below by `0` and above by `Fintype.card ι`. -/
theorem distWorstComplexity_pow_div_mem_Icc {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X) {ε : ℝ}
    (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n ∧
      (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n ≤ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    constructor
    · positivity
    · rw [div_le_iff₀ hnR]
      have hle : (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) ≤
          (Fintype.card (Fin n × ι) : ℝ) :=
        Nat.cast_le.mpr (distWorstComplexity_le_card (hμ.prodDist n) (hf.pow n) hε)
      simpa [Fintype.card_prod, Nat.cast_mul, mul_comm] using hle

/-- `n ↦ R_ε(f^n) / n` is bounded below by `0` and above by `Fintype.card ι`. -/
theorem randWorstComplexity_pow_div_mem_Icc {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n ∧
      (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n ≤ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    constructor
    · positivity
    · rw [div_le_iff₀ hnR]
      have hle : (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) ≤
          (Fintype.card (Fin n × ι) : ℝ) :=
        Nat.cast_le.mpr (randWorstComplexity_le_card (powDomain_nonempty hX n) (hf.pow n) hε)
      simpa [Fintype.card_prod, Nat.cast_mul, mul_comm] using hle

/-- Boundedness of any real sequence taking values in `[0, C]`. -/
theorem isBoundedUnder_of_mem_Icc {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, 0 ≤ u n ∧ u n ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsBoundedUnder (· ≥ ·) atTop u :=
  ⟨⟨C, eventually_map.mpr (Eventually.of_forall fun n ↦ (h n).2)⟩,
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ (h n).1)⟩⟩

/-- If `a n → L` and `a n ≤ b n` eventually (with `b` bounded above), then `L ≤ liminf b atTop`. -/
theorem le_liminf_of_tendsto_le {a b : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hle : ∀ᶠ n in atTop, a n ≤ b n) (hb' : IsBoundedUnder (· ≤ ·) atTop b) :
    L ≤ liminf b atTop := by
  have ha_ge : IsBoundedUnder (· ≥ ·) atTop a := ha.isBoundedUnder_ge
  rw [← ha.liminf_eq]
  exact liminf_le_liminf hle ha_ge hb'.isCoboundedUnder_ge

end BoundedHelpers

/-! ### Proposition `Prop_Lower-bound`: Per-distribution direct-sum lower bound -/

section DistLowerBound

variable {ι Z : Type*} [Finite ι]

/-- Pointwise decomposition of global failure into the first failing coordinate. -/
private theorem sum_firstFail_indicator {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∑ i : Fin n, if (¬ P i ∧ ∀ j : Fin n, j < i → P j) then (1 : ℝ) else 0) =
      if (∀ i : Fin n, P i) then 0 else 1 := by
  by_cases hall : ∀ i : Fin n, P i
  · rw [ite_eq_left hall]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  · rw [ite_eq_right hall]
    have hne : (Finset.univ.filter fun i : Fin n ↦ ¬ P i).Nonempty := by
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := (Finset.univ.filter fun i : Fin n ↦ ¬ P i).min' hne
    have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ ¬ P i := Finset.min'_mem _ hne
    have hi₀_fail : ¬ P i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_first : ∀ j : Fin n, j < i₀ → P j := by
      intro j hj
      by_contra hnj
      have hle : i₀ ≤ j := Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩)
      exact (not_le_of_gt hj) hle
    rw [Finset.sum_eq_single i₀]
    · exact ite_eq_left ⟨hi₀_fail, hi₀_first⟩
    · intro i _ hne'
      have hfalse : ¬ (¬ P i ∧ ∀ j : Fin n, j < i → P j) := by
        rintro ⟨hni, hprev⟩
        have hlt : i₀ < i :=
          lt_of_le_of_ne (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩))
            hne'.symm
        exact hi₀_fail (hprev i₀ hlt)
      simp [hfalse]
    · intro h
      exact absurd (Finset.mem_univ i₀) h

/-- Single-step coordinate embedding inequality for `n ≥ 1` and `β > 1`: there is a coordinate
`i*` yielding an algorithm in `[f, μ, α ε / n, ε]` of cost at most `β (D̄^{μ^n}_ε(f^n) + 1) / n`. -/
private theorem single_step_lower_bound {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 1 < β) {n : ℕ} (hn : 0 < n) :
    expDistComplexity f μ ((2 * β / (β - 1)) * ε / n) - ε * expRandComplexity f X 0 ≤
      β * (expDistComplexity (powRel f n) (prodDist n μ) ε + 1) / n := by
  classical
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let α : ℝ := 2 * β / (β - 1)
  have hβsub : 0 < β - 1 := sub_pos.mpr hβ
  have hα_pos : 0 < α := div_pos (by positivity) hβsub
  have hα_inv_add : 1 / α + 1 / β < 1 := by
    have hcalc : 1 / α + 1 / β = (β + 1) / (2 * β) := by
      dsimp only [α]
      field_simp [hβsub.ne', (zero_lt_one.trans hβ).ne']
      ring
    rw [hcalc, div_lt_one (by linarith)]
    linarith
  obtain ⟨A, hA, hcA⟩ := exists_validDist_cost_lt (hμ.prodDist n) (hf.pow n) hε one_pos
  -- Coordinatewise first-error probability and expected block query cost.
  let errAt : Fin n → ℝ := fun i ↦
    (prodDist n μ).weights.sum fun y w ↦
      w * (A.weights.sum fun T v ↦
        v * if (¬ f (block y i) (T.eval y i) ∧ ∀ j : Fin n, j < i → f (block y j) (T.eval y j))
          then 1 else 0)
  let costAt : Fin n → ℝ := fun i ↦
    (prodDist n μ).weights.sum fun y w ↦
      w * (A.weights.sum fun T v ↦ v * (blockCost i T y : ℝ))
  have herr_nonneg : ∀ i, 0 ≤ errAt i := fun i ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ((prodDist n μ).weights_nonneg y)
      (Finset.sum_nonneg fun T _ ↦ mul_nonneg (A.weights_nonneg T) (by split_ifs <;> norm_num))
  have hcost_nonneg : ∀ i, 0 ≤ costAt i := fun i ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ((prodDist n μ).weights_nonneg y)
      (Finset.sum_nonneg fun T _ ↦ mul_nonneg (A.weights_nonneg T) (Nat.cast_nonneg _))
  have hsum_err : ∑ i : Fin n, errAt i = distRelErrorProb A (prodDist n μ) (powRel f n) := by
    simp only [errAt, distRelErrorProb_eq_sum, relErrorProb_eq_sum, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hpull : ∑ i : Fin n, (prodDist n μ).weights y * (A.weights T *
        (if ¬ f (block y i) (T.eval y i) ∧ ∀ j : Fin n, j < i → f (block y j) (T.eval y j)
          then (1 : ℝ) else 0)) =
        (prodDist n μ).weights y * (A.weights T *
          ∑ i : Fin n, if ¬ f (block y i) (T.eval y i) ∧
            ∀ j : Fin n, j < i → f (block y j) (T.eval y j) then (1 : ℝ) else 0) := by
      simp only [Finset.mul_sum]
    rw [hpull, sum_firstFail_indicator (fun i ↦ f (block y i) (T.eval y i))]
    by_cases hpow : powRel f n y (T.eval y)
    · have hpow' : ∀ i : Fin n, f (block y i) (T.eval y i) := hpow
      rw [ite_eq_left hpow', ite_eq_left hpow]
    · have hpow' : ¬ ∀ i : Fin n, f (block y i) (T.eval y i) := hpow
      rw [ite_eq_right hpow', ite_eq_right hpow]
  have hsum_cost : ∑ i : Fin n, costAt i = distExpectedCost A (prodDist n μ) := by
    simp only [costAt, distExpectedCost_eq_sum, RandomizedDecisionTree.expectedCost_eq_sum,
      Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hpull : ∑ i : Fin n, (prodDist n μ).weights y * (A.weights T * (blockCost i T y : ℝ)) =
        (prodDist n μ).weights y * (A.weights T * ∑ i : Fin n, (blockCost i T y : ℝ)) := by
      simp only [Finset.mul_sum]
    rw [hpull, ← Nat.cast_sum, sum_blockCost_eq_cost]
  -- Markov counting: find a coordinate `iStar` good for both error and cost.
  let bad₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ α * ε / n < errAt i
  let bad₂ : Finset (Fin n) := Finset.univ.filter fun i ↦
    β * distExpectedCost A (prodDist n μ) / n < costAt i
  have hbad₁_lt : (bad₁.card : ℝ) < n / α := by
    rcases bad₁.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact div_pos hnR hα_pos
    · have hsum_lt : (bad₁.card : ℝ) * (α * ε / n) < ∑ i ∈ bad₁, errAt i := by
        calc (bad₁.card : ℝ) * (α * ε / n)
            = ∑ _i ∈ bad₁, (α * ε / n) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ i ∈ bad₁, errAt i :=
              Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hle_eps : ∑ i ∈ bad₁, errAt i ≤ ε :=
        (Finset.sum_le_univ_sum_of_nonneg herr_nonneg).trans (hsum_err.le.trans hA)
      have hε_pos : 0 < ε := by
        obtain ⟨i, hi⟩ := hne
        have hlt := (Finset.mem_filter.mp hi).2
        have hle := (Finset.single_le_sum (fun j _ ↦ herr_nonneg j) (Finset.mem_univ i)).trans
          (hsum_err.le.trans hA)
        by_contra! hε0
        have : ε = 0 := le_antisymm hε0 hε
        subst this
        simp at hlt hle
        linarith
      have hstrict : (bad₁.card : ℝ) * (α * ε / n) < ε := hsum_lt.trans_le hle_eps
      rw [lt_div_iff₀ hα_pos]
      have hmul : (bad₁.card : ℝ) * α * (ε / n) < n * (ε / n) := by
        calc (bad₁.card : ℝ) * α * (ε / n)
            = (bad₁.card : ℝ) * (α * ε / n) := by ring
          _ < ε := hstrict
          _ = n * (ε / n) := by field_simp [hnR.ne']
      exact lt_of_mul_lt_mul_right hmul (div_nonneg hε_pos.le hnR.le)
  have hbad₂_lt : (bad₂.card : ℝ) < n / β := by
    rcases bad₂.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact div_pos hnR (zero_lt_one.trans hβ)
    · have hsum_lt : (bad₂.card : ℝ) * (β * distExpectedCost A (prodDist n μ) / n) <
          ∑ i ∈ bad₂, costAt i := by
        calc (bad₂.card : ℝ) * (β * distExpectedCost A (prodDist n μ) / n)
            = ∑ _i ∈ bad₂, (β * distExpectedCost A (prodDist n μ) / n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ i ∈ bad₂, costAt i :=
              Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hle_E : ∑ i ∈ bad₂, costAt i ≤ distExpectedCost A (prodDist n μ) :=
        (Finset.sum_le_univ_sum_of_nonneg hcost_nonneg).trans hsum_cost.le
      have hE_pos : 0 < distExpectedCost A (prodDist n μ) := by
        obtain ⟨i, hi⟩ := hne
        have hlt := (Finset.mem_filter.mp hi).2
        have hle := (Finset.single_le_sum (fun j _ ↦ hcost_nonneg j) (Finset.mem_univ i)).trans
          hsum_cost.le
        by_contra! hE0
        have : distExpectedCost A (prodDist n μ) = 0 :=
          le_antisymm hE0 (distExpectedCost_nonneg A (prodDist n μ))
        rw [this] at hlt hle
        simp at hlt hle
        linarith
      have hstrict := hsum_lt.trans_le hle_E
      rw [lt_div_iff₀ (zero_lt_one.trans hβ)]
      have hmul : (bad₂.card : ℝ) * β * (distExpectedCost A (prodDist n μ) / n) <
          n * (distExpectedCost A (prodDist n μ) / n) := by
        calc (bad₂.card : ℝ) * β * (distExpectedCost A (prodDist n μ) / n)
            = (bad₂.card : ℝ) * (β * distExpectedCost A (prodDist n μ) / n) := by ring
          _ < distExpectedCost A (prodDist n μ) := hstrict
          _ = n * (distExpectedCost A (prodDist n μ) / n) := by field_simp [hnR.ne']
      exact lt_of_mul_lt_mul_right hmul (div_nonneg hE_pos.le hnR.le)
  have hex_good : ∃ iStar : Fin n, iStar ∉ bad₁ ∧ iStar ∉ bad₂ := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ bad₁ ∪ bad₂ := by
      intro i _
      by_cases h1 : i ∈ bad₁
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hall i h1)
    have hcard : (n : ℝ) ≤ (bad₁.card : ℝ) + (bad₂.card : ℝ) := by
      have hle : n ≤ (bad₁ ∪ bad₂).card := by
        simpa [Fintype.card_fin] using Finset.card_le_card hsub
      exact_mod_cast hle.trans (Finset.card_union_le bad₁ bad₂)
    have hsum_lt : (bad₁.card : ℝ) + (bad₂.card : ℝ) < n := by
      calc (bad₁.card : ℝ) + (bad₂.card : ℝ) < n / α + n / β := add_lt_add hbad₁_lt hbad₂_lt
        _ = n * (1 / α + 1 / β) := by ring
        _ < n * 1 := mul_lt_mul_of_pos_left hα_inv_add hnR
        _ = n := mul_one _
    linarith
  obtain ⟨iStar, hi₁, hi₂⟩ := hex_good
  have hiStar_err : errAt iStar ≤ α * ε / n := by
    simpa [bad₁] using hi₁
  have hiStar_cost : costAt iStar ≤ β * distExpectedCost A (prodDist n μ) / n := by
    simpa [bad₂] using hi₂
  -- Construct single-copy algorithm `Anew` embedding input `x` at coordinate `iStar`.
  let Anew : RandomizedDecisionTree ι (Option Z) :=
    (simplexProd (iidSimplex n μ) A).map fun p ↦ embedCoordAbort f iStar p.1 p.2
  -- Key update-invariance identity for `Anew` expectations.
  have hupdate (φ : (Fin n × ι → Bool) → DecisionTree (Fin n × ι) (Fin n → Z) → ℝ) :
      (μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
        v * φ (unblock (Function.update p.1 iStar x)) p.2)) =
      (prodDist n μ).weights.sum fun y w ↦ w * (A.weights.sum fun T v ↦ v * φ y T) := by
    have hinner (x : ι → Bool) :
        ((simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
          v * φ (unblock (Function.update p.1 iStar x)) p.2) =
        (iidSimplex n μ).weights.sum fun z u ↦
          u * (A.weights.sum fun T v ↦ v * φ (unblock (Function.update z iStar x)) T) :=
      sum_weights_simplexProd (iidSimplex n μ) A fun p ↦
        φ (unblock (Function.update p.1 iStar x)) p.2
    have hswap : (μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) A).weights.sum
        fun p v ↦ v * φ (unblock (Function.update p.1 iStar x)) p.2)) =
        (iidSimplex n μ).weights.sum fun z u ↦
          u * (μ.weights.sum fun x w ↦ w * (A.weights.sum fun T v ↦
            v * φ (unblock (Function.update z iStar x)) T)) := by
      calc (μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) A).weights.sum
              fun p v ↦ v * φ (unblock (Function.update p.1 iStar x)) p.2))
          = ∑ x ∈ μ.weights.support, μ.weights x *
              ∑ z ∈ (iidSimplex n μ).weights.support, (iidSimplex n μ).weights z *
                (A.weights.sum fun T v ↦ v * φ (unblock (Function.update z iStar x)) T) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only
            rw [hinner x]; rfl
        _ = ∑ z ∈ (iidSimplex n μ).weights.support, (iidSimplex n μ).weights z *
              ∑ x ∈ μ.weights.support, μ.weights x *
                (A.weights.sum fun T v ↦ v * φ (unblock (Function.update z iStar x)) T) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hswap, sum_weights_iidSimplex_update μ iStar
      (fun y ↦ A.weights.sum fun T v ↦ v * φ (unblock y) T), sum_weights_prodDist]
  -- Distributional error of `Anew` equals `errAt iStar ≤ α ε / n`.
  have hAnew_err : distAbortErrorProb Anew μ f ≤ α * ε / n := by
    have heq : distAbortErrorProb Anew μ f = errAt iStar := by
      rw [distAbortErrorProb_eq_sum]
      have hpt : ∀ x : ι → Bool, abortErrorProb Anew f x =
          (simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
            v * if (¬ f (block (unblock (Function.update p.1 iStar x)) iStar)
                (p.2.eval (unblock (Function.update p.1 iStar x)) iStar) ∧
                ∀ j : Fin n, j < iStar →
                  f (block (unblock (Function.update p.1 iStar x)) j)
                    (p.2.eval (unblock (Function.update p.1 iStar x)) j))
              then 1 else 0 := fun x ↦ by
        rw [abortErrorProb_eq_sum]
        dsimp only [Anew]
        rw [sum_weights_map]
        refine Finsupp.sum_congr fun p _ ↦
          congrArg ((simplexProd (iidSimplex n μ) A).weights p * ·) ?_
        rw [eval_embedCoordAbort]
        have hprev : (∀ j : Fin n, j < iStar →
            f (p.1 j) (p.2.eval (unblock (Function.update p.1 iStar x)) j)) ↔
            (∀ j : Fin n, j < iStar →
              f (block (unblock (Function.update p.1 iStar x)) j)
                (p.2.eval (unblock (Function.update p.1 iStar x)) j)) := by
          refine forall₂_congr fun j hj ↦ ?_
          rw [block_unblock, Function.update_of_ne (ne_of_lt hj)]
        have hself : block (unblock (Function.update p.1 iStar x)) iStar = x := by
          rw [block_unblock, Function.update_self]
        rw [hself]
        by_cases hp : ∀ j : Fin n, j < iStar →
            f (p.1 j) (p.2.eval (unblock (Function.update p.1 iStar x)) j)
        · have hp' := hprev.mp hp
          rw [ite_eq_left hp]
          dsimp only
          by_cases hf' : f x (p.2.eval (unblock (Function.update p.1 iStar x)) iStar)
          · rw [ite_eq_left hf', ite_eq_right (fun h ↦ h.1 hf')]
          · rw [ite_eq_right hf', ite_eq_left ⟨hf', hp'⟩]
        · have hp' : ¬ ∀ j : Fin n, j < iStar →
              f (block (unblock (Function.update p.1 iStar x)) j)
                (p.2.eval (unblock (Function.update p.1 iStar x)) j) := fun h ↦ hp (hprev.mpr h)
          rw [ite_eq_right hp]
          dsimp only
          rw [ite_eq_right (fun h ↦ hp' h.2)]
      calc (μ.weights.sum fun x w ↦ w * abortErrorProb Anew f x)
          = μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
              v * if (¬ f (block (unblock (Function.update p.1 iStar x)) iStar)
                  (p.2.eval (unblock (Function.update p.1 iStar x)) iStar) ∧
                  ∀ j : Fin n, j < iStar →
                    f (block (unblock (Function.update p.1 iStar x)) j)
                      (p.2.eval (unblock (Function.update p.1 iStar x)) j))
                then 1 else 0) :=
            Finsupp.sum_congr fun x _ ↦ congrArg (μ.weights x * ·) (hpt x)
        _ = errAt iStar := hupdate fun y T ↦
              if ¬ f (block y iStar) (T.eval y iStar) ∧
                ∀ j : Fin n, j < iStar → f (block y j) (T.eval y j) then 1 else 0
    exact heq.le.trans hiStar_err
  -- Abort probability of `Anew` is at most global error `≤ ε`.
  have hAnew_ab : distAbortProb Anew μ ≤ ε := by
    have hpt : ∀ x : ι → Bool, abortProb Anew x =
        (simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
          v * if ¬ (∀ j : Fin n, j < iStar →
              f (block (unblock (Function.update p.1 iStar x)) j)
                (p.2.eval (unblock (Function.update p.1 iStar x)) j))
            then 1 else 0 := fun x ↦ by
      rw [abortProb_eq_sum]
      dsimp only [Anew]
      rw [sum_weights_map]
      refine Finsupp.sum_congr fun p _ ↦
        congrArg ((simplexProd (iidSimplex n μ) A).weights p * ·) ?_
      rw [eval_embedCoordAbort]
      have hprev : (∀ j : Fin n, j < iStar →
          f (p.1 j) (p.2.eval (unblock (Function.update p.1 iStar x)) j)) ↔
          (∀ j : Fin n, j < iStar →
            f (block (unblock (Function.update p.1 iStar x)) j)
              (p.2.eval (unblock (Function.update p.1 iStar x)) j)) := by
        refine forall₂_congr fun j hj ↦ ?_
        rw [block_unblock, Function.update_of_ne (ne_of_lt hj)]
      by_cases hp : ∀ j : Fin n, j < iStar →
          f (p.1 j) (p.2.eval (unblock (Function.update p.1 iStar x)) j)
      · rw [ite_eq_left hp, ite_eq_right (Option.some_ne_none _),
          ite_eq_right (not_not.mpr (hprev.mp hp))]
      · rw [ite_eq_right hp, ite_eq_left rfl,
          ite_eq_left (fun h ↦ hp (hprev.mpr h))]
    have heq : distAbortProb Anew μ =
        (prodDist n μ).weights.sum fun y w ↦ w * (A.weights.sum fun T v ↦
          v * if ¬ (∀ j : Fin n, j < iStar → f (block y j) (T.eval y j)) then 1 else 0) := by
      rw [distAbortProb_eq_sum]
      calc (μ.weights.sum fun x w ↦ w * abortProb Anew x)
          = μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
              v * if ¬ (∀ j : Fin n, j < iStar →
                f (block (unblock (Function.update p.1 iStar x)) j)
                  (p.2.eval (unblock (Function.update p.1 iStar x)) j)) then 1 else 0) :=
            Finsupp.sum_congr fun x _ ↦ congrArg (μ.weights x * ·) (hpt x)
        _ = _ := hupdate fun y T ↦
              if ¬ (∀ j : Fin n, j < iStar → f (block y j) (T.eval y j)) then 1 else 0
    rw [heq]
    calc ((prodDist n μ).weights.sum fun y w ↦ w * (A.weights.sum fun T v ↦
            v * if ¬ (∀ j : Fin n, j < iStar → f (block y j) (T.eval y j)) then 1 else 0))
        ≤ distRelErrorProb A (prodDist n μ) (powRel f n) := by
          rw [distRelErrorProb_eq_sum]
          refine Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left ?_ ((prodDist n μ).weights_nonneg y)
          rw [relErrorProb_eq_sum]
          refine Finset.sum_le_sum fun T _ ↦
            mul_le_mul_of_nonneg_left ?_ (A.weights_nonneg T)
          by_cases hpow : powRel f n y (T.eval y)
          · have hprev : ∀ j : Fin n, j < iStar → f (block y j) (T.eval y j) :=
              fun j _ ↦ hpow j
            rw [ite_eq_right (not_not.mpr hprev), ite_eq_left hpow]
          · rw [ite_eq_right hpow]
            split_ifs <;> norm_num
      _ ≤ ε := hA
  -- Expected cost of `Anew` equals `costAt iStar ≤ β * E[|A|] / n`.
  have hAnew_cost : distExpectedCost Anew μ ≤
      β * (expDistComplexity (powRel f n) (prodDist n μ) ε + 1) / n := by
    have heq : distExpectedCost Anew μ = costAt iStar := by
      rw [distExpectedCost_eq_sum]
      have hpt : ∀ x : ι → Bool, Anew.expectedCost x =
          (simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
            v * (blockCost iStar p.2 (unblock (Function.update p.1 iStar x)) : ℝ) := fun x ↦ by
        rw [RandomizedDecisionTree.expectedCost_eq_sum]
        dsimp only [Anew]
        rw [sum_weights_map]
        refine Finsupp.sum_congr fun p _ ↦ ?_
        rw [cost_embedCoordAbort]
      calc (μ.weights.sum fun x w ↦ w * Anew.expectedCost x)
          = μ.weights.sum fun x w ↦ w * ((simplexProd (iidSimplex n μ) A).weights.sum fun p v ↦
              v * (blockCost iStar p.2 (unblock (Function.update p.1 iStar x)) : ℝ)) :=
            Finsupp.sum_congr fun x _ ↦ congrArg (μ.weights x * ·) (hpt x)
        _ = costAt iStar := hupdate fun y T ↦ (blockCost iStar T y : ℝ)
    rw [heq]
    calc costAt iStar ≤ β * distExpectedCost A (prodDist n μ) / n := hiStar_cost
      _ ≤ β * (expDistComplexity (powRel f n) (prodDist n μ) ε + 1) / n := by
          gcongr
  -- Combine with `Lem_abort`.
  have hαε_nonneg : 0 ≤ α * ε / n := div_nonneg (mul_nonneg hα_pos.le hε) hnR.le
  calc expDistComplexity f μ (α * ε / n) - ε * expRandComplexity f X 0
      ≤ expDistAbortComplexity f μ (α * ε / n) ε :=
        expDistComplexity_sub_le_expDistAbortComplexity hμ hf hαε_nonneg hε
    _ ≤ distExpectedCost Anew μ := expDistAbortComplexity_le ⟨hAnew_err, hAnew_ab⟩
    _ ≤ β * (expDistComplexity (powRel f n) (prodDist n μ) ε + 1) / n := hAnew_cost

/-- **Proposition (`Prop_Lower-bound`, `Proof_direct-sum.tex:10-15`):**
for any total relation `f` on `X`, distribution `μ` supported on `X`, and `ε ∈ [0, 1)`,
`D̄^μ_0(f) - ε R̄_0(f) ≤ liminf_{n → ∞} D̄^{μ^n}_ε(f^n) / n`. -/
theorem expDistComplexity_sub_le_liminf {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    expDistComplexity f μ 0 - ε * expRandComplexity f X 0 ≤
      liminf (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop := by
  have := Fintype.ofFinite ι
  let u : ℕ → ℝ := fun n ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n
  obtain ⟨hu_le, hu_ge⟩ := isBoundedUnder_of_mem_Icc (expDistComplexity_pow_div_mem_Icc hμ hf hε0)
  have hlim_nonneg : 0 ≤ liminf u atTop := by
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    exact le_liminf_of_tendsto_le h0
      (Eventually.of_forall fun n ↦ (expDistComplexity_pow_div_mem_Icc hμ hf hε0 n).1) hu_le
  -- Show `LHS ≤ β * liminf u` for every `β > 1`, then let `β ↘ 1`.
  have hbeta : ∀ β : ℝ, 1 < β →
      expDistComplexity f μ 0 - ε * expRandComplexity f X 0 ≤ β * liminf u atTop := by
    intro β hβ
    let α : ℝ := 2 * β / (β - 1)
    have hα_pos : 0 < α := div_pos (by positivity) (sub_pos.mpr hβ)
    let a : ℕ → ℝ := fun n ↦ expDistComplexity f μ (α * ε / n) - ε * expRandComplexity f X 0 - β / n
    have ha_tendsto : Tendsto a atTop
        (𝓝 (expDistComplexity f μ 0 - ε * expRandComplexity f X 0)) := by
      have harg : Tendsto (fun n : ℕ ↦ α * ε / (n : ℝ)) atTop (𝓝[≥] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg hα_pos.le hε0)
          (Nat.cast_nonneg n)⟩
        simpa [div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (α * ε)
      have hcont : Tendsto (fun n : ℕ ↦ expDistComplexity f μ (α * ε / (n : ℝ))) atTop
          (𝓝 (expDistComplexity f μ 0)) :=
        (tendsto_expDistAbortComplexity_zero hμ hf le_rfl).comp harg
      have hβdiv : Tendsto (fun n : ℕ ↦ β / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul β
      simpa only [a, sub_zero] using (hcont.sub tendsto_const_nhds).sub hβdiv
    have hle_ev : ∀ᶠ n : ℕ in atTop, a n ≤ β * u n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hstep := single_step_lower_bound hμ hf hε0 hβ hn
      dsimp only [a, u, α] at hstep ⊢
      have hrew : β * (expDistComplexity (powRel f n) (prodDist n μ) ε + 1) / (n : ℝ) =
          β * (expDistComplexity (powRel f n) (prodDist n μ) ε / (n : ℝ)) + β / (n : ℝ) := by
        ring
      linarith
    have hβu_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ β * u n) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
        mul_nonneg (zero_lt_one.trans hβ).le (expDistComplexity_pow_div_mem_Icc hμ hf hε0 n).1)⟩
    have hβu_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ β * u n) :=
      ⟨β * Fintype.card ι, eventually_map.mpr (Eventually.of_forall fun n ↦
        mul_le_mul_of_nonneg_left (expDistComplexity_pow_div_mem_Icc hμ hf hε0 n).2
          (zero_lt_one.trans hβ).le)⟩
    have h1 := le_liminf_of_tendsto_le ha_tendsto hle_ev hβu_le
    -- `liminf (β * u n) ≤ β * liminf u` via `liminf u ≤ liminf (β * u) / β` or monotonicity.
    have hlim_mul : liminf (fun n ↦ β * u n) atTop = β * liminf u atTop := by
      have hpos : 0 < β := zero_lt_one.trans hβ
      have hle1 : liminf (fun n ↦ β * u n) atTop ≤ β * liminf u atTop := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        -- Frequently `u n < liminf u + δ / β`, hence `β * u n < β * liminf u + δ`.
        have hfreq : ∃ᶠ n in atTop, u n < liminf u atTop + δ / β :=
          frequently_lt_of_liminf_lt hu_le.isCoboundedUnder_ge
            (lt_add_of_pos_right _ (div_pos hδ hpos))
        have hfreq' : ∃ᶠ n in atTop, β * u n ≤ β * liminf u atTop + δ := by
          refine hfreq.mono fun n hn ↦ ?_
          have := mul_lt_mul_of_pos_left hn hpos
          rw [mul_add, mul_div_cancel₀ _ hpos.ne'] at this
          exact this.le
        exact liminf_le_of_frequently_le hfreq' hβu_ge
      have hle2 : β * liminf u atTop ≤ liminf (fun n ↦ β * u n) atTop := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hev : ∀ᶠ n in atTop, liminf u atTop - δ / β < u n :=
          eventually_lt_of_lt_liminf (sub_lt_self _ (div_pos hδ hpos)) hu_ge
        have hev' : ∀ᶠ n in atTop, β * liminf u atTop - δ ≤ β * u n := by
          refine hev.mono fun n hn ↦ ?_
          have := mul_lt_mul_of_pos_left hn hpos
          rw [mul_sub, mul_div_cancel₀ _ hpos.ne'] at this
          exact this.le
        have := le_liminf_of_le hβu_le.isCoboundedUnder_ge hev'
        linarith
      exact le_antisymm hle1 hle2
    rwa [hlim_mul] at h1
  -- Let `β ↘ 1`.
  have _ := hε1
  by_contra! hlt
  set gap := (expDistComplexity f μ 0 - ε * expRandComplexity f X 0) - liminf u atTop
  have hgap : 0 < gap := sub_pos.mpr hlt
  let β : ℝ := 1 + gap / (2 * (liminf u atTop + 1))
  have hβ : 1 < β := by
    dsimp only [β]
    have : 0 < liminf u atTop + 1 := by linarith
    have : 0 < gap / (2 * (liminf u atTop + 1)) := div_pos hgap (by positivity)
    linarith
  have hspec := hbeta β hβ
  have hmul : (gap / (2 * (liminf u atTop + 1))) * liminf u atTop ≤ gap / 2 := by
    have hpos : 0 < liminf u atTop + 1 := by linarith
    have hfrac : liminf u atTop / (liminf u atTop + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    calc (gap / (2 * (liminf u atTop + 1))) * liminf u atTop
        = (gap / 2) * (liminf u atTop / (liminf u atTop + 1)) := by field_simp
      _ ≤ (gap / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = gap / 2 := mul_one _
  dsimp only [β] at hspec
  linarith

end DistLowerBound

/-! ### Lemma `Lem_Yao_exp` and Proposition `Prop_Lower-bound_R` -/

section YaoAndRandLowerBound

variable {ι Z : Type*}

/-- **Attainment of zero-error expected randomized complexity and minimax value:**
for any total relation `f` on nonempty `X` (with finite `ι` and `Z`), there exists a zero-error
randomized decision tree `A*` supported on depth-`≤ card ι` trees achieving
`max_{x ∈ X} E[|A*(x)|] ≤ R̄_0(f)`, and for every `γ > 0` there exists a distribution `μ`
supported on `X` with `R̄_0(f) - γ < D̄^μ_0(f)`. -/
theorem exists_opt_expRandComplexity_zero_and_hard_dist [Fintype ι] [Finite Z]
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X) :
    (∃ A : RandomizedDecisionTree ι Z, ValidRand A f X 0 ∧
      (∀ t ∈ A.weights.support, t.depth ≤ Fintype.card ι) ∧
      ∀ x ∈ X, A.expectedCost x ≤ expRandComplexity f X 0) ∧
    (∀ γ : ℝ, 0 < γ → ∃ μ : StdSimplex ℝ (ι → Bool), SupportedOn μ X ∧
      expRandComplexity f X 0 - γ < expDistComplexity f μ 0) := by
  classical
  let T₀ := {t : {t : DecisionTree ι Z // t.depth ≤ Fintype.card ι} //
    ∀ x ∈ X, f x (t.1.eval x)}
  have : Finite T₀ := by
    have := finite_decisionTree_depth_le (ι := ι) (β := Z) (Fintype.card ι)
    exact Subtype.finite
  have := Fintype.ofFinite T₀
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_det_zero_error hX hf
  have : Nonempty T₀ := ⟨⟨⟨t₀, hd₀⟩, ht₀⟩⟩
  let XSub := {x : ι → Bool // x ∈ X}
  have := Fintype.ofFinite XSub
  have : Nonempty XSub := hX.to_subtype
  -- Apply von Neumann's minimax theorem to the finite cost game `M t x = t.cost x`.
  let M : T₀ → XSub → ℝ := fun t x ↦ (t.1.1.cost x.1 : ℝ)
  obtain ⟨v, ⟨p, hp⟩, q, hq⟩ := Probability.exists_isMinimaxValue M
  let Astar : RandomizedDecisionTree ι Z := p.map fun t : T₀ ↦ t.1.1
  have hAstar_valid : ValidRand Astar f X 0 := by
    intro x hx
    rw [relErrorProb_eq_sum]
    dsimp only [Astar]
    rw [sum_weights_map]
    have h0 : (p.weights.sum fun t w ↦ w * if f x (t.1.1.eval x) then (0 : ℝ) else 1) = 0 := by
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun t _ ↦ by simp [t.2 x hx]
    exact h0.le
  have hAstar_depth : ∀ t ∈ Astar.weights.support, t.depth ≤ Fintype.card ι := by
    intro t ht
    obtain ⟨t', _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact t'.1.2
  have hAstar_cost : ∀ x ∈ X, Astar.expectedCost x ≤ v := by
    intro x hx
    rw [RandomizedDecisionTree.expectedCost_eq_sum]
    dsimp only [Astar]
    rw [sum_weights_map, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    exact hp ⟨x, hx⟩
  have hR_le_v : expRandComplexity f X 0 ≤ v := expRandComplexity_le hX hAstar_valid hAstar_cost
  -- Build full-support perturbations `μ_θ = (1 - θ) μ* + θ uni_X` to show `v ≤ sup_μ D̄^μ_0(f)`.
  let μstar : StdSimplex ℝ (ι → Bool) := ofSubtypeSimplex q
  have hμstar : SupportedOn μstar X := supportedOn_ofSubtypeSimplex q
  let Xfin : Finset (ι → Bool) := Finset.univ.filter (· ∈ X)
  have hXfin_ne : Xfin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  let uni : StdSimplex ℝ (ι → Bool) := uniformFinset Xfin hXfin_ne
  have huni_supp : SupportedOn uni X := by
    intro x hx
    rw [uniformFinset_support] at hx
    exact (Finset.mem_filter.mp hx).2
  have htheta : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ μ : StdSimplex ℝ (ι → Bool), SupportedOn μ X ∧ (1 - θ) * v ≤ expDistComplexity f μ 0 := by
    intro θ hθ0 hθ1
    let μθ := simplexMix μstar uni (sub_nonneg.mpr hθ1.le) (by linarith)
    have hμθ_supp : SupportedOn μθ X := by
      intro x hx
      rcases mem_support_simplexMix hx with h1 | h2
      · exact hμstar x h1
      · exact huni_supp x h2
    have hμθ_full : ∀ x ∈ X, x ∈ μθ.weights.support := by
      intro x hx
      rw [Finsupp.mem_support_iff, weights_simplexMix_apply]
      have hx_mem : x ∈ Xfin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      have hpos_uni : 0 < uni.weights x := by
        rw [uniformFinset_weights, ite_eq_left hx_mem]
        exact inv_pos.mpr (Nat.cast_pos.mpr hXfin_ne.card_pos)
      have h1 : 0 ≤ (1 - θ) * μstar.weights x :=
        mul_nonneg (sub_nonneg.mpr hθ1.le) (μstar.weights_nonneg x)
      have h2 : 0 < (1 - (1 - θ)) * uni.weights x := by
        have : 1 - (1 - θ) = θ := by ring
        rw [this]
        exact mul_pos hθ0 hpos_uni
      linarith
    obtain ⟨t, ht_err, _, ht_eq⟩ := exists_det_eq_expDistComplexity_zero hμθ_supp hf
    have ht_zero : ∀ x ∈ X, f x (t.eval x) := by
      intro x hx
      have hsum : ∑ y ∈ μθ.weights.support,
          μθ.weights y * (if f y (t.eval y) then (0 : ℝ) else 1) = 0 := by
        simpa [detRelErrorProb_eq_sum, Finsupp.sum] using ht_err
      rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (μθ.weights_nonneg y) (by split_ifs <;> norm_num)] at hsum
      have hx_in := hμθ_full x hx
      have hzero := (mul_eq_zero.mp (hsum x hx_in)).resolve_left (Finsupp.mem_support_iff.mp hx_in)
      by_contra hnf
      simp [hnf] at hzero
    let tp : T₀ := ⟨⟨prune t, depth_prune_le_card t⟩, fun x hx ↦ by
      rw [eval_prune]; exact ht_zero x hx⟩
    have htp_cost_star : v ≤ (prune t).distributionalCost μstar := by
      rw [DecisionTree.distributionalCost_eq_sum, sum_weights_ofSubtypeSimplex,
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      exact hq tp
    have htp_cost_θ : (1 - θ) * v ≤ (prune t).distributionalCost μθ := by
      have hmix : (prune t).distributionalCost μθ =
          (1 - θ) * (prune t).distributionalCost μstar +
            (1 - (1 - θ)) * (prune t).distributionalCost uni := by
        simp only [DecisionTree.distributionalCost_eq_sum]
        exact sum_weights_simplexMix μstar uni (sub_nonneg.mpr hθ1.le) (by linarith) _
      rw [hmix]
      have h2 : 0 ≤ (1 - (1 - θ)) * (prune t).distributionalCost uni :=
        mul_nonneg (by linarith) (DecisionTree.distributionalCost_nonneg _ _)
      have h1 : (1 - θ) * v ≤ (1 - θ) * (prune t).distributionalCost μstar :=
        mul_le_mul_of_nonneg_left htp_cost_star (sub_nonneg.mpr hθ1.le)
      linarith
    refine ⟨μθ, hμθ_supp, ?_⟩
    rw [← ht_eq]
    exact htp_cost_θ.trans (DecisionTree.distributionalCost_mono (cost_prune_le t) μθ)
  have hv_le_R : v ≤ expRandComplexity f X 0 := by
    have hv_nonneg : 0 ≤ v := (expRandComplexity_nonneg hX hf le_rfl).trans hR_le_v
    by_contra! hlt
    set gap := v - expRandComplexity f X 0
    have hgap : 0 < gap := sub_pos.mpr hlt
    let θ : ℝ := min (1 / 2) (gap / (2 * (v + 1)))
    have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hgap (by positivity))
    have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨μ, hμ, hle⟩ := htheta θ hθ0 hθ1
    have hupper := expDistComplexity_le_expRandComplexity hμ hf le_rfl
    have hθv : θ * v ≤ gap / 2 := by
      have hle' : θ ≤ gap / (2 * (v + 1)) := min_le_right _ _
      have hfrac : v / (v + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc θ * v ≤ (gap / (2 * (v + 1))) * v := mul_le_mul_of_nonneg_right hle' hv_nonneg
        _ = (gap / 2) * (v / (v + 1)) := by field_simp
        _ ≤ (gap / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = gap / 2 := mul_one _
    linarith
  have hv_eq : v = expRandComplexity f X 0 := le_antisymm hv_le_R hR_le_v
  refine ⟨⟨Astar, hAstar_valid, hAstar_depth, fun x hx ↦ (hAstar_cost x hx).trans_eq hv_eq⟩, ?_⟩
  intro γ hγ
  have hv_nonneg : 0 ≤ v := hv_eq ▸ expRandComplexity_nonneg hX hf le_rfl
  let θ : ℝ := min (1 / 2) (γ / (2 * (v + 1)))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨μ, hμ, hle⟩ := htheta θ hθ0 hθ1
  refine ⟨μ, hμ, ?_⟩
  have hθv : θ * v < γ := by
    have hle' : θ ≤ γ / (2 * (v + 1)) := min_le_right _ _
    have hfrac : v / (v + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc θ * v ≤ (γ / (2 * (v + 1))) * v := mul_le_mul_of_nonneg_right hle' hv_nonneg
      _ = (γ / 2) * (v / (v + 1)) := by field_simp
      _ ≤ (γ / 2) * 1 := mul_le_mul_of_nonneg_left hfrac.le (by positivity)
      _ < γ := by linarith
  rw [← hv_eq]
  linarith

variable [Finite ι]

/-- **Lemma (`Lem_Yao_exp`, `Proof_direct-sum.tex:103-105`):**
Zero-error expected Yao's minimax theorem:
`R̄_0(f) = ⨆ μ : {μ // SupportedOn μ X}, D̄^μ_0(f)`. -/
theorem expRandComplexity_zero_eq_iSup_expDistComplexity [Finite Z]
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X) :
    expRandComplexity f X 0 =
      ⨆ μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ X}, expDistComplexity f μ.1 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := hX
  have hX' : X.Nonempty := ⟨x₀, hx₀⟩
  have hne : Nonempty {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ X} :=
    ⟨⟨StdSimplex.single x₀, fun y hy ↦ by
      rw [support_weights_single, Finset.mem_singleton] at hy
      exact hy ▸ hx₀⟩⟩
  have hbdd : BddAbove (Set.range fun μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ X} ↦
      expDistComplexity f μ.1 0) := by
    refine ⟨expRandComplexity f X 0, ?_⟩
    rintro _ ⟨μ, rfl⟩
    exact expDistComplexity_le_expRandComplexity μ.2 hf le_rfl
  refine le_antisymm ?_ (ciSup_le fun μ ↦ expDistComplexity_le_expRandComplexity μ.2 hf le_rfl)
  by_contra! hlt
  set gap := expRandComplexity f X 0 -
    ⨆ μ : {μ : StdSimplex ℝ (ι → Bool) // SupportedOn μ X}, expDistComplexity f μ.1 0
  have hgap : 0 < gap := sub_pos.mpr hlt
  obtain ⟨-, hhard⟩ := exists_opt_expRandComplexity_zero_and_hard_dist hX' hf
  obtain ⟨μ, hμ, hμ_gt⟩ := hhard (gap / 2) (by positivity)
  have hle : expDistComplexity f μ 0 ≤
      ⨆ ν : {ν : StdSimplex ℝ (ι → Bool) // SupportedOn ν X}, expDistComplexity f ν.1 0 :=
    le_ciSup hbdd ⟨μ, hμ⟩
  linarith

/-- **Proposition (`Prop_Lower-bound_R`, `Proof_direct-sum.tex:158-163`):**
for any total relation `f` on nonempty `X` (with finite `ι` and `Z`) and `ε ∈ [0, 1)`,
`(1 - ε) R̄_0(f) ≤ liminf_{n → ∞} R̄_ε(f^n) / n`. -/
theorem one_sub_mul_expRandComplexity_le_liminf [Finite Z]
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (1 - ε) * expRandComplexity f X 0 ≤
      liminf (fun n : ℕ ↦ expRandComplexity (powRel f n) (powDomain X n) ε / n) atTop := by
  have := Fintype.ofFinite ι
  obtain ⟨hR_le, hR_ge⟩ := isBoundedUnder_of_mem_Icc (expRandComplexity_pow_div_mem_Icc hX hf hε0)
  obtain ⟨-, hhard⟩ := exists_opt_expRandComplexity_zero_and_hard_dist hX hf
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  obtain ⟨μ, hμ, hμ_gt⟩ := hhard γ hγ
  obtain ⟨hD_le, hD_ge⟩ := isBoundedUnder_of_mem_Icc (expDistComplexity_pow_div_mem_Icc hμ hf hε0)
  have h1 := expDistComplexity_sub_le_liminf hμ hf hε0 hε1
  have h2 : liminf (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ≤
      liminf (fun n : ℕ ↦ expRandComplexity (powRel f n) (powDomain X n) ε / n) atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      hD_ge hR_le.isCoboundedUnder_ge
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_le_div_of_nonneg_right
        (expDistComplexity_le_expRandComplexity (hμ.prodDist n) (hf.pow n) hε0)
        (Nat.cast_nonneg n)
  linarith

end YaoAndRandLowerBound

end Papers.arxiv_2608_04152
