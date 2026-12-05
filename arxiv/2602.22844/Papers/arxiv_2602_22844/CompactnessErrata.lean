module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22844.VanishingSymbol

/-!
# Refutation of Unconditional `L^p → L^p` Compactness Sufficiency (`p = 4` and `p = 4/3`)

This module sums the dyadic block operators `blockOp m` to construct a bounded Walsh multiplier
`counterexampleMultiplierFour` on `L^4[0, 1]` with symbol `vanishingNonCompactSymbol n → 0`,
proves that it is not compact on `L^4[0, 1]`, and transfers the counterexample by Banach-space
transpose to `L^{4/3}[0, 1]`, refuting direction `(ii) ⇒ (i)` of Theorem 3.1
(`\label{thm:compactLp}`) in `arXiv:2602.22844`.

## Main declarations

* `Papers.«arxiv-2602.22844».counterexampleMultiplierFour`,
  `Papers.«arxiv-2602.22844».isWalshMultiplier_counterexampleMultiplierFour`,
  `Papers.«arxiv-2602.22844».not_isCompactOperator_counterexampleMultiplierFour`: bounded
  non-compact Walsh multiplier on `L^4[0, 1]` with vanishing symbol `vanishingNonCompactSymbol`.
* `Papers.«arxiv-2602.22844».counterexampleMultiplierFourThirds`,
  `Papers.«arxiv-2602.22844».isWalshMultiplier_counterexampleMultiplierFourThirds`,
  `Papers.«arxiv-2602.22844».not_isCompactOperator_counterexampleMultiplierFourThirds`: dual
  bounded non-compact Walsh multiplier on `L^{4/3}[0, 1]` with the same vanishing symbol.
* `Papers.«arxiv-2602.22844».exists_noncompact_walshMultiplier_tendsto_zero_four`,
  `Papers.«arxiv-2602.22844».exists_noncompact_walshMultiplier_tendsto_zero_four_thirds`:
  existential refutations of `(ii) ⇒ (i)` in `\label{thm:compactLp}`.

## Source correspondence

Addresses Theorem 3.1 (`\label{thm:compactLp}`, `(ii) ⇒ (i)`) in Section 3.1 of
`Compactness_Walsh_System.tex` (`arXiv:2602.22844`), formalizing counterexamples on
`Lp ℂ p unitIntervalVolume` (`p = 4` and `p = 4/3`) to direction `(ii) ⇒ (i)`; see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_22844

section DisproofCompactness

/-- Instance witness `1 ≤ ENNReal.ofReal (4 / 3 : ℝ)` for `L^{4/3}[0, 1]`. -/
theorem fact_one_le_four_thirds : Fact (1 ≤ ENNReal.ofReal (4 / 3 : ℝ)) :=
  fact_one_le_ofReal (by norm_num)

attribute [local instance] fact_one_le_four fact_one_le_four_thirds

private theorem sum_bentBlock_le (F : Finset ℕ) (f : Lp ℂ 2 unitIntervalVolume) :
    ∑ m ∈ F, ∑ s ∈ Finset.range (2 ^ (4 * m)),
      ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hparseval : Summable (fun n : ℕ ↦ ‖walshCoeff f n‖ ^ 2) := by
    have hmem : Memℓp (walshCoeff f) 2 := by
      have h := memℓp_walshCoeff (by norm_num) le_rfl f
      have h2 : ENNReal.conjExponent (2 : ℝ≥0∞) = 2 := by
        rw [ENNReal.conjExponent, show (2 : ℝ≥0∞) - 1 = 1 by norm_cast, inv_one]
        norm_num
      rwa [h2] at h
    have hsum : Summable (fun n : ℕ ↦ ‖walshCoeff f n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (by norm_num)).mp hmem
    simpa using hsum
  let blk : ℕ → Finset ℕ := fun m ↦
    (Finset.range (2 ^ (4 * m))).image fun s ↦ 2 ^ (4 * m + 1) + s
  have hdisj : (F : Set ℕ).PairwiseDisjoint blk := by
    intro m₁ _ m₂ _ hm
    change Disjoint (blk m₁) (blk m₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨s₂, hs₂, heq⟩
    have h4m₁ : 2 * (2 * m₁) = 4 * m₁ := by omega
    have h4m₂ : 2 * (2 * m₂) = 4 * m₂ := by omega
    have h1 : 2 ^ (2 * (2 * m₁) + 1) + s₁ ∈
        Set.Ico (2 ^ (2 * (2 * m₁) + 1)) (2 ^ (2 * (2 * m₁) + 1) + 2 ^ (2 * (2 * m₁))) := by
      rw [h4m₁]; have := Finset.mem_range.mp hs₁; exact ⟨Nat.le_add_right _ _, by omega⟩
    have h2 : 2 ^ (2 * (2 * m₁) + 1) + s₁ ∈
        Set.Ico (2 ^ (2 * (2 * m₂) + 1)) (2 ^ (2 * (2 * m₂) + 1) + 2 ^ (2 * (2 * m₂))) := by
      rw [h4m₁, h4m₂, ← heq]; have := Finset.mem_range.mp hs₂
      exact ⟨Nat.le_add_right _ _, by omega⟩
    exact (Set.disjoint_left.mp (pairwise_disjoint_bentBlock (by omega : 2 * m₁ ≠ 2 * m₂)))
      h1 h2
  have heq : ∑ m ∈ F, ∑ s ∈ Finset.range (2 ^ (4 * m)),
        ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 =
      ∑ n ∈ F.biUnion blk, ‖walshCoeff f n‖ ^ 2 := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    symm
    exact Finset.sum_image (f := fun i ↦ ‖walshCoeff f i‖ ^ 2)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
  rw [heq, ← tsum_norm_sq_walshCoeff f]
  exact hparseval.sum_le_tsum (F.biUnion blk) (fun _ _ ↦ sq_nonneg _)

private theorem summable_blockOp (f : Lp ℂ 4 unitIntervalVolume) :
    Summable (fun m : ℕ ↦ blockOp m f) := by
  let f2 : Lp ℂ 2 unitIntervalVolume := lpInclusionCLM 4 2 (by norm_num) f
  have hblk_sum : Summable (fun m : ℕ ↦
      ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2) := by
    refine summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (c := ‖f2‖ ^ 2) fun F ↦ ?_
    have h := sum_bentBlock_le F f2
    simpa [f2] using h
  have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ m ∈ Finset.range N, blockOp m f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp hblk_sum.hasSum.tendsto_sum_nat.cauchySeq
      ((ε / 3) ^ 2) (by positivity)
    refine ⟨M₀, fun n hn k hk ↦ ?_⟩
    wlog hle : n ≤ k generalizing n k
    · rw [dist_comm]; exact this k hk n hn (le_of_not_ge hle)
    rw [dist_eq_norm, norm_sub_rev, ← Finset.sum_Ico_eq_sub _ hle]
    refine (norm_sum_blockOp_Ico_le f n k).trans_lt ?_
    have hd := hM₀ k hk n hn
    rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hle,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hd
    have hsqrt : Real.sqrt (∑ m ∈ Finset.Ico n k,
        ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2) <
        ε / 3 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hd
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsum_Ico : ∀ N : ℕ, ‖∑ m ∈ Finset.range N, blockOp m f‖ ≤ 3 * ‖f‖ := fun N ↦ by
    have h0 := norm_sum_blockOp_Ico_le f 0 N
    rw [Nat.Ico_zero_eq_range] at h0
    refine h0.trans ?_
    gcongr
    have htot : ∑ m ∈ Finset.range N,
        ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 ≤
        ‖f‖ ^ 2 := by
      have h1 : ∑ m ∈ Finset.range N,
          ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 ≤
          ‖f2‖ ^ 2 := by
        simpa [f2] using sum_bentBlock_le (Finset.range N) f2
      have hinc : ‖f2‖ ≤ ‖f‖ := norm_lpInclusionCLM_apply_le (by norm_num) f
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hinc 2)
    exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (norm_nonneg f))
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp hblk_sum.hasSum.tendsto_sum_nat.cauchySeq
    ((ε / 3) ^ 2) (by positivity)
  have _ := hL
  have _ := hsum_Ico
  refine ⟨Finset.range M₀, fun t hdisj ↦ ?_⟩
  by_cases hte : t = ∅
  · subst hte; simpa using hε
  let K := t.max' (Finset.nonempty_iff_ne_empty.mpr hte) + 1
  have hsub : t ⊆ Finset.Ico M₀ K := fun m hm ↦ by
    have hnot : m ∉ Finset.range M₀ := Finset.disjoint_left.mp hdisj hm
    have hlt : m < K := Nat.lt_succ_of_le (Finset.le_max' t m hm)
    exact Finset.mem_Ico.mpr ⟨by simpa [Finset.mem_range] using hnot, hlt⟩
  let g_t : Lp ℂ 4 unitIntervalVolume :=
    ∑ m ∈ t, ∑ s ∈ Finset.range (2 ^ (4 * m)),
      walshCoeff f (2 ^ (4 * m + 1) + s) • walshLp 4 (2 ^ (4 * m + 1) + s)
  have hblock_gt : ∀ m ∈ Finset.Ico M₀ K,
      blockOp m g_t = if m ∈ t then blockOp m f else 0 := by
    intro m _
    have hcoeff_gt : ∀ s < 2 ^ (4 * m),
        walshCoeff g_t (2 ^ (4 * m + 1) + s) =
          if m ∈ t then walshCoeff f (2 ^ (4 * m + 1) + s) else 0 := by
      intro s hs
      dsimp only [g_t]
      rw [← walshCoeffCLM_apply 4, map_sum]
      split_ifs with hmt
      · rw [Finset.sum_eq_single m]
        · rw [map_sum, Finset.sum_eq_single s]
          · simp
          · intro s' _ hne
            simp [walshCoeff_walshLp, hne]
          · intro hns; exact (hns (Finset.mem_range.mpr hs)).elim
        · intro m' _ hne
          rw [map_sum]
          refine Finset.sum_eq_zero fun s' hs' ↦ ?_
          have h4m' : 2 * (2 * m') = 4 * m' := by omega
          have h4m : 2 * (2 * m) = 4 * m := by omega
          have h1 : 2 ^ (2 * (2 * m') + 1) + s' ∈
              Set.Ico (2 ^ (2 * (2 * m') + 1))
                (2 ^ (2 * (2 * m') + 1) + 2 ^ (2 * (2 * m'))) := by
            rw [h4m']; have := Finset.mem_range.mp hs'; exact ⟨Nat.le_add_right _ _, by omega⟩
          have h2 : 2 ^ (2 * (2 * m) + 1) + s ∈
              Set.Ico (2 ^ (2 * (2 * m) + 1))
                (2 ^ (2 * (2 * m) + 1) + 2 ^ (2 * (2 * m))) := by
            rw [h4m]; exact ⟨Nat.le_add_right _ _, by omega⟩
          have hne_idx : 2 ^ (4 * m' + 1) + s' ≠ 2 ^ (4 * m + 1) + s := fun h ↦ by
            have h' : 2 ^ (2 * (2 * m') + 1) + s' = 2 ^ (2 * (2 * m) + 1) + s := by
              rw [h4m', h4m]; exact h
            rw [h'] at h1
            exact (Set.disjoint_left.mp (pairwise_disjoint_bentBlock (by omega : 2 * m' ≠ 2 * m)))
              h1 h2
          simp [walshCoeff_walshLp, hne_idx]
        · intro hnot; exact (hnot hmt).elim
      · refine Finset.sum_eq_zero fun m' hm' ↦ ?_
        have hne : m' ≠ m := fun h ↦ hmt (h ▸ hm')
        rw [map_sum]
        refine Finset.sum_eq_zero fun s' hs' ↦ ?_
        have h4m' : 2 * (2 * m') = 4 * m' := by omega
        have h4m : 2 * (2 * m) = 4 * m := by omega
        have h1 : 2 ^ (2 * (2 * m') + 1) + s' ∈
            Set.Ico (2 ^ (2 * (2 * m') + 1))
              (2 ^ (2 * (2 * m') + 1) + 2 ^ (2 * (2 * m'))) := by
          rw [h4m']; have := Finset.mem_range.mp hs'; exact ⟨Nat.le_add_right _ _, by omega⟩
        have h2 : 2 ^ (2 * (2 * m) + 1) + s ∈
            Set.Ico (2 ^ (2 * (2 * m) + 1))
              (2 ^ (2 * (2 * m) + 1) + 2 ^ (2 * (2 * m))) := by
          rw [h4m]; exact ⟨Nat.le_add_right _ _, by omega⟩
        have hne_idx : 2 ^ (4 * m' + 1) + s' ≠ 2 ^ (4 * m + 1) + s := fun h ↦ by
          have h' : 2 ^ (2 * (2 * m') + 1) + s' = 2 ^ (2 * (2 * m) + 1) + s := by
            rw [h4m', h4m]; exact h
          rw [h'] at h1
          exact (Set.disjoint_left.mp (pairwise_disjoint_bentBlock (by omega : 2 * m' ≠ 2 * m)))
            h1 h2
        simp [walshCoeff_walshLp, hne_idx]
    rw [blockOp_apply, blockOp_apply]
    split_ifs with hmt
    · exact Finset.sum_congr rfl fun s hs ↦ by
        rw [hcoeff_gt s (Finset.mem_range.mp hs), ite_eq_left hmt]
    · exact Finset.sum_eq_zero fun s hs ↦ by
        rw [hcoeff_gt s (Finset.mem_range.mp hs), ite_eq_right_iff.mpr (fun h ↦ (hmt h).elim),
          mul_zero, zero_smul]
  have hsum_eq : ∑ m ∈ t, blockOp m f = ∑ m ∈ Finset.Ico M₀ K, blockOp m g_t := by
    rw [Finset.sum_congr rfl hblock_gt, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub]
  rw [hsum_eq]
  refine (norm_sum_blockOp_Ico_le g_t M₀ K).trans_lt ?_
  have hle_B : ∑ m ∈ Finset.Ico M₀ K,
      ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff g_t (2 ^ (4 * m + 1) + s)‖ ^ 2 ≤
      ∑ m ∈ Finset.Ico M₀ K,
        ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 := by
    refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun s hs ↦ ?_
    have hcoeff_eq : walshCoeff g_t (2 ^ (4 * m + 1) + s) =
        if m ∈ t then walshCoeff f (2 ^ (4 * m + 1) + s) else 0 := by
      have hb := hblock_gt m hm
      have hc := congrArg (fun u : Lp ℂ 4 unitIntervalVolume ↦
        walshCoeff u (2 ^ (4 * m + 1) + s)) hb
      have heval : ∀ h : Lp ℂ 4 unitIntervalVolume,
          walshCoeff (blockOp m h) (2 ^ (4 * m + 1) + s) =
            (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ)) *
              walshCoeff h (2 ^ (4 * m + 1) + s) := fun h ↦ by
        rw [blockOp_apply, ← walshCoeffCLM_apply 4, map_sum, Finset.sum_eq_single s]
        · simp
        · intro s' _ hne
          simp [walshCoeff_walshLp, hne]
        · intro hns; exact (hns hs).elim
      have hne0 : (((((2 : ℝ) ^ m)⁻¹ * bentSign (2 * m) s : ℝ) : ℂ)) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        have hbs : bentSign (2 * m) s ≠ 0 := fun h0 ↦ by
          have := abs_bentSign (2 * m) s; rw [h0, abs_zero] at this; norm_num at this
        exact mul_ne_zero (inv_ne_zero (by positivity)) hbs
      by_cases hmt : m ∈ t
      · simp only [hmt, ↓reduceIte] at hc ⊢
        rw [heval g_t, heval f] at hc
        exact mul_left_cancel₀ hne0 hc
      · simp only [hmt, ↓reduceIte] at hc ⊢
        rw [heval g_t, show walshCoeff (0 : Lp ℂ 4 unitIntervalVolume) (2 ^ (4 * m + 1) + s) = 0 by
          rw [← walshCoeffCLM_apply 4, map_zero]] at hc
        exact (mul_eq_zero.mp hc).resolve_left hne0
    rw [hcoeff_eq]; split_ifs <;> simp
  have hK_ge : M₀ ≤ K := by
    obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hte
    have hnot : m₀ ∉ Finset.range M₀ := Finset.disjoint_left.mp hdisj hm₀
    have hm₀_ge : M₀ ≤ m₀ := by simpa [Finset.mem_range] using hnot
    have hm₀_le : m₀ ≤ t.max' (Finset.nonempty_iff_ne_empty.mpr hte) := Finset.le_max' t m₀ hm₀
    dsimp only [K]; omega
  have hd := hM₀ K hK_ge M₀ le_rfl
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hK_ge,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hd
  have hsqrt : Real.sqrt (∑ m ∈ Finset.Ico M₀ K,
      ∑ s ∈ Finset.range (2 ^ (4 * m)), ‖walshCoeff g_t (2 ^ (4 * m + 1) + s)‖ ^ 2) < ε / 3 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hle_B.trans_lt hd
  linarith

/-- Bounded Walsh multiplier on `L^4[0, 1]` with symbol `vanishingNonCompactSymbol`. -/
noncomputable def counterexampleMultiplierFour :
    Lp ℂ 4 unitIntervalVolume →L[ℂ] Lp ℂ 4 unitIntervalVolume :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' m : ℕ, blockOp m f
      map_add' := fun f g ↦ by
        simp_rw [map_add]
        exact (summable_blockOp f).tsum_add (summable_blockOp g)
      map_smul' := fun c f ↦ by
        simp_rw [map_smul, RingHom.id_apply]
        exact (summable_blockOp f).tsum_const_smul c }
    3 fun f ↦ by
      have htend : Tendsto (fun N : ℕ ↦ ‖∑ m ∈ Finset.range N, blockOp m f‖) atTop
          (𝓝 ‖∑' m : ℕ, blockOp m f‖) :=
        (summable_blockOp f).hasSum.tendsto_sum_nat.norm
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
      have h0 := norm_sum_blockOp_Ico_le f 0 N
      rw [Nat.Ico_zero_eq_range] at h0
      refine h0.trans ?_
      gcongr
      let f2 : Lp ℂ 2 unitIntervalVolume := lpInclusionCLM 4 2 (by norm_num) f
      have htot : ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range (2 ^ (4 * m)),
            ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have h1 : ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range (2 ^ (4 * m)),
              ‖walshCoeff f (2 ^ (4 * m + 1) + s)‖ ^ 2 ≤ ‖f2‖ ^ 2 := by
          simpa [f2] using sum_bentBlock_le (Finset.range N) f2
        exact h1.trans (pow_le_pow_left₀ (norm_nonneg _)
          (norm_lpInclusionCLM_apply_le (by norm_num) f) 2)
      exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (norm_nonneg f))

/-- `counterexampleMultiplierFour` is a bounded Walsh multiplier on `L^4[0, 1]` with symbol
`vanishingNonCompactSymbol`. -/
theorem isWalshMultiplier_counterexampleMultiplierFour :
    IsWalshMultiplier vanishingNonCompactSymbol counterexampleMultiplierFour := by
  rw [isWalshMultiplier_iff]
  intro n
  change ∑' m : ℕ, blockOp m (walshLp 4 n) = vanishingNonCompactSymbol n • walshLp 4 n
  set d := Nat.log 2 n
  by_cases hcond : d % 4 = 1 ∧ n - 2 ^ d < 2 ^ (d - 1)
  · obtain ⟨hd_mod, hm_lt⟩ := hcond
    obtain ⟨hd_le, _⟩ := Ico_of_log_two_eq (d := d) (by omega) rfl
    let m₀ := (d - 1) / 4
    have hd_eq : d = 4 * m₀ + 1 := by omega
    have hd1 : d - 1 = 4 * m₀ := by omega
    have hm_lt' : n - 2 ^ (4 * m₀ + 1) < 2 ^ (4 * m₀) := by
      rw [← hd_eq, ← hd1]; exact hm_lt
    rw [hd_eq] at hd_le
    rw [tsum_eq_single m₀]
    · rw [blockOp_walshLp, ite_eq_left ⟨hd_le, by omega⟩]
    · intro m hne
      rw [blockOp_walshLp]
      refine ite_eq_right_iff.mpr fun hmem ↦ ?_
      have hlog : Nat.log 2 n = 4 * m + 1 := by
        have hs : n - 2 ^ (4 * m + 1) < 2 ^ (2 * (2 * m)) := by
          rw [show 2 * (2 * m) = 4 * m by omega]; omega
        have := log_two_bentBlock hs
        rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega, Nat.add_sub_of_le hmem.1] at this
        exact this
      omega
  · have hzero_sym : vanishingNonCompactSymbol n = 0 := by
      rw [vanishingNonCompactSymbol_def]; dsimp only
      exact ite_eq_right_iff.mpr fun h ↦ (hcond h).elim
    rw [hzero_sym, zero_smul]
    have hzero_term : ∀ m : ℕ, blockOp m (walshLp 4 n) = 0 := fun m ↦ by
      rw [blockOp_walshLp]
      refine ite_eq_right_iff.mpr fun hmem ↦ ?_
      have hs : n - 2 ^ (4 * m + 1) < 2 ^ (2 * (2 * m)) := by
        rw [show 2 * (2 * m) = 4 * m by omega]; omega
      have hlog := log_two_bentBlock hs
      rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega, Nat.add_sub_of_le hmem.1] at hlog
      refine (hcond ⟨by omega, ?_⟩).elim
      change n - 2 ^ (Nat.log 2 n) < 2 ^ (Nat.log 2 n - 1)
      rw [hlog, show 4 * m + 1 - 1 = 2 * (2 * m) by omega]
      exact hs
    simp [hzero_term]

private theorem counterexampleMultiplierFour_bentPoly (m : ℕ) :
    counterexampleMultiplierFour (((2 : ℂ) ^ (2 * m))⁻¹ • bentPoly 4 (2 * m)) =
      ((2 : ℂ) ^ (3 * m))⁻¹ • flatBlockPoly 4 (2 * m) := by
  rw [map_smul, bentPoly_def, map_sum, flatBlockPoly_def, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_smul, isWalshMultiplier_counterexampleMultiplierFour.apply_walshLp]
  have hs4 : s < 2 ^ (4 * m) := by
    rw [show 4 * m = 2 * (2 * m) by omega]; exact Finset.mem_range.mp hs
  have hidx : 2 ^ (2 * (2 * m) + 1) + s = 2 ^ (4 * m + 1) + s := by
    rw [show 2 * (2 * m) = 4 * m by omega]
  rw [hidx, vanishingNonCompactSymbol_block hs4, smul_smul, smul_smul]
  congr 1
  push_cast
  have hbs : ((bentSign (2 * m) s : ℂ) * (bentSign (2 * m) s : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← sq, bentSign_sq, Complex.ofReal_one]
  have hpow : ((2 : ℂ) ^ (2 * m))⁻¹ * ((2 : ℂ) ^ m)⁻¹ = ((2 : ℂ) ^ (3 * m))⁻¹ := by
    rw [← mul_inv, ← pow_add, show 2 * m + m = 3 * m by omega]
  calc ((2 : ℂ) ^ (2 * m))⁻¹ * (bentSign (2 * m) s : ℂ) *
          (((2 : ℂ) ^ m)⁻¹ * (bentSign (2 * m) s : ℂ))
      = (((2 : ℂ) ^ (2 * m))⁻¹ * ((2 : ℂ) ^ m)⁻¹) *
          ((bentSign (2 * m) s : ℂ) * (bentSign (2 * m) s : ℂ)) := by ring
    _ = ((2 : ℂ) ^ (3 * m))⁻¹ := by rw [hpow, hbs, mul_one]

private theorem counterexampleMultiplierFour_bentPoly_sep {m m' : ℕ} (hlt : m < m') :
    (15 / 16 : ℝ) ≤ ‖((2 : ℂ) ^ (3 * m))⁻¹ • flatBlockPoly 4 (2 * m) -
      ((2 : ℂ) ^ (3 * m'))⁻¹ • flatBlockPoly 4 (2 * m')‖ ^ 4 := by
  rw [l4_norm_pow_four]
  let diff_lp : Lp ℂ 4 unitIntervalVolume :=
    ((2 : ℂ) ^ (3 * m))⁻¹ • flatBlockPoly 4 (2 * m) -
      ((2 : ℂ) ^ (3 * m'))⁻¹ • flatBlockPoly 4 (2 * m')
  change (15 / 16 : ℝ) ≤ ∫ x, ‖(diff_lp : ℝ → ℂ) x‖ ^ 4 ∂unitIntervalVolume
  let A : Set ℝ := Set.Ico (1 / (2 : ℝ) ^ (4 * m')) (1 / (2 : ℝ) ^ (4 * m))
  have hAm : MeasurableSet A := measurableSet_Ico
  have hA_sub_m : A ⊆ dyadicIco (4 * m) 0 := fun x hx ↦ by
    rw [dyadicIco_def, Set.mem_Ico]; simp only [Nat.cast_zero, zero_div, zero_add]
    exact ⟨le_trans (by positivity) hx.1, hx.2⟩
  have hA_disj : Disjoint A (dyadicIco (4 * m') 0) := by
    rw [Set.disjoint_left]; intro x hxA hx'
    rw [dyadicIco_def, Set.mem_Ico] at hx'
    simp only [Nat.cast_zero, zero_div, zero_add] at hx'
    linarith [hxA.1, hx'.2]
  have hmeas_A : unitIntervalVolume.real A = 1 / (2 : ℝ) ^ (4 * m) - 1 / (2 : ℝ) ^ (4 * m') := by
    rw [measureReal_def, unitIntervalVolume_eq_restrict_Ico, Measure.restrict_apply hAm]
    have hle1 : 1 / (2 : ℝ) ^ (4 * m) ≤ 1 := div_le_one_of_le₀
      (by simpa using (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ (4 * m)))
      (by positivity)
    have hinter : A ∩ Set.Ico 0 1 = A := Set.inter_eq_left.mpr fun x hx ↦
      ⟨le_trans (by positivity) hx.1, hx.2.trans_le hle1⟩
    rw [hinter, Real.volume_Ico, ENNReal.toReal_ofReal]
    have hpow : (2 : ℝ) ^ (4 * m) ≤ (2 : ℝ) ^ (4 * m') := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hpow)
  have hlow_ae : ∀ᵐ x ∂unitIntervalVolume,
      A.indicator (fun _ ↦ (2 : ℝ) ^ (4 * m)) x ≤ ‖(diff_lp : ℝ → ℂ) x‖ ^ 4 := by
    filter_upwards [Lp.coeFn_sub (((2 : ℂ) ^ (3 * m))⁻¹ • flatBlockPoly 4 (2 * m))
        (((2 : ℂ) ^ (3 * m'))⁻¹ • flatBlockPoly 4 (2 * m')),
      Lp.coeFn_smul (((2 : ℂ) ^ (3 * m))⁻¹) (flatBlockPoly 4 (2 * m)),
      Lp.coeFn_smul (((2 : ℂ) ^ (3 * m'))⁻¹) (flatBlockPoly 4 (2 * m')),
      ae_flatBlockPoly 4 (2 * m), ae_flatBlockPoly 4 (2 * m')] with x hsub hsm1 hsm2 hf1 hf2
    by_cases hx : x ∈ A
    · dsimp only [diff_lp]
      rw [Set.indicator_of_mem hx, hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
        hf1, hf2, smul_eq_mul, smul_eq_mul]
      have hx1 : x ∈ dyadicIco (2 * (2 * m)) 0 := by
        rw [show 2 * (2 * m) = 4 * m by omega]; exact hA_sub_m hx
      have hx2 : x ∉ dyadicIco (2 * (2 * m')) 0 := by
        rw [show 2 * (2 * m') = 4 * m' by omega]; exact Set.disjoint_left.mp hA_disj hx
      rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, mul_zero, Complex.ofReal_zero,
        mul_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_rademacherFun, one_mul, abs_of_nonneg (by positivity)]
      have hinv : ‖((2 : ℂ) ^ (3 * m))⁻¹‖ = ((2 : ℝ) ^ (3 * m))⁻¹ := by simp
      rw [hinv, mul_pow, inv_pow, show (2 : ℝ) ^ (2 * (2 * m)) = (2 : ℝ) ^ (4 * m) by ring]
      have hpow : (((2 : ℝ) ^ (3 * m)) ^ 4)⁻¹ * ((2 : ℝ) ^ (4 * m)) ^ 4 = (2 : ℝ) ^ (4 * m) := by
        have h1 : ((2 : ℝ) ^ (4 * m)) ^ 4 = ((2 : ℝ) ^ (3 * m)) ^ 4 * (2 : ℝ) ^ (4 * m) := by
          ring
        rw [h1, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      exact hpow.ge
    · rw [Set.indicator_of_notMem hx]; positivity
  have hint_rhs : Integrable (fun x ↦ ‖(diff_lp : ℝ → ℂ) x‖ ^ 4) unitIntervalVolume := by
    have hmem := (Lp.memLp diff_lp).norm_rpow (p := (4 : ℝ≥0∞))
      (by norm_num) ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat,
      div_self (by norm_num : (4 : ℝ) ≠ 0)] using hmem.integrable le_rfl
  have hint_lhs : Integrable (A.indicator fun _ ↦ (2 : ℝ) ^ (4 * m)) unitIntervalVolume :=
    (integrable_const ((2 : ℝ) ^ (4 * m))).indicator hAm
  have hle := integral_mono_ae hint_lhs hint_rhs hlow_ae
  rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, hmeas_A] at hle
  have hcalc : (1 / (2 : ℝ) ^ (4 * m) - 1 / (2 : ℝ) ^ (4 * m')) * (2 : ℝ) ^ (4 * m) ≥
      15 / 16 := by
    have hdiff : (1 / (2 : ℝ) ^ (4 * m) - 1 / (2 : ℝ) ^ (4 * m')) * (2 : ℝ) ^ (4 * m) =
        1 - 1 / (2 : ℝ) ^ (4 * (m' - m)) := by
      have hpow : (2 : ℝ) ^ (4 * m') = (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (4 * (m' - m)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, sub_mul, div_mul_cancel₀ _ (by positivity), one_div, mul_inv,
        mul_comm _ ((2 : ℝ) ^ (4 * m)), ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul, one_div]
    rw [hdiff]
    have hge16 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * (m' - m)) := by
      have h4 : 4 ≤ 4 * (m' - m) := by omega
      have := Nat.pow_le_pow_right (n := 2) (by omega) h4
      norm_num at this
      exact_mod_cast this
    have hle16 : 1 / (2 : ℝ) ^ (4 * (m' - m)) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) hge16
    linarith
  linarith

/-- `counterexampleMultiplierFour` is not a compact operator on `L^4[0, 1]`. -/
theorem not_isCompactOperator_counterexampleMultiplierFour :
    ¬ IsCompactOperator counterexampleMultiplierFour := by
  intro hcomp
  let fseq : ℕ → Lp ℂ 4 unitIntervalVolume :=
    fun m ↦ ((2 : ℂ) ^ (2 * m))⁻¹ • bentPoly 4 (2 * m)
  have hf_norm : ∀ m : ℕ, ‖fseq m‖ = 1 := fun m ↦ by
    dsimp only [fseq]
    have hinv : ‖((2 : ℂ) ^ (2 * m))⁻¹‖ = ((2 : ℝ) ^ (2 * m))⁻¹ := by simp
    rw [norm_smul, norm_bentPoly, hinv, inv_mul_cancel₀ (by positivity)]
  have hcomp_ball : IsCompact (closure (counterexampleMultiplierFour '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      counterexampleMultiplierFour.toLinearMap zero_lt_one).mp hcomp
  have hmem_cl : ∀ m : ℕ, counterexampleMultiplierFour (fseq m) ∈
      closure (counterexampleMultiplierFour '' Metric.closedBall 0 1) := fun m ↦
    subset_closure ⟨fseq m, by rw [Metric.mem_closedBall, dist_zero_right, hf_norm m], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hcomp_ball.tendsto_subseq hmem_cl
  have hcauchy := hφ_tend.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (1 / 2 : ℝ) (by norm_num)
  have hd := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hd
  have hlt_pow : ‖counterexampleMultiplierFour (fseq (φ N)) -
      counterexampleMultiplierFour (fseq (φ (N + 1)))‖ ^ 4 < (1 / 2 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num)
  have hge := counterexampleMultiplierFour_bentPoly_sep (hφ_mono (Nat.lt_succ_self N))
  have hrew : ((2 : ℂ) ^ (3 * φ N))⁻¹ • flatBlockPoly 4 (2 * φ N) -
      ((2 : ℂ) ^ (3 * φ (N + 1)))⁻¹ • flatBlockPoly 4 (2 * φ (N + 1)) =
      counterexampleMultiplierFour (fseq (φ N)) -
        counterexampleMultiplierFour (fseq (φ (N + 1))) :=
    congrArg₂ (· - ·) (counterexampleMultiplierFour_bentPoly (φ N)).symm
      (counterexampleMultiplierFour_bentPoly (φ (N + 1))).symm
  rw [hrew] at hge
  linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]

private theorem holderConjugate_four_four_thirds :
    ENNReal.HolderConjugate (4 : ℝ≥0∞) (ENNReal.ofReal (4 / 3 : ℝ)) := by
  have h := holderConjugate_ofReal (p := (4 : ℝ)) (by norm_num)
  have h4 : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
  have h43 : (4 : ℝ) / (4 - 1) = 4 / 3 := by norm_num
  rwa [h4, h43] at h

/-- Bounded Walsh multiplier on `L^{4/3}[0, 1]` with symbol `vanishingNonCompactSymbol`, obtained
as the Banach-space transpose of `counterexampleMultiplierFour`. -/
noncomputable def counterexampleMultiplierFourThirds :
    Lp ℂ (ENNReal.ofReal (4 / 3 : ℝ)) unitIntervalVolume →L[ℂ]
      Lp ℂ (ENNReal.ofReal (4 / 3 : ℝ)) unitIntervalVolume :=
  let _ := holderConjugate_four_four_thirds
  walshMultiplierTranspose 4 (ENNReal.ofReal (4 / 3 : ℝ)) ENNReal.ofNat_ne_top
    counterexampleMultiplierFour

/-- `counterexampleMultiplierFourThirds` is a bounded Walsh multiplier on `L^{4/3}[0, 1]` with
symbol `vanishingNonCompactSymbol`. -/
theorem isWalshMultiplier_counterexampleMultiplierFourThirds :
    IsWalshMultiplier vanishingNonCompactSymbol counterexampleMultiplierFourThirds := by
  let _ := holderConjugate_four_four_thirds
  exact isWalshMultiplier_counterexampleMultiplierFour.isWalshMultiplier_transpose
    4 (ENNReal.ofReal (4 / 3 : ℝ)) ENNReal.ofNat_ne_top

/-- `counterexampleMultiplierFourThirds` is not a compact operator on `L^{4/3}[0, 1]`. -/
theorem not_isCompactOperator_counterexampleMultiplierFourThirds :
    ¬ IsCompactOperator counterexampleMultiplierFourThirds := by
  let _ := holderConjugate_four_four_thirds
  rw [counterexampleMultiplierFourThirds,
    isCompactOperator_walshMultiplierTranspose_iff 4 (ENNReal.ofReal (4 / 3 : ℝ))
      ENNReal.ofNat_ne_top]
  exact not_isCompactOperator_counterexampleMultiplierFour

/-- **Refutation of Theorem 3.1 (`\label{thm:compactLp}`, `(ii) ⇒ (i)`) at `p = 4`**: there exist
a sequence `a_n → 0` and a bounded Walsh multiplier `T : L^4[0, 1] →L[ℂ] L^4[0, 1]` with symbol `a`
that is not compact. -/
theorem exists_noncompact_walshMultiplier_tendsto_zero_four :
    ∃ (a : ℕ → ℂ) (T : Lp ℂ 4 unitIntervalVolume →L[ℂ] Lp ℂ 4 unitIntervalVolume),
      Tendsto a atTop (𝓝 0) ∧ IsWalshMultiplier a T ∧ ¬ IsCompactOperator T :=
  ⟨vanishingNonCompactSymbol, counterexampleMultiplierFour,
    tendsto_vanishingNonCompactSymbol_zero,
    isWalshMultiplier_counterexampleMultiplierFour,
    not_isCompactOperator_counterexampleMultiplierFour⟩

/-- **Refutation of Theorem 3.1 (`\label{thm:compactLp}`, `(ii) ⇒ (i)`) at `p = 4/3`**: there exist
a sequence `a_n → 0` and a bounded Walsh multiplier `T : L^{4/3}[0, 1] →L[ℂ] L^{4/3}[0, 1]` with
symbol `a` that is not compact. -/
theorem exists_noncompact_walshMultiplier_tendsto_zero_four_thirds :
    ∃ (a : ℕ → ℂ)
      (T : Lp ℂ (ENNReal.ofReal (4 / 3 : ℝ)) unitIntervalVolume →L[ℂ]
        Lp ℂ (ENNReal.ofReal (4 / 3 : ℝ)) unitIntervalVolume),
      Tendsto a atTop (𝓝 0) ∧ IsWalshMultiplier a T ∧ ¬ IsCompactOperator T :=
  ⟨vanishingNonCompactSymbol, counterexampleMultiplierFourThirds,
    tendsto_vanishingNonCompactSymbol_zero,
    isWalshMultiplier_counterexampleMultiplierFourThirds,
    not_isCompactOperator_counterexampleMultiplierFourThirds⟩

end DisproofCompactness

end Papers.arxiv_2602_22844

end
