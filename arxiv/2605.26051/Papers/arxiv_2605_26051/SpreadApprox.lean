module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2605_26051.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2605_26051.Estimates
import Papers.arxiv_2605_26051.SpreadLemma

/-!
# Iterative and Accurate Spread Approximation

Formalizes Section 3 of
`permutations_paper_57.tex`:

1. **Iterative spread approximation and density boost**: alternating
   assertions `IterSpreadApprox` ($A_i$) and `IterDensityBoost` ($B_i$) proved by induction on
   $i$ for all $\delta \in (0, 1/2)$, $M \in \mathbb{R}$, sufficiently large $n$, and all $t$ with
   $\lfloor \sqrt{n} \rfloor \le t$ and $n^{1/2 + 2\delta} < (1 - \delta)^i (n - t)$.
2. **Strong density boost**: iterating `lem:iterative` down to
   $n^{1/2 + 2\delta}$ yields a $(t - \lfloor \sqrt{n} \rfloor)$-element set $X$ with
   $|\mathcal{F}[X]| \ge n^{-n^{1/2 + 2\delta}} |\mathcal{F}|$.
3. **Spread link extraction**: extracting a partial permutation $Y$ of
   size at most $t + \lfloor (1 / 1000) u \rfloor$ whose link $\mathcal{F}(Y)$ is $(u / 10)$-spread.
4. **Accurate spread approximation**: constructing a
   $t$-intersecting core family $\mathcal{S}$ of partial permutations of size at most
   $t + \lfloor (1 / 1000) u \rfloor$ with $|\mathcal{F} \setminus \mathcal{F}[\mathcal{S}]| <
   u! / n$.

## Main declarations

- `Papers.arxiv_2605_26051.IterSpreadApprox`,
  `Papers.arxiv_2605_26051.iterSpreadApprox_def`,
  `Papers.arxiv_2605_26051.iterSpreadApprox_iff`
- `Papers.arxiv_2605_26051.IterDensityBoost`,
  `Papers.arxiv_2605_26051.iterDensityBoost_def`,
  `Papers.arxiv_2605_26051.iterDensityBoost_iff`
- `Papers.arxiv_2605_26051.iterative_spread_approx_and_density_boost`
- `Papers.arxiv_2605_26051.strong_density_boost`
- `Papers.arxiv_2605_26051.exists_card_le_linkAt_isRSpread`
- `Papers.arxiv_2605_26051.exists_accurate_spread_approx`

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):

- `\label{lem:iterative}`: `IterSpreadApprox`, `IterDensityBoost`,
  `iterative_spread_approx_and_density_boost` (generalized to hold for all $M \in \mathbb{R}$
  and $\lfloor \sqrt{n} \rfloor \le t$ with $n^{1/2 + 2\delta} < (1 - \delta)^i (n - t)$).
- `\label{cor:strong_density_boost}`: `strong_density_boost`.
- `\label{cor:spreadness}`: `exists_card_le_linkAt_isRSpread`.
- `\label{thm:accurate_spread_approx}`: `exists_accurate_spread_approx` (generalized to hold
  for all $\lfloor \sqrt{n} \rfloor \le t$ with $n^{1/2 + \varepsilon} < n - t$).

## Formalization Notes

None. (The hypothesis $n^{0.99} < t$ in Section 3 of `arXiv:2605.26051v1` is relaxed to
$\lfloor \sqrt{n} \rfloor \le t$ here without altering the argument, and the proof explicitly
records the floor/ceiling choices left implicit in the text.)
-/

public section

namespace Papers.arxiv_2605_26051

open Finset Filter

/-! ### Helper Bounds and Greedy Spread-Link Extraction -/

section Helpers

private lemma log_le_rpow_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  rw [le_div_iff₀ hc, mul_comm, ← Real.log_rpow hx]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)]

private lemma logb_two_mul_le_rpow {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) ≤ (16384 / c) * (n : ℝ) ^ c := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp4 : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_three]
    have h := Real.log_lt_log (Real.exp_pos 1) hexp4
    rw [Real.log_exp, Real.log_pow] at h
    push_cast at h
    linarith
  have hlog2n : Real.log (2 * n : ℝ) ≤ (2 / c) * (n : ℝ) ^ c := by
    calc Real.log (2 * n : ℝ)
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log n := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * ((n : ℝ) ^ c / c) := mul_le_mul_of_nonneg_left (log_le_rpow_div hn_pos hc)
          (by norm_num)
      _ = (2 / c) * (n : ℝ) ^ c := by ring
  have hlog2n_nonneg : 0 ≤ Real.log (2 * n : ℝ) :=
    Real.log_nonneg (by linarith)
  have hlogb : Real.logb 2 (2 * n : ℝ) ≤ (4 / c) * (n : ℝ) ^ c := by
    rw [Real.logb]
    calc Real.log (2 * n : ℝ) / Real.log 2
        ≤ Real.log (2 * n : ℝ) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left hlog2n_nonneg (by norm_num) hlog2.le
      _ = 2 * Real.log (2 * n : ℝ) := by ring
      _ ≤ 2 * ((2 / c) * (n : ℝ) ^ c) := mul_le_mul_of_nonneg_left hlog2n (by norm_num)
      _ = (4 / c) * (n : ℝ) ^ c := by ring
  calc (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ)
      ≤ (2 : ℝ) ^ 12 * ((4 / c) * (n : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_left hlogb (by positivity)
    _ = (16384 / c) * (n : ℝ) ^ c := by norm_num; ring

private lemma isPartialPerm_of_starAt_nonempty {n : ℕ}
    {ℱ : Finset (Finset (Fin n × Fin n))} {X : Finset (Fin n × Fin n)}
    (hℱ : ℱ ⊆ BooleanFunction.perfectMatchingGraphs n)
    (hne : (ℱ.starAt X).Nonempty) :
    X.IsPartialPerm n := by
  obtain ⟨F, hF⟩ := hne
  obtain ⟨hFℱ, hXF⟩ := mem_starAt.mp hF
  obtain ⟨σ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp (hℱ hFℱ)
  exact isPartialPerm_iff.mpr ⟨σ, hXF⟩

private lemma isRSpread_half_filter_inter_le {α : Type*} [DecidableEq α]
    {r : ℝ} {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.IsRSpread r)
    (D : Finset α) (m : ℕ)
    (hbin : ((#D).choose (m + 1) : ℝ) * r⁻¹ ^ (m + 1) ≤ 1 / 2) :
    (𝒢.filter (fun P ↦ #(P ∩ D) ≤ m)).IsRSpread (r / 2) := by
  set c := m + 1
  set 𝒢' := 𝒢.filter (fun P ↦ #(P ∩ D) ≤ m)
  have hsub : 𝒢 \ 𝒢' ⊆ (D.powersetCard c).biUnion (fun K ↦ 𝒢.starAt K) := by
    intro P hP
    obtain ⟨hP𝒢, hPnot⟩ := mem_sdiff.mp hP
    have hge : c ≤ #(P ∩ D) := by
      have hnot : ¬ #(P ∩ D) ≤ m := fun hm ↦ hPnot (mem_filter.mpr ⟨hP𝒢, hm⟩)
      omega
    obtain ⟨K, hKsub, hKcard⟩ := exists_subset_card_eq hge
    exact mem_biUnion.mpr ⟨K, mem_powersetCard.mpr ⟨hKsub.trans inter_subset_right, hKcard⟩,
      mem_starAt.mpr ⟨hP𝒢, hKsub.trans inter_subset_left⟩⟩
  have hdiff : (#(𝒢 \ 𝒢') : ℝ) ≤ (1 / 2 : ℝ) * (#𝒢 : ℝ) := calc
    (#(𝒢 \ 𝒢') : ℝ) ≤ ∑ K ∈ D.powersetCard c, (#(𝒢.starAt K) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ K ∈ D.powersetCard c, (r⁻¹ ^ #K * (#𝒢 : ℝ)) :=
      sum_le_sum fun K _ ↦ h𝒢.2.2 K
    _ = ∑ _K ∈ D.powersetCard c, (r⁻¹ ^ c * (#𝒢 : ℝ)) :=
      sum_congr rfl fun K hK ↦ by rw [(mem_powersetCard.mp hK).2]
    _ = ((#D).choose c : ℝ) * r⁻¹ ^ c * (#𝒢 : ℝ) := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]; ring
    _ ≤ (1 / 2 : ℝ) * (#𝒢 : ℝ) :=
      mul_le_mul_of_nonneg_right hbin (Nat.cast_nonneg _)
  have hadd : (#(𝒢 \ 𝒢') : ℝ) + (#𝒢' : ℝ) = (#𝒢 : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ 𝒢)
  have h𝒢pos : (0 : ℝ) < (#𝒢 : ℝ) := by exact_mod_cast h𝒢.2.1.card_pos
  exact h𝒢.half_subfamily (filter_subset _ 𝒢)
    (card_pos.mp (by exact_mod_cast (show (0 : ℝ) < (#𝒢' : ℝ) by linarith))) (by linarith)

private lemma isTIntersecting_of_spread_links {n t t₀ : ℕ} {r : ℝ}
    {ℱ 𝒮 : Finset (Finset (Fin n × Fin n))}
    (hn : 1 ≤ n) (ht₀ : t₀ ≤ t)
    (hℱ : ℱ ⊆ BooleanFunction.perfectMatchingGraphs n)
    (hℱint : (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t)
    (hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) ≤ r / 2)
    (hwit : ∀ S ∈ 𝒮, ∃ 𝒢 : Finset (Finset (Fin n × Fin n)),
      𝒢.IsRSpread r ∧ ∀ P ∈ 𝒢, Disjoint P S ∧ P ∪ S ∈ ℱ)
    (hbinom : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, #(S₁ ∩ S₂) < t₀ →
      let x := t - #(S₁ ∩ S₂)
      let c := (x - 1) / 2 + 1
      ((#(S₂ \ S₁)).choose c : ℝ) * r⁻¹ ^ c ≤ 1 / 2) :
    (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t₀ := by
  intro S₁ hS₁ S₂ hS₂
  by_contra hlt
  replace hlt : #(S₁ ∩ S₂) < t₀ := Nat.lt_of_not_ge hlt
  set x : ℕ := t - #(S₁ ∩ S₂)
  set m : ℕ := (x - 1) / 2
  obtain ⟨𝒢₁, h𝒢₁_sp, h𝒢₁_mem⟩ := hwit S₁ hS₁
  obtain ⟨𝒢₂, h𝒢₂_sp, h𝒢₂_mem⟩ := hwit S₂ hS₂
  have hlt_symm : #(S₂ ∩ S₁) < t₀ := by rwa [inter_comm]
  have hx_symm : t - #(S₂ ∩ S₁) = x := by rw [inter_comm]
  have hbin₁ : ((#(S₂ \ S₁)).choose (m + 1) : ℝ) * r⁻¹ ^ (m + 1) ≤ 1 / 2 :=
    hbinom S₁ hS₁ S₂ hS₂ hlt
  have hbin₂ : ((#(S₁ \ S₂)).choose (m + 1) : ℝ) * r⁻¹ ^ (m + 1) ≤ 1 / 2 := by
    simpa [m, hx_symm] using hbinom S₂ hS₂ S₁ hS₁ hlt_symm
  have hsz₁ : ∀ P ∈ 𝒢₁.filter (fun P ↦ #(P ∩ (S₂ \ S₁)) ≤ m), #P ≤ n := fun P hP ↦ by
    obtain ⟨σ, hσ⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp
      (hℱ (h𝒢₁_mem P (mem_filter.mp hP).1).2)
    exact (card_le_card subset_union_left).trans_eq (hσ ▸ BooleanFunction.card_permGraph n σ)
  have hsz₂ : ∀ P ∈ 𝒢₂.filter (fun P ↦ #(P ∩ (S₁ \ S₂)) ≤ m), #P ≤ n := fun P hP ↦ by
    obtain ⟨σ, hσ⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp
      (hℱ (h𝒢₂_mem P (mem_filter.mp hP).1).2)
    exact (card_le_card subset_union_left).trans_eq (hσ ▸ BooleanFunction.card_permGraph n σ)
  obtain ⟨P₁, hP₁, P₂, hP₂, hdisj⟩ := exists_disjoint_of_isRSpread_paper hn
    (isRSpread_half_filter_inter_le h𝒢₁_sp (S₂ \ S₁) m hbin₁)
    (isRSpread_half_filter_inter_le h𝒢₂_sp (S₁ \ S₂) m hbin₂)
    hsz₁ hsz₂ hr_log
  obtain ⟨hP₁𝒢, hP₁card⟩ := mem_filter.mp hP₁
  obtain ⟨hP₂𝒢, hP₂card⟩ := mem_filter.mp hP₂
  have hsub_inter : (P₁ ∪ S₁) ∩ (P₂ ∪ S₂) ⊆
      (S₁ ∩ S₂) ∪ (P₁ ∩ (S₂ \ S₁)) ∪ (P₂ ∩ (S₁ \ S₂)) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_inter.mp hz
    by_cases hzS₁ : z ∈ S₁
    · by_cases hzS₂ : z ∈ S₂
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hzS₁, hzS₂⟩))
      · have hzP₂ : z ∈ P₂ := (mem_union.mp hz₂).resolve_right hzS₂
        exact mem_union_right _ (mem_inter.mpr ⟨hzP₂, mem_sdiff.mpr ⟨hzS₁, hzS₂⟩⟩)
    · have hzP₁ : z ∈ P₁ := (mem_union.mp hz₁).resolve_right hzS₁
      have hznotP₂ : z ∉ P₂ := disjoint_left.mp hdisj hzP₁
      have hzS₂ : z ∈ S₂ := (mem_union.mp hz₂).resolve_left hznotP₂
      exact mem_union_left _ (mem_union_right _
        (mem_inter.mpr ⟨hzP₁, mem_sdiff.mpr ⟨hzS₂, hzS₁⟩⟩))
  have hcard_inter : #((P₁ ∪ S₁) ∩ (P₂ ∪ S₂)) ≤ #(S₁ ∩ S₂) + m + m := calc
    #((P₁ ∪ S₁) ∩ (P₂ ∪ S₂))
        ≤ #((S₁ ∩ S₂) ∪ (P₁ ∩ (S₂ \ S₁)) ∪ (P₂ ∩ (S₁ \ S₂))) := card_le_card hsub_inter
    _ ≤ #(S₁ ∩ S₂) + #(P₁ ∩ (S₂ \ S₁)) + #(P₂ ∩ (S₁ \ S₂)) :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ #(S₁ ∩ S₂) + m + m := Nat.add_le_add (Nat.add_le_add_left hP₁card _) hP₂card
  have hℱ_ge : t ≤ #((P₁ ∪ S₁) ∩ (P₂ ∪ S₂)) :=
    hℱint (h𝒢₁_mem P₁ hP₁𝒢).2 (h𝒢₂_mem P₂ hP₂𝒢).2
  dsimp only [m, x] at hcard_inter
  omega

private lemma greedy_core_extract {n q : ℕ} {r thresh : ℝ}
    {ℱ : Finset (Finset (Fin n × Fin n))}
    (hstep : ∀ ℱc : Finset (Finset (Fin n × Fin n)), ℱc ⊆ ℱ → thresh ≤ (#ℱc : ℝ) →
      ∃ Y : Finset (Fin n × Fin n),
        Y.IsPartialPerm n ∧ #Y ≤ q ∧ (ℱc.linkAt Y).IsRSpread r) :
    ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
      (∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ q) ∧
      ((#(ℱ \ ℱ.starUnion 𝒮) : ℝ) < thresh) ∧
      (∀ S ∈ 𝒮, ∃ 𝒢 : Finset (Finset (Fin n × Fin n)),
        𝒢.IsRSpread r ∧ ∀ P ∈ 𝒢, Disjoint P S ∧ P ∪ S ∈ ℱ) := by
  suffices hrec : ∀ (m : ℕ) (ℱc 𝒮 : Finset (Finset (Fin n × Fin n))),
      #ℱc = m → ℱc ⊆ ℱ → ℱ \ ℱc ⊆ ℱ.starUnion 𝒮 →
      (∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ q) →
      (∀ S ∈ 𝒮, ∃ 𝒢 : Finset (Finset (Fin n × Fin n)),
        𝒢.IsRSpread r ∧ ∀ P ∈ 𝒢, Disjoint P S ∧ P ∪ S ∈ ℱ) →
      ∃ 𝒮' : Finset (Finset (Fin n × Fin n)),
        (∀ S ∈ 𝒮', S.IsPartialPerm n ∧ #S ≤ q) ∧
        ((#(ℱ \ ℱ.starUnion 𝒮') : ℝ) < thresh) ∧
        (∀ S ∈ 𝒮', ∃ 𝒢 : Finset (Finset (Fin n × Fin n)),
          𝒢.IsRSpread r ∧ ∀ P ∈ 𝒢, Disjoint P S ∧ P ∪ S ∈ ℱ) by
    exact hrec #ℱ ℱ ∅ rfl Subset.rfl (by simp) (by simp) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ℱc 𝒮 hm hℱc_sub hcov h𝒮_sz hwit
    by_cases hlt : (#ℱc : ℝ) < thresh
    · refine ⟨𝒮, h𝒮_sz, ?_, hwit⟩
      have hrem_sub : ℱ \ ℱ.starUnion 𝒮 ⊆ ℱc := fun A hA ↦ by
        obtain ⟨hAℱ, hAnot⟩ := mem_sdiff.mp hA
        by_contra hAc
        exact hAnot (hcov (mem_sdiff.mpr ⟨hAℱ, hAc⟩))
      exact (Nat.cast_le.mpr (card_le_card hrem_sub)).trans_lt hlt
    · obtain ⟨Y, hYperm, hYq, hYsp⟩ := hstep ℱc hℱc_sub (not_lt.mp hlt)
      have hYstar_pos : 0 < #(ℱc.starAt Y) := by
        rw [← card_linkAt]; exact hYsp.2.1.card_pos
      have hm_lt : #(ℱc \ ℱc.starAt Y) < m := by
        have hle := card_starAt_le_card ℱc Y
        rw [card_sdiff_of_subset (starAt_subset ℱc Y)]; omega
      refine ih _ hm_lt (ℱc \ ℱc.starAt Y) (insert Y 𝒮) rfl (sdiff_subset.trans hℱc_sub)
        (fun A hA ↦ ?_)
        (fun S hS ↦ (mem_insert.mp hS).elim (fun hEq ↦ hEq ▸ ⟨hYperm, hYq⟩) (h𝒮_sz S))
        (fun S hS ↦ (mem_insert.mp hS).elim (fun hEq ↦ ?_) (hwit S))
      · obtain ⟨hAℱ, hAnot⟩ := mem_sdiff.mp hA
        by_cases hAc : A ∈ ℱc
        · have hAstar : A ∈ ℱc.starAt Y := by
            by_contra hns; exact hAnot (mem_sdiff.mpr ⟨hAc, hns⟩)
          exact mem_starUnion.mpr ⟨hAℱ, Y, mem_insert_self Y 𝒮, (mem_starAt.mp hAstar).2⟩
        · exact starUnion_mono_right ℱ (subset_insert Y 𝒮) (hcov (mem_sdiff.mpr ⟨hAℱ, hAc⟩))
      · rw [hEq]
        refine ⟨ℱc.linkAt Y, hYsp, fun P hP ↦ ?_⟩
        obtain ⟨hdisj, hPU⟩ := mem_linkAt.mp hP
        exact ⟨hdisj, hℱc_sub hPU⟩

end Helpers

/-! ### 1. Iterative Spread Approximation and Strong Density Boost -/

section IterativeSpreadApprox

/-- Spread-approximation assertion at step `i`: every `t`-intersecting subfamily `ℱ` of
`BooleanFunction.perfectMatchingGraphs n` admits a `(t - ⌊√n⌋)`-intersecting core family `𝒮`
of partial permutations of cardinality at most `t + ⌊(1 - δ)^i * (n - t)⌋` leaving strictly fewer
than `(2^i / n^M) * (n - t)!` uncovered elements. -/
def IterSpreadApprox (δ M : ℝ) (n t i : ℕ) : Prop :=
  ∀ ℱ : Finset (Finset (Fin n × Fin n)),
    ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
    (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
    ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
      (∀ S ∈ 𝒮, S.IsPartialPerm n ∧
        S.card ≤ t + Nat.floor ((1 - δ) ^ i * ((n - t : ℕ) : ℝ))) ∧
      ((#(ℱ \ ℱ.starUnion 𝒮) : ℝ) < (2 : ℝ) ^ i / (n : ℝ) ^ M * (((n - t).factorial : ℕ) : ℝ)) ∧
      (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting (t - Nat.floor (Real.sqrt n))

/-- Definitional unfolding of `IterSpreadApprox`. -/
theorem iterSpreadApprox_def (δ M : ℝ) (n t i : ℕ) :
    IterSpreadApprox δ M n t i =
      (∀ ℱ : Finset (Finset (Fin n × Fin n)),
        ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
        (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
        ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
          (∀ S ∈ 𝒮, S.IsPartialPerm n ∧
            S.card ≤ t + Nat.floor ((1 - δ) ^ i * ((n - t : ℕ) : ℝ))) ∧
          ((#(ℱ \ ℱ.starUnion 𝒮) : ℝ) < (2 : ℝ) ^ i / (n : ℝ) ^ M *
            (((n - t).factorial : ℕ) : ℝ)) ∧
          (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting (t - Nat.floor (Real.sqrt n))) := by
  rfl

@[simp, grind =]
theorem iterSpreadApprox_iff {δ M : ℝ} {n t i : ℕ} :
    IterSpreadApprox δ M n t i ↔
      ∀ ℱ : Finset (Finset (Fin n × Fin n)),
        ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
        (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
        ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
          (∀ S ∈ 𝒮, S.IsPartialPerm n ∧
            S.card ≤ t + Nat.floor ((1 - δ) ^ i * ((n - t : ℕ) : ℝ))) ∧
          ((#(ℱ \ ℱ.starUnion 𝒮) : ℝ) < (2 : ℝ) ^ i / (n : ℝ) ^ M *
            (((n - t).factorial : ℕ) : ℝ)) ∧
          (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting (t - Nat.floor (Real.sqrt n)) := by
  rfl

/-- Density-boost assertion at step `i`: every `t`-intersecting subfamily `ℱ` of
`BooleanFunction.perfectMatchingGraphs n` with cardinality at least `(2^(i+1) / n^M) * (n - t)!`
has a `(t - ⌊√n⌋)`-element subset `X` whose star has cardinality at least
`(10 * n^(1/2 - δ))^(-((1 - δ)^(i+1) * (n - t))) * |ℱ|`. -/
def IterDensityBoost (δ M : ℝ) (n t i : ℕ) : Prop :=
  ∀ ℱ : Finset (Finset (Fin n × Fin n)),
    ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
    (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
    (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M * (((n - t).factorial : ℕ) : ℝ) ≤ (#ℱ : ℝ) →
    ∃ X : Finset (Fin n × Fin n),
      X.card = t - Nat.floor (Real.sqrt n) ∧
      ((10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ)))⁻¹ *
          (#ℱ : ℝ) ≤
        (#(ℱ.starAt X) : ℝ)

/-- Definitional unfolding of `IterDensityBoost`. -/
theorem iterDensityBoost_def (δ M : ℝ) (n t i : ℕ) :
    IterDensityBoost δ M n t i =
      (∀ ℱ : Finset (Finset (Fin n × Fin n)),
        ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
        (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
        (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M * (((n - t).factorial : ℕ) : ℝ) ≤ (#ℱ : ℝ) →
        ∃ X : Finset (Fin n × Fin n),
          X.card = t - Nat.floor (Real.sqrt n) ∧
          ((10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ)))⁻¹ *
              (#ℱ : ℝ) ≤
            (#(ℱ.starAt X) : ℝ)) := by
  rfl

@[simp, grind =]
theorem iterDensityBoost_iff {δ M : ℝ} {n t i : ℕ} :
    IterDensityBoost δ M n t i ↔
      ∀ ℱ : Finset (Finset (Fin n × Fin n)),
        ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
        (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
        (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M * (((n - t).factorial : ℕ) : ℝ) ≤ (#ℱ : ℝ) →
        ∃ X : Finset (Fin n × Fin n),
          X.card = t - Nat.floor (Real.sqrt n) ∧
          ((10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ)))⁻¹ *
              (#ℱ : ℝ) ≤
            (#(ℱ.starAt X) : ℝ) := by
  rfl

private lemma iter_zero_of_large (δ M : ℝ) {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) :
    IterSpreadApprox δ M n t 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro ℱ hℱ hℱint
  refine ⟨ℱ, fun F hF ↦ ?_, ?_, fun A hA B hB ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp (hℱ hF)
    refine ⟨isPartialPerm_iff.mpr ⟨σ, Subset.rfl⟩, ?_⟩
    rw [BooleanFunction.card_permGraph]
    simp only [pow_zero, one_mul, Nat.floor_natCast]
    omega
  · have hcov : ℱ \ ℱ.starUnion ℱ = ∅ := by
      rw [sdiff_eq_empty_iff_subset]
      intro F hF
      exact mem_starUnion.mpr ⟨hF, F, hF, Subset.rfl⟩
    rw [hcov, card_empty, Nat.cast_zero]
    positivity
  · exact (Nat.sub_le t (Nat.floor (Real.sqrt n))).trans (hℱint hA hB)

private lemma iterSpreadApprox_imp_iterDensityBoost {δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ t i : ℕ,
      (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (1 - δ) ^ i * ((n - t : ℕ) : ℝ) →
      t ≤ n →
      IterSpreadApprox δ M n t i → IterDensityBoost δ M n t i := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h_rpow_2d : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * δ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * δ)).comp tendsto_natCast_atTop_atTop
  have hpow_g : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (δ / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ / 4)).comp tendsto_natCast_atTop_atTop
  have h_const : ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) ≤ (n : ℝ) ∧
      ((n : ℝ) ^ (-(2 * δ))) ≤ 1 / 4 ∧
      ((n : ℝ) ^ (-(2 * δ))) ≤ δ / 4 ∧
      (1 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) ∧
      (72 : ℝ) ≤ (n : ℝ) ^ (δ / 4) := by
    filter_upwards [eventually_ge_atTop 16,
      h_rpow_2d.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      h_rpow_2d.eventually_le_const (by linarith : 0 < δ / 4),
      hpow_g.eventually_ge_atTop 72] with n hn16 h2d_q h2d_d4 hpow72
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact ⟨by exact_mod_cast hn16, h2d_q, h2d_d4, Real.one_le_rpow hn1 (by positivity), hpow72⟩
  filter_upwards [h_const] with n ⟨hn16, h2d_q, h2d_d4, hone_rp, hpow72⟩
  intro t i hi_cond ht hAi ℱ hℱ hℱint hℱcard
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  obtain ⟨𝒮, h𝒮sz, h𝒮rem, h𝒮int⟩ := hAi ℱ hℱ hℱint
  have hrem_half : (#(ℱ \ ℱ.starUnion 𝒮) : ℝ) < (1 / 2 : ℝ) * (#ℱ : ℝ) := by
    have hpow2i : (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M * (((n - t).factorial : ℕ) : ℝ) =
        2 * ((2 : ℝ) ^ i / (n : ℝ) ^ M * (((n - t).factorial : ℕ) : ℝ)) := by
      rw [pow_succ']; ring
    linarith
  have hcov_card : (1 / 2 : ℝ) * (#ℱ : ℝ) ≤ (#(ℱ.starUnion 𝒮) : ℝ) := by
    have hadd : #(ℱ \ ℱ.starUnion 𝒮) + #(ℱ.starUnion 𝒮) = #ℱ :=
      card_sdiff_add_card_eq_card (starUnion_subset ℱ 𝒮)
    have haddR : (#(ℱ \ ℱ.starUnion 𝒮) : ℝ) + (#(ℱ.starUnion 𝒮) : ℝ) = (#ℱ : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hℱ_pos : (0 : ℝ) < (#ℱ : ℝ) := by
    have hfac_pos : (0 : ℝ) < ((n - t).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M := by positivity
    exact lt_of_lt_of_le (mul_pos hpow_pos hfac_pos) hℱcard
  have hstar_ne : (ℱ.starUnion 𝒮).Nonempty :=
    card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #(ℱ.starUnion 𝒮)))
  obtain ⟨F₀, hF₀⟩ := hstar_ne
  obtain ⟨_, S₀, hS₀, _⟩ := mem_starUnion.mp hF₀
  set t' : ℕ := t - Nat.floor (Real.sqrt n)
  set w : ℝ := (1 - δ) ^ i * ((n - t : ℕ) : ℝ)
  set qN : ℕ := t + Nat.floor w
  have hS₀_card : S₀.card ≤ qN := (h𝒮sz S₀ hS₀).2
  have h𝒮_ge : t' ≤ S₀.card := by simpa [t'] using h𝒮int hS₀ hS₀
  have hcov_subs : ℱ.starUnion 𝒮 ⊆ (S₀.powersetCard t').biUnion (fun X ↦ ℱ.starAt X) := by
    intro F hF
    obtain ⟨hFℱ, T, hT, hTF⟩ := mem_starUnion.mp hF
    obtain ⟨X, hXsub, hXcard⟩ := exists_subset_card_eq (h𝒮int hT hS₀)
    exact mem_biUnion.mpr ⟨X, mem_powersetCard.mpr ⟨hXsub.trans inter_subset_right, hXcard⟩,
      mem_starAt.mpr ⟨hFℱ, hXsub.trans (inter_subset_left.trans hTF)⟩⟩
  have hsum_le : (#(ℱ.starUnion 𝒮) : ℝ) ≤ ∑ X ∈ S₀.powersetCard t', (#(ℱ.starAt X) : ℝ) := by
    exact_mod_cast (card_le_card hcov_subs).trans card_biUnion_le
  have hchoose_pos : 0 < S₀.card.choose t' := Nat.choose_pos h𝒮_ge
  have hex_max : ∃ X ∈ S₀.powersetCard t',
      (#(ℱ.starUnion 𝒮) : ℝ) ≤ (S₀.card.choose t' : ℝ) * (#(ℱ.starAt X) : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ X ∈ S₀.powersetCard t', (#(ℱ.starAt X) : ℝ) <
        ∑ _X ∈ S₀.powersetCard t', (#(ℱ.starUnion 𝒮) : ℝ) / (S₀.card.choose t' : ℝ) := by
      refine sum_lt_sum_of_nonempty ?_ fun X hX ↦ ?_
      · obtain ⟨X₀, hX₀sub, hX₀c⟩ := exists_subset_card_eq h𝒮_ge
        exact ⟨X₀, mem_powersetCard.mpr ⟨hX₀sub, hX₀c⟩⟩
      · rw [lt_div_iff₀ (Nat.cast_pos.mpr hchoose_pos), mul_comm]
        exact hall X hX
    rw [sum_const, card_powersetCard, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hchoose_pos).ne'] at hlt
    linarith
  obtain ⟨X, hXmem, hXbound⟩ := hex_max
  refine ⟨X, (mem_powersetCard.mp hXmem).2, ?_⟩
  have hflw_nat : Nat.floor w ≤ n - t := by
    have hfl : (Nat.floor w : ℝ) ≤ w := Nat.floor_le (by positivity)
    have hw_le : w ≤ ((n - t : ℕ) : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ h1δ_pos.le (by linarith))
    exact_mod_cast hfl.trans hw_le
  have hqN_le_n : qN ≤ n := by dsimp [qN]; omega
  set d : ℕ := qN - t'
  have hchoose_le : S₀.card.choose t' ≤ n.choose d := by
    refine (Nat.choose_le_choose t' hS₀_card).trans ?_
    rw [← Nat.choose_symm (by omega : t' ≤ qN)]
    exact Nat.choose_le_choose d hqN_le_n
  have hw1 : (1 : ℝ) ≤ w := hone_rp.trans hi_cond.le
  have hd_ge1 : 1 ≤ d := by
    have h1 : 1 ≤ Nat.floor w := Nat.le_floor (by exact_mod_cast hw1)
    dsimp [d, qN, t']; omega
  have hbin_le : (n.choose d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d :=
    choose_le_exp_mul_div_pow hd_ge1
  have hsqrt_eq : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) ^ (-(2 * δ)) * w := by
    have h1 : Real.sqrt n = (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) * (n : ℝ) ^ (-(2 * δ)) := by
      rw [hsqrt_eq, ← Real.rpow_add hn_pos]; ring_nf
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left hi_cond.le (Real.rpow_pos_of_pos hn_pos _).le
  have hd_le_fls : d ≤ Nat.floor w + Nat.floor (Real.sqrt n) := by
    dsimp [d, qN, t']; omega
  have hd_ge_fl : Nat.floor w ≤ d := by
    dsimp [d, qN, t']; omega
  have hd_real_le : (d : ℝ) ≤ w + Real.sqrt n := by
    have hd_c : (d : ℝ) ≤ (Nat.floor w : ℝ) + (Nat.floor (Real.sqrt n) : ℝ) := by
      exact_mod_cast hd_le_fls
    have hflw : (Nat.floor w : ℝ) ≤ w := Nat.floor_le (by positivity)
    have hfls : (Nat.floor (Real.sqrt n) : ℝ) ≤ Real.sqrt n := Nat.floor_le (Real.sqrt_nonneg n)
    linarith
  have hw_sub1_le_d : w - 1 ≤ (d : ℝ) := by
    have hflw : w - 1 ≤ (Nat.floor w : ℝ) := by linarith [Nat.lt_floor_add_one w]
    have hd_c : (Nat.floor w : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_fl
    linarith
  have hw2 : (2 : ℝ) ≤ w := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by
      have hsq : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hsqrt_eq, Real.le_sqrt (by norm_num) hn_pos.le]; linarith
      exact hsq.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    linarith [hi_cond]
  have hd_lo_half : (1 / 2 : ℝ) * w ≤ (d : ℝ) := by linarith
  have hbase_le' :
      Real.exp 1 * (n : ℝ) / (d : ℝ) ≤ (2 * Real.exp 1) * (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by
    have hn_rpow_eq :
        (n : ℝ) = (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) * (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
      simp [Real.rpow_one]
    have hd_lo : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) ≤ (d : ℝ) := by
      have h1 : (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) ≤ w := hi_cond.le
      linarith
    calc Real.exp 1 * (n : ℝ) / (d : ℝ)
        ≤ Real.exp 1 * (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd_lo
      _ = (2 * Real.exp 1) * (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by
          nth_rw 1 [hn_rpow_eq]
          have hne : (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp
  have hd_w_le : (d : ℝ) ≤ (1 + (n : ℝ) ^ (-(2 * δ))) * w := by linarith
  have hd_sub_w : (d : ℝ) - w ≤ (n : ℝ) ^ (-(2 * δ)) * w := by linarith
  have hd_le_2w : (d : ℝ) ≤ 2 * w := by
    have hmul2 := mul_le_mul_of_nonneg_right
      (by linarith : 1 + (n : ℝ) ^ (-(2 * δ)) ≤ 2) (by positivity : 0 ≤ w)
    linarith
  have h10_rpow_le : (2 : ℝ) * (n.choose d : ℝ) ≤
      (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ)) := by
    have hpow_split :
        ((2 * Real.exp 1) * (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ)) ^ d =
          (2 * Real.exp 1) ^ (d : ℝ) * (n : ℝ) ^ ((d : ℝ) * ((1 / 2 : ℝ) - 2 * δ)) := by
      rw [mul_pow, ← Real.rpow_natCast (2 * Real.exp 1) d, ← Real.rpow_natCast,
        ← Real.rpow_mul hn_pos.le, mul_comm ((1 / 2 : ℝ) - 2 * δ) (d : ℝ)]
    have hcho_le : (2 : ℝ) * (n.choose d : ℝ) ≤
        2 * (2 * Real.exp 1) ^ (d : ℝ) * (n : ℝ) ^ ((d : ℝ) * ((1 / 2 : ℝ) - 2 * δ)) := by
      have hp := pow_le_pow_left₀ (by positivity) hbase_le' d
      rw [hpow_split] at hp
      have := hbin_le.trans hp
      linarith
    have hpref : (2 : ℝ) * (2 * Real.exp 1) ^ (d : ℝ) ≤ (n : ℝ) ^ ((δ / 4) * w) := by
      have h2w : (2 : ℝ) ≤ (2 : ℝ) ^ w := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hw1
      have h6_le : (2 * Real.exp 1) ^ (d : ℝ) ≤ (36 : ℝ) ^ w := by
        calc (2 * Real.exp 1) ^ (d : ℝ)
            ≤ (6 : ℝ) ^ (d : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith [Real.exp_one_lt_three])
                (Nat.cast_nonneg d)
          _ ≤ (6 : ℝ) ^ (2 * w) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hd_le_2w
          _ = ((6 : ℝ) ^ (2 : ℝ)) ^ w := by rw [← Real.rpow_mul (by norm_num)]
          _ = (36 : ℝ) ^ w := by norm_num
      calc (2 : ℝ) * (2 * Real.exp 1) ^ (d : ℝ)
          ≤ (2 : ℝ) ^ w * (36 : ℝ) ^ w := mul_le_mul h2w h6_le
              (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)
        _ = (72 : ℝ) ^ w := by rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
        _ ≤ ((n : ℝ) ^ (δ / 4)) ^ w := Real.rpow_le_rpow (by positivity) hpow72 (by positivity)
        _ = (n : ℝ) ^ ((δ / 4) * w) := by rw [← Real.rpow_mul hn_pos.le]
    have hexp_gap : (d : ℝ) * ((1 / 2 : ℝ) - 2 * δ) + (δ / 4) * w ≤
        (1 - δ) * w * ((1 / 2 : ℝ) - δ) := by
      have habs : ((d : ℝ) - w) * ((1 / 2 : ℝ) - 2 * δ) ≤ (n : ℝ) ^ (-(2 * δ)) * w := by
        by_cases hsign : 0 ≤ (1 / 2 : ℝ) - 2 * δ
        · by_cases hdw : 0 ≤ (d : ℝ) - w
          · have hle1 : (1 / 2 : ℝ) - 2 * δ ≤ 1 := by linarith
            exact (mul_le_mul_of_nonneg_left hle1 hdw).trans (by linarith)
          · have hneg : ((d : ℝ) - w) * ((1 / 2 : ℝ) - 2 * δ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hsign
            exact hneg.trans (by positivity)
        · have h1 : w - (d : ℝ) ≤ 1 := by linarith
          have h2 : ((d : ℝ) - w) * ((1 / 2 : ℝ) - 2 * δ) =
              (w - (d : ℝ)) * (2 * δ - (1 / 2 : ℝ)) := by ring
          have h3 : (w - (d : ℝ)) * (2 * δ - (1 / 2 : ℝ)) ≤ 1 * (1 / 2 : ℝ) :=
            mul_le_mul h1 (by linarith) (by linarith) zero_le_one
          have h4 : (1 / 2 : ℝ) ≤ (n : ℝ) ^ (-(2 * δ)) * w := by
            have hp : (1 : ℝ) ≤ (n : ℝ) ^ (-(2 * δ)) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by
              rw [← Real.rpow_add hn_pos]
              ring_nf
              exact Real.one_le_rpow hn1 (by norm_num)
            have hp2 : (n : ℝ) ^ (-(2 * δ)) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) ≤
                (n : ℝ) ^ (-(2 * δ)) * w :=
              mul_le_mul_of_nonneg_left hi_cond.le (by positivity)
            linarith
          linarith
      have hquad : (1 / 2 : ℝ) - 2 * δ + δ / 2 ≤ (1 - δ) * ((1 / 2 : ℝ) - δ) := by
        nlinarith [sq_nonneg δ]
      have h2w_bd : (n : ℝ) ^ (-(2 * δ)) * w ≤ (δ / 4) * w :=
        mul_le_mul_of_nonneg_right h2d_d4 (by positivity)
      calc (d : ℝ) * ((1 / 2 : ℝ) - 2 * δ) + (δ / 4) * w
          = w * ((1 / 2 : ℝ) - 2 * δ) +
              ((d : ℝ) - w) * ((1 / 2 : ℝ) - 2 * δ) + (δ / 4) * w := by ring
        _ ≤ w * ((1 / 2 : ℝ) - 2 * δ) + (δ / 4) * w + (δ / 4) * w := by linarith
        _ = w * ((1 / 2 : ℝ) - 2 * δ + δ / 2) := by ring
        _ ≤ w * ((1 - δ) * ((1 / 2 : ℝ) - δ)) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = (1 - δ) * w * ((1 / 2 : ℝ) - δ) := by ring
    have hpow_next : (1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ) = (1 - δ) * w := by
      dsimp [w]; rw [pow_succ']; ring
    rw [hpow_next, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, mul_comm ((1 / 2 : ℝ) - δ) ((1 - δ) * w)]
    have h10_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ ((1 - δ) * w) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg h1δ_pos.le (by positivity))
    calc (2 : ℝ) * (n.choose d : ℝ)
        ≤ (n : ℝ) ^ ((δ / 4) * w) * (n : ℝ) ^ ((d : ℝ) * ((1 / 2 : ℝ) - 2 * δ)) :=
          hcho_le.trans (mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hn_pos.le _))
      _ = (n : ℝ) ^ ((d : ℝ) * ((1 / 2 : ℝ) - 2 * δ) + (δ / 4) * w) := by
          rw [← Real.rpow_add hn_pos, add_comm]
      _ ≤ (n : ℝ) ^ ((1 - δ) * w * ((1 / 2 : ℝ) - δ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hexp_gap
      _ ≤ (10 : ℝ) ^ ((1 - δ) * w) * (n : ℝ) ^ ((1 - δ) * w * ((1 / 2 : ℝ) - δ)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) h10_ge1
  have hfin : (#(ℱ.starUnion 𝒮) : ℝ) ≤ (n.choose d : ℝ) * (#(ℱ.starAt X) : ℝ) :=
    hXbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchoose_le) (Nat.cast_nonneg _))
  have hbase_pos : 0 < 10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) := by positivity
  have hmul_pos :
      0 < (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hcov2 : (#ℱ : ℝ) ≤ 2 * (n.choose d : ℝ) * (#(ℱ.starAt X) : ℝ) := by linarith
  have hcov3 : (#ℱ : ℝ) ≤
      (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ)) *
        (#(ℱ.starAt X) : ℝ) :=
    hcov2.trans (mul_le_mul_of_nonneg_right h10_rpow_le (Nat.cast_nonneg _))
  rw [inv_mul_le_iff₀ hmul_pos]
  exact hcov3

private lemma iterDensityBoost_imp_iterSpreadApprox {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t i : ℕ,
      (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (1 - δ) ^ i * ((n - t : ℕ) : ℝ) →
      Nat.floor (Real.sqrt n) ≤ t → t ≤ n →
      IterDensityBoost δ M n t i → IterSpreadApprox δ M n t (i + 1) := by
  have hpow_d2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  have hpow_d : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hpow_2d : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 * δ)).comp tendsto_natCast_atTop_atTop
  have hpow_half : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 900,
    hpow_d2.eventually_ge_atTop 300,
    hpow_d.eventually_ge_atTop (16384 / (5 * δ)),
    hpow_2d.eventually_ge_atTop (max (8 / δ) 10),
    hpow_half.eventually_ge_atTop (M + 1)] with n hn900 hd2_300 hd_log h2d_max hhalf_M
  intro t i hi_cond hsn ht hBi ℱ hℱ hℱint
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hsqrt_eq : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  have hsqrt30 : (30 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (900 : ℝ) ≤ n := by exact_mod_cast hn900
    linarith
  set u : ℕ := n - t
  set w : ℝ := (1 - δ) ^ i * (u : ℝ)
  set w' : ℝ := (1 - δ) ^ (i + 1) * (u : ℝ)
  set q : ℕ := t + Nat.floor w'
  set r : ℝ := 10 * (u : ℝ) / Real.sqrt n
  set thresh : ℝ := (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M * ((u.factorial : ℕ) : ℝ)
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hw_le_u : w ≤ (u : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg u) (pow_le_one₀ h1δ_pos.le (by linarith))
  have hu_gt : (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (u : ℝ) := hi_cond.trans_le hw_le_u
  have hu_ge1 : (1 : ℝ) < (u : ℝ) :=
    (Real.one_le_rpow hn1.le (by positivity)).trans_lt hu_gt
  have hu_pos : (0 : ℝ) < u := by linarith
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hu_div_sqrt : (n : ℝ) ^ (2 * δ) ≤ (u : ℝ) / Real.sqrt n := by
    have hsub : (n : ℝ) ^ (2 * δ) =
        (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hn_pos]; ring_nf
    rw [hsub, hsqrt_eq]
    exact div_le_div_of_nonneg_right hu_gt.le (by positivity)
  have hr_ge100 : (100 : ℝ) ≤ r := by
    have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (2 * δ) := le_of_max_le_right h2d_max
    dsimp [r]
    rw [mul_div_assoc]
    nlinarith
  have hr_le_n : r ≤ (n : ℝ) := by
    have hu_le_n : (u : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
    dsimp [r]
    calc 10 * (u : ℝ) / Real.sqrt n
        ≤ 10 * (n : ℝ) / 10 :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
      _ = (n : ℝ) := by ring
  have hw'_gt : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < w' := by
    have hw'_eq : w' = (1 - δ) * w := by dsimp [w', w]; rw [pow_succ']; ring
    rw [hw'_eq]
    have hhalf_lt : (1 / 2 : ℝ) < 1 - δ := by linarith
    calc (1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)
        < (1 - δ) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) :=
          mul_lt_mul_of_pos_right hhalf_lt (by positivity)
      _ < (1 - δ) * w := mul_lt_mul_of_pos_left hi_cond h1δ_pos
  have hstep : ∀ ℱc : Finset (Finset (Fin n × Fin n)), ℱc ⊆ ℱ → thresh ≤ (#ℱc : ℝ) →
      ∃ Y : Finset (Fin n × Fin n),
        Y.IsPartialPerm n ∧ #Y ≤ q ∧ (ℱc.linkAt Y).IsRSpread r := by
    intro ℱc hℱc_sub hge
    have hℱc_pm : ℱc ⊆ BooleanFunction.perfectMatchingGraphs n := hℱc_sub.trans hℱ
    have hℱc_int : (ℱc : Set (Finset (Fin n × Fin n))).IsTIntersecting t :=
      fun A hA B hB ↦ hℱint (hℱc_sub hA) (hℱc_sub hB)
    obtain ⟨X, hXcard, hXstar⟩ := hBi ℱc hℱc_pm hℱc_int hge
    have hthresh_pos : 0 < thresh := by
      have : (0 : ℝ) < u.factorial := Nat.cast_pos.mpr u.factorial_pos
      dsimp [thresh]; positivity
    have hXne : (ℱc.starAt X).Nonempty := by
      have hℱc_pos : 0 < (#ℱc : ℝ) := hthresh_pos.trans_le hge
      have hmul_pos : 0 <
          ((10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ w')⁻¹ * (#ℱc : ℝ) := by positivity
      exact card_pos.mp (by exact_mod_cast hmul_pos.trans_le hXstar)
    obtain ⟨Y, _, _, hYsp, hYheavy, hYne⟩ := exists_superset_linkAt_isRSpread hr_pos hXne
    have hYperm : Y.IsPartialPerm n := isPartialPerm_of_starAt_nonempty hℱc_pm hYne
    have hYn : #Y ≤ n := card_le_of_isPartialPerm hYperm
    refine ⟨Y, hYperm, ?_, hYsp⟩
    by_contra hYq
    replace hYq : q < #Y := not_le.mp hYq
    set s : ℕ := Nat.floor (Real.sqrt n)
    set k : ℕ := #Y - t
    have hk_ge : Nat.floor w' + 1 ≤ k := by dsimp [k, q] at *; omega
    have hk_le_u : k ≤ u := by dsimp [k, u]; omega
    have hY_sub_X : #Y - #X = k + s := by rw [hXcard]; dsimp [k, s, q] at *; omega
    have hn_sub_Y : n - #Y = u - k := by dsimp [k, u, q] at *; omega
    have hw'_lt_k : w' < (k : ℝ) := by
      have h1 : w' < (Nat.floor w' : ℝ) + 1 := Nat.lt_floor_add_one w'
      have h2 : (Nat.floor w' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    have hstarY_le : (#(ℱc.starAt Y) : ℝ) ≤ ((u - k).factorial : ℝ) := by
      rw [← hn_sub_Y]; exact_mod_cast card_starAt_le_factorial_sub hℱc_pm Y
    have hfac_le : ((u - k).factorial : ℝ) ≤ (Real.exp 1 / (u : ℝ)) ^ k * (u.factorial : ℝ) := by
      have hdiv := div_exp_pow_sub_mul_factorial_le (by omega : u - k ≤ u)
      rw [show u - (u - k) = k by omega] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (Real.exp 1 / (u : ℝ)) ^ k)
      have hcancel : (Real.exp 1 / (u : ℝ)) ^ k * ((u : ℝ) / Real.exp 1) ^ k = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ hu_pos.ne', div_self (Real.exp_pos 1).ne', one_pow]
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    have hstarX_le : (#(ℱc.starAt X) : ℝ) ≤
        (10 * Real.exp 1 / Real.sqrt n) ^ k * r ^ s * (u.factorial : ℝ) := by
      rw [hY_sub_X] at hYheavy
      have h1 : (#(ℱc.starAt X) : ℝ) ≤ r ^ (k + s) * (#(ℱc.starAt Y) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hYheavy (pow_nonneg hr_pos.le (k + s))
        rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul] at hm
      have h2 : r ^ (k + s) * (Real.exp 1 / (u : ℝ)) ^ k =
          (10 * Real.exp 1 / Real.sqrt n) ^ k * r ^ s := by
        rw [pow_add, mul_right_comm (r ^ k), ← mul_pow]
        congr 2
        dsimp [r]
        field_simp [hu_pos.ne']
      calc (#(ℱc.starAt X) : ℝ)
          ≤ r ^ (k + s) * ((Real.exp 1 / (u : ℝ)) ^ k * (u.factorial : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left (hstarY_le.trans hfac_le) (by positivity))
        _ = (r ^ (k + s) * (Real.exp 1 / (u : ℝ)) ^ k) * (u.factorial : ℝ) := by ring
        _ = (10 * Real.exp 1 / Real.sqrt n) ^ k * r ^ s * (u.factorial : ℝ) := by rw [h2]
    have h10e_le1 : 10 * Real.exp 1 / Real.sqrt n ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.exp_one_lt_three]
    have h10e_pow : (10 * Real.exp 1 / Real.sqrt n) ^ k ≤
        (10 * Real.exp 1 / Real.sqrt n) ^ w' := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) h10e_le1 hw'_lt_k.le
    have hprod_w' : (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ w' *
        (10 * Real.exp 1 / Real.sqrt n) ^ w' ≤ (n : ℝ) ^ (-(δ / 2) * w') := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have hbase_eq : 10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) * (10 * Real.exp 1 / Real.sqrt n) =
          100 * Real.exp 1 * (n : ℝ) ^ (-δ) := by
        rw [hsqrt_eq]
        have hsub : (n : ℝ) ^ ((1 / 2 : ℝ) - δ) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-δ) := by
          rw [← Real.rpow_sub hn_pos]; ring_nf
        calc 10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) * (10 * Real.exp 1 / (n : ℝ) ^ (1 / 2 : ℝ))
            = 100 * Real.exp 1 * ((n : ℝ) ^ ((1 / 2 : ℝ) - δ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = 100 * Real.exp 1 * (n : ℝ) ^ (-δ) := by rw [hsub]
      have hbase_le : 100 * Real.exp 1 * (n : ℝ) ^ (-δ) ≤ (n : ℝ) ^ (-(δ / 2)) := by
        have h300 : 100 * Real.exp 1 ≤ (n : ℝ) ^ (δ / 2) := by
          linarith [Real.exp_one_lt_three]
        calc 100 * Real.exp 1 * (n : ℝ) ^ (-δ)
            ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_right h300 (by positivity)
          _ = (n : ℝ) ^ (-(δ / 2)) := by rw [← Real.rpow_add hn_pos]; ring_nf
      calc (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) * (10 * Real.exp 1 / Real.sqrt n)) ^ w'
          = (100 * Real.exp 1 * (n : ℝ) ^ (-δ)) ^ w' := by rw [hbase_eq]
        _ ≤ ((n : ℝ) ^ (-(δ / 2))) ^ w' :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
        _ = (n : ℝ) ^ (-(δ / 2) * w') := by rw [← Real.rpow_mul hn_pos.le]
    have hrs_le : r ^ s ≤ (n : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ)) := by
      have hs_le : (s : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hsqrt_eq]; exact Nat.floor_le (Real.sqrt_nonneg n)
      calc r ^ s ≤ (n : ℝ) ^ s := pow_le_pow_left₀ hr_pos.le hr_le_n s
        _ = (n : ℝ) ^ (s : ℝ) := (Real.rpow_natCast (n : ℝ) s).symm
        _ ≤ (n : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1.le hs_le
    have hexp_lt : (n : ℝ) ^ (1 / 2 : ℝ) - (δ / 2) * w' < -M := by
      have h8d : 8 / δ ≤ (n : ℝ) ^ (2 * δ) := le_of_max_le_left h2d_max
      have h2_le : 2 ≤ (δ / 4) * (n : ℝ) ^ (2 * δ) := by
        have hm := mul_le_mul_of_nonneg_left h8d (by positivity : 0 ≤ δ / 4)
        have hcancel : (δ / 4) * (8 / δ) = 2 := by field_simp [hδ0.ne']; ring
        rwa [hcancel] at hm
      have hrp_split : (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) =
          (n : ℝ) ^ (2 * δ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      have hw'_lo : 2 * (n : ℝ) ^ (1 / 2 : ℝ) < (δ / 2) * w' := calc
        2 * (n : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((δ / 4) * (n : ℝ) ^ (2 * δ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = (δ / 2) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) := by
              rw [hrp_split]; ring
        _ < (δ / 2) * w' := mul_lt_mul_of_pos_left hw'_gt (by positivity)
      linarith
    have hcoef_lt : (n : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) - (δ / 2) * w') <
        (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M := by
      have h1 := Real.rpow_lt_rpow_of_exponent_lt hn1 hexp_lt
      rw [Real.rpow_neg hn_pos.le, ← one_div] at h1
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
      exact h1.trans_le (div_le_div_of_nonneg_right h2ge1 (by positivity))
    have hℱc_lt : (#ℱc : ℝ) < thresh := by
      have h1 : (#ℱc : ℝ) ≤ (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ w' * (#(ℱc.starAt X) : ℝ) :=
        (inv_mul_le_iff₀ (by positivity)).mp hXstar
      calc (#ℱc : ℝ)
          ≤ (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ w' *
              ((10 * Real.exp 1 / Real.sqrt n) ^ k * r ^ s * (u.factorial : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hstarX_le (by positivity))
        _ ≤ (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ w' *
              ((10 * Real.exp 1 / Real.sqrt n) ^ w' * r ^ s * (u.factorial : ℝ)) := by
            gcongr
        _ = ((10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ w' *
              (10 * Real.exp 1 / Real.sqrt n) ^ w') * r ^ s * (u.factorial : ℝ) := by ring
        _ ≤ (n : ℝ) ^ (-(δ / 2) * w') * (n : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ)) *
              (u.factorial : ℝ) := by
            gcongr
        _ = (n : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ) - (δ / 2) * w') * (u.factorial : ℝ) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
        _ < thresh := mul_lt_mul_of_pos_right hcoef_lt (Nat.cast_pos.mpr u.factorial_pos)
    linarith
  obtain ⟨𝒮, h𝒮_sz, h𝒮_rem, hwit⟩ := greedy_core_extract hstep
  refine ⟨𝒮, h𝒮_sz, h𝒮_rem, ?_⟩
  have hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) ≤ r / 2 := by
    calc (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ)
        ≤ (16384 / δ) * (n : ℝ) ^ δ := logb_two_mul_le_rpow (by omega) hδ0
      _ = 5 * ((16384 / (5 * δ)) * (n : ℝ) ^ δ) := by ring
      _ ≤ 5 * ((n : ℝ) ^ δ * (n : ℝ) ^ δ) := by gcongr
      _ = 5 * (n : ℝ) ^ (2 * δ) := by rw [← Real.rpow_add hn_pos]; ring_nf
      _ ≤ r / 2 := by dsimp [r]; rw [mul_div_assoc]; linarith
  refine isTIntersecting_of_spread_links (by omega) (Nat.sub_le t _) hℱ hℱint hr_log hwit ?_
  intro S₁ _ S₂ hS₂ hlt
  set x : ℕ := t - #(S₁ ∩ S₂)
  set c : ℕ := (x - 1) / 2 + 1
  have hS₂_le_n : #S₂ ≤ n := card_le_of_isPartialPerm (h𝒮_sz S₂ hS₂).1
  have hdiff_le : #(S₂ \ S₁) ≤ u + x := by
    have hsd : #(S₂ \ S₁) = #S₂ - #(S₁ ∩ S₂) := by rw [card_sdiff, inter_comm]
    dsimp [u, x] at *; omega
  have hfl_ge30 : 30 ≤ Nat.floor (Real.sqrt n) := Nat.le_floor (by exact_mod_cast hsqrt30)
  have hc_ge2 : 2 ≤ c := by dsimp [c, x]; omega
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by dsimp [x]; omega : 0 < x)
  have hsqrt_lt_x : Real.sqrt n ≤ (x : ℝ) := by
    have h1 : Real.sqrt n < (Nat.floor (Real.sqrt n) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Nat.floor (Real.sqrt n) + 1 ≤ x := by dsimp [x]; omega
    have h2R : (Nat.floor (Real.sqrt n) : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast h2
    linarith
  have hx2_le_c : (x : ℝ) / 2 ≤ (c : ℝ) := by
    have : x ≤ 2 * c := by dsimp [c]; omega
    have hR : (x : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast this
    linarith
  have hbase_le : Real.exp 1 * ((u + x : ℕ) : ℝ) / ((c : ℝ) * r) ≤ 2 / 3 := by
    have huxr : (u : ℝ) / ((x : ℝ) * r) ≤ 1 / 10 := by
      have heq : (u : ℝ) / ((x : ℝ) * r) = Real.sqrt n / (10 * (x : ℝ)) := by
        dsimp [r]; field_simp [hu_pos.ne']
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    calc Real.exp 1 * ((u + x : ℕ) : ℝ) / ((c : ℝ) * r)
        ≤ Real.exp 1 * ((u : ℝ) + (x : ℝ)) / (((x : ℝ) / 2) * r) := by
          push_cast
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hx2_le_c hr_pos.le)
      _ = 2 * Real.exp 1 * ((u : ℝ) / ((x : ℝ) * r)) + 2 * Real.exp 1 / r := by
          field_simp [hx_pos.ne', hr_pos.ne']
      _ ≤ 2 * 3 * (1 / 10 : ℝ) + 2 * 3 / 100 := by
          have he3 := Real.exp_one_lt_three.le
          have h1 : 2 * Real.exp 1 * ((u : ℝ) / ((x : ℝ) * r)) ≤ 2 * 3 * (1 / 10 : ℝ) :=
            mul_le_mul (by linarith) huxr (by positivity) (by norm_num)
          have h2 : 2 * Real.exp 1 / r ≤ 2 * 3 / 100 :=
            div_le_div₀ (by norm_num) (by linarith) (by norm_num) hr_ge100
          linarith
      _ ≤ 2 / 3 := by norm_num
  calc ((#(S₂ \ S₁)).choose c : ℝ) * r⁻¹ ^ c
      ≤ ((u + x).choose c : ℝ) * r⁻¹ ^ c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose c hdiff_le)
          (by positivity)
    _ ≤ (Real.exp 1 * ((u + x : ℕ) : ℝ) / (c : ℝ)) ^ c * r⁻¹ ^ c :=
        mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow (by omega)) (by positivity)
    _ = (Real.exp 1 * ((u + x : ℕ) : ℝ) / ((c : ℝ) * r)) ^ c := by
        rw [← mul_pow, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    _ ≤ (2 / 3 : ℝ) ^ c := pow_le_pow_left₀ (by positivity) hbase_le c
    _ ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc_ge2
    _ ≤ 1 / 2 := by norm_num

/-- **Iterative spread approximation and density boost**: for any `δ ∈ (0, 1 / 2)` and `M : ℝ`,
for all sufficiently large `n`, all `t` with `⌊√n⌋ ≤ t`, and all `i : ℕ` with
`n ^ (1 / 2 + 2 * δ) < (1 - δ) ^ i * (n - t)`, both `IterSpreadApprox δ M n t i` and
`IterDensityBoost δ M n t i` hold. -/
theorem iterative_spread_approx_and_density_boost {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      Nat.floor (Real.sqrt n) ≤ t →
      ∀ i : ℕ, (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (1 - δ) ^ i * ((n - t : ℕ) : ℝ) →
        IterSpreadApprox δ M n t i ∧ IterDensityBoost δ M n t i := by
  filter_upwards [eventually_ge_atTop 1,
    iterSpreadApprox_imp_iterDensityBoost (M := M) hδ0 hδ1,
    iterDensityBoost_imp_iterSpreadApprox hδ0 hδ1 M] with n hn1 hAB hBA
  intro t hsn i
  induction i with
  | zero =>
    intro hi0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have ht : t ≤ n := by
      have hpos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
        have hrp : 0 < (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by positivity
        simpa using hrp.trans hi0
      have hnt : 0 < n - t := by exact_mod_cast hpos
      omega
    have hA0 := iter_zero_of_large δ M hn1 ht
    exact ⟨hA0, hAB t 0 hi0 ht hA0⟩
  | succ i ih =>
    intro hi1
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hi0 : (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (1 - δ) ^ i * ((n - t : ℕ) : ℝ) := by
      have hle : (1 - δ) ^ (i + 1) * ((n - t : ℕ) : ℝ) ≤ (1 - δ) ^ i * ((n - t : ℕ) : ℝ) := by
        rw [pow_succ', mul_assoc]
        exact mul_le_of_le_one_left
          (mul_nonneg (pow_nonneg h1δ_pos.le i) (Nat.cast_nonneg _)) (by linarith)
      exact hi1.trans_le hle
    have ht : t ≤ n := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hpos : (0 : ℝ) < (1 - δ) ^ i * ((n - t : ℕ) : ℝ) :=
        (Real.rpow_pos_of_pos hn_pos _).trans hi0
      have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) :=
        pos_of_mul_pos_right hpos (pow_nonneg h1δ_pos.le i)
      have hnt : 0 < n - t := by exact_mod_cast hnt_pos
      omega
    obtain ⟨_, hBi⟩ := ih hi0
    have hAi1 := hBA t i hi0 hsn ht hBi
    exact ⟨hAi1, hAB t (i + 1) hi1 ht hAi1⟩

/-- **Strong density boost**: for any `δ ∈ (0, 1 / 2)` and all sufficiently large `n`, if
`⌊√n⌋ ≤ t`, `n ^ (1 / 2 + 2 * δ) < n - t`, and `ℱ ⊆ BooleanFunction.perfectMatchingGraphs n` is a
`t`-intersecting family with `(1 / n) * (n - t)! ≤ |ℱ|`, then there exists a subset `X` of
cardinality `t - ⌊√n⌋` such that `(n ^ (n ^ (1 / 2 + 2 * δ)))⁻¹ * |ℱ| ≤ |ℱ.starAt X|`. -/
theorem strong_density_boost {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      Nat.floor (Real.sqrt n) ≤ t →
      (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < ((n - t : ℕ) : ℝ) →
      ∀ ℱ : Finset (Finset (Fin n × Fin n)),
        ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
        (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
        (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) ≤ (#ℱ : ℝ) →
        ∃ X : Finset (Fin n × Fin n),
          X.card = t - Nat.floor (Real.sqrt n) ∧
          ((n : ℝ) ^ ((n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)))⁻¹ * (#ℱ : ℝ) ≤ (#(ℱ.starAt X) : ℝ) := by
  let M : ℝ := 1 / δ + 2
  have hpow_hd : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 2 : ℝ) + δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (1 / 2 : ℝ) + δ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,
    hpow_hd.eventually_ge_atTop 10,
    iterative_spread_approx_and_density_boost hδ0 hδ1 M] with n hn3 hn_10 h_iter
  intro t hsn hu_gt ℱ hℱ hℱint hℱcard
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hone_rp : (1 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) :=
    Real.one_le_rpow hn1 (by positivity)
  set u : ℕ := n - t
  have h_idx_lt : ∀ j : ℕ, (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (1 - δ) ^ j * (u : ℝ) →
      (j : ℝ) < Real.log n / δ := by
    intro j hj
    have h1 : (1 : ℝ) < (1 - δ) ^ j * (n : ℝ) := by
      have hpow_pos : 0 < (1 - δ) ^ j := pow_pos (by linarith) j
      have hu_le_n : (u : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
      exact (hone_rp.trans_lt hj).trans_le (mul_le_mul_of_nonneg_left hu_le_n hpow_pos.le)
    have hpow_exp : (1 - δ) ^ j ≤ Real.exp (-((j : ℝ) * δ)) := by
      calc (1 - δ) ^ j ≤ (Real.exp (-δ)) ^ j :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) j
        _ = Real.exp (-((j : ℝ) * δ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_lt : Real.exp ((j : ℝ) * δ) < (n : ℝ) := by
      have h2 : (1 : ℝ) < Real.exp (-((j : ℝ) * δ)) * (n : ℝ) :=
        h1.trans_le (mul_le_mul_of_nonneg_right hpow_exp hn_pos.le)
      have hmul := mul_lt_mul_of_pos_left h2 (Real.exp_pos ((j : ℝ) * δ))
      rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    rw [lt_div_iff₀ hδ0, ← Real.log_exp ((j : ℝ) * δ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  let K : ℕ := Nat.floor (Real.log n / δ) + 1
  let S_idx : Finset ℕ := (Finset.range (K + 1)).filter
    (fun j ↦ (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (1 - δ) ^ j * (u : ℝ))
  have h0_mem : 0 ∈ S_idx := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos K), ?_⟩
    simpa [u] using hu_gt
  let i : ℕ := S_idx.max' ⟨0, h0_mem⟩
  have hi_cond : (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (1 - δ) ^ i * (u : ℝ) :=
    (mem_filter.mp (max'_mem S_idx ⟨0, h0_mem⟩)).2
  have hi_lt_log : (i : ℝ) < Real.log n / δ := h_idx_lt i hi_cond
  have hi_lt_K : i < K := by
    have hK : Real.log n / δ < (K : ℝ) := by
      dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    exact_mod_cast hi_lt_log.trans hK
  have hi1_le : (1 - δ) ^ (i + 1) * (u : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by
    by_contra hgt
    have hmem1 : i + 1 ∈ S_idx :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), not_le.mp hgt⟩
    have hle := le_max' S_idx (i + 1) hmem1
    omega
  have h2pow_le : (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M ≤ 1 / (n : ℝ) := by
    have hlog1 : 1 < Real.log n := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1)
        (Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3))
    have hexp_i1 : ((i + 1 : ℕ) : ℝ) ≤ (M - 1) * Real.log n := by
      have hM1 : M - 1 = 1 / δ + 1 := by dsimp [M]; ring
      rw [hM1, add_mul, one_mul, one_div_mul_eq_div]
      push_cast; linarith
    have h2_le_rpow : (2 : ℝ) ^ (i + 1) ≤ (n : ℝ) ^ (M - 1) := calc
      (2 : ℝ) ^ (i + 1) ≤ (Real.exp 1) ^ (i + 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) (i + 1)
      _ = Real.exp ((i + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp ((M - 1) * Real.log n) := Real.exp_le_exp.mpr hexp_i1
      _ = (n : ℝ) ^ (M - 1) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have hnM : (n : ℝ) ^ M = (n : ℝ) ^ (M - 1) * (n : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne' (M - 1), sub_add_cancel]
    rw [hnM, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) hn_pos)]
    calc (2 : ℝ) ^ (i + 1) ≤ (n : ℝ) ^ (M - 1) := h2_le_rpow
      _ = 1 / (n : ℝ) * ((n : ℝ) ^ (M - 1) * (n : ℝ)) := by field_simp [hn_pos.ne']
  have hℱcard_i : (2 : ℝ) ^ (i + 1) / (n : ℝ) ^ M * ((u.factorial : ℕ) : ℝ) ≤ (#ℱ : ℝ) :=
    (mul_le_mul_of_nonneg_right h2pow_le (Nat.cast_nonneg _)).trans hℱcard
  obtain ⟨X, hXcard, hXstar⟩ := (h_iter t hsn i hi_cond).2 ℱ hℱ hℱint hℱcard_i
  refine ⟨X, hXcard, ?_⟩
  have h10_ge1 : (1 : ℝ) ≤ 10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ) := Real.one_le_rpow hn1 (by linarith)
    linarith
  have h10_le_n : 10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ (n : ℝ) := calc
    10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)
        ≤ (n : ℝ) ^ ((1 / 2 : ℝ) + δ) * (n : ℝ) ^ ((1 / 2 : ℝ) - δ) :=
          mul_le_mul_of_nonneg_right hn_10 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (((1 / 2 : ℝ) + δ) + ((1 / 2 : ℝ) - δ)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) := by ring_nf; exact Real.rpow_one (n : ℝ)
  have hpow_le : (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * (u : ℝ)) ≤
      (n : ℝ) ^ ((n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) := calc
    (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((1 - δ) ^ (i + 1) * (u : ℝ))
        ≤ (10 * (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ ((n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) :=
          Real.rpow_le_rpow_of_exponent_le h10_ge1 hi1_le
    _ ≤ (n : ℝ) ^ ((n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) :=
        Real.rpow_le_rpow (by positivity) h10_le_n (Real.rpow_nonneg hn_pos.le _)
  have hinv_le := inv_anti₀ (by positivity) hpow_le
  exact (mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)).trans hXstar

end IterativeSpreadApprox

/-! ### 2. Spread Link Extraction and Accurate Spread Approximation -/

section AccurateSpreadApprox

/-- **Spread link extraction**: for any `ε ∈ (0, 1 / 2)` and all
sufficiently large `n`, if `⌊√n⌋ ≤ t`, `n ^ (1 / 2 + ε) < n - t`, and
`ℱ ⊆ BooleanFunction.perfectMatchingGraphs n` is a `t`-intersecting family with
`(1 / n) * (n - t)! ≤ |ℱ|`, then there exists a partial permutation `Y` with
`(|Y| : ℝ) < t + (1 / 1000) * (n - t)` whose link `ℱ.linkAt Y` is `((1 / 10) * (n - t))`-spread.
-/
theorem exists_card_le_linkAt_isRSpread {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      Nat.floor (Real.sqrt n) ≤ t →
      (n : ℝ) ^ ((1 / 2 : ℝ) + ε) < ((n - t : ℕ) : ℝ) →
      ∀ ℱ : Finset (Finset (Fin n × Fin n)),
        ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
        (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
        (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ) ≤ (#ℱ : ℝ) →
        ∃ Y : Finset (Fin n × Fin n),
          Y.IsPartialPerm n ∧
          (Y.card : ℝ) < (t : ℝ) + (1 / 1000 : ℝ) * ((n - t : ℕ) : ℝ) ∧
          (ℱ.linkAt Y).IsRSpread ((1 / 10 : ℝ) * ((n - t : ℕ) : ℝ)) := by
  let δ : ℝ := ε / 4
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 / 2 := by dsimp [δ]; linarith
  have hpow_e4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hpow_e4.eventually_ge_atTop (12000 / ε),
    strong_density_boost hδ0 hδ1] with n hn2 he4_12k h_sdb
  intro t hsn hu_gt ℱ hℱ hℱint hℱcard
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set u : ℕ := n - t
  set r : ℝ := (1 / 10 : ℝ) * (u : ℝ)
  have hu_gt_δ : (n : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) < (u : ℝ) := by
    have hexp : (1 / 2 : ℝ) + 2 * δ ≤ (1 / 2 : ℝ) + ε := by dsimp [δ]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans_lt hu_gt
  have hu_pos : (0 : ℝ) < u := (Real.rpow_pos_of_pos hn_pos _).trans hu_gt
  have hr_pos : 0 < r := by dsimp [r]; positivity
  obtain ⟨X, hXcard, hXstar⟩ := h_sdb t hsn hu_gt_δ ℱ hℱ hℱint hℱcard
  have hexp_eq : (1 / 2 : ℝ) + 2 * δ = (1 + ε) / 2 := by dsimp [δ]; ring
  rw [hexp_eq] at hXstar
  set p : ℝ := (n : ℝ) ^ ((1 + ε) / 2)
  set E : ℝ := (n : ℝ) ^ p
  have hℱ_pos : (0 : ℝ) < (#ℱ : ℝ) :=
    lt_of_lt_of_le (mul_pos (by positivity) (Nat.cast_pos.mpr u.factorial_pos)) hℱcard
  have hXne : (ℱ.starAt X).Nonempty := by
    have : 0 < E⁻¹ * (#ℱ : ℝ) := by positivity
    exact card_pos.mp (by exact_mod_cast this.trans_le hXstar)
  obtain ⟨Y, _, _, hYsp, hYheavy, hYne⟩ := exists_superset_linkAt_isRSpread hr_pos hXne
  have hYperm : Y.IsPartialPerm n := isPartialPerm_of_starAt_nonempty hℱ hYne
  have hYn : #Y ≤ n := card_le_of_isPartialPerm hYperm
  refine ⟨Y, hYperm, ?_, hYsp⟩
  by_contra hYq
  replace hYq : (t : ℝ) + (1 / 1000 : ℝ) * (u : ℝ) ≤ (#Y : ℝ) := not_lt.mp hYq
  have ht_le_Y : t ≤ #Y := by
    have ht_lt_r : (t : ℝ) < (#Y : ℝ) := by
      have : (0 : ℝ) < (1 / 1000 : ℝ) * (u : ℝ) := by positivity
      linarith
    exact_mod_cast ht_lt_r.le
  set d : ℕ := #Y - t
  set s : ℕ := Nat.floor (Real.sqrt n)
  have hd_le_u : d ≤ u := by dsimp [d, u]; omega
  have hY_sub_X : #Y - #X = d + s := by rw [hXcard]; dsimp [d, s]; omega
  have hn_sub_Y : n - #Y = u - d := by dsimp [d, u]; omega
  have hu_le_d : (1 / 1000 : ℝ) * (u : ℝ) ≤ (d : ℝ) := by
    have hd_cast : (d : ℝ) = (#Y : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_Y
    linarith
  have hstarY_le : (#(ℱ.starAt Y) : ℝ) ≤ ((u - d).factorial : ℝ) := by
    rw [← hn_sub_Y]; exact_mod_cast card_starAt_le_factorial_sub hℱ Y
  have hstarX_le : (#(ℱ.starAt X) : ℝ) ≤ r ^ (d + s) * ((u - d).factorial : ℝ) := by
    rw [hY_sub_X] at hYheavy
    have hm := mul_le_mul_of_nonneg_left hYheavy (pow_nonneg hr_pos.le (d + s))
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hstarY_le (by positivity))
  have hufac_le : (u.factorial : ℝ) ≤ (n : ℝ) * E * r ^ (d + s) * ((u - d).factorial : ℝ) := by
    have h1 : (1 / (n : ℝ)) * (u.factorial : ℝ) ≤ E * (#(ℱ.starAt X) : ℝ) :=
      hℱcard.trans ((inv_mul_le_iff₀ (by positivity)).mp hXstar)
    have h2 : (u.factorial : ℝ) ≤ (n : ℝ) * (E * (#(ℱ.starAt X) : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hm
    calc (u.factorial : ℝ)
        ≤ (n : ℝ) * (E * (r ^ (d + s) * ((u - d).factorial : ℝ))) :=
          h2.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hstarX_le (by positivity)) hn_pos.le)
      _ = (n : ℝ) * E * r ^ (d + s) * ((u - d).factorial : ℝ) := by ring
  have hpow_div : ((u : ℝ) / Real.exp 1) ^ d ≤ (n : ℝ) * E * r ^ (d + s) := by
    have hdiv := div_exp_pow_sub_mul_factorial_le (by omega : u - d ≤ u)
    rw [show u - (u - d) = d by omega] at hdiv
    exact le_of_mul_le_mul_right (hdiv.trans hufac_le) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have h10e_le : (10 / Real.exp 1) ^ d ≤ (n : ℝ) * E * r ^ s := by
    have hsplit_lhs : ((u : ℝ) / Real.exp 1) ^ d = (10 / Real.exp 1) ^ d * r ^ d := by
      rw [← mul_pow]; congr 1; dsimp [r]; field_simp [hu_pos.ne']
    have hsplit_rhs : (n : ℝ) * E * r ^ (d + s) = ((n : ℝ) * E * r ^ s) * r ^ d := by
      rw [pow_add]; ring
    rw [hsplit_lhs, hsplit_rhs] at hpow_div
    exact le_of_mul_le_mul_right hpow_div (pow_pos hr_pos d)
  have hexp_lo : Real.exp ((1 / 1000 : ℝ) * (u : ℝ)) ≤ (10 / Real.exp 1) ^ d := by
    have he_le : Real.exp 1 ≤ 10 / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    calc Real.exp ((1 / 1000 : ℝ) * (u : ℝ))
        ≤ Real.exp (d : ℝ) := Real.exp_le_exp.mpr hu_le_d
      _ = (Real.exp 1) ^ d := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (10 / Real.exp 1) ^ d := pow_le_pow_left₀ (Real.exp_pos 1).le he_le d
  have hp1 : (1 : ℝ) ≤ p := Real.one_le_rpow hn1 (by positivity)
  have hn_le_E : (n : ℝ) ≤ E := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one (n : ℝ)).symm
      _ ≤ (n : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hn1 hp1
  have hrs_le_E : r ^ s ≤ E := by
    have hr_le_n : r ≤ (n : ℝ) := by
      have hu_le_n : (u : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
      dsimp [r]; linarith
    have hs_le_p : (s : ℝ) ≤ p := by
      have h1 : (s : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Nat.floor_le (Real.sqrt_nonneg n)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    calc r ^ s ≤ (n : ℝ) ^ s := pow_le_pow_left₀ hr_pos.le hr_le_n s
      _ = (n : ℝ) ^ (s : ℝ) := (Real.rpow_natCast (n : ℝ) s).symm
      _ ≤ (n : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hn1 hs_le_p
  have hexp_hi : (n : ℝ) * E * r ^ s ≤ Real.exp (3 * p * Real.log n) := by
    have hE_pos : 0 ≤ E := Real.rpow_nonneg hn_pos.le p
    calc (n : ℝ) * E * r ^ s
        ≤ E * E * E :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn_le_E hE_pos) hrs_le_E
            (pow_nonneg hr_pos.le s) (mul_nonneg hE_pos hE_pos)
      _ = (n : ℝ) ^ (3 * p) := by
          dsimp [E]; rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
      _ = Real.exp (3 * p * Real.log n) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hexp_cmp : (1 / 1000 : ℝ) * (u : ℝ) ≤ 3 * p * Real.log n :=
    Real.exp_le_exp.mp (hexp_lo.trans (h10e_le.trans hexp_hi))
  have hrhs_le : 3 * p * Real.log n ≤ (12 / ε) * (n : ℝ) ^ ((1 / 2 : ℝ) + 3 * ε / 4) := by
    have hlog := log_le_rpow_div hn_pos (by positivity : 0 < ε / 4)
    calc 3 * p * Real.log n
        ≤ 3 * p * ((n : ℝ) ^ (ε / 4) / (ε / 4)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (12 / ε) * (p * (n : ℝ) ^ (ε / 4)) := by field_simp [hε0.ne']; ring
      _ = (12 / ε) * (n : ℝ) ^ ((1 / 2 : ℝ) + 3 * ε / 4) := by
          dsimp [p]; rw [← Real.rpow_add hn_pos]; ring_nf
  have hlhs_gt : (12 / ε) * (n : ℝ) ^ ((1 / 2 : ℝ) + 3 * ε / 4) < (1 / 1000 : ℝ) * (u : ℝ) := by
    have hrp_split : (n : ℝ) ^ ((1 / 2 : ℝ) + ε) =
        (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((1 / 2 : ℝ) + 3 * ε / 4) := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    calc (12 / ε) * (n : ℝ) ^ ((1 / 2 : ℝ) + 3 * ε / 4)
        = (1 / 1000 : ℝ) * (12000 / ε) * (n : ℝ) ^ ((1 / 2 : ℝ) + 3 * ε / 4) := by ring
      _ ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((1 / 2 : ℝ) + 3 * ε / 4) := by gcongr
      _ = (1 / 1000 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by rw [hrp_split]; ring
      _ < (1 / 1000 : ℝ) * (u : ℝ) := mul_lt_mul_of_pos_left hu_gt (by norm_num)
  linarith

/-- **Accurate spread approximation**: for any `ε ∈ (0, 1 / 2)` and all sufficiently large `n`, if
`⌊√n⌋ ≤ t`, `n ^ (1 / 2 + ε) < n - t`, and `ℱ ⊆ BooleanFunction.perfectMatchingGraphs n` is a
`t`-intersecting family, then there exists a `t`-intersecting core family `𝒮` of partial
permutations of cardinality at most `t + ⌊(1 / 1000) * (n - t)⌋` such that
`#(ℱ \ ℱ.starUnion 𝒮) < (1 / n) * (n - t)!`. -/
theorem exists_accurate_spread_approx {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      Nat.floor (Real.sqrt n) ≤ t →
      (n : ℝ) ^ ((1 / 2 : ℝ) + ε) < ((n - t : ℕ) : ℝ) →
      ∀ ℱ : Finset (Finset (Fin n × Fin n)),
        ℱ ⊆ BooleanFunction.perfectMatchingGraphs n →
        (ℱ : Set (Finset (Fin n × Fin n))).IsTIntersecting t →
        ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
          (∀ S ∈ 𝒮, S.IsPartialPerm n ∧
            S.card ≤ t + Nat.floor ((1 / 1000 : ℝ) * ((n - t : ℕ) : ℝ))) ∧
          ((#(ℱ \ ℱ.starUnion 𝒮) : ℝ) < (1 / (n : ℝ)) * (((n - t).factorial : ℕ) : ℝ)) ∧
          (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t := by
  have hpow_half : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hpow_half.eventually_ge_atTop (max 600 (327680 / ε)),
    exists_card_le_linkAt_isRSpread hε0 hε1] with n hn2 hhalf_max h_link
  intro t hsn hu_gt ℱ hℱ hℱint
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set u : ℕ := n - t
  set q : ℕ := t + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ))
  set r : ℝ := (1 / 10 : ℝ) * (u : ℝ)
  set thresh : ℝ := (1 / (n : ℝ)) * ((u.factorial : ℕ) : ℝ)
  have hu_ge600 : (600 : ℝ) ≤ (u : ℝ) := by
    have h600 : (600 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := le_of_max_le_left hhalf_max
    exact (h600.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))).trans hu_gt.le
  have hu_pos : (0 : ℝ) < u := by linarith
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hstep : ∀ ℱc : Finset (Finset (Fin n × Fin n)), ℱc ⊆ ℱ → thresh ≤ (#ℱc : ℝ) →
      ∃ Y : Finset (Fin n × Fin n),
        Y.IsPartialPerm n ∧ #Y ≤ q ∧ (ℱc.linkAt Y).IsRSpread r := by
    intro ℱc hℱc_sub hge
    obtain ⟨Y, hYperm, hYlt, hYsp⟩ := h_link t hsn hu_gt ℱc (hℱc_sub.trans hℱ)
      (fun A hA B hB ↦ hℱint (hℱc_sub hA) (hℱc_sub hB)) hge
    refine ⟨Y, hYperm, ?_, hYsp⟩
    have hfloor : #Y - t ≤ Nat.floor ((1 / 1000 : ℝ) * (u : ℝ)) := by
      refine Nat.le_floor ?_
      by_cases hYt : t ≤ #Y
      · have hsub : ((#Y - t : ℕ) : ℝ) = (#Y : ℝ) - (t : ℝ) := Nat.cast_sub hYt
        linarith
      · rw [Nat.sub_eq_zero_of_le (not_le.mp hYt).le, Nat.cast_zero]
        positivity
    omega
  obtain ⟨𝒮, h𝒮_sz, h𝒮_rem, hwit⟩ := greedy_core_extract hstep
  refine ⟨𝒮, h𝒮_sz, h𝒮_rem, ?_⟩
  have hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) ≤ r / 2 := by
    have hhalf_e : 327680 / ε ≤ (n : ℝ) ^ (1 / 2 : ℝ) := le_of_max_le_right hhalf_max
    calc (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ)
        ≤ (16384 / ε) * (n : ℝ) ^ ε := logb_two_mul_le_rpow hn2 hε0
      _ = (1 / 20 : ℝ) * ((327680 / ε) * (n : ℝ) ^ ε) := by ring
      _ ≤ (1 / 20 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ε) := by gcongr
      _ = (1 / 20 : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hn_pos]
      _ ≤ (1 / 20 : ℝ) * (u : ℝ) := mul_le_mul_of_nonneg_left hu_gt.le (by norm_num)
      _ = r / 2 := by dsimp [r]; ring
  refine isTIntersecting_of_spread_links (by omega) le_rfl hℱ hℱint hr_log hwit ?_
  intro S₁ _ S₂ hS₂ hlt
  set x : ℕ := t - #(S₁ ∩ S₂)
  set c : ℕ := (x - 1) / 2 + 1
  have hS₂_q : #S₂ ≤ q := (h𝒮_sz S₂ hS₂).2
  have hdiff_le : #(S₂ \ S₁) ≤ x + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ)) := by
    have hsd : #(S₂ \ S₁) = #S₂ - #(S₁ ∩ S₂) := by rw [card_sdiff, inter_comm]
    dsimp [q, x] at *; omega
  have hx_ge1 : (1 : ℝ) ≤ x := by exact_mod_cast (by dsimp [x]; omega : 1 ≤ x)
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx2_le_c : (x : ℝ) / 2 ≤ (c : ℝ) := by
    have : x ≤ 2 * c := by dsimp [c]; omega
    have hR : (x : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast this
    linarith
  have hnum_le : ((x + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ)) : ℕ) : ℝ) ≤
      (x : ℝ) + (1 / 1000 : ℝ) * (u : ℝ) := by
    push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (1 / 1000 : ℝ) * (u : ℝ))]
  have hbase_le :
      Real.exp 1 * ((x + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ)) : ℕ) : ℝ) / ((c : ℝ) * r) ≤
        1 / 2 := by
    calc Real.exp 1 * ((x + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ)) : ℕ) : ℝ) / ((c : ℝ) * r)
        ≤ Real.exp 1 * ((x : ℝ) + (1 / 1000 : ℝ) * (u : ℝ)) / (((x : ℝ) / 2) * r) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity)
            (mul_le_mul_of_nonneg_right hx2_le_c hr_pos.le)
          exact mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos 1).le
      _ = 20 * Real.exp 1 / (u : ℝ) + (1 / 50 : ℝ) * Real.exp 1 / (x : ℝ) := by
          dsimp [r]; field_simp [hx_pos.ne', hu_pos.ne']; ring
      _ ≤ 20 * 3 / 600 + (1 / 50 : ℝ) * 3 / 1 := by
          have he3 := Real.exp_one_lt_three.le
          have h1 : 20 * Real.exp 1 / (u : ℝ) ≤ 20 * 3 / 600 :=
            div_le_div₀ (by norm_num) (by linarith) (by norm_num) hu_ge600
          have h2 : (1 / 50 : ℝ) * Real.exp 1 / (x : ℝ) ≤ (1 / 50 : ℝ) * 3 / 1 :=
            div_le_div₀ (by norm_num) (by linarith) (by norm_num) hx_ge1
          linarith
      _ ≤ 1 / 2 := by norm_num
  calc ((#(S₂ \ S₁)).choose c : ℝ) * r⁻¹ ^ c
      ≤ ((x + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ))).choose c : ℝ) * r⁻¹ ^ c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose c hdiff_le)
          (by positivity)
    _ ≤ (Real.exp 1 *
          ((x + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ)) : ℕ) : ℝ) / (c : ℝ)) ^ c * r⁻¹ ^ c :=
        mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow (by omega)) (by positivity)
    _ = (Real.exp 1 *
          ((x + Nat.floor ((1 / 1000 : ℝ) * (u : ℝ)) : ℕ) : ℝ) / ((c : ℝ) * r)) ^ c := by
        rw [← mul_pow, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    _ ≤ (1 / 2 : ℝ) ^ c := pow_le_pow_left₀ (by positivity) hbase_le c
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [c]; omega)
    _ = 1 / 2 := pow_one _

end AccurateSpreadApprox

end Papers.arxiv_2605_26051

end
