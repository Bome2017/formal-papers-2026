module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.CompactSupport

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compact-Support Interaction Functions Under Memory Weight Dynamics

Formalizes Remark 4.1 and Proposition 4.1 of Section 4.1
(`Interaction functions with compact support: Memory weight dynamics`) in Nugent, Calatayud
Fernández, and Gomes (`arXiv:2602.03738v1`).

## Main declarations

- `exists_rChain_decomposition_of_bc_memory`: after a finite break-up time $T_0 \ge 0$, the
  population decomposes into pairwise disjoint nonempty subsets that remain isolated and form
  $R$-chains for all $t \ge T_0$ (Remark 4.1, `main.tex:404-406`).
- `cluster_or_decouple_of_bc_memory`: under smooth bounded confidence and memory weight dynamics,
  all opinions converge and every pair $(i, j)$ satisfies either $x_j - x_i \to 0$ with
  $w_{ij} \to \phi(0)$ (for $i \ne j$, and $1$ for $i = j$) or $\phi(x_j - x_i) \to 0$ with
  $w_{ij} \to 0$ (Proposition 4.1, `main.tex:375-402`).
- `cluster_or_decouple_of_bc_memory_normalized`: specialization of
  `cluster_or_decouple_of_bc_memory` under the normalization $\phi(0) = 1$ (`main.tex:75, 376`).

## Source correspondence

- `main.tex`: Proposition 4.1 (`Prop: BC, memory weight dynamics`,
  lines 375–402) and Remark 4.1 (lines 404–406).

## Formalization Notes

- In Proposition 4.1 (`main.tex:376`), the paper writes $w_{ij} \to 1$ when $x_j - x_i \to 0$,
  tacitly assuming the normalization $\phi(0) = 1$ stated in Section 2 (`main.tex:75`); under
  `Assumption group: standard` (`main.tex:58`, $\phi(0) > 0$), $w_{ij} \to \phi(0)$ for $i \ne j$
  and $w_{ii} = 1$. Both the exact limit and the $\phi(0) = 1$ specialization are formalized.
-/

open Filter MeasureTheory Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2602_03738

public section

/-! ### Remark 4.1: Eventual decomposition into independent R-chains -/

private lemma exists_rChain_partition_from {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R) :
    ∀ k : ℕ, ∀ S : Finset (Fin N), S.card = k → ∀ t₀ : ℝ, 0 ≤ t₀ →
      (∀ t ≥ t₀, ∀ i ∈ S, ∀ j ∉ S, R ≤ |x t j - x t i|) →
      ∃ T ≥ t₀, ∃ P : Finset (Finset (Fin N)),
        (P : Set (Finset (Fin N))).PairwiseDisjoint id ∧
        P.biUnion id = S ∧
        (∀ U ∈ P, U.Nonempty) ∧
        (∀ U ∈ P, ∀ t ≥ T, ∀ i ∈ U, ∀ j ∉ U,
          R ≤ |x t j - x t i| ∧ φ (x t j - x t i) = 0) ∧
        (∀ U ∈ P, ∀ t ≥ T, IsRChainOn R U (x t)) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hk t₀ ht₀ hiso
    by_cases hS_empty : S = ∅
    · subst hS_empty
      refine ⟨t₀, le_rfl, ∅, by simp, by simp, ?_, ?_, ?_⟩ <;> simp
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      by_cases hstay : ∀ t ≥ t₀, IsRChainOn R S (x t)
      · refine ⟨t₀, le_rfl, {S}, by simp, by simp,
          fun U hU => by rwa [Finset.mem_singleton.mp hU], ?_, ?_⟩
        · intro U hU t ht i hi j hj
          rw [Finset.mem_singleton.mp hU] at hi hj
          have hgap := hiso t ht i hi j hj
          exact ⟨hgap, hbc.zero_of_abs_ge _ (htraj.opinion_diff_mem_Icc (ht₀.trans ht) i j) hgap⟩
        · intro U hU t ht
          rw [Finset.mem_singleton.mp hU]
          exact hstay t ht
      · push Not at hstay
        obtain ⟨t₁, ht₁, hnot⟩ := hstay
        have ht₁_nn : 0 ≤ t₁ := ht₀.trans ht₁
        obtain ⟨S₁, S₂, hS₁, hS₂, hdisj, hunion, hgap⟩ := exists_gap_of_not_isRChainOn hnot
        have hpers := gap_persistence_within htraj hstd hbc hS₁ hS₂ hunion ht₁_nn
          (fun t ht => hiso t (ht₁.trans ht)) hgap
        have hiso₁ : ∀ t ≥ t₁, ∀ i ∈ S₁, ∀ j ∉ S₁, R ≤ |x t j - x t i| := by
          intro t ht i hi j hj
          by_cases hjS : j ∈ S
          · have hj₂ : j ∈ S₂ :=
              (Finset.mem_union.mp (hunion.symm ▸ hjS)).resolve_left hj
            exact (hpers t ht i hi j hj₂).1.trans (le_abs_self _)
          · exact hiso t (ht₁.trans ht) i (hunion ▸ Finset.mem_union_left _ hi) j hjS
        have hiso₂ : ∀ t ≥ t₁, ∀ i ∈ S₂, ∀ j ∉ S₂, R ≤ |x t j - x t i| := by
          intro t ht j hj i hi
          by_cases hiS : i ∈ S
          · have hi₁ : i ∈ S₁ :=
              (Finset.mem_union.mp (hunion.symm ▸ hiS)).resolve_right hi
            have hle := (hpers t ht i hi₁ j hj).1
            rw [abs_sub_comm]
            exact hle.trans (le_abs_self _)
          · exact hiso t (ht₁.trans ht) j (hunion ▸ Finset.mem_union_right _ hj) i hiS
        have hcard_sum : S₁.card + S₂.card = k := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hk]
        have hS₁_lt : S₁.card < k := by have := hS₂.card_pos; omega
        have hS₂_lt : S₂.card < k := by have := hS₁.card_pos; omega
        obtain ⟨T₁, hT₁, P₁, hP₁_disj, hP₁_cov, hP₁_ne, hP₁_iso, hP₁_chain⟩ :=
          ih S₁.card hS₁_lt S₁ rfl t₁ ht₁_nn hiso₁
        obtain ⟨T₂, hT₂, P₂, hP₂_disj, hP₂_cov, hP₂_ne, hP₂_iso, hP₂_chain⟩ :=
          ih S₂.card hS₂_lt S₂ rfl t₁ ht₁_nn hiso₂
        set T := max T₁ T₂
        have hT₁_le : T₁ ≤ T := le_max_left T₁ T₂
        have hT₂_le : T₂ ≤ T := le_max_right T₁ T₂
        refine ⟨T, ht₁.trans (hT₁.trans hT₁_le), P₁ ∪ P₂, ?_, ?_, ?_, ?_, ?_⟩
        · intro U hU V hV hUV
          rcases Finset.mem_union.mp hU with hU₁ | hU₂ <;>
          rcases Finset.mem_union.mp hV with hV₁ | hV₂
          · exact hP₁_disj hU₁ hV₁ hUV
          · exact hdisj.mono (hP₁_cov ▸ Finset.subset_biUnion_of_mem id hU₁)
              (hP₂_cov ▸ Finset.subset_biUnion_of_mem id hV₂)
          · exact (hdisj.mono (hP₁_cov ▸ Finset.subset_biUnion_of_mem id hV₁)
              (hP₂_cov ▸ Finset.subset_biUnion_of_mem id hU₂)).symm
          · exact hP₂_disj hU₂ hV₂ hUV
        · rw [Finset.union_biUnion, hP₁_cov, hP₂_cov, hunion]
        · intro U hU
          rcases Finset.mem_union.mp hU with hU₁ | hU₂
          · exact hP₁_ne U hU₁
          · exact hP₂_ne U hU₂
        · intro U hU t ht
          rcases Finset.mem_union.mp hU with hU₁ | hU₂
          · exact hP₁_iso U hU₁ t (hT₁_le.trans ht)
          · exact hP₂_iso U hU₂ t (hT₂_le.trans ht)
        · intro U hU t ht
          rcases Finset.mem_union.mp hU with hU₁ | hU₂
          · exact hP₁_chain U hU₁ t (hT₁_le.trans ht)
          · exact hP₂_chain U hU₂ t (hT₂_le.trans ht)

/-- **Remark 4.1** (`main.tex:404-406`): for any coupled trajectory under smooth bounded
confidence, after a finite break-up time $T_0 \ge 0$ the population decomposes into a partition
of nonempty, pairwise disjoint subpopulations that remain isolated and form $R$-chains for all
$t \ge T_0$. -/
theorem exists_rChain_decomposition_of_bc_memory {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R) :
    ∃ T₀ ≥ (0 : ℝ), ∃ P : Finset (Finset (Fin N)),
      (P : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      P.biUnion id = Finset.univ ∧
      (∀ S ∈ P, S.Nonempty) ∧
      (∀ S ∈ P, ∀ t ≥ T₀, ∀ i ∈ S, ∀ j ∉ S,
        R ≤ |x t j - x t i| ∧ φ (x t j - x t i) = 0) ∧
      (∀ S ∈ P, ∀ t ≥ T₀, IsRChainOn R S (x t)) :=
  exists_rChain_partition_from htraj hstd hbc Finset.univ.card Finset.univ rfl 0 le_rfl
    fun _ _ _ _ j hj => absurd (Finset.mem_univ j) hj

/-! ### Memory weight Duhamel limit and downward-jump comparison helpers -/

private lemma integral_exp_eq (a b : ℝ) :
    ∫ s in a..b, Real.exp s = Real.exp b - Real.exp a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => Real.hasDerivAt_exp s)
    (Real.continuous_exp.intervalIntegrable a b)

private lemma tendsto_memory_weight_of_tendsto_phi_limit {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    {i j : Fin N} (hij : i ≠ j) {L : ℝ}
    (hφ_lim : Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 L)) :
    Tendsto (fun t => w t i j) atTop (𝓝 L) := by
  have htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp hmem
  have hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2) :=
    let ⟨_, hlip⟩ := hstd.phi_lipschitz
    hlip.continuousOn
  rw [Metric.tendsto_atTop] at hφ_lim ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hφ_lim (ε / 3) (by positivity)
  set T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  set B : ℝ := |w 0 i j - L| + (1 + |L|) * (Real.exp T - 1)
  have hB_nn : 0 ≤ B := by
    have := Real.one_le_exp hT_nn
    positivity
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul B)
    (ε / 3) (by positivity)
  refine ⟨max T T₁, fun t ht => ?_⟩
  have ht_T : T ≤ t := (le_max_left T T₁).trans ht
  have ht_nn : 0 ≤ t := hT_nn.trans ht_T
  have hduh := memory_weight_duhamel hmem hφ_cont hij ht_nn
  have hexp_int : ∀ a b : ℝ, a ≤ b →
      ∫ s in a..b, Real.exp (s - t) = Real.exp (b - t) - Real.exp (a - t) := by
    intro a b _
    have hpull : (∫ s in a..b, Real.exp (s - t)) = Real.exp (-t) * ∫ s in a..b, Real.exp s := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with s
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring
    rw [hpull, integral_exp_eq, mul_sub, ← Real.exp_add, ← Real.exp_add]
    have h1 : -t + b = b - t := by ring
    have h2 : -t + a = a - t := by ring
    rw [h1, h2]
  have hint_phi :
      IntervalIntegrable (fun s => Real.exp (s - t) * φ (x s j - x s i)) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn).mul
      ((hφ_cont.comp (((htraj.continuousOn_opinion j).sub (htraj.continuousOn_opinion i)).mono
        Set.Icc_subset_Ici_self)
        (fun s hs => htraj.opinion_diff_mem_Icc hs.1 i j)))).intervalIntegrable_of_Icc ht_nn
  have hint_c : IntervalIntegrable (fun s => Real.exp (s - t) * L) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousOn).intervalIntegrable_of_Icc ht_nn
  have hint_g :
      IntervalIntegrable (fun s => Real.exp (s - t) * (φ (x s j - x s i) - L)) volume 0 t := by
    simpa [mul_sub] using hint_phi.sub hint_c
  have hdiff_eq : w t i j - L = Real.exp (-t) * (w 0 i j - L) +
      ∫ s in (0 : ℝ)..t, Real.exp (s - t) * (φ (x s j - x s i) - L) := by
    have hsplit : (∫ s in (0 : ℝ)..t, Real.exp (s - t) * (φ (x s j - x s i) - L)) =
        (∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i)) -
          ∫ s in (0 : ℝ)..t, Real.exp (s - t) * L := by
      simp_rw [mul_sub]; exact intervalIntegral.integral_sub hint_phi hint_c
    have hc_val : ∫ s in (0 : ℝ)..t, Real.exp (s - t) * L = L * (1 - Real.exp (-t)) := by
      have hswap : (fun s => Real.exp (s - t) * L) = fun s => L * Real.exp (s - t) := by
        ext s; ring
      rw [hswap, intervalIntegral.integral_const_mul, hexp_int 0 t ht_nn]
      simp
    rw [hduh, hsplit, hc_val]; ring
  have hT_uIcc : T ∈ Set.uIcc (0 : ℝ) t := by rw [Set.uIcc_of_le ht_nn]; exact ⟨hT_nn, ht_T⟩
  have hsplit_T : (∫ s in (0 : ℝ)..t, Real.exp (s - t) * (φ (x s j - x s i) - L)) =
      (∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - L)) +
      (∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - L)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.mono_set (Set.uIcc_subset_uIcc_left hT_uIcc))
      (hint_g.mono_set (Set.uIcc_subset_uIcc_right hT_uIcc))).symm
  have hbnd1 : |∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - L)| ≤
      (1 + |L|) * (Real.exp T - 1) * Real.exp (-t) := by
    have hg_int :
        IntervalIntegrable (fun s => ((1 + |L|) * Real.exp (-t)) * Real.exp s) volume 0 T :=
      (Real.continuous_exp.const_mul ((1 + |L|) * Real.exp (-t))).intervalIntegrable 0 T
    have hnorm : ‖∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - L)‖ ≤
        ∫ s in (0 : ℝ)..T, ((1 + |L|) * Real.exp (-t)) * Real.exp s :=
      intervalIntegral.norm_integral_le_of_norm_le hT_nn
        (Eventually.of_forall fun s hs => ?_) hg_int
    · have hv : ∫ s in (0 : ℝ)..T, ((1 + |L|) * Real.exp (-t)) * Real.exp s =
          (1 + |L|) * (Real.exp T - 1) * Real.exp (-t) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_eq]; simp; ring
      simpa only [Real.norm_eq_abs, hv] using hnorm
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := hstd.phi_range _ (htraj.opinion_diff_mem_Icc hs.1.le i j)
      have hφ_abs : |φ (x s j - x s i)| ≤ 1 := by rw [abs_of_nonneg h1.1]; exact h1.2
      have hφ_diff : |φ (x s j - x s i) - L| ≤ 1 + |L| :=
        (abs_sub _ _).trans (by gcongr)
      have hexp_eq : Real.exp (s - t) = Real.exp (-t) * Real.exp s := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_eq]
      calc Real.exp (-t) * Real.exp s * |φ (x s j - x s i) - L|
          ≤ Real.exp (-t) * Real.exp s * (1 + |L|) :=
            mul_le_mul_of_nonneg_left hφ_diff (by positivity)
        _ = ((1 + |L|) * Real.exp (-t)) * Real.exp s := by ring
  have hbnd2 : |∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - L)| ≤ ε / 3 := by
    have hg_int2 :
        IntervalIntegrable (fun s => (ε / 3) * Real.exp (s - t)) volume T t :=
      (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).const_mul
        (ε / 3)).continuousOn).intervalIntegrable_of_Icc ht_T
    have hnorm : ‖∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - L)‖ ≤
        ∫ s in T..t, (ε / 3) * Real.exp (s - t) :=
      intervalIntegral.norm_integral_le_of_norm_le ht_T
        (Eventually.of_forall fun s hs => ?_) hg_int2
    · have hv : ∫ s in T..t, (ε / 3) * Real.exp (s - t) = (ε / 3) * (1 - Real.exp (T - t)) := by
        rw [intervalIntegral.integral_const_mul, hexp_int T t ht_T]; simp
      have hle : (ε / 3) * (1 - Real.exp (T - t)) ≤ ε / 3 := by
        have := Real.exp_pos (T - t); nlinarith
      rw [hv] at hnorm
      simpa only [Real.norm_eq_abs] using hnorm.trans hle
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hφ_close : |φ (x s j - x s i) - L| ≤ ε / 3 :=
        le_of_lt (by simpa [Real.dist_eq] using hT₀ s ((le_max_left T₀ 0).trans hs.1.le))
      calc Real.exp (s - t) * |φ (x s j - x s i) - L|
          ≤ Real.exp (s - t) * (ε / 3) :=
            mul_le_mul_of_nonneg_left hφ_close (le_of_lt (Real.exp_pos _))
        _ = (ε / 3) * Real.exp (s - t) := by ring
  have hB_t : B * Real.exp (-t) < ε / 3 := by
    have h := hT₁ t ((le_max_right T T₁).trans ht)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hB_nn (le_of_lt (Real.exp_pos _)))] at h
  rw [Real.dist_eq, hdiff_eq, hsplit_T]
  have habs0 : |Real.exp (-t) * (w 0 i j - L)| = |w 0 i j - L| * Real.exp (-t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  calc |Real.exp (-t) * (w 0 i j - L) +
          ((∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - L)) +
          ∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - L))|
      ≤ |Real.exp (-t) * (w 0 i j - L)| +
          |(∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - L)) +
          ∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - L)| :=
        abs_add_le _ _
    _ ≤ |Real.exp (-t) * (w 0 i j - L)| +
          (|∫ s in (0 : ℝ)..T, Real.exp (s - t) * (φ (x s j - x s i) - L)| +
          |∫ s in T..t, Real.exp (s - t) * (φ (x s j - x s i) - L)|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ |w 0 i j - L| * Real.exp (-t) +
          ((1 + |L|) * (Real.exp T - 1) * Real.exp (-t) + ε / 3) := by
        rw [habs0]; gcongr
    _ = B * Real.exp (-t) + ε / 3 := by dsimp only [B]; ring
    _ < ε / 3 + ε / 3 := by linarith [hB_t]
    _ < ε := by linarith

private noncomputable def opinionRhs {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  (1 / degree (w t) i) * ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)

private noncomputable def subOpinionRhs {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Fin N)) (i : Fin N) (t : ℝ) : ℝ :=
  (1 / degree (w t) i) * ∑ j ∈ T, w t i j * φ (x t j - x t i) * (x t j - x t i)

private noncomputable def extPull {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Fin N)) (t : ℝ) : ℝ :=
  2 * ∑ i ∈ T, ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i)

private lemma abs_opinionRhs_le_two {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_range : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |opinionRhs φ x w i t| ≤ 2 := by
  have hdeg_pos : 0 < degree (w t) i :=
    degree_pos (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
  rw [opinionRhs, abs_mul, abs_of_pos (one_div_pos.mpr hdeg_pos)]
  calc (1 / degree (w t) i) * |∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)|
      ≤ (1 / degree (w t) i) * ∑ j : Fin N, w t i j * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)|
            ≤ ∑ j : Fin N, |w t i j * φ (x t j - x t i) * (x t j - x t i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, w t i j * 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hw := htraj.weight_mem_box t ht i j
              have hφ := hφ_range _ (htraj.opinion_diff_mem_Icc ht i j)
              have hd := htraj.opinion_diff_mem_Icc ht i j
              rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1]
              have hdiff : |x t j - x t i| ≤ 2 := abs_le.mpr ⟨hd.1, hd.2⟩
              calc w t i j * φ (x t j - x t i) * |x t j - x t i|
                  ≤ (w t i j * 1) * 2 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hφ.2 hw.1) hdiff (abs_nonneg _)
                      (mul_nonneg hw.1 zero_le_one)
                _ = w t i j * 2 := by ring
    _ = 2 := by
        rw [← Finset.sum_mul, ← degree_eq_sum]
        field_simp [ne_of_gt hdeg_pos]

private lemma lipschitzOnWith_mul_of_le {s : Set ℝ} {f g : ℝ → ℝ} {Kf Kg Cf Cg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hCf : ∀ t ∈ s, |f t| ≤ Cf) (hCg : ∀ t ∈ s, |g t| ≤ Cg) :
    LipschitzOnWith (Kf * Cg + Cf * Kg) (fun t => f t * g t) s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf hg ⊢
  intro a ha b hb
  rw [Real.dist_eq]
  have hsplit : f a * g a - f b * g b = (f a - f b) * g a + f b * (g a - g b) := by ring
  rw [hsplit]
  calc |(f a - f b) * g a + f b * (g a - g b)|
      ≤ |(f a - f b) * g a| + |f b * (g a - g b)| := abs_add_le _ _
    _ = |f a - f b| * |g a| + |f b| * |g a - g b| := by rw [abs_mul, abs_mul]
    _ ≤ ((Kf : ℝ) * dist a b) * (Cg : ℝ) + (Cf : ℝ) * ((Kg : ℝ) * dist a b) := by
        have h1 := hf a ha b hb
        have h2 := hg a ha b hb
        rw [Real.dist_eq] at h1 h2
        exact add_le_add
          (mul_le_mul h1 (hCg a ha) (abs_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg))
          (mul_le_mul (hCf b hb) h2 (abs_nonneg _) Cf.coe_nonneg)
    _ = (((Kf * Cg + Cf * Kg : ℝ≥0) : ℝ)) * dist a b := by push_cast; ring

private lemma exists_lipschitzOnWith_opinionRhs_memory {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0)) :
    ∃ L : ℝ≥0, ∀ i : Fin N, LipschitzOnWith L (opinionRhs φ x w i) (Set.Ici 0) := by
  have htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp hmem
  obtain ⟨Lφ, hLφ⟩ := hstd.phi_lipschitz
  have hx_lip : ∀ i : Fin N, LipschitzOnWith 2 (fun t => x t i) (Set.Ici 0) := by
    intro i
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (htraj.hasDerivAt_opinion_sum_univ ht i).hasDerivWithinAt) (fun t ht => ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_opinionRhs_le_two htraj hstd.phi_range ht i
  have hw_lip : ∀ i j : Fin N, LipschitzOnWith 1 (fun t => w t i j) (Set.Ici 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      simp [htraj.diag_eq_one s hs i, htraj.diag_eq_one t ht i]
    · refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht => (htraj.hasDerivAt_weight t ht i j hij).hasDerivWithinAt) (fun t ht => ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      have hw := htraj.weight_mem_box t ht i j
      have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
      have hrew : φ (x t j - x t i) * memoryFPlus N (w t) i j -
          (1 - φ (x t j - x t i)) * memoryFMinus N (w t) i j =
          φ (x t j - x t i) - w t i j := by
        simp only [memoryFPlus_apply, memoryFMinus_apply]; ring
      rw [hrew, abs_le]
      exact ⟨by linarith [hφ.1, hw.2], by linarith [hφ.2, hw.1]⟩
  let Kterm : ℝ≥0 := (1 * 1 + 1 * (Lφ * 4)) * 2 + 1 * 4
  have hterm_lip : ∀ i j : Fin N,
      LipschitzOnWith Kterm (fun t => w t i j * φ (x t j - x t i) * (x t j - x t i))
        (Set.Ici 0) := by
    intro i j
    have hdiff : LipschitzOnWith 4 (fun t => x t j - x t i) (Set.Ici 0) := by
      have h4 : (2 : ℝ≥0) + 2 = 4 := by norm_num
      simpa [h4] using (hx_lip j).sub (hx_lip i)
    have hφcomp : LipschitzOnWith (Lφ * 4) (fun t => φ (x t j - x t i)) (Set.Ici 0) :=
      hLφ.comp hdiff fun t ht => htraj.opinion_diff_mem_Icc ht i j
    have hprod1 := lipschitzOnWith_mul_of_le (Cf := 1) (Cg := 1) (hw_lip i j) hφcomp
      (fun t ht => by
        rw [abs_of_nonneg (htraj.weight_mem_box t ht i j).1, NNReal.coe_one]
        exact (htraj.weight_mem_box t ht i j).2)
      (fun t ht => by
        have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
        rw [abs_of_nonneg hφ.1, NNReal.coe_one]; exact hφ.2)
    exact lipschitzOnWith_mul_of_le (Cf := 1) (Cg := 2) hprod1 hdiff
      (fun t ht => by
        have hw := htraj.weight_mem_box t ht i j
        have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
        rw [abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1, NNReal.coe_one]
        have h1 : w t i j * φ (x t j - x t i) ≤ 1 * 1 :=
          mul_le_mul hw.2 hφ.2 hφ.1 zero_le_one
        linarith)
      (fun t ht => by
        simpa using abs_le.mpr (htraj.opinion_diff_mem_Icc ht i j))
  let Kinv : ℝ≥0 := (N : ℝ≥0)
  have hinv_lip : ∀ i : Fin N, LipschitzOnWith Kinv (fun t => 1 / degree (w t) i) (Set.Ici 0) := by
    intro i
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have hds := degree_ge_one (htraj.weight_mem_box s hs) (htraj.diag_eq_one s hs) i
    have hdt := degree_ge_one (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
    have hdiff_deg : |degree (w t) i - degree (w s) i| ≤ (N : ℝ) * dist s t := by
      simp only [degree_eq_sum, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin N, (w t i j - w s i j)|
          ≤ ∑ j : Fin N, |w t i j - w s i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (1 : ℝ) * dist s t := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [dist_comm]
            simpa [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp (hw_lip i j) t ht s hs
        _ = (N : ℝ) * dist s t := by simp
    rw [Real.dist_eq]
    have hrew : 1 / degree (w s) i - 1 / degree (w t) i =
        (degree (w t) i - degree (w s) i) / (degree (w s) i * degree (w t) i) := by
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hds),
        ne_of_gt (lt_of_lt_of_le zero_lt_one hdt)]
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < degree (w s) i * degree (w t) i)]
    calc |degree (w t) i - degree (w s) i| / (degree (w s) i * degree (w t) i)
        ≤ |degree (w t) i - degree (w s) i| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by nlinarith)
      _ = |degree (w t) i - degree (w s) i| := div_one _
      _ ≤ (Kinv : ℝ) * dist s t := by simpa [Kinv] using hdiff_deg
  refine ⟨Kinv * (2 * (N : ℝ≥0)) + 1 * ((N : ℝ≥0) * Kterm), fun i => ?_⟩
  have hsum_lip : LipschitzOnWith ((N : ℝ≥0) * Kterm)
      (fun t => ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)) (Set.Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin N, (w s i j * φ (x s j - x s i) * (x s j - x s i) -
          w t i j * φ (x t j - x t i) * (x t j - x t i))|
        ≤ ∑ j : Fin N, |w s i j * φ (x s j - x s i) * (x s j - x s i) -
            w t i j * φ (x t j - x t i) * (x t j - x t i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (Kterm : ℝ) * dist s t := by
          refine Finset.sum_le_sum fun j _ => ?_
          simpa [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp (hterm_lip i j) s hs t ht
      _ = (((N : ℝ≥0) * Kterm : ℝ≥0) : ℝ) * dist s t := by simp [mul_assoc]
  exact lipschitzOnWith_mul_of_le (hinv_lip i) hsum_lip
    (fun t ht => by
      have hdt := degree_ge_one (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
      rw [abs_of_pos (by positivity : 0 < 1 / degree (w t) i)]
      exact div_le_one_of_le₀ hdt (by positivity))
    (fun t ht => by
      calc |∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)|
          ≤ ∑ j : Fin N, |w t i j * φ (x t j - x t i) * (x t j - x t i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hw := htraj.weight_mem_box t ht i j
            have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
            have hd := htraj.opinion_diff_mem_Icc ht i j
            rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1]
            have hdiff : |x t j - x t i| ≤ 2 := abs_le.mpr hd
            have h1 : w t i j * φ (x t j - x t i) ≤ 1 * 1 :=
              mul_le_mul hw.2 hφ.2 hφ.1 zero_le_one
            have h2 : (w t i j * φ (x t j - x t i)) * |x t j - x t i| ≤ 1 * 2 :=
              mul_le_mul (by linarith) hdiff (abs_nonneg _) zero_le_one
            linarith
        _ = ((2 * (N : ℝ≥0) : ℝ≥0) : ℝ) := by simp [mul_comm])

private lemma abs_opinionRhs_sub_subOpinionRhs_le {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_range : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1)
    {T : Finset (Fin N)} {i : Fin N} (hi : i ∈ T) {t : ℝ} (ht : 0 ≤ t) :
    |opinionRhs φ x w i t - subOpinionRhs φ x w T i t| ≤ extPull φ x w T t := by
  have hdeg := degree_pos (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
  have hsplit : (∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)) -
      (∑ j ∈ T, w t i j * φ (x t j - x t i) * (x t j - x t i)) =
      ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) * (x t j - x t i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ T), Finset.compl_eq_univ_sdiff]
    ring
  rw [opinionRhs, subOpinionRhs, ← mul_sub, hsplit, abs_mul, abs_of_pos (one_div_pos.mpr hdeg)]
  have h1 : 1 / degree (w t) i ≤ 1 := by
    rw [div_le_one hdeg]
    exact degree_ge_one (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
  have h2 : |∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) * (x t j - x t i)| ≤
      2 * ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) := by
    calc |∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) * (x t j - x t i)|
        ≤ ∑ j ∈ Tᶜ, |w t i j * φ (x t j - x t i) * (x t j - x t i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Tᶜ, 2 * (w t i j * φ (x t j - x t i)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hw := htraj.weight_mem_box t ht i j
          have hφ := hφ_range _ (htraj.opinion_diff_mem_Icc ht i j)
          have hd := htraj.opinion_diff_mem_Icc ht i j
          rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1]
          have hdiff : |x t j - x t i| ≤ 2 := abs_le.mpr hd
          calc w t i j * φ (x t j - x t i) * |x t j - x t i|
              ≤ w t i j * φ (x t j - x t i) * 2 :=
                mul_le_mul_of_nonneg_left hdiff (mul_nonneg hw.1 hφ.1)
            _ = 2 * (w t i j * φ (x t j - x t i)) := by ring
      _ = 2 * ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) := by rw [← Finset.mul_sum]
  have h3 : ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) ≤
      ∑ a ∈ T, ∑ j ∈ Tᶜ, w t a j * φ (x t j - x t a) :=
    Finset.single_le_sum (f := fun a => ∑ j ∈ Tᶜ, w t a j * φ (x t j - x t a))
      (fun a _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (htraj.weight_mem_box t ht a j).1
          (hφ_range _ (htraj.opinion_diff_mem_Icc ht a j)).1) hi
  dsimp [extPull]
  calc 1 / degree (w t) i * |∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) * (x t j - x t i)|
      ≤ 1 * (2 * ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i)) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ ≤ 2 * ∑ a ∈ T, ∑ j ∈ Tᶜ, w t a j * φ (x t j - x t a) := by linarith

private lemma liminf_deriv_right_neg_finset_inf'_le {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    {T : Finset (Fin N)} (hT : T.Nonempty) {s : ℝ} (hs0 : 0 ≤ s) {c r : ℝ}
    (hc : ∀ i₀ ∈ T, x s i₀ = T.inf' hT (fun a => x s a) → c ≤ opinionRhs φ x w i₀ s)
    (hcr : -c < r) :
    ∃ᶠ q in 𝓝[>] s, (q - s)⁻¹ *
      (-T.inf' hT (fun a => x q a) - -T.inf' hT (fun a => x s a)) < r := by
  let mT : ℝ → ℝ := fun t => T.inf' hT (fun a => x t a)
  obtain ⟨u, _, hu_gt, hu_tendsto⟩ := exists_seq_strictAnti_tendsto s
  have h_ex : ∀ k, ∃ idx ∈ T, mT (u k) = x (u k) idx := fun k => by
    obtain ⟨idx, hidx, h⟩ := Finset.exists_mem_eq_inf' hT (fun a => x (u k) a)
    exact ⟨idx, hidx, h⟩
  choose idx hidx_mem hidx_eq using h_ex
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  have hfreq : ∃ᶠ k in atTop, idx k = i₀ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀_inf)
  obtain ⟨kw, hkw⟩ := hfreq.exists
  have hcont_mT : ContinuousOn mT (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.finset_inf'_apply hT fun a _ =>
      continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion a)
  have hi₀_min : x s i₀ = mT s :=
    tendsto_nhds_unique_of_frequently_eq
      ((htraj.hasDerivAt_opinion s hs0 i₀).continuousAt.tendsto.comp hu_tendsto)
      ((hcont_mT.continuousWithinAt hs0).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall fun k => le_trans hs0 (le_of_lt (hu_gt k)))))
      (hfreq.mono fun k hk => by change x (u k) i₀ = mT (u k); rw [hidx_eq k, hk])
  set di₀ := opinionRhs φ x w i₀ s
  have hslopes :
      Tendsto (fun k => (u k - s)⁻¹ * (-(x (u k) i₀) - -(x s i₀))) atTop (𝓝 (-di₀)) := by
    have hslope := (htraj.hasDerivAt_opinion_sum_univ hs0 i₀).neg.tendsto_slope_zero
    have hcomp : Tendsto (fun k => (u k - s)⁻¹ • (-(x (s + (u k - s)) i₀) - -(x s i₀)))
        atTop (𝓝 (-di₀)) :=
      hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k => u k - s)
        (by simpa using hu_tendsto.sub_const s)
        (Eventually.of_forall fun k => ne_of_gt (sub_pos.mpr (hu_gt k))))
    simpa [smul_eq_mul, add_sub_cancel] using hcomp
  have hcd : c ≤ di₀ := hc i₀ (hkw ▸ hidx_mem kw) hi₀_min
  have hev_lt : ∀ᶠ k in atTop, (u k - s)⁻¹ * (-(x (u k) i₀) - -(x s i₀)) < r :=
    hslopes.eventually (Iio_mem_nhds (by linarith))
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
    (Eventually.of_forall hu_gt)).frequently
    ((hfreq.and_eventually hev_lt).mono fun k ⟨hk, hlt⟩ => by
      change (u k - s)⁻¹ * (-mT (u k) - -mT s) < r
      rw [hidx_eq k, hk, ← hi₀_min]
      exact hlt)

private lemma finset_inf'_sub_ge_of_lower_bound {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    {T : Finset (Fin N)} (hT : T.Nonempty) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ∀ s ∈ Set.Ico a b, ∀ i₀ ∈ T,
      x s i₀ = T.inf' hT (fun u => x s u) → c ≤ opinionRhs φ x w i₀ s) :
    c * (b - a) ≤ T.inf' hT (fun u => x b u) - T.inf' hT (fun u => x a u) := by
  let mT : ℝ → ℝ := fun t => T.inf' hT (fun u => x t u)
  have hcont_mT : ContinuousOn mT (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.finset_inf'_apply hT fun i _ =>
      continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion i)
  have hcont_f : ContinuousOn (fun s => -mT s + c * s) (Set.Icc a b) :=
    ((hcont_mT.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha))).neg).add
      (continuousOn_const.mul continuousOn_id)
  have hliminf : ∀ s ∈ Set.Ico a b, ∀ r : ℝ, 0 < r →
      ∃ᶠ q in 𝓝[>] s, (q - s)⁻¹ * ((-mT q + c * q) - (-mT s + c * s)) < r := by
    intro s hs r hr
    have hfreq := liminf_deriv_right_neg_finset_inf'_le htraj hT (le_trans ha hs.1)
      (hc s hs) (by linarith : -c < -c + r)
    refine (hfreq.and_eventually (eventually_mem_nhdsWithin (s := Set.Ioi s))).mono
      fun q ⟨hq, hqt⟩ => ?_
    have hqs : s < q := hqt
    have hne : q - s ≠ 0 := ne_of_gt (sub_pos.mpr hqs)
    have hid : (q - s)⁻¹ * ((-mT q + c * q) - (-mT s + c * s)) =
        (q - s)⁻¹ * (-mT q - -mT s) + c := by
      field_simp [hne]; ring
    rw [hid]
    linarith
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (K := 0) (ε := 0) hcont_f hliminf
    le_rfl (fun _ _ => by simp only [zero_mul, add_zero, le_rfl]) b ⟨hab, le_rfl⟩
  have hzero : gronwallBound (-mT a + c * a) 0 0 (b - a) = -mT a + c * a := by
    rw [gronwallBound_K0]; dsimp only; ring
  rw [hzero] at hgron
  change -mT b + c * b ≤ -mT a + c * a at hgron
  linarith

private lemma exists_min_subOpinionRhs_tendsto_zero {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    {L : ℝ≥0} (hL : ∀ i : Fin N, LipschitzOnWith L (opinionRhs φ x w i) (Set.Ici 0))
    {T : Finset (Fin N)} (hT : T.Nonempty) {T₀ xT : ℝ} (hT₀ : 0 ≤ T₀)
    (hmT_lim : Tendsto (fun t => T.inf' hT (fun a => x t a)) atTop (𝓝 xT))
    (hext_lim : Tendsto (extPull φ x w T) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
      ∃ i₀ ∈ T, x t i₀ = T.inf' hT (fun a => x t a) ∧ subOpinionRhs φ x w T i₀ t < ε := by
  classical
  let mT : ℝ → ℝ := fun t => T.inf' hT (fun a => x t a)
  have hmin_ne : ∀ t, (T.filter (fun i => x t i = mT t)).Nonempty := fun t => by
    obtain ⟨i, hi, hxi⟩ := Finset.exists_mem_eq_inf' hT (fun a => x t a)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi.symm⟩⟩
  let gT : ℝ → ℝ := fun t =>
    (T.filter (fun i => x t i = mT t)).inf' (hmin_ne t) (fun i => subOpinionRhs φ x w T i t)
  have hgT_nn : ∀ t ≥ 0, 0 ≤ gT t := fun t ht => by
    refine Finset.le_inf' (hmin_ne t) (fun i => subOpinionRhs φ x w T i t) fun i hi => ?_
    obtain ⟨_, hxi⟩ := Finset.mem_filter.mp hi
    have hdeg := degree_pos (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
    refine mul_nonneg (one_div_nonneg.mpr hdeg.le) (Finset.sum_nonneg fun j hj => ?_)
    have hw := (htraj.weight_mem_box t ht i j).1
    have hφ := (hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)).1
    have hle : mT t ≤ x t j := Finset.inf'_le (fun a => x t a) hj
    exact mul_nonneg (mul_nonneg hw hφ) (by linarith)
  have hext_nn : ∀ t ≥ 0, 0 ≤ extPull φ x w T t := fun t ht =>
    mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (htraj.weight_mem_box t ht i j).1
        (hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)).1)
  have hgT_tendsto : Tendsto gT atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (4 * ((L : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨T_E, hT_E⟩ := Metric.tendsto_atTop.mp hext_lim (ε / 8) (by positivity)
    obtain ⟨T_m, hT_m⟩ := Metric.tendsto_atTop.mp hmT_lim (ε * δ / 8) (by positivity)
    refine ⟨max (max T_E T_m) T₀ + δ, fun t ht => ?_⟩
    have hbase : max (max T_E T_m) T₀ ≤ t - δ := by linarith
    have ht₀ : 0 ≤ t := by linarith [le_max_right (max T_E T_m) T₀]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgT_nn t ht₀)]
    by_contra hnot
    have hge : ε ≤ gT t := not_lt.mp hnot
    have hE_le : ∀ s ∈ Set.Icc (t - δ) t, extPull φ x w T s < ε / 8 := fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1, le_max_right (max T_E T_m) T₀]
      have hsE : T_E ≤ s :=
        le_trans (le_trans (le_max_left T_E T_m) (le_max_left _ T₀)) (hbase.trans hs.1)
      have h := hT_E s hsE
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hext_nn s hs0)] at h
    have hlb : ∀ s ∈ Set.Icc (t - δ) t, ε / 2 ≤ gT s := fun s hs => by
      by_cases hst : s = t
      · subst hst; linarith
      have hs0 : 0 ≤ s := by linarith [hs.1, le_max_right (max T_E T_m) T₀]
      obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_eq_inf' (hmin_ne t)
        (fun i => subOpinionRhs φ x w T i t)
      obtain ⟨i₁, hi₁⟩ := Finset.exists_mem_eq_inf' (hmin_ne s)
        (fun i => subOpinionRhs φ x w T i s)
      obtain ⟨hi₀T, hxi₀⟩ := Finset.mem_filter.mp hi₀.1
      obtain ⟨hi₁T, hxi₁⟩ := Finset.mem_filter.mp hi₁.1
      have hlt : s < t := lt_of_le_of_ne hs.2 hst
      have hΔs : 0 ≤ x s i₀ - x s i₁ := by
        have hle : mT s ≤ x s i₀ := Finset.inf'_le (fun a => x s a) hi₀T
        linarith
      have hΔt : x t i₀ - x t i₁ ≤ 0 := by
        have hle : mT t ≤ x t i₁ := Finset.inf'_le (fun a => x t a) hi₁T
        linarith
      obtain ⟨ξ, hξ, hξ_deriv⟩ := exists_hasDerivAt_eq_slope
        (fun u => x u i₀ - x u i₁) (fun u => opinionRhs φ x w i₀ u - opinionRhs φ x w i₁ u)
        hlt
        (((htraj.continuousOn_opinion i₀).sub (htraj.continuousOn_opinion i₁)).mono
          fun u hu => hs0.trans hu.1)
        fun u hu => ((htraj.hasDerivAt_opinion_sum_univ (hs0.trans hu.1.le) i₀).sub
          (htraj.hasDerivAt_opinion_sum_univ (hs0.trans hu.1.le) i₁))
      have hslope_np : opinionRhs φ x w i₀ ξ - opinionRhs φ x w i₁ ξ ≤ 0 := by
        rw [hξ_deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hlt.le)
      have hξ0 : 0 ≤ ξ := hs0.trans hξ.1.le
      have hlip0 := lipschitzOnWith_iff_dist_le_mul.mp (hL i₀) t ht₀ ξ hξ0
      have hlip1 := lipschitzOnWith_iff_dist_le_mul.mp (hL i₁) ξ hξ0 s hs0
      simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.2.le)] at hlip0
      simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.1.le)] at hlip1
      have h0_le := (abs_le.mp hlip0).2
      have h1_le := (abs_le.mp hlip1).2
      have hdiff_le : opinionRhs φ x w i₀ t ≤ opinionRhs φ x w i₁ s + (L : ℝ) * (t - s) := by
        have hlin : (L : ℝ) * (t - ξ) + (L : ℝ) * (ξ - s) = (L : ℝ) * (t - s) := by ring
        linarith
      have hrb0 := (abs_le.mp (abs_opinionRhs_sub_subOpinionRhs_le htraj hstd.phi_range
        hi₀T ht₀)).1
      have hrb1 := (abs_le.mp (abs_opinionRhs_sub_subOpinionRhs_le htraj hstd.phi_range
        hi₁T hs0)).2
      have hEt := hE_le t ⟨by linarith, le_rfl⟩
      have hEs := hE_le s hs
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hts_le : t - s ≤ δ := by linarith [hs.1]
      have hmul : (L : ℝ) * (t - s) ≤ ((L : ℝ) + 1) * δ := by
        calc (L : ℝ) * (t - s)
            ≤ ((L : ℝ) + 1) * (t - s) :=
              mul_le_mul_of_nonneg_right (by linarith) hts_nn
          _ ≤ ((L : ℝ) + 1) * δ :=
              mul_le_mul_of_nonneg_left hts_le (by positivity)
      have hprod : ((L : ℝ) + 1) * δ = ε / 4 := by dsimp [δ]; field_simp
      linarith [hi₀.2, hi₁.2]
    have hc_lb : ∀ s ∈ Set.Ico (t - δ) t, ∀ i₀ ∈ T,
        x s i₀ = mT s → ε / 4 ≤ opinionRhs φ x w i₀ s := by
      intro s hs i₀ hi₀T hxi₀
      have hs0 : 0 ≤ s := by linarith [hs.1, le_max_right (max T_E T_m) T₀]
      have hg_le : gT s ≤ subOpinionRhs φ x w T i₀ s :=
        Finset.inf'_le (fun i => subOpinionRhs φ x w T i s) (Finset.mem_filter.mpr ⟨hi₀T, hxi₀⟩)
      have hrb := (abs_le.mp (abs_opinionRhs_sub_subOpinionRhs_le htraj hstd.phi_range
        hi₀T hs0)).1
      have hEs := hE_le s ⟨hs.1, hs.2.le⟩
      have hgs := hlb s ⟨hs.1, hs.2.le⟩
      linarith
    have hinc := finset_inf'_sub_ge_of_lower_bound htraj hT
      (by linarith [le_max_right (max T_E T_m) T₀]) (by linarith [hδ_pos]) hc_lb
    have hm1 := hT_m (t - δ)
      (le_trans (le_trans (le_max_right T_E T_m) (le_max_left _ T₀)) hbase)
    have hm2 := hT_m t
      (le_trans (le_trans (le_max_right T_E T_m) (le_max_left _ T₀)) (by linarith))
    rw [Real.dist_eq] at hm1 hm2
    have hm_diff : mT t - mT (t - δ) < ε * δ / 4 := by
      linarith [(abs_lt.mp hm1).1, (abs_lt.mp hm2).2]
    have hprod_eq : ε / 4 * (t - (t - δ)) = ε * δ / 4 := by ring
    linarith
  intro ε hε
  filter_upwards [hgT_tendsto.eventually (Iio_mem_nhds hε)] with t ht
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
    Finset.exists_mem_eq_inf' (hmin_ne t) (fun i => subOpinionRhs φ x w T i t)
  obtain ⟨hi₀T, hxi₀⟩ := Finset.mem_filter.mp hi₀_mem
  exact ⟨i₀, hi₀T, hxi₀, by linarith [ht, hi₀_eq]⟩

/-! ### Memory dichotomy and inductive clustering within isolated R-chains -/

private lemma memory_dichotomy_of_min_subOpinionRhs {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R)
    {T : Finset (Fin N)} (hT : T.Nonempty)
    (hg_small : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
      ∃ i₀ ∈ T, x t i₀ = T.inf' hT (fun a => x t a) ∧ subOpinionRhs φ x w T i₀ t < ε)
    {j : Fin N} (hj : j ∈ T) :
    Tendsto (fun t => x t j - T.inf' hT (fun a => x t a)) atTop (𝓝 0) ∨
      Tendsto (fun t => φ (x t j - T.inf' hT (fun a => x t a))) atTop (𝓝 0) := by
  have htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp hmem
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hnot_x, hnot_phi⟩ := hnot
  let mT : ℝ → ℝ := fun t => T.inf' hT (fun a => x t a)
  change ¬ Tendsto (fun t => x t j - mT t) atTop (𝓝 0) at hnot_x
  change ¬ Tendsto (fun t => φ (x t j - mT t)) atTop (𝓝 0) at hnot_phi
  rw [Metric.tendsto_atTop] at hnot_x
  push Not at hnot_x
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hnot_x
  have hdiff_mem : ∀ t ≥ 0, x t j - mT t ∈ Set.Icc (-2 : ℝ) 2 := fun t ht => by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hT (fun u => x t u)
    have hm := htraj.opinion_mem_Icc t ht a
    have hj_mem := htraj.opinion_mem_Icc t ht j
    change mT t = x t a at ha
    exact ⟨by linarith [hm.2, hj_mem.1], by linarith [hm.1, hj_mem.2]⟩
  have hnot_ge : ¬ (∀ ε > (0 : ℝ), ∀ᶠ t in atTop, R - ε < |x t j - mT t|) :=
    fun h => hnot_phi (hbc.tendsto_zero_of_eventually_ge hdiff_mem h)
  push Not at hnot_ge
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hnot_ge
  rw [Filter.frequently_atTop] at hε₁
  set r₀ : ℝ := min (r₁ / 2) (R / 4)
  set η : ℝ := min (ε₁ / 2) (R / 4)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁_pos) (by linarith [hbc.radius_pos])
  have hη_pos : 0 < η := lt_min (half_pos hε₁_pos) (by linarith [hbc.radius_pos])
  have hr₀_le : r₀ ≤ R / 4 := min_le_right _ _
  have hη_le : η ≤ R / 4 := min_le_right _ _
  have hr₀_lt : r₀ < R - η := by linarith [hbc.radius_pos]
  set τ : ℝ := min 1 ((min r₀ η) / 8)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  have hτ_le_one : τ ≤ 1 := min_le_left _ _
  have h4τ_r₀ : 4 * τ ≤ r₀ / 2 := by
    linarith [min_le_right (1 : ℝ) ((min r₀ η) / 8), min_le_left r₀ η]
  have h4τ_η : 4 * τ ≤ η / 2 := by
    linarith [min_le_right (1 : ℝ) ((min r₀ η) / 8), min_le_right r₀ η]
  set K : Set ℝ := Set.Icc (r₀ / 2) (R - η / 2)
  have hK_ne : K.Nonempty := ⟨r₀ / 2, le_rfl, by linarith [hbc.radius_pos]⟩
  have hK_sub : K ⊆ Set.Icc (-2 : ℝ) 2 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2, hbc.radius_lt_two]⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn hK_ne (hbc.continuousOn.mono hK_sub)
  have hcmin_pos : 0 < φ u₀ := by
    refine hbc.pos_of_abs_lt u₀ (hK_sub hu₀_mem) ?_
    rw [abs_of_nonneg (by linarith [hu₀_mem.1])]
    linarith [hu₀_mem.2]
  set δ₀ : ℝ := φ u₀ * (1 - Real.exp (-τ)) * φ u₀ * r₀
  have hexp_lt : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hδ₀_pos : 0 < δ₀ := mul_pos (mul_pos (mul_pos hcmin_pos (by linarith)) hcmin_pos) hr₀_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  obtain ⟨T_g, hT_g⟩ := eventually_atTop.mp (hg_small (δ₀ / (N : ℝ)) (div_pos hδ₀_pos hN_pos))
  set M : ℝ := max T_g 1
  obtain ⟨t₁, ht₁_ge, ht₁_le⟩ := hε₁ M
  have ht₁_nn : 0 ≤ t₁ := by linarith [le_max_right T_g 1]
  have hmT_le_t₁ : mT t₁ ≤ x t₁ j := Finset.inf'_le (fun a => x t₁ a) hj
  have ht₁_diff_le : x t₁ j - mT t₁ ≤ R - ε₁ := by
    rwa [abs_of_nonneg (sub_nonneg.mpr hmT_le_t₁)] at ht₁_le
  have hex_t : ∃ t ≥ M, x t j - mT t ∈ Set.Icc r₀ (R - η) := by
    by_cases h_ge : r₀ ≤ x t₁ j - mT t₁
    · exact ⟨t₁, ht₁_ge, h_ge, by linarith [min_le_left (ε₁ / 2) (R / 4)]⟩
    · push Not at h_ge
      obtain ⟨t₂, ht₂_ge, ht₂_dist⟩ := hr₁ t₁
      have ht₂_nn : 0 ≤ t₂ := ht₁_nn.trans ht₂_ge
      have hmT_le_t₂ : mT t₂ ≤ x t₂ j := Finset.inf'_le (fun a => x t₂ a) hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hmT_le_t₂)] at ht₂_dist
      have hcont_d : ContinuousOn (fun s => x s j - mT s) (Set.Icc t₁ t₂) := by
        have hcont_mT : ContinuousOn mT (Set.Ici 0) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact Continuous.finset_inf'_apply hT fun a _ =>
            continuousOn_iff_continuous_domRestrict.mp (htraj.continuousOn_opinion a)
        exact ((htraj.continuousOn_opinion j).sub hcont_mT).mono
          (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₁_nn))
      have hr₀_mem_Icc : r₀ ∈ Set.Icc (x t₁ j - mT t₁) (x t₂ j - mT t₂) :=
        ⟨le_of_lt h_ge, le_trans (min_le_left _ _) (by linarith)⟩
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc ht₂_ge hcont_d hr₀_mem_Icc
      dsimp only at ht_eq
      exact ⟨t, ht₁_ge.trans ht_mem.1, by rw [ht_eq]; exact ⟨le_rfl, le_of_lt hr₀_lt⟩⟩
  obtain ⟨t, ht_ge, ht_band⟩ := hex_t
  have ht_ge_Tg : T_g ≤ t := (le_max_left T_g 1).trans ht_ge
  have ht_ge_one : 1 ≤ t := (le_max_right T_g 1).trans ht_ge
  have ht_nn : 0 ≤ t := by linarith
  have httau_nn : 0 ≤ t - τ := by linarith
  obtain ⟨i₀, hi₀T, hxi₀, hsub_lt⟩ := hT_g t ht_ge_Tg
  have hij_ne : i₀ ≠ j := by
    intro heq
    rw [heq] at hxi₀
    linarith [ht_band.1]
  have hx_lip : ∀ i : Fin N, LipschitzOnWith 2 (fun s => x s i) (Set.Ici 0) := fun i => by
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s hs => (htraj.hasDerivAt_opinion_sum_univ hs i).hasDerivWithinAt) (fun s hs => ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_opinionRhs_le_two htraj hstd.phi_range hs i
  have hband_u : ∀ s ∈ Set.Icc (t - τ) t, x s j - x s i₀ ∈ K := fun s hs => by
    have hs0 : 0 ≤ s := httau_nn.trans hs.1
    have hj_lip := lipschitzOnWith_iff_dist_le_mul.mp (hx_lip j) s hs0 t ht_nn
    have hi₀_lip := lipschitzOnWith_iff_dist_le_mul.mp (hx_lip i₀) s hs0 t ht_nn
    simp only [Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hs.2),
      NNReal.coe_ofNat] at hj_lip hi₀_lip
    have hdiff_ts : t - s ≤ τ := by linarith [hs.1]
    have h1 := abs_le.mp hj_lip
    have h2 := abs_le.mp hi₀_lip
    refine ⟨?_, ?_⟩ <;> linarith [ht_band.1, ht_band.2, hxi₀]
  have hw_lb : φ u₀ * (1 - Real.exp (-τ)) ≤ w t i₀ j := by
    have hduh := memory_weight_duhamel hmem hbc.continuousOn hij_ne ht_nn
    have hint_phi :
        IntervalIntegrable (fun s => Real.exp (s - t) * φ (x s j - x s i₀)) volume 0 t :=
      (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn).mul
        ((hbc.continuousOn.comp (((htraj.continuousOn_opinion j).sub
          (htraj.continuousOn_opinion i₀)).mono Set.Icc_subset_Ici_self)
          (fun s hs => htraj.opinion_diff_mem_Icc hs.1 i₀ j)))).intervalIntegrable_of_Icc ht_nn
    have htau_mem : t - τ ∈ Set.uIcc (0 : ℝ) t := by
      rw [Set.uIcc_of_le ht_nn]
      exact ⟨httau_nn, by linarith⟩
    have hsplit : (∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i₀)) =
        (∫ s in (0 : ℝ)..(t - τ), Real.exp (s - t) * φ (x s j - x s i₀)) +
        (∫ s in (t - τ)..t, Real.exp (s - t) * φ (x s j - x s i₀)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_phi.mono_set (Set.uIcc_subset_uIcc_left htau_mem))
        (hint_phi.mono_set (Set.uIcc_subset_uIcc_right htau_mem))).symm
    have hint1_nn : 0 ≤ ∫ s in (0 : ℝ)..(t - τ), Real.exp (s - t) * φ (x s j - x s i₀) :=
      intervalIntegral.integral_nonneg httau_nn fun s hs =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (hbc.nonneg (htraj.opinion_diff_mem_Icc hs.1 i₀ j))
    have hint2_lb : φ u₀ * (1 - Real.exp (-τ)) ≤
        ∫ s in (t - τ)..t, Real.exp (s - t) * φ (x s j - x s i₀) := by
      have hint_l : IntervalIntegrable (fun s => Real.exp (s - t) * φ u₀) volume (t - τ) t :=
        (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
          continuous_const).continuousOn).intervalIntegrable_of_Icc (by linarith)
      have hint_r :
          IntervalIntegrable (fun s => Real.exp (s - t) * φ (x s j - x s i₀)) volume (t - τ) t :=
        hint_phi.mono_set (by
          rw [Set.uIcc_of_le (by linarith : t - τ ≤ t), Set.uIcc_of_le ht_nn]
          exact Set.Icc_subset_Icc_left httau_nn)
      have hmono := intervalIntegral.integral_mono_on (by linarith : t - τ ≤ t) hint_l hint_r
        fun s hs => mul_le_mul_of_nonneg_left (hu₀_min (hband_u s hs)) (le_of_lt (Real.exp_pos _))
      have hval : ∫ s in (t - τ)..t, Real.exp (s - t) * φ u₀ = φ u₀ * (1 - Real.exp (-τ)) := by
        have hswap : (fun s => Real.exp (s - t) * φ u₀) =
            fun s => (Real.exp (-t) * φ u₀) * Real.exp s := by
          ext s; rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring
        rw [hswap, intervalIntegral.integral_const_mul, integral_exp_eq, mul_sub]
        have h1 : Real.exp (-t) * φ u₀ * Real.exp t = φ u₀ := by
          rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        have h2 : Real.exp (-t) * φ u₀ * Real.exp (t - τ) = φ u₀ * Real.exp (-τ) := by
          rw [mul_right_comm, ← Real.exp_add]
          have : -t + (t - τ) = -τ := by ring
          rw [this, mul_comm]
        rw [h1, h2]; ring
      linarith
    have hw0_nn : 0 ≤ Real.exp (-t) * w 0 i₀ j :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (htraj.weight_mem_box 0 le_rfl i₀ j).1
    linarith
  have hterm_lb : δ₀ ≤ w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀) := by
    have hφ_t : φ u₀ ≤ φ (x t j - x t i₀) :=
      hu₀_min (hband_u t ⟨by linarith, le_rfl⟩)
    have hdiff_t : r₀ ≤ x t j - x t i₀ := by linarith [ht_band.1]
    have h1 : φ u₀ * (1 - Real.exp (-τ)) * φ u₀ ≤ w t i₀ j * φ (x t j - x t i₀) :=
      mul_le_mul hw_lb hφ_t (le_of_lt hcmin_pos) (htraj.weight_mem_box t ht_nn i₀ j).1
    exact mul_le_mul h1 hdiff_t (le_of_lt hr₀_pos)
      (mul_nonneg (htraj.weight_mem_box t ht_nn i₀ j).1
        (hbc.nonneg (htraj.opinion_diff_mem_Icc ht_nn i₀ j)))
  have hterm_nn : ∀ b ∈ T, 0 ≤ w t i₀ b * φ (x t b - x t i₀) * (x t b - x t i₀) := by
    intro b hb
    have hle_b := Finset.inf'_le (fun a => x t a) hb
    exact mul_nonneg (mul_nonneg (htraj.weight_mem_box t ht_nn i₀ b).1
      (hbc.nonneg (htraj.opinion_diff_mem_Icc ht_nn i₀ b))) (by linarith [hxi₀])
  have hsum_lb : w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀) ≤
      ∑ b ∈ T, w t i₀ b * φ (x t b - x t i₀) * (x t b - x t i₀) :=
    Finset.single_le_sum hterm_nn hj
  have hdeg_pos := degree_pos (htraj.weight_mem_box t ht_nn) (htraj.diag_eq_one t ht_nn) i₀
  have hdeg_le := degree_le_card (htraj.weight_mem_box t ht_nn) i₀
  have hinv_le : 1 / (N : ℝ) ≤ 1 / degree (w t) i₀ := one_div_le_one_div_of_le hdeg_pos hdeg_le
  have hsub_lb : δ₀ / (N : ℝ) ≤ subOpinionRhs φ x w T i₀ t := by
    rw [subOpinionRhs, div_eq_mul_one_div, mul_comm δ₀]
    calc (1 / (N : ℝ)) * δ₀
        ≤ (1 / (N : ℝ)) * (w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀)) :=
          mul_le_mul_of_nonneg_left hterm_lb (by positivity)
      _ ≤ (1 / degree (w t) i₀) * (w t i₀ j * φ (x t j - x t i₀) * (x t j - x t i₀)) :=
          mul_le_mul_of_nonneg_right hinv_le (le_trans (le_of_lt hδ₀_pos) hterm_lb)
      _ ≤ (1 / degree (w t) i₀) *
            ∑ b ∈ T, w t i₀ b * φ (x t b - x t i₀) * (x t b - x t i₀) :=
          mul_le_mul_of_nonneg_left hsum_lb (one_div_nonneg.mpr hdeg_pos.le)
  linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t => ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfn]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cluster_within_rChain_aux {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R)
    {L : ℝ≥0} (hL : ∀ i : Fin N, LipschitzOnWith L (opinionRhs φ x w i) (Set.Ici 0))
    {S : Finset (Fin N)} {T₀ xS : ℝ} (hT₀ : 0 ≤ T₀)
    (hiso : ∀ t ≥ T₀, ∀ i ∈ S, ∀ j ∉ S, φ (x t j - x t i) = 0)
    (hchain : ∀ t ≥ T₀, IsRChainOn R S (x t)) :
    ∀ k : ℕ, ∀ n : ℕ, ∀ T : Finset (Fin N), T.card = k → T ⊆ S → ∀ hT : T.Nonempty,
      (∀ j ∈ S \ T, ∃ c : ℝ, c ≤ xS + ((n : ℝ) - 1) * R ∧
        Tendsto (fun t => x t j) atTop (𝓝 c)) →
      Tendsto (fun t => T.inf' hT (fun a => x t a)) atTop (𝓝 (xS + (n : ℝ) * R)) →
      ∀ i ∈ T, ∃ m : ℕ, Tendsto (fun t => x t i) atTop (𝓝 (xS + (m : ℝ) * R)) := by
  classical
  have htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp hmem
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n T hk hTS hT hST_lim hmT_lim
    let mT : ℝ → ℝ := fun t => T.inf' hT (fun a => x t a)
    change Tendsto mT atTop (𝓝 (xS + (n : ℝ) * R)) at hmT_lim
    have hext_pair : ∀ i ∈ T, ∀ j ∈ Tᶜ,
        Tendsto (fun t => w t i j * φ (x t j - x t i)) atTop (𝓝 0) := by
      intro i hi j hj
      have hφ_zero : Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 0) := by
        by_cases hjS : j ∈ S
        · have hjST : j ∈ S \ T := Finset.mem_sdiff.mpr ⟨hjS, Finset.mem_compl.mp hj⟩
          obtain ⟨c, hc_le, hj_lim⟩ := hST_lim j hjST
          refine hbc.tendsto_zero_of_eventually_ge
            (fun t ht => htraj.opinion_diff_mem_Icc ht i j) (fun ε hε => ?_)
          have hm_ev :=
            eventually_atTop.mpr ((Metric.tendsto_atTop.mp hmT_lim) (ε / 2) (half_pos hε))
          have hj_ev :=
            eventually_atTop.mpr ((Metric.tendsto_atTop.mp hj_lim) (ε / 2) (half_pos hε))
          filter_upwards [hm_ev, hj_ev, eventually_ge_atTop (0 : ℝ)] with t hm_t hj_t _
          rw [Real.dist_eq, abs_lt] at hm_t hj_t
          have hmt_le : mT t ≤ x t i := Finset.inf'_le (fun a => x t a) hi
          have hsub : R - ε < x t i - x t j := by linarith
          exact hsub.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop T₀] with t ht
          exact (hiso t ht i (hTS hi) j hjS).symm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφ_zero ?_ ?_ <;>
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hw := htraj.weight_mem_box t ht i j
        have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
        first
        | exact mul_nonneg hw.1 hφ.1
        | exact mul_le_of_le_one_left hφ.1 hw.2
    have hext_lim : Tendsto (extPull φ x w T) atTop (𝓝 0) := by
      have hsum_row : ∀ i ∈ T,
          Tendsto (fun t => ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i)) atTop (𝓝 0) :=
        fun i hi => tendsto_finset_sum_zero Tᶜ fun j hj => hext_pair i hi j hj
      have hsum : Tendsto
          (fun t => ∑ i ∈ T, ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i)) atTop (𝓝 0) :=
        tendsto_finset_sum_zero T hsum_row
      have hext_eq : extPull φ x w T =
          fun t => 2 * ∑ i ∈ T, ∑ j ∈ Tᶜ, w t i j * φ (x t j - x t i) := rfl
      rw [hext_eq]
      simpa using hsum.const_mul 2
    have hg_small := exists_min_subOpinionRhs_tendsto_zero htraj hstd hL hT hT₀ hmT_lim hext_lim
    have hdich : ∀ j ∈ T, Tendsto (fun t => x t j - mT t) atTop (𝓝 0) ∨
        Tendsto (fun t => φ (x t j - mT t)) atTop (𝓝 0) := fun j hj =>
      memory_dichotomy_of_min_subOpinionRhs hmem hstd hbc hT hg_small hj
    let G₁ : Finset (Fin N) := T.filter (fun j => Tendsto (fun t => x t j - mT t) atTop (𝓝 0))
    let G₂ : Finset (Fin N) := T \ G₁
    have hG₁_lim : ∀ j ∈ G₁, Tendsto (fun t => x t j) atTop (𝓝 (xS + (n : ℝ) * R)) := by
      intro j hj
      have h1 := (Finset.mem_filter.mp hj).2
      simpa using h1.add hmT_lim
    have hG₁_ne : G₁.Nonempty := by
      have h_ex : ∀ m : ℕ, ∃ idx ∈ T, mT (m : ℝ) = x (m : ℝ) idx := fun m =>
        Finset.exists_mem_eq_inf' hT (fun a => x (m : ℝ) a)
      choose idx hidx_mem hidx_eq using h_ex
      obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
      have hfreq : ∃ᶠ m : ℕ in atTop, idx m = i₀ :=
        Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀_inf)
      obtain ⟨m₀, hm₀⟩ := hfreq.exists
      have hi₀T : i₀ ∈ T := hm₀ ▸ hidx_mem m₀
      refine ⟨i₀, Finset.mem_filter.mpr ⟨hi₀T, ?_⟩⟩
      rcases hdich i₀ hi₀T with h_conv | h_phi
      · exact h_conv
      · exfalso
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          (hbc.eventually_sub_lt_abs_of_tendsto_zero h_phi (half_pos hbc.radius_pos))
        obtain ⟨m, hm_eq, hm_ge⟩ := (hfreq.and_eventually
          (eventually_ge_atTop (Nat.ceil (max N₁ 0)))).exists
        have hm_N₁ : N₁ ≤ (m : ℝ) :=
          (le_max_left N₁ 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm_ge))
        have hlt := hN₁ (m : ℝ) hm_N₁
        have heq0 : x (m : ℝ) i₀ - mT (m : ℝ) = 0 := by
          rw [← hm_eq, ← hidx_eq m, sub_self]
        rw [heq0, abs_zero] at hlt
        linarith [hbc.radius_pos]
    by_cases hG₂_ne : G₂.Nonempty
    · have hG₂_sub : G₂ ⊆ S := Finset.sdiff_subset.trans hTS
      have hG₂_lt : G₂.card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro heq
        obtain ⟨i₀, hi₀⟩ := hG₁_ne
        have hi₀T : i₀ ∈ T := (Finset.mem_filter.mp hi₀).1
        have hi₀_G₂ : i₀ ∈ G₂ := heq ▸ hi₀T
        exact (Finset.mem_sdiff.mp hi₀_G₂).2 hi₀
      have hST₂ : ∀ j ∈ S \ G₂, ∃ c : ℝ, c ≤ xS + (((n + 1 : ℕ) : ℝ) - 1) * R ∧
          Tendsto (fun t => x t j) atTop (𝓝 c) := by
        intro j hj
        obtain ⟨hjS, hjG₂⟩ := Finset.mem_sdiff.mp hj
        by_cases hjT : j ∈ T
        · have hjG₁ : j ∈ G₁ := by
            by_contra hnot
            exact hjG₂ (Finset.mem_sdiff.mpr ⟨hjT, hnot⟩)
          exact ⟨xS + (n : ℝ) * R, by push_cast; linarith, hG₁_lim j hjG₁⟩
        · obtain ⟨c, hc_le, hc_lim⟩ := hST_lim j (Finset.mem_sdiff.mpr ⟨hjS, hjT⟩)
          exact ⟨c, by push_cast; linarith [hbc.radius_pos], hc_lim⟩
      have hmG₂_lim : Tendsto (fun t => G₂.inf' hG₂_ne (fun a => x t a)) atTop
          (𝓝 (xS + ((n + 1 : ℕ) : ℝ) * R)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        set ε' : ℝ := min ε (R / 3)
        have hε'_pos : 0 < ε' := lt_min hε (by linarith [hbc.radius_pos])
        have hG₂_lb_each : ∀ j ∈ G₂,
            ∀ᶠ t in atTop, xS + ((n + 1 : ℕ) : ℝ) * R - ε' < x t j := by
          intro j hj
          obtain ⟨hjT, hjG₁⟩ := Finset.mem_sdiff.mp hj
          have hφ : Tendsto (fun t => φ (x t j - mT t)) atTop (𝓝 0) :=
            (hdich j hjT).resolve_left fun h =>
              hjG₁ (Finset.mem_filter.mpr ⟨hjT, h⟩)
          have h1 := hbc.eventually_sub_lt_abs_of_tendsto_zero hφ (half_pos hε'_pos)
          have h2 := eventually_atTop.mpr
            ((Metric.tendsto_atTop.mp hmT_lim) (ε' / 2) (half_pos hε'_pos))
          filter_upwards [h1, h2] with t h1t h2t
          rw [Real.dist_eq, abs_lt] at h2t
          have hmt_le : mT t ≤ x t j := Finset.inf'_le (fun a => x t a) hjT
          rw [abs_of_nonneg (sub_nonneg.mpr hmt_le)] at h1t
          push_cast
          linarith
        have hG₂_lb : ∀ᶠ t in atTop,
            ∀ j ∈ G₂, xS + ((n + 1 : ℕ) : ℝ) * R - ε' < x t j :=
          (Filter.eventually_all_finset G₂).mpr hG₂_lb_each
        have hSG₂_ub_each : ∀ j ∈ S \ G₂,
            ∀ᶠ t in atTop, x t j < xS + (n : ℝ) * R + ε' := by
          intro j hj
          obtain ⟨c, hc_le, hc_lim⟩ := hST₂ j hj
          filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hc_lim ε' hε'_pos)]
            with t ht
          rw [Real.dist_eq, abs_lt] at ht
          push_cast at hc_le
          linarith
        have hSG₂_ub : ∀ᶠ t in atTop,
            ∀ j ∈ S \ G₂, x t j < xS + (n : ℝ) * R + ε' :=
          (Filter.eventually_all_finset (S \ G₂)).mpr hSG₂_ub_each
        obtain ⟨T_all, hT_all⟩ := eventually_atTop.mp
          ((hG₂_lb.and hSG₂_ub).and (eventually_ge_atTop T₀))
        refine ⟨T_all, fun t ht => ?_⟩
        obtain ⟨⟨hlb, hub⟩, ht_T₀⟩ := hT_all t ht
        have hm_lb : xS + ((n + 1 : ℕ) : ℝ) * R - ε' < G₂.inf' hG₂_ne (fun a => x t a) := by
          obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf' hG₂_ne (fun a => x t a)
          rw [hj_eq]
          exact hlb j hj
        have hm_ub : G₂.inf' hG₂_ne (fun a => x t a) < xS + ((n + 1 : ℕ) : ℝ) * R + ε' := by
          obtain ⟨m, e, hmono, hadj⟩ := (isRChainOn_iff R S (x t)).mp (hchain t ht_T₀)
          let Pfilt : Fin m → Prop := fun a => (e a).1 ∈ G₂
          let g₀ := hG₂_ne.choose
          have hg₀ : g₀ ∈ G₂ := hG₂_ne.choose_spec
          have hg₀S : g₀ ∈ S := hG₂_sub hg₀
          have hne_filt : (Finset.univ.filter Pfilt).Nonempty :=
            ⟨e.symm ⟨g₀, hg₀S⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Pfilt] using hg₀⟩⟩
          let k₁ : Fin m := (Finset.univ.filter Pfilt).min' hne_filt
          have hk₁_mem : (e k₁).1 ∈ G₂ :=
            (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter Pfilt) hne_filt)).2
          have hk₁_min : ∀ a : Fin m, (e a).1 ∈ G₂ → k₁ ≤ a := fun a ha =>
            Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          obtain ⟨i₀, hi₀G₁⟩ := hG₁_ne
          have hi₀T : i₀ ∈ T := (Finset.mem_filter.mp hi₀G₁).1
          have hi₀_SG₂ : i₀ ∈ S \ G₂ := Finset.mem_sdiff.mpr ⟨hTS hi₀T, fun h =>
            (Finset.mem_sdiff.mp h).2 hi₀G₁⟩
          have hk₁_pos : 0 < k₁.1 := by
            by_contra h0
            have hk₁_le : k₁ ≤ e.symm ⟨i₀, hTS hi₀T⟩ :=
              Fin.le_def.mpr (by have : k₁.1 = 0 := Nat.eq_zero_of_not_pos h0; omega)
            have hle_x : x t (e k₁) ≤ x t i₀ := by
              simpa using hmono hk₁_le
            have h1 := hub i₀ hi₀_SG₂
            have h2 := hlb (e k₁).1 hk₁_mem
            have hε'_le : ε' ≤ R / 3 := min_le_right ε (R / 3)
            push_cast at h2
            linarith
          have hk_lt : (k₁.1 - 1) + 1 < m := by omega
          let k₀ : Fin m := ⟨k₁.1 - 1, Nat.lt_of_succ_lt hk_lt⟩
          have hk₀_not_G₂ : (e k₀).1 ∉ G₂ := fun hmem => by
            have hle := hk₁_min k₀ hmem; change k₁.1 ≤ k₁.1 - 1 at hle; omega
          have hk₀_SG₂ : (e k₀).1 ∈ S \ G₂ :=
            Finset.mem_sdiff.mpr ⟨(e k₀).2, hk₀_not_G₂⟩
          have hk₁_eq : (⟨(k₁.1 - 1) + 1, hk_lt⟩ : Fin m) = k₁ := by ext; dsimp; omega
          have hstep := hadj (k₁.1 - 1) hk_lt
          rw [hk₁_eq] at hstep
          have hinf_le : G₂.inf' hG₂_ne (fun a => x t a) ≤ x t (e k₁) :=
            Finset.inf'_le (fun a => x t a) hk₁_mem
          have hk₀_ub := hub (e k₀).1 hk₀_SG₂
          push_cast
          linarith
        rw [Real.dist_eq, abs_lt]
        have hε'_le : ε' ≤ ε := min_le_left ε (R / 3)
        exact ⟨by linarith, by linarith⟩
      have hG₂_lim := ih G₂.card hG₂_lt (n + 1) G₂ rfl hG₂_sub hG₂_ne hST₂ hmG₂_lim
      intro i hi
      by_cases hi₁ : i ∈ G₁
      · exact ⟨n, hG₁_lim i hi₁⟩
      · exact hG₂_lim i (Finset.mem_sdiff.mpr ⟨hi, hi₁⟩)
    · have hG₂_empty : G₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG₂_ne
      intro i hi
      have hi₁ : i ∈ G₁ := by
        by_contra hnot
        have hi₂ : i ∈ G₂ := Finset.mem_sdiff.mpr ⟨hi, hnot⟩
        rw [hG₂_empty] at hi₂
        exact Finset.notMem_empty i hi₂
      exact ⟨n, hG₁_lim i hi₁⟩

/-! ### Proposition 4.1: Clustering and link decoupling under bounded confidence -/

/-- **Proposition 4.1** (`Prop: BC, memory weight dynamics`, `main.tex:375-402`): under memory
weight dynamics and a smooth bounded confidence interaction function $\phi$ of radius
$R \in (0, 2)$, all opinions converge to limiting values $x_i^*$ and every pair $(i, j)$ satisfies
either $x_j(t) - x_i(t) \to 0$ with $w_{ij}(t) \to \phi(0)$ ($1$ if $i = j$) or
$\phi(x_j(t) - x_i(t)) \to 0$ with $w_{ij}(t) \to 0$. -/
theorem cluster_or_decouple_of_bc_memory {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R) :
    (∃ xStar : Fin N → ℝ, ∀ i : Fin N, Tendsto (fun t => x t i) atTop (𝓝 (xStar i))) ∧
      ∀ i j : Fin N,
        (Tendsto (fun t => x t j - x t i) atTop (𝓝 0) ∧
          Tendsto (fun t => w t i j) atTop (𝓝 (if i = j then 1 else φ 0))) ∨
        (Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 0) ∧
          Tendsto (fun t => w t i j) atTop (𝓝 0)) := by
  classical
  have htraj : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp hmem
  by_cases hN : N = 0
  · subst hN
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_opinionRhs_memory hmem hstd
  obtain ⟨T₀, hT₀, P, hP_disj, hP_cov, hP_ne, hP_iso, hP_chain⟩ :=
    exists_rChain_decomposition_of_bc_memory htraj hstd hbc
  have hS_conv : ∀ S ∈ P, ∃ xS ∈ Set.Icc (-1 : ℝ) 1,
      ∀ i ∈ S, ∃ m : ℕ, Tendsto (fun t => x t i) atTop (𝓝 (xS + (m : ℝ) * R)) := by
    intro S hS
    have hS_ne := hP_ne S hS
    let mS : ℝ → ℝ := fun t => S.inf' hS_ne (fun a => x t a)
    have hmS_mono : MonotoneOn mS (Set.Ici T₀) := by
      intro a ha b hb hab
      have hsub := finset_inf'_sub_ge_of_lower_bound htraj hS_ne (hT₀.trans ha) hab
        (fun s hs i₀ hi₀ hxi₀ => by
          have hs0 : 0 ≤ s := hT₀.trans (ha.trans hs.1)
          have hdeg := degree_pos (htraj.weight_mem_box s hs0) (htraj.diag_eq_one s hs0) i₀
          refine mul_nonneg (one_div_nonneg.mpr hdeg.le) (Finset.sum_nonneg fun j _ => ?_)
          by_cases hjS : j ∈ S
          · have hle : mS s ≤ x s j := Finset.inf'_le (fun u => x s u) hjS
            exact mul_nonneg (mul_nonneg (htraj.weight_mem_box s hs0 i₀ j).1
              (hbc.nonneg (htraj.opinion_diff_mem_Icc hs0 i₀ j))) (by linarith)
          · have hφ0 := (hP_iso S hS s (ha.trans hs.1) i₀ hi₀ j hjS).2
            rw [hφ0, mul_zero, zero_mul])
      linarith
    have hF_mono : Monotone (fun t : ℝ => mS (max t T₀)) := fun a b hab =>
      hmS_mono (le_max_right a T₀) (le_max_right b T₀) (max_le_max_right T₀ hab)
    have hF_bdd : BddAbove (Set.range fun t : ℝ => mS (max t T₀)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hS_ne (fun a => x (max t T₀) a)
      change mS (max t T₀) = x (max t T₀) i at hi
      dsimp only
      rw [hi]
      exact (htraj.opinion_mem_Icc (max t T₀) (hT₀.trans (le_max_right t T₀)) i).2
    set xS := ⨆ t : ℝ, mS (max t T₀)
    have hmS_lim : Tendsto mS atTop (𝓝 xS) :=
      (tendsto_atTop_ciSup hF_mono hF_bdd).congr'
        (by filter_upwards [eventually_ge_atTop T₀] with t ht; simp [max_eq_left ht])
    have hxS_mem : xS ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨ge_of_tendsto hmS_lim ?_, le_of_tendsto hmS_lim ?_⟩ <;>
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hS_ne (fun a => x t a)
        change mS t = x t i at hi
        rw [hi]
        first
        | exact (htraj.opinion_mem_Icc t ht i).1
        | exact (htraj.opinion_mem_Icc t ht i).2
    refine ⟨xS, hxS_mem, ?_⟩
    exact cluster_within_rChain_aux hmem hstd hbc hL hT₀
      (fun t ht i hi j hj => (hP_iso S hS t ht i hi j hj).2)
      (hP_chain S hS) S.card 0 S rfl Finset.Subset.rfl hS_ne (by simp) (by simpa using hmS_lim)
  choose xS hxS_mem hxS_conv using fun S (hS : S ∈ P) => hS_conv S hS
  have hi_ex : ∀ i : Fin N, ∃ S : Finset (Fin N), ∃ hS : S ∈ P, i ∈ S := fun i => by
    have hi_mem : i ∈ P.biUnion id := hP_cov ▸ Finset.mem_univ i
    obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.mp hi_mem
    exact ⟨S, hS, hiS⟩
  choose block hblock_mem hi_block using hi_ex
  have hm_ex : ∀ i : Fin N, ∃ m : ℕ,
      Tendsto (fun t => x t i) atTop (𝓝 (xS (block i) (hblock_mem i) + (m : ℝ) * R)) :=
    fun i => hxS_conv (block i) (hblock_mem i) i (hi_block i)
  choose idx_lvl hidx_lim using hm_ex
  let xStar : Fin N → ℝ := fun i => xS (block i) (hblock_mem i) + (idx_lvl i : ℝ) * R
  have hxStar_mem : ∀ i : Fin N, xStar i ∈ Set.Icc (-1 : ℝ) 1 := fun i => by
    refine ⟨ge_of_tendsto (hidx_lim i) ?_, le_of_tendsto (hidx_lim i) ?_⟩ <;>
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      first
      | exact (htraj.opinion_mem_Icc t ht i).1
      | exact (htraj.opinion_mem_Icc t ht i).2
  refine ⟨⟨xStar, hidx_lim⟩, fun i j => ?_⟩
  by_cases hblk : block i = block j
  · by_cases hlvl : idx_lvl i = idx_lvl j
    · left
      have hdiff_lim : Tendsto (fun t => x t j - x t i) atTop (𝓝 0) := by
        have hsub := (hidx_lim j).sub (hidx_lim i)
        have hzero : xS (block j) (hblock_mem j) + (idx_lvl j : ℝ) * R -
            (xS (block i) (hblock_mem i) + (idx_lvl i : ℝ) * R) = 0 := by
          simp only [hblk, hlvl, sub_self]
        rwa [hzero] at hsub
      refine ⟨hdiff_lim, ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (htraj.diag_eq_one t ht i).symm
      · simp only [hij, ite_false]
        have hφ_lim : Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 (φ 0)) := by
          refine (hbc.continuousOn.continuousWithinAt
            (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)).tendsto.comp ?_
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff_lim ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact htraj.opinion_diff_mem_Icc ht i j
        exact tendsto_memory_weight_of_tendsto_phi_limit hmem hstd hij hφ_lim
    · right
      have hxStar_diff : xStar j - xStar i = ((idx_lvl j : ℝ) - (idx_lvl i : ℝ)) * R := by
        simp only [xStar, hblk]; ring
      have habs_ge : R ≤ |xStar j - xStar i| := by
        rw [hxStar_diff, abs_mul, abs_of_pos hbc.radius_pos]
        rcases Nat.lt_trichotomy (idx_lvl i) (idx_lvl j) with hlt | heq | hgt
        · have h1 : (1 : ℝ) ≤ (idx_lvl j : ℝ) - (idx_lvl i : ℝ) := by
            have : idx_lvl i + 1 ≤ idx_lvl j := hlt
            have : (idx_lvl i : ℝ) + 1 ≤ (idx_lvl j : ℝ) := by exact_mod_cast this
            linarith
          have h2 : 1 ≤ |(idx_lvl j : ℝ) - (idx_lvl i : ℝ)| := h1.trans (le_abs_self _)
          calc R = 1 * R := (one_mul R).symm
            _ ≤ |(idx_lvl j : ℝ) - (idx_lvl i : ℝ)| * R :=
              mul_le_mul_of_nonneg_right h2 (le_of_lt hbc.radius_pos)
        · exact absurd heq hlvl
        · have h1 : (1 : ℝ) ≤ (idx_lvl i : ℝ) - (idx_lvl j : ℝ) := by
            have : idx_lvl j + 1 ≤ idx_lvl i := hgt
            have : (idx_lvl j : ℝ) + 1 ≤ (idx_lvl i : ℝ) := by exact_mod_cast this
            linarith
          have h2 : 1 ≤ |(idx_lvl j : ℝ) - (idx_lvl i : ℝ)| := by
            rw [abs_sub_comm]; exact h1.trans (le_abs_self _)
          calc R = 1 * R := (one_mul R).symm
            _ ≤ |(idx_lvl j : ℝ) - (idx_lvl i : ℝ)| * R :=
              mul_le_mul_of_nonneg_right h2 (le_of_lt hbc.radius_pos)
      have hdiff_mem : xStar j - xStar i ∈ Set.Icc (-2 : ℝ) 2 :=
        ⟨by linarith [(hxStar_mem j).1, (hxStar_mem i).2],
         by linarith [(hxStar_mem j).2, (hxStar_mem i).1]⟩
      have hφ_at_lim : φ (xStar j - xStar i) = 0 := hbc.zero_of_abs_ge _ hdiff_mem habs_ge
      have hφ_lim : Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 0) := by
        rw [← hφ_at_lim]
        refine (hbc.continuousOn.continuousWithinAt hdiff_mem).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hidx_lim j).sub (hidx_lim i)) ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact htraj.opinion_diff_mem_Icc ht i j
      have hij : i ≠ j := by
        intro heq; subst heq; exact hlvl rfl
      exact ⟨hφ_lim, tendsto_memory_weight_of_tendsto_phi_limit hmem hstd hij hφ_lim⟩
  · right
    have hdisj := hP_disj (hblock_mem i) (hblock_mem j) hblk
    have hj_not : j ∉ block i := Finset.disjoint_right.mp hdisj (hi_block j)
    have hij : i ≠ j := fun heq => hj_not (heq ▸ hi_block i)
    have hφ_lim : Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop T₀] with t ht
        exact (hP_iso (block i) (hblock_mem i) t ht i (hi_block i) j hj_not).2.symm)
    exact ⟨hφ_lim, tendsto_memory_weight_of_tendsto_phi_limit hmem hstd hij hφ_lim⟩

/-- Specialization of Proposition 4.1 (`main.tex:375-402`) under the normalization
$\phi(0) = 1$ (`main.tex:75`): every pair $(i, j)$ satisfies either $x_j(t) - x_i(t) \to 0$ with
$w_{ij}(t) \to 1$, or $\phi(x_j(t) - x_i(t)) \to 0$ with $w_{ij}(t) \to 0$. -/
theorem cluster_or_decouple_of_bc_memory_normalized {N : ℕ} {φ : ℝ → ℝ} {R : ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hmem : IsMemoryWeightDynamics N φ x w)
    (hstd : StandardAssumptions N φ (x 0) (w 0))
    (hbc : IsSmoothBoundedConfidence φ R)
    (hφ0 : φ 0 = 1) :
    (∃ xStar : Fin N → ℝ, ∀ i : Fin N, Tendsto (fun t => x t i) atTop (𝓝 (xStar i))) ∧
      ∀ i j : Fin N,
        (Tendsto (fun t => x t j - x t i) atTop (𝓝 0) ∧
          Tendsto (fun t => w t i j) atTop (𝓝 1)) ∨
        (Tendsto (fun t => φ (x t j - x t i)) atTop (𝓝 0) ∧
          Tendsto (fun t => w t i j) atTop (𝓝 0)) := by
  simpa [hφ0] using cluster_or_decouple_of_bc_memory hmem hstd hbc

end

end Papers.arxiv_2602_03738
