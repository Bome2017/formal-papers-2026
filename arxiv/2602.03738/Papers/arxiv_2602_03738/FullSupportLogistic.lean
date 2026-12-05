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


public import Papers.arxiv_2602_03738.OrderOscillation

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.MeasureTheory.Integral.ImproperOlivier

/-!
# Cluster Separation for Full-Support Interactions Under Symmetric Weight Dynamics

Formalizes Theorem 3.1 (`Thm: Exp, logistic weight dynamics`, `main.tex:255-302`) of Nugent,
Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`).

Under full-support interactions $\phi > c > 0$ (`Assumption: phi > c`), `Assumption group:
weight dynamics`, and symmetric edge weights $w_{ij}(t) = w_{ji}(t)$ for all $t \ge 0$, every
trajectory converges to finitely many opinion clusters with all inter-cluster edge weights
vanishing:
1. every opinion $x_i(t)$ converges to a limit $x_i^* \in [-1, 1]$ as $t \to \infty$;
2. for every pair $i, j$, either $x_j(t) - x_i(t) \to 0$ or $w_{ij}(t) \to 0$.

The weight-symmetry hypothesis `hw_symm` repairs the missing symmetry assumption in Theorem 3.1
of `arXiv:2602.03738v1` (see `ErrataCounterexamples.lean` and `README.md#formalization-notes`),
while requiring no
extra global integrability assumptions on edge weights thanks to the discrete Harnack adjoint
balance argument (`DiscreteHarnack.lean`).

## Main declarations

- `cluster_separation_of_fullSupport`: Theorem 3.1 (`Thm: Exp, logistic weight dynamics`,
  `main.tex:255-302`).

## Source correspondence

- `main.tex`: Theorem 3.1 (lines 255–302) and cluster-limit
  remark (line 304).
-/

open Filter MeasureTheory Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2602_03738

section

private lemma exists_orderStat_partition {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hwd : WeightDynamicsAssumptions N fPlus fMinus)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i)
    (S : Finset (Fin N)) (hS : S.Nonempty)
    (hSc_int : ∀ i ∈ S, ∀ j ∈ Sᶜ, IntegrableOn (fun t ↦ w t i j) (Set.Ici 0) volume) :
    ∃ S₁ : Finset (Fin N), S₁ ⊆ S ∧ S₁.Nonempty ∧
      (∃ xStar ∈ Set.Icc (-1 : ℝ) 1, ∀ i ∈ S₁, Tendsto (fun t ↦ x t i) atTop (𝓝 xStar)) ∧
      (∀ i ∈ S₁, ∀ j ∈ S \ S₁,
        Tendsto (fun t ↦ w t i j) atTop (𝓝 0) ∧
        IntegrableOn (fun t ↦ w t i j) (Set.Ici 0) volume) := by
  classical
  have hφ_nn : ∀ r ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ φ r := fun r hr ↦ (hstd.phi_range r hr).1
  obtain ⟨xStar, hxStar_mem, hmS⟩ := subset_min_convergence hstd htraj hφ_nn S hS hSc_int
  let P : Fin (Fintype.card S) → Prop :=
    fun k ↦ Tendsto (fun t ↦ Fintype.orderStatistic k (fun u : S ↦ x t u.1)) atTop (𝓝 xStar)
  by_cases hall : ∀ k : Fin (Fintype.card S), P k
  · refine ⟨S, Finset.Subset.rfl, hS, ⟨xStar, hxStar_mem, fun i hi ↦ ?_⟩, fun i _ j hj ↦ ?_⟩
    · have h0 : Tendsto (fun t ↦ S.inf' hS (x t)) atTop (𝓝 xStar) := hmS
      have hlast : Tendsto (fun t ↦ S.sup' hS (x t)) atTop (𝓝 xStar) := by
        have heq : (fun t ↦ S.sup' hS (x t)) =
            fun t ↦ Fintype.orderStatistic
              ⟨Fintype.card S - 1, Nat.pred_lt (by rw [Fintype.card_coe]; exact hS.card_pos.ne')⟩
              (fun u : S ↦ x t u.1) := by
          ext t; exact (orderStatistic_last_eq_sup' hS (x t)).symm
        rw [heq]
        exact hall ⟨Fintype.card S - 1,
          Nat.pred_lt (by rw [Fintype.card_coe]; exact hS.card_pos.ne')⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 hlast
        (fun t ↦ Finset.inf'_le (x t) hi) (fun t ↦ Finset.le_sup' (x t) hi)
    · simp at hj
  · push Not at hall
    let Kbad : Finset (Fin (Fintype.card S)) := Finset.univ.filter (fun k ↦ ¬ P k)
    have hKbad_ne : Kbad.Nonempty := by
      obtain ⟨k₀, hk₀⟩ := hall
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
    let k : Fin (Fintype.card S) := Kbad.min' hKbad_ne
    have hk_notP : ¬ P k := (Finset.mem_filter.mp (Kbad.min'_mem hKbad_ne)).2
    have hk_prev : ∀ r : Fin (Fintype.card S), r < k → P r := fun r hr ↦ by
      by_contra hnr
      have hr_mem : r ∈ Kbad := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnr⟩
      have hle : k ≤ r := Kbad.min'_le r hr_mem
      exact not_lt_of_ge hle hr
    have hk_pos : 0 < k.1 := by
      by_contra hk0
      have h0 : k.1 = 0 := by omega
      have hP0 : P k := by
        have hk_eq : k = ⟨0, by rw [Fintype.card_coe]; exact hS.card_pos⟩ := Fin.ext h0
        dsimp [P]
        have heq : (fun t ↦ Fintype.orderStatistic k (fun u : S ↦ x t u.1)) =
            fun t ↦ S.inf' hS (x t) := by
          ext t; rw [hk_eq, orderStatistic_zero_eq_inf']
        rwa [heq]
      exact hk_notP hP0
    have hnot_down : ¬ (∀ ε > 0, ∀ T : ℝ,
        ∃ t ≥ T, Fintype.orderStatistic k (fun u : S ↦ x t u.1) < xStar + ε) :=
      fun hdown ↦ hk_notP (orderStat_no_oscillation hstd htraj hc hφ hw_symm S hS hSc_int hmS
        k hk_prev hdown)
    push Not at hnot_down
    obtain ⟨ε, hε, T₁, hT₁⟩ := hnot_down
    let k_prev : Fin (Fintype.card S) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
    have hprev_tendsto : P k_prev := hk_prev k_prev (Nat.sub_lt hk_pos one_pos)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hprev_tendsto (ε / 4) (by positivity)
    let T₀ : ℝ := max (max T₁ T₂) 0
    have hT₀0 : 0 ≤ T₀ := le_max_right _ _
    let S₁ : Finset (Fin N) := S.filter (fun i ↦ x T₀ i < xStar + ε / 4)
    have hlo_all : ∀ t ≥ T₀,
        Fintype.orderStatistic k_prev (fun u : S ↦ x t u.1) < xStar + ε / 4 := fun t ht ↦ by
      have h := hT₂ t ((le_max_right T₁ T₂).trans ((le_max_left _ 0).trans ht))
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hhi_all : ∀ t ≥ T₀, xStar + ε ≤ Fintype.orderStatistic k (fun u : S ↦ x t u.1) :=
      fun t ht ↦ hT₁ t ((le_max_left T₁ T₂).trans ((le_max_left _ 0).trans ht))
    have hc_gap : xStar + ε / 4 < xStar + ε := by linarith
    have hstab_all : ∀ T ≥ T₀,
        S₁.card = k.1 ∧ (∀ t ∈ Set.Icc T₀ T, ∀ i ∈ S₁, x t i < xStar + ε / 4) ∧
          (∀ t ∈ Set.Icc T₀ T, ∀ j ∈ S \ S₁, xStar + ε ≤ x t j) := fun T hT ↦
      gap_stability_interval htraj k hk_pos hc_gap hT₀0 hT
        (fun t ht ↦ hlo_all t ht.1) (fun t ht ↦ hhi_all t ht.1)
    have hS₁_card : S₁.card = k.1 := (hstab_all T₀ le_rfl).1
    have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (hS₁_card ▸ hk_pos)
    have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ S
    have hgap_all : ∀ t ≥ T₀, (∀ i ∈ S₁, x t i < xStar + ε / 4) ∧
        (∀ j ∈ S \ S₁, xStar + ε ≤ x t j) := fun t ht ↦
      ⟨fun i hi ↦ (hstab_all t ht).2.1 t ⟨ht, le_rfl⟩ i hi,
        fun j hj ↦ (hstab_all t ht).2.2 t ⟨ht, le_rfl⟩ j hj⟩
    have hS₁_conv : ∀ i ∈ S₁, Tendsto (fun t ↦ x t i) atTop (𝓝 xStar) := by
      intro i hi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmS hprev_tendsto ?_ ?_
      · filter_upwards with t
        exact Finset.inf'_le (x t) (hS₁_sub hi)
      · filter_upwards [eventually_ge_atTop T₀] with t ht
        obtain ⟨A, hAS, hAcard, hAle⟩ := exists_subset_card_le_orderStatistic S (x t) k_prev
        have hAS₁ : A ⊆ S₁ := fun u hu ↦ by
          by_contra hu_not
          have hu_sdiff : u ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨hAS hu, hu_not⟩
          have h1 := hAle u hu
          have h2 := hlo_all t ht
          have h3 := (hgap_all t ht).2 u hu_sdiff
          linarith
        have hk_prev_val : k_prev.1 = k.1 - 1 := rfl
        have hA_eq : A = S₁ := Finset.eq_of_subset_of_card_le hAS₁ (by omega)
        rw [← hA_eq] at hi
        exact hAle i hi
    let R : ℝ → ℝ := fun t ↦ 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, w t i j
    have hR_int : IntegrableOn R (Set.Ici 0) volume :=
      (integrableOn_sum_Ici S _ fun i hi ↦
        integrableOn_sum_Ici Sᶜ _ fun j hj ↦ hSc_int i hi j hj).const_mul 2
    have hR_nonneg : ∀ t ≥ 0, 0 ≤ R t := fun t ht ↦ by
      dsimp [R]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ (htraj.weight_mem_box t ht i j).1)
    let gap : ℝ := 3 * ε / 4
    have hgap_pos : 0 < gap := by positivity
    let αN : ℝ := 1 / ((N : ℝ) * ((N : ℝ) + 1) ^ N)
    have hN_pos : (0 : ℝ) < N := by
      obtain ⟨i₀, _⟩ := hS₁_ne
      exact Nat.cast_pos.mpr (Fin.pos i₀)
    have hαN_pos : 0 < αN := by positivity
    let coef : ℝ := αN * c * gap / (N : ℝ)
    have hcoef_pos : 0 < coef := by positivity
    let C₀ : ℝ := (2 + ∫ s in Set.Ici (0 : ℝ), R s) / coef
    have hcross_all : ∀ T ≥ T₀, ∫ t in T₀..T, ∑ u ∈ S₁, ∑ v ∈ S \ S₁, w t u v ≤ C₀ := by
      intro T hT
      have hcr := adjoint_cross_weight_integral_le hstd htraj hc hφ hw_symm hS₁_ne hS₁_sub
        hT₀0 hT (gap := gap) (M_lo := -1) (M_hi := 1) hgap_pos
        (fun t ht u hu v hv ↦ by
          have htT₀ : T₀ ≤ t := ht.1
          have h1 := (hgap_all t htT₀).1 u hu
          have h2 := (hgap_all t htT₀).2 v hv
          dsimp [gap]; linarith)
        (fun u _ ↦ (htraj.opinion_mem_Icc T₀ hT₀0 u).1)
        (fun u _ ↦ (htraj.opinion_mem_Icc T (hT₀0.trans hT) u).2)
      have hintR_le : ∫ t in T₀..T, R t ≤ ∫ t in Set.Ici (0 : ℝ), R t := by
        rw [intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set hR_int
          (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ hR_nonneg s hs)
          (Eventually.of_forall fun s hs ↦ hT₀0.trans hs.1.le)
      have hcr' : coef * ∫ t in T₀..T, ∑ u ∈ S₁, ∑ v ∈ S \ S₁, w t u v ≤
          2 + ∫ s in Set.Ici (0 : ℝ), R s := by
        dsimp [coef, αN, R] at hcr ⊢
        linarith
      rw [le_div_iff₀' hcoef_pos]
      linarith
    obtain ⟨Mw, hw_lip⟩ := exists_lipschitzOnWith_weight hstd hwd htraj
    refine ⟨S₁, hS₁_sub, hS₁_ne, ⟨xStar, hxStar_mem, hS₁_conv⟩, fun i hi j hj ↦ ?_⟩
    have hw_cont : ContinuousOn (fun t ↦ w t i j) (Set.Ici 0) := htraj.continuousOn_weight i j
    have hw_int_T₀ : IntegrableOn (fun t ↦ w t i j) (Set.Ici T₀) volume := by
      have hint_pair_le : ∀ T ≥ T₀, ∫ t in T₀..T, w t i j ≤ C₀ := by
        intro T hT
        have hpt : ∀ t ∈ Set.Icc T₀ T, w t i j ≤ ∑ u ∈ S₁, ∑ v ∈ S \ S₁, w t u v := fun t ht ↦ by
          have ht0 : 0 ≤ t := hT₀0.trans ht.1
          have h1 : w t i j ≤ ∑ v ∈ S \ S₁, w t i v :=
            Finset.single_le_sum (f := fun v ↦ w t i v)
              (fun v _ ↦ (htraj.weight_mem_box t ht0 i v).1) hj
          have h2 : ∑ v ∈ S \ S₁, w t i v ≤ ∑ u ∈ S₁, ∑ v ∈ S \ S₁, w t u v :=
            Finset.single_le_sum (f := fun u ↦ ∑ v ∈ S \ S₁, w t u v)
              (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ (htraj.weight_mem_box t ht0 u v).1) hi
          exact h1.trans h2
        have hcont1 : ContinuousOn (fun t ↦ w t i j) (Set.Icc T₀ T) :=
          hw_cont.mono fun s hs ↦ hT₀0.trans hs.1
        have hcont2 : ContinuousOn (fun t ↦ ∑ u ∈ S₁, ∑ v ∈ S \ S₁, w t u v) (Set.Icc T₀ T) :=
          continuousOn_sum S₁ _ _ fun u _ ↦ continuousOn_sum (S \ S₁) _ _ fun v _ ↦
            (htraj.continuousOn_weight u v).mono fun s hs ↦ hT₀0.trans hs.1
        exact (intervalIntegral.integral_mono_on hT (hcont1.intervalIntegrable_of_Icc hT)
          (hcont2.intervalIntegrable_of_Icc hT) hpt).trans (hcross_all T hT)
      let Fw : ℝ → ℝ := fun T ↦ ∫ t in T₀..(max T T₀), w t i j
      have hFw_mono : Monotone Fw := fun s t hst ↦ by
        dsimp [Fw]
        have hs : T₀ ≤ max s T₀ := le_max_right _ _
        have hst' : max s T₀ ≤ max t T₀ := max_le_max_right _ hst
        have hcont_s : IntervalIntegrable (fun r ↦ w r i j) volume T₀ (max s T₀) :=
          (hw_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr hT₀0))).intervalIntegrable_of_Icc hs
        have hcont_st : IntervalIntegrable (fun r ↦ w r i j) volume (max s T₀) (max t T₀) :=
          (hw_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr (hT₀0.trans hs)))).intervalIntegrable_of_Icc hst'
        rw [← intervalIntegral.integral_add_adjacent_intervals hcont_s hcont_st]
        have hnn : 0 ≤ ∫ r in (max s T₀)..(max t T₀), w r i j :=
          intervalIntegral.integral_nonneg hst' fun r hr ↦
            (htraj.weight_mem_box r ((hT₀0.trans hs).trans hr.1) i j).1
        linarith
      have hFw_bdd : BddAbove (Set.range Fw) := by
        refine ⟨C₀, ?_⟩
        rintro _ ⟨T, rfl⟩
        exact hint_pair_le (max T T₀) (le_max_right _ _)
      have hFw_lim : Tendsto (fun T ↦ ∫ t in T₀..T, w t i j) atTop
          (𝓝 (⨆ T : ℝ, Fw T)) :=
        (tendsto_atTop_ciSup hFw_mono hFw_bdd).congr'
          (by filter_upwards [eventually_ge_atTop T₀] with T hT; simp [Fw, max_eq_left hT])
      exact integrableOn_Ici_of_nonneg_of_tendsto_intervalIntegral
        (fun T hT ↦ (hw_cont.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr hT₀0))).intervalIntegrable_of_Icc hT)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
          (htraj.weight_mem_box s (hT₀0.trans hs.le) i j).1)
        hFw_lim
    have hw_int : IntegrableOn (fun t ↦ w t i j) (Set.Ici 0) volume := by
      have h0T₀ : IntegrableOn (fun t ↦ w t i j) (Set.Icc 0 T₀) volume :=
        (hw_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
      have hunion : Set.Ici (0 : ℝ) ⊆ Set.Icc 0 T₀ ∪ Set.Ici T₀ := fun t ht ↦ by
        rcases le_total t T₀ with hle | hge
        · exact Or.inl ⟨ht, hle⟩
        · exact Or.inr hge
      exact (h0T₀.union hw_int_T₀).mono_set hunion
    have hw_unif : UniformContinuousOn (fun t ↦ w t i j) (Set.Ici 0) :=
      (hw_lip i j).uniformContinuousOn
    exact ⟨ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hw_int hw_unif, hw_int⟩

private lemma cluster_separation_on_subset {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hwd : WeightDynamicsAssumptions N fPlus fMinus)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i) :
    ∀ n : ℕ, ∀ S : Finset (Fin N), S.card = n → S.Nonempty →
      (∀ i ∈ S, ∀ j ∈ Sᶜ,
        Tendsto (fun t ↦ w t i j) atTop (𝓝 0) ∧
        IntegrableOn (fun t ↦ w t i j) (Set.Ici 0) volume) →
      (∀ i ∈ S, ∃ xStar ∈ Set.Icc (-1 : ℝ) 1, Tendsto (fun t ↦ x t i) atTop (𝓝 xStar)) ∧
      (∀ i ∈ S, ∀ j ∈ S,
        Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) ∨
          Tendsto (fun t ↦ w t i j) atTop (𝓝 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS hSc
    obtain ⟨S₁, hS₁S, hS₁ne, ⟨xStar, hxStar_mem, hS₁_conv⟩, hS₁_cut⟩ :=
      exists_orderStat_partition hstd hwd htraj hc hφ hw_symm S hS
        (fun i hi j hj ↦ (hSc i hi j hj).2)
    let S₂ := S \ S₁
    by_cases hS₂_empty : S₂ = ∅
    · have hS_eq : S = S₁ := by
        rw [Finset.sdiff_eq_empty_iff_subset] at hS₂_empty
        exact Finset.Subset.antisymm hS₂_empty hS₁S
      subst hS_eq
      refine ⟨fun i hi ↦ ⟨xStar, hxStar_mem, hS₁_conv i hi⟩, fun i hi j hj ↦ ?_⟩
      left
      simpa using (hS₁_conv j hj).sub (hS₁_conv i hi)
    · have hS₂_ne : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₂_empty
      have hS₂_lt : S₂.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hS₁S hS₁ne)
      have hS₂_cut : ∀ i ∈ S₂, ∀ j ∈ S₂ᶜ,
          Tendsto (fun t ↦ w t i j) atTop (𝓝 0) ∧
          IntegrableOn (fun t ↦ w t i j) (Set.Ici 0) volume := by
        intro i hi j hj
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hj_notS₂ : j ∉ S₂ := Finset.mem_compl.mp hj
        by_cases hjS : j ∈ S
        · have hjS₁ : j ∈ S₁ := by
            by_contra hj_notS₁
            exact hj_notS₂ (Finset.mem_sdiff.mpr ⟨hjS, hj_notS₁⟩)
          obtain ⟨htend, hint⟩ := hS₁_cut j hjS₁ i hi
          have heq : (fun t ↦ w t i j) =ᶠ[atTop] (fun t ↦ w t j i) := by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            exact hw_symm t ht i j
          have heq_ae : (fun t ↦ w t i j) =ᵐ[volume.restrict (Set.Ici 0)] (fun t ↦ w t j i) :=
            ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ hw_symm t ht i j
          exact ⟨htend.congr' heq.symm, hint.congr_fun_ae heq_ae.symm⟩
        · exact hSc i hiS j (Finset.mem_compl.mpr hjS)
      obtain ⟨ih_conv, ih_sep⟩ := ih S₂.card hS₂_lt S₂ rfl hS₂_ne hS₂_cut
      refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · by_cases hiS₁ : i ∈ S₁
        · exact ⟨xStar, hxStar_mem, hS₁_conv i hiS₁⟩
        · exact ih_conv i (Finset.mem_sdiff.mpr ⟨hi, hiS₁⟩)
      · by_cases hiS₁ : i ∈ S₁ <;> by_cases hjS₁ : j ∈ S₁
        · left; simpa using (hS₁_conv j hjS₁).sub (hS₁_conv i hiS₁)
        · right; exact (hS₁_cut i hiS₁ j (Finset.mem_sdiff.mpr ⟨hj, hjS₁⟩)).1
        · right
          have hiS₂ : i ∈ S₂ := Finset.mem_sdiff.mpr ⟨hi, hiS₁⟩
          obtain ⟨htend, _⟩ := hS₁_cut j hjS₁ i hiS₂
          have heq : (fun t ↦ w t i j) =ᶠ[atTop] (fun t ↦ w t j i) := by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            exact hw_symm t ht i j
          exact htend.congr' heq.symm
        · exact ih_sep i (Finset.mem_sdiff.mpr ⟨hi, hiS₁⟩) j (Finset.mem_sdiff.mpr ⟨hj, hjS₁⟩)

/-- **Theorem 3.1** (`Thm: Exp, logistic weight dynamics`, `main.tex:255-302`): under full-support
interactions $\phi > c > 0$, `Assumption group: weight dynamics`, and symmetric edge weights
$w_{ij}(t) = w_{ji}(t)$ for all $t \ge 0$, every opinion $x_i(t)$ converges to a limit
$x_i^* \in [-1, 1]$ and for every pair $i, j$, either $x_j(t) - x_i(t) \to 0$ or
$w_{ij}(t) \to 0$. -/
public theorem cluster_separation_of_fullSupport {N : ℕ} {φ : ℝ → ℝ} {c : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hwd : WeightDynamicsAssumptions N fPlus fMinus)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hc : 0 < c) (hφ : ∀ r ∈ Set.Icc (-2 : ℝ) 2, c < φ r)
    (hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i) :
    (∃ xStar : Fin N → ℝ, (∀ i : Fin N, xStar i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ i : Fin N, Tendsto (fun t ↦ x t i) atTop (𝓝 (xStar i))) ∧
      ∀ i j : Fin N,
        Tendsto (fun t ↦ x t j - x t i) atTop (𝓝 0) ∨
          Tendsto (fun t ↦ w t i j) atTop (𝓝 0) := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
  · have : NeZero N := ⟨hN⟩
    have hres := cluster_separation_on_subset hstd hwd htraj hc hφ hw_symm
      (Finset.univ : Finset (Fin N)).card Finset.univ rfl Finset.univ_nonempty
      (fun i _ j hj ↦ by simp at hj)
    choose xStar hxStar_mem hxStar_lim using fun i ↦ hres.1 i (Finset.mem_univ i)
    refine ⟨⟨xStar, hxStar_mem, hxStar_lim⟩, fun i j ↦ ?_⟩
    exact hres.2 i (Finset.mem_univ i) j (Finset.mem_univ j)

end

end Papers.arxiv_2602_03738
