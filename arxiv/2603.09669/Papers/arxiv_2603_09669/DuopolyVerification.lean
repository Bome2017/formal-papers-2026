module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Baggiani, Martin Herdegen, Leandro
   Sanchez-Betancourt, "Competition between DEXs through Dynamic Fees", arXiv:2603.09669 (v1),
   https://arxiv.org/abs/2603.09669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.JumpControl
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2603_09669.Defs
public import Papers.arxiv_2603_09669.DuopolyHJB

import Mathlib.Analysis.MeanInequalities

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: Continuous-Time Verification

Continuous-time controlled jump-process HJB verification theorems for both players `A` and `B`,
and specialization to the explicit Cole--Hopf solution `duopolyApproxValueA` / `duopolyApproxValueB`
from Baggiani, Herdegen, and Sanchez-Betancourt (`arXiv:2603.09669v1`).

## Main declarations

- `duopoly_continuousTime_hjb_verification`, `duopoly_continuousTime_hjb_verificationB`
- `duopoly_approxValue_hjb_verificationA`, `duopoly_approxValue_hjb_verificationB`

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`): Section 2
  (lines 265--484).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2603_09669

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok

/-! ### Continuous-Time Controlled Jump HJB Verification -/

section Verification

private lemma exists_bound_Icc_node {S : Type*} [Finite S] (f : ℝ → S → ℝ) {t T : ℝ}
    (htT : t ≤ T) (hf : ∀ y : S, ContinuousOn (fun u ↦ f u y) (Set.Icc t T)) :
    ∃ C : ℝ, ∀ u ∈ Set.Icc t T, ∀ y : S, |f u y| ≤ C := by
  classical
  let : Fintype S := Fintype.ofFinite S
  choose Cy hCy using fun y ↦ isCompact_Icc.exists_isMaxOn ⟨t, left_mem_Icc.mpr htT⟩ (hf y).abs
  exact ⟨∑ y : S, max (|f (Cy y) y|) 0, fun u hu y ↦ ((hCy y).2 hu).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun z _ ↦ le_max_right (|f (Cy z) z|) 0) (Finset.mem_univ y)))⟩

private lemma leftLimit_continuousWithinAt {Ω S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {Y YLeft : ℝ → Ω → S} {T : ℝ}
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω) :
    ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s' ↦ YLeft s' ω) (Set.Iic u) u := by
  intro ω u hu; rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hY_left ω u hu
  filter_upwards [Ioi_mem_nhds (sub_lt_self u (lt_min hδ₁_pos hu.1))] with s' hs_gt hs_le
  rcases eq_or_lt_of_le hs_le with rfl | hs_lt; · rfl
  obtain ⟨δs, hδs_pos, hδs⟩ :=
    hY_left ω s' ⟨by linarith [min_le_right δ₁ u, hs_gt.out], hs_lt.le.trans hu.2⟩
  let v : ℝ := (max (u - δ₁) (s' - δs) + s') / 2
  have hm_lt : max (u - δ₁) (s' - δs) < s' :=
    max_lt (by linarith [min_le_left δ₁ u, hs_gt.out]) (sub_lt_self s' hδs_pos)
  have hv_gt : max (u - δ₁) (s' - δs) < v := by dsimp only [v]; linarith
  have hv_lt : v < s' := by dsimp only [v]; linarith
  exact (hδs v ((le_max_right _ _).trans_lt hv_gt) hv_lt).symm.trans
    (hδ₁ v ((le_max_left _ _).trans_lt hv_gt) (hv_lt.trans hs_lt))

private lemma adapted_bdd_lc_of_cont {Ω S : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    [MeasurableSpace S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] [Finite S]
    {t T : ℝ} (htT : t ≤ T) {YLeft : ℝ → Ω → S} {f₁ f₂ : ℝ → Ω → ℝ}
    (hY : Adapted ℱ YLeft)
    (hY_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s' ↦ YLeft s' ω) (Set.Iic u) u)
    (hf₁ : Adapted ℱ f₁) (hf₂ : Adapted ℱ f₂)
    (hb₁ : ∃ C : ℝ, ∀ u ω, |f₁ u ω| ≤ C) (hb₂ : ∃ C : ℝ, ∀ u ω, |f₂ u ω| ≤ C)
    (hlc₁ : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s' ↦ f₁ s' ω) (Set.Iic u) u)
    (hlc₂ : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s' ↦ f₂ s' ω) (Set.Iic u) u)
    (F : ℝ × ℝ × ℝ → S → ℝ) (hF : ∀ i : S, Continuous (fun p ↦ F p i)) :
    let H : ℝ → Ω → ℝ := fun u ω ↦ F (min T (max t u), f₁ u ω, f₂ u ω) (YLeft u ω)
    Adapted ℱ H ∧ (∃ C : ℝ, ∀ u ω, |H u ω| ≤ C) ∧
      (∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s' ↦ H s' ω) (Set.Iic u) u) := by
  classical
  let : Fintype S := Fintype.ofFinite S; intro H
  obtain ⟨C₁, hC₁⟩ := hb₁; obtain ⟨C₂, hC₂⟩ := hb₂; let C : ℝ := max (max C₁ C₂) 0
  have hC_nn : 0 ≤ C := le_max_right _ 0
  choose pmax hpmax using fun i : S ↦
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
      ⟨(t, 0, 0), left_mem_Icc.mpr htT, ⟨neg_nonpos.mpr hC_nn, hC_nn⟩,
        ⟨neg_nonpos.mpr hC_nn, hC_nn⟩⟩ (hF i).abs.continuousOn
  refine ⟨fun u ↦ ?_, ⟨∑ i : S, max |F (pmax i) i| 0, fun u ω ↦ ?_⟩, fun ω u hu ↦ ?_⟩
  · let : MeasurableSpace Ω := ℱ u
    exact (continuous_prod_of_discrete_right.mpr hF :
        Continuous (fun q : (ℝ × ℝ × ℝ) × S ↦ F q.1 q.2)).measurable.comp
      ((measurable_const.prodMk ((hf₁ u).prodMk (hf₂ u))).prodMk (hY u))
  · exact ((hpmax (YLeft u ω)).2 ⟨⟨le_min htT (le_max_left t u), min_le_left _ _⟩,
      abs_le.mp ((hC₁ u ω).trans ((le_max_left _ _).trans (le_max_left _ 0))),
      abs_le.mp ((hC₂ u ω).trans ((le_max_right _ _).trans (le_max_left _ 0)))⟩).trans
      ((le_max_left _ 0).trans (Finset.single_le_sum
        (fun j _ ↦ le_max_right |F (pmax j) j| 0) (Finset.mem_univ _)))
  · have hev : ∀ᶠ s' in 𝓝[≤] u, YLeft s' ω = YLeft u ω := by
      simpa [ContinuousWithinAt, nhds_discrete] using hY_lc ω u hu
    exact ((hF (YLeft u ω)).continuousAt.comp_continuousWithinAt
      ((continuous_const.min (continuous_const.max continuous_id)).continuousWithinAt.prodMk
        ((hlc₁ ω u hu).prodMk (hlc₂ ω u hu)))).congr_of_eventuallyEq
      (hev.mono fun s' hs' ↦ by dsimp only [H, Function.comp_apply, id_eq]; rw [hs']) rfl

private lemma pool_continuousTime_hjb_verification (P Q : DexPool) [IsCompetitivePool P]
    {s : ℝ} {q : Q.NodeIdx} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (V dV_dt : ℝ → P.NodeIdx → ℝ)
    (hV_deriv : ∀ i : P.NodeIdx, ∀ u ∈ Set.Icc t T, HasDerivAt (fun u' ↦ V u' i) (dV_dt u i) u)
    (hdV_cont : ∀ i : P.NodeIdx, ContinuousOn (fun u ↦ dV_dt u i) (Set.Icc t T))
    (hV_term : ∀ i : P.NodeIdx, V T i = 0)
    (hV_hjb : ∀ u ∈ Set.Icc t T, ∀ i : P.NodeIdx, dV_dt u i +
      (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity P Q s 0 m i q *
        (V u (P.buyNextIdx i) - V u i + m * P.buyRateAt i * P.buyDeltaAt i) else 0) +
      (if i.val < 2 * P.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity P Q s 0 p i q *
        (V u (P.sellNextIdx i) - V u i + p * P.sellRateAt i * P.sellDeltaAt i) else 0) = 0)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → P.NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : IsAdaptedStoppingSeq ℱ τBuy) (hτSell_adap : IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t T → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : IsStochasticIntensity ℱ μ (seqCountingProcess τBuy)
      (fun u ω ↦ controlledBuyIntensity P Q s 0 (feeBuy u ω) (YLeft u ω) q))
    (hrSell : IsStochasticIntensity ℱ μ (seqCountingProcess τSell)
      (fun u ω ↦ controlledSellIntensity P Q s 0 (feeSell u ω) (YLeft u ω) q))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t T →
      Y (τBuy n ω) ω = P.buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t T →
      Y (τSell n ω) ω = P.sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (∫ ω, cumFeeRevenue P τBuy τSell YLeft feeBuy feeSell t T ω ∂μ ≤ ∫ ω, V t (Y t ω) ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t T,
      feeBuy u ω = optBuyFee P (YLeft u ω) (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω)) ∧
      feeSell u ω = optSellFee P (YLeft u ω)
        (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω))) →
      ∫ ω, cumFeeRevenue P τBuy τSell YLeft feeBuy feeSell t T ω ∂μ = ∫ ω, V t (Y t ω) ∂μ) := by
  classical
  have hyLeft_lc := leftLimit_continuousWithinAt hY_left
  let gBuy : P.NodeIdx → ℝ := fun i ↦ P.buyRateAt i * P.buyDeltaAt i
  let gSell : P.NodeIdx → ℝ := fun i ↦ P.sellRateAt i * P.sellDeltaAt i
  let τ : Unit ⊕ Unit → ℕ → Ω → ℝ := Sum.elim (fun _ ↦ τBuy) (fun _ ↦ τSell)
  let r : Unit ⊕ Unit → ℝ → Ω → ℝ := Sum.elim
    (fun _ u ω ↦ controlledBuyIntensity P Q s 0 (feeBuy u ω) (YLeft u ω) q)
    (fun _ u ω ↦ controlledSellIntensity P Q s 0 (feeSell u ω) (YLeft u ω) q)
  let reward : Unit ⊕ Unit → ℝ → Ω → ℝ := Sum.elim
    (fun _ u ω ↦ feeBuy u ω * gBuy (YLeft u ω)) (fun _ u ω ↦ feeSell u ω * gSell (YLeft u ω))
  let jumpState : Unit ⊕ Unit → P.NodeIdx → P.NodeIdx :=
    Sum.elim (fun _ ↦ P.buyNextIdx) (fun _ ↦ P.sellNextIdx)
  have hτ_adap : ∀ e, IsAdaptedStoppingSeq ℱ (τ e) := by rintro (u | u) <;> assumption
  have hτ_ord : ∀ e ω, IsOrderlyJumpSeq (fun n ↦ τ e n ω) := by rintro (u | u) <;> assumption
  have hτ_disj' : ∀ ω, Pairwise (fun e₁ e₂ : Unit ⊕ Unit ↦
      ∀ n₁ n₂, τ e₁ n₁ ω ∈ Set.Ioc t T → τ e₁ n₁ ω ≠ τ e₂ n₂ ω) := by
    rintro ω (u₁ | u₁) (u₂ | u₂) hne n₁ n₂ hmem
    · exact absurd (congrArg Sum.inl (Subsingleton.elim u₁ u₂)) hne
    · exact hτ_disj ω n₁ n₂ hmem
    · intro heq; exact hτ_disj ω n₂ n₁
        (show τBuy n₂ ω ∈ Set.Ioc t T by dsimp [τ] at heq; rwa [← heq])
        (by dsimp [τ] at heq; exact heq.symm)
    · exact absurd (congrArg Sum.inr (Subsingleton.elim u₁ u₂)) hne
  have hr_all : ∀ e, IsStochasticIntensity ℱ μ (seqCountingProcess (τ e)) (r e) := by
    rintro (u | u) <;> assumption
  have hY_const' : ∀ ω a b, t ≤ a → a ≤ b → b ≤ T →
      (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω :=
    fun ω a b ha hab hb hno ↦ hY_const ω a b (ht.trans ha) hab hb
      (fun n ↦ hno (Sum.inl ()) n) (fun n ↦ hno (Sum.inr ()) n)
  have hY_left' : ∀ ω, ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω :=
    fun ω b hb ↦ hY_left ω b ⟨ht.trans_lt hb.1, hb.2⟩
  have hY_jump' : ∀ ω e n, τ e n ω ∈ Set.Ioc t T →
      Y (τ e n ω) ω = jumpState e (YLeft (τ e n ω) ω) := by
    rintro ω (u | u) n hmem; exacts [hY_jumpBuy ω n hmem, hY_jumpSell ω n hmem]
  have hrew_adap : ∀ e, Adapted ℱ (reward e) := by
    rintro (u | u); exacts [adapted_fee_mul_node P hYLeft_adap hfeeBuy_adap gBuy,
      adapted_fee_mul_node P hYLeft_adap hfeeSell_adap gSell]
  obtain ⟨CB, hCB⟩ := bdd_fee_mul_node P YLeft hfeeBuy_bdd gBuy
  obtain ⟨CS, hCS⟩ := bdd_fee_mul_node P YLeft hfeeSell_bdd gSell
  have hrew_bdd : ∃ C : ℝ, ∀ e u ω, |reward e u ω| ≤ C := ⟨max CB CS, fun e u ω ↦ by
    rcases e with _ | _; exacts [(hCB u ω).trans (le_max_left _ _),
      (hCS u ω).trans (le_max_right _ _)]⟩
  have hrew_lc : ∀ e ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ reward e s' ω) (Set.Iic u) u := by
    rintro (u | u); exacts [continuousWithinAt_fee_mul_node P hyLeft_lc hfeeBuy_lc gBuy,
      continuousWithinAt_fee_mul_node P hyLeft_lc hfeeSell_lc gSell]
  have hcum_eq : (fun ω ↦ cumFeeRevenue P τBuy τSell YLeft feeBuy feeSell t T ω) =
      fun ω ↦ ∑ e : Unit ⊕ Unit, jumpIntegralOn (τ e) (reward e) t T ω := by
    ext ω; rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, cumFeeRevenue_apply, τ, reward,
      Sum.elim_inl, Sum.elim_inr, gBuy, gSell, mul_assoc]
  rw [hcum_eq]
  have hV_cont : ∀ y : P.NodeIdx, ContinuousOn (fun u ↦ V u y) (Set.Icc t T) :=
    fun y u hu ↦ (hV_deriv y u hu).continuousAt.continuousWithinAt
  obtain ⟨CU₀, hCU₀⟩ := exists_bound_Icc_node V htT hV_cont
  obtain ⟨CdU₀, hCdU₀⟩ := exists_bound_Icc_node dV_dt htT hdV_cont
  have hham_le (ω : Ω) (u : ℝ) (hu : u ∈ Set.Icc t T) : dV_dt u (YLeft u ω) +
      (r (Sum.inl ()) u ω * (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω) +
          feeBuy u ω * gBuy (YLeft u ω)) +
        r (Sum.inr ()) u ω * (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω) +
          feeSell u ω * gSell (YLeft u ω))) ≤ 0 := by
    have h1 : r (Sum.inl ()) u ω * (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω) +
          feeBuy u ω * gBuy (YLeft u ω)) ≤ if 0 < (YLeft u ω).val then ⨆ m' : ℝ,
            controlledBuyIntensity P Q s 0 m' (YLeft u ω) q *
              (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω) +
                m' * P.buyRateAt (YLeft u ω) * P.buyDeltaAt (YLeft u ω)) else 0 := by
      by_cases hi : 0 < (YLeft u ω).val
      · rw [ite_eq_left hi]; simpa [r, gBuy, mul_assoc] using duopoly_buyObj_le P Q s hi q
          (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω)) (feeBuy u ω)
      · rw [ite_eq_right hi]; dsimp only [r]
        rw [Sum.elim_inl, controlledBuyIntensity_apply, ite_eq_right hi, zero_mul]
    have h2 : r (Sum.inr ()) u ω * (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω) +
          feeSell u ω * gSell (YLeft u ω)) ≤ if (YLeft u ω).val < 2 * P.reserveGrid.halfLen then
            ⨆ p' : ℝ, controlledSellIntensity P Q s 0 p' (YLeft u ω) q *
              (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω) +
                p' * P.sellRateAt (YLeft u ω) * P.sellDeltaAt (YLeft u ω)) else 0 := by
      by_cases hi : (YLeft u ω).val < 2 * P.reserveGrid.halfLen
      · rw [ite_eq_left hi]; simpa [r, gSell, mul_assoc] using duopoly_sellObj_le P Q s hi q
          (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω)) (feeSell u ω)
      · rw [ite_eq_right hi]; dsimp only [r]
        rw [Sum.elim_inr, controlledSellIntensity_apply, ite_eq_right hi, zero_mul]
    linarith [hV_hjb u hu (YLeft u ω)]
  refine ⟨?_, fun hopt ↦ controlledJump_hjb_verification_eq ht htT hτ_adap hτ_ord hτ_disj' hr_all
    hYt_meas hYLeft_adap hY_const' hY_left' hY_jump' hV_deriv hdV_cont
    (fun _ _ ↦ Measurable.of_discrete) (fun _ _ ↦ Measurable.of_discrete)
    (fun _ ↦ Measurable.of_discrete) hV_term ⟨CU₀, hCU₀⟩ ⟨CdU₀, hCdU₀⟩
    hrew_adap hrew_bdd hrew_lc fun ω u hu ↦ ?_⟩
  · let cl (u : ℝ) : ℝ := min T (max t u)
    have hcl_mem (u : ℝ) : cl u ∈ Set.Icc t T := ⟨le_min htT (le_max_left t u), min_le_left _ _⟩
    have hcl_eq {u : ℝ} (hu : u ∈ Set.Icc t T) : cl u = u :=
      (congrArg (min T) (max_eq_right hu.1)).trans (min_eq_right hu.2)
    have hcl_cont : Continuous cl := continuous_const.min (continuous_const.max continuous_id)
    let G (p : ℝ × ℝ × ℝ) (i : P.NodeIdx) : ℝ := max 0 (-(dV_dt (cl p.1) i +
      (controlledBuyIntensity P Q s 0 p.2.1 i q * (V (cl p.1) (P.buyNextIdx i) - V (cl p.1) i +
        p.2.1 * gBuy i) +
      controlledSellIntensity P Q s 0 p.2.2 i q * (V (cl p.1) (P.sellNextIdx i) - V (cl p.1) i +
        p.2.2 * gSell i))))
    let F_buy (p : ℝ × ℝ × ℝ) (i : P.NodeIdx) : ℝ := p.2.1 * gBuy i +
      if 0 < i.val then G p i / controlledBuyIntensity P Q s 0 p.2.1 i q else 0
    let F_sell (p : ℝ × ℝ × ℝ) (i : P.NodeIdx) : ℝ := p.2.2 * gSell i +
      if i.val = 0 then G p i / controlledSellIntensity P Q s 0 p.2.2 i q else 0
    have hbuy_c (i : P.NodeIdx) :
        Continuous (fun p : ℝ × ℝ × ℝ ↦ controlledBuyIntensity P Q s 0 p.2.1 i q) := by
      simp only [controlledBuyIntensity_apply, DexPool.feeBuyRateAt_apply]; split_ifs <;> fun_prop
    have hsell_c (i : P.NodeIdx) :
        Continuous (fun p : ℝ × ℝ × ℝ ↦ controlledSellIntensity P Q s 0 p.2.2 i q) := by
      simp only [controlledSellIntensity_apply, DexPool.feeSellRateAt_apply]
      split_ifs <;> fun_prop
    have hG_c (i : P.NodeIdx) : Continuous (fun p : ℝ × ℝ × ℝ ↦ G p i) := by
      have hd : Continuous (fun p : ℝ × ℝ × ℝ ↦ dV_dt (cl p.1) i) :=
        (hdV_cont i).comp_continuous (hcl_cont.comp continuous_fst) fun p ↦ hcl_mem p.1
      have hVc (k : P.NodeIdx) : Continuous (fun p : ℝ × ℝ × ℝ ↦ V (cl p.1) k) :=
        (hV_cont k).comp_continuous (hcl_cont.comp continuous_fst) fun p ↦ hcl_mem p.1
      exact continuous_const.max (hd.add (((hbuy_c i).mul (((hVc _).sub (hVc _)).add
        ((continuous_fst.comp continuous_snd).mul continuous_const))).add
        ((hsell_c i).mul (((hVc _).sub (hVc _)).add
          ((continuous_snd.comp continuous_snd).mul continuous_const))))).neg
    have hFb_c (i : P.NodeIdx) : Continuous (fun p : ℝ × ℝ × ℝ ↦ F_buy p i) := by
      refine ((continuous_fst.comp continuous_snd).mul continuous_const).add ?_
      by_cases hi : 0 < i.val
      · simp only [ite_eq_left hi]
        exact (hG_c i).div (hbuy_c i) fun p ↦ (controlledBuyIntensity_pos P Q s 0 p.2.1 hi q).ne'
      · simp only [ite_eq_right hi]; exact continuous_const
    have hFs_c (i : P.NodeIdx) : Continuous (fun p : ℝ × ℝ × ℝ ↦ F_sell p i) := by
      refine ((continuous_snd.comp continuous_snd).mul continuous_const).add ?_
      by_cases hi : i.val = 0
      · have hlt : i.val < 2 * P.reserveGrid.halfLen := by
          have := IsCompetitivePool.halfLen_pos (P := P); omega
        simp only [ite_eq_left hi]
        exact (hG_c i).div (hsell_c i) fun p ↦ (controlledSellIntensity_pos P Q s 0 p.2.2 hlt q).ne'
      · simp only [ite_eq_right hi]; exact continuous_const
    obtain ⟨hb_ad, ⟨Cb, hCb⟩, hb_lc⟩ := adapted_bdd_lc_of_cont htT hYLeft_adap hyLeft_lc
      hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd hfeeBuy_lc hfeeSell_lc F_buy hFb_c
    obtain ⟨hs_ad, ⟨Cs, hCs⟩, hs_lc⟩ := adapted_bdd_lc_of_cont htT hYLeft_adap hyLeft_lc
      hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd hfeeBuy_lc hfeeSell_lc F_sell hFs_c
    let rewMod : Unit ⊕ Unit → ℝ → Ω → ℝ := Sum.elim
      (fun _ u ω ↦ F_buy (cl u, feeBuy u ω, feeSell u ω) (YLeft u ω))
      (fun _ u ω ↦ F_sell (cl u, feeBuy u ω, feeSell u ω) (YLeft u ω))
    have hmod_ad : ∀ e, Adapted ℱ (rewMod e) := by rintro (u | u); exacts [hb_ad, hs_ad]
    have hmod_bd : ∃ Cm : ℝ, ∀ e u ω, |rewMod e u ω| ≤ Cm := ⟨max Cb Cs, fun e u ω ↦ by
      rcases e with _ | _; exacts [(hCb u ω).trans (le_max_left _ _),
        (hCs u ω).trans (le_max_right _ _)]⟩
    have hmod_lc : ∀ e ω, ∀ u ∈ Set.Ioc 0 T,
        ContinuousWithinAt (fun s' ↦ rewMod e s' ω) (Set.Iic u) u := by
      rintro (u | u); exacts [hb_lc, hs_lc]
    have hhjb_mod : ∀ ω, ∀ u ∈ Set.Icc t T, dV_dt u (YLeft u ω) + ∑ e : Unit ⊕ Unit, r e u ω *
        (V u (jumpState e (YLeft u ω)) - V u (YLeft u ω) + rewMod e u ω) = 0 := by
      intro ω u hu
      rw [Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Finset.sum_singleton, show (default : Unit) = () from rfl]
      have hG_eq : G (cl u, feeBuy u ω, feeSell u ω) (YLeft u ω) = -(dV_dt u (YLeft u ω) +
          (r (Sum.inl ()) u ω * (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω) +
              feeBuy u ω * gBuy (YLeft u ω)) +
            r (Sum.inr ()) u ω * (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω) +
              feeSell u ω * gSell (YLeft u ω)))) := by
        dsimp only [G, r, Sum.elim_inl, Sum.elim_inr]
        simp only [hcl_eq hu]; exact max_eq_right (neg_nonneg.mpr (hham_le ω u hu))
      dsimp only [rewMod, F_buy, F_sell, jumpState, Sum.elim_inl, Sum.elim_inr]
      by_cases hi : 0 < (YLeft u ω).val
      · have hmul := mul_div_cancel₀ (G (cl u, feeBuy u ω, feeSell u ω) (YLeft u ω))
          (controlledBuyIntensity_pos P Q s 0 (feeBuy u ω) hi q).ne'
        rw [ite_eq_left hi, ite_eq_right (Nat.pos_iff_ne_zero.mp hi), add_zero]
        dsimp only [r, Sum.elim_inl, Sum.elim_inr] at hG_eq ⊢; linear_combination hmul + hG_eq
      · have hi0 : (YLeft u ω).val = 0 := Nat.eq_zero_of_not_pos hi
        have hlt : (YLeft u ω).val < 2 * P.reserveGrid.halfLen := by
          have := IsCompetitivePool.halfLen_pos (P := P); omega
        have hmul := mul_div_cancel₀ (G (cl u, feeBuy u ω, feeSell u ω) (YLeft u ω))
          (controlledSellIntensity_pos P Q s 0 (feeSell u ω) hlt q).ne'
        rw [ite_eq_right hi, ite_eq_left hi0, add_zero]
        dsimp only [r, Sum.elim_inl, Sum.elim_inr] at hG_eq ⊢; linear_combination hmul + hG_eq
    have heq_mod := controlledJump_hjb_verification_eq ht htT hτ_adap hτ_ord hτ_disj' hr_all
      hYt_meas hYLeft_adap hY_const' hY_left' hY_jump' hV_deriv hdV_cont
      (fun _ _ ↦ Measurable.of_discrete) (fun _ _ ↦ Measurable.of_discrete)
      (fun _ ↦ Measurable.of_discrete) hV_term ⟨CU₀, hCU₀⟩ ⟨CdU₀, hCdU₀⟩
      hmod_ad hmod_bd hmod_lc hhjb_mod
    obtain ⟨Crew, hCrew⟩ := hrew_bdd; obtain ⟨Cm, hCm⟩ := hmod_bd
    have hint_sum (f : Unit ⊕ Unit → ℝ → Ω → ℝ)
        (hf : ∀ e, Integrable (jumpIntegralOn (τ e) (f e) t T) μ) :
        Integrable (fun ω ↦ ∑ e : Unit ⊕ Unit, jumpIntegralOn (τ e) (f e) t T ω) μ :=
      (show (fun ω ↦ ∑ e : Unit ⊕ Unit, jumpIntegralOn (τ e) (f e) t T ω) = fun ω ↦
        jumpIntegralOn (τ (Sum.inl ())) (f (Sum.inl ())) t T ω +
          jumpIntegralOn (τ (Sum.inr ())) (f (Sum.inr ())) t T ω by
        ext ω; rw [Fintype.sum_sum_type]; simp) ▸ (hf (Sum.inl ())).add (hf (Sum.inr ()))
    refine (integral_mono
      (hint_sum reward fun e ↦ integrable_jumpIntegralOn_of_isStochasticIntensity (hτ_adap e)
        (hτ_ord e) (hr_all e) (hrew_adap e) ⟨Crew, fun u ω ↦ hCrew e u ω⟩ (hrew_lc e) ht htT)
      (hint_sum rewMod fun e ↦ integrable_jumpIntegralOn_of_isStochasticIntensity (hτ_adap e)
        (hτ_ord e) (hr_all e) (hmod_ad e) ⟨Cm, fun u ω ↦ hCm e u ω⟩ (hmod_lc e) ht htT)
      fun ω ↦ Finset.sum_le_sum fun e _ ↦ jumpIntegralOn_mono (hτ_ord e ω) fun u _ ↦ ?_).trans_eq
        heq_mod
    rcases e with _ | _
    · dsimp only [rewMod, F_buy, reward, Sum.elim_inl]; refine le_add_of_nonneg_right ?_
      split_ifs with hi
      · exact div_nonneg (le_max_left 0 _) (controlledBuyIntensity_pos P Q s 0 _ hi q).le
      · exact le_rfl
    · dsimp only [rewMod, F_sell, reward, Sum.elim_inr]; refine le_add_of_nonneg_right ?_
      split_ifs with hi
      · have hlt : (YLeft u ω).val < 2 * P.reserveGrid.halfLen := by
          have := IsCompetitivePool.halfLen_pos (P := P); omega
        exact div_nonneg (le_max_left 0 _) (controlledSellIntensity_pos P Q s 0 _ hlt q).le
      · exact le_rfl
  · rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, show (default : Unit) = () from rfl]
    have h1 : r (Sum.inl ()) u ω * (V u (jumpState (Sum.inl ()) (YLeft u ω)) - V u (YLeft u ω) +
          reward (Sum.inl ()) u ω) = if 0 < (YLeft u ω).val then ⨆ m' : ℝ,
            controlledBuyIntensity P Q s 0 m' (YLeft u ω) q *
              (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω) +
                m' * P.buyRateAt (YLeft u ω) * P.buyDeltaAt (YLeft u ω)) else 0 := by
      by_cases hi : 0 < (YLeft u ω).val
      · rw [ite_eq_left hi]; simpa [r, reward, jumpState, gBuy, mul_assoc] using
          (duopoly_buyOpt_iff P Q s hi q (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω))
            (feeBuy u ω)).mpr (hopt ω u hu).1
      · rw [ite_eq_right hi]; dsimp only [r]
        rw [Sum.elim_inl, controlledBuyIntensity_apply, ite_eq_right hi, zero_mul]
    have h2 : r (Sum.inr ()) u ω * (V u (jumpState (Sum.inr ()) (YLeft u ω)) - V u (YLeft u ω) +
          reward (Sum.inr ()) u ω) = if (YLeft u ω).val < 2 * P.reserveGrid.halfLen then
            ⨆ p' : ℝ, controlledSellIntensity P Q s 0 p' (YLeft u ω) q *
              (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω) +
                p' * P.sellRateAt (YLeft u ω) * P.sellDeltaAt (YLeft u ω)) else 0 := by
      by_cases hi : (YLeft u ω).val < 2 * P.reserveGrid.halfLen
      · rw [ite_eq_left hi]; simpa [r, reward, jumpState, gSell, mul_assoc] using
          (duopoly_sellOpt_iff P Q s hi q (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω))
            (feeSell u ω)).mpr (hopt ω u hu).2
      · rw [ite_eq_right hi]; dsimp only [r]
        rw [Sum.elim_inr, controlledSellIntensity_apply, ite_eq_right hi, zero_mul]
    linarith [hV_hjb u hu (YLeft u ω)]

/-- **Continuous-time controlled jump-process HJB verification theorem** for player `A`
competing against fixed competitor state `(s, j)`. -/
theorem duopoly_continuousTime_hjb_verification
    (M : DuopolyMarket) [IsDuopolyMarket M] {s : ℝ} {j : M.poolB.NodeIdx}
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (V : ℝ → M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ)
    (dV_dt : ℝ → M.poolA.NodeIdx → ℝ)
    (hV_deriv : ∀ i : M.poolA.NodeIdx, ∀ u ∈ Set.Icc t T,
      HasDerivAt (fun u' ↦ V u' i j) (dV_dt u i) u)
    (hdV_cont : ∀ i : M.poolA.NodeIdx, ContinuousOn (fun u ↦ dV_dt u i) (Set.Icc t T))
    (hV_term : ∀ i : M.poolA.NodeIdx, V T i j = 0)
    (hV_hjb : ∀ u ∈ Set.Icc t T, ∀ i : M.poolA.NodeIdx,
      duopolyApproxHJBResidualA M (dV_dt u i) (V u) s i j = 0)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → M.poolA.NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : IsAdaptedStoppingSeq ℱ τBuy)
    (hτSell_adap : IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t T → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : IsStochasticIntensity ℱ μ (seqCountingProcess τBuy)
      (fun u ω ↦ controlledBuyIntensity M.poolA M.poolB s 0 (feeBuy u ω) (YLeft u ω) j))
    (hrSell : IsStochasticIntensity ℱ μ (seqCountingProcess τSell)
      (fun u ω ↦ controlledSellIntensity M.poolA M.poolB s 0 (feeSell u ω) (YLeft u ω) j))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t T →
      Y (τBuy n ω) ω = M.poolA.buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t T →
      Y (τSell n ω) ω = M.poolA.sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (∫ ω, cumFeeRevenue M.poolA τBuy τSell YLeft feeBuy feeSell t T ω ∂μ ≤
      ∫ ω, V t (Y t ω) j ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t T,
      feeBuy u ω = optBuyFee M.poolA (YLeft u ω)
        (V u (M.poolA.buyNextIdx (YLeft u ω)) j - V u (YLeft u ω) j) ∧
      feeSell u ω = optSellFee M.poolA (YLeft u ω)
        (V u (M.poolA.sellNextIdx (YLeft u ω)) j - V u (YLeft u ω) j)) →
      ∫ ω, cumFeeRevenue M.poolA τBuy τSell YLeft feeBuy feeSell t T ω ∂μ =
        ∫ ω, V t (Y t ω) j ∂μ) :=
  pool_continuousTime_hjb_verification M.poolA M.poolB ht htT (fun u i ↦ V u i j) dV_dt hV_deriv
    hdV_cont hV_term (fun u hu i ↦ by simpa [duopolyApproxHJBResidualA_apply] using hV_hjb u hu i)
    hτBuy_adap hτSell_adap hτBuy_ord hτSell_ord hτ_disj hrBuy hrSell hYt_meas hYLeft_adap
    hY_const hY_left hY_jumpBuy hY_jumpSell hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd
    hfeeBuy_lc hfeeSell_lc

/-- **Continuous-time controlled jump-process HJB verification theorem** for player `B`
competing against fixed competitor state `(s, i)`. -/
theorem duopoly_continuousTime_hjb_verificationB
    (M : DuopolyMarket) [IsDuopolyMarket M] {s : ℝ} {i : M.poolA.NodeIdx}
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (V : ℝ → M.poolA.NodeIdx → M.poolB.NodeIdx → ℝ)
    (dV_dt : ℝ → M.poolB.NodeIdx → ℝ)
    (hV_deriv : ∀ j : M.poolB.NodeIdx, ∀ u ∈ Set.Icc t T,
      HasDerivAt (fun u' ↦ V u' i j) (dV_dt u j) u)
    (hdV_cont : ∀ j : M.poolB.NodeIdx, ContinuousOn (fun u ↦ dV_dt u j) (Set.Icc t T))
    (hV_term : ∀ j : M.poolB.NodeIdx, V T i j = 0)
    (hV_hjb : ∀ u ∈ Set.Icc t T, ∀ j : M.poolB.NodeIdx,
      duopolyApproxHJBResidualB M (dV_dt u j) (V u) s i j = 0)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → M.poolB.NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : IsAdaptedStoppingSeq ℱ τBuy)
    (hτSell_adap : IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t T → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : IsStochasticIntensity ℱ μ (seqCountingProcess τBuy)
      (fun u ω ↦ controlledBuyIntensity M.poolB M.poolA s 0 (feeBuy u ω) (YLeft u ω) i))
    (hrSell : IsStochasticIntensity ℱ μ (seqCountingProcess τSell)
      (fun u ω ↦ controlledSellIntensity M.poolB M.poolA s 0 (feeSell u ω) (YLeft u ω) i))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t T →
      Y (τBuy n ω) ω = M.poolB.buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t T →
      Y (τSell n ω) ω = M.poolB.sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (∫ ω, cumFeeRevenue M.poolB τBuy τSell YLeft feeBuy feeSell t T ω ∂μ ≤
      ∫ ω, V t i (Y t ω) ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t T,
      feeBuy u ω = optBuyFee M.poolB (YLeft u ω)
        (V u i (M.poolB.buyNextIdx (YLeft u ω)) - V u i (YLeft u ω)) ∧
      feeSell u ω = optSellFee M.poolB (YLeft u ω)
        (V u i (M.poolB.sellNextIdx (YLeft u ω)) - V u i (YLeft u ω))) →
      ∫ ω, cumFeeRevenue M.poolB τBuy τSell YLeft feeBuy feeSell t T ω ∂μ =
        ∫ ω, V t i (Y t ω) ∂μ) :=
  pool_continuousTime_hjb_verification M.poolB M.poolA ht htT (fun u j ↦ V u i j) dV_dt hV_deriv
    hdV_cont hV_term (fun u hu j ↦ by simpa [duopolyApproxHJBResidualB_apply] using hV_hjb u hu j)
    hτBuy_adap hτSell_adap hτBuy_ord hτSell_ord hτ_disj hrBuy hrSell hYt_meas hYLeft_adap
    hY_const hY_left hY_jumpBuy hY_jumpSell hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd
    hfeeBuy_lc hfeeSell_lc

private lemma pool_approxValue_hjb_verification (P Q : DexPool) [IsCompetitivePool P]
    {s : ℝ} {q : Q.NodeIdx} {t T cash : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (Vfull : ℝ → P.NodeIdx → ℝ) (hV_term : ∀ i : P.NodeIdx, Vfull T i = cash)
    (hV_sol : ∀ u ≤ T, ∀ i : P.NodeIdx, ∃ d : ℝ, HasDerivAt (fun u' ↦ Vfull u' i) d u ∧
      d + (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity P Q s 0 m i q *
          (Vfull u (P.buyNextIdx i) - Vfull u i + m * P.buyRateAt i * P.buyDeltaAt i) else 0) +
        (if i.val < 2 * P.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity P Q s 0 p i q *
          (Vfull u (P.sellNextIdx i) - Vfull u i + p * P.sellRateAt i * P.sellDeltaAt i)
        else 0) = 0)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → P.NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : IsAdaptedStoppingSeq ℱ τBuy) (hτSell_adap : IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t T → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : IsStochasticIntensity ℱ μ (seqCountingProcess τBuy)
      (fun u ω ↦ controlledBuyIntensity P Q s 0 (feeBuy u ω) (YLeft u ω) q))
    (hrSell : IsStochasticIntensity ℱ μ (seqCountingProcess τSell)
      (fun u ω ↦ controlledSellIntensity P Q s 0 (feeSell u ω) (YLeft u ω) q))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t T →
      Y (τBuy n ω) ω = P.buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t T →
      Y (τSell n ω) ω = P.sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (cash + ∫ ω, cumFeeRevenue P τBuy τSell YLeft feeBuy feeSell t T ω ∂μ ≤
      ∫ ω, Vfull t (Y t ω) ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t T,
      feeBuy u ω = optBuyFee P (YLeft u ω)
        (Vfull u (P.buyNextIdx (YLeft u ω)) - Vfull u (YLeft u ω)) ∧
      feeSell u ω = optSellFee P (YLeft u ω)
        (Vfull u (P.sellNextIdx (YLeft u ω)) - Vfull u (YLeft u ω))) →
      cash + ∫ ω, cumFeeRevenue P τBuy τSell YLeft feeBuy feeSell t T ω ∂μ =
        ∫ ω, Vfull t (Y t ω) ∂μ) := by
  let V (u : ℝ) (i : P.NodeIdx) : ℝ := Vfull u i - cash
  let dV_dt (u : ℝ) (i : P.NodeIdx) : ℝ := deriv (fun u' ↦ V u' i) u
  have hV_deriv : ∀ i : P.NodeIdx, ∀ u ∈ Set.Icc t T, HasDerivAt (fun u' ↦ V u' i) (dV_dt u i) u :=
    fun i u hu ↦ by
      obtain ⟨d, hd, _⟩ := hV_sol u hu.2 i
      have hd' : HasDerivAt (fun u' ↦ V u' i) d u := hd.sub_const cash
      simpa only [dV_dt, hd'.deriv] using hd'
  have hV_hjb : ∀ u ∈ Set.Icc t T, ∀ i : P.NodeIdx, dV_dt u i +
      (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity P Q s 0 m i q *
        (V u (P.buyNextIdx i) - V u i + m * P.buyRateAt i * P.buyDeltaAt i) else 0) +
      (if i.val < 2 * P.reserveGrid.halfLen then ⨆ p : ℝ, controlledSellIntensity P Q s 0 p i q *
        (V u (P.sellNextIdx i) - V u i + p * P.sellRateAt i * P.sellDeltaAt i) else 0) = 0 := by
    intro u hu i; obtain ⟨d, hd, hres⟩ := hV_sol u hu.2 i
    rw [show dV_dt u i = d from (hd.sub_const cash).deriv]
    simpa only [V, sub_sub_sub_cancel_right] using hres
  have hdV_cont (i : P.NodeIdx) : ContinuousOn (fun u ↦ dV_dt u i) (Set.Icc t T) := by
    have hVc (k : P.NodeIdx) : ContinuousOn (fun u ↦ V u k) (Set.Icc t T) :=
      fun u hu ↦ (hV_deriv k u hu).continuousAt.continuousWithinAt
    let fB (u : ℝ) : ℝ := if 0 < i.val then (P.lamBuy / P.aggKappa) * Real.exp
      ((P.kappaOracle * s + P.kappaComp * Q.buyRateAt q - P.aggKappa * P.buyRateAt i) *
        P.buyDeltaAt i + P.aggKappa * (V u (P.buyNextIdx i) - V u i) - 1) else 0
    let fS (u : ℝ) : ℝ := if i.val < 2 * P.reserveGrid.halfLen then (P.lamSell / P.aggKappa) *
      Real.exp ((P.aggKappa * P.sellRateAt i - P.kappaOracle * s - P.kappaComp * Q.sellRateAt q) *
        P.sellDeltaAt i + P.aggKappa * (V u (P.sellNextIdx i) - V u i) - 1) else 0
    have hfB : ContinuousOn fB (Set.Icc t T) := by
      by_cases hi : 0 < i.val
      · simp only [fB, ite_eq_left hi]
        exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.add (continuousOn_const.mul
            ((hVc (P.buyNextIdx i)).sub (hVc i)))).sub continuousOn_const))
      · simp only [fB, ite_eq_right hi]; exact continuousOn_const
    have hfS : ContinuousOn fS (Set.Icc t T) := by
      by_cases hi : i.val < 2 * P.reserveGrid.halfLen
      · simp only [fS, ite_eq_left hi]
        exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.add (continuousOn_const.mul
            ((hVc (P.sellNextIdx i)).sub (hVc i)))).sub continuousOn_const))
      · simp only [fS, ite_eq_right hi]; exact continuousOn_const
    refine (hfB.add hfS).neg.congr fun u hu ↦ ?_
    have h := hV_hjb u hu i
    have h1 : (if 0 < i.val then ⨆ m : ℝ, controlledBuyIntensity P Q s 0 m i q *
        (V u (P.buyNextIdx i) - V u i + m * P.buyRateAt i * P.buyDeltaAt i) else 0) = fB u := by
      by_cases hi : 0 < i.val
      · simp only [fB, ite_eq_left hi]; exact duopoly_buySup_eq P Q s hi q _
      · simp only [fB, ite_eq_right hi]
    have h2 : (if i.val < 2 * P.reserveGrid.halfLen then ⨆ p : ℝ,
        controlledSellIntensity P Q s 0 p i q *
          (V u (P.sellNextIdx i) - V u i + p * P.sellRateAt i * P.sellDeltaAt i) else 0) =
        fS u := by
      by_cases hi : i.val < 2 * P.reserveGrid.halfLen
      · simp only [fS, ite_eq_left hi]; exact duopoly_sellSup_eq P Q s hi q _
      · simp only [fS, ite_eq_right hi]
    rw [h1, h2] at h; dsimp only [Pi.neg_apply, Pi.add_apply]; linarith
  have hver := pool_continuousTime_hjb_verification P Q ht htT V dV_dt hV_deriv hdV_cont
    (fun i ↦ by dsimp only [V]; rw [hV_term i, sub_self]) hV_hjb hτBuy_adap hτSell_adap
    hτBuy_ord hτSell_ord hτ_disj hrBuy hrSell hYt_meas hYLeft_adap hY_const hY_left hY_jumpBuy
    hY_jumpSell hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd hfeeBuy_lc hfeeSell_lc
  have hint_sub : ∫ ω, V t (Y t ω) ∂μ = (∫ ω, Vfull t (Y t ω) ∂μ) - cash := by
    have hint_V : Integrable (fun ω ↦ Vfull t (Y t ω)) μ :=
      (integrable_const (∑ k : P.NodeIdx, |Vfull t k|)).mono'
        (Measurable.of_discrete.comp (hYt_meas.mono (ℱ.le t) le_rfl)).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ (Real.norm_eq_abs _).trans_le (Finset.single_le_sum
          (fun k _ ↦ abs_nonneg (Vfull t k)) (Finset.mem_univ (Y t ω))))
    change ∫ ω, (Vfull t (Y t ω) - cash) ∂μ = _
    rw [integral_sub hint_V (integrable_const cash), integral_const, probReal_univ, one_smul]
  exact ⟨by linarith [hver.1, hint_sub], fun hopt ↦ by
    have hopt' : ∀ ω, ∀ u ∈ Set.Icc t T,
        feeBuy u ω = optBuyFee P (YLeft u ω) (V u (P.buyNextIdx (YLeft u ω)) - V u (YLeft u ω)) ∧
        feeSell u ω = optSellFee P (YLeft u ω)
          (V u (P.sellNextIdx (YLeft u ω)) - V u (YLeft u ω)) := fun ω u hu ↦ by
      simpa only [V, sub_sub_sub_cancel_right] using hopt ω u hu
    linarith [hver.2 hopt', hint_sub]⟩

/-- Specialization of `duopoly_continuousTime_hjb_verification` to the explicit Cole--Hopf
solution `duopolyApproxValueA` on `[t, M.horizon]` with arbitrary cash `cashA`. -/
theorem duopoly_approxValue_hjb_verificationA
    (M : DuopolyMarket) [IsDuopolyMarket M] {s : ℝ} {j : M.poolB.NodeIdx} {t cashA : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ M.horizon)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → M.poolA.NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : IsAdaptedStoppingSeq ℱ τBuy) (hτSell_adap : IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t M.horizon → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : IsStochasticIntensity ℱ μ (seqCountingProcess τBuy)
      (fun u ω ↦ controlledBuyIntensity M.poolA M.poolB s 0 (feeBuy u ω) (YLeft u ω) j))
    (hrSell : IsStochasticIntensity ℱ μ (seqCountingProcess τSell)
      (fun u ω ↦ controlledSellIntensity M.poolA M.poolB s 0 (feeSell u ω) (YLeft u ω) j))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ M.horizon →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 M.horizon, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t M.horizon →
      Y (τBuy n ω) ω = M.poolA.buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t M.horizon →
      Y (τSell n ω) ω = M.poolA.sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 M.horizon,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 M.horizon,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (cashA + ∫ ω, cumFeeRevenue M.poolA τBuy τSell YLeft feeBuy feeSell t M.horizon ω ∂μ ≤
      ∫ ω, duopolyApproxValueA M s t (Y t ω) j cashA ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t M.horizon,
      feeBuy u ω = duopolyOptBuyFeeA M s u (YLeft u ω) j ∧
      feeSell u ω = duopolyOptSellFeeA M s u (YLeft u ω) j) →
      cashA + ∫ ω, cumFeeRevenue M.poolA τBuy τSell YLeft feeBuy feeSell t M.horizon ω ∂μ =
        ∫ ω, duopolyApproxValueA M s t (Y t ω) j cashA ∂μ) := by
  have hsol := duopoly_approxHJB_solutionA M s j cashA
  have h := pool_approxValue_hjb_verification M.poolA M.poolB ht htT
    (fun u i ↦ duopolyApproxValueA M s u i j cashA) hsol.1
    (fun u hu i ↦ let ⟨d, hd, hr⟩ := hsol.2.1 u hu i; ⟨d, hd, by
      rwa [duopolyApproxHJBResidualA_apply] at hr⟩)
    hτBuy_adap hτSell_adap hτBuy_ord hτSell_ord hτ_disj hrBuy hrSell hYt_meas hYLeft_adap
    hY_const hY_left hY_jumpBuy hY_jumpSell hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd
    hfeeBuy_lc hfeeSell_lc
  exact ⟨h.1, fun hopt ↦ h.2 fun ω u hu ↦
    ⟨(hopt ω u hu).1.trans (duopolyOptBuyFeeA_eq_optBuyFee M s hu.2 (YLeft u ω) j cashA),
     (hopt ω u hu).2.trans (duopolyOptSellFeeA_eq_optSellFee M s hu.2 (YLeft u ω) j cashA)⟩⟩

/-- Specialization of `duopoly_continuousTime_hjb_verificationB` to the explicit Cole--Hopf
solution `duopolyApproxValueB` on `[t, M.horizon]` with arbitrary cash `cashB`. -/
theorem duopoly_approxValue_hjb_verificationB
    (M : DuopolyMarket) [IsDuopolyMarket M] {s : ℝ} {i : M.poolA.NodeIdx} {t cashB : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ M.horizon)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → M.poolB.NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : IsAdaptedStoppingSeq ℱ τBuy) (hτSell_adap : IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t M.horizon → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : IsStochasticIntensity ℱ μ (seqCountingProcess τBuy)
      (fun u ω ↦ controlledBuyIntensity M.poolB M.poolA s 0 (feeBuy u ω) (YLeft u ω) i))
    (hrSell : IsStochasticIntensity ℱ μ (seqCountingProcess τSell)
      (fun u ω ↦ controlledSellIntensity M.poolB M.poolA s 0 (feeSell u ω) (YLeft u ω) i))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ M.horizon →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 M.horizon, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t M.horizon →
      Y (τBuy n ω) ω = M.poolB.buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t M.horizon →
      Y (τSell n ω) ω = M.poolB.sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 M.horizon,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 M.horizon,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (cashB + ∫ ω, cumFeeRevenue M.poolB τBuy τSell YLeft feeBuy feeSell t M.horizon ω ∂μ ≤
      ∫ ω, duopolyApproxValueB M s t i (Y t ω) cashB ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t M.horizon,
      feeBuy u ω = duopolyOptBuyFeeB M s u i (YLeft u ω) ∧
      feeSell u ω = duopolyOptSellFeeB M s u i (YLeft u ω)) →
      cashB + ∫ ω, cumFeeRevenue M.poolB τBuy τSell YLeft feeBuy feeSell t M.horizon ω ∂μ =
        ∫ ω, duopolyApproxValueB M s t i (Y t ω) cashB ∂μ) := by
  have hsol := duopoly_approxHJB_solutionB M s i cashB
  have h := pool_approxValue_hjb_verification M.poolB M.poolA ht htT
    (fun u j ↦ duopolyApproxValueB M s u i j cashB) hsol.1
    (fun u hu j ↦ let ⟨d, hd, hr⟩ := hsol.2.1 u hu j; ⟨d, hd, by
      rwa [duopolyApproxHJBResidualB_apply] at hr⟩)
    hτBuy_adap hτSell_adap hτBuy_ord hτSell_ord hτ_disj hrBuy hrSell hYt_meas hYLeft_adap
    hY_const hY_left hY_jumpBuy hY_jumpSell hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd
    hfeeBuy_lc hfeeSell_lc
  exact ⟨h.1, fun hopt ↦ h.2 fun ω u hu ↦
    ⟨(hopt ω u hu).1.trans (duopolyOptBuyFeeB_eq_optBuyFee M s hu.2 i (YLeft u ω) cashB),
     (hopt ω u hu).2.trans (duopolyOptSellFeeB_eq_optSellFee M s hu.2 i (YLeft u ω) cashB)⟩⟩

end Verification

end Papers.arxiv_2603_09669

end
