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

public import Papers.arxiv_2603_09669.Defs
public import Papers.arxiv_2603_09669.DuopolyHJB
public import Papers.arxiv_2603_09669.MultiplayerHJB
public import PaperLib.Probability.Control.JumpControl

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: Multi-Player Verification

Continuous-time controlled jump-process HJB verification theorems for the $M$-player dynamic fee
game (including direct specialization to the explicit Cole--Hopf solution `multiplayerApproxValue`)
and the exact `NPlayers = 2` reduction back to `DuopolyMarket` (Appendix A of Baggiani, Herdegen,
and Sanchez-Betancourt, `arXiv:2603.09669v1`).

## Main declarations

- `Papers.«arxiv-2603.09669».multiplayer_continuousTime_hjb_verification`: continuous-time
  controlled jump-process HJB verification theorem for an $M$-player competitive market.
- `Papers.«arxiv-2603.09669».multiplayer_approxValue_hjb_verification`: specialization to the
  explicit Cole--Hopf value function `multiplayerApproxValue` with arbitrary initial cash `cash`.
- `Papers.«arxiv-2603.09669».duopolyToMultiplayer`,
  `Papers.«arxiv-2603.09669».isMultiplayerMarket_duopolyToMultiplayer`,
  `Papers.«arxiv-2603.09669».multiplayer_finTwo_eq_duopoly`: two-player (`Fin 2`) specialization
  matching `controlledBuyIntensity`, `controlledSellIntensity`, `duopolyApproxWeightA`, and
  `duopolyApproxValueA`.

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`), Appendix A
  (`\label{section: M-player model}`, lines 825--1122).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2603_09669

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok IsMultiplayerMarket.pools_ok

/-! ### 1. Continuous-Time Multi-Player Jump-Process HJB Verification -/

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
  have hm : max (u - δ₁) (s' - δs) < s' :=
    max_lt (by linarith [min_le_left δ₁ u, hs_gt.out]) (sub_lt_self s' hδs_pos)
  exact (hδs v ((le_max_right (u - δ₁) (s' - δs)).trans_lt (by dsimp [v]; linarith))
    (by dsimp [v]; linarith)).symm.trans
    (hδ₁ v ((le_max_left (u - δ₁) (s' - δs)).trans_lt (by dsimp [v]; linarith))
      ((by dsimp [v]; linarith : v < s').trans hs_lt))

private lemma multiplayer_approxHJB_pointwise_rel {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    (V : ℝ → (G.pools h).NodeIdx → ℝ) (dV_dt : ℝ → (G.pools h).NodeIdx → ℝ)
    {u : ℝ} (hV_hjb : ∀ i : (G.pools h).NodeIdx,
      multiplayerApproxHJBResidual G h (dV_dt u i)
        (fun y' ↦ V u (y' h)) s (multiplayerState h i comp) = 0)
    (i : (G.pools h).NodeIdx) (fBuy fSell : ℝ) :
    dV_dt u i +
      multiplayerBuyIntensity G h s 0 fBuy (multiplayerState h i comp) *
        (V u ((G.pools h).buyNextIdx i) - V u i +
          fBuy * ((G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i)) +
      multiplayerSellIntensity G h s 0 fSell (multiplayerState h i comp) *
        (V u ((G.pools h).sellNextIdx i) - V u i +
          fSell * ((G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i)) ≤ 0 ∧
    (fBuy = multiplayerOptBuyFee G h i (V u ((G.pools h).buyNextIdx i) - V u i) →
     fSell = multiplayerOptSellFee G h i (V u ((G.pools h).sellNextIdx i) - V u i) →
     dV_dt u i +
      multiplayerBuyIntensity G h s 0 fBuy (multiplayerState h i comp) *
        (V u ((G.pools h).buyNextIdx i) - V u i +
          fBuy * ((G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i)) +
      multiplayerSellIntensity G h s 0 fSell (multiplayerState h i comp) *
        (V u ((G.pools h).sellNextIdx i) - V u i +
          fSell * ((G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i)) = 0) := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  let y := multiplayerState h i comp; have hyh : y h = i := multiplayerState_self h i comp
  have hupd (i' : (G.pools h).NodeIdx) : (Function.update y h i') h = i' := by
    rw [update_multiplayerState_self, multiplayerState_self]
  have hres := hV_hjb i; rw [multiplayerApproxHJBResidual_apply] at hres
  let lhsBuy := multiplayerBuyIntensity G h s 0 fBuy y * (V u ((G.pools h).buyNextIdx i) - V u i +
    fBuy * ((G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i))
  let rhsBuy := if 0 < (y h).val then ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
    (V u ((Function.update y h ((G.pools h).buyNextIdx (y h))) h) - V u (y h) +
      mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) else 0
  let lhsSell := multiplayerSellIntensity G h s 0 fSell y *
    (V u ((G.pools h).sellNextIdx i) - V u i +
      fSell * ((G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i))
  let rhsSell := if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ⨆ pFee : ℝ,
    multiplayerSellIntensity G h s 0 pFee y *
      (V u ((Function.update y h ((G.pools h).sellNextIdx (y h))) h) - V u (y h) +
        pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) else 0
  have hbuy_rel : lhsBuy ≤ rhsBuy ∧
      (fBuy = multiplayerOptBuyFee G h i (V u ((G.pools h).buyNextIdx i) - V u i) →
        lhsBuy = rhsBuy) := by
    dsimp only [lhsBuy, rhsBuy]; by_cases hi : 0 < i.val
    · have hi' : 0 < (y h).val := by rwa [hyh]
      rw [ite_eq_left hi']; refine ⟨?_, fun hf ↦ ?_⟩
      · have hle := multiplayer_buyObj_le G h s hi' (V u ((G.pools h).buyNextIdx i) - V u i) fBuy
        simpa only [hyh, hupd, mul_assoc] using hle
      · have heq := (multiplayer_buyOpt_iff G h s hi'
          (V u ((G.pools h).buyNextIdx i) - V u i) fBuy).mpr (by rwa [hyh])
        simpa only [hyh, hupd, mul_assoc] using heq
    · have hi' : ¬ 0 < (y h).val := by rwa [hyh]
      rw [ite_eq_right hi', multiplayerBuyIntensity_apply, ite_eq_right hi', zero_mul]
      exact ⟨le_rfl, fun _ ↦ rfl⟩
  have hsell_rel : lhsSell ≤ rhsSell ∧
      (fSell = multiplayerOptSellFee G h i (V u ((G.pools h).sellNextIdx i) - V u i) →
        lhsSell = rhsSell) := by
    dsimp only [lhsSell, rhsSell]; by_cases hi : i.val < 2 * (G.pools h).reserveGrid.halfLen
    · have hi' : (y h).val < 2 * (G.pools h).reserveGrid.halfLen := by rwa [hyh]
      rw [ite_eq_left hi']; refine ⟨?_, fun hf ↦ ?_⟩
      · have hle := multiplayer_sellObj_le G h s hi'
          (V u ((G.pools h).sellNextIdx i) - V u i) fSell
        simpa only [hyh, hupd, mul_assoc] using hle
      · have heq := (multiplayer_sellOpt_iff G h s hi'
          (V u ((G.pools h).sellNextIdx i) - V u i) fSell).mpr (by rwa [hyh])
        simpa only [hyh, hupd, mul_assoc] using heq
    · have hi' : ¬ (y h).val < 2 * (G.pools h).reserveGrid.halfLen := by rwa [hyh]
      rw [ite_eq_right hi', multiplayerSellIntensity_apply, ite_eq_right hi', zero_mul]
      exact ⟨le_rfl, fun _ ↦ rfl⟩
  exact ⟨by linarith [hbuy_rel.1, hsell_rel.1],
    fun hb hs ↦ by linarith [hbuy_rel.2 hb, hsell_rel.2 hs]⟩

private lemma continuousWithinAt_node_comp {Ω S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    {YLeft : ℝ → Ω → S} {f : ℝ → S → ℝ} {t T : ℝ}
    (ht : 0 ≤ t) (hf : ∀ y : S, ContinuousOn (fun u ↦ f u y) (Set.Icc t T))
    (hyLeft : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s' ↦ YLeft s' ω) (Set.Iic u) u) :
    ∀ ω, ∀ u ∈ Set.Ioc t T, ContinuousWithinAt (fun s' ↦ f s' (YLeft s' ω)) (Set.Iic u) u := by
  intro ω u hu
  have hcu : ContinuousWithinAt (fun s' ↦ f s' (YLeft u ω)) (Set.Iic u) u :=
    (hf (YLeft u ω) u ⟨hu.1.le, hu.2⟩).mono_left (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
      ⟨Set.Ioi t, isOpen_Ioi, hu.1, fun _ hs ↦ ⟨hs.1.le, hs.2.trans hu.2⟩⟩))
  have hev : ∀ᶠ s' in 𝓝[≤] u, YLeft s' ω = YLeft u ω := by
    simpa [ContinuousWithinAt, nhds_discrete] using hyLeft ω u ⟨ht.trans_lt hu.1, hu.2⟩
  exact hcu.congr_of_eventuallyEq (hev.mono fun s' hs' ↦ congrArg (f s') hs') rfl

private lemma dyadic_dV_integrable {Ω S : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace S] [TopologicalSpace S]
    [DiscreteTopology S] [DiscreteMeasurableSpace S] {YLeft : ℝ → Ω → S} {dV_dt : ℝ → S → ℝ}
    {t T CdV : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hYLeft_adap : Adapted ℱ YLeft)
    (hyLeft_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s' ↦ YLeft s' ω) (Set.Iic u) u)
    (hdV_cont : ∀ y : S, ContinuousOn (fun u ↦ dV_dt u y) (Set.Icc t T))
    (hdV_bd : ∀ u ∈ Set.Icc t T, ∀ y : S, |dV_dt u y| ≤ CdV) :
    Integrable (fun ω ↦ ∫ u in Set.Ioc t T, dV_dt u (YLeft u ω)) μ ∧
    ∀ ω, IntegrableOn (fun u ↦ dV_dt u (YLeft u ω)) (Set.Ioc t T) := by
  rcases eq_or_lt_of_le htT with rfl | htT_lt; · simp [integrableOn_empty]
  have hdV_lc := continuousWithinAt_node_comp ht hdV_cont hyLeft_lc
  let pt (k j : ℕ) : ℝ := t + (j : ℝ) * (T - t) / ((k + 1 : ℕ) : ℝ)
  let step (k : ℕ) (u : ℝ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range (k + 1),
    (Set.Ioc (pt k j) (pt k (j + 1))).indicator (fun _ ↦ dV_dt (pt k j) (YLeft (pt k j) ω)) u
  have hstep_lim (ω : Ω) (u : ℝ) (hu : u ∈ Set.Ioc t T) :
      Tendsto (fun k ↦ step k u ω) atTop (𝓝 (dV_dt u (YLeft u ω))) := by
    let idx (k : ℕ) : ℕ := Nat.ceil ((u - t) / (T - t) * ((k + 1 : ℕ) : ℝ)) - 1
    have hsk (k : ℕ) : 0 < (T - t) / ((k + 1 : ℕ) : ℝ) :=
      div_pos (sub_pos.mpr htT_lt) (by positivity)
    have hadd (k : ℕ) : idx k + 1 = Nat.ceil ((u - t) / (T - t) * ((k + 1 : ℕ) : ℝ)) :=
      Nat.sub_add_cancel (Nat.ceil_pos.mpr
        (mul_pos (div_pos (sub_pos.mpr hu.1) (sub_pos.mpr htT_lt)) (by positivity)))
    have hmem (k j : ℕ) : u ∈ Set.Ioc (pt k j) (pt k (j + 1)) ↔ j = idx k := by
      have h1 : pt k j < u ↔ j < idx k + 1 := by
        dsimp [pt]; rw [hadd, ← lt_sub_iff_add_lt', mul_div_assoc, ← lt_div_iff₀ (hsk k),
          div_div_eq_mul_div, ← div_mul_eq_mul_div, Nat.lt_ceil]
      have h2 : u ≤ pt k (j + 1) ↔ idx k + 1 ≤ j + 1 := by
        dsimp [pt]; rw [hadd, ← sub_le_iff_le_add', mul_div_assoc, ← div_le_iff₀ (hsk k),
          div_div_eq_mul_div, ← div_mul_eq_mul_div, Nat.ceil_le]
      rw [Set.mem_Ioc, h1, h2]; omega
    have hidx_lt (k : ℕ) : idx k < k + 1 := by
      have hcl := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity)
        ((div_le_one (sub_pos.mpr htT_lt)).mpr (sub_le_sub_right hu.2 t)) :
        (u - t) / (T - t) * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      have := hadd k; omega
    have hse (k : ℕ) : step k u ω = dV_dt (pt k (idx k)) (YLeft (pt k (idx k)) ω) := by
      dsimp only [step]; rw [Finset.sum_eq_single (idx k)]
      · exact Set.indicator_of_mem ((hmem k (idx k)).mpr rfl) _
      · intro j _ hjne; exact Set.indicator_of_notMem (mt (hmem k j).mp hjne) _
      · exact fun hn ↦ absurd (Finset.mem_range.mpr (hidx_lt k)) hn
    simp_rw [hse]
    have hpt_le (k : ℕ) : pt k (idx k) ≤ u := ((hmem k (idx k)).mpr rfl).1.le
    have hpt_ge (k : ℕ) : u - (T - t) / ((k + 1 : ℕ) : ℝ) ≤ pt k (idx k) := by
      have h2 := ((hmem k (idx k)).mpr rfl).2
      have hs : pt k (idx k + 1) - pt k (idx k) = (T - t) / ((k + 1 : ℕ) : ℝ) := by
        dsimp [pt]; push_cast; ring
      linarith
    have hsz : Tendsto (fun k : ℕ ↦ (T - t) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact (hdV_lc ω u hu).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hsz)
        tendsto_const_nhds hpt_ge hpt_le) (Eventually.of_forall hpt_le))
  have hF_meas (k : ℕ) : Measurable (fun p : ℝ × Ω ↦ step k p.1 p.2) :=
    Finset.measurable_sum _ fun j _ ↦ by
      have h2 : Measurable (fun p : ℝ × Ω ↦ dV_dt (pt k j) (YLeft (pt k j) p.2)) :=
        (Measurable.of_discrete.comp ((hYLeft_adap (pt k j)).mono (ℱ.le _) le_rfl)).comp
          measurable_snd
      rw [show (fun p : ℝ × Ω ↦ (Set.Ioc (pt k j) (pt k (j + 1))).indicator
          (fun _ ↦ dV_dt (pt k j) (YLeft (pt k j) p.2)) p.1) =
          (Set.Ioc (pt k j) (pt k (j + 1)) ×ˢ Set.univ).indicator
            (fun p : ℝ × Ω ↦ dV_dt (pt k j) (YLeft (pt k j) p.2)) from by
        ext ⟨u, ω⟩; by_cases hu : u ∈ Set.Ioc (pt k j) (pt k (j + 1)) <;> simp [hu]]
      exact h2.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  let : IsFiniteMeasure (volume.restrict (Set.Ioc t T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hbd_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc t T)), ∀ ω : Ω, ‖dV_dt u (YLeft u ω)‖ ≤ CdV := by
    rw [ae_restrict_iff' measurableSet_Ioc]; exact ae_of_all _ fun u hu ω ↦
      (Real.norm_eq_abs _).trans_le (hdV_bd u ⟨hu.1.le, hu.2⟩ (YLeft u ω))
  refine ⟨((integrable_const CdV).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hF_meas k).aestronglyMeasurable) ((measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ω ↦ hstep_lim ω u hu)).mono
        fun p hp ↦ hp p.2)) ((measurePreserving_fst.quasiMeasurePreserving.ae hbd_ae).mono
        fun p hp ↦ hp p.2)).integral_prod_right,
    fun ω ↦ (integrableOn_const (C := CdV) measure_Ioc_lt_top.ne).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hstep_lim ω u hu))
      (by rw [ae_restrict_iff' measurableSet_Ioc]; exact ((ae_restrict_iff' measurableSet_Ioc).mp
            hbd_ae).mono fun u hu hmem ↦ hu hmem ω)⟩

/-- **Continuous-time controlled jump-process HJB verification theorem** for player `h` in a
multi-player market `G` against a fixed competitor state `(s, comp)`. -/
theorem multiplayer_continuousTime_hjb_verification {NPlayers : ℕ}
    (G : MultiplayerMarket NPlayers) [IsMultiplayerMarket G]
    (h : Fin NPlayers) {s : ℝ} (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (V : ℝ → (G.pools h).NodeIdx → ℝ) (dV_dt : ℝ → (G.pools h).NodeIdx → ℝ)
    (hV_deriv : ∀ i : (G.pools h).NodeIdx, ∀ u ∈ Set.Icc t T,
      HasDerivAt (fun u' ↦ V u' i) (dV_dt u i) u)
    (hdV_cont : ∀ i : (G.pools h).NodeIdx, ContinuousOn (fun u ↦ dV_dt u i) (Set.Icc t T))
    (hV_term : ∀ i : (G.pools h).NodeIdx, V T i = 0)
    (hV_hjb : ∀ u ∈ Set.Icc t T, ∀ i : (G.pools h).NodeIdx,
      multiplayerApproxHJBResidual G h (dV_dt u i) (fun y' ↦ V u (y' h)) s
        (multiplayerState h i comp) = 0)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → (G.pools h).NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : ProbabilityTheory.IsAdaptedStoppingSeq ℱ τBuy)
    (hτSell_adap : ProbabilityTheory.IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, ProbabilityTheory.IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, ProbabilityTheory.IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t T → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : ProbabilityTheory.IsStochasticIntensity ℱ μ
      (ProbabilityTheory.seqCountingProcess τBuy)
      (fun u ω ↦ multiplayerBuyIntensity G h s 0 (feeBuy u ω)
        (multiplayerState h (YLeft u ω) comp)))
    (hrSell : ProbabilityTheory.IsStochasticIntensity ℱ μ
      (ProbabilityTheory.seqCountingProcess τSell)
      (fun u ω ↦ multiplayerSellIntensity G h s 0 (feeSell u ω)
        (multiplayerState h (YLeft u ω) comp)))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t T →
      Y (τBuy n ω) ω = (G.pools h).buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t T →
      Y (τSell n ω) ω = (G.pools h).sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (∫ ω, cumFeeRevenue (G.pools h) τBuy τSell YLeft feeBuy feeSell t T ω ∂μ ≤
      ∫ ω, V t (Y t ω) ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t T,
      feeBuy u ω = multiplayerOptBuyFee G h (YLeft u ω)
        (V u ((G.pools h).buyNextIdx (YLeft u ω)) - V u (YLeft u ω)) ∧
      feeSell u ω = multiplayerOptSellFee G h (YLeft u ω)
        (V u ((G.pools h).sellNextIdx (YLeft u ω)) - V u (YLeft u ω))) →
      ∫ ω, cumFeeRevenue (G.pools h) τBuy τSell YLeft feeBuy feeSell t T ω ∂μ =
        ∫ ω, V t (Y t ω) ∂μ) := by
  classical
  have hyLeft_lc := leftLimit_continuousWithinAt hY_left
  let gBuy : (G.pools h).NodeIdx → ℝ := fun i ↦ (G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i
  let gSell : (G.pools h).NodeIdx → ℝ :=
    fun i ↦ (G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i
  let τ : Unit ⊕ Unit → ℕ → Ω → ℝ := Sum.elim (fun _ ↦ τBuy) (fun _ ↦ τSell)
  let r : Unit ⊕ Unit → ℝ → Ω → ℝ := Sum.elim
    (fun _ u ω ↦ multiplayerBuyIntensity G h s 0 (feeBuy u ω) (multiplayerState h (YLeft u ω) comp))
    (fun _ u ω ↦
      multiplayerSellIntensity G h s 0 (feeSell u ω) (multiplayerState h (YLeft u ω) comp))
  let reward : Unit ⊕ Unit → ℝ → Ω → ℝ := Sum.elim
    (fun _ u ω ↦ feeBuy u ω * gBuy (YLeft u ω)) (fun _ u ω ↦ feeSell u ω * gSell (YLeft u ω))
  let jumpState : Unit ⊕ Unit → (G.pools h).NodeIdx → (G.pools h).NodeIdx :=
    Sum.elim (fun _ ↦ (G.pools h).buyNextIdx) (fun _ ↦ (G.pools h).sellNextIdx)
  have hτ_adap : ∀ e, ProbabilityTheory.IsAdaptedStoppingSeq ℱ (τ e) := by
    rintro (_ | _) <;> assumption
  have hτ_ord : ∀ e ω, ProbabilityTheory.IsOrderlyJumpSeq (fun n ↦ τ e n ω) := by
    rintro (_ | _) <;> assumption
  have hτ_disj' : ∀ ω, Pairwise (fun e₁ e₂ : Unit ⊕ Unit ↦
      ∀ n₁ n₂, τ e₁ n₁ ω ∈ Set.Ioc t T → τ e₁ n₁ ω ≠ τ e₂ n₂ ω) := by
    rintro ω (u₁ | u₁) (u₂ | u₂) hne n₁ n₂ hmem
    · exact absurd (congrArg Sum.inl (Subsingleton.elim u₁ u₂)) hne
    · exact hτ_disj ω n₁ n₂ hmem
    · exact fun heq ↦ hτ_disj ω n₂ n₁ (show τBuy n₂ ω ∈ Set.Ioc t T by
        dsimp [τ] at heq; rwa [← heq]) (by dsimp [τ] at heq; exact heq.symm)
    · exact absurd (congrArg Sum.inr (Subsingleton.elim u₁ u₂)) hne
  have hr_all : ∀ e, ProbabilityTheory.IsStochasticIntensity ℱ μ
      (ProbabilityTheory.seqCountingProcess (τ e)) (r e) := by rintro (_ | _) <;> assumption
  have hY_const' : ∀ ω a b, t ≤ a → a ≤ b → b ≤ T →
      (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω := fun ω a b ha hab hb hno ↦
    hY_const ω a b (ht.trans ha) hab hb (fun n ↦ hno (Sum.inl ()) n) (fun n ↦ hno (Sum.inr ()) n)
  have hY_left' : ∀ ω, ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω :=
    fun ω b hb ↦ hY_left ω b ⟨ht.trans_lt hb.1, hb.2⟩
  have hY_jump' : ∀ ω e n, τ e n ω ∈ Set.Ioc t T →
      Y (τ e n ω) ω = jumpState e (YLeft (τ e n ω) ω) := by
    rintro ω (_ | _) n hmem; exacts [hY_jumpBuy ω n hmem, hY_jumpSell ω n hmem]
  have hrew_adap : ∀ e, Adapted ℱ (reward e) := by
    rintro (_ | _); exacts [adapted_fee_mul_node (G.pools h) hYLeft_adap hfeeBuy_adap gBuy,
      adapted_fee_mul_node (G.pools h) hYLeft_adap hfeeSell_adap gSell]
  have hrew_bdd : ∃ C : ℝ, ∀ e u ω, |reward e u ω| ≤ C := by
    obtain ⟨CB, hCB⟩ := bdd_fee_mul_node (G.pools h) YLeft hfeeBuy_bdd gBuy
    obtain ⟨CS, hCS⟩ := bdd_fee_mul_node (G.pools h) YLeft hfeeSell_bdd gSell
    refine ⟨max CB CS, fun e u ω ↦ ?_⟩
    rcases e with _ | _; exacts [(hCB u ω).trans (le_max_left _ _),
      (hCS u ω).trans (le_max_right _ _)]
  have hrew_lc : ∀ e ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s' ↦ reward e s' ω) (Set.Iic u) u := by
    rintro (_ | _); exacts [continuousWithinAt_fee_mul_node (G.pools h) hyLeft_lc hfeeBuy_lc gBuy,
      continuousWithinAt_fee_mul_node (G.pools h) hyLeft_lc hfeeSell_lc gSell]
  have hcum_eq : (fun ω ↦ cumFeeRevenue (G.pools h) τBuy τSell YLeft feeBuy feeSell t T ω) =
      fun ω ↦ ∑ e : Unit ⊕ Unit, ProbabilityTheory.jumpIntegralOn (τ e) (reward e) t T ω := by
    ext ω; rw [Fintype.sum_sum_type]; simp only [Finset.univ_unique, Finset.sum_singleton,
      cumFeeRevenue_apply, τ, reward, Sum.elim_inl, Sum.elim_inr, gBuy, gSell, mul_assoc]
  rw [hcum_eq]
  obtain ⟨CU₀, hCU₀⟩ := exists_bound_Icc_node V htT
    (fun y u hu ↦ (hV_deriv y u hu).continuousAt.continuousWithinAt)
  obtain ⟨CdU₀, hCdU₀⟩ := exists_bound_Icc_node dV_dt htT hdV_cont
  refine ⟨?_, fun hopt ↦ ProbabilityTheory.controlledJump_hjb_verification_eq ht htT
      hτ_adap hτ_ord hτ_disj' hr_all hYt_meas hYLeft_adap hY_const' hY_left' hY_jump'
      hV_deriv hdV_cont (fun _ _ ↦ Measurable.of_discrete) (fun _ _ ↦ Measurable.of_discrete)
      (fun _ ↦ Measurable.of_discrete) hV_term ⟨CU₀, hCU₀⟩ ⟨CdU₀, hCdU₀⟩
      hrew_adap hrew_bdd hrew_lc fun ω u hu ↦ ?_⟩
  · have hU_node_lc (f : (G.pools h).NodeIdx → (G.pools h).NodeIdx) : ∀ ω, ∀ u ∈ Set.Ioc t T,
        ContinuousWithinAt (fun s' ↦ V s' (f (YLeft s' ω))) (Set.Iic u) u :=
      continuousWithinAt_node_comp (f := fun u y ↦ V u (f y)) ht
        (fun y u hu ↦ (hV_deriv (f y) u hu).continuousAt.continuousWithinAt) hyLeft_lc
    let ΔV : Unit ⊕ Unit → ℝ → Ω → ℝ := fun e u ω ↦ V u (jumpState e (YLeft u ω)) - V u (YLeft u ω)
    have hΔV_prop (e : Unit ⊕ Unit) :=
      ProbabilityTheory.integrable_and_integral_jumpIntegralOn_eq_on_Ioc (P := μ) (H := ΔV e)
        (hτ_adap e) (hτ_ord e) (hr_all e) (fun u _ ↦
          (Measurable.of_discrete (f := fun i ↦ V u (jumpState e i)).comp (hYLeft_adap u)).sub
            (Measurable.of_discrete (f := V u).comp (hYLeft_adap u)))
        ⟨2 * max CU₀ 0, fun u hu ω ↦ (abs_sub _ _).trans ((add_le_add ((hCU₀ u ⟨hu.1.le, hu.2⟩
          _).trans (le_max_left _ _)) ((hCU₀ u ⟨hu.1.le, hu.2⟩ _).trans (le_max_left _ _))).trans_eq
          (by ring))⟩
        (fun ω u hu ↦ (hU_node_lc (jumpState e) ω u hu).sub (hU_node_lc id ω u hu)) ht htT
    have hrew_prop (e : Unit ⊕ Unit) :=
      ProbabilityTheory.integrable_and_integral_jumpIntegralOn_eq_on_Ioc (P := μ)
        (hτ_adap e) (hτ_ord e) (hr_all e) (fun u _ ↦ hrew_adap e u)
        (let ⟨C, hC⟩ := hrew_bdd; ⟨C, fun u _ ω ↦ hC e u ω⟩)
        (fun ω u hu ↦ hrew_lc e ω u ⟨ht.trans_lt hu.1, hu.2⟩) ht htT
    have hae_Y (ω : Ω) : ∀ᵐ u ∂(volume.restrict (Set.Ioc t T)), Y u ω = YLeft u ω := by
      let S_jump : Finset ℝ := Finset.univ.biUnion fun e : Unit ⊕ Unit ↦
        (Finset.range (ProbabilityTheory.epochCount (fun k ↦ τ e k ω) T)).image (fun k ↦ τ e k ω)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae
        (compl_mem_ae_iff.mpr (S_jump.finite_toSet.measure_zero volume))] with u hu hu_not
      have hmem_S (e : Unit ⊕ Unit) (n : ℕ) (hle : τ e n ω ≤ T) : τ e n ω ∈ S_jump :=
        Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr
          ((Nat.add_one_le_iff.symm.trans (ProbabilityTheory.add_one_le_epochCount_iff
            (hτ_ord e ω) n T)).mpr hle), rfl⟩⟩
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hY_left' ω u hu
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
        Metric.isOpen_iff.mp S_jump.finite_toSet.isClosed.isOpen_compl u hu_not
      let m₀ : ℝ := max t (max (u - δ₁) (u - δ₂)); let v : ℝ := (m₀ + u) / 2
      have hm_lt : m₀ < u := max_lt hu.1 (max_lt (sub_lt_self u hδ₁_pos) (sub_lt_self u hδ₂_pos))
      have hmv : m₀ < v := by dsimp [v]; linarith
      have hvu : v < u := by dsimp [v]; linarith
      refine (hY_const' ω v u ((le_max_left _ _).trans hmv.le) hvu.le hu.2 fun e n hmem ↦ ?_).trans
        (hδ₁ v (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmv) hvu)
      rcases eq_or_lt_of_le hmem.2 with heq | hlt
      · exact hu_not (Finset.mem_coe.mpr (heq ▸ hmem_S e n (heq ▸ hu.2)))
      · have hv_gt : u - δ₂ < τ e n ω :=
          ((le_max_right (u - δ₁) (u - δ₂)).trans_lt ((le_max_right t _).trans_lt hmv)).trans hmem.1
        exact hδ₂ (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]; linarith))
          (Finset.mem_coe.mpr (hmem_S e n (hmem.2.trans hu.2)))
    obtain ⟨hdV_int, hdV_path⟩ := dyadic_dV_integrable (μ := μ) (CdV := max CdU₀ 0) ht htT
      hYLeft_adap hyLeft_lc hdV_cont fun u hu i ↦ (hCdU₀ u hu i).trans (le_max_left _ _)
    have hUt_int : Integrable (fun ω ↦ V t (Y t ω)) μ := (integrable_const (max CU₀ 0)).mono'
      ((Measurable.of_discrete.comp hYt_meas).mono (ℱ.le t) le_rfl).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ (Real.norm_eq_abs _).trans_le
        ((hCU₀ t (left_mem_Icc.mpr htT) _).trans (le_max_left _ _)))
    let J (f : ℝ → Ω → ℝ) : ℝ := ∫ ω, (∫ u in Set.Ioc t T, f u ω) ∂μ
    have hdyn_int : - ∫ ω, V t (Y t ω) ∂μ = J (fun u ω ↦ dV_dt u (YLeft u ω)) +
        ((∫ ω, ProbabilityTheory.jumpIntegralOn (τ (.inl ())) (ΔV (.inl ())) t T ω ∂μ) +
          ∫ ω, ProbabilityTheory.jumpIntegralOn (τ (.inr ())) (ΔV (.inr ())) t T ω ∂μ) := by
      have hcongr := congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂μ) (funext fun ω ↦ by
        have hdyn := ProbabilityTheory.piecewiseConstant_jump_dynkin_pathwise htT
          (fun e ↦ hτ_ord e ω) (hτ_disj' ω) (hY_const' ω) (hY_left' ω) (hY_jump' ω)
          hV_deriv hdV_cont
        have hdV_eq : (∫ u in t..T, dV_dt u (Y u ω)) = ∫ u in Set.Ioc t T, dV_dt u (YLeft u ω) :=
          (intervalIntegral.integral_of_le htT).trans (setIntegral_congr_ae measurableSet_Ioc
            (((ae_restrict_iff' measurableSet_Ioc).mp (hae_Y ω)).mono fun u hu hmem ↦
              congrArg (dV_dt u) (hu hmem)))
        rw [hV_term, zero_sub, hdV_eq, Fintype.sum_sum_type] at hdyn
        simpa only [Finset.univ_unique, Finset.sum_singleton] using hdyn :
        (fun ω ↦ - V t (Y t ω)) = fun ω ↦ (∫ u in Set.Ioc t T, dV_dt u (YLeft u ω)) +
          (ProbabilityTheory.jumpIntegralOn (τ (.inl ())) (ΔV (.inl ())) t T ω +
            ProbabilityTheory.jumpIntegralOn (τ (.inr ())) (ΔV (.inr ())) t T ω))
      calc - ∫ ω, V t (Y t ω) ∂μ
          = ∫ ω, - V t (Y t ω) ∂μ := (integral_neg _).symm
        _ = ∫ ω, (∫ u in Set.Ioc t T, dV_dt u (YLeft u ω)) +
              (ProbabilityTheory.jumpIntegralOn (τ (.inl ())) (ΔV (.inl ())) t T ω +
                ProbabilityTheory.jumpIntegralOn (τ (.inr ())) (ΔV (.inr ())) t T ω) ∂μ := hcongr
        _ = (∫ ω, (∫ u in Set.Ioc t T, dV_dt u (YLeft u ω)) ∂μ) +
              ∫ ω, (ProbabilityTheory.jumpIntegralOn (τ (.inl ())) (ΔV (.inl ())) t T +
                ProbabilityTheory.jumpIntegralOn (τ (.inr ())) (ΔV (.inr ())) t T) ω ∂μ :=
            integral_add hdV_int ((hΔV_prop (.inl ())).1.add (hΔV_prop (.inr ())).1)
        _ = _ := by
            dsimp only [Pi.add_apply]
            rw [integral_add (hΔV_prop (.inl ())).1 (hΔV_prop (.inr ())).1]
    have hrew_sum :
        (∫ ω, (∑ e : Unit ⊕ Unit, ProbabilityTheory.jumpIntegralOn (τ e) (reward e) t T ω) ∂μ) =
        J (fun u ω ↦ reward (.inl ()) u ω * r (.inl ()) u ω) +
          J (fun u ω ↦ reward (.inr ()) u ω * r (.inr ()) u ω) := by
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      rw [integral_add (hrew_prop (.inl ())).1 (hrew_prop (.inr ())).1,
        (hrew_prop (.inl ())).2.2.2, (hrew_prop (.inr ())).2.2.2]
    have hcomb : J (fun u ω ↦ dV_dt u (YLeft u ω)) +
        (J (fun u ω ↦ ΔV (.inl ()) u ω * r (.inl ()) u ω) +
          J (fun u ω ↦ ΔV (.inr ()) u ω * r (.inr ()) u ω)) +
        (J (fun u ω ↦ reward (.inl ()) u ω * r (.inl ()) u ω) +
          J (fun u ω ↦ reward (.inr ()) u ω * r (.inr ()) u ω)) =
        J (fun u ω ↦ dV_dt u (YLeft u ω) + ∑ e : Unit ⊕ Unit,
          r e u ω * (V u (jumpState e (YLeft u ω)) - V u (YLeft u ω) + reward e u ω)) := by
      have hi1 := (hΔV_prop (.inl ())).2.1; have hi2 := (hΔV_prop (.inr ())).2.1
      have hj1 := (hrew_prop (.inl ())).2.1; have hj2 := (hrew_prop (.inr ())).2.1
      dsimp only [J]; rw [← integral_add hi1 hi2]
      have h12 := (integral_add hdV_int (hi1.add hi2)).symm
      have h1234 := (integral_add (hdV_int.add (hi1.add hi2)) (hj1.add hj2)).symm
      dsimp only [Pi.add_apply] at h12 h1234
      rw [h12, ← integral_add hj1 hj2, h1234]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      dsimp only
      have hp1 := (hΔV_prop (.inl ())).2.2.1 ω; have hp2 := (hΔV_prop (.inr ())).2.2.1 ω
      have hq1 := (hrew_prop (.inl ())).2.2.1 ω; have hq2 := (hrew_prop (.inr ())).2.2.1 ω
      rw [← integral_add hp1 hp2]
      have hp12 := (integral_add (hdV_path ω) (hp1.add hp2)).symm
      have hp1234 := (integral_add ((hdV_path ω).add (hp1.add hp2)) (hq1.add hq2)).symm
      dsimp only [Pi.add_apply] at hp12 hp1234
      rw [hp12, ← integral_add hq1 hq2, hp1234]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      dsimp only [Pi.add_apply, ΔV]
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]; ring
    have hnonpos : J (fun u ω ↦ dV_dt u (YLeft u ω) + ∑ e : Unit ⊕ Unit,
        r e u ω * (V u (jumpState e (YLeft u ω)) - V u (YLeft u ω) + reward e u ω)) ≤ 0 := by
      dsimp only [J]
      refine integral_nonpos fun ω ↦ setIntegral_nonpos measurableSet_Ioc fun u hu ↦ ?_
      rw [Fintype.sum_sum_type]; simp only [Finset.univ_unique, Finset.sum_singleton]
      dsimp only [r, reward, jumpState, Sum.elim_inl, Sum.elim_inr, gBuy, gSell]; rw [← add_assoc]
      exact (multiplayer_approxHJB_pointwise_rel G h s comp V dV_dt (hV_hjb u ⟨hu.1.le, hu.2⟩)
        (YLeft u ω) (feeBuy u ω) (feeSell u ω)).1
    linarith [(hΔV_prop (.inl ())).2.2.2, (hΔV_prop (.inr ())).2.2.2]
  · rw [Fintype.sum_sum_type]; simp only [Finset.univ_unique, Finset.sum_singleton]
    dsimp only [r, reward, jumpState, Sum.elim_inl, Sum.elim_inr, gBuy, gSell]; rw [← add_assoc]
    exact (multiplayer_approxHJB_pointwise_rel G h s comp V dV_dt (hV_hjb u hu)
      (YLeft u ω) (feeBuy u ω) (feeSell u ω)).2 (hopt ω u hu).1 (hopt ω u hu).2


/-- Specialization of `multiplayer_continuousTime_hjb_verification` to the explicit Cole--Hopf
value function `multiplayerApproxValue G h s u i comp cash` on `[t, G.horizon]` with arbitrary
initial cash `cash`. -/
theorem multiplayer_approxValue_hjb_verification {NPlayers : ℕ}
    {G : MultiplayerMarket NPlayers} [IsMultiplayerMarket G]
    (h : Fin NPlayers) (s : ℝ) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    {t cash : ℝ} (ht : 0 ≤ t) (htT : t ≤ G.horizon)
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τBuy τSell : ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → (G.pools h).NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ}
    (hτBuy_adap : ProbabilityTheory.IsAdaptedStoppingSeq ℱ τBuy)
    (hτSell_adap : ProbabilityTheory.IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, ProbabilityTheory.IsOrderlyJumpSeq (fun n ↦ τBuy n ω))
    (hτSell_ord : ∀ ω, ProbabilityTheory.IsOrderlyJumpSeq (fun n ↦ τSell n ω))
    (hτ_disj : ∀ ω n₁ n₂, τBuy n₁ ω ∈ Set.Ioc t G.horizon → τBuy n₁ ω ≠ τSell n₂ ω)
    (hrBuy : ProbabilityTheory.IsStochasticIntensity ℱ μ
      (ProbabilityTheory.seqCountingProcess τBuy)
      (fun u ω ↦ multiplayerBuyIntensity G h s 0 (feeBuy u ω)
        (multiplayerState h (YLeft u ω) comp)))
    (hrSell : ProbabilityTheory.IsStochasticIntensity ℱ μ
      (ProbabilityTheory.seqCountingProcess τSell)
      (fun u ω ↦ multiplayerSellIntensity G h s 0 (feeSell u ω)
        (multiplayerState h (YLeft u ω) comp)))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, 0 ≤ a → a ≤ b → b ≤ G.horizon →
      (∀ n, τBuy n ω ∉ Set.Ioc a b) → (∀ n, τSell n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc 0 G.horizon,
      ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jumpBuy : ∀ ω n, τBuy n ω ∈ Set.Ioc t G.horizon →
      Y (τBuy n ω) ω = (G.pools h).buyNextIdx (YLeft (τBuy n ω) ω))
    (hY_jumpSell : ∀ ω n, τSell n ω ∈ Set.Ioc t G.horizon →
      Y (τSell n ω) ω = (G.pools h).sellNextIdx (YLeft (τSell n ω) ω))
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 G.horizon,
      ContinuousWithinAt (fun s' ↦ feeBuy s' ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 G.horizon,
      ContinuousWithinAt (fun s' ↦ feeSell s' ω) (Set.Iic u) u) :
    (cash + ∫ ω, cumFeeRevenue (G.pools h) τBuy τSell YLeft feeBuy feeSell t G.horizon ω ∂μ ≤
      ∫ ω, multiplayerApproxValue G h s t (Y t ω) comp cash ∂μ) ∧
    ((∀ ω, ∀ u ∈ Set.Icc t G.horizon,
      feeBuy u ω = multiplayerOptBuyFee G h (YLeft u ω)
        (multiplayerApproxValue G h s u ((G.pools h).buyNextIdx (YLeft u ω)) comp cash -
          multiplayerApproxValue G h s u (YLeft u ω) comp cash) ∧
      feeSell u ω = multiplayerOptSellFee G h (YLeft u ω)
        (multiplayerApproxValue G h s u ((G.pools h).sellNextIdx (YLeft u ω)) comp cash -
          multiplayerApproxValue G h s u (YLeft u ω) comp cash)) →
      cash + ∫ ω, cumFeeRevenue (G.pools h) τBuy τSell YLeft feeBuy feeSell t G.horizon ω ∂μ =
        ∫ ω, multiplayerApproxValue G h s t (Y t ω) comp cash ∂μ) := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  have hsol := multiplayer_nash_equilibrium_theorem G h s comp
  let V (u : ℝ) (i : (G.pools h).NodeIdx) : ℝ := multiplayerApproxValue G h s u i comp 0
  let dV_dt (u : ℝ) (i : (G.pools h).NodeIdx) : ℝ := deriv (fun u' ↦ V u' i) u
  have hV_deriv : ∀ i : (G.pools h).NodeIdx, ∀ u ∈ Set.Icc t G.horizon,
      HasDerivAt (fun u' ↦ V u' i) (dV_dt u i) u := fun i u hu ↦ by
    obtain ⟨d, hd, _⟩ := hsol.2.1 u hu.2 i 0
    simpa only [V, dV_dt, hd.deriv] using hd
  have hcomp_st (j : (G.pools h).NodeIdx) :
      (fun m (hm : m ≠ h) ↦ multiplayerState h j comp m) = comp :=
    funext fun m ↦ funext fun hm ↦ multiplayerState_of_ne h j comp hm
  have hV_hjb : ∀ u ∈ Set.Icc t G.horizon, ∀ i : (G.pools h).NodeIdx,
      multiplayerApproxHJBResidual G h (dV_dt u i) (fun y' ↦ V u (y' h)) s
        (multiplayerState h i comp) = 0 := fun u hu i ↦ by
    obtain ⟨d, hd, hr⟩ := hsol.2.1 u hu.2 i 0
    rw [show dV_dt u i = d from hd.deriv]
    rw [multiplayerApproxHJBResidual_apply] at hr ⊢
    simpa only [V, update_multiplayerState_self, multiplayerState_self, hcomp_st] using hr
  have hdV_cont (i : (G.pools h).NodeIdx) :
      ContinuousOn (fun u ↦ dV_dt u i) (Set.Icc t G.horizon) := by
    have hVc (k : (G.pools h).NodeIdx) : ContinuousOn (fun u ↦ V u k) (Set.Icc t G.horizon) :=
      fun u hu ↦ (hV_deriv k u hu).continuousAt.continuousWithinAt
    let y := multiplayerState h i comp
    let fB (u : ℝ) : ℝ := if 0 < (y h).val then ((G.pools h).lamBuy / G.aggKappa h) *
      Real.exp (((G.pools h).kappaOracle * s +
        (∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).buyRateAt (y m)) -
        G.aggKappa h * (G.pools h).buyRateAt (y h)) * (G.pools h).buyDeltaAt (y h) +
        G.aggKappa h *
          (V u ((Function.update y h ((G.pools h).buyNextIdx (y h))) h) - V u (y h)) - 1) else 0
    let fS (u : ℝ) : ℝ :=
      if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ((G.pools h).lamSell / G.aggKappa h) *
      Real.exp ((G.aggKappa h * (G.pools h).sellRateAt (y h) - (G.pools h).kappaOracle * s -
        ∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).sellRateAt (y m)) *
        (G.pools h).sellDeltaAt (y h) +
        G.aggKappa h *
          (V u ((Function.update y h ((G.pools h).sellNextIdx (y h))) h) - V u (y h)) - 1) else 0
    have hfB : ContinuousOn fB (Set.Icc t G.horizon) := by
      by_cases hi : 0 < (y h).val
      · simp only [fB, ite_eq_left hi]
        exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.add (continuousOn_const.mul
            ((hVc _).sub (hVc _)))).sub continuousOn_const))
      · simp only [fB, ite_eq_right hi]; exact continuousOn_const
    have hfS : ContinuousOn fS (Set.Icc t G.horizon) := by
      by_cases hi : (y h).val < 2 * (G.pools h).reserveGrid.halfLen
      · simp only [fS, ite_eq_left hi]
        exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.add (continuousOn_const.mul
            ((hVc _).sub (hVc _)))).sub continuousOn_const))
      · simp only [fS, ite_eq_right hi]; exact continuousOn_const
    refine (hfB.add hfS).neg.congr fun u hu ↦ ?_
    have h := hV_hjb u hu i
    rw [multiplayer_approxHJB_reduced_eq] at h
    dsimp only [fB, fS, y, Pi.neg_apply, Pi.add_apply] at h ⊢
    linarith
  have hver := multiplayer_continuousTime_hjb_verification G h comp ht htT V dV_dt
    hV_deriv hdV_cont (fun i ↦ hsol.1 i 0) hV_hjb hτBuy_adap hτSell_adap hτBuy_ord hτSell_ord
    hτ_disj hrBuy hrSell hYt_meas hYLeft_adap hY_const hY_left hY_jumpBuy hY_jumpSell
    hfeeBuy_adap hfeeSell_adap hfeeBuy_bdd hfeeSell_bdd hfeeBuy_lc hfeeSell_lc
  have hint_add : ∫ ω, multiplayerApproxValue G h s t (Y t ω) comp cash ∂μ =
      cash + ∫ ω, V t (Y t ω) ∂μ := by
    have hint_V : Integrable (fun ω ↦ V t (Y t ω)) μ :=
      (integrable_const (∑ k : (G.pools h).NodeIdx, |V t k|)).mono'
        ((Measurable.of_discrete (f := V t)).comp
          (hYt_meas.mono (ℱ.le t) le_rfl)).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ (Real.norm_eq_abs _).trans_le (Finset.single_le_sum
          (fun k _ ↦ abs_nonneg (V t k)) (Finset.mem_univ (Y t ω))))
    have heq : (fun ω ↦ multiplayerApproxValue G h s t (Y t ω) comp cash) =
        fun ω ↦ cash + V t (Y t ω) := funext fun ω ↦ by
      simp only [V, multiplayerApproxValue_apply, zero_add]
    rw [heq, integral_add (integrable_const cash) hint_V, integral_const, probReal_univ, one_smul]
  exact ⟨by linarith [hver.1, hint_add], fun hopt ↦ by
    have hopt' : ∀ ω, ∀ u ∈ Set.Icc t G.horizon,
        feeBuy u ω = multiplayerOptBuyFee G h (YLeft u ω)
          (V u ((G.pools h).buyNextIdx (YLeft u ω)) - V u (YLeft u ω)) ∧
        feeSell u ω = multiplayerOptSellFee G h (YLeft u ω)
          (V u ((G.pools h).sellNextIdx (YLeft u ω)) - V u (YLeft u ω)) := fun ω u hu ↦ by
      have hcash_inv := (hsol.2.2.2 u hu.2 (YLeft u ω) cash).2.2 0
      exact ⟨(hopt ω u hu).1.trans hcash_inv.1, (hopt ω u hu).2.trans hcash_inv.2⟩
    linarith [hver.2 hopt', hint_add]⟩

end Verification

/-! ### 2. Two-Player Specialization (`Fin 2` Reduction to Duopoly) -/

section DuopolySpecialization

/-- Canonical embedding of a two-player `DuopolyMarket` into a `MultiplayerMarket 2`. -/
@[expose] def duopolyToMultiplayer (M : DuopolyMarket) : MultiplayerMarket 2 where
  horizon := M.horizon
  pools := ![M.poolA, M.poolB]
  kappaPair := fun h m ↦
    if h = m then 0 else if h = 0 then M.poolA.kappaComp else M.poolB.kappaComp
  oracleInit := M.oracleInit
  oracleVol := M.oracleVol

/-- Definitional unfolding of `duopolyToMultiplayer`. -/
theorem duopolyToMultiplayer_def (M : DuopolyMarket) :
    duopolyToMultiplayer M = ⟨M.horizon, ![M.poolA, M.poolB],
      fun h m ↦ if h = m then 0 else if h = 0 then M.poolA.kappaComp else M.poolB.kappaComp,
      M.oracleInit, M.oracleVol⟩ := rfl

/-- Evaluation of `duopolyToMultiplayer` pools at player `0` (`A`). -/
@[simp, grind =] theorem duopolyToMultiplayer_pools_zero (M : DuopolyMarket) :
    (duopolyToMultiplayer M).pools 0 = M.poolA := rfl

/-- Evaluation of `duopolyToMultiplayer` pools at player `1` (`B`). -/
@[simp, grind =] theorem duopolyToMultiplayer_pools_one (M : DuopolyMarket) :
    (duopolyToMultiplayer M).pools 1 = M.poolB := rfl

/-- A valid `DuopolyMarket` embeds as a valid `MultiplayerMarket 2`. -/
theorem isMultiplayerMarket_duopolyToMultiplayer (M : DuopolyMarket) [IsDuopolyMarket M] :
    IsMultiplayerMarket (duopolyToMultiplayer M) where
  horizon_pos := IsDuopolyMarket.horizon_pos
  pools_ok h := by fin_cases h; exacts [IsDuopolyMarket.poolA_ok, IsDuopolyMarket.poolB_ok]
  kappaPair_pos h m hm := by
    fin_cases h <;> fin_cases m <;> dsimp only [duopolyToMultiplayer, Fin.zero_eta, Fin.mk_one]
    · exact absurd rfl hm
    · exact (IsDuopolyMarket.poolA_ok (M := M)).kappaComp_pos
    · exact (IsDuopolyMarket.poolB_ok (M := M)).kappaComp_pos
    · exact absurd rfl hm

/-- For `NPlayers = 2`, the multi-player `aggKappa`, controlled intensities, and Cole--Hopf
weights and values of `duopolyToMultiplayer M` coincide identically with the duopoly formulas. -/
theorem multiplayer_finTwo_eq_duopoly (M : DuopolyMarket) (s t ζ fee : ℝ)
    (i : M.poolA.NodeIdx) (j : M.poolB.NodeIdx) (cash : ℝ) :
    let G := duopolyToMultiplayer M
    let y : ∀ m : Fin 2, (G.pools m).NodeIdx := fun m ↦ match m with | 0 => i | 1 => j
    let compA : ∀ m : Fin 2, m ≠ 0 → (G.pools m).NodeIdx := fun m _ ↦ y m
    let _compB : ∀ m : Fin 2, m ≠ 1 → (G.pools m).NodeIdx := fun m _ ↦ y m
    G.aggKappa 0 = M.poolA.aggKappa ∧ G.aggKappa 1 = M.poolB.aggKappa ∧
    multiplayerBuyIntensity G 0 s ζ fee y = controlledBuyIntensity M.poolA M.poolB s ζ fee i j ∧
    multiplayerSellIntensity G 0 s ζ fee y = controlledSellIntensity M.poolA M.poolB s ζ fee i j ∧
    multiplayerBuyIntensity G 1 s ζ fee y = controlledBuyIntensity M.poolB M.poolA s ζ fee j i ∧
    multiplayerSellIntensity G 1 s ζ fee y = controlledSellIntensity M.poolB M.poolA s ζ fee j i ∧
    (let genUpA : Fin (2 * M.poolA.reserveGrid.halfLen) → ℝ := fun r ↦
        M.poolA.lamSell * Real.exp ((M.poolA.aggKappa * M.poolA.sellRateAt r.castSucc -
          M.poolA.kappaOracle * s - M.poolA.kappaComp * M.poolB.sellRateAt j) *
          M.poolA.sellDeltaAt r.castSucc - 1)
      let genDnA : Fin (2 * M.poolA.reserveGrid.halfLen) → ℝ := fun r ↦
        M.poolA.lamBuy * Real.exp ((M.poolA.kappaOracle * s +
          M.poolA.kappaComp * M.poolB.buyRateAt j -
          M.poolA.aggKappa * M.poolA.buyRateAt r.succ) * M.poolA.buyDeltaAt r.succ - 1)
      multiplayerApproxWeight G 0 s t i compA = duopolyApproxWeightA M s t i j ∧
      multiplayerApproxValue G 0 s t i compA cash = duopolyApproxValueA M s t i j cash ∧
      multiplayerApproxWeight G 0 s t i compA =
        (NormedSpace.exp ((M.horizon - t) • Matrix.tridiagGenerator genUpA genDnA) *ᵥ
          (fun _ ↦ 1)) i ∧
      multiplayerApproxValue G 0 s t i compA cash =
        Real.coleHopfLogValue M.poolA.aggKappa
          ((NormedSpace.exp ((M.horizon - t) • Matrix.tridiagGenerator genUpA genDnA) *ᵥ
            (fun _ ↦ 1)) i) cash) := by
  intro G y compA _compB
  have hE0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have hE1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  have hK0 : G.aggKappa 0 = M.poolA.aggKappa := (MultiplayerMarket.aggKappa_apply G 0).trans
    (by rw [hE0, Finset.sum_singleton, DexPool.aggKappa_apply]; rfl)
  have hK1 : G.aggKappa 1 = M.poolB.aggKappa := (MultiplayerMarket.aggKappa_apply G 1).trans
    (by rw [hE1, Finset.sum_singleton, DexPool.aggKappa_apply]; rfl)
  refine ⟨hK0, hK1,
    (multiplayerBuyIntensity_apply _ _ _ _ _ _).trans
      (by rw [hE0, Finset.sum_singleton, controlledBuyIntensity_apply]; rfl),
    (multiplayerSellIntensity_apply _ _ _ _ _ _).trans
      (by rw [hE0, Finset.sum_singleton, controlledSellIntensity_apply]; rfl),
    (multiplayerBuyIntensity_apply _ _ _ _ _ _).trans
      (by rw [hE1, Finset.sum_singleton, controlledBuyIntensity_apply]; rfl),
    (multiplayerSellIntensity_apply _ _ _ _ _ _).trans
      (by rw [hE1, Finset.sum_singleton, controlledSellIntensity_apply]; rfl), ?_⟩
  · intro genUpA genDnA
    have hUp : multiplayerGenUp G 0 s compA = genUpA := by
      ext r; rw [multiplayerGenUp_apply, hE0, Finset.sum_singleton,
        dite_eq_left (by decide : (1 : Fin 2) ≠ 0), hK0]; rfl
    have hDn : multiplayerGenDn G 0 s compA = genDnA := by
      ext r; rw [multiplayerGenDn_apply, hE0, Finset.sum_singleton,
        dite_eq_left (by decide : (1 : Fin 2) ≠ 0), hK0]; rfl
    have hw : multiplayerApproxWeight G 0 s t i compA =
        (NormedSpace.exp ((M.horizon - t) • Matrix.tridiagGenerator genUpA genDnA) *ᵥ
          (fun _ ↦ 1)) i :=
      (multiplayerApproxWeight_apply G 0 s t i compA).trans (by rw [hUp, hDn]; rfl)
    have hdv : multiplayerApproxValue G 0 s t i compA cash =
        Real.coleHopfLogValue M.poolA.aggKappa
          ((NormedSpace.exp ((M.horizon - t) • Matrix.tridiagGenerator genUpA genDnA) *ᵥ
            (fun _ ↦ 1)) i) cash :=
      (multiplayerApproxValue_apply G 0 s t i compA cash).trans
        (by rw [Real.coleHopfLogValue_apply, hK0, hw])
    exact ⟨hw.trans rfl, hdv.trans rfl, hw, hdv⟩

end DuopolySpecialization


end Papers.arxiv_2603_09669

end
