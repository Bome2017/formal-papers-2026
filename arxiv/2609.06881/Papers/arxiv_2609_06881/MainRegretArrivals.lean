module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.EpisodeTermination

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Episode Arrival Integrability, Conditional Moment Bounds, and Uniform Second Moment

Establishes first- and second-moment bounds and square-integrability for customer arrivals during
both exploitation-only and forced-exploration episodes of $\mathrm{LASED}$ with exploration
threshold schedule $\alpha(k) = \lceil \ln(k + 1)^4 \rceil$, proves a uniform $L^2$ upper bound
$c_4$ across all episodes $k \ge 1$, and derives the conditional expectation bounds given both
the episode filtration $\mathcal{F}_{k-1}$ and $\sigma(\bar{r}_k)$ for `arXiv:2609.06881v1`,
verified under standard Lean axioms.

## Main declarations

`alphaThresh_one`, `singleEpisodeArrivals_integrable_and_moments`,
`integrable_episodeArrivals_and_sq`, `uniform_episodeArrivals_sq_bound`,
`lem_bnd_arrivals_episode_filtration`, `lem_bnd_arrivals_episode`.

## Source correspondence

* `\label{lem:bnd_arrivals_episode}` (`ProofOutline.tex`, `Appendix.tex`,
  `Appendix_RegretUB.tex`): `alphaThresh_one`, `singleEpisodeArrivals_integrable_and_moments`,
  `integrable_episodeArrivals_and_sq`, `uniform_episodeArrivals_sq_bound`,
  `lem_bnd_arrivals_episode_filtration`, `lem_bnd_arrivals_episode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Deterministic exploration arrival cap and measurability helpers -/

/-- Exact value $\alpha(1) = \lceil \ln(2)^4 \rceil = 1$ at episode $k = 1$. -/
lemma alphaThresh_one : alphaThresh 1 = 1 := by
  have hpos : 1 ≤ alphaThresh 1 := alphaThresh_pos le_rfl
  have hle : alphaThresh 1 ≤ 1 := by
    rw [alphaThresh_def, Nat.ceil_le]
    have hlog2 : Real.log ((1 : ℕ) + 1) ≤ 1 := by
      have hlt : ((1 : ℕ) : ℝ) + 1 < Real.exp 1 := by norm_num; linarith [Real.exp_one_gt_d9]
      exact (Real.log_lt_log (by positivity) hlt).le.trans_eq (Real.log_exp 1)
    have h0 : 0 ≤ Real.log ((1 : ℕ) + 1) := Real.log_nonneg (by norm_num)
    exact_mod_cast pow_le_one₀ h0 hlog2
  omega

private lemma forcedExploration_arrivals_le {st : LasedSummary} {k : ℕ} (hk : 1 ≤ k)
    (hprev : 2 ≤ k → alphaThresh (k - 1) ≤ min st.N₁ st.N₂) :
    max (alphaThresh k - st.N₁) 1 ≤ 7 ∧ max (alphaThresh k - st.N₂) 1 ≤ 7 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [alphaThresh_one]; refine ⟨?_, ?_⟩ <;> omega
  · have hsub := alphaThresh_sub_le_six k
    have hk2' : 2 ≤ k := hk2
    simp only [hk2', ↓reduceIte] at hsub
    have hk_le : alphaThresh k ≤ alphaThresh (k - 1) + 6 := by
      exact_mod_cast (show (alphaThresh k : ℝ) ≤ (alphaThresh (k - 1) : ℝ) + 6 by linarith)
    obtain ⟨h1, h2⟩ := le_min_iff.mp (hprev hk2)
    exact ⟨by omega, by omega⟩

private lemma measurable_nat_ceil : Measurable (Nat.ceil : ℝ → ℕ) := by
  intro S _
  rw [show (Nat.ceil : ℝ → ℕ) ⁻¹' S = ⋃ n ∈ S, (Nat.ceil : ℝ → ℕ) ⁻¹' {n} by ext x; simp]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · convert measurableSet_Iic (a := (0 : ℝ)) using 1
    ext x; simp
  · convert measurableSet_Ioc (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ)) using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_Ioc]
    constructor
    · intro h
      have h1 : (n - 1 : ℕ) < Nat.ceil x := by omega
      rw [Nat.lt_ceil] at h1
      have h2 : Nat.ceil x ≤ n := h.le
      rw [Nat.ceil_le] at h2
      exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩
      have hlt : n - 1 < Nat.ceil x := Nat.lt_ceil.mpr h1
      have hle : Nat.ceil x ≤ n := Nat.ceil_le.mpr h2
      omega

private lemma measurable_betaBound (lam μ₁ μ₂ : ℝ) (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (q : ℕ × ℕ) :
    Measurable fun r : ℝ ↦ betaBound lam μ₁ μ₂ r q := by
  have hm_a : Measurable fun r : ℝ ↦ (driftConstA lam μ₁ μ₂ r)⁻¹ :=
    (((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_id.min continuous_const))).mul continuous_const :
        Continuous (driftConstA lam μ₁ μ₂)).measurable).inv
  have hm_phi : Measurable fun r : ℝ ↦ Real.sqrt (lyapunovPhi r q) := by
    have hp : Measurable fun r : ℝ ↦ lyapunovPhi r q :=
      (measurable_id.mul measurable_const).add measurable_const
    exact hp.sqrt
  have hm_inv_max : Measurable fun r : ℝ ↦ max (1 / r) 1 :=
    (measurable_const.div measurable_id).max measurable_const
  have hm_kap : Measurable fun r : ℝ ↦ kappaBound lam μ₁ μ₂ r :=
    ((((continuous_const.mul (continuous_id.max continuous_const)).mul
      continuous_const).const_mul 4).div_const _ :
        Continuous (kappaBound lam μ₁ μ₂)).measurable
  have hm_p : Measurable fun r : ℝ ↦ (emptyProbP lam μ₁ μ₂ r)⁻¹ := by
    have hc_pos : 0 < min μ₁ μ₂ / (lam + min μ₁ μ₂) := by
      have hm := lt_min hμ₁ hμ₂; positivity
    have heq : (fun r : ℝ ↦ (emptyProbP lam μ₁ μ₂ r)⁻¹) =
        fun r ↦ (Real.exp (Real.log (min μ₁ μ₂ / (lam + min μ₁ μ₂)) *
          (kappaBound lam μ₁ μ₂ r * max (1 / r) 1)))⁻¹ :=
      funext fun r ↦ congrArg Inv.inv (Real.rpow_def_of_pos hc_pos _)
    rw [heq]
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hm_kap.mul hm_inv_max))).inv
  have hm_ell : Measurable fun r : ℝ ↦ hitStepEll lam μ₁ μ₂ r := by
    have hm_c : Measurable fun r : ℝ ↦
        (⌈max (1 / r) 1 * kappaBound lam μ₁ μ₂ r⌉₊ : ℝ) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_nat_ceil.comp (hm_inv_max.mul hm_kap))
    exact hm_c.div measurable_const
  have hm_xi : Measurable fun r : ℝ ↦ boundaryXi lam μ₁ μ₂ r := by
    have hm_m : Measurable fun r : ℝ ↦ max r 1 := measurable_id.max measurable_const
    exact ((hm_inv_max.mul ((hm_kap.add hm_m).pow_const 2)).add hm_kap).add hm_m
  exact ((measurable_const.mul hm_a).mul hm_phi).add
    (hm_p.mul (((measurable_const.mul hm_ell).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hm_ell))).add
      ((measurable_const.mul hm_a).mul hm_xi.sqrt)))

private lemma measurable_gammaBound (lam μ₁ μ₂ : ℝ) (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (q : ℕ × ℕ) :
    Measurable fun r : ℝ ↦ gammaBound lam μ₁ μ₂ r q := by
  have hm_a2 : Measurable fun r : ℝ ↦ (driftConstA lam μ₁ μ₂ r)⁻¹ ^ 2 :=
    ((((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_id.min continuous_const))).mul continuous_const :
        Continuous (driftConstA lam μ₁ μ₂)).measurable).inv).pow_const 2
  have hm_phi : Measurable fun r : ℝ ↦ lyapunovPhi r q :=
    (measurable_id.mul measurable_const).add measurable_const
  have hm_inv_max : Measurable fun r : ℝ ↦ max (1 / r) 1 :=
    (measurable_const.div measurable_id).max measurable_const
  have hm_kap : Measurable fun r : ℝ ↦ kappaBound lam μ₁ μ₂ r :=
    ((((continuous_const.mul (continuous_id.max continuous_const)).mul
      continuous_const).const_mul 4).div_const _ :
        Continuous (kappaBound lam μ₁ μ₂)).measurable
  have hm_p2 : Measurable fun r : ℝ ↦ (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2 := by
    have hc_pos : 0 < min μ₁ μ₂ / (lam + min μ₁ μ₂) := by
      have hm := lt_min hμ₁ hμ₂; positivity
    have heq : (fun r : ℝ ↦ (emptyProbP lam μ₁ μ₂ r)⁻¹ ^ 2) =
        fun r ↦ (Real.exp (Real.log (min μ₁ μ₂ / (lam + min μ₁ μ₂)) *
          (kappaBound lam μ₁ μ₂ r * max (1 / r) 1)))⁻¹ ^ 2 :=
      funext fun r ↦ congrArg (fun x ↦ x⁻¹ ^ 2) (Real.rpow_def_of_pos hc_pos _)
    rw [heq]
    exact ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (hm_kap.mul hm_inv_max))).inv).pow_const 2
  have hm_ell : Measurable fun r : ℝ ↦ hitStepEll lam μ₁ μ₂ r := by
    have hm_c : Measurable fun r : ℝ ↦
        (⌈max (1 / r) 1 * kappaBound lam μ₁ μ₂ r⌉₊ : ℝ) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_nat_ceil.comp (hm_inv_max.mul hm_kap))
    exact hm_c.div measurable_const
  have hm_xi : Measurable fun r : ℝ ↦ boundaryXi lam μ₁ μ₂ r := by
    have hm_m : Measurable fun r : ℝ ↦ max r 1 := measurable_id.max measurable_const
    exact ((hm_inv_max.mul ((hm_kap.add hm_m).pow_const 2)).add hm_kap).add hm_m
  exact ((measurable_const.mul hm_a2).mul hm_phi).add
    ((measurable_const.mul hm_p2).mul
      (((measurable_const.mul (hm_ell.pow_const 2)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hm_ell))).add
        ((measurable_const.mul hm_a2).mul hm_xi)))

private lemma betaBound_nonneg {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    0 ≤ betaBound lam μ₁ μ₂ r q :=
  (integral_nonneg fun _ ↦ NNReal.coe_nonneg _).trans
    (lem_E_B_bnd hlam hμ₁ hμ₂ hstab hr q).2.2.2.1

private lemma gammaBound_nonneg {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    0 ≤ gammaBound lam μ₁ μ₂ r q :=
  (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (lem_E_B_bnd hlam hμ₁ hμ₂ hstab hr q).2.2.2.2

private lemma iSup_epochFiltration_eq :
    (⨆ n : ℕ, epochFiltration n) = (inferInstance : MeasurableSpace SystemSample) := by
  refine le_antisymm (iSup_le epochFiltration.le) ?_
  have h1 : Measurable[⨆ n : ℕ, epochFiltration n] (Prod.fst : SystemSample → ℕ → ℝ≥0) := by
    rw [show (Prod.fst : SystemSample → ℕ → ℝ≥0) = fun ω n ↦ epochDelta n ω from
      funext fun ω ↦ funext fun n ↦ (epochDelta_apply n ω).symm]
    exact (@measurable_pi_iff SystemSample ℕ (fun _ ↦ ℝ≥0)
      (⨆ n : ℕ, epochFiltration n) _ _).mpr fun n ↦
        (measurable_epochDelta_epochFiltration n).mono (le_iSup epochFiltration (n + 1)) le_rfl
  have h2 : Measurable[⨆ n : ℕ, epochFiltration n] (Prod.snd : SystemSample → ℕ → EventMark) := by
    rw [show (Prod.snd : SystemSample → ℕ → EventMark) = fun ω n ↦ epochMark n ω from
      funext fun ω ↦ funext fun n ↦ (epochMark_apply n ω).symm]
    exact (@measurable_pi_iff SystemSample ℕ (fun _ ↦ EventMark)
      (⨆ n : ℕ, epochFiltration n) _ _).mpr fun n ↦
        (measurable_epochMark_epochFiltration n).mono (le_iSup epochFiltration (n + 1)) le_rfl
  have hid : Measurable[⨆ n : ℕ, epochFiltration n,
      (inferInstance : MeasurableSpace SystemSample)] id := h1.prodMk h2
  simpa only [MeasurableSpace.comap_id] using hid.comap_le

private lemma measurable_stoppingTime_untopD
    {τ : SystemSample → WithTop ℕ} (hτ : IsStoppingTime epochFiltration τ) :
    Measurable (fun ω ↦ (τ ω).untopD 0) := by
  have hτ_m : Measurable τ := fun S _ ↦ by
    rw [show τ ⁻¹' S = ⋃ e ∈ S, {ω | τ ω = e} by ext ω; simp]
    refine MeasurableSet.iUnion fun e ↦ MeasurableSet.iUnion fun _ ↦ ?_
    cases e with
    | top => exact hτ.measurableSet_eq_top
    | coe n => exact epochFiltration.le n _ (hτ.measurableSet_eq_of_countable n)
  exact (measurable_of_countable (fun w : WithTop ℕ ↦ w.untopD 0)).comp hτ_m

private lemma measurableSet_forcedExpl_q_eq (st : LasedSummary) (a : ℕ) (z : ℕ × ℕ) :
    MeasurableSet[(isStoppingTime_forcedExplEndEpoch st a).measurableSpace]
      {ω | (singleEpisodeRun st a ((forcedExplEndEpoch st a ω).untopD 0) ω).q = z} := by
  let τ := forcedExplEndEpoch st a
  have hτ := isStoppingTime_forcedExplEndEpoch st a
  rw [IsStoppingTime.measurableSet, iSup_epochFiltration_eq]
  refine ⟨?_, fun n ↦ ?_⟩
  · have hq : Measurable fun ω ↦ (singleEpisodeRun st a ((τ ω).untopD 0) ω).q := by
      have hm_n : ∀ m : ℕ, Measurable fun ω ↦ (singleEpisodeRun st a m ω).q := fun m ↦
        ((measurable_fst.comp (measurable_snd.comp
          (adapted_singleEpisodeRun_discrete st a m))).mono (epochFiltration.le m) le_rfl)
      have hτ_u := measurable_stoppingTime_untopD hτ
      intro S _
      rw [show (fun ω ↦ (singleEpisodeRun st a ((τ ω).untopD 0) ω).q) ⁻¹' S =
          ⋃ m : ℕ, {ω | (τ ω).untopD 0 = m} ∩
            (fun ω ↦ (singleEpisodeRun st a m ω).q) ⁻¹' S by ext ω; simp]
      exact MeasurableSet.iUnion fun m ↦
        (hτ_u (measurableSet_singleton m)).inter (hm_n m .of_discrete)
    exact hq (measurableSet_singleton z)
  · have heq : {ω | (singleEpisodeRun st a ((τ ω).untopD 0) ω).q = z} ∩
        {ω | τ ω ≤ WithTop.some n} =
        ⋃ m ∈ Finset.Iic n, ({ω | τ ω = WithTop.some m} ∩
          {ω | (singleEpisodeRun st a m ω).q = z}) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_Iic, exists_prop]
      constructor
      · intro ⟨hq, hle⟩
        have hne : τ ω ≠ ⊤ := fun ht ↦ by rw [ht] at hle; exact WithTop.not_top_le_coe n hle
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
        have hm_le : m ≤ n := WithTop.coe_le_coe.mp (hm.symm ▸ hle)
        refine ⟨m, hm_le, hm.symm, ?_⟩
        rwa [← hm, WithTop.untopD_coe] at hq
      · rintro ⟨m, hm_le, hm, hq⟩
        refine ⟨?_, ?_⟩
        · rwa [hm, WithTop.untopD_coe]
        · rw [hm, WithTop.coe_le_coe]; exact hm_le
    dsimp only [τ] at heq
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
    have hm_le : m ≤ n := Finset.mem_Iic.mp hm
    refine (epochFiltration.mono hm_le _ (hτ.measurableSet_eq_of_countable m)).inter ?_
    exact (epochFiltration.mono hm_le) _
      ((measurable_fst.comp (measurable_snd.comp
        (adapted_singleEpisodeRun_discrete st a m))) (measurableSet_singleton z))

private lemma map_stoppedShiftSample_restrict_eq {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ) {A : Set SystemSample}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((systemMeasure lam μ₁ μ₂).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) =
      systemMeasure lam μ₁ μ₂ (A ∩ {ω | τ ω ≠ ⊤}) • systemMeasure lam μ₁ μ₂ := by
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_stoppedShiftSample hτ) hB,
    Measure.restrict_apply (measurable_stoppedShiftSample hτ hB), Set.inter_comm,
    measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ hA hB, smul_apply, smul_eq_mul]

private lemma integral_indicator_stoppedShiftSample {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {τ : SystemSample → WithTop ℕ}
    (hτ : IsStoppingTime epochFiltration τ) {A : Set SystemSample}
    (hA : MeasurableSet[hτ.measurableSpace] A) {f : SystemSample → ℝ}
    (hf_int : Integrable f (systemMeasure lam μ₁ μ₂)) :
    Integrable ((A ∩ {ω | τ ω ≠ ⊤}).indicator
        (fun ω ↦ f (shiftSample ((τ ω).untopD 0) ω))) (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator
          (fun ω ↦ f (shiftSample ((τ ω).untopD 0) ω)) ω ∂(systemMeasure lam μ₁ μ₂) =
        (systemMeasure lam μ₁ μ₂).real (A ∩ {ω | τ ω ≠ ⊤}) *
          ∫ ω, f ω ∂(systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let E := A ∩ {ω | τ ω ≠ ⊤}
  let sh : SystemSample → SystemSample := fun ω ↦ shiftSample ((τ ω).untopD 0) ω
  have hE_m : MeasurableSet E := (hτ.measurableSpace_le _ hA).inter hτ.measurableSet_eq_top.compl
  have hmap := map_stoppedShiftSample_restrict_eq hlam hμ₁ hμ₂ hτ hA
  have hf_map_int : Integrable f ((P.restrict E).map sh) := by
    rw [hmap]; exact hf_int.smul_measure (measure_ne_top P E)
  have hf_on : IntegrableOn (f ∘ sh) E P :=
    (integrable_map_measure hf_map_int.aestronglyMeasurable
      (measurable_stoppedShiftSample hτ).aemeasurable).mp hf_map_int
  refine ⟨(integrable_indicator_iff hE_m).mpr hf_on, ?_⟩
  rw [integral_indicator hE_m]
  change ∫ ω in E, f (sh ω) ∂P = P.real E * ∫ ω, f ω ∂P
  rw [← integral_map (measurable_stoppedShiftSample hτ).aemeasurable
      hf_map_int.aestronglyMeasurable, hmap, integral_smul_measure, smul_eq_mul, measureReal_def]

private lemma finset_sum_indicator_eq_of_mem {α : Type*} (s : Finset α)
    {D : α → Set SystemSample} (hdisj : PairwiseDisjoint (s : Set α) D)
    (F : α → SystemSample → ℝ) {a : α} {ω : SystemSample} (ha : a ∈ s) (hω : ω ∈ D a) :
    ∑ x ∈ s, (D x).indicator (F x) ω = F a ω := by
  rw [Finset.sum_eq_single a (fun x hx hxa ↦
    Set.indicator_of_notMem ((hdisj hx ha hxa).notMem_of_mem_right hω) (F x))
    (fun hna ↦ absurd ha hna), Set.indicator_of_mem hω]

private lemma indicator_sum_sq {ι : Type*} (s : Finset ι) (D : ι → Set SystemSample)
    (hdisj : PairwiseDisjoint (s : Set ι) D) (F : ι → SystemSample → ℝ) (ω : SystemSample) :
    (∑ i ∈ s, (D i).indicator (F i) ω) ^ 2 =
      ∑ i ∈ s, (D i).indicator (fun ω' ↦ F i ω' ^ 2) ω := by
  classical
  by_cases hex : ∃ i ∈ s, ω ∈ D i
  · obtain ⟨i, hi, hωi⟩ := hex
    rw [finset_sum_indicator_eq_of_mem s hdisj F hi hωi,
      finset_sum_indicator_eq_of_mem s hdisj (fun j ω' ↦ F j ω' ^ 2) hi hωi]
  · push Not at hex
    rw [Finset.sum_eq_zero (fun j hj ↦ Set.indicator_of_notMem (hex j hj) (F j)),
      Finset.sum_eq_zero (fun j hj ↦ Set.indicator_of_notMem (hex j hj) (fun ω' ↦ F j ω' ^ 2)),
      sq, mul_zero]

/-! ### 2. Single-episode arrival integrability and moment bounds -/

private lemma sedBusyArrivals_moments {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) (q : ℕ × ℕ) :
    let P := systemMeasure lam μ₁ μ₂
    let A : SystemSample → ℝ :=
      fun ω ↦ (epochArrivals ((sedEpochEntrance r q {(0, 0)} ω).untopD 0) ω : ℝ)
    Integrable A P ∧ Integrable (fun ω ↦ A ω ^ 2) P ∧
      (∫ ω, A ω ∂P ≤ lam * betaBound lam μ₁ μ₂ r q) ∧
      (∫ ω, A ω ^ 2 ∂P ≤ 2 * lam * betaBound lam μ₁ μ₂ r q +
        2 * lam ^ 2 * gammaBound lam μ₁ μ₂ r q) := by
  intro P A
  let τ := sedEpochEntrance r q {(0, 0)}
  have hτ := isStoppingTime_sedEpochEntrance r q {(0, 0)}
  have hτ_fin := ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr q
  obtain ⟨-, hT0_int, hT0_sq, hT0_b1, hT0_b2⟩ := lem_E_B_bnd hlam hμ₁ hμ₂ hstab hr q
  let T : SystemSample → ℝ := fun ω ↦ (epochTime ((τ ω).untopD 0) ω : ℝ)
  let T0 : SystemSample → ℝ :=
    fun ω ↦ (((sedEntranceTime r q {(0, 0)} ω).untopD 0 : ℝ≥0) : ℝ)
  have hT_eq : T =ᵐ[P] T0 := by
    filter_upwards [ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂, hτ_fin] with ω ⟨hpos, hω⟩ hfin
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hEnt := (sedEntranceTime_eq_epochTime_of_sedEpochEntrance_eq r q {(0, 0)}
      hpos hω hn.symm).1
    dsimp only [T, T0, τ]
    rw [← hn, hEnt, WithTop.untopD_coe, WithTop.untopD_coe]
  have hT_int : Integrable T P := hT0_int.congr hT_eq.symm
  have hT_sq : Integrable (fun ω ↦ T ω ^ 2) P :=
    hT0_sq.congr (hT_eq.symm.mono fun _ h ↦ congrArg (· ^ 2) h)
  have hA_int := integrable_stopped_epochArrivals hlam hμ₁ hμ₂ hτ hτ_fin hT_int
  have hA_sq := integrable_stopped_epochArrivals_sq hlam hμ₁ hμ₂ hτ hτ_fin hT_sq
  have hA_eq := integral_stopped_epochArrivals hlam hμ₁ hμ₂ hτ hτ_fin hT_int
  have hA_le := integral_stopped_epochArrivals_sq_le hlam hμ₁ hμ₂ hτ hτ_fin hT_sq
  have hT0_1 : ∫ ω, T ω ∂P = ∫ ω, T0 ω ∂P := integral_congr_ae hT_eq
  have hT0_2 : ∫ ω, T ω ^ 2 ∂P = ∫ ω, T0 ω ^ 2 ∂P :=
    integral_congr_ae (hT_eq.mono fun _ h ↦ congrArg (· ^ 2) h)
  dsimp only [T0] at hT0_1 hT0_2
  rw [hT0_1] at hA_eq hA_le
  rw [hT0_2] at hA_le
  refine ⟨hA_int, hA_sq, ?_, ?_⟩
  · exact hA_eq.le.trans (mul_le_mul_of_nonneg_left hT0_b1 hlam.le)
  · exact hA_le.trans (add_le_add (mul_le_mul_of_nonneg_left hT0_b1 (by positivity))
      (mul_le_mul_of_nonneg_left hT0_b2 (by positivity)))

private lemma singleEpisodeArrivals_exploitOnly_moments {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (st : LasedSummary)
    (hr : 0 < st.rBar) {a : ℕ} (hexpl : a ≤ min st.N₁ st.N₂) :
    let P := systemMeasure lam μ₁ μ₂
    Integrable (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ)) P ∧
      Integrable (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ) ^ 2) P ∧
      (∫ ω, (singleEpisodeArrivals st a ω : ℝ) ∂P ≤
        14 + lam * betaBound lam μ₁ μ₂ st.rBar (7, 7)) ∧
      (∫ ω, (singleEpisodeArrivals st a ω : ℝ) ^ 2 ∂P ≤
        196 + 30 * lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) +
          2 * lam ^ 2 * gammaBound lam μ₁ μ₂ st.rBar (7, 7)) := by
  intro P
  let q₁ := sedFirstArrivalState st.rBar
  have hq₁_eq : routeArrival (sedDecision st.rBar (0, 0)) (0, 0) = q₁ := by
    dsimp only [q₁]; rw [sedFirstArrivalState_def]; cases sedDecision st.rBar (0, 0) <;> rfl
  have hq₁_le : q₁.1 ≤ 7 ∧ q₁.2 ≤ 7 := by
    dsimp only [q₁]; rw [sedFirstArrivalState_eq_ite]; split_ifs <;> simp
  let τ_arr : SystemSample → WithTop ℕ := fun ω ↦ sedFirstArrivalEpoch ω + 1
  have hτ_fin : ∀ᵐ ω ∂P, τ_arr ω ≠ ⊤ := by
    filter_upwards [ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂] with ω hfin
    obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp hfin
    dsimp only [τ_arr]; rw [← hm₀]; exact WithTop.coe_ne_top
  have hmp := measurePreserving_stoppedShiftSample hlam hμ₁ hμ₂
    isStoppingTime_sedFirstArrivalEpoch_add_one hτ_fin
  let A' : SystemSample → ℝ :=
    fun ω' ↦ (epochArrivals ((sedEpochEntrance st.rBar q₁ {(0, 0)} ω').untopD 0) ω' : ℝ)
  obtain ⟨hA'_int, hA'_sq, hA'_1, hA'_2⟩ :=
    sedBusyArrivals_moments hlam hμ₁ hμ₂ hstab hr q₁
  let G : SystemSample → ℝ := fun ω ↦ A' (shiftSample ((τ_arr ω).untopD 0) ω)
  have hG_int : Integrable G P := hmp.integrable_comp_of_integrable hA'_int
  have hG_sq : Integrable (fun ω ↦ G ω ^ 2) P := hmp.integrable_comp_of_integrable hA'_sq
  have hG_int_eq : ∫ ω, G ω ∂P = ∫ ω', A' ω' ∂P := by
    change ∫ ω, A' (shiftSample ((τ_arr ω).untopD 0) ω) ∂P = ∫ ω', A' ω' ∂P
    dsimp only [τ_arr]
    rw [← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hA'_int.aestronglyMeasurable), hmp.map_eq]
  have hG_sq_eq : ∫ ω, G ω ^ 2 ∂P = ∫ ω', A' ω' ^ 2 ∂P := by
    let f2 : SystemSample → ℝ := fun ω' ↦ A' ω' ^ 2
    change ∫ ω, f2 (shiftSample ((τ_arr ω).untopD 0) ω) ∂P = ∫ ω', f2 ω' ∂P
    dsimp only [τ_arr]
    rw [← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hA'_sq.aestronglyMeasurable), hmp.map_eq]
  have hae_ret := hmp.quasiMeasurePreserving.ae
    (ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr q₁)
  have hae_eq : (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ)) =ᵐ[P] fun ω ↦ 1 + G ω := by
    filter_upwards [ae_sedFirstArrivalEpoch_ne_top hlam hμ₁ hμ₂, hae_ret] with ω hfin hret
    obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hτ_eq : (τ_arr ω).untopD 0 = m₀ + 1 := by
      dsimp only [τ_arr]; rw [← hm₀]; rfl
    rw [hτ_eq] at hret
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hret
    have hm₀' : hittingAfter epochMark {EventMark.arrival} 0 ω = (m₀ : WithTop ℕ) := by
      rw [← sedFirstArrivalEpoch_apply, ← hm₀, Nat.cast_withTop]
    have hdec := (singleEpisodeRun_after_firstArrival_of_exploitOnly hexpl ω).2 m₀ hm₀'
    have hch : exploitChain st.rBar q₁ = sedEpochChain st.rBar q₁ := by
      ext n ω' : 2; exact exploitChain_eq_sedEpochChain st.rBar q₁ n ω'
    have hend : singleEpisodeEndEpoch st a ω = ((m₀ + 1 + u : ℕ) : WithTop ℕ) := by
      have h1 := hdec.2.2
      rw [hq₁_eq, hch, ← sedEpochEntrance_apply, ← hu] at h1
      exact h1.trans (by rw [Nat.cast_withTop (m₀ + 1), ← WithTop.coe_add, ← Nat.cast_withTop])
    have harr_m₀ : epochArrivals m₀ ω = 0 := by
      rw [epochArrivals_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hna : epochMark i ω ≠ EventMark.arrival :=
        notMem_of_lt_hittingAfter
          (by
            rw [← sedFirstArrivalEpoch_apply, ← hm₀]
            exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hi))
          (Nat.zero_le i)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hna
    have hm₀_arr : epochMark m₀ ω = EventMark.arrival := by
      have hm := hittingAfter_mem_set_of_ne_top (u := epochMark) (s := {EventMark.arrival})
        (n := 0) (by rw [← sedFirstArrivalEpoch_apply, ← hm₀]; exact WithTop.coe_ne_top)
      rwa [show (hittingAfter epochMark {EventMark.arrival} 0 ω).untopA = m₀ by
        rw [← sedFirstArrivalEpoch_apply, ← hm₀]; rfl] at hm
    have harr_succ : epochArrivals (m₀ + 1) ω = 1 := by
      rw [epochArrivals_succ, harr_m₀, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd hm₀_arr h]
    rw [singleEpisodeArrivals_def, hend, Nat.cast_withTop,
      ite_eq_right_iff.mpr fun h ↦ absurd h WithTop.coe_ne_top, WithTop.untopD_coe,
      epochArrivals_add, harr_succ]
    dsimp only [G, A']
    rw [hτ_eq, ← hu, WithTop.untopD_coe]
    push_cast; ring
  have h_int : Integrable (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ)) P :=
    ((integrable_const (1 : ℝ)).add hG_int).congr hae_eq.symm
  have h_sq : Integrable (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ) ^ 2) P :=
    (((integrable_const (1 : ℝ)).add (hG_int.const_mul 2)).add hG_sq).congr
      (hae_eq.symm.mono fun _ h ↦ by dsimp only [Pi.add_apply] at h ⊢; rw [← h]; ring)
  have hbeta := betaBound_mono hμ₁ hμ₂ hstab hr (lam := lam) (q := q₁) (q' := (7, 7))
    hq₁_le.1 hq₁_le.2
  have hgamma := gammaBound_mono hr.le (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) (q := q₁) (q' := (7, 7))
    hq₁_le.1 hq₁_le.2
  have hbeta0 := betaBound_nonneg hlam hμ₁ hμ₂ hstab hr (7, 7)
  refine ⟨h_int, h_sq, ?_, ?_⟩
  · rw [integral_congr_ae hae_eq, integral_add (integrable_const (1 : ℝ)) hG_int,
      integral_const, smul_eq_mul, probReal_univ, one_mul, hG_int_eq]
    nlinarith
  · have hsq_eq : (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ) ^ 2) =ᵐ[P]
        fun ω ↦ 1 + 2 * G ω + G ω ^ 2 :=
      hae_eq.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]; ring
    have h12 : Integrable (fun ω ↦ 1 + 2 * G ω) P :=
      (integrable_const (1 : ℝ)).add (hG_int.const_mul 2)
    rw [integral_congr_ae hsq_eq, integral_add h12 hG_sq,
      integral_add (integrable_const (1 : ℝ)) (hG_int.const_mul 2),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
      hG_int_eq, hG_sq_eq]
    nlinarith [mul_le_mul_of_nonneg_left hbeta hlam.le,
      mul_le_mul_of_nonneg_left hgamma (sq_nonneg lam)]

private lemma singleEpisodeArrivals_forcedExpl_moments {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (st : LasedSummary)
    (hr : 0 < st.rBar) {k : ℕ} (hk : 1 ≤ k)
    (hprev : 2 ≤ k → alphaThresh (k - 1) ≤ min st.N₁ st.N₂)
    (hfor : min st.N₁ st.N₂ < alphaThresh k) :
    let P := systemMeasure lam μ₁ μ₂
    Integrable (fun ω ↦ (singleEpisodeArrivals st (alphaThresh k) ω : ℝ)) P ∧
      Integrable (fun ω ↦ (singleEpisodeArrivals st (alphaThresh k) ω : ℝ) ^ 2) P ∧
      (∫ ω, (singleEpisodeArrivals st (alphaThresh k) ω : ℝ) ∂P ≤
        14 + lam * betaBound lam μ₁ μ₂ st.rBar (7, 7)) ∧
      (∫ ω, (singleEpisodeArrivals st (alphaThresh k) ω : ℝ) ^ 2 ∂P ≤
        196 + 30 * lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) +
          2 * lam ^ 2 * gammaBound lam μ₁ μ₂ st.rBar (7, 7)) := by
  intro P
  let a := alphaThresh k
  obtain ⟨he₁, he₂⟩ := forcedExploration_arrivals_le hk hprev
  let τ := forcedExplEndEpoch st a
  have hτ := isStoppingTime_forcedExplEndEpoch st a
  have hτ_fin := ae_forcedExplEndEpoch_ne_top hlam hμ₁ hμ₂ st a
  let s : Finset (ℕ × ℕ) := Finset.Iic 7 ×ˢ Finset.Iic 7
  let Aq : ℕ × ℕ → SystemSample → ℝ := fun z ω1 ↦
    (epochArrivals ((sedEpochEntrance st.rBar z {(0, 0)} ω1).untopD 0) ω1 : ℝ)
  let Ez : ℕ × ℕ → Set SystemSample := fun z ↦
    {ω | (singleEpisodeRun st a ((τ ω).untopD 0) ω).q = z} ∩ {ω | τ ω ≠ ⊤}
  have hdisj : PairwiseDisjoint (s : Set (ℕ × ℕ)) Ez := fun z₁ _ z₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  let G : SystemSample → ℝ := fun ω ↦
    ∑ z ∈ s, (Ez z).indicator (fun ω' ↦ Aq z (shiftSample ((τ ω').untopD 0) ω')) ω
  have hEz_m : ∀ z, MeasurableSet (Ez z) := fun z ↦
    (hτ.measurableSpace_le _ (measurableSet_forcedExpl_q_eq st a z)).inter
      hτ.measurableSet_eq_top.compl
  have hsum_le : ∑ z ∈ s, P.real (Ez z) ≤ 1 := by
    have hdisj' : PairwiseDisjoint (s : Set (ℕ × ℕ)) Ez := hdisj
    rw [← measureReal_biUnion_finset hdisj' fun z _ ↦ hEz_m z]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hc₁0 : 0 ≤ lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) :=
    mul_nonneg hlam.le (betaBound_nonneg hlam hμ₁ hμ₂ hstab hr (7, 7))
  have hc₂0 : 0 ≤ 2 * lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) +
      2 * lam ^ 2 * gammaBound lam μ₁ μ₂ st.rBar (7, 7) :=
    add_nonneg (mul_nonneg (by positivity) (betaBound_nonneg hlam hμ₁ hμ₂ hstab hr (7, 7)))
      (mul_nonneg (by positivity) (gammaBound_nonneg hlam hμ₁ hμ₂ hstab hr (7, 7)))
  have hterms : ∀ z ∈ s,
      Integrable ((Ez z).indicator (fun ω' ↦ Aq z (shiftSample ((τ ω').untopD 0) ω'))) P ∧
      Integrable ((Ez z).indicator (fun ω' ↦ Aq z (shiftSample ((τ ω').untopD 0) ω') ^ 2)) P ∧
      (∫ ω, (Ez z).indicator (fun ω' ↦ Aq z (shiftSample ((τ ω').untopD 0) ω')) ω ∂P ≤
        P.real (Ez z) * (lam * betaBound lam μ₁ μ₂ st.rBar (7, 7))) ∧
      (∫ ω, (Ez z).indicator (fun ω' ↦ Aq z (shiftSample ((τ ω').untopD 0) ω') ^ 2) ω ∂P ≤
        P.real (Ez z) * (2 * lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) +
          2 * lam ^ 2 * gammaBound lam μ₁ μ₂ st.rBar (7, 7))) := fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
    have hz1' : z.1 ≤ 7 := Finset.mem_Iic.mp hz1
    have hz2' : z.2 ≤ 7 := Finset.mem_Iic.mp hz2
    obtain ⟨hi1, hi2, h1, h2⟩ := sedBusyArrivals_moments hlam hμ₁ hμ₂ hstab hr z
    have h1' : ∫ ω, Aq z ω ∂P ≤ lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) :=
      h1.trans (mul_le_mul_of_nonneg_left (betaBound_mono hμ₁ hμ₂ hstab hr hz1' hz2') hlam.le)
    have h2' : ∫ ω, Aq z ω ^ 2 ∂P ≤ 2 * lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) +
        2 * lam ^ 2 * gammaBound lam μ₁ μ₂ st.rBar (7, 7) :=
      h2.trans (add_le_add
        (mul_le_mul_of_nonneg_left (betaBound_mono hμ₁ hμ₂ hstab hr hz1' hz2') (by positivity))
        (mul_le_mul_of_nonneg_left (gammaBound_mono hr.le hz1' hz2') (by positivity)))
    have hAm := measurableSet_forcedExpl_q_eq st a z
    obtain ⟨hi1', hint1⟩ := integral_indicator_stoppedShiftSample hlam hμ₁ hμ₂ hτ hAm hi1
    obtain ⟨hi2', hint2⟩ := integral_indicator_stoppedShiftSample hlam hμ₁ hμ₂ hτ hAm hi2
    exact ⟨hi1', hi2', hint1.symm ▸ mul_le_mul_of_nonneg_left h1' measureReal_nonneg,
      hint2.symm ▸ mul_le_mul_of_nonneg_left h2' measureReal_nonneg⟩
  have hG_sq_eq : (fun ω ↦ G ω ^ 2) = fun ω ↦
      ∑ z ∈ s, (Ez z).indicator (fun ω' ↦ Aq z (shiftSample ((τ ω').untopD 0) ω') ^ 2) ω :=
    funext fun ω ↦ indicator_sum_sq s Ez hdisj _ ω
  have hG_int : Integrable G P := integrable_finsetSum s fun z hz ↦ (hterms z hz).1
  have hG_sq_int : Integrable (fun ω ↦ G ω ^ 2) P := by
    rw [hG_sq_eq]; exact integrable_finsetSum s fun z hz ↦ (hterms z hz).2.1
  have hG_1 : ∫ ω, G ω ∂P ≤ lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) := by
    dsimp only [G]; rw [integral_finsetSum s fun z hz ↦ (hterms z hz).1]
    refine (Finset.sum_le_sum fun z hz ↦ (hterms z hz).2.2.1).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hsum_le hc₁0).trans_eq (one_mul _)
  have hG_2 : ∫ ω, G ω ^ 2 ∂P ≤ 2 * lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) +
      2 * lam ^ 2 * gammaBound lam μ₁ μ₂ st.rBar (7, 7) := by
    rw [hG_sq_eq, integral_finsetSum s fun z hz ↦ (hterms z hz).2.1]
    refine (Finset.sum_le_sum fun z hz ↦ (hterms z hz).2.2.2).trans ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hsum_le hc₂0).trans_eq (one_mul _)
  have hae_ret : ∀ᵐ ω ∂P, ∀ z ∈ s, ω ∈ Ez z →
      sedEpochEntrance st.rBar z {(0, 0)} (shiftSample ((τ ω).untopD 0) ω) ≠ ⊤ := by
    have hbad : ∀ z ∈ s,
        P (Ez z ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹'
          {ω1 | sedEpochEntrance st.rBar z {(0, 0)} ω1 = ⊤}) = 0 := fun z _ ↦ by
      have hm_top := (isStoppingTime_sedEpochEntrance st.rBar z {(0, 0)}).measurableSet_eq_top
      rw [measure_inter_preimage_stoppedShiftSample hlam hμ₁ hμ₂ hτ
        (measurableSet_forcedExpl_q_eq st a z) hm_top]
      have h0 : P {ω1 | sedEpochEntrance st.rBar z {(0, 0)} ω1 = ⊤} = 0 := by
        simpa [P] using ae_iff.mp (ae_sedEpochEntrance_zero_ne_top hlam hμ₁ hμ₂ hstab hr z)
      rw [h0, mul_zero]
    rw [ae_iff]
    have hsub : {ω | ¬ ∀ z ∈ s, ω ∈ Ez z →
        sedEpochEntrance st.rBar z {(0, 0)} (shiftSample ((τ ω).untopD 0) ω) ≠ ⊤} ⊆
        ⋃ z ∈ s, Ez z ∩ (fun ω ↦ shiftSample ((τ ω).untopD 0) ω) ⁻¹'
          {ω1 | sedEpochEntrance st.rBar z {(0, 0)} ω1 = ⊤} := by
      intro ω hω; push Not at hω; obtain ⟨z, hzs, hzE, htop⟩ := hω
      exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, hzE, htop⟩⟩
    exact measure_mono_null hsub (measure_biUnion_null_iff s.countable_toSet |>.mpr hbad)
  have hae_le : ∀ᵐ ω ∂P, (singleEpisodeArrivals st a ω : ℝ) ≤ 14 + G ω := by
    filter_upwards [hτ_fin, hae_ret] with ω hfin hret
    obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hdec := (singleEpisodeRun_of_forcedExploration hfor ω).2 m₀ hm₀.symm
    let q₀ := (singleEpisodeRun st a m₀ ω).q
    have hq₀_s : q₀ ∈ s := Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (hdec.2.2.2.1.trans he₁),
      Finset.mem_Iic.mpr (hdec.2.2.2.2.1.trans he₂)⟩
    have hω_E : ω ∈ Ez q₀ := ⟨by
      change (singleEpisodeRun st a ((τ ω).untopD 0) ω).q = q₀
      dsimp only [τ, q₀]
      rw [← hm₀, WithTop.untopD_coe], hfin⟩
    have hret' := hret q₀ hq₀_s hω_E
    rw [show (τ ω).untopD 0 = m₀ by
      dsimp only [τ]; rw [← hm₀, WithTop.untopD_coe]] at hret'
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hret'
    have hch : exploitChain st.rBar q₀ = sedEpochChain st.rBar q₀ := by
      ext n ω' : 2; exact exploitChain_eq_sedEpochChain st.rBar q₀ n ω'
    have hend : singleEpisodeEndEpoch st a ω = ((m₀ + u : ℕ) : WithTop ℕ) := by
      have h1 := hdec.2.2.2.2.2.2
      change singleEpisodeEndEpoch st a ω = (m₀ : WithTop ℕ) +
        hittingAfter (exploitChain st.rBar q₀) {(0, 0)} 0 (shiftSample m₀ ω) at h1
      rw [hch, ← sedEpochEntrance_apply, ← hu] at h1
      rw [h1, Nat.cast_withTop m₀, Nat.cast_withTop (m₀ + u), WithTop.coe_add]
    have hG_eq : G ω = (epochArrivals u (shiftSample m₀ ω) : ℝ) := by
      dsimp only [G]
      rw [finset_sum_indicator_eq_of_mem s hdisj _ hq₀_s hω_E]
      dsimp only [Aq, τ]
      rw [← hm₀, WithTop.untopD_coe, ← hu, WithTop.untopD_coe]
    rw [singleEpisodeArrivals_def, hend, Nat.cast_withTop,
      ite_eq_right_iff.mpr fun h ↦ absurd h WithTop.coe_ne_top, WithTop.untopD_coe,
      epochArrivals_add, hdec.1, Nat.cast_add, Nat.cast_add, hG_eq]
    have he12 : ((max (a - st.N₁) 1 : ℕ) : ℝ) + ((max (a - st.N₂) 1 : ℕ) : ℝ) ≤ 14 := by
      exact_mod_cast (by omega : max (a - st.N₁) 1 + max (a - st.N₂) 1 ≤ 14)
    linarith
  have hm_arr : Measurable fun ω ↦ (singleEpisodeArrivals st a ω : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_singleEpisodeArrivals_uncurry a).comp (measurable_const.prodMk measurable_id))
  have h14_int : Integrable (fun ω ↦ 14 + G ω) P := (integrable_const (14 : ℝ)).add hG_int
  have h14_sq_int : Integrable (fun ω ↦ (14 + G ω) ^ 2) P :=
    (((integrable_const (196 : ℝ)).add (hG_int.const_mul 28)).add hG_sq_int).congr
      (Eventually.of_forall fun ω ↦ by dsimp only [Pi.add_apply]; ring)
  have h_int : Integrable (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ)) P :=
    h14_int.mono' hm_arr.aestronglyMeasurable (hae_le.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hω)
  have h_sq : Integrable (fun ω ↦ (singleEpisodeArrivals st a ω : ℝ) ^ 2) P :=
    h14_sq_int.mono' (hm_arr.pow_const 2).aestronglyMeasurable (hae_le.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hω 2)
  refine ⟨h_int, h_sq, ?_, ?_⟩
  · refine (integral_mono_ae h_int h14_int hae_le).trans ?_
    rw [integral_add (integrable_const (14 : ℝ)) hG_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    linarith
  · have hae_sq : ∀ᵐ ω ∂P, (singleEpisodeArrivals st a ω : ℝ) ^ 2 ≤ (14 + G ω) ^ 2 :=
      hae_le.mono fun ω hω ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) hω 2
    refine (integral_mono_ae h_sq h14_sq_int hae_sq).trans ?_
    have heq_sq : (fun ω ↦ (14 + G ω) ^ 2) = fun ω ↦ 196 + 28 * G ω + G ω ^ 2 :=
      funext fun _ ↦ by ring
    have h196 : Integrable (fun ω ↦ 196 + 28 * G ω) P :=
      (integrable_const (196 : ℝ)).add (hG_int.const_mul 28)
    rw [heq_sq, integral_add h196 hG_sq_int,
      integral_add (integrable_const (196 : ℝ)) (hG_int.const_mul 28), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    linarith

/-- Integrability and explicit first- and second-moment bounds on `singleEpisodeArrivals` for an
arbitrary pre-episode summary `st` satisfying $0 < \mathrm{st}.\bar{r}$ and the exploration sample
lower bound $\alpha(k - 1) \le \min(N_1, N_2)$ for $k \ge 2$. -/
theorem singleEpisodeArrivals_integrable_and_moments {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (st : LasedSummary)
    (hr : 0 < st.rBar) {k : ℕ} (hk : 1 ≤ k)
    (hprev : 2 ≤ k → alphaThresh (k - 1) ≤ min st.N₁ st.N₂) :
    let P := systemMeasure lam μ₁ μ₂
    Integrable (fun ω ↦ (singleEpisodeArrivals st (alphaThresh k) ω : ℝ)) P ∧
      Integrable (fun ω ↦ (singleEpisodeArrivals st (alphaThresh k) ω : ℝ) ^ 2) P ∧
      (∫ ω, (singleEpisodeArrivals st (alphaThresh k) ω : ℝ) ∂P ≤
        14 + lam * betaBound lam μ₁ μ₂ st.rBar (7, 7)) ∧
      (∫ ω, (singleEpisodeArrivals st (alphaThresh k) ω : ℝ) ^ 2 ∂P ≤
        196 + 30 * lam * betaBound lam μ₁ μ₂ st.rBar (7, 7) +
          2 * lam ^ 2 * gammaBound lam μ₁ μ₂ st.rBar (7, 7)) := by
  by_cases hfor : min st.N₁ st.N₂ < alphaThresh k
  · exact singleEpisodeArrivals_forcedExpl_moments hlam hμ₁ hμ₂ hstab st hr hk hprev hfor
  · exact singleEpisodeArrivals_exploitOnly_moments hlam hμ₁ hμ₂ hstab st hr (not_lt.mp hfor)

/-! ### 3. Multi-episode integrability and uniform second-moment bound -/

private lemma lasedRBar_eq_init_or_mem_Icc {μMin μMax : ℝ} (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) (α : ℕ → ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ ω : SystemSample,
      lasedRBar μMin μMax α k ω = (initLasedSummary μMin μMax).rBar ∨
        lasedRBar μMin μMax α k ω ∈ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) := by
  intro k hk ω
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · left; simp [lasedRBar_def]
    · by_cases hfin : episodeStartEpoch μMin μMax α (k + 1) ω = ⊤
      · rw [lasedRBar_def, lasedSummaryAt_succ_of_pos μMin μMax α hk']
        by_cases htop : episodeStartEpoch μMin μMax α k ω = ⊤
        · rw [htop]; dsimp only; rw [← lasedRBar_def]; exact ih hk'
        · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp htop
          have hinf : singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
              (shiftSample n_k ω) = ⊤ := by
            by_contra hne
            exact absurd hfin ((episodeStartEpoch_add_one_ne_top_iff hk').mpr ⟨htop, by
              rwa [← hn_k, WithTop.untopD_coe]⟩)
          rw [← hn_k]; dsimp only; rw [hinf]; dsimp only; rw [← lasedRBar_def]; exact ih hk'
      · right; exact lasedRBar_mem_Icc hMin hMinMax α (by omega) hfin

private lemma exists_uniform_beta_gamma_bounds {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      (∀ k : ℕ, 1 ≤ k → ∀ ω : SystemSample,
        betaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7) ≤ B ∧
        gammaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7) ≤ G) := by
  have hrMin := rMinParam_pos hMin (hMin.trans hMinMax)
  obtain ⟨B_Icc, hB_Icc⟩ := bddAbove_betaBound_Icc (rMax := rMaxParam μMin μMax)
    hlam hμ₁ hμ₂ hstab hrMin (7, 7)
  obtain ⟨G_Icc, hG_Icc⟩ := bddAbove_gammaBound_Icc (rMax := rMaxParam μMin μMax)
    hlam hμ₁ hμ₂ hstab hrMin (7, 7)
  let r₀ := (initLasedSummary μMin μMax).rBar
  have hr₀ := initLasedSummary_rBar_pos hMin hMinMax
  refine ⟨max (betaBound lam μ₁ μ₂ r₀ (7, 7)) B_Icc,
    max (gammaBound lam μ₁ μ₂ r₀ (7, 7)) G_Icc, ?_, ?_, fun k hk ω ↦ ?_⟩
  · exact (betaBound_nonneg hlam hμ₁ hμ₂ hstab hr₀ (7, 7)).trans (le_max_left _ _)
  · exact (gammaBound_nonneg hlam hμ₁ hμ₂ hstab hr₀ (7, 7)).trans (le_max_left _ _)
  · rcases lasedRBar_eq_init_or_mem_Icc hMin hMinMax alphaThresh hk ω with heq | hmem
    · rw [heq]; exact ⟨le_max_left _ _, le_max_left _ _⟩
    · exact ⟨(hB_Icc ⟨_, hmem, rfl⟩).trans (le_max_right _ _),
        (hG_Icc ⟨_, hmem, rfl⟩).trans (le_max_right _ _)⟩

private lemma episodeArrivals_sq_and_bound {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ k : ℕ, 1 ≤ k →
      Integrable (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ))
        (systemMeasure lam μ₁ μ₂) ∧
      Integrable (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2)
        (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2
        ∂(systemMeasure lam μ₁ μ₂) ≤ c₄ := by
  let P := systemMeasure lam μ₁ μ₂
  obtain ⟨B, G, hB0, hG0, hBG⟩ :=
    exists_uniform_beta_gamma_bounds hlam hμ₁ hμ₂ hstab hMin hMinMax
  let c₄ : ℝ := 196 + 30 * lam * B + 2 * lam ^ 2 * G
  refine ⟨c₄, by positivity, fun k hk ↦ ?_⟩
  have hfin_k := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh k hk
  let st := lasedSummaryAt μMin μMax alphaThresh k
  let sh : SystemSample → SystemSample :=
    fun ω ↦ shiftSample ((episodeStartEpoch μMin μMax alphaThresh k ω).untopD 0) ω
  have hAk_m : Measurable fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_episodeArrivals μMin μMax alphaThresh k)
  have hN_bnd : ∀ N : ℕ,
      ∫ ω, (min (episodeArrivals μMin μMax alphaThresh k ω : ℝ) (N : ℝ)) ^ 2 ∂P ≤ c₄ := by
    intro N
    let g₂ : LasedSummary × SystemSample → ℝ :=
      fun p ↦ (min (singleEpisodeArrivals p.1 (alphaThresh k) p.2 : ℝ) (N : ℝ)) ^ 2
    have hg₂_m : Measurable g₂ :=
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_singleEpisodeArrivals_uncurry (alphaThresh k))).min
          measurable_const).pow_const 2
    have hg₂_bdd : ∀ p, |g₂ p| ≤ (N : ℝ) ^ 2 := fun p ↦ by
      have h0 : 0 ≤ min (singleEpisodeArrivals p.1 (alphaThresh k) p.2 : ℝ) (N : ℝ) :=
        le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h0 (min_le_right _ _) 2
    have hce := condExp_singleEpisode_eq_integral hlam hμ₁ hμ₂ alphaThresh hk hfin_k
      hg₂_m.stronglyMeasurable hg₂_bdd
    let XN : SystemSample → ℝ := fun ω ↦
      if episodeStartEpoch μMin μMax alphaThresh k ω ≠ ⊤ then g₂ (st ω, sh ω) else 0
    have hXN_eq : XN = fun ω ↦
        (min (episodeArrivals μMin μMax alphaThresh k ω : ℝ) (N : ℝ)) ^ 2 := by
      ext ω
      dsimp only [XN, g₂]
      by_cases htop : episodeStartEpoch μMin μMax alphaThresh k ω = ⊤
      · simp [episodeArrivals_def, htop]
      · simp [episodeArrivals_def, htop, st, sh]
    have hXN_int : Integrable XN P :=
      Integrable.of_bound
        (((hAk_m.min measurable_const).pow_const 2).aestronglyMeasurable.congr
          (EventuallyEq.of_eq hXN_eq.symm))
        ((N : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ by
          dsimp only [XN]
          split_ifs
          · exact hg₂_bdd _
          · simp)
    have hset := setIntegral_condExp ((episodeFiltration μMin μMax alphaThresh).le (k - 1))
      hXN_int MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at hset
    have hRHS_le : ∀ ω, (if episodeStartEpoch μMin μMax alphaThresh k ω ≠ ⊤ then
        ∫ ω', g₂ (st ω, ω') ∂P else 0) ≤ c₄ := fun ω ↦ by
      split_ifs with hω
      · have hr_pos : 0 < (st ω).rBar := by
          rw [← lasedRBar_def μMin μMax alphaThresh k ω]
          exact lasedRBar_pos hMin hMinMax alphaThresh k ω
        have hprev : 2 ≤ k → alphaThresh (k - 1) ≤ min (st ω).N₁ (st ω).N₂ := fun hk2 ↦ by
          simpa only [lasedCumDepartures_one, lasedCumDepartures_two] using
            min_lasedCumDepartures_ge alphaThresh hk2 hω
        have hmom := singleEpisodeArrivals_integrable_and_moments hlam hμ₁ hμ₂ hstab
          (st ω) hr_pos hk hprev
        have hg₂_int : Integrable (fun ω' ↦ g₂ (st ω, ω')) P :=
          Integrable.of_bound
            (hg₂_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            ((N : ℝ) ^ 2) (Eventually.of_forall fun ω' ↦ hg₂_bdd (st ω, ω'))
        have hle_pt : ∀ ω', g₂ (st ω, ω') ≤
            (singleEpisodeArrivals (st ω) (alphaThresh k) ω' : ℝ) ^ 2 := fun ω' ↦
          pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (min_le_left _ _) 2
        have hint_le := (integral_mono hg₂_int hmom.2.1 hle_pt).trans hmom.2.2.2
        obtain ⟨hb, hg⟩ := hBG k hk ω
        rw [lasedRBar_def] at hb hg
        exact hint_le.trans (by dsimp only [c₄]; nlinarith [hlam.le])
      · positivity
    have hce_le : P[XN | episodeFiltration μMin μMax alphaThresh (k - 1)] ≤ᵐ[P] fun _ ↦ c₄ :=
      hce.mono fun ω hω ↦ hω.le.trans (hRHS_le ω)
    rw [← hXN_eq, ← hset]
    exact (integral_mono_ae integrable_condExp (integrable_const c₄) hce_le).trans_eq (by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  have hAk_sq_int : Integrable (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2) P := by
    refine ⟨(hAk_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    let fN : ℕ → SystemSample → ℝ≥0∞ := fun N ω ↦
      ENNReal.ofReal ((min (episodeArrivals μMin μMax alphaThresh k ω : ℝ) (N : ℝ)) ^ 2)
    have hfN_m : ∀ N, Measurable (fN N) :=
      fun _ ↦ ((hAk_m.min measurable_const).pow_const 2).ennreal_ofReal
    have hfN_mono : Monotone fN := fun _ _ h12 ω ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (min_le_min_left _ (Nat.cast_le.mpr h12)) 2)
    have hsup : (fun ω ↦ ENNReal.ofReal ((episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2)) =
        fun ω ↦ ⨆ N : ℕ, fN N ω := by
      ext ω
      refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (min_le_left _ _) 2))
      have hmin : min (episodeArrivals μMin μMax alphaThresh k ω : ℝ)
          ((episodeArrivals μMin μMax alphaThresh k ω : ℕ) : ℝ) =
          (episodeArrivals μMin μMax alphaThresh k ω : ℝ) := min_self _
      simpa only [fN, hmin] using
        le_iSup (fun N ↦ fN N ω) (episodeArrivals μMin μMax alphaThresh k ω)
    rw [hsup, lintegral_iSup hfN_m hfN_mono]
    refine (iSup_le (a := ENNReal.ofReal c₄) fun N ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    have hN_int : Integrable
        (fun ω ↦ (min (episodeArrivals μMin μMax alphaThresh k ω : ℝ) (N : ℝ)) ^ 2) P :=
      Integrable.of_bound ((hAk_m.min measurable_const).pow_const 2).aestronglyMeasurable
        ((N : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (min_le_right _ _) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hN_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hN_bnd N)
  have hAk_sq_le : ∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P ≤ c₄ := by
    have h_lint : ∫⁻ ω, ENNReal.ofReal ((episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2) ∂P ≤
        ENNReal.ofReal c₄ := by
      let fN : ℕ → SystemSample → ℝ≥0∞ := fun N ω ↦
        ENNReal.ofReal ((min (episodeArrivals μMin μMax alphaThresh k ω : ℝ) (N : ℝ)) ^ 2)
      have hfN_m : ∀ N, Measurable (fN N) :=
        fun _ ↦ ((hAk_m.min measurable_const).pow_const 2).ennreal_ofReal
      have hfN_mono : Monotone fN := fun _ _ h12 ω ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (min_le_min_left _ (Nat.cast_le.mpr h12)) 2)
      have hsup : (fun ω ↦ ENNReal.ofReal ((episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2)) =
          fun ω ↦ ⨆ N : ℕ, fN N ω := by
        ext ω
        refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (min_le_left _ _) 2))
        simpa only [fN, min_self] using le_iSup (fun N ↦ fN N ω)
          (episodeArrivals μMin μMax alphaThresh k ω)
      rw [hsup, lintegral_iSup hfN_m hfN_mono]
      refine iSup_le fun N ↦ ?_
      have hN_int : Integrable
          (fun ω ↦ (min (episodeArrivals μMin μMax alphaThresh k ω : ℝ) (N : ℝ)) ^ 2) P :=
        Integrable.of_bound ((hAk_m.min measurable_const).pow_const 2).aestronglyMeasurable
          ((N : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (min_le_right _ _) 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hN_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hN_bnd N)
    rw [← ofReal_integral_eq_lintegral_ofReal hAk_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at h_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_lint
  have hAk_int : Integrable (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ)) P :=
    ((integrable_const (1 : ℝ)).add hAk_sq_int).mono' hAk_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Pi.add_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        nlinarith [sq_nonneg ((episodeArrivals μMin μMax alphaThresh k ω : ℝ) - 1)])
  exact ⟨hAk_int, hAk_sq_int, hAk_sq_le⟩

/-- For every episode $k \ge 1$, the episode arrival count $\mathcal{A}^{(k)}$ and its square
are integrable under `systemMeasure lam μ₁ μ₂`. -/
theorem integrable_episodeArrivals_and_sq {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ))
      (systemMeasure lam μ₁ μ₂) ∧
    Integrable (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2)
      (systemMeasure lam μ₁ μ₂) := by
  obtain ⟨_, _, h⟩ := episodeArrivals_sq_and_bound hlam hμ₁ hμ₂ hstab hMin hMinMax
  exact ⟨(h k hk).1, (h k hk).2.1⟩

/-- Uniform second-moment upper bound $c_4 > 0$ on $\mathbb{E}[(\mathcal{A}^{(k)})^2] \le c_4$
across all episodes $k \ge 1$. -/
theorem uniform_episodeArrivals_sq_bound {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2
        ∂(systemMeasure lam μ₁ μ₂) ≤ c₄ := by
  obtain ⟨c₄, hc₄, h⟩ := episodeArrivals_sq_and_bound hlam hμ₁ hμ₂ hstab hMin hMinMax
  exact ⟨c₄, hc₄, fun k hk ↦ (h k hk).2.2⟩

/-! ### 4. Conditional episode arrival bounds -/

/-- Episode-filtration conditional first- and second-moment bounds on $\mathcal{A}^{(k)}$ given
$\mathcal{F}_{k-1}$. -/
theorem lem_bnd_arrivals_episode_filtration {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) {k : ℕ} (hk : 1 ≤ k) :
    ((systemMeasure lam μ₁ μ₂)[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) |
        episodeFiltration μMin μMax alphaThresh (k - 1)] ≤ᵐ[systemMeasure lam μ₁ μ₂]
      fun ω ↦ 14 + lam * betaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7)) ∧
    ((systemMeasure lam μ₁ μ₂)[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 |
        episodeFiltration μMin μMax alphaThresh (k - 1)] ≤ᵐ[systemMeasure lam μ₁ μ₂]
      fun ω ↦ 196 + 30 * lam * betaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7) +
        2 * lam ^ 2 * gammaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7)) := by
  let P := systemMeasure lam μ₁ μ₂
  let τ := episodeStartEpoch μMin μMax alphaThresh k
  have hτ := isStoppingTime_episodeStartEpoch μMin μMax alphaThresh k
  have hfin_k := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh k hk
  let Z := lasedSummaryAt μMin μMax alphaThresh k
  have hZ : Measurable[hτ.measurableSpace] Z := by
    have hm := measurable_lasedSummaryAt_episodeFiltration μMin μMax alphaThresh hk
    rwa [episodeFiltration_def, Nat.sub_add_cancel hk] at hm
  have hm_F : episodeFiltration μMin μMax alphaThresh (k - 1) = hτ.measurableSpace := by
    rw [episodeFiltration_def, Nat.sub_add_cancel hk]
  let F₁ : LasedSummary × SystemSample → ℝ :=
    fun p ↦ (singleEpisodeArrivals p.1 (alphaThresh k) p.2 : ℝ)
  let F₂ : LasedSummary × SystemSample → ℝ := fun p ↦ F₁ p ^ 2
  have hF₁ : StronglyMeasurable F₁ :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_singleEpisodeArrivals_uncurry (alphaThresh k))).stronglyMeasurable
  have hF₂ : StronglyMeasurable F₂ := (hF₁.pow 2)
  obtain ⟨hAk1, hAk2⟩ := integrable_episodeArrivals_and_sq hlam hμ₁ hμ₂ hstab hMin hMinMax hk
  have hae1 : (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ)) =ᵐ[P]
      fun ω ↦ F₁ (Z ω, shiftSample ((τ ω).untopD 0) ω) := by
    filter_upwards [hfin_k] with ω hω
    dsimp only [F₁, Z, τ]
    rw [episodeArrivals_def, ite_eq_right_iff.mpr fun h ↦ absurd h hω]
  have hae2 : (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2) =ᵐ[P]
      fun ω ↦ F₂ (Z ω, shiftSample ((τ ω).untopD 0) ω) :=
    hae1.mono fun _ h ↦ congrArg (· ^ 2) h
  have hce1 := (condExp_congr_ae hae1).trans
    (condExp_stoppedShiftSample_ae_eq_integral hlam hμ₁ hμ₂ hτ hfin_k hZ hF₁ (hAk1.congr hae1))
  have hce2 := (condExp_congr_ae hae2).trans
    (condExp_stoppedShiftSample_ae_eq_integral hlam hμ₁ hμ₂ hτ hfin_k hZ hF₂ (hAk2.congr hae2))
  rw [← hm_F] at hce1 hce2
  refine ⟨?_, ?_⟩
  · filter_upwards [hce1, hfin_k] with ω hω hfin
    have hr_pos : 0 < (Z ω).rBar := by
      rw [← lasedRBar_def μMin μMax alphaThresh k ω]
      exact lasedRBar_pos hMin hMinMax alphaThresh k ω
    have hprev : 2 ≤ k → alphaThresh (k - 1) ≤ min (Z ω).N₁ (Z ω).N₂ := fun hk2 ↦ by
      simpa only [lasedCumDepartures_one, lasedCumDepartures_two] using
        min_lasedCumDepartures_ge alphaThresh hk2 hfin
    have hmom := singleEpisodeArrivals_integrable_and_moments hlam hμ₁ hμ₂ hstab (Z ω) hr_pos hk
      hprev
    exact hω.le.trans (by simpa only [lasedRBar_def] using hmom.2.2.1)
  · filter_upwards [hce2, hfin_k] with ω hω hfin
    have hr_pos : 0 < (Z ω).rBar := by
      rw [← lasedRBar_def μMin μMax alphaThresh k ω]
      exact lasedRBar_pos hMin hMinMax alphaThresh k ω
    have hprev : 2 ≤ k → alphaThresh (k - 1) ≤ min (Z ω).N₁ (Z ω).N₂ := fun hk2 ↦ by
      simpa only [lasedCumDepartures_one, lasedCumDepartures_two] using
        min_lasedCumDepartures_ge alphaThresh hk2 hfin
    have hmom := singleEpisodeArrivals_integrable_and_moments hlam hμ₁ hμ₂ hstab (Z ω) hr_pos hk
      hprev
    exact hω.le.trans (by simpa only [lasedRBar_def] using hmom.2.2.2)

/-- **Conditional Episode Arrival Moment Bounds**: for every
episode $k \ge 1$, conditioning on $\bar{r}_k$ bounds $\mathbb{E}[\mathcal{A}^{(k)} \mid
\bar{r}_k]$ and $\mathbb{E}[(\mathcal{A}^{(k)})^2 \mid \bar{r}_k]$ almost surely and on every level
event $\{\bar{r}_k = r\}$ ($r > 0$) by $14 + \lambda \beta_{\bar{r}_k}(7, 7)$ and
$196 + 30 \lambda \beta_{\bar{r}_k}(7, 7) + 2 \lambda^2 \gamma_{\bar{r}_k}(7, 7)$. -/
theorem lem_bnd_arrivals_episode {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) {k : ℕ} (hk : 1 ≤ k) :
    ((systemMeasure lam μ₁ μ₂)[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) |
        MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance]
      ≤ᵐ[systemMeasure lam μ₁ μ₂]
        fun ω ↦ 14 + lam * betaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7)) ∧
    ((systemMeasure lam μ₁ μ₂)[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 |
        MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance]
      ≤ᵐ[systemMeasure lam μ₁ μ₂]
        fun ω ↦ 196 + 30 * lam * betaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7) +
          2 * lam ^ 2 * gammaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7)) ∧
    (∀ r : ℝ, 0 < r →
      (∫ ω in {ω | lasedRBar μMin μMax alphaThresh k ω = r},
          (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ∂(systemMeasure lam μ₁ μ₂) ≤
        (systemMeasure lam μ₁ μ₂).real {ω | lasedRBar μMin μMax alphaThresh k ω = r} *
          (14 + lam * betaBound lam μ₁ μ₂ r (7, 7))) ∧
      (∫ ω in {ω | lasedRBar μMin μMax alphaThresh k ω = r},
          (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤
        (systemMeasure lam μ₁ μ₂).real {ω | lasedRBar μMin μMax alphaThresh k ω = r} *
          (196 + 30 * lam * betaBound lam μ₁ μ₂ r (7, 7) +
            2 * lam ^ 2 * gammaBound lam μ₁ μ₂ r (7, 7)))) := by
  let P := systemMeasure lam μ₁ μ₂
  have hmR_rBar : Measurable[episodeFiltration μMin μMax alphaThresh (k - 1)]
      (lasedRBar μMin μMax alphaThresh k) := by
    rw [show lasedRBar μMin μMax alphaThresh k =
      LasedSummary.rBar ∘ lasedSummaryAt μMin μMax alphaThresh k from
      funext (lasedRBar_def μMin μMax alphaThresh k)]
    exact measurable_lasedSummary_rBar.comp
      (measurable_lasedSummaryAt_episodeFiltration μMin μMax alphaThresh hk)
  have hmR_le : MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance ≤
      episodeFiltration μMin μMax alphaThresh (k - 1) := hmR_rBar.comap_le
  have hmF_le : episodeFiltration μMin μMax alphaThresh (k - 1) ≤
      (inferInstance : MeasurableSpace SystemSample) :=
    (episodeFiltration μMin μMax alphaThresh).le (k - 1)
  have hmR_top : MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance ≤
      (inferInstance : MeasurableSpace SystemSample) := hmR_le.trans hmF_le
  let B₁ : SystemSample → ℝ :=
    fun ω ↦ 14 + lam * betaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7)
  let B₂ : SystemSample → ℝ := fun ω ↦ 196 + 30 * lam *
    betaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7) +
    2 * lam ^ 2 * gammaBound lam μ₁ μ₂ (lasedRBar μMin μMax alphaThresh k ω) (7, 7)
  obtain ⟨B, G, hB0, hG0, hBG⟩ :=
    exists_uniform_beta_gamma_bounds hlam hμ₁ hμ₂ hstab hMin hMinMax
  have hB₁_m :
      Measurable[MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance] B₁ :=
    (measurable_const.add (measurable_const.mul
      ((measurable_betaBound lam μ₁ μ₂ hlam hμ₁ hμ₂ (7, 7)).comp
        (Measurable.of_comap_le le_rfl))))
  have hB₂_m :
      Measurable[MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance] B₂ :=
    ((measurable_const.add (measurable_const.mul
      ((measurable_betaBound lam μ₁ μ₂ hlam hμ₁ hμ₂ (7, 7)).comp
        (Measurable.of_comap_le le_rfl)))).add
      (measurable_const.mul ((measurable_gammaBound lam μ₁ μ₂ hlam hμ₁ hμ₂ (7, 7)).comp
        (Measurable.of_comap_le le_rfl))))
  have hB₁_int : Integrable B₁ P :=
    Integrable.of_bound (hB₁_m.mono hmR_top le_rfl).stronglyMeasurable.aestronglyMeasurable
      (14 + lam * B) (Eventually.of_forall fun ω ↦ by
        have h0 := betaBound_nonneg hlam hμ₁ hμ₂ hstab
          (lasedRBar_pos hMin hMinMax alphaThresh k ω) (7, 7)
        rw [Real.norm_of_nonneg (by dsimp only [B₁]; positivity)]
        dsimp only [B₁]; nlinarith [(hBG k hk ω).1, hlam.le])
  have hB₂_int : Integrable B₂ P :=
    Integrable.of_bound (hB₂_m.mono hmR_top le_rfl).stronglyMeasurable.aestronglyMeasurable
      (196 + 30 * lam * B + 2 * lam ^ 2 * G) (Eventually.of_forall fun ω ↦ by
        have hb0 := betaBound_nonneg hlam hμ₁ hμ₂ hstab
          (lasedRBar_pos hMin hMinMax alphaThresh k ω) (7, 7)
        have hg0 := gammaBound_nonneg hlam hμ₁ hμ₂ hstab
          (lasedRBar_pos hMin hMinMax alphaThresh k ω) (7, 7)
        rw [Real.norm_of_nonneg (by dsimp only [B₂]; positivity)]
        dsimp only [B₂]; nlinarith [(hBG k hk ω).1, (hBG k hk ω).2, hlam.le, sq_nonneg lam])
  obtain ⟨hf1, hf2⟩ :=
    lem_bnd_arrivals_episode_filtration hlam hμ₁ hμ₂ hstab hMin hMinMax hk
  obtain ⟨hAk1, hAk2⟩ := integrable_episodeArrivals_and_sq hlam hμ₁ hμ₂ hstab hMin hMinMax hk
  have hf1_int : Integrable (P[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) |
      episodeFiltration μMin μMax alphaThresh (k - 1)]) P := integrable_condExp
  have hf2_int : Integrable (P[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 |
      episodeFiltration μMin μMax alphaThresh (k - 1)]) P := integrable_condExp
  have hce1 : P[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) |
      MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance] ≤ᵐ[P] B₁ := by
    have h1 := (condExp_condExp_of_le (μ := P) hmR_le hmF_le
      (f := fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ))).symm
    have h2 := condExp_mono
      (m := MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance)
      hf1_int hB₁_int hf1
    rw [condExp_of_stronglyMeasurable hmR_top hB₁_m.stronglyMeasurable hB₁_int] at h2
    exact h1.trans_le h2
  have hce2 : P[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 |
      MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance] ≤ᵐ[P] B₂ := by
    have h1 := (condExp_condExp_of_le (μ := P) hmR_le hmF_le
      (f := fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2)).symm
    have h2 := condExp_mono
      (m := MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance)
      hf2_int hB₂_int hf2
    rw [condExp_of_stronglyMeasurable hmR_top hB₂_m.stronglyMeasurable hB₂_int] at h2
    exact h1.trans_le h2
  refine ⟨hce1, hce2, fun r _ ↦ ?_⟩
  let S : Set SystemSample := {ω | lasedRBar μMin μMax alphaThresh k ω = r}
  have hS_mR :
      MeasurableSet[MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance] S :=
    (Measurable.of_comap_le le_rfl) (measurableSet_singleton r)
  have hS_top : MeasurableSet S := hmR_top _ hS_mR
  have hce1_int : Integrable (P[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) |
      MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance]) P :=
    integrable_condExp
  have hce2_int : Integrable (P[fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 |
      MeasurableSpace.comap (lasedRBar μMin μMax alphaThresh k) inferInstance]) P :=
    integrable_condExp
  refine ⟨?_, ?_⟩
  · rw [← setIntegral_condExp hmR_top hAk1 hS_mR]
    refine (setIntegral_mono_ae hce1_int.integrableOn hB₁_int.integrableOn hce1).trans_eq ?_
    rw [setIntegral_congr_fun hS_top (g := fun _ ↦ 14 + lam * betaBound lam μ₁ μ₂ r (7, 7))
      (fun ω hω ↦ by simp only [S, mem_ofPred_eq] at hω; dsimp only [B₁]; rw [hω]),
      setIntegral_const, smul_eq_mul]
  · rw [← setIntegral_condExp hmR_top hAk2 hS_mR]
    refine (setIntegral_mono_ae hce2_int.integrableOn hB₂_int.integrableOn hce2).trans_eq ?_
    rw [setIntegral_congr_fun hS_top
      (g := fun _ ↦ 196 + 30 * lam * betaBound lam μ₁ μ₂ r (7, 7) +
        2 * lam ^ 2 * gammaBound lam μ₁ μ₂ r (7, 7))
      (fun ω hω ↦ by simp only [S, mem_ofPred_eq] at hω; dsimp only [B₂]; rw [hω]),
      setIntegral_const, smul_eq_mul]

end Papers.arxiv_2609_06881

end
