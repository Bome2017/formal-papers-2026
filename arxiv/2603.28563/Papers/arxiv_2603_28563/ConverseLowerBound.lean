module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28563.UCBCuSumOptimality

import PaperLib.Statistics.Sequential.ConfidenceSequence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# Information-Theoretic Converse WADD Lower Bound and Exact Asymptotic Delay Ratio

This module formalizes the universal information-theoretic converse lower bound on Lorden's
worst-case average detection delay ($\mathrm{WADD}$) under a mean time to false alarm
($\mathrm{MTFA} \ge \gamma$) constraint, together with the exact asymptotic delay ratio limit
$\mathrm{WADD} / (\log \gamma / I_{\mathcal{A}}) \to 1$ for $\mathrm{UCB\text{-}CuSum}$, from
Section 3.1 of *Learning Where to Look: UCB-Driven Controlled Sensing for Quickest Change
Detection* (`arXiv:2603.28563v1`).

## Main declarations

* `Papers.arxiv_2603_28563.wadd_converse_lower_bound`: universal asymptotic lower bound
  $\mathcal{J}_{\mathcal{A}}(A, T) \ge (1 - \varepsilon) \log \gamma / I_{\mathcal{A}}$ for any
  causal controlled-sensing procedure meeting $\mathrm{MTFA} \ge \gamma$.
* `Papers.arxiv_2603_28563.ucbCuSum_delay_ratio_tendsto`: exact convergence of the normalized
  $\mathrm{UCB\text{-}CuSum}$ delay ratio to $1$ as $\gamma, W \to \infty$ with
  $W = o(\log \gamma)$.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`):

* Section 3.1, Equation `(16)`: `wadd_converse_lower_bound` and
  `ucbCuSum_delay_ratio_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2603_28563

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

private lemma toENNReal_eq_tsum_ite_lt (t : WithTop ℕ) :
    ENat.toENNReal t = ∑' n : ℕ, if (n : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    refine ENat.toENNReal_top.trans ?_
    symm
    have hite : ∀ n : ℕ, (if (n : WithTop ℕ) < (⊤ : WithTop ℕ) then (1 : ℝ≥0∞) else 0) = 1 :=
      fun n ↦ ite_eq_left (WithTop.coe_lt_top n)
    simp_rw [hite]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe k =>
    refine (ENat.toENNReal_coe k).trans ?_
    symm
    rw [tsum_eq_sum (s := Finset.range k)]
    · calc (∑ n ∈ Finset.range k, if (n : WithTop ℕ) < (k : WithTop ℕ) then (1 : ℝ≥0∞) else 0)
          = ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun n hn ↦
              ite_eq_left (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn))
        _ = (k : ℝ≥0∞) := by simp
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      exact ite_eq_right (not_lt.mpr (WithTop.coe_le_coe.mpr hn))

private lemma lintegral_toENNReal_eq_tsum_measure_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' n : ℕ, P {ω | (n : WithTop ℕ) < τ ω} := by
  have hmeas : ∀ n : ℕ,
      Measurable (fun ω : Ω ↦ if (n : WithTop ℕ) < τ ω then (1 : ℝ≥0∞) else 0) := by
    intro n
    have hs : MeasurableSet {ω : Ω | (n : WithTop ℕ) < τ ω} := ℱ.le n _ (hτ.measurableSet_gt n)
    exact Measurable.ite hs measurable_const measurable_const
  simp_rw [toENNReal_eq_tsum_ite_lt]
  rw [lintegral_tsum (fun n ↦ (hmeas n).aemeasurable)]
  refine tsum_congr fun n ↦ ?_
  have hs : MeasurableSet {ω : Ω | (n : WithTop ℕ) < τ ω} := ℱ.le n _ (hτ.measurableSet_gt n)
  have heq : (fun ω : Ω ↦ if (n : WithTop ℕ) < τ ω then (1 : ℝ≥0∞) else 0) =
      {ω : Ω | (n : WithTop ℕ) < τ ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext ω; simp [Set.indicator_apply]
  rw [heq, lintegral_indicator hs, setLIntegral_const, one_mul]

private lemma tsum_ofReal_pow_div_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : 1 ≤ N) :
    (∑' n : ℕ, ENNReal.ofReal (r ^ (n / N))) ≤ ENNReal.ofReal ((N : ℝ) / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hblock : ∀ M : ℕ,
      (∑ n ∈ Finset.range (M * N), ENNReal.ofReal (r ^ (n / N))) =
        ENNReal.ofReal ((N : ℝ) * ∑ k ∈ Finset.range M, r ^ k) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmul : (M + 1) * N = M * N + N := Nat.succ_mul M N
      rw [hmul, ← Finset.sum_range_add_sum_Ico (fun n ↦ ENNReal.ofReal (r ^ (n / N)))
        (Nat.le_add_right (M * N) N), ih]
      have hico : (∑ n ∈ Finset.Ico (M * N) (M * N + N), ENNReal.ofReal (r ^ (n / N))) =
          ENNReal.ofReal ((N : ℝ) * r ^ M) := by
        have hcongr : (∑ n ∈ Finset.Ico (M * N) (M * N + N), ENNReal.ofReal (r ^ (n / N))) =
            ∑ _ ∈ Finset.Ico (M * N) (M * N + N), ENNReal.ofReal (r ^ M) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          have hdiv : n / N = M := by
            obtain ⟨j, rfl⟩ : ∃ j, n = M * N + j := ⟨n - M * N, by omega⟩
            have hj : j < N := by omega
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hj, zero_add]
          rw [hdiv]
        rw [hcongr]
        simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      rw [hico, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg N)
            (Finset.sum_nonneg fun k _ ↦ pow_nonneg hr0 k))
          (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 M)),
        Finset.sum_range_succ, mul_add]
  have hgeom : ∀ M : ℕ, (N : ℝ) * ∑ k ∈ Finset.range M, r ^ k ≤ (N : ℝ) / (1 - r) := by
    intro M
    have htele : (1 - r) * ∑ k ∈ Finset.range M, r ^ k = 1 - r ^ M := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hsum_le : ∑ k ∈ Finset.range M, r ^ k ≤ 1 / (1 - r) :=
      (le_div_iff₀ h1r).mpr (by linarith [pow_nonneg hr0 M])
    calc (N : ℝ) * ∑ k ∈ Finset.range M, r ^ k ≤ (N : ℝ) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N)
      _ = (N : ℝ) / (1 - r) := by ring
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m ↦ ?_
  have hm_le : m ≤ (m + 1) * N := by
    calc m ≤ m + 1 := Nat.le_succ m
      _ = (m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (m + 1) * N := Nat.mul_le_mul_left (m + 1) hN
  calc (∑ n ∈ Finset.range m, ENNReal.ofReal (r ^ (n / N)))
      ≤ ∑ n ∈ Finset.range ((m + 1) * N), ENNReal.ofReal (r ^ (n / N)) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hm_le)
    _ = ENNReal.ofReal ((N : ℝ) * ∑ k ∈ Finset.range (m + 1), r ^ k) := hblock (m + 1)
    _ ≤ ENNReal.ofReal ((N : ℝ) / (1 - r)) := ENNReal.ofReal_le_ofReal (hgeom (m + 1))

private lemma indepFun_of_indep_measurable {Ω β γ : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} (h : Indep m₁ m₂ μ)
    {f : Ω → β} {g : Ω → γ} (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) :
    IndepFun f g μ :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
    simpa using h (f ⁻¹' s) (g ⁻¹' t) (hf hs) (hg ht)

/-! ### Information-Theoretic Converse WADD Lower Bound and Exact Ratio Limit -/

section Converse

variable {α : Type*} [MeasurableSpace α] {K : ℕ}

private lemma integrable_and_measureReal_postLaw_eq_integral_likelihoodRatio
    (M : BanditQCDModel α K) (A : ControlPolicy α K) (ν : ℕ) (A_set : Finset (Fin K)) :
    ∀ m : ℕ,
      let L : SampleSpace α K → ℝ := fun ω ↦
        Real.exp (∑ t ∈ Finset.Ico ν (ν + m),
          if A.action t ω ∈ A_set then M.llr (A.action t ω) (ω (t, A.action t ω)) else 0)
      Integrable L M.preLaw ∧
        ∀ G : Set (SampleSpace α K), MeasurableSet[A.filtration (ν + m)] G →
          (M.postLaw ν A_set).real G = ∫ ω in G, L ω ∂M.preLaw := by
  classical
  let Z_true : ℕ → SampleSpace α K → ℝ := fun t ω ↦
    if A.action t ω ∈ A_set then M.llr (A.action t ω) (ω (t, A.action t ω)) else 0
  let L : ℕ → SampleSpace α K → ℝ := fun m ω ↦
    Real.exp (∑ t ∈ Finset.Ico ν (ν + m), Z_true t ω)
  have hL_meas : ∀ m : ℕ, Measurable[A.filtration (ν + m)] (L m) := by
    intro m
    refine Real.measurable_exp.comp (Finset.measurable_sum _ fun t ht ↦ ?_)
    have ht_lt : t < ν + m := (Finset.mem_Ico.mp ht).2
    have hact_t : Measurable[A.filtration (ν + m)] (A.action t) :=
      (A.measurable_action_filtration t).mono (A.filtration.mono (by omega)) le_rfl
    have hllr_t : Measurable[A.filtration (ν + m)]
        (fun ω : SampleSpace α K ↦ M.llr (A.action t ω) (ω (t, A.action t ω))) :=
      (measurable_action_obs_llr M A t).mono (A.filtration.mono (by omega)) le_rfl
    have hmem_set : MeasurableSet (A_set : Set (Fin K)) := (Set.toFinite _).measurableSet
    exact Measurable.ite (hact_t hmem_set) hllr_t measurable_const
  intro m
  induction m with
  | zero =>
    have hL0 : (fun ω : SampleSpace α K ↦
        Real.exp (∑ t ∈ Finset.Ico ν (ν + 0),
          if A.action t ω ∈ A_set then M.llr (A.action t ω) (ω (t, A.action t ω)) else 0)) =
        fun _ ↦ (1 : ℝ) := by ext ω; simp
    refine ⟨?_, fun G hG ↦ ?_⟩
    · rw [hL0]; exact integrable_const 1
    · rw [hL0, setIntegral_const, smul_eq_mul, mul_one]
      have htrim := preLaw_trim_filtration_eq_postLaw M A (Nat.le_refl ν) A_set
      have hG_eq : M.preLaw G = (M.postLaw ν A_set) G := by
        rw [← trim_measurableSet_eq (A.filtration.le ν) hG, htrim,
          trim_measurableSet_eq (A.filtration.le ν) hG]
      simp [measureReal_def, hG_eq]
  | succ m ih =>
    obtain ⟨hL_int, hL_eq⟩ := ih
    let t := ν + m
    have ht1 : ν + (m + 1) = t + 1 := rfl
    have hL_succ : ∀ ω, L (m + 1) ω = L m ω * Real.exp (Z_true t ω) := by
      intro ω
      dsimp only [L]
      rw [ht1, Finset.sum_Ico_succ_top (Nat.le_add_right ν m), Real.exp_add]
    let Y_t : SampleSpace α K → α := fun ω ↦ ω (t, A.action t ω)
    let g_a : Fin K → α → ℝ := fun a x ↦ if a ∈ A_set then Real.exp (M.llr a x) else 1
    have hg_meas : ∀ a : Fin K, Measurable (g_a a) := fun a ↦ by
      dsimp only [g_a]; split_ifs; exacts [(M.measurable_llr a).exp, measurable_const]
    have hg_int_pre : ∀ a : Fin K, Integrable (g_a a) (M.preMeasure a) := fun a ↦ by
      dsimp only [g_a]; split_ifs
      · exact integrable_exp_llr_preMeasure M a
      · exact integrable_const 1
    have hbox_agree : ∀ (F : Set (SampleSpace α K)) (B : Set α),
        MeasurableSet[A.filtration t] F → MeasurableSet B →
        Integrable ((F ∩ Y_t ⁻¹' B).indicator (L (m + 1))) M.preLaw ∧
        (M.postLaw ν A_set).real (F ∩ Y_t ⁻¹' B) = ∫ ω in F ∩ Y_t ⁻¹' B, L (m + 1) ω ∂M.preLaw := by
      intro F B hF hB
      let F_a : Fin K → Set (SampleSpace α K) := fun a ↦ F ∩ {ω | A.action t ω = a}
      let S_a : Fin K → Set (SampleSpace α K) := fun a ↦ F_a a ∩ {ω | ω (t, a) ∈ B}
      have hFa_ft : ∀ a, MeasurableSet[A.filtration t] (F_a a) := fun a ↦
        hF.inter (A.measurable_action_filtration t (measurableSet_singleton a))
      have hFa_amb : ∀ a, MeasurableSet (F_a a) := fun a ↦ A.filtration.le t _ (hFa_ft a)
      have hBa_amb : ∀ a : Fin K, MeasurableSet {ω : SampleSpace α K | ω (t, a) ∈ B} := fun a ↦
        hB.preimage (measurable_pi_apply (t, a))
      have hSa_amb : ∀ a : Fin K, MeasurableSet (S_a a) := fun a ↦ (hFa_amb a).inter (hBa_amb a)
      have hunion : F ∩ Y_t ⁻¹' B = ⋃ a ∈ (Finset.univ : Finset (Fin K)), S_a a := by
        ext ω
        constructor
        · rintro ⟨h1, h2⟩
          exact Set.mem_biUnion (Finset.mem_univ (A.action t ω)) ⟨⟨h1, rfl⟩, h2⟩
        · intro h
          obtain ⟨a, _, ⟨h1, ha⟩, h2⟩ := Set.mem_iUnion₂.mp h
          have ha' : A.action t ω = a := ha
          exact ⟨h1, by simpa [Y_t, ha'] using h2⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) S_a := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
      have harm_step : ∀ a : Fin K,
          Integrable ((S_a a).indicator (L (m + 1))) M.preLaw ∧
          (M.postLaw ν A_set).real (S_a a) = ∫ ω in S_a a, L (m + 1) ω ∂M.preLaw := by
        intro a
        let f₁ : SampleSpace α K → ℝ := (F_a a).indicator (L m)
        let f₂ : SampleSpace α K → ℝ := fun ω ↦ B.indicator (g_a a) (ω (t, a))
        have hprod_eq : (S_a a).indicator (L (m + 1)) = fun ω ↦ f₁ ω * f₂ ω := by
          ext ω
          by_cases hω : ω ∈ S_a a
          · have hωF : ω ∈ F_a a := hω.1
            have hωB : ω (t, a) ∈ B := hω.2
            have hact : A.action t ω = a := hωF.2
            rw [Set.indicator_of_mem hω]
            dsimp only [f₁, f₂]
            rw [Set.indicator_of_mem hωF, Set.indicator_of_mem hωB, hL_succ]
            congr 1
            dsimp only [Z_true, g_a]
            rw [hact]
            by_cases ha : a ∈ A_set <;> simp [ha]
          · rw [Set.indicator_of_notMem hω]
            by_cases hωF : ω ∈ F_a a
            · have hωB : ω (t, a) ∉ B := fun hB' ↦ hω ⟨hωF, hB'⟩
              dsimp only [f₁, f₂]
              rw [Set.indicator_of_notMem hωB, mul_zero]
            · dsimp only [f₁, f₂]
              rw [Set.indicator_of_notMem hωF, zero_mul]
        have hf₁_meas : Measurable[fullFiltration α K t] f₁ :=
          ((hL_meas m).mono (A.filtration_le_fullFiltration t) le_rfl).indicator
            (A.filtration_le_fullFiltration t _ (hFa_ft a))
        have hf₂_meas : Measurable[MeasurableSpace.comap (fun ω : SampleSpace α K ↦ ω (t, a))
            inferInstance] f₂ := by
          have hgB : Measurable (B.indicator (g_a a)) := (hg_meas a).indicator hB
          exact hgB.comp (comap_measurable _)
        have hind_pre : IndepFun f₁ f₂ M.preLaw :=
          indepFun_of_indep_measurable (indep_coord_fullFiltration_preLaw M t a).symm
            hf₁_meas hf₂_meas
        have hf₁_int : Integrable f₁ M.preLaw := hL_int.indicator (hFa_amb a)
        have hf₂_int : Integrable f₂ M.preLaw := by
          refine (integrable_map_measure ((hg_meas a).indicator hB).aestronglyMeasurable
            (measurable_pi_apply (t, a)).aemeasurable).mp ?_
          rw [M.preLaw_map_eval t a]
          exact (hg_int_pre a).indicator hB
        refine ⟨hprod_eq ▸ hind_pre.integrable_mul hf₁_int hf₂_int, ?_⟩
        have hint_Sa : ∫ ω in S_a a, L (m + 1) ω ∂M.preLaw =
            (∫ ω, f₁ ω ∂M.preLaw) * (∫ ω, f₂ ω ∂M.preLaw) := by
          rw [← integral_indicator (hSa_amb a), hprod_eq]
          exact hind_pre.integral_fun_mul_eq_mul_integral
            hf₁_int.aestronglyMeasurable hf₂_int.aestronglyMeasurable
        have hf₁_val : ∫ ω, f₁ ω ∂M.preLaw = (M.postLaw ν A_set).real (F_a a) := by
          rw [integral_indicator (hFa_amb a), ← hL_eq (F_a a) (hFa_ft a)]
        have hf₂_val : ∫ ω, f₂ ω ∂M.preLaw =
            (M.postLaw ν A_set).real {ω : SampleSpace α K | ω (t, a) ∈ B} := by
          have hmap_pre : ∫ ω, f₂ ω ∂M.preLaw = ∫ x in B, g_a a x ∂(M.preMeasure a) := by
            have hasm_pre : AEStronglyMeasurable (B.indicator (g_a a))
                (M.preLaw.map (fun ω : SampleSpace α K ↦ ω (t, a))) := by
              rw [M.preLaw_map_eval t a]
              exact ((hg_meas a).indicator hB).aestronglyMeasurable
            have h1 := integral_map (φ := fun ω : SampleSpace α K ↦ ω (t, a))
              (f := B.indicator (g_a a)) (measurable_pi_apply (t, a)).aemeasurable hasm_pre
            rw [M.preLaw_map_eval t a, integral_indicator hB] at h1
            exact h1.symm
          have hmap_post : (M.postLaw ν A_set).real {ω : SampleSpace α K | ω (t, a) ∈ B} =
              (if a ∈ A_set then M.postMeasure a else M.preMeasure a).real B := by
            have hev : {ω : SampleSpace α K | ω (t, a) ∈ B} =
                (fun ω : SampleSpace α K ↦ ω (t, a)) ⁻¹' B := rfl
            rw [hev, measureReal_def,
              ← Measure.map_apply (measurable_pi_apply (t, a)) hB,
              M.postLaw_map_eval ν A_set t a]
            simp [t, Nat.le_add_right ν m, measureReal_def]
          rw [hmap_pre, hmap_post]
          by_cases ha : a ∈ A_set
          · rw [ite_eq_left ha]
            have hdens : ∫ x in B, g_a a x ∂(M.preMeasure a) =
                ∫ x in B, M.postDensity a x ∂M.domMeasure := by
              rw [← integral_indicator hB, ← integral_indicator hB, M.preMeasure_def,
                TauCeti.Probability.integral_withDensity_ofReal
                  (M.measurable_preDensity a).aemeasurable
                  (ae_of_all _ (M.nonneg_preDensity a))]
              congr 1 with x
              by_cases hx : x ∈ B
              · simp [hx, g_a, ha, smul_eq_mul, mul_comm, M.exp_llr_mul_preDensity a x]
              · simp [hx]
            rw [hdens, M.postMeasure_def, measureReal_def,
              withDensity_apply _ hB,
              ← ofReal_integral_eq_lintegral_ofReal (M.integrable_postDensity a).integrableOn
                (ae_of_all _ (M.nonneg_postDensity a)),
              ENNReal.toReal_ofReal (integral_nonneg (M.nonneg_postDensity a))]
          · rw [ite_eq_right ha]
            have hg1 : ∀ x ∈ B, g_a a x = 1 := fun x _ ↦ by simp [g_a, ha]
            rw [setIntegral_congr_fun hB hg1, setIntegral_const, smul_eq_mul, mul_one]
        have hind_post : IndepSet (F_a a) {ω : SampleSpace α K | ω (t, a) ∈ B}
            (M.postLaw ν A_set) :=
          (indep_coord_fullFiltration_postLaw M ν A_set t a).symm.indepSet_of_measurableSet
            (A.filtration_le_fullFiltration t _ (hFa_ft a)) ⟨B, hB, rfl⟩
        rw [hint_Sa, hf₁_val, hf₂_val, measureReal_def, measureReal_def, measureReal_def,
          hind_post.measure_inter_eq_mul, ENNReal.toReal_mul]
      have hG_amb : MeasurableSet (F ∩ Y_t ⁻¹' B) := by
        rw [hunion]; exact Finset.measurableSet_biUnion _ fun a _ ↦ hSa_amb a
      have hint_G : Integrable ((F ∩ Y_t ⁻¹' B).indicator (L (m + 1))) M.preLaw := by
        have hsum_fn : (F ∩ Y_t ⁻¹' B).indicator (L (m + 1)) =
            fun ω ↦ ∑ a : Fin K, (S_a a).indicator (L (m + 1)) ω := by
          ext ω
          by_cases hω : ω ∈ F ∩ Y_t ⁻¹' B
          · rw [Set.indicator_of_mem hω]
            rw [hunion, Set.mem_iUnion] at hω
            obtain ⟨a, ha⟩ := hω
            rw [Set.mem_iUnion] at ha
            obtain ⟨_, ha_mem⟩ := ha
            rw [Finset.sum_eq_single a]
            · rw [Set.indicator_of_mem ha_mem]
            · intro b _ hba
              rw [Set.indicator_of_notMem (Set.disjoint_left.mp
                (hdisj (Finset.mem_coe.mpr (Finset.mem_univ a))
                  (Finset.mem_coe.mpr (Finset.mem_univ b)) (Ne.symm hba)) ha_mem)]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ a))
          · rw [Set.indicator_of_notMem hω]
            symm
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            rw [Set.indicator_of_notMem fun ha ↦ hω ?_]
            rw [hunion]; exact Set.mem_biUnion (Finset.mem_univ a) ha
        rw [hsum_fn]; exact integrable_finsetSum _ fun a _ ↦ (harm_step a).1
      refine ⟨hint_G, ?_⟩
      rw [hunion, measureReal_biUnion_finset hdisj (fun a _ ↦ hSa_amb a)
        (fun a _ ↦ measure_ne_top _ _),
        integral_biUnion_finset Finset.univ (fun a _ ↦ hSa_amb a) hdisj
          (fun a _ ↦ (integrable_indicator_iff (hSa_amb a)).mp (harm_step a).1)]
      exact Finset.sum_congr rfl fun a _ ↦ (harm_step a).2
    have hL1_int : Integrable (L (m + 1)) M.preLaw := by
      have huniv : (Set.univ : Set (SampleSpace α K)) ∩ Y_t ⁻¹' Set.univ = Set.univ := by simp
      have h1 := (hbox_agree Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ).1
      rwa [huniv, Set.indicator_univ] at h1
    refine ⟨hL1_int, ?_⟩
    let C : Set (Set (SampleSpace α K)) :=
      {G | ∃ (F : Set (SampleSpace α K)) (B : Set α),
        MeasurableSet[A.filtration t] F ∧ MeasurableSet B ∧ G = F ∩ Y_t ⁻¹' B}
    have hC_pi : IsPiSystem C := by
      rintro _ ⟨F₁, B₁, hF₁, hB₁, rfl⟩ _ ⟨F₂, B₂, hF₂, hB₂, rfl⟩ _
      refine ⟨F₁ ∩ F₂, B₁ ∩ B₂, hF₁.inter hF₂, hB₁.inter hB₂, ?_⟩
      ext ω; simp [and_left_comm, and_assoc]
    have hC_gen : A.filtration (t + 1) = MeasurableSpace.generateFrom C := by
      rw [A.filtration_apply, obsFiltrationAux_succ, ← A.filtration_apply]
      refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
      · intro F hF
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨F, Set.univ, hF, MeasurableSet.univ, by simp⟩
      · rintro _ ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, B, MeasurableSet.univ, hB, (Set.univ_inter _).symm⟩
      · rintro _ ⟨F, B, hF, hB, rfl⟩
        have hF' : MeasurableSet[A.filtration t ⊔ MeasurableSpace.comap Y_t inferInstance] F :=
          MeasurableSpace.le_def.mp le_sup_left F hF
        have hB' : MeasurableSet[A.filtration t ⊔ MeasurableSpace.comap Y_t inferInstance]
            (Y_t ⁻¹' B) := MeasurableSpace.le_def.mp le_sup_right (Y_t ⁻¹' B) ⟨B, hB, rfl⟩
        exact hF'.inter hB'
    have hL1_nn : ∀ ω, 0 ≤ L (m + 1) ω := fun _ ↦ Real.exp_nonneg _
    let μ₁ : @Measure (SampleSpace α K) (A.filtration (t + 1)) :=
      (M.postLaw ν A_set).trim (A.filtration.le (t + 1))
    let μ₂ : @Measure (SampleSpace α K) (A.filtration (t + 1)) :=
      (M.preLaw.withDensity (fun ω ↦ ENNReal.ofReal (L (m + 1) ω))).trim (A.filtration.le (t + 1))
    have : IsFiniteMeasure μ₁ :=
      ⟨by rw [trim_measurableSet_eq (A.filtration.le (t + 1)) MeasurableSet.univ]
          exact measure_lt_top _ _⟩
    have hμ_agree : ∀ G ∈ C, μ₁ G = μ₂ G := by
      rintro _ ⟨F, B, hF, hB, rfl⟩
      have hG_ft : MeasurableSet[A.filtration (t + 1)] (F ∩ Y_t ⁻¹' B) := by
        rw [hC_gen]; exact MeasurableSpace.measurableSet_generateFrom ⟨F, B, hF, hB, rfl⟩
      have hG_amb : MeasurableSet (F ∩ Y_t ⁻¹' B) := A.filtration.le (t + 1) _ hG_ft
      rw [trim_measurableSet_eq (A.filtration.le (t + 1)) hG_ft,
        trim_measurableSet_eq (A.filtration.le (t + 1)) hG_ft,
        withDensity_apply _ hG_amb,
        ← ofReal_integral_eq_lintegral_ofReal hL1_int.integrableOn (ae_of_all _ hL1_nn),
        ← (hbox_agree F B hF hB).2, ofReal_measureReal (measure_ne_top _ _)]
    have hμ_univ : μ₁ Set.univ = μ₂ Set.univ :=
      hμ_agree Set.univ ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩
    have hμ_eq : μ₁ = μ₂ := ext_of_generate_finite C hC_gen hC_pi hμ_agree hμ_univ
    intro G hG
    rw [ht1] at hG ⊢
    have hG_amb : MeasurableSet G := A.filtration.le (t + 1) _ hG
    have h1 : μ₁ G = μ₂ G := congrFun (congrArg DFunLike.coe hμ_eq) G
    rw [trim_measurableSet_eq (A.filtration.le (t + 1)) hG,
      trim_measurableSet_eq (A.filtration.le (t + 1)) hG,
      withDensity_apply _ hG_amb,
      ← ofReal_integral_eq_lintegral_ofReal hL1_int.integrableOn (ae_of_all _ hL1_nn)] at h1
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hL1_nn ω)]
    rfl

private lemma large_x_exp_quarter_gt {ε C_lin x : ℝ} (hε : 0 < ε) (hC : 0 ≤ C_lin)
    (hx : 64 * C_lin / ε ^ 2 + 1 ≤ x) :
    C_lin * x < Real.exp ((ε / 4) * x) := by
  have h1 : 0 ≤ 64 * C_lin / ε ^ 2 := by positivity
  have hx_pos : 0 < x := by linarith
  have hexp_quad : (ε ^ 2 / 64) * x ^ 2 ≤ Real.exp ((ε / 4) * x) := by
    let u := (ε / 4) * x
    have hu_nn : 0 ≤ u := by positivity
    have h2 : u / 2 ≤ Real.exp (u / 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (u / 2))
    calc (ε ^ 2 / 64) * x ^ 2 = (u / 2) ^ 2 := by dsimp only [u]; ring
      _ ≤ (Real.exp (u / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = Real.exp u := by rw [sq, ← Real.exp_add, add_halves]
  have hB2_gt : 64 * C_lin / ε ^ 2 < x := by linarith
  have hmul_ε : 64 * C_lin < ε ^ 2 * x := by
    have h := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hB2_gt
    linarith [mul_comm x (ε ^ 2)]
  have hmul_x : 64 * C_lin * x < ε ^ 2 * x ^ 2 := by
    calc 64 * C_lin * x < (ε ^ 2 * x) * x := mul_lt_mul_of_pos_right hmul_ε hx_pos
      _ = ε ^ 2 * x ^ 2 := by ring
  have hdiv64 : C_lin * x < (ε ^ 2 / 64) * x ^ 2 := by linarith
  exact hdiv64.trans_le hexp_quad

/-- **Converse WADD lower bound**: for any `hsg : HasSubgaussianLLR M v`, nonempty `A_set`, and
`ε ∈ Set.Ioo 0 1`, there exists `γ₀ > 1` such that for all `γ ≥ γ₀`, every causal control
policy `A`, and every `A.filtration`-stopping time `T` satisfying `ENNReal.ofReal γ ≤ M.mtfa T`,
`ENNReal.ofReal ((1 - ε) * (Real.log γ / M.maxKL A_set)) ≤ M.wadd A_set A T`. -/
theorem wadd_converse_lower_bound (M : BanditQCDModel α K) {v : ℝ}
    (hsg : HasSubgaussianLLR M v) {A_set : Finset (Fin K)} (hA : A_set.Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ γ : ℝ, γ₀ ≤ γ →
      ∀ (A : ControlPolicy α K) (T : SampleSpace α K → WithTop ℕ),
        IsStoppingTime A.filtration T →
        ENNReal.ofReal γ ≤ M.mtfa T →
        ENNReal.ofReal ((1 - ε) * (Real.log γ / M.maxKL A_set)) ≤ M.wadd A_set A T := by
  classical
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
  have hI : 0 < M.maxKL A_set := M.maxKL_pos hA hsg.klDiv_pos
  let I_A := M.maxKL A_set
  let v₁ : ℝ := v + 1
  have hv₁_pos : 0 < v₁ := by have := hsg.nonneg_v; positivity
  let δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  let B₁ : ℝ := 8 * v₁ / (ε * δ ^ 2 * (1 - ε / 2) * I_A)
  let C_lin : ℝ := (4 * (1 / I_A + 1) / ε) * Real.exp ((1 + ε / 4) * I_A)
  let B₂ : ℝ := 64 * C_lin / ε ^ 2 + 1
  let B₀ : ℝ := max 1 (max B₁ B₂)
  have hB₀_ge1 : 1 ≤ B₀ := le_max_left 1 _
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
  refine ⟨Real.exp B₀, Real.one_lt_exp_iff.mpr hB₀_pos, fun γ hγ A T hT hmtfa ↦ ?_⟩
  have hγ_gt1 : 1 < γ := (Real.one_lt_exp_iff.mpr hB₀_pos).trans_le hγ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  let x : ℝ := Real.log γ
  have hx_ge_B₀ : B₀ ≤ x := by simpa [x, Real.log_exp] using Real.log_le_log (Real.exp_pos B₀) hγ
  have hx_ge1 : 1 ≤ x := hB₀_ge1.trans hx_ge_B₀
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hx_ge_B₁ : B₁ ≤ x := ((le_max_left B₁ B₂).trans (le_max_right 1 _)).trans hx_ge_B₀
  have hx_ge_B₂ : B₂ ≤ x := ((le_max_right B₁ B₂).trans (le_max_right 1 _)).trans hx_ge_B₀
  let C : ℝ := (1 - ε) * (x / I_A)
  have hC_pos : 0 < C := by positivity
  by_contra! hwadd_lt
  let N : ℕ := ⌈(1 - ε / 2) * (x / I_A)⌉₊
  have h1mε2_pos : 0 < 1 - ε / 2 := by linarith
  have hN_ge_real : (1 - ε / 2) * (x / I_A) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt_real : (N : ℝ) < (1 - ε / 2) * (x / I_A) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hC_div_N : C / (N : ℝ) ≤ 1 - ε / 2 := by
    rw [div_le_iff₀ hN_pos]
    have hsq : 1 - ε ≤ (1 - ε / 2) ^ 2 := by nlinarith
    calc C = (1 - ε) * (x / I_A) := rfl
      _ ≤ (1 - ε / 2) ^ 2 * (x / I_A) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (1 - ε / 2) * ((1 - ε / 2) * (x / I_A)) := by ring
      _ ≤ (1 - ε / 2) * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge_real h1mε2_pos.le
  let K_thresh : ℝ := (1 + δ) * (N : ℝ) * I_A
  have hK_pos : 0 < K_thresh := by positivity
  have hexp_tail_le : Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁))) ≤ ε / 4 := by
    let u : ℝ := δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)
    have hu_ge : 4 / ε ≤ u := by
      have h1 : δ ^ 2 * ((1 - ε / 2) * (x / I_A)) * I_A ^ 2 / (2 * v₁) ≤ u := by
        dsimp only [u]; gcongr
      have h2 : δ ^ 2 * ((1 - ε / 2) * (x / I_A)) * I_A ^ 2 / (2 * v₁) =
          (δ ^ 2 * (1 - ε / 2) * I_A / (2 * v₁)) * x := by
        have hI_ne : I_A ≠ 0 := hI.ne'; field_simp
      have h3 : (δ ^ 2 * (1 - ε / 2) * I_A / (2 * v₁)) * B₁ = 4 / ε := by
        dsimp only [B₁]
        have hI_ne : I_A ≠ 0 := hI.ne'
        have hv_ne : v₁ ≠ 0 := hv₁_pos.ne'
        have hε_ne : ε ≠ 0 := hε_pos.ne'
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        have h12_ne : 1 - ε / 2 ≠ 0 := h1mε2_pos.ne'
        have h2mε_ne : 2 - ε ≠ 0 := by linarith
        have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
        field_simp; ring
      calc 4 / ε = (δ ^ 2 * (1 - ε / 2) * I_A / (2 * v₁)) * B₁ := h3.symm
        _ ≤ (δ ^ 2 * (1 - ε / 2) * I_A / (2 * v₁)) * x :=
            mul_le_mul_of_nonneg_left hx_ge_B₁ (by positivity)
        _ ≤ u := by linarith
    have hu_exp : 4 / ε ≤ Real.exp u := hu_ge.trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp u))
    rw [Real.exp_neg, inv_eq_one_div]
    calc 1 / Real.exp u ≤ 1 / (4 / ε) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hu_exp
      _ = ε / 4 := by rw [one_div_div]
  let Z_true : ℕ → SampleSpace α K → ℝ := fun t ω ↦
    if A.action t ω ∈ A_set then M.llr (A.action t ω) (ω (t, A.action t ω)) else 0
  let E : ℕ → Set (SampleSpace α K) := fun k ↦ {ω | ((k * N : ℕ) : WithTop ℕ) < T ω}
  have hE_meas : ∀ k : ℕ, MeasurableSet[A.filtration (k * N)] (E k) :=
    fun k ↦ hT.measurableSet_gt (k * N)
  have hwadd_props : ∀ ν : ℕ,
      (∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T ν) (M.postLaw ν A_set) ∧
      (M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ≤ᵐ[M.postLaw ν A_set] fun _ ↦ C := by
    intro ν
    have hwadd_top : M.wadd A_set A T < ⊤ := hwadd_lt.trans ENNReal.ofReal_lt_top
    let P_cond :=
      (∀ᵐ ω ∂M.postLaw ν A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T ν) (M.postLaw ν A_set)
    have hle_iSup : @dite ℝ≥0∞ P_cond (Classical.propDecidable _)
        (fun _ ↦ essSup (fun ω ↦
          ENNReal.ofReal ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ω))
          (M.postLaw ν A_set)) (fun _ ↦ ⊤) ≤ M.wadd A_set A T :=
      le_iSup (fun n ↦ @dite ℝ≥0∞
        ((∀ᵐ ω ∂M.postLaw n A_set, T ω ≠ ⊤) ∧ Integrable (delayRV T n) (M.postLaw n A_set))
        (Classical.propDecidable _)
        (fun _ ↦ essSup (fun ω ↦
          ENNReal.ofReal ((M.postLaw n A_set)[delayRV T n | A.filtration n] ω))
          (M.postLaw n A_set)) (fun _ ↦ ⊤)) ν
    have hP : P_cond := by
      by_contra hnot
      rw [dite_eq_right hnot] at hle_iSup
      exact (hle_iSup.trans_lt hwadd_top).false
    refine ⟨hP.1, hP.2, ?_⟩
    rw [dite_eq_left hP] at hle_iSup
    have hess_le : essSup (fun ω ↦
        ENNReal.ofReal ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ω))
        (M.postLaw ν A_set) ≤ ENNReal.ofReal C := hle_iSup.trans hwadd_lt.le
    filter_upwards [ENNReal.ae_le_essSup (μ := M.postLaw ν A_set)
      (fun ω ↦ ENNReal.ofReal ((M.postLaw ν A_set)[delayRV T ν | A.filtration ν] ω))] with ω hω
    exact (ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp (hω.trans hess_le)
  let q : ℝ := Real.exp (-K_thresh) *
    ((1 - C / (N : ℝ)) - Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁))))
  have hq_ge : (ε / 4) * Real.exp (-K_thresh) ≤ q := by
    dsimp only [q]
    rw [mul_comm (ε / 4)]
    have hsub_ge : ε / 4 ≤
        (1 - C / (N : ℝ)) - Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁))) := by linarith
    exact mul_le_mul_of_nonneg_left hsub_ge (Real.exp_nonneg _)
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have hq_lt1 : q < 1 := by
    have h1 : Real.exp (-K_thresh) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hK_pos)
    have h2 : (1 - C / (N : ℝ)) - Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁))) < 1 := by
      have : 0 < C / (N : ℝ) := by positivity
      linarith [Real.exp_pos (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)))]
    calc q = Real.exp (-K_thresh) * ((1 - C / (N : ℝ)) - _) := rfl
      _ < 1 * 1 := mul_lt_mul'' h1 h2 (Real.exp_nonneg _) (by linarith)
      _ = 1 := one_mul 1
  have hstep_decay : ∀ k : ℕ, M.preLaw.real (E (k + 1)) ≤ (1 - q) * M.preLaw.real (E k) := by
    intro k
    let ν := k * N
    let P_ν := M.postLaw ν A_set
    have hνN : (k + 1) * N = ν + N := Nat.succ_mul k N
    have hEk_agree : P_ν.real (E k) = M.preLaw.real (E k) := by
      have htrim := preLaw_trim_filtration_eq_postLaw M A (Nat.le_refl ν) A_set
      have hEq : M.preLaw (E k) = P_ν (E k) := by
        rw [← trim_measurableSet_eq (A.filtration.le ν) (hE_meas k), htrim,
          trim_measurableSet_eq (A.filtration.le ν) (hE_meas k)]
      simp [measureReal_def, hEq]
    have hEk1_sub : E (k + 1) ⊆ E k := fun ω hω ↦
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.mul_le_mul_right N (Nat.le_succ k))) hω
    have hEk_amb : MeasurableSet (E k) := A.filtration.le ν _ (hE_meas k)
    have hEk1_amb : MeasurableSet (E (k + 1)) := A.filtration.le ((k + 1) * N) _ (hE_meas (k + 1))
    obtain ⟨hfin_ν, hint_ν, hce_ν⟩ := hwadd_props ν
    have hEk1_post : (N : ℝ) * P_ν.real (E (k + 1)) ≤ C * P_ν.real (E k) := by
      have hae_delay : ∀ᵐ ω ∂P_ν,
          (E (k + 1)).indicator (fun _ ↦ (N : ℝ)) ω ≤ (E k).indicator (delayRV T ν) ω := by
        filter_upwards [hfin_ν] with ω hω_ne
        by_cases h1 : ω ∈ E (k + 1)
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hEk1_sub h1)]
          lift T ω to ℕ using hω_ne with m hm
          rw [delayRV_of_coe ν hm.symm]
          have hgt : ν + N < m := by
            have hlt : (((k + 1) * N : ℕ) : WithTop ℕ) < (m : WithTop ℕ) := by
              dsimp only [E] at h1
              rw [Set.mem_ofPred_eq, ← hm] at h1
              exact h1
            rw [hνN] at hlt
            exact WithTop.coe_lt_coe.mp hlt
          exact_mod_cast (by omega : N ≤ m - ν)
        · rw [Set.indicator_of_notMem h1]
          exact Set.indicator_nonneg (fun ω' _ ↦ delayRV_nonneg T ν ω') ω
      calc (N : ℝ) * P_ν.real (E (k + 1))
          = ∫ ω, (E (k + 1)).indicator (fun _ ↦ (N : ℝ)) ω ∂P_ν := by
            rw [integral_indicator hEk1_amb, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, (E k).indicator (delayRV T ν) ω ∂P_ν :=
            integral_mono_ae ((integrable_const _).indicator hEk1_amb)
              (hint_ν.indicator hEk_amb) hae_delay
        _ = ∫ ω in E k, delayRV T ν ω ∂P_ν := integral_indicator hEk_amb
        _ = ∫ ω in E k, P_ν[delayRV T ν | A.filtration ν] ω ∂P_ν :=
            (setIntegral_condExp (A.filtration.le ν) hint_ν (hE_meas k)).symm
        _ ≤ ∫ _ in E k, C ∂P_ν :=
            setIntegral_mono_ae_restrict integrable_condExp.integrableOn
              (integrableOn_const (measure_ne_top P_ν (E k))) (ae_restrict_of_ae hce_ν)
        _ = C * P_ν.real (E k) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    let D_k : Set (SampleSpace α K) := E k \ E (k + 1)
    have hDk_ft : MeasurableSet[A.filtration (ν + N)] D_k := by
      have h1 : MeasurableSet[A.filtration (ν + N)] (E k) :=
        A.filtration.mono (Nat.le_add_right ν N) _ (hE_meas k)
      have h2 : MeasurableSet[A.filtration (ν + N)] (E (k + 1)) := by
        rw [← hνN]; exact hE_meas (k + 1)
      exact h1.diff h2
    have hDk_amb : MeasurableSet D_k := A.filtration.le (ν + N) _ hDk_ft
    have hDk_post : (1 - C / (N : ℝ)) * P_ν.real (E k) ≤ P_ν.real D_k := by
      dsimp only [D_k]
      rw [measureReal_sdiff hEk1_sub hEk1_amb (measure_ne_top P_ν _)]
      have hle : P_ν.real (E (k + 1)) ≤ (C / (N : ℝ)) * P_ν.real (E k) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hN_pos]; exact hEk1_post
      linarith
    let S_sum : SampleSpace α K → ℝ := fun ω ↦ ∑ t ∈ Finset.Ico ν (ν + N), Z_true t ω
    have hS_meas : Measurable[A.filtration (ν + N)] S_sum := by
      refine Finset.measurable_sum _ fun t ht ↦ ?_
      have ht_lt : t < ν + N := (Finset.mem_Ico.mp ht).2
      have hact_t : Measurable[A.filtration (ν + N)] (A.action t) :=
        (A.measurable_action_filtration t).mono (A.filtration.mono (by omega)) le_rfl
      have hllr_t : Measurable[A.filtration (ν + N)]
          (fun ω : SampleSpace α K ↦ M.llr (A.action t ω) (ω (t, A.action t ω))) :=
        (measurable_action_obs_llr M A t).mono (A.filtration.mono (by omega)) le_rfl
      exact Measurable.ite (hact_t (Set.toFinite _).measurableSet) hllr_t measurable_const
    let D_low : Set (SampleSpace α K) := D_k ∩ {ω | S_sum ω ≤ K_thresh}
    let D_high : Set (SampleSpace α K) := D_k ∩ {ω | K_thresh < S_sum ω}
    have hDlow_ft : MeasurableSet[A.filtration (ν + N)] D_low :=
      hDk_ft.inter (measurableSet_le hS_meas measurable_const)
    have hDlow_amb : MeasurableSet D_low := A.filtration.le (ν + N) _ hDlow_ft
    have hDhigh_amb : MeasurableSet D_high :=
      hDk_amb.inter (measurableSet_lt measurable_const
        (hS_meas.mono (A.filtration.le (ν + N)) le_rfl))
    have hD_part : P_ν.real D_k = P_ν.real D_low + P_ν.real D_high := by
      have hu : D_low ∪ D_high = D_k := by
        ext ω; simp only [D_low, D_high, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
          rcases le_or_gt (S_sum ω) K_thresh with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩⟩
      have hd : Disjoint D_low D_high := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        have hle : S_sum ω ≤ K_thresh := h1.2
        have hgt : K_thresh < S_sum ω := h2.2
        exact hgt.not_ge hle
      rw [← hu, measureReal_union hd hDhigh_amb (measure_ne_top P_ν _)]
    have hDlow_com : P_ν.real D_low ≤ Real.exp K_thresh * M.preLaw.real D_k := by
      obtain ⟨hL_int, hL_eq⟩ :=
        integrable_and_measureReal_postLaw_eq_integral_likelihoodRatio M A ν A_set N
      rw [hL_eq D_low hDlow_ft]
      calc ∫ ω in D_low, Real.exp (S_sum ω) ∂M.preLaw
          ≤ ∫ _ in D_low, Real.exp K_thresh ∂M.preLaw :=
            setIntegral_mono_on (hL_int.integrableOn)
              (integrableOn_const (measure_ne_top M.preLaw D_low)) hDlow_amb
              fun ω hω ↦ Real.exp_le_exp.mpr hω.2
        _ = Real.exp K_thresh * M.preLaw.real D_low := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ Real.exp K_thresh * M.preLaw.real D_k :=
            mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left
              (measure_ne_top M.preLaw _)) (Real.exp_nonneg _)
    have hDhigh_conc : P_ν.real D_high ≤
        Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁))) * P_ν.real (E k) := by
      let X : ℕ → SampleSpace α K → ℝ := fun j ω ↦ Z_true (ν + j) ω - I_A
      let ℱ_shift : Filtration ℕ (inferInstance : MeasurableSpace (SampleSpace α K)) :=
        { seq := fun j ↦ A.filtration (ν + j)
          mono' := fun j₁ j₂ hj ↦ A.filtration.mono (Nat.add_le_add_left hj ν)
          le' := fun j ↦ A.filtration.le (ν + j) }
      let lam : ℝ := δ * I_A / v₁
      have hlam_pos : 0 < lam := by positivity
      have hX_meas : ∀ j : ℕ, StronglyMeasurable[ℱ_shift (j + 1)] (X j) := by
        intro j
        have hact : Measurable[A.filtration (ν + j + 1)] (A.action (ν + j)) :=
          (A.measurable_action_filtration (ν + j)).mono (A.filtration.mono (Nat.le_succ _)) le_rfl
        have hllr := measurable_action_obs_llr M A (ν + j)
        have hZt : Measurable[A.filtration (ν + j + 1)] (Z_true (ν + j)) :=
          Measurable.ite (hact (Set.toFinite _).measurableSet) hllr measurable_const
        exact (hZt.sub measurable_const).stronglyMeasurable
      have hX_mgf : ∀ j : ℕ, Integrable (fun ω ↦ Real.exp (lam * X j ω)) P_ν ∧
          P_ν[fun ω ↦ Real.exp (lam * X j ω) | ℱ_shift j] ≤ᵐ[P_ν]
            fun _ ↦ Real.exp (v₁ * lam ^ 2 / 2) := by
        intro j
        let g : Fin K → α → ℝ := fun a y ↦
          if a ∈ A_set then Real.exp (lam * (M.llr a y - I_A)) else Real.exp (-lam * I_A)
        have hg_m : ∀ a, Measurable (g a) := fun a ↦ by
          dsimp only [g]; split_ifs
          · exact ((M.measurable_llr a).sub measurable_const).const_mul lam |>.exp
          · exact measurable_const
        have hmap_j : ∀ a, P_ν.map (fun ω : SampleSpace α K ↦ ω (ν + j, a)) =
            if a ∈ A_set then M.postMeasure a else M.preMeasure a := by
          intro a; rw [M.postLaw_map_eval ν A_set (ν + j) a]
          simp [Nat.le_add_right ν j]
        have hg_int_j : ∀ a, Integrable (g a) (P_ν.map (fun ω ↦ ω (ν + j, a))) := by
          intro a; rw [hmap_j a]
          by_cases ha : a ∈ A_set
          · rw [ite_eq_left ha]
            have heq : g a = fun y ↦ Real.exp (lam * (M.klDiv a - I_A)) *
                Real.exp (lam * (M.llr a y - M.klDiv a)) := by
              ext y; dsimp only [g]; rw [ite_eq_left ha, ← Real.exp_add]; congr 1; ring
            rw [heq]
            exact (hsg.hasSubgaussianMGF_postMeasure a).integrable_exp_mul lam |>.const_mul _
          · rw [ite_eq_right ha]
            have hg_eq : g a = fun _ ↦ Real.exp (-lam * I_A) := by ext y; simp [g, ha]
            rw [hg_eq]
            exact integrable_const _
        have hind_j : ∀ a : Fin K, Indep (MeasurableSpace.comap
            (fun ω : SampleSpace α K ↦ ω (ν + j, a)) inferInstance) (A.filtration (ν + j)) P_ν :=
          indep_coord_filtration A (indep_coord_fullFiltration_postLaw M ν A_set (ν + j))
        have heq_X : (fun ω ↦ Real.exp (lam * X j ω)) =
            fun ω ↦ g (A.action (ν + j) ω) (ω (ν + j, A.action (ν + j) ω)) := by
          ext ω; dsimp only [X, Z_true, g]; by_cases ha : A.action (ν + j) ω ∈ A_set <;> simp [ha]
        obtain ⟨hint_g, hce_g⟩ := integrable_and_condExp_action_obs A (ν + j) hind_j g hg_m hg_int_j
        rw [heq_X]
        refine ⟨hint_g, hce_g.le.trans (Eventually.of_forall fun ω ↦ ?_)⟩
        dsimp only
        rw [hmap_j (A.action (ν + j) ω)]
        by_cases ha : A.action (ν + j) ω ∈ A_set
        · rw [ite_eq_left ha]
          have heq : g (A.action (ν + j) ω) =
              fun y ↦ Real.exp (lam * (M.klDiv (A.action (ν + j) ω) - I_A)) *
                Real.exp (lam * (M.llr (A.action (ν + j) ω) y - M.klDiv (A.action (ν + j) ω))) := by
            ext y; dsimp only [g]; rw [ite_eq_left ha, ← Real.exp_add]; congr 1; ring
          rw [heq, integral_const_mul]
          have h1 : Real.exp (lam * (M.klDiv (A.action (ν + j) ω) - I_A)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le
              (sub_nonpos.mpr (M.le_maxKL ha)))
          have h2 : ∫ y, Real.exp (lam * (M.llr (A.action (ν + j) ω) y -
              M.klDiv (A.action (ν + j) ω))) ∂(M.postMeasure (A.action (ν + j) ω)) ≤
              Real.exp (v₁ * lam ^ 2 / 2) := by
            calc _ ≤ Real.exp (v / 2 * lam ^ 2) :=
                  hsg.exp_mgf_postMeasure_le (A.action (ν + j) ω) lam
              _ ≤ Real.exp (v₁ * lam ^ 2 / 2) :=
                  Real.exp_le_exp.mpr (by dsimp only [v₁]; nlinarith [sq_nonneg lam])
          calc Real.exp (lam * (M.klDiv (A.action (ν + j) ω) - I_A)) * _
              ≤ 1 * Real.exp (v₁ * lam ^ 2 / 2) :=
                mul_le_mul h1 h2 (integral_nonneg fun _ ↦ Real.exp_nonneg _) zero_le_one
            _ = Real.exp (v₁ * lam ^ 2 / 2) := one_mul _
        · rw [ite_eq_right ha]
          have hg_eq : g (A.action (ν + j) ω) = fun _ ↦ Real.exp (-lam * I_A) := by
            ext y; simp [g, ha]
          rw [hg_eq, integral_const, probReal_univ, one_smul]
          exact (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) hI.le)).trans
            (Real.one_le_exp (by positivity))
      have hsmg := isTestSupermartingale_subgaussianExpProcess (P := P_ν) (ℱ := ℱ_shift)
        hX_meas (fun j ↦ (hX_mgf j).1) (fun j ↦ (hX_mgf j).2)
      have hEk_F0 : MeasurableSet[ℱ_shift 0] (E k) := by simpa [ℱ_shift, ν] using hE_meas k
      have hset_int := hsmg.1.setIntegral_le (Nat.zero_le N) hEk_F0
      have h0_val : ∫ ω in E k, subgaussianExpProcess X v₁ lam 0 ω ∂P_ν = P_ν.real (E k) := by
        simp [subgaussianExpProcess_zero, smul_eq_mul]
      have hS_eq : ∀ ω, S_sum ω = (N : ℝ) * I_A + ∑ j ∈ Finset.range N, X j ω := by
        intro ω
        dsimp only [S_sum, X]
        have hshift_sum : ∑ t ∈ Finset.Ico ν (ν + N), Z_true t ω =
            ∑ j ∈ Finset.range N, Z_true (ν + j) ω := by
          rw [← Nat.Ico_zero_eq_range]
          symm
          refine Finset.sum_bij (fun j _ ↦ ν + j)
            (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
            (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
            (fun t ht ↦ by rw [Finset.mem_Ico] at ht; exact ⟨t - ν, Finset.mem_Ico.mpr
              ⟨Nat.zero_le _, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
        rw [hshift_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
      have hsub_high : D_high ⊆ E k := fun ω hω ↦ hω.1.1
      have hlow_exp : ∀ ω ∈ D_high,
          Real.exp (δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)) ≤ subgaussianExpProcess X v₁ lam N ω := by
        intro ω hω
        rw [subgaussianExpProcess_def, Real.exp_le_exp]
        have hgt : K_thresh < S_sum ω := hω.2
        rw [hS_eq ω] at hgt
        have hsum_ge : δ * (N : ℝ) * I_A ≤ ∑ j ∈ Finset.range N, X j ω := by
          dsimp only [K_thresh] at hgt; linarith
        have halg : lam * (δ * (N : ℝ) * I_A) - v₁ * lam ^ 2 * (N : ℝ) / 2 =
            δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁) := by
          dsimp only [lam]; have hv_ne : v₁ ≠ 0 := hv₁_pos.ne'; field_simp; ring
        calc δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)
            = lam * (δ * (N : ℝ) * I_A) - v₁ * lam ^ 2 * (N : ℝ) / 2 := halg.symm
          _ ≤ lam * (∑ j ∈ Finset.range N, X j ω) - v₁ * lam ^ 2 * (N : ℝ) / 2 := by
              gcongr
      have hint_M : Integrable (subgaussianExpProcess X v₁ lam N) P_ν := hsmg.1.integrable N
      have hmarkov : Real.exp (δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)) * P_ν.real D_high ≤
          P_ν.real (E k) := by
        calc Real.exp (δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)) * P_ν.real D_high
            = ∫ _ in D_high, Real.exp (δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)) ∂P_ν := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in D_high, subgaussianExpProcess X v₁ lam N ω ∂P_ν :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top P_ν D_high))
                hint_M.integrableOn hDhigh_amb hlow_exp
          _ ≤ ∫ ω in E k, subgaussianExpProcess X v₁ lam N ω ∂P_ν :=
              setIntegral_mono_set hint_M.integrableOn
                (Eventually.of_forall fun ω ↦ subgaussianExpProcess_nonneg X v₁ lam N ω)
                (Eventually.of_forall hsub_high)
          _ ≤ P_ν.real (E k) := by linarith
      calc P_ν.real D_high
          = Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁))) *
              (Real.exp (δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)) * P_ν.real D_high) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁))) * P_ν.real (E k) :=
            mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg _)
    have hDk_pre_ge : q * M.preLaw.real (E k) ≤ M.preLaw.real D_k := by
      have hlow_ge : ((1 - C / (N : ℝ)) -
          Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)))) * P_ν.real (E k) ≤
            P_ν.real D_low := by
        linarith
      have h1 : q * P_ν.real (E k) ≤ M.preLaw.real D_k := by
        calc q * P_ν.real (E k)
            = Real.exp (-K_thresh) *
                (((1 - C / (N : ℝ)) - Real.exp (-(δ ^ 2 * (N : ℝ) * I_A ^ 2 / (2 * v₁)))) *
                  P_ν.real (E k)) := by dsimp only [q]; ring
          _ ≤ Real.exp (-K_thresh) * P_ν.real D_low :=
              mul_le_mul_of_nonneg_left hlow_ge (Real.exp_nonneg _)
          _ ≤ Real.exp (-K_thresh) * (Real.exp K_thresh * M.preLaw.real D_k) :=
              mul_le_mul_of_nonneg_left hDlow_com (Real.exp_nonneg _)
          _ = M.preLaw.real D_k := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rwa [hEk_agree] at h1
    have hEk_diff : M.preLaw.real D_k = M.preLaw.real (E k) - M.preLaw.real (E (k + 1)) :=
      measureReal_sdiff hEk1_sub hEk1_amb (measure_ne_top M.preLaw _)
    linarith
  have hE_pow : ∀ k : ℕ, M.preLaw.real (E k) ≤ (1 - q) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    | succ k ih =>
      calc M.preLaw.real (E (k + 1)) ≤ (1 - q) * M.preLaw.real (E k) := hstep_decay k
        _ ≤ (1 - q) * (1 - q) ^ k := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq_lt1.le)
        _ = (1 - q) ^ (k + 1) := (pow_succ' _ k).symm
  have hmtfa_le : M.mtfa T ≤ ENNReal.ofReal ((N : ℝ) / q) := by
    rw [M.mtfa_def, lintegral_toENNReal_eq_tsum_measure_gt hT]
    have hterm_le : ∀ n : ℕ, M.preLaw {ω | (n : WithTop ℕ) < T ω} ≤
        ENNReal.ofReal ((1 - q) ^ (n / N)) := by
      intro n
      have hsub : {ω | (n : WithTop ℕ) < T ω} ⊆ E (n / N) := fun ω hω ↦
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.div_mul_le_self n N)) hω
      calc M.preLaw {ω | (n : WithTop ℕ) < T ω} ≤ M.preLaw (E (n / N)) := measure_mono hsub
        _ = ENNReal.ofReal (M.preLaw.real (E (n / N))) :=
            (ofReal_measureReal (measure_ne_top M.preLaw _)).symm
        _ ≤ ENNReal.ofReal ((1 - q) ^ (n / N)) := ENNReal.ofReal_le_ofReal (hE_pow (n / N))
    calc (∑' n : ℕ, M.preLaw {ω | (n : WithTop ℕ) < T ω})
        ≤ ∑' n : ℕ, ENNReal.ofReal ((1 - q) ^ (n / N)) := tsum_le_tsum hterm_le
      _ ≤ ENNReal.ofReal ((N : ℝ) / (1 - (1 - q))) :=
          tsum_ofReal_pow_div_le (sub_nonneg.mpr hq_lt1.le) (sub_lt_self 1 hq_pos) hN1
      _ = ENNReal.ofReal ((N : ℝ) / q) := by ring_nf
  have hNq_lt_γ : (N : ℝ) / q < γ := by
    have hK_le : K_thresh ≤ x - (ε / 4) * x + (1 + ε / 4) * I_A := by
      have hmul : (1 + δ) * (N : ℝ) * I_A ≤ (1 + δ) * ((1 - ε / 2) * (x / I_A) + 1) * I_A := by
        gcongr
      have halg : (1 + δ) * ((1 - ε / 2) * (x / I_A) + 1) * I_A =
          (1 + ε / 4) * (1 - ε / 2) * x + (1 + ε / 4) * I_A := by
        dsimp only [δ]; have hI_ne : I_A ≠ 0 := hI.ne'; field_simp
      have hquad : (1 + ε / 4) * (1 - ε / 2) * x ≤ (1 - ε / 4) * x :=
        mul_le_mul_of_nonneg_right (by nlinarith) hx_pos.le
      dsimp only [K_thresh]; linarith
    have hexp_K : Real.exp K_thresh ≤ γ * Real.exp ((1 + ε / 4) * I_A) *
        Real.exp (-((ε / 4) * x)) := by
      calc Real.exp K_thresh
          ≤ Real.exp (x - (ε / 4) * x + (1 + ε / 4) * I_A) := Real.exp_le_exp.mpr hK_le
        _ = Real.exp x * Real.exp ((1 + ε / 4) * I_A) * Real.exp (-((ε / 4) * x)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = γ * Real.exp ((1 + ε / 4) * I_A) * Real.exp (-((ε / 4) * x)) := by
            rw [Real.exp_log hγ_pos]
    have hN_lin : (N : ℝ) ≤ (1 / I_A + 1) * x := by
      have h1 : (1 - ε / 2) * (x / I_A) ≤ (1 / I_A) * x := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hx_pos.le hI.le)
      linarith
    have hClin_lt : C_lin * x < Real.exp ((ε / 4) * x) :=
      large_x_exp_quarter_gt hε_pos (by positivity) hx_ge_B₂
    have hsmall : (4 * (N : ℝ) / ε) * Real.exp ((1 + ε / 4) * I_A) *
        Real.exp (-((ε / 4) * x)) < 1 := by
      have h1 : (4 * (N : ℝ) / ε) * Real.exp ((1 + ε / 4) * I_A) ≤ C_lin * x := by
        dsimp only [C_lin]
        calc (4 * (N : ℝ) / ε) * Real.exp ((1 + ε / 4) * I_A)
            ≤ (4 * ((1 / I_A + 1) * x) / ε) * Real.exp ((1 + ε / 4) * I_A) := by gcongr
          _ = (4 * (1 / I_A + 1) / ε) * Real.exp ((1 + ε / 4) * I_A) * x := by ring
      have h2 : C_lin * x * Real.exp (-((ε / 4) * x)) < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        exact hClin_lt
      calc (4 * (N : ℝ) / ε) * Real.exp ((1 + ε / 4) * I_A) * Real.exp (-((ε / 4) * x))
          ≤ C_lin * x * Real.exp (-((ε / 4) * x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ < 1 := h2
    calc (N : ℝ) / q ≤ (N : ℝ) / ((ε / 4) * Real.exp (-K_thresh)) :=
          div_le_div_of_nonneg_left hN_pos.le (by positivity) hq_ge
      _ = (4 * (N : ℝ) / ε) * Real.exp K_thresh := by
          rw [Real.exp_neg]; field_simp
      _ ≤ (4 * (N : ℝ) / ε) * (γ * Real.exp ((1 + ε / 4) * I_A) * Real.exp (-((ε / 4) * x))) :=
          mul_le_mul_of_nonneg_left hexp_K (by positivity)
      _ = γ * ((4 * (N : ℝ) / ε) * Real.exp ((1 + ε / 4) * I_A) * Real.exp (-((ε / 4) * x))) := by
          ring
      _ < γ * 1 := mul_lt_mul_of_pos_left hsmall hγ_pos
      _ = γ := mul_one γ
  have hlt_enn : M.mtfa T < ENNReal.ofReal γ :=
    hmtfa_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hγ_pos).mpr hNq_lt_γ)
  exact hlt_enn.not_ge hmtfa

/-- **Exact asymptotic delay-ratio convergence (`→ 1`)**: along any filter `l` where `γ → ∞`,
`W → ∞`, and `W / log γ → 0`, the ratio of UCB-CuSum's worst-case expected detection delay to the
information-theoretic lower bound `log γ / M.maxKL A_set` converges to `1`. -/
theorem ucbCuSum_delay_ratio_tendsto {ι : Type*} {l : Filter ι} {γ : ι → ℝ} {W : ι → ℕ}
    (M : BanditQCDModel α K) [NeZero K] {v : ℝ} (hsg : HasSubgaussianLLR M v)
    {A_set : Finset (Fin K)} (hA : A_set.Nonempty)
    (hγ : Tendsto γ l atTop)
    (hW : Tendsto (fun n ↦ (W n : ℝ)) l atTop)
    (hW_ratio : Tendsto (fun n ↦ (W n : ℝ) / Real.log (γ n)) l (𝓝 0)) :
    Tendsto (fun n ↦
      (M.wadd A_set (ucbCuSumPolicy M v (W n))
        (cuSumStoppingTime M (ucbCuSumPolicy M v (W n)) (Real.log (γ n)))).toReal /
        (Real.log (γ n) / M.maxKL A_set)) l (𝓝 1) := by
  have hI : 0 < M.maxKL A_set := M.maxKL_pos hA hsg.klDiv_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_lt1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_lt_ε : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  obtain ⟨γ₀, hγ₀, hconv⟩ := wadd_converse_lower_bound M hsg hA ⟨hε'_pos, hε'_lt1⟩
  obtain ⟨W₀, _, δ, hδ, hopt⟩ := ucbCuSum_asymptotic_optimality M hsg hA hε'_pos
  have hev_W : ∀ᶠ n in l, W₀ ≤ W n := by
    filter_upwards [hW.eventually (eventually_ge_atTop (W₀ : ℝ))] with n hn
    exact Nat.cast_le.mp hn
  have hev_γ : ∀ᶠ n in l, max 2 γ₀ ≤ γ n := hγ.eventually (eventually_ge_atTop (max 2 γ₀))
  have hev_ratio : ∀ᶠ n in l, (W n : ℝ) / Real.log (γ n) < δ :=
    (tendsto_order.mp hW_ratio).2 δ hδ
  filter_upwards [hev_W, hev_γ, hev_ratio] with n hWn hγn hratio_n
  have hγ_gt1 : 1 < γ n := lt_of_lt_of_le (by norm_num) ((le_max_left 2 γ₀).trans hγn)
  have hγ_ge0 : γ₀ ≤ γ n := (le_max_right 2 γ₀).trans hγn
  have hb_pos : 0 < Real.log (γ n) := Real.log_pos hγ_gt1
  have hunit_pos : 0 < Real.log (γ n) / M.maxKL A_set := div_pos hb_pos hI
  have hw_δ : (W n : ℝ) ≤ δ * Real.log (γ n) := ((div_lt_iff₀ hb_pos).mp hratio_n).le
  let A_n := ucbCuSumPolicy M v (W n)
  let T_n := cuSumStoppingTime M A_n (Real.log (γ n))
  obtain ⟨hmtfa, hwadd_le⟩ := hopt (W n) hWn (γ n) hγ_gt1 hw_δ
  have hwadd_ne_top : M.wadd A_set A_n T_n ≠ ⊤ :=
    (hwadd_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hupper : (M.wadd A_set A_n T_n).toReal / (Real.log (γ n) / M.maxKL A_set) ≤ 1 + ε' := by
    have htoReal : (M.wadd A_set A_n T_n).toReal ≤
        (1 + ε') * (Real.log (γ n) / M.maxKL A_set) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hwadd_le
    exact (div_le_iff₀ hunit_pos).mpr htoReal
  have hlow_enn : ENNReal.ofReal ((1 - ε') * (Real.log (γ n) / M.maxKL A_set)) ≤
      M.wadd A_set A_n T_n :=
    hconv (γ n) hγ_ge0 A_n T_n (isStoppingTime_cuSumStoppingTime M A_n (Real.log (γ n))) hmtfa
  have hlow_real : (1 - ε') * (Real.log (γ n) / M.maxKL A_set) ≤ (M.wadd A_set A_n T_n).toReal := by
    have h1 := ENNReal.toReal_mono hwadd_ne_top hlow_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hε'_lt1.le) hunit_pos.le)] at h1
  have hlower : 1 - ε' ≤ (M.wadd A_set A_n T_n).toReal / (Real.log (γ n) / M.maxKL A_set) :=
    (le_div_iff₀ hunit_pos).mpr hlow_real
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Converse

end Papers.arxiv_2603_28563

