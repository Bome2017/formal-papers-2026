module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03392.PPRExactness

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Pure Local Differential Privacy of Step-Limited and Exact PPR (`arXiv:2607.03392`)

Proves unconditionally under standard Lean axioms the finite exponential race formula
(`argmin_scaled_exp_prob`), Theorem 3.1 Part 1 (`2 α ε`-LDP for step-limited PPR,
`thm:approximate_ppr_properties`, `main.tex:1052, 1067-1081`), and Liu et al. (2024) Theorem 4.5
(`2 α ε`-LDP for exact PPR, `main.tex:959`).

## Main definitions

- `Papers.arxiv_2607_03392.expRaceEvent`: strict-minimizer event for a finite exponential race
  with weights `w : Fin n → ℝ≥0∞`.

## Main results

- `argmin_scaled_exp_prob`: exact probability `w k / ∑ j, w j` of winning a finite exponential
  race (`main.tex:1073-1076`).
- `stepLimitedPPR_joint_isLocalDP`, `stepLimitedPPR_index_isLocalDP`,
  `stepLimitedPPR_enc_isLocalDP`, `stepLimitedPPR_dec_isLocalDP`: Theorem 3.1 Part 1 (`2 α ε`-LDP
  of `(K_n^α, Z)`, `K_n^α`, `enc_n^α` for any `x`-independent code, and decoded output `M_{K_n^α}`,
  `main.tex:1052, 1067-1081`).
- `exactPPR_joint_isLocalDP`, `exactPPR_enc_isLocalDP`: exact PPR `2 α ε`-LDP (Liu et al. 2024
  Theorem 4.5, `main.tex:959`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

/-! ### Section 1: Finite Exponential Race (`main.tex:1073-1076`) -/

/-- Strict-minimizer event `{V | (∀ j, 0 < V j) ∧ ∀ j ≠ k, V_k / w_k < V_j / w_j}` for a finite
exponential race with nonnegative extended weights `w : Fin n → ℝ≥0∞`. -/
@[expose] def expRaceEvent {n : ℕ} (w : Fin n → ℝ≥0∞) (k : Fin n) : Set (Fin n → ℝ) :=
  {V | (∀ j : Fin n, 0 < V j) ∧
    ∀ j : Fin n, j ≠ k → ENNReal.ofReal (V k) / w k < ENNReal.ofReal (V j) / w j}

/-- Measurability of `expRaceEvent`. -/
theorem measurableSet_expRaceEvent {n : ℕ} (w : Fin n → ℝ≥0∞) (k : Fin n) :
    MeasurableSet (expRaceEvent w k) := by
  have heq : expRaceEvent w k =
      (⋂ j : Fin n, {V : Fin n → ℝ | 0 < V j}) ∩
      (⋂ j : Fin n, ⋂ (_ : j ≠ k),
        {V : Fin n → ℝ | ENNReal.ofReal (V k) / w k < ENNReal.ofReal (V j) / w j}) := by
    ext V; simp [expRaceEvent]
  rw [heq]
  refine (MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt
        ((ENNReal.measurable_ofReal.comp (measurable_pi_apply k)).div_const (w k))
        ((ENNReal.measurable_ofReal.comp (measurable_pi_apply j)).div_const (w j)))

/-- The strict-minimizer events `expRaceEvent w k` are pairwise disjoint in `k`. -/
theorem pairwise_disjoint_expRaceEvent {n : ℕ} (w : Fin n → ℝ≥0∞) :
    Pairwise (Disjoint on expRaceEvent w) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro V h1 h2
  exact lt_asymm (h1.2 k₂ hne.symm) (h2.2 k₁ hne)

private lemma expMeasure_one_Ioi {c : ℝ} (hc : 0 ≤ c) :
    expMeasure 1 (Ioi c) = ENNReal.ofReal (Real.exp (-c)) := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h := TauCeti.Probability.measureReal_Ioi_expMeasure (r := 1) one_pos c
  rw [ite_eq_left hc, one_mul] at h
  rw [← ofReal_measureReal (μ := expMeasure 1) (s := Ioi c), h]

private lemma expMeasure_one_race_factor {w_k w_j : ℝ≥0∞} (hwk0 : w_k ≠ 0) (hwktop : w_k ≠ ∞)
    (hwjtop : w_j ≠ ∞) {v : ℝ} (hv : 0 < v) :
    expMeasure 1 {u : ℝ | 0 < u ∧ ENNReal.ofReal v / w_k < ENNReal.ofReal u / w_j} =
      ENNReal.ofReal (Real.exp (-((w_j.toReal / w_k.toReal) * v))) := by
  have hwk_pos : 0 < w_k.toReal := ENNReal.toReal_pos hwk0 hwktop
  rcases eq_or_ne w_j 0 with rfl | hwj0
  · have hset : {u : ℝ | 0 < u ∧ ENNReal.ofReal v / w_k < ENNReal.ofReal u / 0} = Ioi (0 : ℝ) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro hu
      have hu0 : ENNReal.ofReal u ≠ 0 := (ENNReal.ofReal_pos.mpr hu).ne'
      rw [ENNReal.div_zero hu0]
      exact ENNReal.div_lt_top ENNReal.ofReal_ne_top hwk0
    rw [hset, expMeasure_one_Ioi le_rfl]
    simp
  · have hwj_pos : 0 < w_j.toReal := ENNReal.toReal_pos hwj0 hwjtop
    set c : ℝ := (w_j.toReal / w_k.toReal) * v
    have hc_pos : 0 < c := by positivity
    have hdiv_eq (x : ℝ) {w : ℝ≥0∞} (hw_pos : 0 < w.toReal) (hw_top : w ≠ ∞) :
        ENNReal.ofReal x / w = ENNReal.ofReal (x / w.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hw_top]
      rw [ENNReal.ofReal_div_of_pos hw_pos]
    have hset : {u : ℝ | 0 < u ∧ ENNReal.ofReal v / w_k < ENNReal.ofReal u / w_j} = Ioi c := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor
      · rintro ⟨hu, hlt⟩
        rw [hdiv_eq v hwk_pos hwktop, hdiv_eq u hwj_pos hwjtop,
          ENNReal.ofReal_lt_ofReal_iff (div_pos hu hwj_pos)] at hlt
        have hmul := mul_lt_mul_of_pos_right hlt hwj_pos
        rw [div_mul_cancel₀ _ hwj_pos.ne'] at hmul
        refine hmul.trans_eq' ?_
        simp only [c]; ring
      · intro hu
        have hu_pos : 0 < u := lt_trans hc_pos hu
        refine ⟨hu_pos, ?_⟩
        rw [hdiv_eq v hwk_pos hwktop, hdiv_eq u hwj_pos hwjtop,
          ENNReal.ofReal_lt_ofReal_iff (div_pos hu_pos hwj_pos),
          div_lt_div_iff₀ hwk_pos hwj_pos]
        have hmul := mul_lt_mul_of_pos_right hu hwk_pos
        have hlhs : c * w_k.toReal = v * w_j.toReal := by
          simp only [c]; field_simp [hwk_pos.ne']
        linarith
    rw [hset, expMeasure_one_Ioi hc_pos.le]

/-- **Exact finite exponential race probability** (`main.tex:1073-1076`): for independent
`V_0, ..., V_{n-1} ~ Exp(1)` and finite weights `w : Fin n → ℝ≥0∞` with `∑ j, w j > 0`,
`P(V_k / w_k < V_j / w_j for all j ≠ k) = w_k / ∑ j, w_j`. -/
theorem argmin_scaled_exp_prob {n : ℕ} {w : Fin n → ℝ≥0∞} (hw_top : ∀ j, w j ≠ ∞)
    (hw_pos : 0 < ∑ j : Fin n, w j) (k : Fin n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1) (expRaceEvent w k) =
      w k / ∑ j : Fin n, w j := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rcases eq_or_ne (w k) 0 with hwk0 | hwk0
  · have hempty : expRaceEvent w k = ∅ := by
      ext V
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hV
      have hex : ∃ j : Fin n, w j ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ j : Fin n, w j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
        exact hw_pos.ne' h0
      obtain ⟨j, hj0⟩ := hex
      have hjk : j ≠ k := fun heq ↦ hj0 (heq ▸ hwk0)
      have hlt := hV.2 j hjk
      have hvk : ENNReal.ofReal (V k) ≠ 0 := (ENNReal.ofReal_pos.mpr (hV.1 k)).ne'
      rw [hwk0, ENNReal.div_zero hvk] at hlt
      exact not_top_lt hlt
    rw [hempty, measure_empty, hwk0, ENNReal.zero_div]
  · cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      have hwk_pos : 0 < (w k).toReal := ENNReal.toReal_pos hwk0 (hw_top k)
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ expMeasure 1) k
      have hpre_meas : MeasurableSet (e.symm ⁻¹' expRaceEvent w k) :=
        (measurableSet_expRaceEvent w k).preimage e.symm.measurable
      have hrew : (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1) (expRaceEvent w k) =
          ∫⁻ v, (Measure.pi fun _ : Fin m ↦ expMeasure 1)
            (Prod.mk v ⁻¹' (e.symm ⁻¹' expRaceEvent w k)) ∂expMeasure 1 := by
        rw [← hmp.symm.map_eq, Measure.map_apply e.symm.measurable (measurableSet_expRaceEvent w k),
          Measure.prod_apply hpre_meas]
      rw [hrew]
      set S_other : ℝ := ∑ j : Fin m, (w (k.succAbove j)).toReal
      have hS_nn : 0 ≤ S_other := Finset.sum_nonneg fun j _ ↦ ENNReal.toReal_nonneg
      have hinner : ∀ᵐ v ∂expMeasure 1,
          (Measure.pi fun _ : Fin m ↦ expMeasure 1)
            (Prod.mk v ⁻¹' (e.symm ⁻¹' expRaceEvent w k)) =
            ENNReal.ofReal (Real.exp (-(S_other / (w k).toReal * v))) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
        have he_same (V' : Fin m → ℝ) : e.symm (v, V') k = v := by
          simp [e]
        have he_succ (V' : Fin m → ℝ) (j : Fin m) : e.symm (v, V') (k.succAbove j) = V' j := by
          simp [e]
        have hslice : Prod.mk v ⁻¹' (e.symm ⁻¹' expRaceEvent w k) =
            Set.univ.pi fun j : Fin m ↦
              {u : ℝ | 0 < u ∧
                ENNReal.ofReal v / w k < ENNReal.ofReal u / w (k.succAbove j)} := by
          ext V'
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, expRaceEvent]
          constructor
          · rintro ⟨hpos, hlt⟩ j
            have h1 := hpos (k.succAbove j)
            have h2 := hlt (k.succAbove j) (Fin.succAbove_ne k j)
            rw [he_succ] at h1 h2
            rw [he_same] at h2
            exact ⟨h1, h2⟩
          · intro hV'
            refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
            · by_cases hik : i = k
              · subst hik; rw [he_same]; exact hv
              · rcases Fin.exists_succAbove_eq hik with ⟨j, rfl⟩
                rw [he_succ]; exact (hV' j).1
            · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
              rw [he_same, he_succ]
              exact (hV' j).2
        rw [hslice, Measure.pi_pi]
        calc
          ∏ j : Fin m, expMeasure 1
              {u : ℝ | 0 < u ∧ ENNReal.ofReal v / w k < ENNReal.ofReal u / w (k.succAbove j)}
            = ∏ j : Fin m,
                ENNReal.ofReal (Real.exp (-((w (k.succAbove j)).toReal / (w k).toReal * v))) :=
              Finset.prod_congr rfl fun j _ ↦
                expMeasure_one_race_factor hwk0 (hw_top k) (hw_top (k.succAbove j)) hv
          _ = ENNReal.ofReal
                (∏ j : Fin m, Real.exp (-((w (k.succAbove j)).toReal / (w k).toReal * v))) := by
              rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le]
          _ = ENNReal.ofReal (Real.exp (-(S_other / (w k).toReal * v))) := by
              rw [← Real.exp_sum]
              congr 2
              simp only [S_other, Finset.sum_div, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [lintegral_congr_ae hinner]
      set lam : ℝ := 1 + S_other / (w k).toReal
      have hlam : 0 < lam := by
        have : 0 ≤ S_other / (w k).toReal := div_nonneg hS_nn hwk_pos.le
        linarith
      have hpdf_meas : Measurable (ProbabilityTheory.exponentialPDF 1) := by
        unfold ProbabilityTheory.exponentialPDF
        exact (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
      have hf_meas : Measurable (fun v : ℝ ↦
          ENNReal.ofReal (Real.exp (-(S_other / (w k).toReal * v)))) := by fun_prop
      have hexp_int :
          ∫⁻ v, ENNReal.ofReal (Real.exp (-(S_other / (w k).toReal * v))) ∂expMeasure 1 =
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (0 : ℝ) * Real.exp (-(lam * v))) := by
        rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
          lintegral_withDensity_eq_lintegral_mul₀ hpdf_meas.aemeasurable hf_meas.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
        rw [Pi.mul_apply, ProbabilityTheory.exponentialPDF_of_nonneg (Set.mem_Ioi.mp hv).le,
          one_mul, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          Real.rpow_zero, one_mul]
        congr 2
        simp only [lam]; ring
      rw [hexp_int, lintegral_exp_rpow_Ioi hlam (by norm_num)]
      have hsum_top : ∑ j : Fin (m + 1), w j ≠ ∞ :=
        ENNReal.sum_ne_top.mpr fun j _ ↦ hw_top j
      have hsum_toReal : (∑ j : Fin (m + 1), w j).toReal = (w k).toReal + S_other := by
        rw [ENNReal.toReal_sum (fun j _ ↦ hw_top j), Fin.sum_univ_succAbove _ k]
      have hsum_pos_real : 0 < (∑ j : Fin (m + 1), w j).toReal :=
        ENNReal.toReal_pos hw_pos.ne' hsum_top
      rw [add_zero, Real.Gamma_one, Real.rpow_one]
      have hval : 1 / lam = (w k).toReal / (∑ j : Fin (m + 1), w j).toReal := by
        rw [hsum_toReal]
        simp only [lam]
        have hden : (w k).toReal + S_other ≠ 0 := by linarith
        field_simp [hwk_pos.ne', hden]
      rw [hval, ENNReal.ofReal_div_of_pos hsum_pos_real, ENNReal.ofReal_toReal (hw_top k),
        ENNReal.ofReal_toReal hsum_top]

/-- Almost surely under i.i.d. `Exp(1)` variables, a finite exponential race with finite weights
of positive total sum has a unique strict winner. -/
theorem ae_exists_expRaceEvent {n : ℕ} {w : Fin n → ℝ≥0∞} (hw_top : ∀ j, w j ≠ ∞)
    (hw_pos : 0 < ∑ j : Fin n, w j) :
    ∀ᵐ V ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1), ∃ k : Fin n, V ∈ expRaceEvent w k := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hsum_top : ∑ j : Fin n, w j ≠ ∞ := ENNReal.sum_ne_top.mpr fun j _ ↦ hw_top j
  have hunion : (Measure.pi fun _ : Fin n ↦ expMeasure 1) (⋃ k : Fin n, expRaceEvent w k) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_expRaceEvent w) (measurableSet_expRaceEvent w),
      tsum_fintype]
    simp_rw [argmin_scaled_exp_prob hw_top hw_pos, ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ENNReal.inv_mul_cancel hw_pos.ne' hsum_top]
  have hmeas : MeasurableSet (⋃ k : Fin n, expRaceEvent w k) :=
    MeasurableSet.iUnion (measurableSet_expRaceEvent w)
  have hcompl :
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) (⋃ k : Fin n, expRaceEvent w k)ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hunion, tsub_self]
  have hae : ∀ᵐ V ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1),
      V ∈ ⋃ k : Fin n, expRaceEvent w k := ae_iff.mpr hcompl
  exact hae.mono fun V hV ↦ Set.mem_iUnion.mp hV

/-! ### Section 2: Step-Limited PPR Pure `2 α ε`-LDP (Theorem 3.1 Part 1, `main.tex:1052`) -/

private lemma measurePreserving_restrictFin {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (f : ℕ → α) (i : Fin n) ↦ f i.val)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine ⟨Measurable.of_eval fun i ↦ measurable_pi_apply i.val, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (f : ℕ → α) (i : Fin n) ↦ f i.val) ⁻¹' Set.univ.pi s =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if h : k < n then s ⟨k, h⟩ else Set.univ) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hf k hk; rw [dite_eq_left hk]; exact hf ⟨k, hk⟩
    · intro hf i; have := hf i.val i.isLt; rwa [dite_eq_left i.isLt] at this
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) (fun k hk ↦ by
    rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _), Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [dite_eq_left i.isLt]

private lemma isLocalDP_nonneg_of_prob {X 𝓜 : Type*} [MeasurableSpace 𝓜]
    {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {ε : ℝ} (hldp : IsLocalDP P ε)
    (x : X) : 0 ≤ ε := by
  have h := hldp x x Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one] at h
  have h1 : (1 : ℝ) ≤ Real.exp ε := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos ε).le] at h
    exact h
  exact Real.one_le_exp_iff.mp h1

/-- **Theorem 3.1 Part 1 (canonical space)**: for any `ε`-LDP mechanism `P` dominated by `Q`,
`α > 0`, and `n > 0`, the joint pair `(K_n^α(x, Z, V), Z)` on `(PPRSpace 𝓜, pprMeasure Q)` is
`2 α ε`-LDP (`thm:approximate_ppr_properties` Part 1, `main.tex:1052, 1067-1081`). -/
theorem stepLimitedPPR_joint_isLocalDP_canonical {X 𝓜 : Type*} [MeasurableSpace 𝓜]
    {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {Q : Measure 𝓜}
    [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε) (hPQ : ∀ x, P x ≪ Q)
    (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    IsLocalDP
      (fun x ↦ (pprMeasure Q).map (fun ω : PPRSpace 𝓜 ↦
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q)
          (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k) ω, (ω.1, ω.2.1))))
      (2 * α * ε) := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  classical
  intro x x' S hS
  have hε : 0 ≤ ε := isLocalDP_nonneg_of_prob hldp x
  let r : X → 𝓜 → ℝ≥0∞ := fun y ↦ (P y).rnDeriv Q
  have hr_meas (y : X) : Measurable (r y) := Measure.measurable_rnDeriv (P y) Q
  let K_n : X → PPRSpace 𝓜 → ℕ := fun y ↦
    stepLimitedPPRIndex n α (r y) (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k)
  have hK_meas (y : X) : Measurable (K_n y) :=
    measurable_stepLimitedPPRIndex n (hr_meas y)
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hpair_meas (y : X) : Measurable (fun ω : PPRSpace 𝓜 ↦ (K_n y ω, (ω.1, ω.2.1))) :=
    (hK_meas y).prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let μM : Measure (ℕ → 𝓜) := Measure.infinitePi fun _ : ℕ ↦ Q
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let μV : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let μZ : Measure ((ℕ → 𝓜) × (ℕ → ℝ)) := μM.prod μE
  let eAssoc : PPRSpace 𝓜 ≃ᵐ ((ℕ → 𝓜) × (ℕ → ℝ)) × (ℕ → ℝ) :=
    (MeasurableEquiv.prodAssoc (α := ℕ → 𝓜) (β := ℕ → ℝ) (γ := ℕ → ℝ)).symm
  have hmp_assoc : MeasurePreserving eAssoc (pprMeasure Q) (μZ.prod μV) :=
    measurePreserving_prodAssoc_pprMeasure Q
  have hmap_eq (y : X) :
      (pprMeasure Q).map (fun ω : PPRSpace 𝓜 ↦ (K_n y ω, (ω.1, ω.2.1))) S =
        ∫⁻ z : (ℕ → 𝓜) × (ℕ → ℝ),
          ∑ k ∈ Finset.range n,
            (if (k, z) ∈ S then μV {V : ℕ → ℝ | K_n y (z.1, z.2, V) = k} else 0) ∂μZ := by
    rw [Measure.map_apply (hpair_meas y) hS]
    have hpre_meas : MeasurableSet ((fun ω : PPRSpace 𝓜 ↦ (K_n y ω, (ω.1, ω.2.1))) ⁻¹' S) :=
      (hpair_meas y) hS
    rw [← hmp_assoc.symm.map_eq, Measure.map_apply eAssoc.symm.measurable hpre_meas,
      Measure.prod_apply (eAssoc.symm.measurable hpre_meas)]
    refine lintegral_congr fun z ↦ ?_
    have hslice : Prod.mk z ⁻¹' (eAssoc.symm ⁻¹'
        ((fun ω : PPRSpace 𝓜 ↦ (K_n y ω, (ω.1, ω.2.1))) ⁻¹' S)) =
        ⋃ k ∈ Finset.range n,
          (if (k, z) ∈ S then {V : ℕ → ℝ | K_n y (z.1, z.2, V) = k} else ∅) := by
      ext V
      have he_val : eAssoc.symm (z, V) = (z.1, z.2, V) := rfl
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, he_val]
      constructor
      · intro hV
        refine ⟨K_n y (z.1, z.2, V),
          stepLimitedPPRIndex_lt hn α (r y) _ _ _ (z.1, z.2, V), ?_⟩
        rw [ite_eq_left hV]
        rfl
      · rintro ⟨k, _, hk⟩
        by_cases hkz : (k, z) ∈ S
        · rw [ite_eq_left hkz] at hk
          have heq : K_n y (z.1, z.2, V) = k := hk
          rwa [heq]
        · rw [ite_eq_right hkz] at hk
          exact hk.elim
    rw [hslice, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro V h1 h2
      by_cases hk1 : (k₁, z) ∈ S <;> by_cases hk2 : (k₂, z) ∈ S
      · rw [ite_eq_left hk1] at h1
        rw [ite_eq_left hk2] at h2
        exact hne (h1.symm.trans h2)
      · rw [ite_eq_right hk2] at h2; exact h2
      · rw [ite_eq_right hk1] at h1; exact h1
      · rw [ite_eq_right hk1] at h1; exact h1
    · intro k _
      split_ifs
      · exact ((hK_meas y).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (measurableSet_singleton k)
      · exact MeasurableSet.empty
  rw [hmap_eq x, hmap_eq x', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hgood_M : ∀ᵐ M ∂μM, ∀ j : Fin n,
      r x (M j.val) ≠ ∞ ∧ r x' (M j.val) ≠ ∞ ∧
      ENNReal.ofReal (Real.exp (-ε)) * r x' (M j.val) ≤ r x (M j.val) ∧
      r x (M j.val) ≤ ENNReal.ofReal (Real.exp ε) * r x' (M j.val) := by
    have hsingle : ∀ᵐ m ∂Q,
        r x m ≠ ∞ ∧ r x' m ≠ ∞ ∧
        ENNReal.ofReal (Real.exp (-ε)) * r x' m ≤ r x m ∧
        r x m ≤ ENNReal.ofReal (Real.exp ε) * r x' m := by
      have hx_int : ∫⁻ m, r x m ∂Q ≠ ∞ := by
        rw [Measure.lintegral_rnDeriv (hPQ x), measure_univ]
        exact ENNReal.one_ne_top
      have hx'_int : ∫⁻ m, r x' m ∂Q ≠ ∞ := by
        rw [Measure.lintegral_rnDeriv (hPQ x'), measure_univ]
        exact ENNReal.one_ne_top
      have hx_fin : ∀ᵐ m ∂Q, r x m ≠ ∞ :=
        (ae_lt_top (hr_meas x) hx_int).mono fun _ h ↦ h.ne
      have hx'_fin : ∀ᵐ m ∂Q, r x' m ≠ ∞ :=
        (ae_lt_top (hr_meas x') hx'_int).mono fun _ h ↦ h.ne
      filter_upwards [hx_fin, hx'_fin, hldp.ae_rnDeriv_bounds hPQ x x'] with m h1 h2 h3
      exact ⟨h1, h2, h3.1, h3.2⟩
    rw [ae_all_iff]
    intro j
    have hmp_j : MeasurePreserving (fun M : ℕ → 𝓜 ↦ M j.val) μM Q :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ Q) j).comp
        (measurePreserving_restrictFin Q n)
    exact hmp_j.quasiMeasurePreserving.ae hsingle
  have hgood_E : ∀ᵐ E ∂μE, ∀ j : Fin n, 0 < E j.val := by
    rw [ae_all_iff]
    intro j
    have hmp_j : MeasurePreserving (fun E : ℕ → ℝ ↦ E j.val) μE (expMeasure 1) :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j).comp
        (measurePreserving_restrictFin (expMeasure 1) n)
    exact hmp_j.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  have hgood_Z : ∀ᵐ z : (ℕ → 𝓜) × (ℕ → ℝ) ∂μZ,
      (∀ j : Fin n, r x (z.1 j.val) ≠ ∞ ∧ r x' (z.1 j.val) ≠ ∞ ∧
        ENNReal.ofReal (Real.exp (-ε)) * r x' (z.1 j.val) ≤ r x (z.1 j.val) ∧
        r x (z.1 j.val) ≤ ENNReal.ofReal (Real.exp ε) * r x' (z.1 j.val)) ∧
      (∀ j : Fin n, 0 < z.2 j.val) :=
    (Measure.quasiMeasurePreserving_fst.ae hgood_M).and
      (Measure.quasiMeasurePreserving_snd.ae hgood_E)
  refine lintegral_mono_ae ?_
  filter_upwards [hgood_Z] with z ⟨hMz, hEz⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk_range ↦ ?_
  by_cases hkz : (k, z) ∈ S
  · rw [ite_eq_left hkz, ite_eq_left hkz]
    have hkn : k < n := Finset.mem_range.mp hk_range
    let kFin : Fin n := ⟨k, hkn⟩
    have hT_pos (j : Fin n) : 0 < pprArrivalTime z.2 j.val :=
      pprArrivalTime_pos fun i hi ↦ hEz ⟨i, lt_of_le_of_lt hi j.isLt⟩
    let wx : Fin n → ℝ≥0∞ := fun j ↦
      (r x (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val)) ^ α
    let wx' : Fin n → ℝ≥0∞ := fun j ↦
      (r x' (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val)) ^ α
    have hwx_top (j : Fin n) : wx j ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hα.le
        (ENNReal.div_ne_top (hMz j).1 (ENNReal.ofReal_pos.mpr (hT_pos j)).ne')
    have hwx'_top (j : Fin n) : wx' j ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hα.le
        (ENNReal.div_ne_top (hMz j).2.1 (ENNReal.ofReal_pos.mpr (hT_pos j)).ne')
    have hwx_bounds (j : Fin n) :
        ENNReal.ofReal (Real.exp (-(α * ε))) * wx' j ≤ wx j ∧
          wx j ≤ ENNReal.ofReal (Real.exp (α * ε)) * wx' j := by
      have hdiv_le : r x (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val) ≤
          ENNReal.ofReal (Real.exp ε) *
            (r x' (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val)) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
        exact mul_le_mul_right (hMz j).2.2.2 _
      have hdiv_ge : ENNReal.ofReal (Real.exp (-ε)) *
            (r x' (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val)) ≤
          r x (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
        exact mul_le_mul_right (hMz j).2.2.1 _
      have hpow_pos : ENNReal.ofReal (Real.exp ε) ^ α = ENNReal.ofReal (Real.exp (α * ε)) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul, mul_comm]
      have hpow_neg : ENNReal.ofReal (Real.exp (-ε)) ^ α =
          ENNReal.ofReal (Real.exp (-(α * ε))) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos (-ε)), ← Real.exp_mul]
        congr 2; ring
      constructor
      · calc
          ENNReal.ofReal (Real.exp (-(α * ε))) * wx' j
            = (ENNReal.ofReal (Real.exp (-ε)) *
                (r x' (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val))) ^ α := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le, hpow_neg]
          _ ≤ wx j := ENNReal.rpow_le_rpow hdiv_ge hα.le
      · calc
          wx j ≤ (ENNReal.ofReal (Real.exp ε) *
              (r x' (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val))) ^ α :=
            ENNReal.rpow_le_rpow hdiv_le hα.le
          _ = ENNReal.ofReal (Real.exp (α * ε)) * wx' j := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le, hpow_pos]
    by_cases hsum0 : ∑ j : Fin n, wx j = 0
    · have hwx_zero (j : Fin n) : wx j = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j)
      have hwx'_zero (j : Fin n) : wx' j = 0 := by
        have hle := (hwx_bounds j).1
        rw [hwx_zero j, nonpos_iff_eq_zero, mul_eq_zero] at hle
        exact hle.resolve_left (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hV_pos : ∀ᵐ V ∂μV, ∀ j : Fin n, 0 < V j.val := by
        rw [ae_all_iff]
        intro j
        have hmp_j : MeasurePreserving (fun V : ℕ → ℝ ↦ V j.val) μV (expMeasure 1) :=
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j).comp
            (measurePreserving_restrictFin (expMeasure 1) n)
        exact hmp_j.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
      have hK_eq_ae : ∀ᵐ V ∂μV, K_n x (z.1, z.2, V) = K_n x' (z.1, z.2, V) := by
        filter_upwards [hV_pos] with V hVp
        have hs_top (y : X)
            (hy_zero : ∀ j : Fin n,
              (r y (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val)) ^ α = 0)
            (j : Fin n) :
            pprScore α (r y) (z.1 j.val) (pprArrivalTime z.2 j.val) (V j.val) = ∞ := by
          rw [pprScore_eq_div_weight hα (hT_pos j) (hVp j), hy_zero j,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hVp j)).ne']
        have hK_zero (y : X)
            (hy_zero : ∀ j : Fin n,
              (r y (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val)) ^ α = 0) :
            K_n y (z.1, z.2, V) = 0 :=
          stepLimitedPPRIndex_eq_zero_of_min hn fun j hj ↦ by
            rw [hs_top y hy_zero ⟨0, hn⟩, hs_top y hy_zero ⟨j, hj⟩]
        rw [hK_zero x hwx_zero, hK_zero x' hwx'_zero]
      have hset_eq : {V : ℕ → ℝ | K_n x (z.1, z.2, V) = k} =ᵐ[μV]
          {V : ℕ → ℝ | K_n x' (z.1, z.2, V) = k} :=
        hK_eq_ae.mono fun V hV ↦ by simp [hV]
      rw [measure_congr hset_eq]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 * α * ε)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
      simpa only [one_mul] using mul_le_mul_left h1 (μV {V : ℕ → ℝ | K_n x' (z.1, z.2, V) = k})
    · have hsum_pos : 0 < ∑ j : Fin n, wx j := pos_iff_ne_zero.mpr hsum0
      have hsum'_pos : 0 < ∑ j : Fin n, wx' j := by
        by_contra h0
        have heq0 : ∑ j : Fin n, wx' j = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        have hle : ∑ j : Fin n, wx j ≤
            ENNReal.ofReal (Real.exp (α * ε)) * ∑ j : Fin n, wx' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ (hwx_bounds j).2
        rw [heq0, mul_zero] at hle
        exact hsum0 (nonpos_iff_eq_zero.mp hle)
      have hmp_res := measurePreserving_restrictFin (expMeasure 1) n
      have hprob_eq (y : X) (wy : Fin n → ℝ≥0∞)
          (hwy_def : ∀ j : Fin n,
            wy j = (r y (z.1 j.val) / ENNReal.ofReal (pprArrivalTime z.2 j.val)) ^ α)
          (hwy_top : ∀ j : Fin n, wy j ≠ ∞) (hwy_pos : 0 < ∑ j : Fin n, wy j) :
          μV {V : ℕ → ℝ | K_n y (z.1, z.2, V) = k} = wy kFin / ∑ j : Fin n, wy j := by
        have hpre_eq : {V : ℕ → ℝ | K_n y (z.1, z.2, V) = k} =ᵐ[μV]
            (fun (V : ℕ → ℝ) (i : Fin n) ↦ V i.val) ⁻¹' expRaceEvent wy kFin := by
          have hae_ex : ∀ᵐ V ∂μV, ∃ m : Fin n,
              (fun i : Fin n ↦ V i.val) ∈ expRaceEvent wy m :=
            hmp_res.quasiMeasurePreserving.ae (ae_exists_expRaceEvent hwy_top hwy_pos)
          filter_upwards [hae_ex] with V ⟨m, hm⟩
          have hKm : K_n y (z.1, z.2, V) = m.val := by
            refine stepLimitedPPRIndex_eq_of_strict_min m.isLt fun j hj hne ↦ ?_
            let jFin : Fin n := ⟨j, hj⟩
            have hne' : jFin ≠ m := fun h ↦ hne (congrArg Fin.val h)
            rw [pprScore_eq_div_weight hα (hT_pos m) (hm.1 m),
              pprScore_eq_div_weight hα (hT_pos jFin) (hm.1 jFin),
              ← hwy_def m, ← hwy_def jFin]
            exact hm.2 jFin hne'
          simp only [Set.mem_preimage, hKm]
          constructor
          · intro hmk
            have heqm : m = kFin := Fin.ext hmk
            rwa [← heqm]
          · intro hk_mem
            by_contra hne
            have hne' : m ≠ kFin := fun h ↦ hne (congrArg Fin.val h)
            exact Set.disjoint_left.mp (pairwise_disjoint_expRaceEvent wy hne') hm hk_mem
        rw [measure_congr hpre_eq, hmp_res.measure_preimage
          (measurableSet_expRaceEvent wy kFin).nullMeasurableSet,
          argmin_scaled_exp_prob hwy_top hwy_pos kFin]
      rw [hprob_eq x wx (fun _ ↦ rfl) hwx_top hsum_pos,
        hprob_eq x' wx' (fun _ ↦ rfl) hwx'_top hsum'_pos]
      have hden_ge : ENNReal.ofReal (Real.exp (-(α * ε))) * ∑ j : Fin n, wx' j ≤
          ∑ j : Fin n, wx j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ (hwx_bounds j).1
      calc
        wx kFin / ∑ j : Fin n, wx j
          ≤ (ENNReal.ofReal (Real.exp (α * ε)) * wx' kFin) /
              (ENNReal.ofReal (Real.exp (-(α * ε))) * ∑ j : Fin n, wx' j) :=
            ENNReal.div_le_div (hwx_bounds kFin).2 hden_ge
        _ = (ENNReal.ofReal (Real.exp (α * ε)) / ENNReal.ofReal (Real.exp (-(α * ε)))) *
              (wx' kFin / ∑ j : Fin n, wx' j) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
                (Real.exp_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top),
              ENNReal.div_eq_inv_mul (a := ENNReal.ofReal (Real.exp (α * ε))),
              ENNReal.div_eq_inv_mul (a := wx' kFin)]
            ring
        _ = ENNReal.ofReal (Real.exp (2 * α * ε)) * (wx' kFin / ∑ j : Fin n, wx' j) := by
            congr 1
            rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
            congr 2; ring
  · rw [ite_eq_right hkz, ite_eq_right hkz, mul_zero]

private lemma aemeasurable_stepLimitedPPR_joint {Ω 𝓜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓜] {μ : Measure Ω} {Q : Measure 𝓜} {n : ℕ} {α : ℝ} {r : 𝓜 → ℝ≥0∞}
    (hr : Measurable r) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    AEMeasurable (fun ω ↦
      (stepLimitedPPRIndex n α r M E V ω, (fun k ↦ M k ω, fun k ↦ E k ω))) μ ∧
    μ.map (fun ω ↦ (stepLimitedPPRIndex n α r M E V ω, (fun k ↦ M k ω, fun k ↦ E k ω))) =
      (pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦
        (stepLimitedPPRIndex n α r
          (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) p, (p.1, p.2.1))) := by
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let g : PPRSpace 𝓜 → ℕ × (ℕ → 𝓜) × (ℕ → ℝ) := fun p ↦
    (stepLimitedPPRIndex n α r
      (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) p, (p.1, p.2.1))
  have hg : Measurable g :=
    (measurable_stepLimitedPPRIndex n hr
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hcomp : (fun ω ↦ (stepLimitedPPRIndex n α r M E V ω,
      (fun k ↦ M k ω, fun k ↦ E k ω))) = g ∘ Φ := by
    funext ω
    simp only [g, Φ, Function.comp_apply, Prod.mk.injEq, and_true]
    exact stepLimitedPPRIndex_comp n α r
      (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
  refine ⟨hcomp ▸ hg.comp_aemeasurable hproc.2.aemeasurable, ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hproc.2.aemeasurable,
    hproc.2.map_eq]

/-- **Theorem 3.1 Part 1 (joint `(K_n^α, Z)` on any PPR process)** (`main.tex:1052, 1067-1081`):
for any valid PPR process `(M, E, V)` with proposal `Q`, any `ε`-LDP mechanism `P` with
`∀ x, P x ≪ Q`, any `α > 0`, and any `n > 0`, the joint pair `(K_n^α(x, Z, V), (M, E))` is
`2 α ε`-LDP. -/
theorem stepLimitedPPR_joint_isLocalDP {Ω X 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {Q : Measure 𝓜}
    [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε) (hPQ : ∀ x, P x ≪ Q)
    (hα : 0 < α) {n : ℕ} (hn : 0 < n) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hproc : IsPPRProcess μ Q M E V) :
    IsLocalDP
      (fun x ↦ μ.map (fun ω ↦
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω, (fun k ↦ M k ω, fun k ↦ E k ω))))
      (2 * α * ε) := by
  have hcan := stepLimitedPPR_joint_isLocalDP_canonical hldp hPQ hα hn
  have hmap_eq (x : X) :=
    (aemeasurable_stepLimitedPPR_joint (n := n) (α := α) (Measure.measurable_rnDeriv (P x) Q)
      hproc).2
  simpa only [hmap_eq] using hcan

/-- **Theorem 3.1 Part 1 (selected index `K_n^α`)**: `K_n^α(x, Z, V)` is `2 α ε`-LDP. -/
theorem stepLimitedPPR_index_isLocalDP {Ω X 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {Q : Measure 𝓜}
    [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε) (hPQ : ∀ x, P x ≪ Q)
    (hα : 0 < α) {n : ℕ} (hn : 0 < n) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hproc : IsPPRProcess μ Q M E V) :
    IsLocalDP (fun x ↦ μ.map (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V)) (2 * α * ε) := by
  have hjoint := (stepLimitedPPR_joint_isLocalDP hldp hPQ hα hn hproc).map measurable_fst
  have hrew (x : X) :
      (μ.map (fun ω ↦
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω,
          (fun k ↦ M k ω, fun k ↦ E k ω)))).map Prod.fst =
      μ.map (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V) := by
    have hae := (aemeasurable_stepLimitedPPR_joint (n := n) (α := α)
      (Measure.measurable_rnDeriv (P x) Q) hproc).1
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hae]
    rfl
  simpa only [hrew] using hjoint

/-- **Theorem 3.1 Part 1 (encoded bitstream `enc_n^α`)** (`main.tex:1052`): for any `x`-independent
code `code : ℕ → List Bool` (in particular `zetaCode s` for any fixed `s > 1`), equipping
`List Bool` with the discrete σ-algebra `⊤`, `enc_n^α(x, Z, V) = code (K_n^α(x, Z, V))` is
`2 α ε`-LDP. -/
theorem stepLimitedPPR_enc_isLocalDP {Ω X 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {Q : Measure 𝓜}
    [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε) (hPQ : ∀ x, P x ≪ Q)
    (hα : 0 < α) {n : ℕ} (hn : 0 < n) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hproc : IsPPRProcess μ Q M E V) (code : ℕ → List Bool) :
    let _ : MeasurableSpace (List Bool) := ⊤
    IsLocalDP
      (fun x ↦ μ.map (fun ω ↦ code (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)))
      (2 * α * ε) := by
  let _ : MeasurableSpace (List Bool) := ⊤
  have hidx := (stepLimitedPPR_index_isLocalDP hldp hPQ hα hn hproc).map
    (measurable_from_top (f := code))
  have hrew (x : X) :
      (μ.map (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V)).map code =
      μ.map (fun ω ↦ code (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω)) := by
    have hae : AEMeasurable (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V) μ :=
      measurable_fst.comp_aemeasurable (aemeasurable_stepLimitedPPR_joint (n := n) (α := α)
        (Measure.measurable_rnDeriv (P x) Q) hproc).1
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_from_top (f := code)).aemeasurable hae]
    rfl
  simpa only [hrew] using hidx

/-- **Theorem 3.1 Part 1 (decoded output `M_{K_n^α}`)** (`main.tex:959, 1052`): the decoded output
`dec (enc_n^α(x, Z, V)) Z = M_{K_n^α(x, Z, V)}` is `2 α ε`-LDP by post-processing of `(K_n^α, Z)`.
-/
theorem stepLimitedPPR_dec_isLocalDP {Ω X 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {Q : Measure 𝓜}
    [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε) (hPQ : ∀ x, P x ≪ Q)
    (hα : 0 < α) {n : ℕ} (hn : 0 < n) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hproc : IsPPRProcess μ Q M E V) :
    IsLocalDP
      (fun x ↦ μ.map (fun ω ↦ M (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω) ω))
      (2 * α * ε) := by
  let evalM : ℕ × (ℕ → 𝓜) × (ℕ → ℝ) → 𝓜 := fun p ↦ p.2.1 p.1
  have hevalM : Measurable evalM := by
    intro S hS
    have hpre : evalM ⁻¹' S = ⋃ k : ℕ, (Prod.fst ⁻¹' {k}) ∩ {p | p.2.1 k ∈ S} := by
      ext p; simp only [evalM, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨p.1, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (measurable_fst (measurableSet_singleton k)).inter
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) hS)
  have hjoint := (stepLimitedPPR_joint_isLocalDP hldp hPQ hα hn hproc).map hevalM
  have hrew (x : X) :
      (μ.map (fun ω ↦
        (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω,
          (fun k ↦ M k ω, fun k ↦ E k ω)))).map evalM =
      μ.map (fun ω ↦ M (stepLimitedPPRIndex n α ((P x).rnDeriv Q) M E V ω) ω) := by
    have hae := (aemeasurable_stepLimitedPPR_joint (n := n) (α := α)
      (Measure.measurable_rnDeriv (P x) Q) hproc).1
    rw [AEMeasurable.map_map_of_aemeasurable hevalM.aemeasurable hae]
    rfl
  simpa only [hrew] using hjoint

/-! ### Section 3: Exact PPR Pure `2 α ε`-LDP (Liu et al. 2024 Theorem 4.5, `main.tex:959`) -/

/-- **Liu et al. (2024) Theorem 4.5 — Exact PPR `2 α ε`-LDP** (`main.tex:959`): for any
`ε`-LDP mechanism `P` with `∀ x, P x ≪ Q`, `α > 1`, and any valid PPR process `(M, E, V)`,
the joint pair `(K(x, Z, V), (M, E))` is `2 α ε`-LDP. -/
theorem exactPPR_joint_isLocalDP {Ω X 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {Q : Measure 𝓜}
    [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε) (hPQ : ∀ x, P x ≪ Q)
    (hα : 1 < α) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    IsLocalDP
      (fun x ↦ μ.map (fun ω ↦
        (exactPPRIndex α ((P x).rnDeriv Q) M E V ω, (fun k ↦ M k ω, fun k ↦ E k ω))))
      (2 * α * ε) := by
  have hα0 : 0 < α := by linarith
  have hcan : IsLocalDP
      (fun x ↦ (pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦
        (exactPPRIndex α ((P x).rnDeriv Q)
          (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) p, (p.1, p.2.1))))
      (2 * α * ε) := by
    intro x x' S hS
    let r : X → 𝓜 → ℝ≥0∞ := fun y ↦ (P y).rnDeriv Q
    let K : X → PPRSpace 𝓜 → ℕ := fun y ↦
      exactPPRIndex α (r y) (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k)
    let K_n : ℕ → X → PPRSpace 𝓜 → ℕ := fun n y ↦
      stepLimitedPPRIndex n α (r y) (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k)
    have hr_meas (y : X) : Measurable (r y) := Measure.measurable_rnDeriv (P y) Q
    have hK_meas (y : X) : Measurable (K y) :=
      measurable_exactPPRIndex (hr_meas y)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
        (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
        (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    have hKn_meas (n : ℕ) (y : X) : Measurable (K_n n y) :=
      measurable_stepLimitedPPRIndex n (hr_meas y)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
        (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
        (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    have hZ_meas : Measurable (fun p : PPRSpace 𝓜 ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have htend (y : X) :
        Tendsto (fun n : ℕ ↦ ((pprMeasure Q).map
            (fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) y p, (p.1, p.2.1)))).real S)
          atTop (𝓝 (((pprMeasure Q).map
            (fun p : PPRSpace 𝓜 ↦ (K y p, (p.1, p.2.1)))).real S)) := by
      let f_n : ℕ → PPRSpace 𝓜 → ℝ := fun n p ↦
        (((fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) y p, (p.1, p.2.1))) ⁻¹' S)).indicator
          (1 : PPRSpace 𝓜 → ℝ) p
      let f : PPRSpace 𝓜 → ℝ := fun p ↦
        (((fun p : PPRSpace 𝓜 ↦ (K y p, (p.1, p.2.1))) ⁻¹' S)).indicator
          (1 : PPRSpace 𝓜 → ℝ) p
      have hfn_int (n : ℕ) :
          ∫ p, f_n n p ∂pprMeasure Q =
            ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) y p, (p.1, p.2.1)))).real S := by
        have hpm := (hKn_meas (n + 1) y).prodMk hZ_meas
        dsimp only [f_n]
        rw [integral_indicator_one (hpm hS), map_measureReal_apply hpm hS]
      have hf_int :
          ∫ p, f p ∂pprMeasure Q =
            ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K y p, (p.1, p.2.1)))).real S := by
        have hpm := (hK_meas y).prodMk hZ_meas
        dsimp only [f]
        rw [integral_indicator_one (hpm hS), map_measureReal_apply hpm hS]
      simp_rw [← hfn_int, ← hf_int]
      have hr1 : ∫⁻ m, r y m ∂Q = 1 := by
        rw [Measure.lintegral_rnDeriv (hPQ y), measure_univ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_const.indicator
          (((hKn_meas (n + 1) y).prodMk hZ_meas) hS)).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all _ fun p ↦ by
          by_cases hp : p ∈ (fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) y p, (p.1, p.2.1))) ⁻¹' S
          · simp [f_n, hp]
          · simp [f_n, hp]) ?_
      filter_upwards [ae_exists_strict_min_exactPPR Q hα (hr_meas y) hr1] with p ⟨k₀, hk₀⟩
      refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n hn ↦ ?_
      have hK_eq : K y p = k₀ := exactPPRIndex_eq_of_strict_min hk₀
      have hKn_eq : K_n (n + 1) y p = k₀ :=
        stepLimitedPPRIndex_eq_of_strict_min (by omega) (fun j _ hne ↦ hk₀ j hne)
      by_cases hp : (k₀, (p.1, p.2.1)) ∈ S
      · have h1 : p ∈ (fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) y p, (p.1, p.2.1))) ⁻¹' S := by
          simpa [hKn_eq] using hp
        have h2 : p ∈ (fun p : PPRSpace 𝓜 ↦ (K y p, (p.1, p.2.1))) ⁻¹' S := by
          simpa [hK_eq] using hp
        simp only [f_n, f, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : p ∉ (fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) y p, (p.1, p.2.1))) ⁻¹' S := by
          simpa [hKn_eq] using hp
        have h2 : p ∉ (fun p : PPRSpace 𝓜 ↦ (K y p, (p.1, p.2.1))) ⁻¹' S := by
          simpa [hK_eq] using hp
        simp only [f_n, f, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hreal_le :
        ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K x p, (p.1, p.2.1)))).real S ≤
          Real.exp (2 * α * ε) *
            ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K x' p, (p.1, p.2.1)))).real S := by
      refine le_of_tendsto_of_tendsto (htend x) ((htend x').const_mul (Real.exp (2 * α * ε)))
        (Eventually.of_forall fun n ↦ ?_)
      have hstep := stepLimitedPPR_joint_isLocalDP_canonical hldp hPQ hα0 (n := n + 1)
        (Nat.succ_pos n) x x' S hS
      have h1 : IsProbabilityMeasure
          ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) x p, (p.1, p.2.1)))) :=
        (Measure.isProbabilityMeasure_map_iff
          ((hKn_meas (n + 1) x).prodMk hZ_meas).aemeasurable).mpr inferInstance
      have h2 : IsProbabilityMeasure
          ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K_n (n + 1) x' p, (p.1, p.2.1)))) :=
        (Measure.isProbabilityMeasure_map_iff
          ((hKn_meas (n + 1) x').prodMk hZ_meas).aemeasurable).mpr inferInstance
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hstep
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
      exact hto
    have hfin_x : (pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K x p, (p.1, p.2.1))) S ≠ ∞ := by
      have : IsProbabilityMeasure
          ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K x p, (p.1, p.2.1)))) :=
        (Measure.isProbabilityMeasure_map_iff
          ((hK_meas x).prodMk hZ_meas).aemeasurable).mpr inferInstance
      exact measure_ne_top _ _
    have hfin_x' : (pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K x' p, (p.1, p.2.1))) S ≠ ∞ := by
      have : IsProbabilityMeasure
          ((pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦ (K x' p, (p.1, p.2.1)))) :=
        (Measure.isProbabilityMeasure_map_iff
          ((hK_meas x').prodMk hZ_meas).aemeasurable).mpr inferInstance
      exact measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin_x, ← ENNReal.ofReal_toReal hfin_x',
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hreal_le
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  have hmap_eq (x : X) :
      μ.map (fun ω ↦
        (exactPPRIndex α ((P x).rnDeriv Q) M E V ω, (fun k ↦ M k ω, fun k ↦ E k ω))) =
      (pprMeasure Q).map (fun p : PPRSpace 𝓜 ↦
        (exactPPRIndex α ((P x).rnDeriv Q)
          (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) p, (p.1, p.2.1))) := by
    let g : PPRSpace 𝓜 → ℕ × (ℕ → 𝓜) × (ℕ → ℝ) := fun p ↦
      (exactPPRIndex α ((P x).rnDeriv Q)
        (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) p, (p.1, p.2.1))
    have hg : Measurable g :=
      (measurable_exactPPRIndex (Measure.measurable_rnDeriv (P x) Q)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
        (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
        (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hcomp : (fun ω ↦ (exactPPRIndex α ((P x).rnDeriv Q) M E V ω,
        (fun k ↦ M k ω, fun k ↦ E k ω))) = g ∘ Φ := by
      funext ω
      simp only [g, Φ, Function.comp_apply, Prod.mk.injEq, and_true]
      exact exactPPRIndex_comp α ((P x).rnDeriv Q)
        (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hproc.2.aemeasurable,
      hproc.2.map_eq]
  simpa only [hmap_eq] using hcan

/-- **Exact PPR encoder `2 α ε`-LDP** (`main.tex:959`): for any `x`-independent code
`code : ℕ → List Bool` (with discrete σ-algebra `⊤` on `List Bool`), `code (K(x, Z, V))` is
`2 α ε`-LDP. -/
theorem exactPPR_enc_isLocalDP {Ω X 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P : X → Measure 𝓜} [∀ x, IsProbabilityMeasure (P x)] {Q : Measure 𝓜}
    [IsProbabilityMeasure Q] {ε α : ℝ} (hldp : IsLocalDP P ε) (hPQ : ∀ x, P x ≪ Q)
    (hα : 1 < α) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V)
    (code : ℕ → List Bool) :
    let _ : MeasurableSpace (List Bool) := ⊤
    IsLocalDP
      (fun x ↦ μ.map (fun ω ↦ code (exactPPRIndex α ((P x).rnDeriv Q) M E V ω)))
      (2 * α * ε) := by
  let _ : MeasurableSpace (List Bool) := ⊤
  have hjoint := (exactPPR_joint_isLocalDP hldp hPQ hα hproc).map
    ((measurable_from_top (f := code)).comp measurable_fst)
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  have hrew (x : X) :
      (μ.map (fun ω ↦
        (exactPPRIndex α ((P x).rnDeriv Q) M E V ω,
          (fun k ↦ M k ω, fun k ↦ E k ω)))).map (code ∘ Prod.fst) =
      μ.map (fun ω ↦ code (exactPPRIndex α ((P x).rnDeriv Q) M E V ω)) := by
    have hae : AEMeasurable (fun ω ↦
        (exactPPRIndex α ((P x).rnDeriv Q) M E V ω,
          (fun k ↦ M k ω, fun k ↦ E k ω))) μ := by
      let g : PPRSpace 𝓜 → ℕ × (ℕ → 𝓜) × (ℕ → ℝ) := fun p ↦
        (exactPPRIndex α ((P x).rnDeriv Q)
          (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) p, (p.1, p.2.1))
      have hg : Measurable g :=
        (measurable_exactPPRIndex (Measure.measurable_rnDeriv (P x) Q)
          (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
          (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
          (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hcomp : (fun ω ↦ (exactPPRIndex α ((P x).rnDeriv Q) M E V ω,
          (fun k ↦ M k ω, fun k ↦ E k ω))) = g ∘ Φ := by
        funext ω
        simp only [g, Φ, Function.comp_apply, Prod.mk.injEq, and_true]
        exact exactPPRIndex_comp α ((P x).rnDeriv Q)
          (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) Φ ω
      exact hcomp ▸ hg.comp_aemeasurable hproc.2.aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable
      ((measurable_from_top (f := code)).comp measurable_fst).aemeasurable hae]
    rfl
  simpa only [hrew] using hjoint

end Papers.arxiv_2607_03392
