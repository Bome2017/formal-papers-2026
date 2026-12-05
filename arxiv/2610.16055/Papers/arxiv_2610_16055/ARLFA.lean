module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16055.Policy
public import PaperLib.Statistics.Sequential.CusumAsymptotics

import TauCeti.Probability.Independence.InfinitePi

/-!
# ARLFA Lower Bound and Threshold Invariance for `m`E-RCUSUM

This module formalizes Theorem 2 (`\label{thm:ALRFA}`) and the threshold-`A` invariance of the
experiment-selection rule and pre-change observation ratios (used in Theorem 3, `\label{thm:POR}`)
from Section 4 of Lubenia and Banerjee, *Robust Quickest Change Detection with Cost-Efficient
Experiment Design and Unknown Post-Change Model* (`arXiv:2610.16055v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».mercStat_le_cusumProcess_top`,
  `Papers.«arxiv-2610.16055».cusumStoppingTime_top_le_mercStopTime` — pathwise dominance of the
  `m`E-RCUSUM statistic `D_n` by the single-experiment top-level CUSUM recursion and corresponding
  stopping-time inequality `τ_{RC}^{m-1}(A) ≤ τ_{mRC}`.
* `Papers.«arxiv-2610.16055».preLaw_map_coord`,
  `Papers.«arxiv-2610.16055».iIndepFun_preLaw_llr`,
  `Papers.«arxiv-2610.16055».integrable_exp_preLaw_llr` — coordinate law and i.i.d. LLR utilities
  under `preLaw`.
* `Papers.«arxiv-2610.16055».ofReal_exp_le_arlfa`,
  `Papers.«arxiv-2610.16055».thm_arlfa_of_log_le`,
  `Papers.«arxiv-2610.16055».thm_arlfa` — Theorem 2 (`\label{thm:ALRFA}`): pre-change ARLFA
  lower bound `ARLFA(Ψ_{mRC}) ≥ e^A` and calibration `A = log γ` guaranteeing `ARLFA(Ψ_{mRC}) ≥ γ`.
* `Papers.«arxiv-2610.16055».mercAct_congr_params`,
  `Papers.«arxiv-2610.16055».por_mercPolicyOfModel_congr_params` — invariance of the experiment
  selection law `φ_k` and pre-change observation ratios `POR_i(Ψ_{mRC})` with respect to the
  stopping threshold `A`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Theorem 2 (`\label{thm:ALRFA}`): Pre-Change ARLFA Lower Bound -/

section ARLFABound

/-- Whenever `stepState` jumps from a sub-zero level (`s.lvl < m`) to the top level `m`, its
updated statistic resets to `0`. -/
theorem stepState_stat_zero_of_lt_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ)
    {s : MERCUSUMState m} (hl : s.lvl < m) {obs : Option ((i : Fin m) × 𝓧 i)}
    (htop : (stepState hm p llrFn s obs).lvl = m) :
    (stepState hm p llrFn s obs).stat = 0 := by
  have hne_m : s.lvl ≠ m := ne_of_lt hl
  rw [stepState_def, stepAtLevel_def] at htop ⊢
  split_ifs at htop ⊢ with h1 h2
  · exact False.elim (hne_m h1)
  · dsimp only at htop ⊢
    split_ifs at htop ⊢ with hu hs
    · exact unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl _ (by omega) htop
    · exact False.elim (hne_m htop)
    · dsimp only at htop; omega
  · dsimp only at htop ⊢
    split_ifs at htop ⊢ with hu0
    · exact unwind_stat_eq_zero_of_lvl_eq_top s.zeroLvl _ (by omega) htop
    · dsimp only at htop; omega

/-- Whenever the state chain transitions from a sub-zero level (`lvl < m`) back to the top level
(`lvl = m`) in a single step, `mercStat` resets to `0`. -/
theorem mercStat_eq_zero_of_lvl_lt_succ_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) {n : ℕ}
    (hl : (mercStateSeq hm p llrFn ω n).lvl < m)
    (htop : (mercStateSeq hm p llrFn ω (n + 1)).lvl = m) :
    mercStat hm p llrFn (n + 1) ω = 0 := by
  rw [mercStateSeq_succ] at htop
  rw [mercStat_apply, mercStateSeq_succ]
  exact stepState_stat_zero_of_lt_top hm p llrFn hl htop

/-- Pathwise dominance of `mercStat` by the top-experiment CUSUM recursion. -/
theorem mercStat_le_cusumProcess_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ∀ n : ℕ,
      mercStat hm p llrFn n ω ≤
        ProbabilityTheory.cusumProcess
          (fun k y ↦ llrFn ⟨m - 1, by omega⟩ (y k ⟨m - 1, by omega⟩)) n ω
  | 0 => by simp
  | n + 1 => by
    let ZTop : ℕ → ExpSample m 𝓧 → ℝ :=
      fun k y ↦ llrFn ⟨m - 1, by omega⟩ (y k ⟨m - 1, by omega⟩)
    change mercStat hm p llrFn (n + 1) ω ≤ ProbabilityTheory.cusumProcess ZTop (n + 1) ω
    by_cases hlt : (mercStateSeq hm p llrFn ω n).lvl < m
    · have hnonpos : mercStat hm p llrFn (n + 1) ω ≤ 0 := by
        by_cases htop1 : (mercStateSeq hm p llrFn ω (n + 1)).lvl = m
        · exact (mercStat_eq_zero_of_lvl_lt_succ_top hm p llrFn ω hlt htop1).le
        · have hlt1 : (mercStateSeq hm p llrFn ω (n + 1)).lvl < m :=
            lt_of_le_of_ne (validSubState_mercStateSeq hm p llrFn ω (n + 1)).lvl_le htop1
          exact (mercStat_neg_of_lvl_lt hm p llrFn ω hlt1).le
      exact hnonpos.trans (ProbabilityTheory.cusumProcess_nonneg ZTop (n + 1) ω)
    · have htop : (mercStateSeq hm p llrFn ω n).lvl = m :=
        le_antisymm (validSubState_mercStateSeq hm p llrFn ω n).lvl_le (not_lt.mp hlt)
      by_cases hd :
          0 ≤ mercStat hm p llrFn n ω + llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩)
      · rcases mercStateSeq_top_nonneg hm p llrFn ω htop hd with ⟨_, hstat1⟩
        rw [hstat1]
        have hstep :
            mercStat hm p llrFn n ω + llrFn ⟨m - 1, by omega⟩ (ω n ⟨m - 1, by omega⟩) ≤
              ProbabilityTheory.cusumProcess ZTop n ω + ZTop n ω :=
          add_le_add_left (mercStat_le_cusumProcess_top hm p llrFn ω n) _
        exact hstep.trans (ProbabilityTheory.add_le_cusumProcess_succ ZTop n ω)
      · rcases mercStateSeq_top_neg hm p llrFn ω htop (not_le.mp hd) with ⟨hlvl1, _⟩
        have hlt1 : (mercStateSeq hm p llrFn ω (n + 1)).lvl < m := by omega
        exact (mercStat_neg_of_lvl_lt hm p llrFn ω hlt1).le.trans
          (ProbabilityTheory.cusumProcess_nonneg ZTop (n + 1) ω)

/-- Pathwise stopping-time dominance `τ_{RC}^{m-1}(A) ≤ τ_{mRC}` between the top-experiment
RCUSUM stopping time and the `m`E-RCUSUM stopping time. -/
theorem cusumStoppingTime_top_le_mercStopTime {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ProbabilityTheory.cusumStoppingTime
        (fun k y ↦ llrFn ⟨m - 1, by omega⟩ (y k ⟨m - 1, by omega⟩)) p.A ω ≤
      mercStopTime hm p llrFn ω := by
  rw [ProbabilityTheory.cusumStoppingTime_def, mercStopTime_def]
  refine sInf_le_sInf (Set.image_mono ?_)
  rintro n ⟨_, hnA⟩
  exact hnA.trans (mercStat_le_cusumProcess_top hm p llrFn ω n)

/-- Marginal distribution of a single coordinate `(k, i)` under the infinite product measure
`preLaw F`. -/
theorem preLaw_map_coord {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (k : ℕ) (i : Fin m) :
    (preLaw F).map (fun ω : ExpSample m 𝓧 ↦ ω k i) = F i := by
  have hcomp :
      (fun ω : ExpSample m 𝓧 ↦ ω k i) =
        Function.eval i ∘ fun ω : ExpSample m 𝓧 ↦ ω k := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k),
    preLaw_def, Measure.infinitePi_map_eval, preStepMeasure_def, Measure.pi_map_eval]
  simp

/-- Independence of the per-step LFL log-likelihood ratios along experiment `i` under `preLaw`. -/
theorem iIndepFun_preLaw_llr {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (i : Fin m) :
    iIndepFun
      (fun k (ω : ExpSample m 𝓧) ↦ MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i))
      (preLaw M.F) := by
  have hbase : iIndepFun (fun k (ω : ExpSample m 𝓧) ↦ ω k) (preLaw M.F) := by
    rw [preLaw_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ preStepMeasure M.F)
  exact hbase.comp
    (fun _ x ↦ MeasureTheory.llr (M.Gbar i) (M.F i) (x i))
    (fun _ ↦ (MeasureTheory.measurable_llr (M.Gbar i) (M.F i)).comp (measurable_pi_apply i))

/-- Integrability of the likelihood ratio `exp (llr (M.Gbar i) (M.F i) (ω k i))` under
`preLaw M.F`. -/
theorem integrable_exp_preLaw_llr {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) (k : ℕ) :
    Integrable
      (fun ω : ExpSample m 𝓧 ↦
        Real.exp (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i)))
      (preLaw M.F) := by
  let Z₀ : 𝓧 i → ℝ := MeasureTheory.llr (M.Gbar i) (M.F i)
  have hZ₀_meas : Measurable Z₀ := MeasureTheory.measurable_llr (M.Gbar i) (M.F i)
  have hexp_ae :
      (fun x ↦ Real.exp (Z₀ x)) =ᵐ[M.F i] fun x ↦ ((M.Gbar i).rnDeriv (M.F i) x).toReal :=
    MeasureTheory.exp_llr_of_ac' (M.Gbar i) (M.F i) (M.ac_pre i)
  have hexp_int : Integrable (fun x ↦ Real.exp (Z₀ x)) (M.F i) :=
    (Measure.integrable_toReal_rnDeriv).congr hexp_ae.symm
  have hcoord_meas : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  exact (integrable_map_measure
    (Real.continuous_exp.measurable.comp hZ₀_meas).aestronglyMeasurable
    hcoord_meas.aemeasurable).mp (by rwa [preLaw_map_coord])

/-- Expectation of `exp (llr (M.Gbar i) (M.F i) (ω k i))` under `preLaw M.F` equals `1`. -/
theorem integral_exp_preLaw_llr_eq_one {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) (k : ℕ) :
    ∫ ω : ExpSample m 𝓧,
      Real.exp (MeasureTheory.llr (M.Gbar i) (M.F i) (ω k i)) ∂(preLaw M.F) = 1 := by
  let Z₀ : 𝓧 i → ℝ := MeasureTheory.llr (M.Gbar i) (M.F i)
  have hZ₀_meas : Measurable Z₀ := MeasureTheory.measurable_llr (M.Gbar i) (M.F i)
  have hexp_ae :
      (fun x ↦ Real.exp (Z₀ x)) =ᵐ[M.F i] fun x ↦ ((M.Gbar i).rnDeriv (M.F i) x).toReal :=
    MeasureTheory.exp_llr_of_ac' (M.Gbar i) (M.F i) (M.ac_pre i)
  have hcoord_meas : Measurable (fun ω : ExpSample m 𝓧 ↦ ω k i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  calc
    ∫ ω : ExpSample m 𝓧, Real.exp (Z₀ (ω k i)) ∂(preLaw M.F)
        = ∫ x : 𝓧 i, Real.exp (Z₀ x) ∂((preLaw M.F).map (fun ω : ExpSample m 𝓧 ↦ ω k i)) :=
          (integral_map hcoord_meas.aemeasurable
            (Real.continuous_exp.measurable.comp hZ₀_meas).aestronglyMeasurable).symm
    _ = ∫ x : 𝓧 i, Real.exp (Z₀ x) ∂(M.F i) := by rw [preLaw_map_coord]
    _ = ∫ x : 𝓧 i, ((M.Gbar i).rnDeriv (M.F i) x).toReal ∂(M.F i) := integral_congr_ae hexp_ae
    _ = 1 := by rw [Measure.integral_toReal_rnDeriv (M.ac_lfl i)]; simp

/-- **Exponential ARLFA Lower Bound**: for any `m`E-RCUSUM parameter bundle `p`,
`ENNReal.ofReal (Real.exp p.A) ≤ arlfa M.F (mercPolicyOfModel M p)`. -/
theorem ofReal_exp_le_arlfa {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m) :
    ENNReal.ofReal (Real.exp p.A) ≤ arlfa M.F (mercPolicyOfModel M p) := by
  let iTop : Fin m := ⟨m - 1, by have := M.hm; omega⟩
  let ZTop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun k ω ↦ MeasureTheory.llr (M.Gbar iTop) (M.F iTop) (ω k iTop)
  have hZTop_meas : ∀ k : ℕ, Measurable (ZTop k) := fun k ↦
    (MeasureTheory.measurable_llr (M.Gbar iTop) (M.F iTop)).comp
      ((measurable_pi_apply iTop).comp (measurable_pi_apply k))
  let ℱ := ProbabilityTheory.prefixFiltration ZTop hZTop_meas
  have hZTop_adapted : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (ZTop n) := fun n ↦
    (ProbabilityTheory.measurable_prefixFiltration_succ ZTop hZTop_meas n).stronglyMeasurable
  have hZTop_indep : iIndepFun ZTop (preLaw M.F) := iIndepFun_preLaw_llr M iTop
  have hZTop_cond :
      ∀ n : ℕ, (preLaw M.F)[fun ω ↦ Real.exp (ZTop n ω) | ℱ n] ≤ᵐ[preLaw M.F] 1 := by
    intro n
    filter_upwards [ProbabilityTheory.condExp_comp_of_indep hZTop_adapted
      (hZTop_indep.indep_prefixFiltration hZTop_meas) Real.exp
      Real.continuous_exp.measurable n] with ω hω
    change (preLaw M.F)[fun y ↦ Real.exp (ZTop n y) | ℱ n] ω ≤ 1
    rw [hω]
    exact (integral_exp_preLaw_llr_eq_one M iTop n).le
  have hcusum := ProbabilityTheory.ofReal_exp_le_lintegral_cusumStoppingTime p.hA
    hZTop_adapted (integrable_exp_preLaw_llr M iTop) hZTop_cond
  refine hcusum.trans ?_
  rw [arlfa_apply, mercPolicyOfModel_apply, mercPolicy_stopTime]
  exact lintegral_mono fun ω ↦ ENat.toENNReal_mono
    (cusumStoppingTime_top_le_mercStopTime M.hm p
      (fun i ↦ MeasureTheory.llr (M.Gbar i) (M.F i)) ω)

/-- **Theorem 2 (`\label{thm:ALRFA}`, general threshold form)**: for any `γ > 0` and any
`m`E-RCUSUM parameter bundle `p` with `Real.log γ ≤ p.A`, `ARLFA(Ψ_{mRC}) ≥ γ`. -/
theorem thm_arlfa_of_log_le {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (p : MERCUSUMParams m) {γ : ℝ} (hγ : 0 < γ)
    (hlog : Real.log γ ≤ p.A) :
    ENNReal.ofReal γ ≤ arlfa M.F (mercPolicyOfModel M p) := by
  calc
    ENNReal.ofReal γ = ENNReal.ofReal (Real.exp (Real.log γ)) := by rw [Real.exp_log hγ]
    _ ≤ ENNReal.ofReal (Real.exp p.A) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hlog)
    _ ≤ arlfa M.F (mercPolicyOfModel M p) := ofReal_exp_le_arlfa M p

/-- **Theorem 2 (`\label{thm:ALRFA}`)**: for any fixed scaling factors `a_i > 0`, truncation
budgets `N_j ≥ 1`, drift `μ > 0`, and target ARLFA `γ > 1`, setting `A = log γ` guarantees
`ARLFA(Ψ_{mRC}) ≥ γ`. -/
theorem thm_arlfa {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
    (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j) (μ : ℝ) (hμ : 0 < μ)
    {γ : ℝ} (hγ : 1 < γ) :
    ENNReal.ofReal γ ≤
      arlfa M.F (mercPolicyOfModel M
        { A := Real.log γ, hA := Real.log_pos hγ, a := a, ha := ha, N := N, hN := hN,
          μ := μ, hμ := hμ }) :=
  thm_arlfa_of_log_le M _ (zero_lt_one.trans hγ) le_rfl

end ARLFABound

/-! ### Threshold-`A` Invariance of Action Trajectory and POR -/

section ThresholdInvariance

/-- `stepAtLevel` does not depend on the stopping threshold `p.A`. -/
theorem stepAtLevel_congr_params {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    {p₁ p₂ : MERCUSUMParams m} (ha : p₁.a = p₂.a) (hN : p₁.N = p₂.N) (hμ : p₁.μ = p₂.μ)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (l : ℕ) (s : MERCUSUMState m)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    stepAtLevel hm p₁ llrFn l s obs = stepAtLevel hm p₂ llrFn l s obs := by
  simp only [stepAtLevel_def, ha, hN, hμ]

/-- `stepState` does not depend on the stopping threshold `p.A`. -/
theorem stepState_congr_params {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    {p₁ p₂ : MERCUSUMParams m} (ha : p₁.a = p₂.a) (hN : p₁.N = p₂.N) (hμ : p₁.μ = p₂.μ)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s : MERCUSUMState m)
    (obs : Option ((i : Fin m) × 𝓧 i)) :
    stepState hm p₁ llrFn s obs = stepState hm p₂ llrFn s obs := by
  rw [stepState_def, stepState_def]
  exact stepAtLevel_congr_params hm ha hN hμ llrFn s.lvl s obs

/-- `mercStateSeq` does not depend on the stopping threshold `p.A`. -/
theorem mercStateSeq_congr_params {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    {p₁ p₂ : MERCUSUMParams m} (ha : p₁.a = p₂.a) (hN : p₁.N = p₂.N) (hμ : p₁.μ = p₂.μ)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    ∀ n : ℕ, mercStateSeq hm p₁ llrFn ω n = mercStateSeq hm p₂ llrFn ω n
  | 0 => by simp
  | n + 1 => by
    rw [mercStateSeq_succ, mercStateSeq_succ]
    simp only [obsAt_apply, mercAct_apply, mercStateSeq_congr_params hm ha hN hμ llrFn ω n]
    exact stepState_congr_params hm ha hN hμ llrFn _ _

/-- The experiment-selection rule `mercAct` is completely independent of `p.A`. -/
theorem mercAct_congr_params {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    {p₁ p₂ : MERCUSUMParams m} (ha : p₁.a = p₂.a) (hN : p₁.N = p₂.N) (hμ : p₁.μ = p₂.μ)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample m 𝓧) :
    mercAct hm p₁ llrFn k ω = mercAct hm p₂ llrFn k ω := by
  rw [mercAct_apply, mercAct_apply, mercStateSeq_congr_params hm ha hN hμ llrFn ω k]

/-- The pre-change observation ratio `por M.F (mercPolicyOfModel M p) i` is completely
independent of `p.A`. -/
theorem por_mercPolicyOfModel_congr_params {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧)
    {p₁ p₂ : MERCUSUMParams m} (ha : p₁.a = p₂.a) (hN : p₁.N = p₂.N) (hμ : p₁.μ = p₂.μ)
    (i : Fin m) :
    por M.F (mercPolicyOfModel M p₁) i = por M.F (mercPolicyOfModel M p₂) i := by
  simp only [por_apply, indicatorAt_apply, mercPolicyOfModel_apply, mercPolicy_act]
  congr 1
  funext n
  congr 1
  funext ω
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mercAct_congr_params M.hm ha hN hμ _ k ω]

end ThresholdInvariance

end Papers.arxiv_2610_16055
