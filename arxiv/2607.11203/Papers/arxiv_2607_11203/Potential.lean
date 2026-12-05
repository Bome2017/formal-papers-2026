module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11203.Filtration

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Potential Function and Competitive Ratio of `RandHeavyTest_{0.5}` (Section 3.1 & Theorem 2)

This module defines the potential function `Φ(a, d, C) = C - a - g(a, d)` with
`r = (3 - √2)² / 8` from Section 3.1 of `arXiv:2607.11203` and proves:

* **Observation `obs:potential-start-non-positive`** (`potential_start_nonpos`): `Φ₁ ≤ 0`.
* **Lemma `lem:last_step`** (`last_step_bound`):
  `𝔼[Alg(Γ) | ℱ_{T_stop}] ≤ (1 + r) · opt(Γ) + Φ_{T_stop}`.
* **Lemma `lem:supermartingale`** (`stopped_potential_supermartingale`):
  `𝔼[Φ*_{t+1} | ℱ_t] ≤ Φ*_t` for every `t ≥ 1`.
* **Theorem 2 (`thm:distrand`)** (`randHeavyTest_half_isCompetitive`,
  `randHeavyTest_half_competitiveRatio_le`): `RandHeavyTest_{0.5}` has competitive ratio at most
  `1 + (3 - √2)² / 8`.
* Strict separation below the deterministic lower bound (`randHeavyTest_beats_deterministic`):
  `1 + (3 - √2)² / 8 < (√3 + 1) / 2`.

## Main definitions

* `Papers.arxiv_2607_11203.rParam`
* `Papers.arxiv_2607_11203.gPot`
* `Papers.arxiv_2607_11203.phiPot`

## Main results

* `Papers.arxiv_2607_11203.potential_start_nonpos`
* `Papers.arxiv_2607_11203.last_step_bound`
* `Papers.arxiv_2607_11203.stopped_potential_supermartingale`
* `Papers.arxiv_2607_11203.randHeavyTest_half_isCompetitive`
* `Papers.arxiv_2607_11203.randHeavyTest_half_competitiveRatio_le`
* `Papers.arxiv_2607_11203.randHeavyTest_beats_deterministic`
-/

public section

namespace Papers.arxiv_2607_11203

universe u

open scoped ENNReal MeasureTheory unitInterval

/-! ### The potential function `Φ(a, d, C)` and parameter `r = (3 - √2)² / 8` -/

/-- Parameter `r := (3 - √2)² / 8 ≈ 0.314` from Section 3.1 of `arXiv:2607.11203`. -/
noncomputable def rParam : ℝ := (3 - Real.sqrt 2) ^ 2 / 8

/-- Auxiliary piecewise-linear function `g(a, d) = max (2 * r * d) (((4 * r - 1) * a + d) / 2)`. -/
noncomputable def gPot (a d : ℝ) : ℝ :=
  max (2 * rParam * d) (((4 * rParam - 1) * a + d) / 2)

/-- Potential function `Φ(a, d, C) = C - a - g(a, d)` from Section 3.1 of `arXiv:2607.11203`. -/
noncomputable def phiPot (a d C : ℝ) : ℝ := C - a - gPot a d

private theorem sqrt2_bounds : (1.4 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.5 := by
  constructor
  · have h : (1.4 : ℝ) ^ 2 < 2 := by norm_num
    calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) h
  · have h : (2 : ℝ) < (1.5 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt ((1.5 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
      _ = 1.5 := Real.sqrt_sq (by norm_num)

private theorem rParam_bounds : (1 / 4 : ℝ) < rParam ∧ rParam < 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds
  unfold rParam
  constructor <;> nlinarith

private theorem rParam_pos : 0 < rParam := by
  linarith [rParam_bounds.1]

private theorem sqrt_rParam_eq : Real.sqrt rParam = (3 - Real.sqrt 2) / (2 * Real.sqrt 2) := by
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have h3sub : 0 ≤ 3 - Real.sqrt 2 := by linarith [sqrt2_bounds.2]
  have hsq : ((3 - Real.sqrt 2) / (2 * Real.sqrt 2)) ^ 2 = rParam := by
    unfold rParam
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : 2 * Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [h2]
  rw [← hsq, Real.sqrt_sq (by positivity)]

private theorem rParam_magic_identity : 7 / 4 - 2 * rParam - 2 * Real.sqrt rParam = 0 := by
  rw [sqrt_rParam_eq]
  unfold rParam
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [h2]

private theorem gPot_of_le {a d : ℝ} (h : a ≤ d) : gPot a d = 2 * rParam * d := by
  unfold gPot
  apply max_eq_left
  have hr := rParam_bounds.1
  nlinarith

private theorem gPot_of_ge {a d : ℝ} (h : d ≤ a) :
    gPot a d = ((4 * rParam - 1) * a + d) / 2 := by
  unfold gPot
  apply max_eq_right
  have hr := rParam_bounds.1
  nlinarith

private theorem gPot_nonneg {a d : ℝ} (hd : 0 ≤ d) : 0 ≤ gPot a d := by
  have hr := rParam_pos
  exact le_trans (by positivity : 0 ≤ 2 * rParam * d) (le_max_left _ _)

private theorem gPot_mono {a₁ a₂ d₁ d₂ : ℝ} (ha : a₁ ≤ a₂) (hd : d₁ ≤ d₂) :
    gPot a₁ d₁ ≤ gPot a₂ d₂ := by
  have hr := rParam_bounds.1
  unfold gPot
  exact max_le_max (by nlinarith) (by nlinarith)

/-! ### Observation `obs:potential-start-non-positive` -/

/-- **Observation `obs:potential-start-non-positive`** (Section 3.1 of `arXiv:2607.11203`):
for every boundary algorithm and cycle `Γ`, `Φ₁ ≤ 0` pointwise (hence almost surely). -/
theorem potential_start_nonpos (alg : BoundaryRandAlg.{u}) (Γ : WeightedCycle) :
    ∀ ω : alg.Ω, phiProcess phiPot alg Γ 1 ω ≤ 0 := by
  intro ω
  rw [phiProcess_eq]
  unfold phiPot
  rw [PhaseState.run_one, PhaseState.costSoFar_eq_aVal_init]
  have hg := gPot_nonneg (a := (PhaseState.init (alg.det ω) Γ).aVal Γ)
    ((PhaseState.init (alg.det ω) Γ).dVal_nonneg Γ)
  linarith

/-! ### Coin independence and one-step conditional expectation for `RandHeavyTest_α` -/

private theorem randHeavyTestDet_decisionTrace_eq_of_prefix {α : ℝ} (Γ : WeightedCycle)
    {ω₁ ω₂ : CoinSpace} :
    ∀ t : ℕ, t ≤ Γ.numVertices - 1 → (∀ i < t, ω₁ i = ω₂ i) →
      decisionTrace (randHeavyTestDet α ω₁) Γ t =
        decisionTrace (randHeavyTestDet α ω₂) Γ t := by
  intro t
  induction t with
  | zero => intro _ _; rw [decisionTrace_zero, decisionTrace_zero]
  | succ t ih =>
    intro htn hpre
    cases t with
    | zero =>
      rw [decisionTrace_one, decisionTrace_one]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [randHeavyTestDet_firstDir_eq_true_iff, randHeavyTestDet_firstDir_eq_true_iff]
    | succ t =>
      have hprev := ih (by omega) (fun i hi ↦ hpre i (by omega))
      have hst_eq : PhaseState.run (randHeavyTestDet α ω₁) Γ (t + 1) =
          PhaseState.run (randHeavyTestDet α ω₂) Γ (t + 1) := by
        rw [← replayState_decisionTrace (randHeavyTestDet α ω₁) Γ (by omega),
          ← replayState_decisionTrace (randHeavyTestDet α ω₂) Γ (by omega), hprev]
      rw [decisionTrace_succ, decisionTrace_succ, hprev, hst_eq]
      congr 1
      set st := PhaseState.run (randHeavyTestDet α ω₂) Γ (t + 1)
      have hsum : st.plusExp + st.minusExp = t + 1 :=
        PhaseState.run_sum_eq (randHeavyTestDet α ω₂) Γ (t := t + 1) (by omega) (by omega)
      have hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
      have hinv := (PhaseState.run_invariants (randHeavyTestDet α ω₂) Γ (t + 1)).2
      have hvals := st.toLocalView_vals Γ hlt hinv
      have hcnt : (st.toLocalView Γ).exploredEdgeCount = t + 1 := by
        rw [hvals.2.2.2, hsum]
      apply Bool.eq_iff_iff.mpr
      rw [randHeavyTestDet_moveDirect_eq_true_iff, randHeavyTestDet_moveDirect_eq_true_iff,
        hcnt, hpre (t + 1) (by omega)]

/-- On any history fiber `E = { ω | decisionTrace (randHeavyTestDet α ω) Γ t = L }` with
`t ≤ Γ.numVertices - 1`, the `t`-th coin `ω t` is independent of `E`, so intersecting `E` with
`{ ω | (ω t : ℝ) < p }` multiplies the measure by `ENNReal.ofReal p` (for `0 ≤ p ≤ 1`). -/
private theorem coinMeasure_fiber_inter_lt {α : ℝ} (Γ : WeightedCycle)
    {t : ℕ} (htn : t ≤ Γ.numVertices - 1) (L : List Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    coinMeasure ({ ω : CoinSpace | decisionTrace (randHeavyTestDet α ω) Γ t = L } ∩
        { ω : CoinSpace | (ω t : ℝ) < p }) =
      coinMeasure { ω : CoinSpace | decisionTrace (randHeavyTestDet α ω) Γ t = L } *
        ENNReal.ofReal p := by
  let _ : MeasurableSpace CoinSpace := inferInstance
  let _ : MeasurableSpace (List Bool) := ⊤
  have hindep : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : CoinSpace) ↦ ω i) coinMeasure := by
    rw [coinMeasure_eq]
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hpair : ProbabilityTheory.IndepFun
      (fun (ω : CoinSpace) (i : Finset.range t) ↦ ω i.val)
      (fun (ω : CoinSpace) (j : ({t} : Finset ℕ)) ↦ ω j.val) coinMeasure :=
    hindep.indepFun_finset (Finset.range t) {t}
      (Finset.disjoint_singleton_right.mpr (by simp))
      (fun i ↦ measurable_pi_apply i)
  let pad : (Finset.range t → I) → CoinSpace := fun f i ↦
    if h : i ∈ Finset.range t then f ⟨i, h⟩ else 0
  let S : Set (Finset.range t → I) :=
    { f | decisionTrace (randHeavyTestDet α (pad f)) Γ t = L }
  have hS_pre : (fun (ω : CoinSpace) (i : Finset.range t) ↦ ω i.val) ⁻¹' S =
      { ω : CoinSpace | decisionTrace (randHeavyTestDet α ω) Γ t = L } := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    have heq : decisionTrace (randHeavyTestDet α (pad fun i : Finset.range t ↦ ω i.val)) Γ t =
        decisionTrace (randHeavyTestDet α ω) Γ t := by
      apply randHeavyTestDet_decisionTrace_eq_of_prefix Γ t htn
      intro i hi
      have hmem : i ∈ Finset.range t := Finset.mem_range.mpr hi
      simp only [pad, hmem, ↓reduceDIte]
    rw [heq]
  have hpad_meas : Measurable pad := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ Finset.range t
    · have heq : (fun f : Finset.range t → I ↦ pad f i) = fun f ↦ f ⟨i, hi⟩ := by
        funext f; simp only [pad, hi, ↓reduceDIte]
      rw [heq]; exact measurable_pi_apply (⟨i, hi⟩ : Finset.range t)
    · have heq : (fun f : Finset.range t → I ↦ pad f i) = fun _ ↦ 0 := by
        funext f; simp only [pad, hi, ↓reduceDIte]
      rw [heq]; exact measurable_const
  have hS_meas : MeasurableSet S := by
    have htr := (finite_range_and_measurable_decisionTrace (randHeavyTest α) Γ t).2
    have hcomp : Measurable (fun f : Finset.range t → I ↦
        decisionTrace (randHeavyTestDet α (pad f)) Γ t) := htr.comp hpad_meas
    exact hcomp (t := {L}) trivial
  let pI : I := ⟨p, ⟨hp0, hp1⟩⟩
  let tElem : ({t} : Finset ℕ) := ⟨t, Finset.mem_singleton_self t⟩
  let T : Set (({t} : Finset ℕ) → I) := { g | g tElem < pI }
  have hT_pre : (fun (ω : CoinSpace) (j : ({t} : Finset ℕ)) ↦ ω j.val) ⁻¹' T =
      { ω : CoinSpace | (ω t : ℝ) < p } := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, tElem, pI]
    rfl
  have hT_meas : MeasurableSet T := by
    have heval : Measurable (fun g : ({t} : Finset ℕ) → I ↦ g tElem) :=
      measurable_pi_apply tElem
    exact heval measurableSet_Iio
  have hmul := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hpair) S T
    hS_meas hT_meas
  rw [hS_pre, hT_pre] at hmul
  rw [hmul]
  congr 1
  have hmp : MeasureTheory.MeasurePreserving (fun ω : CoinSpace ↦ ω t) coinMeasure
      (MeasureTheory.volume : MeasureTheory.Measure I) := by
    rw [coinMeasure_eq]
    exact _root_.measurePreserving_eval_infinitePi
      (μ := fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure I)) t
  have hset_eq : { ω : CoinSpace | (ω t : ℝ) < p } = (fun ω : CoinSpace ↦ ω t) ⁻¹' Set.Iio pI := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, pI]; rfl
  rw [hset_eq, hmp.measure_preimage measurableSet_Iio.nullMeasurableSet, unitInterval.volume_Iio]

/-- Integral of a binary-outcome random variable over a history fiber `{ trace_t = L }` of
`RandHeavyTest_α`, when `1 ≤ t < n - 1`: if the outcome equals `vDir` on `moveDirect = true` and
`vBack` on `moveDirect = false`, then its integral over the fiber equals
`(coinMeasure.real E) * (p * vDir + (1 - p) * vBack)` where `p = pDir α a b d`. -/
private theorem randHeavyTest_fiber_integral {α : ℝ} (hα : 0 < α) (Γ : WeightedCycle)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < Γ.numVertices - 1) (L : List Bool)
    (f : CoinSpace → ℝ) (vDir vBack : ℝ)
    (hf_dir : ∀ ω, decisionTrace (randHeavyTestDet α ω) Γ t = L →
      (randHeavyTestDet α ω).moveDirect ((PhaseState.run (randHeavyTestDet α ω) Γ t).toLocalView Γ)
        (PhaseState.run (randHeavyTestDet α ω) Γ t).pastMoves = true → f ω = vDir)
    (hf_back : ∀ ω, decisionTrace (randHeavyTestDet α ω) Γ t = L →
      (randHeavyTestDet α ω).moveDirect ((PhaseState.run (randHeavyTestDet α ω) Γ t).toLocalView Γ)
        (PhaseState.run (randHeavyTestDet α ω) Γ t).pastMoves = false → f ω = vBack) :
    let st := replayState Γ L
    let p := pDir α (st.aVal Γ) (st.bVal Γ) (st.dVal Γ)
    ∫ ω in { ω : CoinSpace | decisionTrace (randHeavyTestDet α ω) Γ t = L }, f ω ∂coinMeasure =
      (coinMeasure.real { ω : CoinSpace | decisionTrace (randHeavyTestDet α ω) Γ t = L }) *
        (p * vDir + (1 - p) * vBack) := by
  dsimp only
  set E : Set CoinSpace := { ω : CoinSpace | decisionTrace (randHeavyTestDet α ω) Γ t = L }
  set st := replayState Γ L
  set p := pDir α (st.aVal Γ) (st.bVal Γ) (st.dVal Γ)
  by_cases hEne : E.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hEne
    have hst_eq : ∀ ω ∈ E, PhaseState.run (randHeavyTestDet α ω) Γ t = st := by
      intro ω hω
      rw [← replayState_decisionTrace (randHeavyTestDet α ω) Γ ht1, hω]
    have hsum : st.plusExp + st.minusExp = t := by
      rw [← hst_eq ω₀ hω₀]; exact PhaseState.run_sum_eq _ Γ ht1 (by omega)
    have hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
    have hinv : (st.side = true → 1 ≤ st.plusExp) ∧ (st.side = false → 1 ≤ st.minusExp) := by
      rw [← hst_eq ω₀ hω₀]; exact (PhaseState.run_invariants _ Γ t).2
    have hvals := st.toLocalView_vals Γ hlt hinv
    have hcnt : (st.toLocalView Γ).exploredEdgeCount = t := by rw [hvals.2.2.2, hsum]
    have hp_mem : 0 ≤ p ∧ p ≤ 1 := pDir_mem_Icc hα (st.aVal_nonneg Γ)
    have hE_meas : MeasurableSet E :=
      (finite_range_and_measurable_decisionTrace (randHeavyTest α) Γ t).2 (t := {L}) trivial
    by_cases hp1 : 1 ≤ p
    · have hpeq : p = 1 := le_antisymm hp_mem.2 hp1
      have hconst : Set.EqOn f (fun _ ↦ vDir) E := by
        intro ω hω
        apply hf_dir ω hω
        rw [hst_eq ω hω, randHeavyTestDet_moveDirect_eq_true_iff,
          hvals.1, hvals.2.1, hvals.2.2.1]
        exact Or.inl hp1
      rw [MeasureTheory.setIntegral_congr_fun hE_meas hconst, MeasureTheory.setIntegral_const,
        smul_eq_mul, hpeq]
      ring
    · set A : Set CoinSpace := { ω : CoinSpace | (ω t : ℝ) < p }
      have hA_meas : MeasurableSet A :=
        (unitInterval.measurableEmbedding_coe.measurable.comp (measurable_pi_apply t))
          measurableSet_Iio
      have hEA_meas : MeasurableSet (E ∩ A) := hE_meas.inter hA_meas
      have hEAc_meas : MeasurableSet (E ∩ Aᶜ) := hE_meas.inter hA_meas.compl
      have hunion : E = (E ∩ A) ∪ (E ∩ Aᶜ) := (Set.inter_union_compl E A).symm
      have hdisj : Disjoint (E ∩ A) (E ∩ Aᶜ) :=
        Set.disjoint_iff.mpr fun ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
      have hdir_on : Set.EqOn f (fun _ ↦ vDir) (E ∩ A) := by
        intro ω ⟨hωE, hωA⟩
        apply hf_dir ω hωE
        rw [hst_eq ω hωE, randHeavyTestDet_moveDirect_eq_true_iff,
          hvals.1, hvals.2.1, hvals.2.2.1, hcnt]
        exact Or.inr hωA
      have hback_on : Set.EqOn f (fun _ ↦ vBack) (E ∩ Aᶜ) := by
        intro ω ⟨hωE, hωAc⟩
        apply hf_back ω hωE
        rw [hst_eq ω hωE, Bool.eq_false_iff]
        intro htrue
        rw [randHeavyTestDet_moveDirect_eq_true_iff, hvals.1, hvals.2.1, hvals.2.2.1, hcnt]
          at htrue
        rcases htrue with h | h
        · exact hp1 h
        · exact hωAc h
      have hint_EA : MeasureTheory.IntegrableOn f (E ∩ A) coinMeasure :=
        (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ne_top _ _)).congr_fun
          hdir_on.symm hEA_meas
      have hint_EAc : MeasureTheory.IntegrableOn f (E ∩ Aᶜ) coinMeasure :=
        (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ne_top _ _)).congr_fun
          hback_on.symm hEAc_meas
      have hlhs_eq : ∫ ω in E, f ω ∂coinMeasure =
          coinMeasure.real (E ∩ A) * vDir + coinMeasure.real (E ∩ Aᶜ) * vBack := by
        conv_lhs => rw [hunion]
        rw [MeasureTheory.setIntegral_union hdisj hEAc_meas hint_EA hint_EAc,
          MeasureTheory.setIntegral_congr_fun hEA_meas hdir_on,
          MeasureTheory.setIntegral_congr_fun hEAc_meas hback_on,
          MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
          smul_eq_mul, smul_eq_mul]
      have hmeas_EA : coinMeasure (E ∩ A) = coinMeasure E * ENNReal.ofReal p :=
        coinMeasure_fiber_inter_lt Γ (by omega) L hp_mem.1 hp_mem.2
      have hmeas_sum : coinMeasure (E ∩ A) + coinMeasure (E ∩ Aᶜ) = coinMeasure E := by
        rw [← MeasureTheory.measure_union hdisj hEAc_meas, ← hunion]
      have hreal_EA : coinMeasure.real (E ∩ A) = coinMeasure.real E * p := by
        simp only [MeasureTheory.measureReal_def, hmeas_EA, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hp_mem.1]
      have hreal_EAc : coinMeasure.real (E ∩ Aᶜ) = coinMeasure.real E * (1 - p) := by
        have htop1 : coinMeasure (E ∩ A) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
        have htop2 : coinMeasure (E ∩ Aᶜ) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
        have hsum_r : coinMeasure.real (E ∩ A) + coinMeasure.real (E ∩ Aᶜ) =
            coinMeasure.real E := by
          simp only [MeasureTheory.measureReal_def, ← hmeas_sum]
          exact (ENNReal.toReal_add htop1 htop2).symm
        linarith
      rw [hlhs_eq, hreal_EA, hreal_EAc]
      ring
  · rw [Set.not_nonempty_iff_eq_empty] at hEne
    simp [hEne]

private theorem randHeavyTest_fiber_integral_alg {α : ℝ} (hα : 0 < α) (Γ : WeightedCycle)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < Γ.numVertices - 1) (L : List Bool)
    (f : (randHeavyTest α).Ω → ℝ) (vDir vBack : ℝ)
    (hf_dir : ∀ ω : (randHeavyTest α).Ω,
      decisionTrace ((randHeavyTest α).det ω) Γ t = L →
      ((randHeavyTest α).det ω).moveDirect
        ((PhaseState.run ((randHeavyTest α).det ω) Γ t).toLocalView Γ)
        (PhaseState.run ((randHeavyTest α).det ω) Γ t).pastMoves = true → f ω = vDir)
    (hf_back : ∀ ω : (randHeavyTest α).Ω,
      decisionTrace ((randHeavyTest α).det ω) Γ t = L →
      ((randHeavyTest α).det ω).moveDirect
        ((PhaseState.run ((randHeavyTest α).det ω) Γ t).toLocalView Γ)
        (PhaseState.run ((randHeavyTest α).det ω) Γ t).pastMoves = false → f ω = vBack) :
    let alg := randHeavyTest α
    let st := replayState Γ L
    let p := pDir α (st.aVal Γ) (st.bVal Γ) (st.dVal Γ)
    ∫ ω in { ω : alg.Ω | decisionTrace (alg.det ω) Γ t = L }, f ω ∂alg.measure =
      (alg.measure.real { ω : alg.Ω | decisionTrace (alg.det ω) Γ t = L }) *
        (p * vDir + (1 - p) * vBack) :=
  randHeavyTest_fiber_integral hα Γ ht1 htn L f vDir vBack hf_dir hf_back

/-! ### Lemma `lem:last_step`: Terminal bound at `T_stop` -/

private theorem aux_gPot_no_heavy {a d : ℝ} :
    min a d ≤ d + rParam * (a + d) - gPot a d := by
  have hr_lo := rParam_bounds.1
  have hr_hi := rParam_bounds.2
  rcases le_total a d with hle | hle
  · rw [min_eq_left hle, gPot_of_le hle]; nlinarith
  · rw [min_eq_right hle, gPot_of_ge hle]; nlinarith

private theorem aux_gPot_heavy {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a ≤ 4 * rParam * (a + d) - 2 * gPot a d := by
  have hr_lo := rParam_bounds.1
  rcases le_total a d with hle | hle
  · rw [gPot_of_le hle]; nlinarith
  · rw [gPot_of_ge hle]; nlinarith

/-- **Lemma `lem:last_step`** (Section 3.1 of `arXiv:2607.11203`): for `RandHeavyTest_{1/2}` on any
nontrivial cycle `Γ`, `𝔼[Alg(Γ) | ℱ_{T_stop}] ≤ (1 + r) · opt(Γ) + Φ_{T_stop}` almost surely. -/
theorem last_step_bound {Γ : WeightedCycle} (hnt : Γ.IsNontrivial) :
    let alg := randHeavyTest (1 / 2)
    alg.measure[fun ω ↦ PhaseState.phaseCost (alg.det ω) Γ |
        (isStoppingTime_tStop alg Γ).measurableSpace] ≤ᵐ[alg.measure]
      fun ω ↦ (1 + rParam) * Γ.opt + phiAtStop phiPot alg Γ ω := by
  dsimp only
  let _ : MeasurableSpace (List Bool) := ⊤
  have : MeasurableSingletonClass (List Bool) := ⟨fun _ ↦ trivial⟩
  set hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  set alg := randHeavyTest (1 / 2)
  let _ := alg.instMeasurableSpace
  let _ := alg.instIsProbabilityMeasure
  have hfg : alg.IsForwardGreedy := randHeavyTest_isForwardGreedy (1 / 2) hhalf
  rw [BoundaryRandAlg.isForwardGreedy_iff] at hfg
  have hn := Γ.three_le
  by_cases hheavy : Γ.HasHeavyEdge
  · obtain ⟨eStar, heStar⟩ := (WeightedCycle.hasHeavyEdge_iff_exists Γ).mp hheavy
    have hni := (WeightedCycle.isNontrivial_iff Γ).mp hnt eStar heStar
    let condVal : List Bool → ℝ := fun L ↦
      let st := replayState Γ L
      let p := pDir (1 / 2) (st.aVal Γ) (st.bVal Γ) (st.dVal Γ)
      p * (st.costSoFar + st.bVal Γ + st.remWeight Γ + st.dVal Γ) +
      (1 - p) * (st.costSoFar + st.aVal Γ + 2 * st.dVal Γ + 2 * st.remWeight Γ)
    let G : alg.Ω → ℝ := fun ω ↦ condVal (stoppedTrace alg Γ ω)
    have hcond_eq : G =ᵐ[alg.measure]
        alg.measure[fun ω ↦ PhaseState.phaseCost (alg.det ω) Γ |
          (isStoppingTime_tStop alg Γ).measurableSpace] := by
      rw [measurableSpace_tStop_eq alg Γ]
      have hX := measurable_stoppedTrace alg Γ
      have : MeasureTheory.IsFiniteMeasure (alg.measure.trim hX.comap_le) :=
        MeasureTheory.isFiniteMeasure_trim hX.comap_le
      have hf_int := integrable_phaseCost alg Γ
      have hg_int : MeasureTheory.Integrable G alg.measure := by
        have hm : Measurable G := Measurable.comp (g := condVal) (fun _ _ ↦ trivial) hX
        have hfin : (Set.range G).Finite := by
          change (Set.range (condVal ∘ stoppedTrace alg Γ)).Finite
          rw [Set.range_comp]; exact (finite_range_stoppedTrace alg Γ).image condVal
        exact integrable_of_finite_range hm hfin
      have hgm : @MeasureTheory.AEStronglyMeasurable alg.Ω ℝ _
          (MeasurableSpace.comap (stoppedTrace alg Γ) (⊤ : MeasurableSpace (List Bool))) _
          G alg.measure :=
        (@Measurable.comp alg.Ω (List Bool) ℝ
          (MeasurableSpace.comap (stoppedTrace alg Γ) (⊤ : MeasurableSpace (List Bool)))
          (⊤ : MeasurableSpace (List Bool)) _
          condVal (stoppedTrace alg Γ)
          (fun _ _ ↦ trivial)
          (@_root_.measurable_iff_comap_le alg.Ω (List Bool)
            (MeasurableSpace.comap (stoppedTrace alg Γ) (⊤ : MeasurableSpace (List Bool)))
            (⊤ : MeasurableSpace (List Bool)) (stoppedTrace alg Γ)
              |>.mpr le_rfl)).aestronglyMeasurable
      refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hX
        hf_int hg_int hgm fun L ↦ ?_
      set fib := stoppedTrace alg Γ ⁻¹' {L}
      by_cases hne : fib.Nonempty
      · obtain ⟨ω₀, hω₀⟩ := hne
        have hω₀_eq : stoppedTrace alg Γ ω₀ = L := hω₀
        set t := L.length
        have ht_eq : tStop (alg.det ω₀) Γ = t := by
          dsimp only [t]; rw [← hω₀_eq, stoppedTrace_eq]; exact (decisionTrace_length _ Γ _).symm
        have hspec₀ := tStop_spec_of_heavyEdge (alg.det ω₀) Γ heStar hni.1 hni.2
        rw [ht_eq] at hspec₀
        have hfib_eq : fib =
            { ω : alg.Ω | decisionTrace (alg.det ω) Γ t = L } := by
          ext ω
          simp only [fib, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro hL
            rw [stoppedTrace_eq] at hL
            have htω : tStop (alg.det ω) Γ = t := by
              dsimp only [t]; rw [← hL]; exact (decisionTrace_length _ Γ _).symm
            rw [htω] at hL; exact hL
          · intro htr
            have hspecω := tStop_spec_of_heavyEdge (alg.det ω) Γ heStar hni.1 hni.2
            have hst_all : ∀ s : ℕ, 1 ≤ s → s ≤ t →
                PhaseState.run (alg.det ω) Γ s = PhaseState.run (alg.det ω₀) Γ s := by
              intro s hs1 hst
              rw [← replayState_decisionTrace (alg.det ω) Γ hs1,
                ← replayState_decisionTrace (alg.det ω₀) Γ hs1,
                ← decisionTrace_drop (alg.det ω) Γ hst,
                ← decisionTrace_drop (alg.det ω₀) Γ hst, htr]
              have htr₀ : decisionTrace (alg.det ω₀) Γ t = L := by
                rw [← ht_eq, ← stoppedTrace_eq alg Γ ω₀]; exact hω₀_eq
              rw [htr₀]
            have hle1 : tStop (alg.det ω) Γ ≤ t := by
              rw [tStop_le_iff_of_heavyEdge (alg.det ω) Γ heStar hni.1 hni.2 t]
              rw [hst_all t hspec₀.1 le_rfl]
              exact ⟨hspec₀.1, hspec₀.2.2.2.2⟩
            have hge1 : t ≤ tStop (alg.det ω) Γ := by
              by_contra hlt
              push Not at hlt
              have hprev₀ := hspec₀.2.2.2.1 (tStop (alg.det ω) Γ) hspecω.1 hlt
              rw [← hst_all _ hspecω.1 (le_of_lt hlt)] at hprev₀
              exact hspecω.2.2.2.2 hprev₀
            have hteq : tStop (alg.det ω) Γ = t := le_antisymm hle1 hge1
            rw [stoppedTrace_eq, hteq]; exact htr
        have hfib_meas : MeasurableSet fib := hX (measurableSet_singleton L)
        have hlhs : ∫ ω in fib, G ω ∂alg.measure = alg.measure.real fib * condVal L := by
          have hcongr : Set.EqOn G (fun _ ↦ condVal L) fib := by
            intro ω hω; dsimp only [G]; rw [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω]
          rw [MeasureTheory.setIntegral_congr_fun hfib_meas hcongr, MeasureTheory.setIntegral_const,
            smul_eq_mul]
        rw [hlhs, hfib_eq]
        symm
        have hst_cost := fun (ω : alg.Ω) (hω : decisionTrace (alg.det ω) Γ t = L) ↦ by
          have hst_eq : PhaseState.run (alg.det ω) Γ t = replayState Γ L := by
            rw [← replayState_decisionTrace (alg.det ω) Γ hspec₀.1, hω]
          have hst_eq₀ : PhaseState.run (alg.det ω₀) Γ t = replayState Γ L := by
            rw [← replayState_decisionTrace (alg.det ω₀) Γ hspec₀.1, ← ht_eq,
              ← stoppedTrace_eq alg Γ ω₀]
            exact congrArg (replayState Γ) hω₀_eq
          have hdisc : (PhaseState.run (alg.det ω) Γ t).directEdgeIdx Γ = eStar := by
            rw [hst_eq, ← hst_eq₀]; exact hspec₀.2.2.1
          have hmd : (alg.det ω).MovesDirectBelow 1 :=
            (BoundaryDetAlg.isForwardGreedy_iff _).mp (hfg ω)
          exact phaseCost_after_heavyEdge_encounter (alg.det ω) Γ le_rfl hmd
            heStar hspec₀.1 hspec₀.2.1 hdisc
        exact randHeavyTest_fiber_integral_alg hhalf Γ hspec₀.1 (by omega) L
          (fun ω ↦ PhaseState.phaseCost (alg.det ω) Γ)
          ((replayState Γ L).costSoFar + (replayState Γ L).bVal Γ +
            (replayState Γ L).remWeight Γ + (replayState Γ L).dVal Γ)
          ((replayState Γ L).costSoFar + (replayState Γ L).aVal Γ +
            2 * (replayState Γ L).dVal Γ + 2 * (replayState Γ L).remWeight Γ)
          (fun ω hω hdir ↦ by
            have hst_eq : PhaseState.run (alg.det ω) Γ t = replayState Γ L := by
              rw [← replayState_decisionTrace (alg.det ω) Γ hspec₀.1, hω]
            rw [(hst_cost ω hω).2.1 hdir, hst_eq])
          (fun ω hω hback ↦ by
            have hst_eq : PhaseState.run (alg.det ω) Γ t = replayState Γ L := by
              rw [← replayState_decisionTrace (alg.det ω) Γ hspec₀.1, hω]
            rw [(hst_cost ω hω).2.2 hback, hst_eq])
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    filter_upwards [hcond_eq] with ω hωeq
    rw [← hωeq]
    have hspec := tStop_spec_of_heavyEdge (alg.det ω) Γ heStar hni.1 hni.2
    set t := tStop (alg.det ω) Γ
    set st := PhaseState.run (alg.det ω) Γ t
    have hrep : replayState Γ (stoppedTrace alg Γ ω) = st := by
      rw [stoppedTrace_eq]; exact replayState_decisionTrace (alg.det ω) Γ hspec.1
    have hsum : st.plusExp + st.minusExp = t := PhaseState.run_sum_eq _ Γ hspec.1 (by omega)
    have hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices := by omega
    have hpart := st.aVal_add_bVal_add_remWeight_add_dVal Γ hlt
    have hb_eq : st.bVal Γ = Γ.edgeWeight eStar := by
      rw [st.bVal_eq_edgeWeight_directEdgeIdx Γ hlt, hspec.2.2.1]
    have hheavy_def : Γ.totalWeight < 2 * Γ.edgeWeight eStar := by
      have h := (WeightedCycle.isHeavyEdge_iff Γ eStar).mp heStar; linarith
    have hopt_eq : Γ.opt = 2 * (st.aVal Γ + st.dVal Γ + st.remWeight Γ) := by
      rw [Γ.opt_eq_of_isHeavyEdge heStar]; linarith
    have ha0 := st.aVal_nonneg Γ
    have hd0 := st.dVal_nonneg Γ
    have hl0 := st.remWeight_nonneg Γ
    have hb_gt : st.aVal Γ + st.dVal Γ < st.bVal Γ := by linarith
    have hp_mem := pDir_mem_Icc (b := st.bVal Γ) (d := st.dVal Γ) hhalf ha0
    have hp_mul := pDir_mul_le (α := 1 / 2) hb_gt
    have haux := aux_gPot_heavy ha0 hd0
    have hr0 := rParam_pos
    rw [phiAtStop_eq, phiProcess_eq]
    dsimp only [G, condVal, phiPot]
    rw [hrep, hopt_eq]
    nlinarith [hp_mem.1, hp_mul, haux, hl0, hr0]
  · have hopt_eq := Γ.opt_eq_of_not_hasHeavyEdge hheavy
    have hts_eq : ∀ ω, tStop (alg.det ω) Γ = Γ.numVertices - 1 :=
      fun ω ↦ tStop_of_not_hasHeavyEdge _ Γ hheavy
    have hpc_meas : @MeasureTheory.StronglyMeasurable alg.Ω ℝ _
        (isStoppingTime_tStop alg Γ).measurableSpace
        (fun ω ↦ PhaseState.phaseCost (alg.det ω) Γ) := by
      rw [measurableSpace_tStop_eq alg Γ]
      obtain ⟨g, hg⟩ := phaseCost_factors alg Γ
      have heq : (fun ω ↦ PhaseState.phaseCost (alg.det ω) Γ) = g ∘ stoppedTrace alg Γ := by
        funext ω
        simp only [Function.comp_apply, stoppedTrace_eq, hts_eq ω]
        exact hg ω
      rw [heq]
      exact (@Measurable.comp alg.Ω (List Bool) ℝ
        (MeasurableSpace.comap (stoppedTrace alg Γ) (⊤ : MeasurableSpace (List Bool)))
        (⊤ : MeasurableSpace (List Bool)) _
        g (stoppedTrace alg Γ)
        (fun _ _ ↦ trivial)
        (@_root_.measurable_iff_comap_le alg.Ω (List Bool)
          (MeasurableSpace.comap (stoppedTrace alg Γ) (⊤ : MeasurableSpace (List Bool)))
          (⊤ : MeasurableSpace (List Bool)) (stoppedTrace alg Γ) |>.mpr le_rfl)).stronglyMeasurable
    have hcond_self :
        alg.measure[fun ω ↦ PhaseState.phaseCost (alg.det ω) Γ |
          (isStoppingTime_tStop alg Γ).measurableSpace] =
          fun ω ↦ PhaseState.phaseCost (alg.det ω) Γ :=
      MeasureTheory.condExp_of_stronglyMeasurable (isStoppingTime_tStop alg Γ).measurableSpace_le
        hpc_meas (integrable_phaseCost alg Γ)
    rw [hcond_self]
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only
    set fin := PhaseState.run (alg.det ω) Γ (Γ.numVertices - 1)
    have hsum : fin.plusExp + fin.minusExp = Γ.numVertices - 1 :=
      PhaseState.run_sum_eq _ Γ (t := Γ.numVertices - 1) (by omega) le_rfl
    have hpart := fin.aVal_add_dVal_of_allVisited Γ (by omega)
    have haux := aux_gPot_no_heavy (a := fin.aVal Γ) (d := fin.dVal Γ)
    rw [PhaseState.phaseCost_eq, hopt_eq, ← hpart, phiAtStop_eq, phiProcess_eq, hts_eq ω]
    unfold phiPot
    linarith

/-! ### Lemma `lem:supermartingale`: One-step supermartingale inequality -/

private theorem supermartingale_step_ineq {a b d C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    let p := pDir (1 / 2) a b d
    p * phiPot (a + b) d (C + b) + (1 - p) * phiPot d (a + b) (C + a + d) ≤ phiPot a d C := by
  set p := pDir (1 / 2) a b d
  by_cases hle : b ≤ (1 / 2 + 1) * a + d
  · have hp1 : p = 1 := pDir_of_le hle
    rw [hp1]
    unfold phiPot
    have hmono := gPot_mono (a₁ := a) (a₂ := a + b) (d₁ := d) (d₂ := d) (by linarith) le_rfl
    linarith
  · push Not at hle
    by_cases ha0 : a = 0
    · subst ha0
      have hp0 : p = 0 := by
        dsimp only [p]
        rw [pDir_of_gt hle]; ring
      rw [hp0]
      unfold phiPot
      have hmono := gPot_mono (a₁ := 0) (a₂ := d) (d₁ := d) (d₂ := 0 + b) hd (by linarith)
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      set x := b - a - d
      have hxpos : 0 < x := by linarith
      have hxne : x ≠ 0 := ne_of_gt hxpos
      have hp_eq : p = a / (2 * x) := by
        dsimp only [p]
        rw [pDir_of_gt hle]
        have heq : b - d - a = x := by dsimp only [x]; ring
        rw [heq]; field_simp [hxne]
      have hge_ab : d ≤ a + b := by linarith
      have hg1 : gPot (a + b) d = ((4 * rParam - 1) * (a + b) + d) / 2 := gPot_of_ge hge_ab
      have hg2 : gPot d (a + b) = 2 * rParam * (a + b) := gPot_of_le hge_ab
      have hamgm : 2 * a * Real.sqrt rParam ≤ 2 * rParam * x + a ^ 2 / (2 * x) := by
        have hsq_nonneg : 0 ≤ (2 * Real.sqrt rParam * x - a) ^ 2 / (2 * x) := by positivity
        have hr_sq : Real.sqrt rParam ^ 2 = rParam := Real.sq_sqrt (le_of_lt rParam_pos)
        have hid : (2 * Real.sqrt rParam * x - a) ^ 2 / (2 * x) =
            2 * rParam * x + a ^ 2 / (2 * x) - 2 * a * Real.sqrt rParam := by
          field_simp [hxne]
          nlinarith [hr_sq]
        linarith
      have hmagic := rParam_magic_identity
      have hr_gt : 1 / 4 < rParam := rParam_bounds.1
      unfold phiPot
      rw [hg1, hg2, hp_eq]
      rcases le_total a d with had | hda
      · rw [gPot_of_le had]
        have hdiff : a / (2 * x) * (C + b - (a + b) - ((4 * rParam - 1) * (a + b) + d) / 2) +
            (1 - a / (2 * x)) * (C + a + d - d - 2 * rParam * (a + b)) -
            (C - a - 2 * rParam * d) =
            (9 / 4 - 4 * rParam) * a - (2 * rParam * x + a ^ 2 / (2 * x)) := by
          have hb_eq : b = x + a + d := by dsimp only [x]; ring
          rw [hb_eq]
          field_simp [hxne]
          ring
        nlinarith [hdiff, hamgm, hmagic, hr_gt, hapos]
      · rw [gPot_of_ge hda]
        have hdiff : a / (2 * x) * (C + b - (a + b) - ((4 * rParam - 1) * (a + b) + d) / 2) +
            (1 - a / (2 * x)) * (C + a + d - d - 2 * rParam * (a + b)) -
            (C - a - ((4 * rParam - 1) * a + d) / 2) =
            (7 / 4 - 2 * rParam) * a + (1 / 2 - 2 * rParam) * d -
              (2 * rParam * x + a ^ 2 / (2 * x)) := by
          have hb_eq : b = x + a + d := by dsimp only [x]; ring
          rw [hb_eq]
          field_simp [hxne]
          ring
        nlinarith [hdiff, hamgm, hmagic, hr_gt, hd]

/-- **Lemma `lem:supermartingale`** (Section 3.1 of `arXiv:2607.11203`): for `RandHeavyTest_{1/2}`
on any nontrivial cycle `Γ`, the stopped potential process `Φ*_t` is a supermartingale with
respect to `(ℱ_t)_{t ≥ 0}`, i.e., `𝔼[Φ*_{t+1} | ℱ_t] ≤ Φ*_t` almost surely for every `t ≥ 1`. -/
theorem stopped_potential_supermartingale {Γ : WeightedCycle} (hnt : Γ.IsNontrivial)
    (t : ℕ) (ht : 1 ≤ t) :
    let alg := randHeavyTest (1 / 2)
    alg.measure[stoppedPhiProcess phiPot alg Γ (t + 1) | historyFiltration alg Γ t] ≤ᵐ[alg.measure]
      stoppedPhiProcess phiPot alg Γ t := by
  dsimp only
  let _ : MeasurableSpace (List Bool) := ⊤
  have : MeasurableSingletonClass (List Bool) := ⟨fun _ ↦ trivial⟩
  set hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  set alg := randHeavyTest (1 / 2)
  let _ := alg.instMeasurableSpace
  let _ := alg.instIsProbabilityMeasure
  have hn := Γ.three_le
  by_cases ht_ge : Γ.numVertices - 1 ≤ t
  · have heq : stoppedPhiProcess phiPot alg Γ (t + 1) = stoppedPhiProcess phiPot alg Γ t := by
      funext ω
      rw [stoppedPhiProcess_eq, stoppedPhiProcess_eq]
      have hle := tStop_le (alg.det ω) Γ
      rw [min_eq_right (by omega), min_eq_right (by omega)]
    rw [heq]
    obtain ⟨g, hg⟩ := stoppedPhiProcess_factors phiPot alg hnt t ht
    have hsm : @MeasureTheory.StronglyMeasurable alg.Ω ℝ _
        (historyFiltration alg Γ t)
        (stoppedPhiProcess phiPot alg Γ t) := by
      rw [historyFiltration_apply]
      have hcomp : stoppedPhiProcess phiPot alg Γ t =
          g ∘ fun ω ↦ decisionTrace (alg.det ω) Γ t := funext hg
      rw [hcomp]
      exact (@Measurable.comp alg.Ω (List Bool) ℝ
        (MeasurableSpace.comap (fun ω ↦ decisionTrace (alg.det ω) Γ t)
          (⊤ : MeasurableSpace (List Bool)))
        (⊤ : MeasurableSpace (List Bool)) _
        g (fun ω ↦ decisionTrace (alg.det ω) Γ t)
        (fun _ _ ↦ trivial)
        (@_root_.measurable_iff_comap_le alg.Ω (List Bool)
          (MeasurableSpace.comap (fun ω ↦ decisionTrace (alg.det ω) Γ t)
            (⊤ : MeasurableSpace (List Bool)))
          (⊤ : MeasurableSpace (List Bool))
          (fun ω ↦ decisionTrace (alg.det ω) Γ t) |>.mpr le_rfl)).stronglyMeasurable
    rw [MeasureTheory.condExp_of_stronglyMeasurable ((historyFiltration alg Γ).le t) hsm
      (integrable_stoppedPhiProcess phiPot alg hnt t ht)]
  · have htn : t < Γ.numVertices - 1 := by omega
    obtain ⟨gCur, hgCur⟩ := stoppedPhiProcess_factors phiPot alg hnt t ht
    classical
    let isStopped : List Bool → Prop := fun L ↦
      if h : Γ.HasHeavyEdge then
        let eStar := Classical.choose ((WeightedCycle.hasHeavyEdge_iff_exists Γ).mp h)
        ¬ ((replayState Γ L).plusExp < eStar.val ∧
          eStar.val < Γ.numVertices - 1 - (replayState Γ L).minusExp)
      else False
    let condVal : List Bool → ℝ := fun L ↦
      if isStopped L then gCur L
      else
        let st := replayState Γ L
        let p := pDir (1 / 2) (st.aVal Γ) (st.bVal Γ) (st.dVal Γ)
        p * phiPot (st.aVal Γ + st.bVal Γ) (st.dVal Γ) (st.costSoFar + st.bVal Γ) +
        (1 - p) * phiPot (st.dVal Γ) (st.aVal Γ + st.bVal Γ)
          (st.costSoFar + st.aVal Γ + st.dVal Γ)
    let G : alg.Ω → ℝ := fun ω ↦ condVal (decisionTrace (alg.det ω) Γ t)
    have hisStopped_iff : ∀ ω : alg.Ω,
        isStopped (decisionTrace (alg.det ω) Γ t) ↔
          tStop (alg.det ω) Γ ≤ t := by
      intro ω
      dsimp only [isStopped]
      by_cases hheavy : Γ.HasHeavyEdge
      · simp only [hheavy, ↓reduceDIte]
        have heStar : Γ.IsHeavyEdge
            (Classical.choose ((WeightedCycle.hasHeavyEdge_iff_exists Γ).mp hheavy)) :=
          Classical.choose_spec ((WeightedCycle.hasHeavyEdge_iff_exists Γ).mp hheavy)
        have hni := (WeightedCycle.isNontrivial_iff Γ).mp hnt _ heStar
        rw [replayState_decisionTrace (alg.det ω) Γ ht,
          tStop_le_iff_of_heavyEdge _ Γ heStar hni.1 hni.2 t]
        simp [ht]
      · simp only [hheavy, ↓reduceDIte, false_iff, not_le]
        rw [tStop_of_not_hasHeavyEdge _ Γ hheavy]
        exact htn
    have hcond_eq : G =ᵐ[alg.measure]
        alg.measure[stoppedPhiProcess phiPot alg Γ (t + 1) | historyFiltration alg Γ t] := by
      rw [historyFiltration_apply]
      have hX := (finite_range_and_measurable_decisionTrace alg Γ t).2
      have : MeasureTheory.IsFiniteMeasure (alg.measure.trim hX.comap_le) :=
        MeasureTheory.isFiniteMeasure_trim hX.comap_le
      have hf_int := integrable_stoppedPhiProcess phiPot alg hnt (t + 1) (by omega)
      have hg_int := integrable_of_factors_through_trace alg Γ t condVal (fun _ ↦ rfl)
      have hgm : @MeasureTheory.AEStronglyMeasurable alg.Ω ℝ _
          (MeasurableSpace.comap (fun ω ↦ decisionTrace (alg.det ω) Γ t)
            (⊤ : MeasurableSpace (List Bool))) _
          G alg.measure :=
        (@Measurable.comp alg.Ω (List Bool) ℝ
          (MeasurableSpace.comap (fun ω ↦ decisionTrace (alg.det ω) Γ t)
            (⊤ : MeasurableSpace (List Bool)))
          (⊤ : MeasurableSpace (List Bool)) _
          condVal (fun ω ↦ decisionTrace (alg.det ω) Γ t)
          (fun _ _ ↦ trivial)
          (@_root_.measurable_iff_comap_le alg.Ω (List Bool)
            (MeasurableSpace.comap (fun ω ↦ decisionTrace (alg.det ω) Γ t)
              (⊤ : MeasurableSpace (List Bool)))
            (⊤ : MeasurableSpace (List Bool))
            (fun ω ↦ decisionTrace (alg.det ω) Γ t)
              |>.mpr le_rfl)).aestronglyMeasurable
      refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hX
        hf_int hg_int hgm fun L ↦ ?_
      set E : Set alg.Ω := { ω | decisionTrace (alg.det ω) Γ t = L }
      have hE_meas : MeasurableSet E := hX (measurableSet_singleton L)
      have hE_eq : (fun ω ↦ decisionTrace (alg.det ω) Γ t) ⁻¹' {L} = E := rfl
      rw [hE_eq]
      have hlhs : ∫ ω in E, G ω ∂alg.measure = alg.measure.real E * condVal L := by
        have hcongr : Set.EqOn G (fun _ ↦ condVal L) E := by
          intro ω hω; dsimp only [G]; rw [hω]
        rw [MeasureTheory.setIntegral_congr_fun hE_meas hcongr, MeasureTheory.setIntegral_const,
          smul_eq_mul]
      rw [hlhs]
      by_cases hstop : isStopped L
      · simp only [condVal, hstop, ↓reduceIte]
        have hcongr : Set.EqOn (stoppedPhiProcess phiPot alg Γ (t + 1)) (fun _ ↦ gCur L) E := by
          intro ω hω
          have hle : tStop (alg.det ω) Γ ≤ t := by
            rw [← hisStopped_iff ω, hω]; exact hstop
          have heq : stoppedPhiProcess phiPot alg Γ (t + 1) ω =
              stoppedPhiProcess phiPot alg Γ t ω := by
            rw [stoppedPhiProcess_eq, stoppedPhiProcess_eq,
              min_eq_right (by omega), min_eq_right hle]
          rw [heq, hgCur ω, hω]
        rw [MeasureTheory.setIntegral_congr_fun hE_meas hcongr, MeasureTheory.setIntegral_const,
          smul_eq_mul]
      · simp only [condVal, hstop, ↓reduceIte]
        symm
        exact randHeavyTest_fiber_integral_alg hhalf Γ ht htn L
          (stoppedPhiProcess phiPot alg Γ (t + 1))
          (phiPot ((replayState Γ L).aVal Γ + (replayState Γ L).bVal Γ)
            ((replayState Γ L).dVal Γ) ((replayState Γ L).costSoFar + (replayState Γ L).bVal Γ))
          (phiPot ((replayState Γ L).dVal Γ)
            ((replayState Γ L).aVal Γ + (replayState Γ L).bVal Γ)
            ((replayState Γ L).costSoFar + (replayState Γ L).aVal Γ + (replayState Γ L).dVal Γ))
          (fun ω hω hdir ↦ by
            have hlt_ts : t < tStop (alg.det ω) Γ := by
              by_contra hle; push Not at hle
              exact hstop (hω ▸ (hisStopped_iff ω).mpr hle)
            have hst_eq : PhaseState.run (alg.det ω) Γ t = replayState Γ L := by
              rw [← replayState_decisionTrace _ Γ ht, hω]
            have hsum := PhaseState.run_sum_eq (alg.det ω) Γ ht (by omega)
            have hlt_st : (PhaseState.run (alg.det ω) Γ t).plusExp +
                (PhaseState.run (alg.det ω) Γ t).minusExp + 1 <
                Γ.numVertices := by omega
            have htrans := PhaseState.step_direct (alg.det ω) Γ _ hlt_st hdir
            rw [stoppedPhiProcess_eq, phiProcess_eq,
              min_eq_left (by omega : t + 1 ≤ tStop (alg.det ω) Γ),
              PhaseState.run_succ _ Γ ht, htrans.1, htrans.2.1, htrans.2.2, hst_eq])
          (fun ω hω hback ↦ by
            have hlt_ts : t < tStop (alg.det ω) Γ := by
              by_contra hle; push Not at hle
              exact hstop (hω ▸ (hisStopped_iff ω).mpr hle)
            have hst_eq : PhaseState.run (alg.det ω) Γ t = replayState Γ L := by
              rw [← replayState_decisionTrace _ Γ ht, hω]
            have hsum := PhaseState.run_sum_eq (alg.det ω) Γ ht (by omega)
            have hlt_st : (PhaseState.run (alg.det ω) Γ t).plusExp +
                (PhaseState.run (alg.det ω) Γ t).minusExp + 1 <
                Γ.numVertices := by omega
            have htrans := PhaseState.step_backtrack (alg.det ω) Γ _ hlt_st hback
            rw [stoppedPhiProcess_eq, phiProcess_eq,
              min_eq_left (by omega : t + 1 ≤ tStop (alg.det ω) Γ),
              PhaseState.run_succ _ Γ ht, htrans.1, htrans.2.1, htrans.2.2, hst_eq])
    filter_upwards [hcond_eq] with ω hωeq
    rw [← hωeq]
    dsimp only [G, condVal]
    by_cases hstop : isStopped (decisionTrace (alg.det ω) Γ t)
    · simp only [hstop, ↓reduceIte]
      rw [← hgCur ω]
    · simp only [hstop, ↓reduceIte]
      have hlt_ts : t < tStop (alg.det ω) Γ := by
        by_contra hle; push Not at hle; exact hstop ((hisStopped_iff ω).mpr hle)
      rw [replayState_decisionTrace (alg.det ω) Γ ht,
        stoppedPhiProcess_eq, phiProcess_eq, min_eq_left (le_of_lt hlt_ts)]
      set st := PhaseState.run (alg.det ω) Γ t
      exact supermartingale_step_ineq (st.aVal_nonneg Γ) (st.bVal_nonneg Γ) (st.dVal_nonneg Γ)

/-! ### Theorem 2 (`thm:distrand`) and Strict Separation Below Deterministic Optimum -/

/-- **Theorem 2 (`thm:distrand`)** (Section 1 & Section 3 of `arXiv:2607.11203`):
`RandHeavyTest_{0.5}` is `(1 + (3 - √2)² / 8)`-competitive on all weighted cycles. -/
theorem randHeavyTest_half_isCompetitive :
    (randHeavyTestAlg (1 / 2)).IsCompetitive
      (1 + (3 - Real.sqrt 2) ^ 2 / 8) := by
  set hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [randHeavyTestAlg_eq, RandCycleAlg.isCompetitive_iff]
  intro Γ
  change (randHeavyTest (1 / 2)).toRandCycleAlg.expectedCost Γ ≤
    ENNReal.ofReal ((1 + rParam) * Γ.opt)
  by_cases hnt : Γ.IsNontrivial
  · exact potential_function_bound (randHeavyTest (1 / 2)) hnt phiPot
      (Filter.Eventually.of_forall (potential_start_nonpos (randHeavyTest (1 / 2)) Γ))
      (last_step_bound hnt)
      (fun t ht ↦ stopped_potential_supermartingale hnt t ht)
  · rw [WeightedCycle.isNontrivial_iff] at hnt
    push Not at hnt
    obtain ⟨eStar, heStar, hinc⟩ := hnt
    have hinc' : eStar.val = 0 ∨ eStar.val = Γ.numVertices - 1 := by
      by_cases h0 : eStar.val = 0
      · exact Or.inl h0
      · exact Or.inr (hinc h0)
    have hsl := (BoundaryRandAlg.startsWithLighter_iff _).mp
      (randHeavyTest_startsWithLighter (1 / 2))
    have hfg := (BoundaryRandAlg.isForwardGreedy_iff _).mp
      (randHeavyTest_isForwardGreedy (1 / 2) hhalf)
    rw [BoundaryRandAlg.expectedCost_toRandCycleAlg]
    have hcost_eq : (fun ω : CoinSpace ↦
        ENNReal.ofReal (PhaseState.phaseCost (randHeavyTestDet (1 / 2) ω) Γ)) =
        fun _ ↦ ENNReal.ofReal Γ.opt := funext fun ω ↦ by
      rw [phaseCost_eq_opt_of_heavy_incident (randHeavyTestDet (1 / 2) ω) Γ le_rfl (hsl ω)
        ((BoundaryDetAlg.isForwardGreedy_iff _).mp (hfg ω)) heStar hinc']
    change ∫⁻ ω, ENNReal.ofReal (PhaseState.phaseCost (randHeavyTestDet (1 / 2) ω) Γ) ∂coinMeasure ≤
      _
    rw [hcost_eq, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [rParam_pos, Γ.opt_nonneg])

/-- **Theorem 2 (`thm:distrand`)** (extended-real competitive ratio bound):
`(randHeavyTestAlg (1 / 2)).competitiveRatio ≤ ENNReal.ofReal (1 + (3 - √2)² / 8)`. -/
theorem randHeavyTest_half_competitiveRatio_le :
    (randHeavyTestAlg (1 / 2)).competitiveRatio ≤
      ENNReal.ofReal (1 + (3 - Real.sqrt 2) ^ 2 / 8) :=
  RandCycleAlg.competitiveRatio_le_of_isCompetitive (by positivity)
    randHeavyTest_half_isCompetitive

/-- Strict separation: `RandHeavyTest_{0.5}` breaks the deterministic lower bound `(√3 + 1) / 2`
(`1 + (3 - √2)² / 8 < (√3 + 1) / 2`, Section 1 of `arXiv:2607.11203`). -/
theorem randHeavyTest_beats_deterministic :
    1 + (3 - Real.sqrt 2) ^ 2 / 8 < (Real.sqrt 3 + 1) / 2 := by
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2lo : (1.4 : ℝ) < Real.sqrt 2 := sqrt2_bounds.1
  have h3lo : (1.7 : ℝ) < Real.sqrt 3 := by
    have h : (1.7 : ℝ) ^ 2 < 3 := by norm_num
    calc (1.7 : ℝ) = Real.sqrt ((1.7 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) h
  nlinarith [h2sq, h2lo, h3lo]

end Papers.arxiv_2607_11203
