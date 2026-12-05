module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.MarkovChain.PotentialTheory
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import TauCeti.Probability.Process.HittingTime
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2609_02614.FrequencyCorrelation
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Metastable Partition, Killed Semigroup, Doob `Q`-Process, and Local Lorentzian PSD

Formalizes Sections 5.1 and 5.2 of Chekroun and Lucarini (`arXiv:2609.02614v1`):

1. **Committors & noise-regularized partition (Sec. 5.1, Eqs. 70--75)**: `coreHittingTime`,
   `committor`, `sum_committor_le_one`, `sum_committor_eq_one`, `metastableNeighborhood` (`W_a^η`),
   and `pairwiseDisjoint_metastableNeighborhood` (`η ≤ 1/2`).
2. **Killed semigroup, QSD & Doob `Q`-process (Sec. 5.2, Eqs. 76--88)**: `killedKernel`,
   sub-Markov bound, QSD exponential survival decay and conditional invariance, `doobQKernel`
   via `Kernel.doobTransform` (`IsMarkovKernel`), conditioning limit `T → ∞` (Eq. 81),
   abstract & Euclidean diffusion generators (`eucDiffusionGenerator_doobTransform_eq`, Eq. 85),
   `doobInvariantMeasure` invariance (Eq. 86), and spectral shift `λ_j^D - λ_0^D`
   (`spectralGap_shift`, `localConditionedGap`, Eqs. 87--88).
3. **Local conditioned Lorentzian PSD (Eqs. 93--94)**: `lorentzian_fourier_eq`.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section CommittorsAndNeighborhoods

variable {E Ω ι : Type*}

/-- **Core first-hitting time** `τ_a^{hit}(ω) = inf {t ≥ 0 | X t ω ∈ U}` in `ℝ≥0∞` (Eq. 70). -/
def coreHittingTime (X : ℝ → Ω → E) (U : Set E) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : X t ω ∈ U), ENNReal.ofReal t

theorem coreHittingTime_def (X : ℝ → Ω → E) (U : Set E) (ω : Ω) :
    coreHittingTime X U ω = ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : X t ω ∈ U), ENNReal.ofReal t := by
  rw [coreHittingTime]

theorem coreHittingTime_eq_zero_of_mem {X : ℝ → Ω → E} {U : Set E} {ω : Ω}
    (h0 : X 0 ω ∈ U) : coreHittingTime X U ω = 0 := by
  rw [coreHittingTime_def]
  exact le_antisymm ((iInf₂_le (0 : ℝ) le_rfl).trans ((iInf_le _ h0).trans (by simp))) bot_le

theorem coreHittingTime_mono (X : ℝ → Ω → E) {U₁ U₂ : Set E} (hsub : U₁ ⊆ U₂) (ω : Ω) :
    coreHittingTime X U₂ ω ≤ coreHittingTime X U₁ ω := by
  rw [coreHittingTime_def, coreHittingTime_def]
  refine le_iInf₂ fun t ht ↦ le_iInf fun hU₁ ↦ ?_
  exact (iInf₂_le t ht).trans (iInf_le _ (hsub hU₁))

/-- **Committor probability** `q_a(x) = P_x {ω | τ_a(ω) < ⨅ b ≠ a, τ_b(ω)}` (Eq. 71). -/
def committor [MeasurableSpace Ω] (P : E → Measure Ω) (X : ℝ → Ω → E)
    (U : ι → Set E) (a : ι) (x : E) : ℝ :=
  (P x).real {ω | coreHittingTime X (U a) ω < ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω}

theorem committor_def [MeasurableSpace Ω] (P : E → Measure Ω) (X : ℝ → Ω → E)
    (U : ι → Set E) (a : ι) (x : E) :
    committor P X U a x =
      (P x).real {ω | coreHittingTime X (U a) ω <
        ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω} := by
  rw [committor]

theorem committor_nonneg [MeasurableSpace Ω] (P : E → Measure Ω) (X : ℝ → Ω → E)
    (U : ι → Set E) (a : ι) (x : E) : 0 ≤ committor P X U a x := by
  rw [committor_def]; exact measureReal_nonneg

theorem committor_le_one [MeasurableSpace Ω] (P : E → Measure Ω) (X : ℝ → Ω → E)
    (U : ι → Set E) (a : ι) (x : E) [IsProbabilityMeasure (P x)] :
    committor P X U a x ≤ 1 := by
  rw [committor_def]; exact measureReal_le_one

private def committorEvent (X : ℝ → Ω → E) (U : ι → Set E) (a : ι) : Set Ω :=
  {ω | coreHittingTime X (U a) ω < ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω}

private lemma pairwiseDisjoint_committorEvent (X : ℝ → Ω → E) (U : ι → Set E) :
    Pairwise (Function.onFun Disjoint (committorEvent X U)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro ω ha hb
  change coreHittingTime X (U a) ω < ⨅ (c : ι) (_ : c ≠ a), coreHittingTime X (U c) ω at ha
  change coreHittingTime X (U b) ω < ⨅ (c : ι) (_ : c ≠ b), coreHittingTime X (U c) ω at hb
  have h1 : coreHittingTime X (U a) ω < coreHittingTime X (U b) ω :=
    lt_of_lt_of_le ha (iInf₂_le b hab.symm)
  have h2 : coreHittingTime X (U b) ω < coreHittingTime X (U a) ω :=
    lt_of_lt_of_le hb (iInf₂_le a hab)
  exact lt_asymm h1 h2

/-- **Committor sub-simplex inequality (Eq. 72)**: `∑_a q_a(x) ≤ 1` for pairwise disjoint
winning-core hitting events. -/
theorem sum_committor_le_one [Fintype ι] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (U : ι → Set E) (x : E) [IsProbabilityMeasure (P x)]
    (hm : ∀ a : ι, MeasurableSet {ω | coreHittingTime X (U a) ω <
      ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω}) :
    ∑ a : ι, committor P X U a x ≤ 1 := by
  have hsum : (∑ a : ι, P x (committorEvent X U a)) =
      P x (⋃ a : ι, committorEvent X U a) :=
    (tsum_fintype _).symm.trans (measure_iUnion (pairwiseDisjoint_committorEvent X U) hm).symm
  have hle : (∑ a : ι, P x (committorEvent X U a)) ≤ 1 := by
    rw [hsum]; exact prob_le_one
  calc ∑ a : ι, committor P X U a x
      = ∑ a : ι, (P x (committorEvent X U a)).toReal :=
        Finset.sum_congr rfl fun a _ ↦ by rw [committor_def, measureReal_def]; rfl
    _ = (∑ a : ι, P x (committorEvent X U a)).toReal :=
        (ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _).symm
    _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
    _ = 1 := ENNReal.toReal_one

/-- **Exact committor partition of unity (Eq. 72)**: `∑_a q_a(x) = 1` when hitting a unique core
first holds `P_x`-a.s. -/
theorem sum_committor_eq_one [Fintype ι] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (U : ι → Set E) (x : E) [IsProbabilityMeasure (P x)]
    (hm : ∀ a : ι, MeasurableSet {ω | coreHittingTime X (U a) ω <
      ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω})
    (hae : ∀ᵐ ω ∂(P x), ∃ a : ι, coreHittingTime X (U a) ω <
      ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω) :
    ∑ a : ι, committor P X U a x = 1 := by
  have huni : P x (⋃ a : ι, committorEvent X U a) = 1 := by
    rw [← measure_univ (μ := P x)]
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    simpa [committorEvent, Set.mem_iUnion] using hω
  have hsum : (∑ a : ι, P x (committorEvent X U a)) = 1 :=
    ((tsum_fintype _).symm.trans
      (measure_iUnion (pairwiseDisjoint_committorEvent X U) hm).symm).trans huni
  calc ∑ a : ι, committor P X U a x
      = ∑ a : ι, (P x (committorEvent X U a)).toReal :=
        Finset.sum_congr rfl fun a _ ↦ by rw [committor_def, measureReal_def]; rfl
    _ = (∑ a : ι, P x (committorEvent X U a)).toReal :=
        (ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _).symm
    _ = 1 := by rw [hsum, ENNReal.toReal_one]

/-- `q_a(x) = 1` on core `U a` whenever `X 0 ω = x` a.s. and other cores have positive hitting
times a.s. (Eq. 74 precondition). -/
theorem committor_eq_one_of_mem_core [Finite ι] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (U : ι → Set E) {a : ι} {x : E} [IsProbabilityMeasure (P x)]
    (hx : x ∈ U a) (hinit : ∀ᵐ ω ∂(P x), X 0 ω = x)
    (hother : ∀ b : ι, b ≠ a → ∀ᵐ ω ∂(P x), 0 < coreHittingTime X (U b) ω) :
    committor P X U a x = 1 := by
  classical
  have := Fintype.ofFinite ι
  have hall : ∀ᵐ ω ∂(P x), ∀ b : ι, b ≠ a → 0 < coreHittingTime X (U b) ω := by
    rw [ae_all_iff]
    intro b
    by_cases hba : b = a
    · exact ae_of_all _ fun _ h ↦ absurd hba h
    · filter_upwards [hother b hba] with ω hω _ using hω
  have hs_univ : {ω | coreHittingTime X (U a) ω <
      ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω} =ᵐ[P x] (Set.univ : Set Ω) := by
    filter_upwards [hinit, hall] with ω h0 hb
    simp only [Set.mem_univ, iff_true]
    rw [coreHittingTime_eq_zero_of_mem (h0 ▸ hx)]
    by_cases hne : ∃ b : ι, b ≠ a
    · have hfin : (Finset.univ.filter (fun b : ι ↦ b ≠ a)).Nonempty := by
        obtain ⟨b, hb'⟩ := hne
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩⟩
      calc (0 : ℝ≥0∞)
          < Finset.inf' (Finset.univ.filter (fun b : ι ↦ b ≠ a)) hfin
              (fun b ↦ coreHittingTime X (U b) ω) :=
            (Finset.lt_inf'_iff _).mpr fun b hb' ↦ hb b (Finset.mem_filter.mp hb').2
        _ ≤ ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω :=
            le_iInf₂ fun b hba ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩)
    · push Not at hne
      have htop : (⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω) = ⊤ :=
        iInf_eq_top.mpr fun b ↦ iInf_eq_top.mpr fun hba ↦ absurd (hne b) hba
      rw [htop]; exact ENNReal.zero_lt_top
  rw [committor_def, measureReal_def, measure_congr hs_univ, measure_univ, ENNReal.toReal_one]

/-- `q_a(x) = 0` on any competing core `U b` (`b ≠ a`) whenever `X 0 ω = x` a.s. (Eq. 74). -/
theorem committor_eq_zero_of_mem_other_core [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (U : ι → Set E) {a b : ι} (hba : b ≠ a) {x : E}
    (hx : x ∈ U b) (hinit : ∀ᵐ ω ∂(P x), X 0 ω = x) :
    committor P X U a x = 0 := by
  have hs_empty : {ω | coreHittingTime X (U a) ω <
      ⨅ (c : ι) (_ : c ≠ a), coreHittingTime X (U c) ω} =ᵐ[P x] (∅ : Set Ω) := by
    filter_upwards [hinit] with ω h0
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hlt
    have hb0 : coreHittingTime X (U b) ω = 0 := coreHittingTime_eq_zero_of_mem (h0 ▸ hx)
    have hle : (⨅ (c : ι) (_ : c ≠ a), coreHittingTime X (U c) ω) ≤ 0 :=
      (iInf₂_le b hba).trans hb0.le
    exact not_lt_of_ge hle ((bot_le : 0 ≤ coreHittingTime X (U a) ω).trans_lt hlt)
  rw [committor_def, measureReal_def, measure_congr hs_empty, measure_empty, ENNReal.toReal_zero]

/-- **Kronecker delta boundary values of `committor` on cores (Eq. 74)**:
`q_a(x) = δ_{ab}` on `U b` under `X 0 = x` a.s. (and positive hitting times of competing cores). -/
theorem committor_kronecker_on_cores [DecidableEq ι] [Finite ι] [MeasurableSpace Ω]
    (P : E → Measure Ω) (X : ℝ → Ω → E) (U : ι → Set E) {a b : ι} {x : E}
    [IsProbabilityMeasure (P x)] (hx : x ∈ U b) (hinit : ∀ᵐ ω ∂(P x), X 0 ω = x)
    (hother : b = a → ∀ c : ι, c ≠ a → ∀ᵐ ω ∂(P x), 0 < coreHittingTime X (U c) ω) :
    committor P X U a x = if a = b then 1 else 0 := by
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte]
    exact committor_eq_one_of_mem_core P X U hx hinit (hother rfl)
  · simp only [Ne.symm hba, ↓reduceIte]
    exact committor_eq_zero_of_mem_other_core P X U hba hx hinit

/-- **Stopped transition kernel** absorbing the chain inside competing cores `⋃ b ≠ a, U b`. -/
def stoppedCoresKernel [MeasurableSpace E] [Countable ι] (κ : Kernel E E) (U : ι → Set E)
    (hU : ∀ b : ι, MeasurableSet (U b)) (a : ι) : Kernel E E := by
  classical
  exact Kernel.piecewise
    (MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ : b ≠ a ↦ hU b) Kernel.id κ

theorem stoppedCoresKernel_apply_of_mem [MeasurableSpace E] [Countable ι] (κ : Kernel E E)
    (U : ι → Set E) (hU : ∀ b : ι, MeasurableSet (U b)) (a : ι) {x : E}
    (hx : x ∈ ⋃ (b : ι) (_ : b ≠ a), U b) :
    stoppedCoresKernel κ U hU a x = Kernel.id x := by
  classical
  dsimp only [stoppedCoresKernel]
  rw [Kernel.piecewise_apply]; simp [hx]

theorem stoppedCoresKernel_apply_of_notMem [MeasurableSpace E] [Countable ι] (κ : Kernel E E)
    (U : ι → Set E) (hU : ∀ b : ι, MeasurableSet (U b)) (a : ι) {x : E}
    (hx : x ∉ ⋃ (b : ι) (_ : b ≠ a), U b) :
    stoppedCoresKernel κ U hU a x = κ x := by
  classical
  dsimp only [stoppedCoresKernel]
  rw [Kernel.piecewise_apply]; simp [hx]

instance instIsMarkovKernelStoppedCoresKernel [MeasurableSpace E] [Countable ι]
    (κ : Kernel E E) [IsMarkovKernel κ] (U : ι → Set E)
    (hU : ∀ b : ι, MeasurableSet (U b)) (a : ι) :
    IsMarkovKernel (stoppedCoresKernel κ U hU a) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : x ∈ ⋃ (b : ι) (_ : b ≠ a), U b
  · rw [stoppedCoresKernel_apply_of_mem κ U hU a hx]; exact measure_univ
  · rw [stoppedCoresKernel_apply_of_notMem κ U hU a hx]; exact measure_univ

/-- **Markov-chain committor** `q_a(x)` hitting `U a` before any `U b` (`b ≠ a`), built via
`ProbabilityTheory.Kernel.entranceProb` on `stoppedCoresKernel`. -/
def kernelCommittor [MeasurableSpace E] [Countable ι] (κ : Kernel E E) [IsMarkovKernel κ]
    (U : ι → Set E) (hU : ∀ b : ι, MeasurableSet (U b)) (a : ι) (x : E) : ℝ≥0∞ :=
  (stoppedCoresKernel κ U hU a).entranceProb (U a) x

theorem kernelCommittor_def [MeasurableSpace E] [Countable ι] (κ : Kernel E E) [IsMarkovKernel κ]
    (U : ι → Set E) (hU : ∀ b : ι, MeasurableSet (U b)) (a : ι) (x : E) :
    kernelCommittor κ U hU a x = (stoppedCoresKernel κ U hU a).entranceProb (U a) x := by
  rw [kernelCommittor]

/-- **Exterior harmonicity and Kronecker BVP for `kernelCommittor` (Eq. 74)**:
`q_a = δ_{ab}` on pairwise disjoint cores `U b` and `(P q_a)(x) = q_a(x)` outside `⋃ b, U b`. -/
theorem kernelCommittor_bvp [MeasurableSpace E] [Countable ι] (κ : Kernel E E) [IsMarkovKernel κ]
    (U : ι → Set E) (hU : ∀ b : ι, MeasurableSet (U b))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (a : ι) :
    Measurable (kernelCommittor κ U hU a) ∧
    (∀ x, kernelCommittor κ U hU a x ≤ 1) ∧
    (∀ x ∈ U a, kernelCommittor κ U hU a x = 1) ∧
    (∀ b : ι, b ≠ a → ∀ x ∈ U b, kernelCommittor κ U hU a x = 0) ∧
    (∀ x, (∀ b : ι, x ∉ U b) →
      kernelCommittor κ U hU a x = κ.transitionOp (kernelCommittor κ U hU a) x) := by
  classical
  let B : Set E := ⋃ (b : ι) (_ : b ≠ a), U b
  have hB : MeasurableSet B :=
    MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ hU b
  have hq_meas : Measurable (kernelCommittor κ U hU a) :=
    (stoppedCoresKernel κ U hU a).measurable_entranceProb (hU a)
  have hq_le : ∀ x, kernelCommittor κ U hU a x ≤ 1 := fun x ↦
    (stoppedCoresKernel κ U hU a).entranceProb_le_one (U a) x
  have hq_one : ∀ x ∈ U a, kernelCommittor κ U hU a x = 1 := fun x hx ↦
    (stoppedCoresKernel κ U hU a).entranceProb_eq_one_of_mem (hU a) hx
  have hq_zero : ∀ b : ι, b ≠ a → ∀ x ∈ U b, kernelCommittor κ U hU a x = 0 := by
    intro b hba x hx
    let v : E → ℝ≥0∞ := fun y ↦ if y ∈ B then 0 else 1
    have hv_A : ∀ y ∈ U a, 1 ≤ v y := fun y hy ↦ by
      have hyB : y ∉ B := by
        simp only [B, Set.mem_iUnion, not_exists]
        intro c hca hyc
        exact Set.disjoint_left.mp (hdisj hca.symm) hy hyc
      simp [v, hyB]
    have hv_sub : ∀ y ∉ U a, (stoppedCoresKernel κ U hU a).transitionOp v y ≤ v y := by
      intro y _
      by_cases hyB : y ∈ B
      · rw [Kernel.transitionOp_apply, stoppedCoresKernel_apply_of_mem κ U hU a hyB,
          Kernel.id_apply]
        have hv_meas : Measurable v := Measurable.ite hB measurable_const measurable_const
        rw [lintegral_dirac' y hv_meas]
      · have hle1 : v ≤ fun _ ↦ (1 : ℝ≥0∞) := fun z ↦ by dsimp [v]; split_ifs <;> simp
        have htr := ((stoppedCoresKernel κ U hU a).transitionOp_mono hle1 y).trans_eq
          (congrFun ((stoppedCoresKernel κ U hU a).transitionOp_const 1) y)
        simpa [v, hyB] using htr
    have hle0 := (stoppedCoresKernel κ U hU a).entranceProb_le_of_exterior_dirichlet
      (hU a) hv_A hv_sub x
    have hxB : x ∈ B := Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hba, hx⟩⟩
    have hx0 : v x = 0 := by simp [v, hxB]
    exact le_antisymm (hx0 ▸ hle0) bot_le
  have hq_harm : ∀ x, (∀ b : ι, x ∉ U b) →
      kernelCommittor κ U hU a x = κ.transitionOp (kernelCommittor κ U hU a) x := by
    intro x hx
    have hxUa : x ∉ U a := hx a
    have hxB : x ∉ B := by
      simp only [B, Set.mem_iUnion, not_exists]
      intro b _ hxb; exact hx b hxb
    have hstep := (stoppedCoresKernel κ U hU a).entranceProb_eq_transitionOp_of_notMem
      (hU a) hxUa
    rw [kernelCommittor_def, hstep, Kernel.transitionOp_apply, Kernel.transitionOp_apply,
      stoppedCoresKernel_apply_of_notMem κ U hU a hxB]
    rfl
  exact ⟨hq_meas, hq_le, hq_one, hq_zero, hq_harm⟩

/-- **Noise-regularized metastable neighborhood** `W_a^η = {x | q_a(x) > 1 - η}` (Eq. 73). -/
def metastableNeighborhood (q : ι → E → ℝ) (η : ℝ) (a : ι) : Set E :=
  {x | 1 - η < q a x}

theorem metastableNeighborhood_def (q : ι → E → ℝ) (η : ℝ) (a : ι) :
    metastableNeighborhood q η a = {x | 1 - η < q a x} := by
  rw [metastableNeighborhood]

@[simp]
theorem mem_metastableNeighborhood_iff (q : ι → E → ℝ) (η : ℝ) (a : ι) (x : E) :
    x ∈ metastableNeighborhood q η a ↔ 1 - η < q a x := by
  rw [metastableNeighborhood_def, Set.mem_ofPred_eq]

/-- **Metastable partition disjointness (Eq. 73)**: for `η ≤ 1/2` and non-negative committors
summing to at most `1`, the neighborhoods `W_a^η` are pairwise disjoint. -/
theorem pairwiseDisjoint_metastableNeighborhood [Fintype ι] {q : ι → E → ℝ} {η : ℝ}
    (hη : η ≤ 1 / 2) (hq0 : ∀ a x, 0 ≤ q a x) (hq1 : ∀ x, ∑ a : ι, q a x ≤ 1) :
    Pairwise (Function.onFun Disjoint (metastableNeighborhood q η)) := by
  classical
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  rw [mem_metastableNeighborhood_iff] at hxa hxb
  have hsum : q a x + q b x ≤ ∑ c : ι, q c x := by
    have h2 : q a x + q b x = ∑ c ∈ ({a, b} : Finset ι), q c x := by
      rw [Finset.sum_pair hab]
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦ hq0 c x
  linarith [hq1 x]

/-- Pairwise disjointness of `W_a^η` directly for path-space committors `committor P X U`. -/
theorem pairwiseDisjoint_committor_neighborhood [Finite ι] [MeasurableSpace Ω]
    (P : E → Measure Ω) (X : ℝ → Ω → E) (U : ι → Set E)
    [∀ x, IsProbabilityMeasure (P x)]
    (hm : ∀ a : ι, MeasurableSet {ω | coreHittingTime X (U a) ω <
      ⨅ (b : ι) (_ : b ≠ a), coreHittingTime X (U b) ω})
    {η : ℝ} (hη : η ≤ 1 / 2) :
    Pairwise (Function.onFun Disjoint (metastableNeighborhood (committor P X U) η)) :=
  have := Fintype.ofFinite ι
  pairwiseDisjoint_metastableNeighborhood hη (committor_nonneg P X U)
    fun x ↦ sum_committor_le_one P X U x hm

/-- Core inclusion `U_a ⊆ W_a^η` whenever `η > 0` and `q_a = 1` on `U_a` (Eq. 74). -/
theorem core_subset_metastableNeighborhood (q : ι → E → ℝ) {η : ℝ} (hη : 0 < η)
    (U : Set E) (a : ι) (hq : ∀ x ∈ U, q a x = 1) :
    U ⊆ metastableNeighborhood q η a := fun x hx ↦ by
  rw [mem_metastableNeighborhood_iff, hq x hx]; linarith

end CommittorsAndNeighborhoods

section KilledSemigroupAndDoobProcess

variable {E Ω : Type*}

/-- **Killed sub-Markov transition kernel (Eq. 76)**:
`(P_t^D f)(x)` induced by `P x ((X t) ⁻¹' B ∩ {ω | ENNReal.ofReal t < τ ω})`. -/
def killedKernel [MeasurableSpace E] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞) (t : ℝ)
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (_hX : Measurable (X t)) (hτ : Measurable τ) : Kernel E E :=
  let κP : Kernel E Ω := ⟨P, Measure.measurable_of_measurable_coe _ fun _ hs ↦ hP hs⟩
  (κP.restrict ((measurableSet_Ioi : MeasurableSet (Set.Ioi (ENNReal.ofReal t))).preimage hτ)).map
    (X t)

theorem killedKernel_def [MeasurableSpace E] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞) (t : ℝ)
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (_hX : Measurable (X t)) (hτ : Measurable τ) :
    killedKernel P X τ t hP _hX hτ =
      ((⟨P, Measure.measurable_of_measurable_coe _ fun _ hs ↦ hP hs⟩ : Kernel E Ω).restrict
        ((measurableSet_Ioi : MeasurableSet (Set.Ioi (ENNReal.ofReal t))).preimage hτ)).map
        (X t) := by
  rw [killedKernel]

theorem killedKernel_apply [MeasurableSpace E] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞) (t : ℝ)
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX : Measurable (X t)) (hτ : Measurable τ) (x : E) {B : Set E} (hB : MeasurableSet B) :
    killedKernel P X τ t hP hX hτ x B =
      P x ((X t) ⁻¹' B ∩ {ω | ENNReal.ofReal t < τ ω}) := by
  rw [killedKernel_def, Kernel.map_apply' _ hX x hB, Kernel.restrict_apply' _ _ _ (hX hB)]
  rfl

/-- Sub-Markovian bound `P_t^D 1 ≤ 1` (Eq. 77) and finiteness of `killedKernel`. -/
theorem isFiniteKernel_killedKernel [MeasurableSpace E] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞) (t : ℝ) [∀ x, IsProbabilityMeasure (P x)]
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX : Measurable (X t)) (hτ : Measurable τ) :
    IsFiniteKernel (killedKernel P X τ t hP hX hτ) := by
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  rw [killedKernel_apply P X τ t hP hX hτ x MeasurableSet.univ]
  exact (measure_mono (Set.subset_univ _)).trans (by simp)

theorem killedKernel_univ_le_one [MeasurableSpace E] [MeasurableSpace Ω] (P : E → Measure Ω)
    (X : ℝ → Ω → E) (τ : Ω → ℝ≥0∞) (t : ℝ) [∀ x, IsProbabilityMeasure (P x)]
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX : Measurable (X t)) (hτ : Measurable τ) (x : E) :
    killedKernel P X τ t hP hX hτ x Set.univ ≤ 1 := by
  rw [killedKernel_apply P X τ t hP hX hτ x MeasurableSet.univ]
  exact (measure_mono (Set.subset_univ _)).trans (by simp)

/-- Real-valued killed semigroup operator `P_t^D f(x) = ∫ ω in {t < τ}, f(X_t ω) dP_x` (Eq. 76).
-/
def killedOp [MeasurableSpace Ω] (P : E → Measure Ω) (X : ℝ → Ω → E)
    (τ : Ω → ℝ≥0∞) (t : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ ω in {ω | ENNReal.ofReal t < τ ω}, f (X t ω) ∂(P x)

theorem killedOp_def [MeasurableSpace Ω] (P : E → Measure Ω) (X : ℝ → Ω → E)
    (τ : Ω → ℝ≥0∞) (t : ℝ) (f : E → ℝ) (x : E) :
    killedOp P X τ t f x = ∫ ω in {ω | ENNReal.ofReal t < τ ω}, f (X t ω) ∂(P x) := by
  rw [killedOp]

theorem killedOp_one_bounds [MeasurableSpace Ω] (P : E → Measure Ω) (X : ℝ → Ω → E)
    (τ : Ω → ℝ≥0∞) (t : ℝ) {x : E} [IsProbabilityMeasure (P x)] :
    0 ≤ killedOp P X τ t (fun _ ↦ 1) x ∧ killedOp P X τ t (fun _ ↦ 1) x ≤ 1 := by
  rw [killedOp_def, setIntegral_const, smul_eq_mul, mul_one]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **Rescaled killed kernel** `e^{-λ₀^D t} P_t^D` turning the principal Dirichlet eigenfunction
`h` into an exact harmonic function. -/
def rescaledKilledKernel [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 t : ℝ) : Kernel E E :=
  κ.withDensity (fun _ _ ↦ ENNReal.ofReal (Real.exp (-lam0 * t)))

theorem rescaledKilledKernel_def [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 t : ℝ) :
    rescaledKilledKernel κ lam0 t =
      κ.withDensity (fun _ _ ↦ ENNReal.ofReal (Real.exp (-lam0 * t))) := by
  rw [rescaledKilledKernel]

instance instIsSFiniteKernelRescaledKilledKernel [MeasurableSpace E] (κ : Kernel E E)
    [IsSFiniteKernel κ] (lam0 t : ℝ) :
    IsSFiniteKernel (rescaledKilledKernel κ lam0 t) := by
  rw [rescaledKilledKernel_def]
  exact Kernel.IsSFiniteKernel.withDensity κ fun _ _ ↦ ENNReal.ofReal_ne_top

theorem transitionOp_rescaledKilledKernel [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 t : ℝ) {u : E → ℝ≥0∞} (hu : Measurable u) (x : E) :
    (rescaledKilledKernel κ lam0 t).transitionOp u x =
      ENNReal.ofReal (Real.exp (-lam0 * t)) * κ.transitionOp u x := by
  rw [Kernel.transitionOp_apply, Kernel.transitionOp_apply, rescaledKilledKernel_def,
    Kernel.withDensity_apply _ measurable_const,
    lintegral_withDensity_eq_lintegral_mul _ measurable_const hu]
  simp only [Pi.mul_apply]
  exact lintegral_const_mul _ hu

theorem isHarmonic_rescaledKilledKernel [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    {lam0 t : ℝ} {h : E → ℝ≥0∞} (hh : Measurable h)
    (heig : ∀ x, κ.transitionOp h x = ENNReal.ofReal (Real.exp (lam0 * t)) * h x) :
    (rescaledKilledKernel κ lam0 t).IsHarmonic h := by
  rw [Kernel.isHarmonic_iff]
  refine ⟨hh, fun x ↦ ?_⟩
  rw [transitionOp_rescaledKilledKernel κ lam0 t hh x, heig x, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- **Doob `Q`-process Markov kernel** `P_t^Q = e^{-λ₀^D t} h⁻¹ P_t^D (h ·)` built via
`Kernel.doobTransform` on `rescaledKilledKernel` (Eq. 82--83). -/
def doobQKernel [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 : ℝ) (h : E → ℝ≥0∞) (t : ℝ) : Kernel E E :=
  (rescaledKilledKernel κ lam0 t).doobTransform h

theorem doobQKernel_def [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 : ℝ) (h : E → ℝ≥0∞) (t : ℝ) :
    doobQKernel κ lam0 h t = (rescaledKilledKernel κ lam0 t).doobTransform h := by
  rw [doobQKernel]

/-- `doobQKernel` is automatically a conservative Markov kernel (`P_t^Q 1 = 1`, Eq. 82--83). -/
instance instIsMarkovKernelDoobQKernel [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 : ℝ) (h : E → ℝ≥0∞) (t : ℝ) : IsMarkovKernel (doobQKernel κ lam0 h t) := by
  rw [doobQKernel_def]; infer_instance

theorem doobQKernel_univ [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 : ℝ) (h : E → ℝ≥0∞) (t : ℝ) (x : E) :
    doobQKernel κ lam0 h t x Set.univ = 1 :=
  measure_univ

theorem doobQKernel_apply [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    {lam0 t : ℝ} {h : E → ℝ≥0∞} (hh : Measurable h) (hpos : ∀ x, 0 < h x) (hfin : ∀ x, h x < ∞)
    (heig : ∀ x, κ.transitionOp h x = ENNReal.ofReal (Real.exp (lam0 * t)) * h x)
    (x : E) {B : Set E} (hB : MeasurableSet B) :
    doobQKernel κ lam0 h t x B =
      ENNReal.ofReal (Real.exp (-lam0 * t)) * (h x)⁻¹ * ∫⁻ y in B, h y ∂(κ x) := by
  have hhar := isHarmonic_rescaledKilledKernel κ hh heig
  have hx : 0 < h x ∧ h x < ∞ ∧ (rescaledKilledKernel κ lam0 t).transitionOp h x = h x :=
    ⟨hpos x, hfin x, (Kernel.isHarmonic_iff.mp hhar).2 x⟩
  rw [doobQKernel_def, Kernel.doobTransform_apply_of_mem _ hh hx hB, rescaledKilledKernel_def,
    Kernel.withDensity_apply _ measurable_const,
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_const hh hB]
  simp only [Pi.mul_apply]
  rw [← lintegral_indicator hB, ← lintegral_indicator hB,
    show (fun a ↦ Set.indicator B (fun y ↦ ENNReal.ofReal (Real.exp (-lam0 * t)) * h y) a) =
      fun a ↦ ENNReal.ofReal (Real.exp (-lam0 * t)) * Set.indicator B h a by
        ext a; by_cases ha : a ∈ B <;> simp [ha],
    lintegral_const_mul _ (hh.indicator hB), mul_left_comm, ← mul_assoc]

theorem transitionOp_doobQKernel [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    {lam0 t : ℝ} {h : E → ℝ≥0∞} (hh : Measurable h) (hpos : ∀ x, 0 < h x) (hfin : ∀ x, h x < ∞)
    (heig : ∀ x, κ.transitionOp h x = ENNReal.ofReal (Real.exp (lam0 * t)) * h x)
    {u : E → ℝ≥0∞} (hu : Measurable u) (x : E) :
    (doobQKernel κ lam0 h t).transitionOp u x =
      ENNReal.ofReal (Real.exp (-lam0 * t)) * (h x)⁻¹ *
        κ.transitionOp (fun y ↦ h y * u y) x := by
  have hhar := isHarmonic_rescaledKilledKernel κ hh heig
  have hhu : Measurable fun y ↦ h y * u y := hh.mul hu
  rw [doobQKernel_def, Kernel.transitionOp_doobTransform _ hhar hpos hfin hu x,
    transitionOp_rescaledKilledKernel _ _ _ hhu x, mul_left_comm, ← mul_assoc]

/-- **QSD exponential survival decay (Eq. 79)**: if `ν P_t^D = e^{λ₀^D t} ν` and `ν(1) = 1`,
then `∫ P_t^D 1 dν = e^{λ₀^D t}`. -/
theorem qsd_survival_exp_decay [MeasurableSpace E] (κ : Kernel E E) (ν : Measure E)
    [IsProbabilityMeasure ν] (lam0 t : ℝ)
    (hqsd : ∀ s : Set E, MeasurableSet s →
      ∫⁻ x, κ x s ∂ν = ENNReal.ofReal (Real.exp (lam0 * t)) * ν s) :
    ∫⁻ x, κ x Set.univ ∂ν = ENNReal.ofReal (Real.exp (lam0 * t)) := by
  simpa using hqsd Set.univ MeasurableSet.univ

/-- **QSD conditional invariance (Eq. 80)**: `(ν P_t^D)(E) / (ν P_t^D)(Ω) = ν(E)`. -/
theorem qsd_conditional_invariance [MeasurableSpace E] (κ : Kernel E E) (ν : Measure E)
    [IsProbabilityMeasure ν] (lam0 t : ℝ)
    (hqsd : ∀ s : Set E, MeasurableSet s →
      ∫⁻ x, κ x s ∂ν = ENNReal.ofReal (Real.exp (lam0 * t)) * ν s)
    {s : Set E} (hs : MeasurableSet s) :
    (∫⁻ x, κ x s ∂ν) / (∫⁻ x, κ x Set.univ ∂ν) = ν s := by
  have hpos : ENNReal.ofReal (Real.exp (lam0 * t)) ≠ 0 :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _) |>.ne'
  have htop : ENNReal.ofReal (Real.exp (lam0 * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hqsd s hs, qsd_survival_exp_decay κ ν lam0 t hqsd, mul_comm,
    ENNReal.mul_div_cancel_right hpos htop]

/-- **Conditioning limit defining the Doob `Q`-process (Eq. 81)**:
when `e^{-λ₀^D r} P_r^D 1(y) → c h(y)` boundedly in `L¹(P_t^D(x, ·))`, the conditioned probability
`P_x(X_t ∈ s, t < τ | T < τ) = (∫_s P_{T-t}^D 1 dP_t^D(x)) / (∫ P_{T-t}^D 1 dP_t^D(x))`
converges as `T → ∞` to `(doobQKernel P^D lam0 h t x s).toReal`. -/
theorem tendsto_conditioning_doobQKernel [MeasurableSpace E] (κ : ℝ → Kernel E E)
    [∀ r, IsFiniteKernel (κ r)] {lam0 t c : ℝ} {h : E → ℝ≥0∞}
    (hh : Measurable h) (hpos : ∀ y, 0 < h y) (hfin : ∀ y, h y < ∞)
    (heig : ∀ y, (κ t).transitionOp h y = ENNReal.ofReal (Real.exp (lam0 * t)) * h y)
    (hc : 0 < c)
    (hlim : ∀ y, Tendsto (fun r : ℝ ↦ Real.exp (-lam0 * r) * (κ r y Set.univ).toReal)
      atTop (𝓝 (c * (h y).toReal)))
    (hdom : ∃ R₀ M : ℝ, ∀ r : ℝ, R₀ ≤ r → ∀ y,
      |Real.exp (-lam0 * r) * (κ r y Set.univ).toReal| ≤ M * (h y).toReal)
    (x : E) {s : Set E} (hs : MeasurableSet s) :
    Tendsto (fun T : ℝ ↦
      (∫⁻ y in s, κ (T - t) y Set.univ ∂(κ t x)).toReal /
        (∫⁻ y, κ (T - t) y Set.univ ∂(κ t x)).toReal)
      atTop (𝓝 (doobQKernel (κ t) lam0 h t x s).toReal) := by
  let μx := (κ t) x
  have hhint_top : ∫⁻ y, h y ∂μx ≠ ⊤ := by
    have htr : ∫⁻ y, h y ∂μx = (κ t).transitionOp h x := (Kernel.transitionOp_apply (κ t) h x).symm
    rw [htr, heig x]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x).ne
  have hhint : Integrable (fun y ↦ (h y).toReal) μx :=
    integrable_toReal_of_lintegral_ne_top hh.aemeasurable hhint_top
  have hden_pos : 0 < c * Real.exp (lam0 * t) * (h x).toReal := by
    refine mul_pos (mul_pos hc (Real.exp_pos _)) ?_
    exact ENNReal.toReal_pos (hpos x).ne' (hfin x).ne
  have hdom_shift : ∃ R₀ M : ℝ, ∀ᶠ T : ℝ in atTop, ∀ y,
      ‖Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal‖ ≤ M * (h y).toReal := by
    obtain ⟨R₀, M, hM⟩ := hdom
    refine ⟨R₀, M, eventually_atTop.mpr ⟨R₀ + t, fun T hT y ↦ ?_⟩⟩
    rw [Real.norm_eq_abs]; exact hM (T - t) (by linarith) y
  obtain ⟨R₀, M, hbound_ev⟩ := hdom_shift
  have h_meas : ∀ T : ℝ, AEStronglyMeasurable
      (fun y ↦ Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal) μx := fun T ↦
    ((Kernel.measurable_coe (κ (T - t)) MeasurableSet.univ).ennreal_toReal.const_mul
      (Real.exp (-lam0 * (T - t)))).aestronglyMeasurable
  have h_ae_lim : ∀ᵐ y ∂μx, Tendsto
      (fun T : ℝ ↦ Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal)
      atTop (𝓝 (c * (h y).toReal)) := ae_of_all _ fun y ↦ (hlim y).comp (by
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [eventually_ge_atTop (b + t)] with T hT; linarith)
  have h_tend_num : Tendsto (fun T : ℝ ↦
      ∫ y in s, Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal ∂μx)
      atTop (𝓝 (∫ y in s, c * (h y).toReal ∂μx)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * (h y).toReal)
      (Eventually.of_forall fun T ↦ (h_meas T).restrict)
      (hbound_ev.mono fun T hT ↦ ae_of_all _ fun y ↦ hT y)
      (hhint.const_mul M).restrict (ae_restrict_of_ae h_ae_lim)
  have h_tend_den : Tendsto (fun T : ℝ ↦
      ∫ y, Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal ∂μx)
      atTop (𝓝 (∫ y, c * (h y).toReal ∂μx)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * (h y).toReal)
      (Eventually.of_forall h_meas)
      (hbound_ev.mono fun T hT ↦ ae_of_all _ fun y ↦ hT y)
      (hhint.const_mul M) h_ae_lim
  have h_lim_den_eq : (∫ y, c * (h y).toReal ∂μx) = c * Real.exp (lam0 * t) * (h x).toReal := by
    rw [integral_const_mul, integral_toReal hh.aemeasurable (ae_of_all _ hfin)]
    have htr : ∫⁻ y, h y ∂μx = (κ t).transitionOp h x := (Kernel.transitionOp_apply (κ t) h x).symm
    rw [htr, heig x, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]; ring
  have h_lim_num_eq : (∫ y in s, c * (h y).toReal ∂μx) =
      c * (∫⁻ y in s, h y ∂μx).toReal := by
    rw [integral_const_mul, integral_toReal hh.aemeasurable.restrict (ae_of_all _ hfin)]
  have h_ratio_lim :
      (∫ y in s, c * (h y).toReal ∂μx) / (∫ y, c * (h y).toReal ∂μx) =
        (doobQKernel (κ t) lam0 h t x s).toReal := by
    rw [h_lim_num_eq, h_lim_den_eq, doobQKernel_apply (κ t) hh hpos hfin heig x hs,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_inv, neg_mul, Real.exp_neg]
    have hc0 : c ≠ 0 := hc.ne'
    have hexp0 : Real.exp (lam0 * t) ≠ 0 := (Real.exp_pos _).ne'
    have hhx0 : (h x).toReal ≠ 0 := (ENNReal.toReal_pos (hpos x).ne' (hfin x).ne).ne'
    dsimp only [μx]
    field_simp [hc0, hexp0, hhx0]
  have h_eq_ev : (fun T : ℝ ↦
      (∫ y in s, Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal ∂μx) /
        (∫ y, Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal ∂μx)) =
      fun T : ℝ ↦
        (∫⁻ y in s, κ (T - t) y Set.univ ∂μx).toReal /
          (∫⁻ y, κ (T - t) y Set.univ ∂μx).toReal := by
    ext T
    have hlt_top : ∀ y, κ (T - t) y Set.univ < ∞ := fun y ↦ measure_lt_top _ _
    have h_num : ∫ y in s, Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal ∂μx =
        Real.exp (-lam0 * (T - t)) * (∫⁻ y in s, κ (T - t) y Set.univ ∂μx).toReal := by
      rw [integral_const_mul, integral_toReal
        ((Kernel.measurable_coe (κ (T - t)) MeasurableSet.univ).aemeasurable.restrict)
        (ae_of_all _ hlt_top)]
    have h_den : ∫ y, Real.exp (-lam0 * (T - t)) * (κ (T - t) y Set.univ).toReal ∂μx =
        Real.exp (-lam0 * (T - t)) * (∫⁻ y, κ (T - t) y Set.univ ∂μx).toReal := by
      rw [integral_const_mul, integral_toReal
        (Kernel.measurable_coe (κ (T - t)) MeasurableSet.univ).aemeasurable
        (ae_of_all _ hlt_top)]
    rw [h_num, h_den, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [← h_eq_ev, ← h_ratio_lim]
  exact h_tend_num.div h_tend_den (h_lim_den_eq.symm ▸ hden_pos.ne')

/-- **Invariant probability measure for the Doob `Q`-process** `dμ^Q = (h dν) / ν(h)` (Eq. 86). -/
def doobInvariantMeasure [MeasurableSpace E] (ν : Measure E) (h : E → ℝ≥0∞) : Measure E :=
  (∫⁻ x, h x ∂ν)⁻¹ • ν.withDensity h

theorem doobInvariantMeasure_def [MeasurableSpace E] (ν : Measure E) (h : E → ℝ≥0∞) :
    doobInvariantMeasure ν h = (∫⁻ x, h x ∂ν)⁻¹ • ν.withDensity h := by
  rw [doobInvariantMeasure]

theorem isProbabilityMeasure_doobInvariantMeasure [MeasurableSpace E] (ν : Measure E)
    {h : E → ℝ≥0∞} (hpos : 0 < ∫⁻ x, h x ∂ν) (hfin : ∫⁻ x, h x ∂ν < ∞) :
    IsProbabilityMeasure (doobInvariantMeasure ν h) := by
  refine ⟨?_⟩
  rw [doobInvariantMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne

/-- **Invariance of `μ^Q` under `P_t^Q` (Eq. 86)**: `∫ P_t^Q u dμ^Q = ∫ u dμ^Q`. -/
theorem lintegral_transitionOp_doobQKernel_eq [MeasurableSpace E] (κ : Kernel E E)
    [IsSFiniteKernel κ] (ν : Measure E) {lam0 t : ℝ} {h : E → ℝ≥0∞}
    (hh : Measurable h) (hpos : ∀ x, 0 < h x) (hfin : ∀ x, h x < ∞)
    (heig : ∀ x, κ.transitionOp h x = ENNReal.ofReal (Real.exp (lam0 * t)) * h x)
    (hqsd : ∀ s : Set E, MeasurableSet s →
      ∫⁻ x, κ x s ∂ν = ENNReal.ofReal (Real.exp (lam0 * t)) * ν s)
    {u : E → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, (doobQKernel κ lam0 h t).transitionOp u x ∂(doobInvariantMeasure ν h) =
      ∫⁻ x, u x ∂(doobInvariantMeasure ν h) := by
  have hbind : ν.bind κ = ENNReal.ofReal (Real.exp (lam0 * t)) • ν := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable κ), smul_apply, smul_eq_mul, hqsd s hs]
  have hqsd_fn : ∀ f : E → ℝ≥0∞, Measurable f →
      ∫⁻ x, κ.transitionOp f x ∂ν = ENNReal.ofReal (Real.exp (lam0 * t)) * ∫⁻ x, f x ∂ν :=
    fun f hf ↦ by
      simp_rw [Kernel.transitionOp_apply]
      rw [← Measure.lintegral_bind (Kernel.aemeasurable κ) hf.aemeasurable, hbind,
        lintegral_smul_measure, smul_eq_mul]
  rw [doobInvariantMeasure_def, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hh (Kernel.measurable_transitionOp _ hu),
    lintegral_withDensity_eq_lintegral_mul _ hh hu]
  congr 1
  have hlhs : (fun x ↦ (h * (doobQKernel κ lam0 h t).transitionOp u) x) =
      fun x ↦ ENNReal.ofReal (Real.exp (-lam0 * t)) * κ.transitionOp (fun y ↦ h y * u y) x := by
    ext x
    rw [Pi.mul_apply, transitionOp_doobQKernel κ hh hpos hfin heig hu x, ← mul_assoc,
      mul_left_comm (h x), ENNReal.mul_inv_cancel (hpos x).ne' (hfin x).ne, mul_one]
  have hhu : Measurable fun y ↦ h y * u y := hh.mul hu
  rw [hlhs, lintegral_const_mul _ (Kernel.measurable_transitionOp κ hhu),
    hqsd_fn _ hhu, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp [Pi.mul_apply]

end KilledSemigroupAndDoobProcess

section GeneratorsAndSpectralShift

/-- **Abstract Doob-transformed generator (Eq. 84)**:
`K^Q f(x) = h(x)⁻¹ K^D (h f)(x) - λ₀^D f(x)`. -/
def doobGeneratorOp {E : Type*} (K_D : (E → ℝ) → (E → ℝ)) (lam0 : ℝ)
    (h f : E → ℝ) (x : E) : ℝ :=
  (h x)⁻¹ * K_D (fun y ↦ h y * f y) x - lam0 * f x

theorem doobGeneratorOp_def {E : Type*} (K_D : (E → ℝ) → (E → ℝ)) (lam0 : ℝ)
    (h f : E → ℝ) (x : E) :
    doobGeneratorOp K_D lam0 h f x = (h x)⁻¹ * K_D (fun y ↦ h y * f y) x - lam0 * f x := by
  rw [doobGeneratorOp]

/-- Equivalent form `K^Q f = h⁻¹ (K^D(h f) - (K^D h) f)` (Eq. 84--85 bridge). -/
theorem doobGeneratorOp_eq_diff {E : Type*} (K_D : (E → ℝ) → (E → ℝ)) {lam0 : ℝ}
    {h : E → ℝ} (f : E → ℝ) {x : E} (hx : h x ≠ 0) (heig : K_D h x = lam0 * h x) :
    doobGeneratorOp K_D lam0 h f x = (h x)⁻¹ * (K_D (fun y ↦ h y * f y) x - K_D h x * f x) := by
  rw [doobGeneratorOp_def, heig]; field_simp [hx]

/-- **Spectral shift under Doob transform (Eq. 87--88)**:
an eigenpair `(φ, λ_j^D)` of `K^D` maps to `(φ / h, λ_j^D - λ_0^D)` of `K^Q`. -/
theorem doobGeneratorOp_eigenfunction_shift {E : Type*} (K_D : (E → ℝ) → (E → ℝ))
    {lam0 lamj : ℝ} {h φ : E → ℝ} (hpos : ∀ y, h y ≠ 0)
    (heig : ∀ y, K_D φ y = lamj * φ y) (x : E) :
    doobGeneratorOp K_D lam0 h (fun y ↦ φ y / h y) x = (lamj - lam0) * (φ x / h x) := by
  have hmul : (fun y ↦ h y * (φ y / h y)) = φ := funext fun y ↦ mul_div_cancel₀ _ (hpos y)
  rw [doobGeneratorOp_def, hmul, heig x]
  ring

theorem doobGeneratorOp_one {E : Type*} (K_D : (E → ℝ) → (E → ℝ)) {lam0 : ℝ}
    {h : E → ℝ} {x : E} (hx : h x ≠ 0) (heig : K_D h x = lam0 * h x) :
    doobGeneratorOp K_D lam0 h (fun _ ↦ 1) x = 0 := by
  rw [doobGeneratorOp_eq_diff K_D (fun _ ↦ 1) hx heig]; simp

variable {E : Type*}

/-- Real Bochner expectation under the Doob `Q`-process kernel `doobQKernel κ lam0 h t`. -/
def doobQOp [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 : ℝ) (h : E → ℝ≥0∞) (t : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(doobQKernel κ lam0 h t x)

theorem doobQOp_def [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    (lam0 : ℝ) (h : E → ℝ≥0∞) (t : ℝ) (f : E → ℝ) (x : E) :
    doobQOp κ lam0 h t f x = ∫ y, f y ∂(doobQKernel κ lam0 h t x) := by
  rw [doobQOp]

/-- **Kernel-to-operator identity (Eq. 82)**:
`(P_t^Q f)(x) = e^{-λ₀ t} h(x)⁻¹ ∫ h(y) f(y) dP_t^D(x, y)`. -/
theorem doobQOp_eq [MeasurableSpace E] (κ : Kernel E E) [IsSFiniteKernel κ]
    {lam0 t : ℝ} {h : E → ℝ≥0∞} (hh : Measurable h) (hpos : ∀ x, 0 < h x) (hfin : ∀ x, h x < ∞)
    (heig : ∀ x, κ.transitionOp h x = ENNReal.ofReal (Real.exp (lam0 * t)) * h x)
    (f : E → ℝ) (x : E) :
    doobQOp κ lam0 h t f x =
      Real.exp (-lam0 * t) * (h x).toReal⁻¹ * ∫ y, (h y).toReal * f y ∂(κ x) := by
  let g : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-lam0 * t)) * (h x)⁻¹ * h y
  have hg_meas : Measurable g := (measurable_const.mul hh)
  have hg_lt : ∀ᵐ y ∂(κ x), g y < ∞ := ae_of_all _ fun y ↦
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (hpos x))) (hfin y)
  have hmeas_eq : doobQKernel κ lam0 h t x = (κ x).withDensity g := by
    ext B hB
    rw [doobQKernel_apply κ hh hpos hfin heig x hB, withDensity_apply g hB,
      ← lintegral_indicator hB, ← lintegral_indicator hB,
      show (fun y ↦ Set.indicator B g y) =
        fun y ↦ ENNReal.ofReal (Real.exp (-lam0 * t)) * (h x)⁻¹ * Set.indicator B h y by
          ext y; by_cases hy : y ∈ B <;> simp [g, hy],
      lintegral_const_mul _ (hh.indicator hB)]
  rw [doobQOp_def, hmeas_eq, integral_withDensity_eq_integral_toReal_smul hg_meas hg_lt]
  have htoReal : ∀ y, (g y).toReal • f y =
      (Real.exp (-lam0 * t) * (h x).toReal⁻¹) * ((h y).toReal * f y) := fun y ↦ by
    simp only [g, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_inv]
    ring
  simp_rw [htoReal]
  exact integral_const_mul _ _

/-- **Doob `Q`-semigroup generator identity (Eq. 82 -> Eq. 84)**:
differentiating `t ↦ P_t^Q f(x)` at `t = 0^+` yields `(K^Q f)(x) = h(x)⁻¹ K^D(h f)(x) - λ₀ f(x)`.
-/
theorem hasDerivWithinAt_doobQOp_zero [MeasurableSpace E] (κ : ℝ → Kernel E E)
    [∀ t, IsSFiniteKernel (κ t)] (K_D : (E → ℝ) → (E → ℝ)) {lam0 : ℝ} {h : E → ℝ≥0∞}
    (hh : Measurable h) (hpos : ∀ x, 0 < h x) (hfin : ∀ x, h x < ∞)
    (heig : ∀ t ≥ 0, ∀ x, (κ t).transitionOp h x = ENNReal.ofReal (Real.exp (lam0 * t)) * h x)
    {f : E → ℝ} {x : E}
    (h0 : ∫ y, (h y).toReal * f y ∂(κ 0 x) = (h x).toReal * f x)
    (hderiv : HasDerivWithinAt (fun t ↦ ∫ y, (h y).toReal * f y ∂(κ t x))
      (K_D (fun y ↦ (h y).toReal * f y) x) (Set.Ici 0) 0) :
    HasDerivWithinAt (fun t ↦ doobQOp (κ t) lam0 h t f x)
      (doobGeneratorOp K_D lam0 (fun y ↦ (h y).toReal) f x) (Set.Ici 0) 0 := by
  have hx_ne : (h x).toReal ≠ 0 := (ENNReal.toReal_pos (hpos x).ne' (hfin x).ne).ne'
  have hexp : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-lam0 * t)) (-lam0) (Set.Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ -lam0 * t) (-lam0) (Set.Ici 0) 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_mul (-lam0)
    simpa using hlin.exp
  have hscaled : HasDerivWithinAt
      (fun t : ℝ ↦ (h x).toReal⁻¹ * ∫ y, (h y).toReal * f y ∂(κ t x))
      ((h x).toReal⁻¹ * K_D (fun y ↦ (h y).toReal * f y) x) (Set.Ici 0) 0 :=
    hderiv.const_mul (h x).toReal⁻¹
  have hprod := hexp.mul hscaled
  have hderiv_eq : (-lam0) * ((h x).toReal⁻¹ * ∫ y, (h y).toReal * f y ∂(κ 0 x)) +
      Real.exp (-lam0 * 0) * ((h x).toReal⁻¹ * K_D (fun y ↦ (h y).toReal * f y) x) =
      doobGeneratorOp K_D lam0 (fun y ↦ (h y).toReal) f x := by
    rw [h0, mul_zero, Real.exp_zero, one_mul, doobGeneratorOp_def]
    field_simp [hx_ne]; ring
  refine (hprod.congr_of_mem (fun t ht ↦ ?_) Set.self_mem_Ici).congr_deriv hderiv_eq
  rw [doobQOp_eq (κ t) hh hpos hfin (heig t ht) f x]
  dsimp only [Pi.mul_apply]; rw [mul_assoc]

theorem derivWithin_doobQOp_zero [MeasurableSpace E] (κ : ℝ → Kernel E E)
    [∀ t, IsSFiniteKernel (κ t)] (K_D : (E → ℝ) → (E → ℝ)) {lam0 : ℝ} {h : E → ℝ≥0∞}
    (hh : Measurable h) (hpos : ∀ x, 0 < h x) (hfin : ∀ x, h x < ∞)
    (heig : ∀ t ≥ 0, ∀ x, (κ t).transitionOp h x = ENNReal.ofReal (Real.exp (lam0 * t)) * h x)
    {f : E → ℝ} {x : E}
    (h0 : ∫ y, (h y).toReal * f y ∂(κ 0 x) = (h x).toReal * f x)
    (hderiv : HasDerivWithinAt (fun t ↦ ∫ y, (h y).toReal * f y ∂(κ t x))
      (K_D (fun y ↦ (h y).toReal * f y) x) (Set.Ici 0) 0) :
    derivWithin (fun t ↦ doobQOp (κ t) lam0 h t f x) (Set.Ici 0) 0 =
      doobGeneratorOp K_D lam0 (fun y ↦ (h y).toReal) f x :=
  (hasDerivWithinAt_doobQOp_zero κ K_D hh hpos hfin heig h0 hderiv).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-- **Spectral-gap shift relation (Eq. 88)**: local conditioned gap `-Re(λ₁^D - λ₀^D)`. -/
theorem spectralGap_shift (lam0 lam1 : ℂ) : -(lam1 - lam0).re = -lam1.re + lam0.re := by
  simp [sub_eq_add_neg]; ring

/-- **Local conditioned spectral gap (Eq. 88)**: `Δ_loc = -Re(λ₁^D - λ₀^D)`. -/
def localConditionedGap (lam0 lam1 : ℂ) : ℝ := -(lam1 - lam0).re

theorem localConditionedGap_def (lam0 lam1 : ℂ) :
    localConditionedGap lam0 lam1 = -(lam1 - lam0).re := by
  rw [localConditionedGap]

theorem localConditionedGap_eq (lam0 lam1 : ℂ) :
    localConditionedGap lam0 lam1 = -lam1.re + lam0.re :=
  (localConditionedGap_def lam0 lam1).trans (spectralGap_shift lam0 lam1)

variable {d : ℕ}

/-- **Euclidean multivariate diffusion generator**:
`(K f)(x) = ⟪b(x), ∇f(x)⟫ + (1/2) ∑_{i,j} A_{ij}(x) ∂_i ∂_j f(x)`. -/
def eucDiffusionGenerator (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b x, eucGrad f x⟫_ℝ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A x i j * eucHessian i j f x

theorem eucDiffusionGenerator_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator b A f x =
      ⟪b x, eucGrad f x⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A x i j * eucHessian i j f x := by
  rw [eucDiffusionGenerator]

private lemma coordPartial_comp_symm_eq_eucPartial (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    coordPartial i (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm)
      (EuclideanSpace.equiv (Fin d) ℝ x) = eucPartial i f x := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hfx : DifferentiableAt ℝ f (e.symm (e x)) := by simpa [e.symm_apply_apply] using hf
  have hcomp_diff : DifferentiableAt ℝ (f ∘ e.symm) (e x) :=
    hfx.comp (e x) e.symm.differentiableAt
  have hs : e.symm (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
    ext j; simp [e, EuclideanSpace.equiv]
  have he_symm : fderiv ℝ (⇑e.symm) (e x) = e.symm.toContinuousLinearMap := by
    change fderiv ℝ (⇑e.symm.toContinuousLinearMap) (e x) = _
    exact e.symm.toContinuousLinearMap.hasFDerivAt.fderiv
  have hf_e : fderiv ℝ (f ∘ e.symm) (e x) =
      (fderiv ℝ f (e.symm (e x))).comp e.symm.toContinuousLinearMap := by
    rw [fderiv_comp (e x) hfx e.symm.differentiableAt, he_symm]
  rw [coordPartial_apply, eucPartial_apply, hcomp_diff.lineDeriv_eq_fderiv,
    hf_e, ContinuousLinearMap.comp_apply, e.symm_apply_apply x,
    ContinuousLinearEquiv.coe_coe, hs]

/-- Bridge between `eucDiffusionGenerator` and `ProbabilityTheory.multivariateDiffusionGenerator`
via `EuclideanSpace.equiv (Fin d) ℝ`. -/
theorem eucDiffusionGenerator_eq_multivariateDiffusionGenerator
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiffusionGenerator b A f x =
      multivariateDiffusionGenerator
        (fun y ↦ EuclideanSpace.equiv (Fin d) ℝ (b ((EuclideanSpace.equiv (Fin d) ℝ).symm y)))
        (fun y ↦ A ((EuclideanSpace.equiv (Fin d) ℝ).symm y))
        (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm)
        (EuclideanSpace.equiv (Fin d) ℝ x) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  rw [eucDiffusionGenerator_def, multivariateDiffusionGenerator_apply, real_inner_comm,
    inner_eucGrad_eq_sum]
  dsimp only
  rw [e.symm_apply_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_comp_symm_eq_eucPartial i (hf1 x), mul_comm]; rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [eucHessian_apply]
    have hfun : coordPartial j (f ∘ e.symm) = (eucPartial j f) ∘ e.symm := funext fun y ↦ by
      have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
      conv_lhs => rw [hy]
      exact coordPartial_comp_symm_eq_eucPartial j (hf1 (e.symm y))
    have hdj : DifferentiableAt ℝ (eucPartial j f) x :=
      (contDiff_one_eucPartial hf j).differentiable one_ne_zero x
    rw [hfun, coordPartial_comp_symm_eq_eucPartial i hdj]

private lemma continuous_stoppedProcess_nnreal {Ω E : Type*} [TopologicalSpace E]
    {u : ℝ≥0 → Ω → E} (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hcont : Continuous (fun t ↦ u t ω)) :
    Continuous (fun t ↦ stoppedProcess u τ t ω) := by
  cases hτ : τ ω with
  | top => exact hcont.congr fun t ↦ (stoppedProcess_eq_of_le (hτ ▸ le_top)).symm
  | coe c =>
    refine (hcont.comp (continuous_id.min (continuous_const (y := c)))).congr fun t ↦ ?_
    rcases le_total t c with htc | hct
    · simp [min_eq_left htc, stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr htc)]
    · rw [Function.comp_apply, id_eq, min_eq_right hct,
        stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hct), hτ]; rfl

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun y ↦ ∑ b ∈ s, f b y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_eucDiffusionGenerator
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hb : Continuous b) (hA : Continuous A)
    (hf : ContDiff ℝ 2 f) :
    Continuous (eucDiffusionGenerator b A f) := by
  have h1 : Continuous (fun y ↦ ⟪b y, eucGrad f y⟫_ℝ) :=
    hb.inner (continuous_eucGrad (hf.of_le one_le_two))
  have h2 : Continuous (fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      A y i j * eucHessian i j f y) := by
    refine continuous_const.mul (continuous_sum_finset fun i _ ↦ continuous_sum_finset fun j _ ↦ ?_)
    have hAij : Continuous (fun y ↦ A y i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hA)
    exact hAij.mul (continuous_eucHessian hf i j)
  have heq : eucDiffusionGenerator b A f =
      fun y ↦ ⟪b y, eucGrad f y⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A y i j * eucHessian i j f y := by
    ext y; rw [eucDiffusionGenerator_def]
  rw [heq]; exact h1.add h2

/-- **Euclidean diffusion committor BVP (Eq. 74)**:
for a continuous `C²`-exterior committor `q_a = committor P (fun t ↦ X t.toNNReal) U a`
solving the `C²_c(ℝ^d)` Stroock--Varadhan martingale problem for `eucDiffusionGenerator b A` and
whose core-stopped process `stoppedProcess (q_a ∘ X) (hittingAfter X (⋃ c, U c) 0)` is an
`(ℱ, P x)`-martingale outside the closed cores `U c`, `q_a = δ_{ac}` on `U c` and
`eucDiffusionGenerator b A q_a x = 0` outside `⋃ c, U c`. -/
theorem eucDiffusionGenerator_committor_bvp {ι : Type*} [DecidableEq ι] [Finite ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (U : ι → Set (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (a : ι)
    (hX_adap : Adapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hb : Continuous b) (hA : Continuous A)
    (hU_closed : ∀ c : ι, IsClosed (U c))
    (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hinit : ∀ x, ∀ᵐ ω ∂(P x), X 0 ω = x)
    (hq_cont : Continuous (committor P (fun t ω ↦ X t.toNNReal ω) U a))
    (hq_smooth : ContDiffOn ℝ 2 (committor P (fun t ω ↦ X t.toNNReal ω) U a) (⋃ c : ι, U c)ᶜ)
    (hq_mart : ∀ x, (∀ c : ι, x ∉ U c) →
      Martingale (stoppedProcess
        (fun t ω ↦ committor P (fun s ω' ↦ X s.toNNReal ω') U a (X t ω))
        (hittingAfter X (⋃ c : ι, U c) 0)) ℱ (P x))
    (hmp : ∀ x, (∀ c : ι, x ∉ U c) →
      IsMartingaleProblemSolution (eucDiffusionGenerator b A)
        {f : EuclideanSpace ℝ (Fin d) → ℝ | ContDiff ℝ 2 f ∧ HasCompactSupport f}
        ℱ X (P x)) :
    (∀ c : ι, ∀ x ∈ U c, committor P (fun t ω ↦ X t.toNNReal ω) U a x = if a = c then 1 else 0) ∧
    (∀ x, (∀ c : ι, x ∉ U c) →
      eucDiffusionGenerator b A (committor P (fun t ω ↦ X t.toNNReal ω) U a) x = 0) := by
  let Xr : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ X t.toNNReal ω
  let q : EuclideanSpace ℝ (Fin d) → ℝ := committor P Xr U a
  refine ⟨fun c x hx ↦ committor_kronecker_on_cores P Xr U hx (by simpa [Xr] using hinit x) ?_,
    fun x hx ↦ ?_⟩
  · intro hca c' hc'
    filter_upwards [hinit x] with ω h0
    have hx' : Xr 0 ω ∈ (U c')ᶜ := by
      simpa [Xr, h0] using Set.disjoint_left.mp (hU_disj (fun h ↦ hc' (hca ▸ h.symm))) hx
    have hcont0 : ContinuousAt (fun t : ℝ ↦ Xr t ω) 0 :=
      ((hX_cont ω).comp continuous_real_toNNReal).continuousAt
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp
      (hcont0.preimage_mem_nhds ((hU_closed c').isOpen_compl.mem_nhds hx'))
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ0) (le_iInf₂ fun t ht ↦ le_iInf fun htU ↦ ?_)
    rw [ENNReal.ofReal_le_ofReal_iff ht]
    by_contra hlt
    exact hδ (by simpa [Real.dist_eq, abs_of_nonneg ht] using not_le.mp hlt) htU
  have hUnion_closed : IsClosed (⋃ c : ι, U c) := isClosed_iUnion_of_finite hU_closed
  have hV_open : IsOpen (⋃ c : ι, U c)ᶜ := hUnion_closed.isOpen_compl
  have hxV : x ∈ (⋃ c : ι, U c)ᶜ := by simpa [Set.mem_iUnion] using hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x hxV
  let φ : ContDiffBump x := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ y * q y
  have hψ_zero : ∀ z ∉ Metric.closedBall x (3 * r / 4), ψ =ᶠ[𝓝 z] 0 := fun z hz ↦ by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    simp [ψ, φ.zero_of_le_dist (not_le.mp hw).le]
  have hψ_cd : ContDiff ℝ 2 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball x r
    · exact (φ.contDiff.contDiffAt).mul (hq_smooth.contDiffAt (hV_open.mem_nhds (hr_sub hy)))
    · have hy_c : y ∉ Metric.closedBall x (3 * r / 4) := by
        rw [Metric.mem_ball, not_lt] at hy
        rw [Metric.mem_closedBall, not_le]; linarith
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hψ_zero y hy_c)
  have hM := (hmp x hx ⟨hψ_cd, φ.hasCompactSupport.mul_right⟩).2
  let Lψ : EuclideanSpace ℝ (Fin d) → ℝ := eucDiffusionGenerator b A ψ
  have hLψ_cont : Continuous Lψ := continuous_eucDiffusionGenerator hb hA hψ_cd
  have hM_cont :
      ∀ ω, Continuous (fun t : ℝ≥0 ↦ dynkinProcess (eucDiffusionGenerator b A) X ψ t ω) :=
    fun ω ↦ by
      have h1 : Continuous (fun t : ℝ≥0 ↦ ψ (X t ω)) := hψ_cd.continuous.comp (hX_cont ω)
      have hg : Continuous (fun s : ℝ ↦ Lψ (X s.toNNReal ω)) :=
        hLψ_cont.comp ((hX_cont ω).comp continuous_real_toNNReal)
      have h2 : Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), Lψ (X s.toNNReal ω)) :=
        (intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0).comp
          NNReal.continuous_coe
      exact (h1.sub continuous_const).sub h2
  let σ : Ω → WithTop ℝ≥0 := hittingAfter X (Metric.ball x (r / 4))ᶜ 0
  let τ_exit : Ω → WithTop ℝ≥0 := hittingAfter X (⋃ c : ι, U c) 0
  have hσ_stop : IsStoppingTime ℱ σ :=
    hX_adap.isStoppingTime_hittingAfter_compl_of_isOpen hX_cont isOpen_ball 0
  have hσ_le : ∀ ω, σ ω ≤ τ_exit ω := fun ω ↦ by
    by_cases htop : τ_exit ω = ⊤
    · simp [htop]
    · obtain ⟨v, hv_eq, hv0, hv_mem⟩ := hUnion_closed.exists_hittingAfter_eq (hX_cont ω) htop
      have hv_compl : X v ω ∈ (Metric.ball x (r / 4))ᶜ := fun hyb ↦
        hr_sub (Metric.ball_subset_ball (by linarith) hyb) hv_mem
      exact (hittingAfter_le_of_mem hv0 hv_compl).trans_eq hv_eq.symm
  have hM_stop : Martingale (stoppedProcess (dynkinProcess (eucDiffusionGenerator b A) X ψ) σ)
      ℱ (P x) := hM.stoppedProcess_of_continuous hM_cont hσ_stop
  have hqX_cont : ∀ ω, Continuous (fun t ↦ stoppedProcess (fun s ω' ↦ q (X s ω')) τ_exit t ω) :=
    fun ω ↦ continuous_stoppedProcess_nnreal τ_exit ω (hq_cont.comp (hX_cont ω))
  have hq_stop_mart : Martingale (stoppedProcess
      (stoppedProcess (fun t ω ↦ q (X t ω)) τ_exit) σ) ℱ (P x) :=
    (hq_mart x hx).stoppedProcess_of_continuous hqX_cont hσ_stop
  have hq_stop_eq : stoppedProcess (stoppedProcess (fun t ω ↦ q (X t ω)) τ_exit) σ =
      stoppedProcess (fun t ω ↦ q (X t ω)) σ := by
    ext t ω
    by_cases htσ : (t : WithTop ℝ≥0) ≤ σ ω
    · rw [stoppedProcess_eq_of_le htσ,
        stoppedProcess_eq_of_le (htσ.trans (hσ_le ω)), stoppedProcess_eq_of_le htσ]
    · have hσt : σ ω ≤ (t : WithTop ℝ≥0) := (lt_of_not_ge htσ).le
      rw [stoppedProcess_eq_of_ge hσt, stoppedProcess_eq_of_ge hσt]
      cases hσv : σ ω with
      | top => exact absurd (hσv ▸ le_top) htσ
      | coe c =>
        have hc_untop : (c : WithTop ℝ≥0).untopA = c := rfl
        have hcoe : (c : WithTop ℝ≥0) ≤ τ_exit ω := hσv ▸ hσ_le ω
        rw [hc_untop]; exact stoppedProcess_eq_of_le hcoe
  rw [hq_stop_eq] at hq_stop_mart
  have hσ_pos_of_init : ∀ ω, X 0 ω = x → ∃ δ : ℝ≥0, 0 < δ ∧ (δ : WithTop ℝ≥0) ≤ σ ω :=
    fun ω hω0 ↦ by
      obtain ⟨δr, hδr_pos, hδr_ball⟩ := Metric.continuousAt_iff.mp
        ((hX_cont ω).continuousAt (x := (0 : ℝ≥0))) (r / 4) (by positivity)
      let δ : ℝ≥0 := ⟨min (δr / 2) 1, by positivity⟩
      refine ⟨δ, lt_min (half_pos hδr_pos) zero_lt_one, ?_⟩
      by_contra hlt
      obtain ⟨v, hv, hv_compl⟩ :=
        (isOpen_ball (x := x) (ε := r / 4)).isClosed_compl.hittingAfter_le_iff
          (hX_cont ω) |>.mp (lt_of_not_ge hlt).le
      have hdist : dist v (0 : ℝ≥0) < δr := by
        have hv_le : (v : ℝ) ≤ δ := NNReal.coe_le_coe.mpr hv.2
        have h1 : (v : ℝ) ≤ δr / 2 := hv_le.trans (min_le_left _ _)
        change dist (v : ℝ) (0 : ℝ) < δr
        rw [Real.dist_eq, sub_zero, abs_of_nonneg v.coe_nonneg]; linarith
      exact hv_compl (by simpa [hω0] using hδr_ball hdist)
  have hmem_ball_half : ∀ ω, X 0 ω = x → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω →
      X s ω ∈ Metric.ball x (r / 2) := fun ω hω0 s hs ↦ by
    have hclosed : X s ω ∈ Metric.closedBall x (r / 4) := by
      by_cases hlt : (s : WithTop ℝ≥0) < σ ω
      · by_contra hn
        exact (lt_irrefl (σ ω))
          ((hittingAfter_le_of_mem bot_le fun hb ↦ hn (Metric.ball_subset_closedBall hb)).trans_lt
            hlt)
      · have heq : (s : WithTop ℝ≥0) = σ ω := le_antisymm hs (le_of_not_gt hlt)
        obtain ⟨δ, hδ_pos, hδ_le⟩ := hσ_pos_of_init ω hω0
        have hs_pos : 0 < s := WithTop.coe_lt_coe.mp (lt_of_lt_of_le (WithTop.coe_pos.mpr hδ_pos)
          (hδ_le.trans_eq heq.symm))
        let vk : ℕ → ℝ≥0 := fun k ↦ ⟨(s : ℝ) * (k : ℝ) / ((k : ℝ) + 1), by positivity⟩
        have hvk_mem : ∀ k : ℕ, X (vk k) ω ∈ Metric.closedBall x (r / 4) := fun k ↦ by
          have hvk_lt : (vk k : WithTop ℝ≥0) < σ ω := by
            rw [← heq, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe]
            have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hdiv : (s : ℝ) * (k : ℝ) / ((k : ℝ) + 1) < (s : ℝ) := by
              rw [div_lt_iff₀ hkp]; nlinarith [NNReal.coe_pos.mpr hs_pos]
            exact hdiv
          by_contra hn
          exact (lt_irrefl (σ ω)) ((hittingAfter_le_of_mem bot_le
            (fun hb ↦ hn (Metric.ball_subset_closedBall hb))).trans_lt hvk_lt)
        have hvk_tend : Tendsto vk atTop (𝓝 s) := by
          rw [← NNReal.tendsto_coe]
          have ht : Tendsto (fun k : ℕ ↦ (s : ℝ) * ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (s : ℝ)) :=
            by simpa using
              (tendsto_const_nhds (x := (s : ℝ))).mul (tendsto_natCast_div_add_atTop (1 : ℝ))
          exact ht.congr fun k ↦ by
            change (s : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) = (s : ℝ) * (k : ℝ) / ((k : ℝ) + 1); ring
        exact Metric.isClosed_closedBall.mem_of_tendsto ((hX_cont ω).tendsto s |>.comp hvk_tend)
          (Eventually.of_forall hvk_mem)
    exact Metric.closedBall_subset_ball (by linarith) hclosed
  have hLψ_eq_q : Lψ x = eucDiffusionGenerator b A q x := by
    have hnbhd : Metric.ball x (r / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (by positivity)
    have hψ_q_near : ∀ y ∈ Metric.ball x (r / 2), eucGrad ψ y = eucGrad q y ∧
        ∀ i, eucPartial i ψ y = eucPartial i q y := fun y hy ↦ by
      have hev : ψ =ᶠ[𝓝 y] q := by
        filter_upwards [φ.eventuallyEq_one_of_mem_ball hy] with z hz; simp [ψ, hz]
      refine ⟨by simp [eucGrad_def, hev.fderiv_eq],
        fun i ↦ by simp [eucPartial_apply, hev.fderiv_eq]⟩
    have hhess_eq : ∀ i j : Fin d, eucHessian i j ψ x = eucHessian i j q x := fun i j ↦ by
      have hev_j : eucPartial j ψ =ᶠ[𝓝 x] eucPartial j q :=
        mem_of_superset hnbhd fun y hy ↦ (hψ_q_near y hy).2 j
      simp [eucHessian_apply, eucPartial_apply, hev_j.fderiv_eq]
    have hgrad_eq : eucGrad ψ x = eucGrad q x :=
      (hψ_q_near x (Metric.mem_ball_self (by positivity))).1
    simp only [Lψ, eucDiffusionGenerator_def, hgrad_eq, hhess_eq]
  have hLψ_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |Lψ y| ≤ C := by
    obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x (3 * r / 4)).exists_bound_of_continuousOn
      hLψ_cont.continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun y ↦ ?_⟩
    by_cases hy : y ∈ Metric.closedBall x (3 * r / 4)
    · have h1 := hC₀ y hy
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left C₀ 0)
    · have hnbhd : (Metric.closedBall x (3 * r / 4))ᶜ ∈ 𝓝 y :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy
      have hgrad0 : eucGrad ψ y = 0 := by simp [eucGrad_def, (hψ_zero y hy).fderiv_eq]
      have hhess0 : ∀ i j : Fin d, eucHessian i j ψ y = 0 := fun i j ↦ by
        have hzj : eucPartial j ψ =ᶠ[𝓝 y] 0 := by
          filter_upwards [hnbhd] with z hz; simp [eucPartial_apply, (hψ_zero z hz).fderiv_eq]
        simp [eucHessian_apply, eucPartial_apply, hzj.fderiv_eq]
      have hL0 : Lψ y = 0 := by
        dsimp only [Lψ]; rw [eucDiffusionGenerator_def, hgrad0]; simp_rw [hhess0]; simp
      rw [hL0, abs_zero]; exact le_max_right _ _
  obtain ⟨C, hC_nn, hC_bdd⟩ := hLψ_bdd
  have hmin_le : ∀ (t : ℝ≥0) (ω : Ω),
      (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤ t ∧
        ((min (t : WithTop ℝ≥0) (σ ω)).untopA : WithTop ℝ≥0) ≤ σ ω := fun t ω ↦ by
    cases hσv : σ ω with
    | top =>
      have hu : (t : WithTop ℝ≥0).untopA = t := rfl
      rw [min_eq_left le_top, hu]; exact ⟨le_rfl, le_top⟩
    | coe c =>
      rcases le_total t c with h | h
      · have hu : (t : WithTop ℝ≥0).untopA = t := rfl
        rw [min_eq_left (WithTop.coe_le_coe.mpr h), hu]; exact ⟨le_rfl, WithTop.coe_le_coe.mpr h⟩
      · have hu : (c : WithTop ℝ≥0).untopA = c := rfl
        rw [min_eq_right (WithTop.coe_le_coe.mpr h), hu]; exact ⟨h, le_rfl⟩
  have hψ_ae : ∀ t : ℝ≥0, (fun ω ↦ stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω) =ᵐ[P x]
      stoppedProcess (fun s ω' ↦ q (X s ω')) σ t := fun t ↦ by
    filter_upwards [hinit x] with ω hω0
    let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ ω)).untopA
    have hφ1 := φ.one_of_mem_closedBall
      (Metric.ball_subset_closedBall (hmem_ball_half ω hω0 u (hmin_le t ω).2))
    simp only [stoppedProcess, ψ]; change φ (X u ω) * q (X u ω) = q (X u ω); rw [hφ1, one_mul]
  have hψ0_ae : (fun ω ↦ ψ (X 0 ω)) =ᵐ[P x] fun _ ↦ q x := by
    filter_upwards [hinit x] with ω hω0
    simp [ψ, hω0, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]
  have hψ0_int : Integrable (fun ω ↦ ψ (X 0 ω)) (P x) :=
    (integrable_const (q x)).congr hψ0_ae.symm
  have hsplit : ∀ t : ℝ≥0,
      (fun ω ↦ ∫ s in (0 : ℝ)..(((min (t : WithTop ℝ≥0) (σ ω)).untopA : ℝ≥0) : ℝ),
          Lψ (X s.toNNReal ω)) =
        ((fun ω ↦ stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω) - fun ω ↦ ψ (X 0 ω)) -
          stoppedProcess (dynkinProcess (eucDiffusionGenerator b A) X ψ) σ t := fun t ↦ by
    ext ω; simp only [Pi.sub_apply, stoppedProcess, dynkinProcess_apply]; ring
  have hI_zero : ∀ t : ℝ≥0,
      ∫ ω, (∫ s in (0 : ℝ)..(((min (t : WithTop ℝ≥0) (σ ω)).untopA : ℝ≥0) : ℝ),
        Lψ (X s.toNNReal ω)) ∂(P x) = 0 := fun t ↦ by
    have h0σ : ∀ ω, ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω := fun ω ↦ by
      cases σ ω with | top => exact le_top | coe c => exact WithTop.coe_le_coe.mpr bot_le
    have hM_eq : ∫ ω, stoppedProcess (dynkinProcess (eucDiffusionGenerator b A) X ψ) σ t ω ∂(P x) =
        0 := by
      have hm := hM_stop.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
      simp only [setIntegral_univ] at hm; rw [← hm]
      simp_rw [stoppedProcess_eq_of_le (h0σ _), dynkinProcess_zero]; simp
    have hq_eq : ∫ ω, stoppedProcess (fun s ω' ↦ q (X s ω')) σ t ω ∂(P x) = q x := by
      have hm := hq_stop_mart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
      simp only [setIntegral_univ] at hm; rw [← hm]
      have hae0 : (fun ω ↦ stoppedProcess (fun s ω' ↦ q (X s ω')) σ 0 ω) =ᵐ[P x] fun _ ↦ q x := by
        filter_upwards [hinit x] with ω hω0
        rw [stoppedProcess_eq_of_le (h0σ ω), hω0]
      rw [integral_congr_ae hae0, integral_const]; simp
    have hψ_int : Integrable (fun ω ↦ stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω) (P x) :=
      (hq_stop_mart.integrable t).congr (hψ_ae t).symm
    have hψ_eq : ∫ ω, stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω ∂(P x) = q x := by
      rw [integral_congr_ae (hψ_ae t), hq_eq]
    have hψ0_eq : ∫ ω, ψ (X 0 ω) ∂(P x) = q x := by
      rw [integral_congr_ae hψ0_ae, integral_const]; simp
    have h1 : ∫ ω, ((stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω - ψ (X 0 ω)) -
        stoppedProcess (dynkinProcess (eucDiffusionGenerator b A) X ψ) σ t ω) ∂(P x) =
        (∫ ω, (stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω - ψ (X 0 ω)) ∂(P x)) -
        (∫ ω, stoppedProcess (dynkinProcess (eucDiffusionGenerator b A) X ψ) σ t ω ∂(P x)) :=
      integral_sub (hψ_int.sub hψ0_int) (hM_stop.integrable t)
    have h2 : (∫ ω, (stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω - ψ (X 0 ω)) ∂(P x)) =
        (∫ ω, stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω ∂(P x)) -
        (∫ ω, ψ (X 0 ω) ∂(P x)) :=
      integral_sub hψ_int hψ0_int
    rw [hsplit t]
    change ∫ ω, ((stoppedProcess (fun s ω' ↦ ψ (X s ω')) σ t ω - ψ (X 0 ω)) -
      stoppedProcess (dynkinProcess (eucDiffusionGenerator b A) X ψ) σ t ω) ∂(P x) = 0
    rw [h1, h2, hψ_eq, hψ0_eq, hM_eq, sub_self, sub_zero]
  let tn : ℕ → ℝ≥0 := fun n ↦ ⟨1 / (n + 1 : ℝ), by positivity⟩
  let fn : ℕ → Ω → ℝ := fun n ω ↦
    (tn n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(((min (tn n : WithTop ℝ≥0) (σ ω)).untopA : ℝ≥0) : ℝ),
      Lψ (X s.toNNReal ω)
  have hfn_meas : ∀ n : ℕ, AEStronglyMeasurable (fn n) (P x) := fun n ↦ by
    have hI_int : Integrable (fun ω ↦
        ∫ s in (0 : ℝ)..(((min (tn n : WithTop ℝ≥0) (σ ω)).untopA : ℝ≥0) : ℝ),
          Lψ (X s.toNNReal ω)) (P x) := by
      rw [hsplit (tn n)]
      exact (((hq_stop_mart.integrable (tn n)).congr (hψ_ae (tn n)).symm).sub hψ0_int).sub
        (hM_stop.integrable (tn n))
    exact (hI_int.const_mul (tn n : ℝ)⁻¹).aestronglyMeasurable
  have hfn_bound : ∀ n : ℕ, ∀ᵐ ω ∂(P x), ‖fn n ω‖ ≤ C := fun n ↦ .of_forall fun ω ↦ by
    let u : ℝ≥0 := (min (tn n : WithTop ℝ≥0) (σ ω)).untopA
    have htn_pos : (0 : ℝ) < (tn n : ℝ) := by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity
    have hint_le : |∫ s in (0 : ℝ)..(u : ℝ), Lψ (X s.toNNReal ω)| ≤ C * (u : ℝ) := by
      have hnorm : ‖∫ s in (0 : ℝ)..(u : ℝ), Lψ (X s.toNNReal ω)‖ ≤ C * |(u : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
          (Real.norm_eq_abs (Lψ (X s.toNNReal ω))).le.trans (hC_bdd _)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.coe_nonneg] at hnorm
      exact hnorm
    have hu_le : C * (u : ℝ) ≤ C * (tn n : ℝ) :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hmin_le (tn n) ω).1) hC_nn
    rw [Real.norm_eq_abs]; dsimp [fn]
    rw [abs_mul, abs_of_pos (inv_pos.mpr htn_pos)]
    calc (tn n : ℝ)⁻¹ * |∫ s in (0 : ℝ)..(u : ℝ), Lψ (X s.toNNReal ω)|
        ≤ (tn n : ℝ)⁻¹ * (C * (tn n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hu_le) (inv_pos.mpr htn_pos).le
      _ = C := by field_simp [htn_pos.ne']
  have hfn_lim : ∀ᵐ ω ∂(P x), Tendsto (fun n ↦ fn n ω) atTop (𝓝 (Lψ x)) := by
    filter_upwards [hinit x] with ω hω0
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hσ_pos_of_init ω hω0
    let g : ℝ → ℝ := fun s ↦ Lψ (X s.toNNReal ω)
    have hg_cont : Continuous g := hLψ_cont.comp ((hX_cont ω).comp continuous_real_toNNReal)
    have hd : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hsl : Tendsto (fun u : ℝ ↦ u⁻¹ * ∫ s in (0 : ℝ)..u, g s) (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).congr (fun u ↦ by simp [slope_def_field, div_eq_inv_mul])
    have htn_tend : Tendsto (fun n : ℕ ↦ (tn n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ by change 1 / (n + 1 : ℝ) ≠ 0; positivity⟩
    have hg0 : g 0 = Lψ x := by simp [g, hω0]
    have hlim_g : Tendsto (fun n : ℕ ↦ (tn n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(tn n : ℝ), g s)
        atTop (𝓝 (Lψ x)) := by
      rw [← hg0]; exact hsl.comp htn_tend
    have h_ev : ∀ᶠ n : ℕ in atTop, fn n ω = (tn n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(tn n : ℝ), g s := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hδ_pos)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have htn_le : tn n ≤ δ := by
        rw [← NNReal.coe_le_coe]
        have hn1 : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
        exact (one_div_le_one_div_of_le (by positivity) hn1).trans hN.le
      have hmin : min (tn n : WithTop ℝ≥0) (σ ω) = (tn n : WithTop ℝ≥0) :=
        min_eq_left ((WithTop.coe_le_coe.mpr htn_le).trans hδ_le)
      have hu : (tn n : WithTop ℝ≥0).untopA = tn n := rfl
      dsimp only [fn, g]; rw [hmin, hu]
    exact hlim_g.congr' (h_ev.mono fun _ h ↦ h.symm)
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hfn_meas
    (integrable_const C) hfn_bound hfn_lim
  have hfn_int0 : (fun n : ℕ ↦ ∫ ω, fn n ω ∂(P x)) = fun _ ↦ 0 := funext fun n ↦ by
    have hmul : ∫ ω, fn n ω ∂(P x) = (tn n : ℝ)⁻¹ *
        ∫ ω, (∫ s in (0 : ℝ)..(((min (tn n : WithTop ℝ≥0) (σ ω)).untopA : ℝ≥0) : ℝ),
          Lψ (X s.toNNReal ω)) ∂(P x) :=
      integral_const_mul _ _
    rw [hmul, hI_zero (tn n), mul_zero]
  rw [hfn_int0] at hdom
  rw [show ∫ _, Lψ x ∂(P x) = Lψ x by simp] at hdom
  exact hLψ_eq_q.symm.trans (tendsto_nhds_unique hdom tendsto_const_nhds)

/-- `∇(log ∘ h)(x) = h(x)⁻¹ • ∇h(x)` for positive differentiable `h`. -/
theorem eucGrad_log_apply {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < h x) (hh : DifferentiableAt ℝ h x) :
    eucGrad (Real.log ∘ h) x = (h x)⁻¹ • eucGrad h x := by
  change eucGrad (fun y ↦ Real.log (h y)) x = _
  rw [eucGrad_comp_scalar (Real.differentiableAt_log hx.ne') hh, Real.deriv_log]

/-- **Multivariate diffusion generator under Doob `Q`-transform (Eq. 85)**:
`h⁻¹ (K (h f) - (K h) f) = K f + ⟪A(x) ∇(log h)(x), ∇f(x)⟫` for symmetric diffusion matrix `A(x)`.
-/
theorem eucDiffusionGenerator_doobTransform_eq
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {h f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 0 < h x) (hA : (A x).IsSymm) :
    (h x)⁻¹ * (eucDiffusionGenerator b A (fun y ↦ h y * f y) x -
        eucDiffusionGenerator b A h x * f x) =
      eucDiffusionGenerator b A f x +
        ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm
          (Matrix.mulVec (A x) (fun j ↦ eucPartial j (Real.log ∘ h) x)), eucGrad f x⟫_ℝ := by
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgrad_mul : eucGrad (fun y ↦ h y * f y) x = f x • eucGrad h x + h x • eucGrad f x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    simp only [inner_eucGrad_eq_sum, inner_add_left, real_inner_smul_left, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [eucPartial_mul i (hh1 x) (hf1 x)]; ring
  have hhess_mul : ∀ i j : Fin d, eucHessian i j (fun y ↦ h y * f y) x =
      eucHessian i j h x * f x + eucPartial j h x * eucPartial i f x +
      eucPartial i h x * eucPartial j f x + h x * eucHessian i j f x := fun i j ↦ by
    have hfun : eucPartial j (fun y ↦ h y * f y) =
        fun y ↦ eucPartial j h y * f y + h y * eucPartial j f y :=
      funext fun y ↦ eucPartial_mul j (hh1 y) (hf1 y)
    have hdj_h := (contDiff_one_eucPartial hh j).differentiable one_ne_zero x
    have hdj_f := (contDiff_one_eucPartial hf j).differentiable one_ne_zero x
    rw [eucHessian_apply, hfun,
      eucPartial_add i (hdj_h.fun_mul (hf1 x)) ((hh1 x).fun_mul hdj_f),
      eucPartial_mul i hdj_h (hf1 x), eucPartial_mul i (hh1 x) hdj_f,
      eucHessian_apply, eucHessian_apply]; ring
  have hsym_cross : ∑ i : Fin d, ∑ j : Fin d, A x i j *
      (eucPartial j h x * eucPartial i f x + eucPartial i h x * eucPartial j f x) =
      2 * ∑ i : Fin d, ∑ j : Fin d, A x i j * (eucPartial j h x * eucPartial i f x) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin d, ∑ j : Fin d, A x i j * (eucPartial i h x * eucPartial j f x) =
        ∑ i : Fin d, ∑ j : Fin d, A x i j * (eucPartial j h x * eucPartial i f x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show A x i j = A x j i from congrFun (congrFun hA j) i]
    rw [hswap, two_mul]
  have hlog : ∀ j : Fin d, eucPartial j (Real.log ∘ h) x = (h x)⁻¹ * eucPartial j h x := fun j ↦ by
    change eucPartial j (fun y ↦ Real.log (h y)) x = _
    rw [eucPartial_comp_scalar j (Real.differentiableAt_log hx.ne') (hh1 x), Real.deriv_log]
  have hinner_log : ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm
      (Matrix.mulVec (A x) (fun j ↦ eucPartial j (Real.log ∘ h) x)), eucGrad f x⟫_ℝ =
      (h x)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, A x i j * (eucPartial j h x * eucPartial i f x) := by
    rw [real_inner_comm, inner_eucGrad_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change eucPartial i f x * (Matrix.mulVec (A x) fun j ↦ eucPartial j (Real.log ∘ h) x) i = _
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hlog j]; ring
  rw [eucDiffusionGenerator_def, eucDiffusionGenerator_def, eucDiffusionGenerator_def, hinner_log,
    hgrad_mul, inner_add_right, inner_smul_right, inner_smul_right]
  have hhess_sum : ∑ i : Fin d, ∑ j : Fin d, A x i j * eucHessian i j (fun y ↦ h y * f y) x =
      (∑ i : Fin d, ∑ j : Fin d, A x i j * eucHessian i j h x) * f x +
      2 * (∑ i : Fin d, ∑ j : Fin d, A x i j * (eucPartial j h x * eucPartial i f x)) +
      h x * ∑ i : Fin d, ∑ j : Fin d, A x i j * eucHessian i j f x := by
    have hterm : ∀ i j, A x i j * eucHessian i j (fun y ↦ h y * f y) x =
        A x i j * eucHessian i j h x * f x +
          A x i j * (eucPartial j h x * eucPartial i f x + eucPartial i h x * eucPartial j f x) +
          h x * (A x i j * eucHessian i j f x) := fun i j ↦ by rw [hhess_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, hsym_cross, Finset.sum_mul, Finset.mul_sum]
  rw [hhess_sum]
  have hx0 : h x ≠ 0 := hx.ne'
  field_simp [hx0]; ring

/-- Specialized Eq. 85 Doob drift identity for covariance matrix `A x = σ ^ 2 • (D x * (D x)ᵀ)`.
-/
theorem eucDiffusionGenerator_doobTransform_diffCoeff
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {q : ℕ} (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ) (σ : ℝ)
    {h f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < h x) :
    let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ (σ ^ 2) • (D y * (D y).transpose)
    (h x)⁻¹ * (eucDiffusionGenerator b A (fun y ↦ h y * f y) x -
        eucDiffusionGenerator b A h x * f x) =
      eucDiffusionGenerator b A f x +
        (σ ^ 2) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm
          (Matrix.mulVec (D x * (D x).transpose)
            (fun j ↦ eucPartial j (Real.log ∘ h) x)), eucGrad f x⟫_ℝ := by
  intro A
  have hsym : (A x).IsSymm := by ext i j; simp [A, Matrix.mul_apply, mul_comm]
  rw [eucDiffusionGenerator_doobTransform_eq b A hh hf hx hsym]
  have hmv : Matrix.mulVec (A x) (fun j ↦ eucPartial j (Real.log ∘ h) x) =
      (σ ^ 2) • Matrix.mulVec (D x * (D x).transpose)
        (fun j ↦ eucPartial j (Real.log ∘ h) x) := by
    ext i; simp [A, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hmv, ContinuousLinearEquiv.map_smul, inner_smul_left, starRingEnd_apply, star_trivial]

end GeneratorsAndSpectralShift

section LocalLorentzianPSD

private lemma integral_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) = z⁻¹ := by
  have h := timeIntegral_exp_mul_div_factorial (lam := -z) (by simpa using hz) 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h
  have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) := funext fun t ↦ by ring_nf
  rw [heq] at h
  simpa [neg_neg, one_div] using congrArg Neg.neg h

/-- **Two-sided Lorentzian power spectral density integral (Eqs. 93--94)**:
`∫_{-∞}^{∞} e^{-iω t} (𝒜 e^{-Δ|t|}) dt = 𝒜 * (2Δ / (Δ² + ω²))` for `Δ > 0`. -/
theorem lorentzian_fourier_eq {Δ : ℝ} (hΔ : 0 < Δ) (ω A : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A : ℂ) * (Real.exp (-Δ * |t|) : ℂ)) =
      (A : ℂ) * (((2 * Δ) / (Δ ^ 2 + ω ^ 2) : ℝ) : ℂ) := by
  have hint : Integrable (fun t : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A : ℂ) * (Real.exp (-Δ * |t|) : ℂ))) := by
    refine ((TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs hΔ (-ω)).const_mul
      (A : ℂ)).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only; push_cast
    rw [show -(ω : ℂ) * (t : ℂ) * Complex.I = -Complex.I * (ω : ℂ) * (t : ℂ) by ring,
      show -((Δ : ℂ) * ↑|t|) = -Δ * ↑|t| by ring]; ring
  rw [← MeasureTheory.integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hint,
    Set.compl_Ioi]
  have hpos : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      ((A : ℂ) * (Real.exp (-Δ * |t|) : ℂ)) = (A : ℂ) * (Δ + Complex.I * (ω : ℂ))⁻¹ := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((A : ℂ) * (Real.exp (-Δ * |t|) : ℂ)))
        (fun t : ℝ ↦ (A : ℂ) * Complex.exp (-((Δ + Complex.I * (ω : ℂ)) * (t : ℂ))))
        (Set.Ioi 0) := fun t ht ↦ by
      dsimp only
      rw [abs_of_pos ht, Complex.ofReal_exp, mul_left_comm (Complex.exp _) (A : ℂ),
        ← Complex.exp_add]; congr 2; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
      integral_cexp_neg_mul_Ioi (by simp [hΔ])]
  have hneg : ∫ t in Set.Iic (0 : ℝ), Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
      ((A : ℂ) * (Real.exp (-Δ * |t|) : ℂ)) = (A : ℂ) * (Δ - Complex.I * (ω : ℂ))⁻¹ := by
    have hcomp := (integral_comp_neg_Ioi (0 : ℝ) fun t : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A : ℂ) * (Real.exp (-Δ * |t|) : ℂ))).symm
    rw [neg_zero] at hcomp; rw [hcomp]
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * ((-t : ℝ) : ℂ)) *
          ((A : ℂ) * (Real.exp (-Δ * |-t|) : ℂ)))
        (fun t : ℝ ↦ (A : ℂ) * Complex.exp (-((Δ - Complex.I * (ω : ℂ)) * (t : ℂ))))
        (Set.Ioi 0) := fun t ht ↦ by
      dsimp only
      rw [abs_neg, abs_of_pos ht, Complex.ofReal_exp, mul_left_comm (Complex.exp _) (A : ℂ),
        ← Complex.exp_add]; congr 2; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
      integral_cexp_neg_mul_Ioi (by simp [hΔ])]
  rw [hpos, hneg, ← mul_add]; congr 1
  have hz1 : (Δ : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hz2 : (Δ : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hden : ((Δ : ℂ) ^ 2 + (ω : ℂ) ^ 2) ≠ 0 := by
    have hpos_r : (0 : ℝ) < Δ ^ 2 + ω ^ 2 := by positivity
    exact_mod_cast hpos_r.ne'
  push_cast; field_simp [hz1, hz2, hden]
  rw [mul_assoc (Δ : ℂ) ((Δ : ℂ) + Complex.I * ω),
    show ((Δ : ℂ) + Complex.I * ω) * (Δ - Complex.I * ω) = Δ ^ 2 + ω ^ 2 by
      rw [← sq_sub_sq, mul_pow, Complex.I_sq]; ring]; ring

/-- Complex-amplitude two-sided Lorentzian Fourier transform (Eqs. 93--94). -/
theorem lorentzian_fourier_eq_complex {Δ : ℝ} (hΔ : 0 < Δ) (ω : ℝ) (A : ℂ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        (A * (Real.exp (-Δ * |t|) : ℂ)) =
      A * (((2 * Δ) / (Δ ^ 2 + ω ^ 2) : ℝ) : ℂ) := by
  have h1 := lorentzian_fourier_eq hΔ ω 1
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [show (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        (A * (Real.exp (-Δ * |t|) : ℂ))) = fun t : ℝ ↦
        A * (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * (Real.exp (-Δ * |t|) : ℂ)) by
      ext _; ring, MeasureTheory.integral_const_mul, h1]

theorem integral_exp_neg_mul_abs {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ t : ℝ, Real.exp (-Δ * |t|) = 2 / Δ := by
  have h := congrArg Complex.re (lorentzian_fourier_eq hΔ 0 1)
  have hreal : ∫ t : ℝ, Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) *
      (((1 : ℝ) : ℂ) * (Real.exp (-Δ * |t|) : ℂ)) =
      ((∫ t : ℝ, Real.exp (-Δ * |t|) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      Complex.ofReal_one, one_mul]
    exact integral_ofReal
  rw [hreal, Complex.ofReal_re, Complex.ofReal_one, one_mul, Complex.ofReal_re,
    zero_pow two_ne_zero, add_zero] at h
  rw [h]; field_simp [hΔ.ne']

end LocalLorentzianPSD

end Papers.arxiv_2609_02614

end
