module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Lower bounds for Bayesian CVaR in interactive problems with
   local differential privacy", arXiv:2610.28153 (v1), https://arxiv.org/abs/2610.28153.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28153.GeneralizedFano
public import Papers.arxiv_2610_28153.AdaptiveKL
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Bayesian CVaR Lower Bounds for Private Mean Estimation under Heterogeneous LDP

This module formalizes fixed-prior Bayesian Conditional Value-at-Risk (CVaR) lower bounds for
Gaussian and bounded mean estimation under heterogeneous local differential privacy (LDP) under
standard Lean axioms:

* Cumulative LDP contraction `cumLDPContraction`, passive `n`-user raw observation environments
  for Gaussian (`gaussianRawMeanEnv`) and Rademacher bounded (`boundedRawMeanEnv`) observations,
  and the exact embedding of noninteractive per-user Markov channels `(W_1, ..., W_n)` and sample
  estimators `(Fin n → Z) → ℝ` into sequential LDP procedures (`noninteractiveLDPProcedure`,
  `noninteractiveSampleKernel`, `noninteractiveEstCVaR`, `optimalLDPEstCVaR`,
  `optimalNoninteractiveEstCVaR`).
* Reusable symmetric two-point reference excess-loss separation and reverse-KL Bayesian CVaR
  converse for squared-error estimation under LDP.
* Gaussian mean estimation under heterogeneous LDP: Pinsker total-variation control of shifted
  Gaussian laws, released transcript KL divergence bounds, general and small-privacy (`ε_i ≤ 1`)
  fixed-prior Bayesian CVaR lower bounds, optimized hard-prior separation bounds for
  `1 - α < 1/8`, minimax-style rate bounds (`1 - α ≤ 1/64` for the balanced separation,
  unconditional `α ∈ (0, 1)` hard-prior rate, and a genuine-carrier counterexample near `α = 7/8`
  showing the balanced separation alone cannot sustain a uniform rate on `1 - α < 1/8`), and the
  zero-contraction (`Λ_n = 0`) boundary case.
* Bounded Rademacher mean estimation under heterogeneous LDP: exact total variation `= Δ` between
  Rademacher laws on `{-1, +1}`, released transcript KL divergence bounds, fixed-prior Bayesian
  CVaR lower bounds, and optimized hard-prior rate bounds for `1 - α < 1/8`.
-/

public section

namespace Papers.arxiv_2610_28153

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Cumulative LDP Contraction, Passive Environments, and Noninteractive Embedding -/

/-- Cumulative local differential privacy contraction quantity
`Λ_n = ∑ i : Fin n, ldpContractionCoeff (ε i)` across `n` heterogeneous privacy parameters. -/
noncomputable def cumLDPContraction {n : ℕ} (ε : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ldpContractionCoeff (ε i)

/-- Unapplied definitional equality for `cumLDPContraction`. -/
theorem cumLDPContraction_def {n : ℕ} :
    cumLDPContraction (n := n) = fun ε : Fin n → ℝ ↦ ∑ i : Fin n, ldpContractionCoeff (ε i) := by
  rfl

@[simp, grind =]
theorem cumLDPContraction_apply {n : ℕ} (ε : Fin n → ℝ) :
    cumLDPContraction ε = ∑ i : Fin n, ldpContractionCoeff (ε i) := by rfl

/-- Nonnegativity of `cumLDPContraction ε` for any schedule `ε : Fin n → ℝ`. -/
theorem cumLDPContraction_nonneg {n : ℕ} (ε : Fin n → ℝ) : 0 ≤ cumLDPContraction ε := by
  rw [cumLDPContraction_apply]
  exact Finset.sum_nonneg fun i _ ↦ ldpContractionCoeff_nonneg (ε i)

/-- `cumLDPContraction ε` vanishes if and only if every coordinate `ε i` vanishes. -/
theorem cumLDPContraction_eq_zero_iff {n : ℕ} {ε : Fin n → ℝ} :
    cumLDPContraction ε = 0 ↔ ∀ i, ε i = 0 := by
  rw [cumLDPContraction_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ldpContractionCoeff_nonneg (ε i)]
  simp only [Finset.mem_univ, forall_true_left, ldpContractionCoeff_eq_zero_iff]

/-- `cumLDPContraction ε` is strictly positive if and only if some coordinate `ε i` is nonzero. -/
theorem cumLDPContraction_pos_iff {n : ℕ} {ε : Fin n → ℝ} :
    0 < cumLDPContraction ε ↔ ∃ i, ε i ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (cumLDPContraction_nonneg ε), ne_comm,
    not_iff_comm, not_exists_not]
  exact cumLDPContraction_eq_zero_iff.symm

/-- High-privacy quadratic upper bound: when `0 ≤ ε i ≤ 1` for all `i`,
`cumLDPContraction ε ≤ 16 * ∑ i, ε i ^ 2`. -/
theorem cumLDPContraction_le_sixteen_mul_sum_sq {n : ℕ} {ε : Fin n → ℝ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) :
    cumLDPContraction ε ≤ 16 * ∑ i : Fin n, ε i ^ 2 := by
  rw [cumLDPContraction_apply]
  exact sum_ldpContractionCoeff_le_sixteen_mul_sum_sq hε

/-- Passive `n`-user Gaussian raw observation environment with per-user raw law `𝒩(θ, σ²)` and
released observation space `Z`. -/
noncomputable def gaussianRawMeanEnv (σ : ℝ) (Z : Type*) [MeasurableSpace Z] (n : ℕ) :
    RawObsEnv ℝ Unit ℝ Z n :=
  RawObsEnv.ofStationaryKernel n ((gaussianMeanObsKernel σ).comap Prod.fst measurable_fst)

/-- Definitional equality for `gaussianRawMeanEnv`. -/
theorem gaussianRawMeanEnv_def (σ : ℝ) (Z : Type*) [MeasurableSpace Z] (n : ℕ) :
    gaussianRawMeanEnv σ Z n =
      RawObsEnv.ofStationaryKernel n ((gaussianMeanObsKernel σ).comap Prod.fst measurable_fst) :=
  by rfl

@[simp, grind =]
theorem gaussianRawMeanEnv_rawObsKernel_apply (σ : ℝ) (Z : Type*) [MeasurableSpace Z] (n : ℕ)
    (i : Fin n) (p : ℝ × (History Unit Z i.1 × Unit)) :
    (gaussianRawMeanEnv σ Z n).rawObsKernel i p =
      ProbabilityTheory.gaussianReal p.1 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [gaussianRawMeanEnv_def, RawObsEnv.ofStationaryKernel_rawObsKernel_apply,
    Kernel.comap_apply, gaussianMeanObsKernel_apply]

/-- Passive `n`-user Rademacher bounded-mean raw observation environment on `{-1, +1} ⊆ [-1, 1]`
with released observation space `Z`. -/
noncomputable def boundedRawMeanEnv (Z : Type*) [MeasurableSpace Z] (n : ℕ) :
    RawObsEnv ℝ Unit ℝ Z n :=
  RawObsEnv.ofStationaryKernel n (boundedMeanObsKernel.comap Prod.fst measurable_fst)

/-- Definitional equality for `boundedRawMeanEnv`. -/
theorem boundedRawMeanEnv_def (Z : Type*) [MeasurableSpace Z] (n : ℕ) :
    boundedRawMeanEnv Z n =
      RawObsEnv.ofStationaryKernel n (boundedMeanObsKernel.comap Prod.fst measurable_fst) := by
  rfl

@[simp, grind =]
theorem boundedRawMeanEnv_rawObsKernel_apply (Z : Type*) [MeasurableSpace Z] (n : ℕ)
    (i : Fin n) (p : ℝ × (History Unit Z i.1 × Unit)) :
    (boundedRawMeanEnv Z n).rawObsKernel i p =
      rademacherSignMeasure (max (-1) (min 1 p.1)) := by
  rw [boundedRawMeanEnv_def, RawObsEnv.ofStationaryKernel_rawObsKernel_apply,
    Kernel.comap_apply, boundedMeanObsKernel_apply]

/-- On `p.1 ∈ [-1, 1]`, `(boundedRawMeanEnv Z n).rawObsKernel i p = rademacherSignMeasure p.1`. -/
theorem boundedRawMeanEnv_rawObsKernel_apply_of_mem_Icc (Z : Type*) [MeasurableSpace Z] (n : ℕ)
    (i : Fin n) (p : ℝ × (History Unit Z i.1 × Unit)) (hp : p.1 ∈ Set.Icc (-1 : ℝ) 1) :
    (boundedRawMeanEnv Z n).rawObsKernel i p = rademacherSignMeasure p.1 := by
  rw [boundedRawMeanEnv_rawObsKernel_apply, min_eq_right hp.2, max_eq_right hp.1]

/-- Coordinatewise observation projection extracting `(Z_1, ..., Z_n)` from `Transcript A Z n`. -/
def transcriptObsProj {A Z : Type*} {n : ℕ} (H : Transcript A Z n) : Fin n → Z := fun i ↦ (H i).2

/-- Unapplied definitional equality for `transcriptObsProj`. -/
theorem transcriptObsProj_def {A Z : Type*} {n : ℕ} :
    transcriptObsProj (A := A) (Z := Z) (n := n) = fun H i ↦ (H i).2 := by rfl

@[simp, grind =]
theorem transcriptObsProj_apply {A Z : Type*} {n : ℕ} (H : Transcript A Z n) (i : Fin n) :
    transcriptObsProj H i = (H i).2 := by rfl

/-- Measurability of `transcriptObsProj` on product measurable spaces. -/
theorem measurable_transcriptObsProj {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {n : ℕ} : Measurable (transcriptObsProj (A := A) (Z := Z) (n := n)) := by
  rw [transcriptObsProj_def]; fun_prop

/-- Joint measurability of `(θ_hat (fun i ↦ (p.2 i).2) - p.1) ^ 2` for measurable `θ_hat`. -/
theorem measurable_sqError_sampleEstimator {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {n : ℕ} {θ_hat : (Fin n → Z) → ℝ} (hθ_hat : Measurable θ_hat) :
    Measurable (fun p : ℝ × Transcript A Z n ↦ (θ_hat (fun i ↦ (p.2 i).2) - p.1) ^ 2) := by
  exact ((hθ_hat.comp (measurable_transcriptObsProj.comp measurable_snd)).sub
    measurable_fst).pow_const 2

/-- Embedding of noninteractive per-user Markov privatization channels
`W : (i : Fin n) → Kernel Y Z` into a passive sequential `LDPProcedure Unit Y Z n`. -/
noncomputable def noninteractiveLDPProcedure {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} (W : (i : Fin n) → Kernel Y Z)
    [∀ i, IsMarkovKernel (W i)] : LDPProcedure Unit Y Z n where
  policy _ := Kernel.const _ (Measure.dirac ())
  channel i := (W i).comap Prod.snd measurable_snd

/-- Definitional equality for `noninteractiveLDPProcedure`. -/
theorem noninteractiveLDPProcedure_def {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] :
    noninteractiveLDPProcedure W =
      ⟨fun _ ↦ Kernel.const _ (Measure.dirac ()), fun i ↦ (W i).comap Prod.snd measurable_snd,
        fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩ := by rfl

@[simp, grind =]
theorem noninteractiveLDPProcedure_policy {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] (i : Fin n) :
    (noninteractiveLDPProcedure W).policy i = Kernel.const _ (Measure.dirac ()) := by rfl

@[simp, grind =]
theorem noninteractiveLDPProcedure_channel {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] (i : Fin n) :
    (noninteractiveLDPProcedure W).channel i = (W i).comap Prod.snd measurable_snd := by rfl

/-- Every history-action slice of `(noninteractiveLDPProcedure W).channel i` recovers `W i`. -/
theorem channelSlice_noninteractiveLDPProcedure {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)]
    (i : Fin n) (h : History Unit Z i.1) (a : Unit) :
    channelSlice ((noninteractiveLDPProcedure W).channel i) h a = W i := by
  ext y s hs; simp [Kernel.comap_apply]

/-- When each per-user Markov channel `W i` satisfies `IsLocalDPKernel (ε i)`, the embedded
sequential procedure `noninteractiveLDPProcedure W` satisfies `IsSequentialLDP ε`. -/
theorem isSequentialLDP_noninteractiveLDPProcedure {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} {ε : Fin n → ℝ} {W : (i : Fin n) → Kernel Y Z}
    [∀ i, IsMarkovKernel (W i)] (hW : ∀ i, IsLocalDPKernel (ε i) (W i)) :
    IsSequentialLDP ε (noninteractiveLDPProcedure W) := by
  rw [isSequentialLDP_iff_isChannelLDP]
  intro i
  rw [isChannelLDP_iff_channelSlice]
  intro h a
  rw [channelSlice_noninteractiveLDPProcedure]
  exact hW i

private lemma transcriptKernelAux_passive_map_proj {M Z : Type*} [MeasurableSpace M]
    [MeasurableSpace Z] {n : ℕ} (env : ISDMEnv M Unit Z n) (proc : ISDMProcedure Unit Z n)
    (hpol : ∀ i, proc.policy i = Kernel.const _ (Measure.dirac ())) (m : M)
    (ν : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (ν i)]
    (hobs : ∀ (i : Fin n) (h : History Unit Z i.1) (a : Unit),
      env.obsKernel i (m, (h, a)) = ν i) (k : ℕ) (hk : k ≤ n) :
    (transcriptKernelAux env proc k hk m).map (transcriptObsProj (A := Unit) (Z := Z) (n := k)) =
      Measure.pi (fun j : Fin k ↦ ν ⟨j.1, j.2.trans_le hk⟩) := by
  induction k with
  | zero =>
    rw [transcriptKernelAux_zero_apply, Measure.map_dirac' measurable_transcriptObsProj]
    ext s _
    by_cases h0 : (Fin.elim0 : Fin 0 → Z) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun f ↦ Subsingleton.elim f Fin.elim0 ▸ h0
      rw [hs, measure_univ, measure_univ]
    · have hs : s = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦
        h0 (Subsingleton.elim f Fin.elim0 ▸ hf)
      rw [hs, measure_empty, measure_empty]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hsect : Kernel.sectR (stepKernel env proc ⟨k, hk⟩) m =
        Kernel.const (History Unit Z k)
          (Measure.dirac () ⊗ₘ Kernel.const Unit (ν ⟨k, hk⟩)) := by
      ext h s hs
      rw [Kernel.sectR_apply, Kernel.const_apply, stepKernel_apply, hpol ⟨k, hk⟩,
        Kernel.const_apply]
      have hcomap : (env.obsKernel ⟨k, hk⟩).comap (fun a : Unit ↦ (m, (h, a))) (by fun_prop) =
          Kernel.const Unit (ν ⟨k, hk⟩) := by
        ext a t _; rw [Kernel.comap_apply, Kernel.const_apply, hobs ⟨k, hk⟩ h a]
      rw [hcomap]
    rw [transcriptKernelAux_succ_apply, hsect, Measure.compProd_const,
      Measure.map_map measurable_transcriptObsProj (historySnocEquiv Unit Z k).measurable]
    have hfactor : transcriptObsProj (A := Unit) (Z := Z) (n := k + 1) ∘
        historySnocEquiv Unit Z k =
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Z) (Fin.last k)).symm ∘
          Prod.swap) ∘ Prod.map (transcriptObsProj (A := Unit) (Z := Z) (n := k)) Prod.snd := by
      funext p i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, transcriptObsProj_apply, historySnocEquiv_apply_last,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact (Fin.insertNth_apply_same (α := fun _ ↦ Z) (Fin.last k) p.2.2
          (transcriptObsProj p.1)).symm
      · simp only [Function.comp_apply, transcriptObsProj_apply, historySnocEquiv_apply_castSucc,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [show Fin.castSucc j = (Fin.last k).succAbove j from
          (congrFun Fin.succAbove_last j).symm]
        exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ Z) (Fin.last k) p.2.2
          (transcriptObsProj p.1) j).symm
    have hmeas1 : Measurable
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Z) (Fin.last k)).symm ∘
          Prod.swap) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Z) (Fin.last k)).symm.measurable.comp
        measurable_swap
    have hmeas2 : Measurable
        (Prod.map (transcriptObsProj (A := Unit) (Z := Z) (n := k)) (Prod.snd : Unit × Z → Z)) :=
      measurable_transcriptObsProj.prodMap measurable_snd
    have hsnd : (Measure.dirac () ⊗ₘ Kernel.const Unit (ν ⟨k, hk⟩)).map Prod.snd = ν ⟨k, hk⟩ :=
      Measure.snd_dirac_unit_compProd_const (ν ⟨k, hk⟩)
    rw [hfactor, ← Measure.map_map hmeas1 hmeas2,
      ← Measure.map_prod_map _ _ measurable_transcriptObsProj measurable_snd, ih hk', hsnd,
      ← Measure.map_map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Z) (Fin.last k)).symm.measurable
        measurable_swap,
      Measure.prod_swap]
    have hmp := (measurePreserving_piFinSuccAbove
      (fun j : Fin (k + 1) ↦ ν ⟨j.1, j.2.trans_le hk⟩) (Fin.last k)).symm.map_eq
    have hcast : (fun j : Fin k ↦ ν ⟨((Fin.last k).succAbove j).1,
        ((Fin.last k).succAbove j).2.trans_le hk⟩) =
        fun j : Fin k ↦ ν ⟨j.1, j.2.trans_le hk'⟩ := by
      funext j; simp [congrFun Fin.succAbove_last j]
    rwa [hcast] at hmp

/-- Pushing forward `ldpTranscriptLaw` of a stationary passive environment under
`noninteractiveLDPProcedure W` along `fun H i ↦ (H i).2` yields `Measure.pi (fun i ↦ W i ∘ₘ κ m)`.
-/
theorem ldpTranscriptLaw_noninteractiveLDPProcedure_map {M Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ} (κ : Kernel M Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] (m : M) :
    (ldpTranscriptLaw
      (RawObsEnv.ofStationaryKernel (Z := Z) n (κ.comap Prod.fst measurable_fst))
      (noninteractiveLDPProcedure W) m).map (fun H i ↦ (H i).2) =
      Measure.pi (fun i : Fin n ↦ (W i) ∘ₘ (κ m)) := by
  let rawEnv : RawObsEnv M Unit Y Z n :=
    RawObsEnv.ofStationaryKernel (Z := Z) n (κ.comap Prod.fst measurable_fst)
  have hobs : ∀ (i : Fin n) (h : History Unit Z i.1) (a : Unit),
      (releasedISDMEnv rawEnv (noninteractiveLDPProcedure W)).obsKernel i (m, (h, a)) =
        (W i) ∘ₘ (κ m) := by
    intro i h a
    rw [releasedISDMEnv_obsKernel, releasedObsKernel_apply,
      channelSlice_noninteractiveLDPProcedure]
    simp [rawEnv, Kernel.comap_apply]
  have hpol : ∀ i, (releasedISDMProcedure (noninteractiveLDPProcedure W)).policy i =
      Kernel.const _ (Measure.dirac ()) := fun i ↦ by
    rw [releasedISDMProcedure_policy, noninteractiveLDPProcedure_policy]
  rw [← transcriptObsProj_def (A := Unit) (Z := Z) (n := n),
    ldpTranscriptLaw_apply, transcriptLaw_apply, transcriptKernel_def]
  exact transcriptKernelAux_passive_map_proj
    (releasedISDMEnv rawEnv (noninteractiveLDPProcedure W))
    (releasedISDMProcedure (noninteractiveLDPProcedure W))
    hpol m (fun i ↦ (W i) ∘ₘ (κ m)) hobs n le_rfl

/-- Markov sample kernel `M →ₘ Measure (Fin n → Z)` induced by a stationary raw observation kernel
`κ : Kernel M Y` and per-user privatization channels `W : (i : Fin n) → Kernel Y Z`. -/
noncomputable def noninteractiveSampleKernel {M Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ} (κ : Kernel M Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] : Kernel M (Fin n → Z) :=
  (transcriptKernel
    (releasedISDMEnv
      (RawObsEnv.ofStationaryKernel (Z := Z) n (κ.comap Prod.fst measurable_fst))
      (noninteractiveLDPProcedure W))
    (releasedISDMProcedure (noninteractiveLDPProcedure W))).map
    (transcriptObsProj (A := Unit) (Z := Z) (n := n))

/-- Definitional equality for `noninteractiveSampleKernel`. -/
theorem noninteractiveSampleKernel_def {M Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ} (κ : Kernel M Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] :
    noninteractiveSampleKernel κ W =
      (transcriptKernel
        (releasedISDMEnv
          (RawObsEnv.ofStationaryKernel (Z := Z) n (κ.comap Prod.fst measurable_fst))
          (noninteractiveLDPProcedure W))
        (releasedISDMProcedure (noninteractiveLDPProcedure W))).map
        (transcriptObsProj (A := Unit) (Z := Z) (n := n)) := by rfl

/-- `noninteractiveSampleKernel κ W` is a Markov kernel. -/
instance isMarkovKernel_noninteractiveSampleKernel {M Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ} (κ : Kernel M Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] :
    IsMarkovKernel (noninteractiveSampleKernel κ W) := by
  rw [noninteractiveSampleKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_transcriptObsProj

@[simp, grind =]
theorem noninteractiveSampleKernel_apply {M Y Z : Type*} [MeasurableSpace M]
    [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ} (κ : Kernel M Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] (m : M) :
    noninteractiveSampleKernel κ W m = Measure.pi (fun i : Fin n ↦ (W i) ∘ₘ (κ m)) := by
  rw [noninteractiveSampleKernel_def, Kernel.map_apply _ measurable_transcriptObsProj,
    ← transcriptLaw_apply, ← ldpTranscriptLaw_apply, transcriptObsProj_def]
  exact ldpTranscriptLaw_noninteractiveLDPProcedure_map κ W m

/-- Bayesian squared-error CVaR of a noninteractive sample estimator `θ_hat : (Fin n → Z) → ℝ`
under prior `μ`, stationary raw observation kernel `κ`, and per-user channels `W`. -/
noncomputable def noninteractiveEstCVaR {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (μ : Measure ℝ) (κ : Kernel ℝ Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)]
    (α : ℝ) (θ_hat : (Fin n → Z) → ℝ) : EReal :=
  cvarEReal (μ ⊗ₘ noninteractiveSampleKernel κ W) α (fun q ↦ (θ_hat q.2 - q.1) ^ 2)

/-- Unapplied definitional equality for `noninteractiveEstCVaR`. -/
theorem noninteractiveEstCVaR_def {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (μ : Measure ℝ) (κ : Kernel ℝ Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)] (α : ℝ) :
    noninteractiveEstCVaR μ κ W α = fun θ_hat ↦
      cvarEReal (μ ⊗ₘ noninteractiveSampleKernel κ W) α (fun q ↦ (θ_hat q.2 - q.1) ^ 2) := by rfl

@[simp, grind =]
theorem noninteractiveEstCVaR_apply {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (μ : Measure ℝ) (κ : Kernel ℝ Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)]
    (α : ℝ) (θ_hat : (Fin n → Z) → ℝ) :
    noninteractiveEstCVaR μ κ W α θ_hat =
      cvarEReal (μ ⊗ₘ noninteractiveSampleKernel κ W) α (fun q ↦ (θ_hat q.2 - q.1) ^ 2) := by rfl

/-- Exact identification of `noninteractiveEstCVaR` with `ldpBayesianCVaR` of the embedded
sequential procedure `noninteractiveLDPProcedure W`. -/
theorem noninteractiveEstCVaR_eq_ldpBayesianCVaR {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} (μ : Measure ℝ) [SFinite μ]
    (κ : Kernel ℝ Y) [IsMarkovKernel κ]
    (W : (i : Fin n) → Kernel Y Z) [∀ i, IsMarkovKernel (W i)]
    (α : ℝ) {θ_hat : (Fin n → Z) → ℝ} (hθ_hat : Measurable θ_hat) :
    noninteractiveEstCVaR μ κ W α θ_hat =
      ldpBayesianCVaR μ
        (RawObsEnv.ofStationaryKernel (Z := Z) n (κ.comap Prod.fst measurable_fst))
        (noninteractiveLDPProcedure W) α
        (fun p ↦ (θ_hat (fun i ↦ (p.2 i).2) - p.1) ^ 2) := by
  rw [noninteractiveEstCVaR_apply, ldpBayesianCVaR_apply, bayesianCVaR_apply,
    noninteractiveSampleKernel_def, Measure.compProd_map measurable_transcriptObsProj,
    ← bayesianJointLaw_def, cvarEReal_apply, cvarEReal_apply]
  refine iInf_congr fun s ↦ ?_
  rw [cvarERealObj_apply, cvarERealObj_apply]
  congr 3
  have hloss : Measurable (fun q : ℝ × (Fin n → Z) ↦
      ENNReal.ofReal (max ((θ_hat q.2 - q.1) ^ 2 - s) 0)) := by
    have hq : Measurable (fun q : ℝ × (Fin n → Z) ↦ (θ_hat q.2 - q.1) ^ 2) :=
      ((hθ_hat.comp measurable_snd).sub measurable_fst).pow_const 2
    fun_prop
  exact lintegral_map hloss (measurable_id.prodMap measurable_transcriptObsProj)

/-- Optimal fixed-prior Bayesian squared-error CVaR over all `ε`-sequentially LDP passive
procedures `alg : LDPProcedure Unit Y Z n` and measurable transcript estimators. -/
noncomputable def optimalLDPEstCVaR {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (ε : Fin n → ℝ) (μ : Measure ℝ) (rawEnv : RawObsEnv ℝ Unit Y Z n) (α : ℝ) : EReal :=
  ⨅ (alg : {a : LDPProcedure Unit Y Z n // IsSequentialLDP ε a})
    (θ_hat : {f : Transcript Unit Z n → ℝ // Measurable f}),
    ldpBayesianCVaR μ rawEnv alg.1 α (fun p ↦ (θ_hat.1 p.2 - p.1) ^ 2)

/-- Unapplied definitional equality for `optimalLDPEstCVaR`. -/
theorem optimalLDPEstCVaR_def {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (ε : Fin n → ℝ) (μ : Measure ℝ) (rawEnv : RawObsEnv ℝ Unit Y Z n) :
    optimalLDPEstCVaR ε μ rawEnv = fun α ↦
      ⨅ (alg : {a : LDPProcedure Unit Y Z n // IsSequentialLDP ε a})
        (θ_hat : {f : Transcript Unit Z n → ℝ // Measurable f}),
        ldpBayesianCVaR μ rawEnv alg.1 α (fun p ↦ (θ_hat.1 p.2 - p.1) ^ 2) := by rfl

@[simp, grind =]
theorem optimalLDPEstCVaR_apply {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (ε : Fin n → ℝ) (μ : Measure ℝ) (rawEnv : RawObsEnv ℝ Unit Y Z n) (α : ℝ) :
    optimalLDPEstCVaR ε μ rawEnv α =
      ⨅ (alg : {a : LDPProcedure Unit Y Z n // IsSequentialLDP ε a})
        (θ_hat : {f : Transcript Unit Z n → ℝ // Measurable f}),
        ldpBayesianCVaR μ rawEnv alg.1 α (fun p ↦ (θ_hat.1 p.2 - p.1) ^ 2) := by rfl

/-- `optimalLDPEstCVaR` lower-bounds any feasible `ε`-sequentially LDP procedure and measurable
transcript estimator. -/
theorem optimalLDPEstCVaR_le_ldpBayesianCVaR {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} {ε : Fin n → ℝ} (μ : Measure ℝ)
    (rawEnv : RawObsEnv ℝ Unit Y Z n) (α : ℝ)
    {alg : LDPProcedure Unit Y Z n} (halg : IsSequentialLDP ε alg)
    {θ_hat : Transcript Unit Z n → ℝ} (hθ_hat : Measurable θ_hat) :
    optimalLDPEstCVaR ε μ rawEnv α ≤
      ldpBayesianCVaR μ rawEnv alg α (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  rw [optimalLDPEstCVaR_apply]
  exact iInf_le_of_le (⟨alg, halg⟩ : {a : LDPProcedure Unit Y Z n // IsSequentialLDP ε a})
    (iInf_le _ (⟨θ_hat, hθ_hat⟩ : {f : Transcript Unit Z n → ℝ // Measurable f}))

/-- Uniform lower-bound introduction rule for `optimalLDPEstCVaR`. -/
theorem le_optimalLDPEstCVaR {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} {ε : Fin n → ℝ} {μ : Measure ℝ} {rawEnv : RawObsEnv ℝ Unit Y Z n} {α : ℝ}
    {b : EReal}
    (hb : ∀ (alg : LDPProcedure Unit Y Z n), IsSequentialLDP ε alg →
      ∀ (θ_hat : Transcript Unit Z n → ℝ), Measurable θ_hat →
        b ≤ ldpBayesianCVaR μ rawEnv alg α (fun p ↦ (θ_hat p.2 - p.1) ^ 2)) :
    b ≤ optimalLDPEstCVaR ε μ rawEnv α := by
  rw [optimalLDPEstCVaR_apply]
  exact le_iInf fun alg ↦ le_iInf fun θ_hat ↦ hb alg.1 alg.2 θ_hat.1 θ_hat.2

/-- Optimal fixed-prior Bayesian squared-error CVaR over all noninteractive per-user Markov
`ε_i`-LDP channels `W : (i : Fin n) → Kernel Y Z` and measurable sample estimators. -/
noncomputable def optimalNoninteractiveEstCVaR {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} (ε : Fin n → ℝ) (μ : Measure ℝ)
    (κ : Kernel ℝ Y) [IsMarkovKernel κ] (α : ℝ) : EReal :=
  ⨅ (W : {W : (i : Fin n) → Kernel Y Z //
      ∀ i, IsMarkovKernel (W i) ∧ IsLocalDPKernel (ε i) (W i)})
    (θ_hat : {f : (Fin n → Z) → ℝ // Measurable f}),
    let _ : ∀ i, IsMarkovKernel (W.1 i) := fun i ↦ (W.2 i).1
    noninteractiveEstCVaR μ κ W.1 α θ_hat.1

/-- Unapplied definitional equality for `optimalNoninteractiveEstCVaR`. -/
theorem optimalNoninteractiveEstCVaR_def {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (ε : Fin n → ℝ) (μ : Measure ℝ) (κ : Kernel ℝ Y) [IsMarkovKernel κ] :
    optimalNoninteractiveEstCVaR (Z := Z) ε μ κ = fun α ↦
      ⨅ (W : {W : (i : Fin n) → Kernel Y Z //
          ∀ i, IsMarkovKernel (W i) ∧ IsLocalDPKernel (ε i) (W i)})
        (θ_hat : {f : (Fin n → Z) → ℝ // Measurable f}),
        let _ : ∀ i, IsMarkovKernel (W.1 i) := fun i ↦ (W.2 i).1
        noninteractiveEstCVaR μ κ W.1 α θ_hat.1 := by rfl

@[simp, grind =]
theorem optimalNoninteractiveEstCVaR_apply {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} (ε : Fin n → ℝ) (μ : Measure ℝ) (κ : Kernel ℝ Y) [IsMarkovKernel κ] (α : ℝ) :
    optimalNoninteractiveEstCVaR (Z := Z) ε μ κ α =
      ⨅ (W : {W : (i : Fin n) → Kernel Y Z //
          ∀ i, IsMarkovKernel (W i) ∧ IsLocalDPKernel (ε i) (W i)})
        (θ_hat : {f : (Fin n → Z) → ℝ // Measurable f}),
        let _ : ∀ i, IsMarkovKernel (W.1 i) := fun i ↦ (W.2 i).1
        noninteractiveEstCVaR μ κ W.1 α θ_hat.1 := by rfl

/-- `optimalNoninteractiveEstCVaR` lower-bounds any feasible noninteractive per-user Markov
`ε_i`-LDP channel tuple `W` and measurable sample estimator `θ_hat`. -/
theorem optimalNoninteractiveEstCVaR_le_noninteractiveEstCVaR {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} {ε : Fin n → ℝ} (μ : Measure ℝ)
    (κ : Kernel ℝ Y) [IsMarkovKernel κ] (α : ℝ)
    {W : (i : Fin n) → Kernel Y Z} [∀ i, IsMarkovKernel (W i)]
    (hW : ∀ i, IsLocalDPKernel (ε i) (W i))
    {θ_hat : (Fin n → Z) → ℝ} (hθ_hat : Measurable θ_hat) :
    optimalNoninteractiveEstCVaR (Z := Z) ε μ κ α ≤ noninteractiveEstCVaR μ κ W α θ_hat := by
  rw [optimalNoninteractiveEstCVaR_apply]
  exact iInf_le_of_le
    (⟨W, fun i ↦ ⟨inferInstance, hW i⟩⟩ :
      {W : (i : Fin n) → Kernel Y Z // ∀ i, IsMarkovKernel (W i) ∧ IsLocalDPKernel (ε i) (W i)})
    (iInf_le _ (⟨θ_hat, hθ_hat⟩ : {f : (Fin n → Z) → ℝ // Measurable f}))

/-- Because every noninteractive `ε_i`-LDP channel tuple and sample estimator embeds into a
passive `ε`-sequentially LDP procedure, `optimalLDPEstCVaR` lower-bounds
`optimalNoninteractiveEstCVaR`. -/
theorem optimalLDPEstCVaR_le_optimalNoninteractiveEstCVaR {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} (ε : Fin n → ℝ) (μ : Measure ℝ) [SFinite μ]
    (κ : Kernel ℝ Y) [IsMarkovKernel κ] (α : ℝ) :
    optimalLDPEstCVaR ε μ
        (RawObsEnv.ofStationaryKernel (Z := Z) n (κ.comap Prod.fst measurable_fst)) α ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε μ κ α := by
  rw [optimalNoninteractiveEstCVaR_apply]
  refine le_iInf fun W ↦ le_iInf fun θ_hat ↦ ?_
  let _ : ∀ i, IsMarkovKernel (W.1 i) := fun i ↦ (W.2 i).1
  have hseq : IsSequentialLDP ε (noninteractiveLDPProcedure W.1) :=
    isSequentialLDP_noninteractiveLDPProcedure fun i ↦ (W.2 i).2
  have hmeas : Measurable (fun H : Transcript Unit Z n ↦ θ_hat.1 (fun i ↦ (H i).2)) :=
    θ_hat.2.comp measurable_transcriptObsProj
  rw [noninteractiveEstCVaR_eq_ldpBayesianCVaR μ κ W.1 α θ_hat.2]
  exact optimalLDPEstCVaR_le_ldpBayesianCVaR μ _ α hseq hmeas

/-- Reference excess-loss separation under `twoPointPrior Δ` for `clippedSqLoss`: for any
probability reference measure `Q`, measurable estimator `θ_hat`, `0 < Δ`, and `0 ≤ s`,
`(1 - s / Δ ^ 2) / 2 ≤ refExcessLoss (twoPointPrior Δ) Q (Δ ^ 2) ... s`. -/
private theorem refExcessLoss_twoPointPrior_clippedSqLoss_ge' {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [IsProbabilityMeasure Q] {Δ : ℝ} (hΔ : 0 < Δ)
    {θ_hat : H → ℝ} (hθ_hat : Measurable θ_hat) {s : ℝ} (hs : 0 ≤ s) :
    (1 - s / Δ ^ 2) / 2 ≤
      refExcessLoss (twoPointPrior Δ) Q (Δ ^ 2)
        (fun p : ℝ × H ↦ clippedSqLoss Δ p.1 (θ_hat p.2)) s := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  let g : ℝ × H → ℝ := fun p ↦ max (clippedSqLoss Δ p.1 (θ_hat p.2) - s) 0
  have hg_meas : Measurable g :=
    (((measurable_clippedSqLoss Δ).comp
      (measurable_fst.prodMk (hθ_hat.comp measurable_snd))).sub measurable_const).sup
      measurable_const
  have hg_int : Integrable g ((twoPointPrior Δ).prod Q) :=
    integrable_of_nonneg_of_le (L_max := Δ ^ 2) hg_meas.aemeasurable
      (Filter.Eventually.of_forall fun p ↦ ⟨le_max_right _ _,
        max_le (by linarith [clippedSqLoss_le_sq Δ p.1 (θ_hat p.2)]) hΔ2.le⟩)
  rw [refExcessLoss_apply]
  change (1 - s / Δ ^ 2) / 2 ≤ (Δ ^ 2)⁻¹ * ∫ p, g p ∂((twoPointPrior Δ).prod Q)
  rw [integral_prod_symm _ hg_int]
  have hinner : ∀ h : H, (Δ ^ 2 - s) / 2 ≤ ∫ θ, g (θ, h) ∂(twoPointPrior Δ) := fun h ↦ by
    rw [integral_twoPointPrior Δ (fun θ ↦ g (θ, h))]
    have hsep := sub_le_posPart_clippedSqLoss_add Δ (θ_hat h) s
    dsimp [g]; linarith
  have houter : (Δ ^ 2 - s) / 2 ≤ ∫ h, (∫ θ, g (θ, h) ∂(twoPointPrior Δ)) ∂Q := by
    calc (Δ ^ 2 - s) / 2 = ∫ _, (Δ ^ 2 - s) / 2 ∂Q := by simp [probReal_univ]
      _ ≤ ∫ h, (∫ θ, g (θ, h) ∂(twoPointPrior Δ)) ∂Q :=
          integral_mono (integrable_const _) hg_int.integral_prod_right hinner
  have hmul := mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hΔ2.le)
  rwa [show (Δ ^ 2)⁻¹ * ((Δ ^ 2 - s) / 2) = (1 - s / Δ ^ 2) / 2 by field_simp [hΔ2.ne']] at hmul

/-- Quarter-threshold reference excess-loss bound under `twoPointPrior Δ`: for
`s ∈ Set.Icc 0 (Δ ^ 2 / 2)` and `0 < Δ`, `1 / 4 ≤ refExcessLoss ... s`. -/
private theorem quarter_le_refExcessLoss_twoPointPrior_clippedSqLoss' {H : Type*}
    [MeasurableSpace H] (Q : Measure H) [IsProbabilityMeasure Q] {Δ : ℝ} (hΔ : 0 < Δ)
    {θ_hat : H → ℝ} (hθ_hat : Measurable θ_hat) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Δ ^ 2 / 2)) :
    (1 / 4 : ℝ) ≤
      refExcessLoss (twoPointPrior Δ) Q (Δ ^ 2)
        (fun p : ℝ × H ↦ clippedSqLoss Δ p.1 (θ_hat p.2)) s := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  refine le_trans ?_ (refExcessLoss_twoPointPrior_clippedSqLoss_ge' Q hΔ hθ_hat hs.1)
  have hdiv : s / Δ ^ 2 ≤ 1 / 2 := (div_le_iff₀ hΔ2).mpr (by linarith [hs.2])
  linarith

private lemma countablyGenerated_fin_pi {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] (n : ℕ) :
    MeasurableSpace.CountablyGenerated (Fin n → E) := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    let _ := ih
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
    have hcomap : (inferInstance : MeasurableSpace (Fin (n + 1) → E)) =
        MeasurableSpace.comap e inferInstance := by
      refine le_antisymm (fun s hs ↦ ⟨e.symm ⁻¹' s, e.symm.measurable hs, ?_⟩) ?_
      · rintro s ⟨t, ht, hst⟩; rw [← hst]; exact e.measurable ht
      · ext x; simp
    have hcg := MeasurableSpace.CountablyGenerated.comap (f := (e : (Fin (n + 1) → E) → _))
    rwa [← hcomap] at hcg

private lemma klDiv_ldpTranscriptLaw_le_of_rawObsTV_sq {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (rawEnv : RawObsEnv ℝ Unit ℝ Z n) {alg : LDPProcedure Unit ℝ Z n}
    (halg : IsSequentialLDP ε alg) {Δ d_sq : ℝ}
    (hd : ∀ (i : Fin n) (h : History Unit Z i.1) (a : Unit),
      rawObsTV rawEnv (-Δ) Δ i h a ^ 2 ≤ d_sq) :
    klDiv (ldpTranscriptLaw rawEnv alg (-Δ)) (ldpTranscriptLaw rawEnv alg Δ) ≤
      ENNReal.ofReal (d_sq * cumLDPContraction ε) := by
  refine (klDiv_ldpTranscriptLaw_le hε rawEnv halg (-Δ) Δ).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    (∫ H, (∑ i : Fin n, ldpContractionCoeff (ε i) *
          rawObsTV rawEnv (-Δ) Δ i (historyPrefix i.isLt.le H) (H i).1 ^ 2)
        ∂(ldpTranscriptLaw rawEnv alg (-Δ))) ≤
        ∫ _, d_sq * cumLDPContraction ε ∂(ldpTranscriptLaw rawEnv alg (-Δ)) := by
      refine integral_mono
        (integrable_sum_ldpContractionCoeff_mul_rawObsTV_sq ε rawEnv (-Δ) Δ _)
        (integrable_const _) fun H ↦ ?_
      calc
        (∑ i : Fin n, ldpContractionCoeff (ε i) *
            rawObsTV rawEnv (-Δ) Δ i (historyPrefix i.isLt.le H) (H i).1 ^ 2) ≤
            ∑ i : Fin n, ldpContractionCoeff (ε i) * d_sq :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hd i _ _) (ldpContractionCoeff_nonneg (ε i))
        _ = d_sq * cumLDPContraction ε := by
          rw [cumLDPContraction_apply, ← Finset.sum_mul, mul_comm]
    _ = d_sq * cumLDPContraction ε := by simp [probReal_univ]

private lemma lintegral_klDiv_twoPointPrior_le_of_klDiv {Z : Type*} [MeasurableSpace Z]
    {n : ℕ} (rawEnv : RawObsEnv ℝ Unit ℝ Z n) (alg : LDPProcedure Unit ℝ Z n) {Δ K : ℝ}
    (hkl : klDiv (ldpTranscriptLaw rawEnv alg (-Δ)) (ldpTranscriptLaw rawEnv alg Δ) ≤
      ENNReal.ofReal K) :
    ∫⁻ θ, klDiv (ldpTranscriptLaw rawEnv alg (-Δ)) (ldpTranscriptLaw rawEnv alg θ)
        ∂(twoPointPrior Δ) ≤ ENNReal.ofReal (K / 2) := by
  rw [lintegral_twoPointPrior Δ, klDiv_self, mul_zero, zero_add]
  calc ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
          klDiv (ldpTranscriptLaw rawEnv alg (-Δ)) (ldpTranscriptLaw rawEnv alg Δ)
      ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal K := mul_le_mul_of_nonneg_left hkl bot_le
    _ = ENNReal.ofReal (K / 2) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        congr 1; push_cast; ring

private lemma twoPoint_ldp_cvar_lower_bound_of_klDiv {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} (rawEnv : RawObsEnv ℝ Unit ℝ Z n)
    (alg : LDPProcedure Unit ℝ Z n) {Δ α K : ℝ} (hΔ : 0 < Δ) (hα : α ∈ Set.Ioo 0 1)
    (hK : 0 ≤ K)
    (hkl : klDiv (ldpTranscriptLaw rawEnv alg (-Δ)) (ldpTranscriptLaw rawEnv alg Δ) ≤
      ENNReal.ofReal K)
    {θ_hat : Transcript Unit Z n → ℝ} (hθ_hat : Measurable θ_hat) :
    ((Δ ^ 2 * min (1 / 2) (1 / (16 * (1 - α)) * Real.exp (-2 * K)) : ℝ) : EReal) ≤
      ldpBayesianCVaR (twoPointPrior Δ) rawEnv alg α (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  let _ : MeasurableSpace.CountablyGenerated (Transcript Unit Z n) := countablyGenerated_fin_pi n
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  let ℓ : ℝ × Transcript Unit Z n → ℝ := fun p ↦ clippedSqLoss Δ p.1 (θ_hat p.2)
  have hℓ_meas : Measurable ℓ :=
    (measurable_clippedSqLoss Δ).comp (measurable_fst.prodMk (hθ_hat.comp measurable_snd))
  have hℓ_bdd : ∀ p, 0 ≤ ℓ p ∧ ℓ p ≤ Δ ^ 2 := fun p ↦
    ⟨clippedSqLoss_nonneg Δ p.1 (θ_hat p.2), clippedSqLoss_le_sq Δ p.1 (θ_hat p.2)⟩
  have hℓL : ∀ p : ℝ × Transcript Unit Z n, ℓ p ≤ (θ_hat p.2 - p.1) ^ 2 := fun p ↦
    (clippedSqLoss_le_sqErrorLoss Δ p.1 (θ_hat p.2)).trans_eq (sqErrorLoss_apply _ _)
  have href : ∀ s ∈ Set.Icc (0 : ℝ) (Δ ^ 2 / 2),
      (1 / 4 : ℝ) ≤ refExcessLoss (twoPointPrior Δ)
        (ldpTranscriptLaw rawEnv alg (-Δ)) (Δ ^ 2) ℓ s :=
    fun _ hs ↦ quarter_le_refExcessLoss_twoPointPrior_clippedSqLoss' _ hΔ hθ_hat hs
  have hB_le := lintegral_klDiv_twoPointPrior_le_of_klDiv rawEnv alg hkl
  have hmain := bayesian_cvar_reverse_kl_quarter_method
    (μ := twoPointPrior Δ) (releasedISDMEnv rawEnv alg) (releasedISDMProcedure alg)
    (Q := ldpTranscriptLaw rawEnv alg (-Δ)) (B_bar := K / 2) hα hΔ2 hℓ_meas hℓ_bdd hℓL href
    (div_nonneg hK (by norm_num)) (by simpa only [ldpTranscriptLaw_apply] using hB_le)
  have hrew : min (Δ ^ 2 / 2) (Δ ^ 2 / (16 * (1 - α)) * Real.exp (-4 * (K / 2))) =
      Δ ^ 2 * min (1 / 2) (1 / (16 * (1 - α)) * Real.exp (-2 * K)) := by
    rw [mul_min_of_nonneg _ _ hΔ2.le,
      show Δ ^ 2 * (1 / 2) = Δ ^ 2 / 2 by ring,
      show -4 * (K / 2) = -2 * K by ring,
      show Δ ^ 2 * (1 / (16 * (1 - α)) * Real.exp (-2 * K)) =
        Δ ^ 2 / (16 * (1 - α)) * Real.exp (-2 * K) by ring]
  rw [ldpBayesianCVaR_apply, ← hrew]
  exact hmain

/-! ### 2. Gaussian Mean Estimation under Heterogeneous LDP -/

/-- Squared total-variation bound `(tvDist (𝒩(-Δ, σ²)) (𝒩(Δ, σ²)) / 2) ^ 2 ≤ Δ ^ 2 / σ ^ 2`
derived via Pinsker's inequality and the equal-variance Gaussian KL formula. -/
theorem tvDist_div_two_sq_gaussianReal_neg_le {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) :
    (tvDist (ProbabilityTheory.gaussianReal (-Δ) ⟨σ ^ 2, sq_nonneg σ⟩)
      (ProbabilityTheory.gaussianReal Δ ⟨σ ^ 2, sq_nonneg σ⟩) / 2) ^ 2 ≤ Δ ^ 2 / σ ^ 2 := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := ne_of_apply_ne Subtype.val (pow_pos hσ 2).ne'
  set P₁ := ProbabilityTheory.gaussianReal (-Δ) v
  set P₂ := ProbabilityTheory.gaussianReal Δ v
  have hpinsker : etvDist P₁ P₂ ^ 2 ≤ 2 * klDiv P₁ P₂ := TauCeti.etvDist_sq_le_two_mul_klDiv
  rw [← ofReal_tvDist P₁ P₂, ← ENNReal.ofReal_pow tvDist_nonneg 2,
    InformationTheory.klDiv_gaussianReal_same_var (-Δ) Δ hv] at hpinsker
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal ((-Δ - Δ) ^ 2 / (2 * (v : ℝ))) =
      ENNReal.ofReal (4 * Δ ^ 2 / σ ^ 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    change 2 * ((-Δ - Δ) ^ 2 / (2 * σ ^ 2)) = 4 * Δ ^ 2 / σ ^ 2
    field_simp [hσ.ne']; ring
  rw [h2] at hpinsker
  have hreal : tvDist P₁ P₂ ^ 2 ≤ 4 * Δ ^ 2 / σ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Δ)) (sq_nonneg σ))).mp hpinsker
  linarith [show (tvDist P₁ P₂ / 2) ^ 2 = tvDist P₁ P₂ ^ 2 / 4 by ring,
    show 4 * Δ ^ 2 / σ ^ 2 = 4 * (Δ ^ 2 / σ ^ 2) by ring]

/-- Roundwise squared raw total-variation bound for `gaussianRawMeanEnv σ Z n` between `±Δ`. -/
theorem rawObsTV_sq_gaussianRawMeanEnv_le {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) (i : Fin n) (h : History Unit Z i.1) (a : Unit) :
    rawObsTV (gaussianRawMeanEnv σ Z n) (-Δ) Δ i h a ^ 2 ≤ Δ ^ 2 / σ ^ 2 := by
  rw [rawObsTV_apply, gaussianRawMeanEnv_rawObsKernel_apply,
    gaussianRawMeanEnv_rawObsKernel_apply]
  exact tvDist_div_two_sq_gaussianReal_neg_le hσ Δ

/-- Released transcript KL divergence bound `Δ ^ 2 * cumLDPContraction ε / σ ^ 2` between `-Δ`
and `Δ` in `gaussianRawMeanEnv σ Z n` under any `ε`-sequentially LDP procedure. -/
theorem klDiv_ldpTranscriptLaw_gaussianRawMeanEnv_le {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) :
    klDiv (ldpTranscriptLaw (gaussianRawMeanEnv σ Z n) alg (-Δ))
      (ldpTranscriptLaw (gaussianRawMeanEnv σ Z n) alg Δ) ≤
      ENNReal.ofReal (Δ ^ 2 * cumLDPContraction ε / σ ^ 2) := by
  have h := klDiv_ldpTranscriptLaw_le_of_rawObsTV_sq hε (gaussianRawMeanEnv σ Z n) halg
    (fun i hist a ↦ rawObsTV_sq_gaussianRawMeanEnv_le hσ Δ i hist a)
  rwa [show Δ ^ 2 / σ ^ 2 * cumLDPContraction ε =
    Δ ^ 2 * cumLDPContraction ε / σ ^ 2 by ring] at h

/-- Prior-averaged reverse-KL budget `Δ ^ 2 * cumLDPContraction ε / (2 * σ ^ 2)` under
`twoPointPrior Δ` with reference law `ldpTranscriptLaw (gaussianRawMeanEnv σ Z n) alg (-Δ)`. -/
theorem lintegral_klDiv_twoPointPrior_gaussianRawMeanEnv_le {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) :
    ∫⁻ θ, klDiv (ldpTranscriptLaw (gaussianRawMeanEnv σ Z n) alg (-Δ))
        (ldpTranscriptLaw (gaussianRawMeanEnv σ Z n) alg θ) ∂(twoPointPrior Δ) ≤
      ENNReal.ofReal (Δ ^ 2 * cumLDPContraction ε / (2 * σ ^ 2)) := by
  have h := lintegral_klDiv_twoPointPrior_le_of_klDiv (gaussianRawMeanEnv σ Z n) alg
    (klDiv_ldpTranscriptLaw_gaussianRawMeanEnv_le hε halg hσ Δ)
  rwa [show Δ ^ 2 * cumLDPContraction ε / σ ^ 2 / 2 =
    Δ ^ 2 * cumLDPContraction ε / (2 * σ ^ 2) by ring] at h

/-- Fixed-prior Bayesian CVaR lower bound for Gaussian mean estimation under sequential
heterogeneous `ε`-LDP procedures and measurable transcript estimators (`Δ ∈ (0, R]`). -/
theorem gaussian_ldp_mean_cvar_lower_bound_fixed {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {σ R Δ α : ℝ} (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1) {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {θ_hat : Transcript Unit Z n → ℝ} (hθ_hat : Measurable θ_hat) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2)) : ℝ) : EReal) ≤
      ldpBayesianCVaR (twoPointPrior Δ) (gaussianRawMeanEnv σ Z n) alg α
        (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  have hK : 0 ≤ Δ ^ 2 * cumLDPContraction ε / σ ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg Δ) (cumLDPContraction_nonneg ε)) (sq_nonneg σ)
  have h := twoPoint_ldp_cvar_lower_bound_of_klDiv (gaussianRawMeanEnv σ Z n) alg hΔ.1 hα hK
    (klDiv_ldpTranscriptLaw_gaussianRawMeanEnv_le hε halg hσ Δ) hθ_hat
  rwa [show -2 * (Δ ^ 2 * cumLDPContraction ε / σ ^ 2) =
    -2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2 by ring] at h

/-- Infimum fixed-prior Bayesian CVaR lower bound for Gaussian mean estimation over all
`ε`-sequentially LDP procedures and measurable transcript estimators. -/
theorem gaussian_ldp_mean_optimalLDPEstCVaR_lower_bound_fixed (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {σ R Δ α : ℝ} (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1) {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2)) : ℝ) : EReal) ≤
      optimalLDPEstCVaR ε (twoPointPrior Δ) (gaussianRawMeanEnv σ Z n) α := by
  exact le_optimalLDPEstCVaR fun _ halg _ hθ ↦
    gaussian_ldp_mean_cvar_lower_bound_fixed hσ hΔ hα hε halg hθ

/-- Noninteractive fixed-prior Bayesian CVaR lower bound for Gaussian mean estimation over all
per-user Markov `ε_i`-LDP channels `(W_1, ..., W_n)` and measurable sample estimators. -/
theorem gaussian_ldp_mean_noninteractive_cvar_lower_bound_fixed {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {σ R Δ α : ℝ} (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1) {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2)) : ℝ) : EReal) ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior Δ) (gaussianMeanObsKernel σ) α ∧
    ∀ (W : (i : Fin n) → Kernel ℝ Z) [∀ i, IsMarkovKernel (W i)],
      (∀ i, IsLocalDPKernel (ε i) (W i)) →
      ∀ (θ_hat : (Fin n → Z) → ℝ), Measurable θ_hat →
        ((Δ ^ 2 * min (1 / 2)
          (1 / (16 * (1 - α)) * Real.exp (-2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2)) : ℝ) :
          EReal) ≤
          noninteractiveEstCVaR (twoPointPrior Δ) (gaussianMeanObsKernel σ) W α θ_hat := by
  have hopt := (gaussian_ldp_mean_optimalLDPEstCVaR_lower_bound_fixed Z hσ hΔ hα hε).trans
    (optimalLDPEstCVaR_le_optimalNoninteractiveEstCVaR ε (twoPointPrior Δ)
      (gaussianMeanObsKernel σ) α)
  exact ⟨hopt, fun W _ hW θ_hat hθ ↦ hopt.trans
    (optimalNoninteractiveEstCVaR_le_noninteractiveEstCVaR _ _ α hW hθ)⟩

/-- Small-privacy (`0 ≤ ε i ≤ 1`) fixed-prior Bayesian CVaR lower bound for Gaussian mean
estimation under sequential `ε`-LDP procedures and measurable transcript estimators. -/
theorem gaussian_ldp_mean_cvar_lower_bound_fixed_simple {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {σ R Δ α : ℝ} (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {θ_hat : Transcript Unit Z n → ℝ} (hθ_hat : Measurable θ_hat) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * (∑ i, ε i ^ 2) / σ ^ 2)) : ℝ) : EReal) ≤
      ldpBayesianCVaR (twoPointPrior Δ) (gaussianRawMeanEnv σ Z n) alg α
        (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  refine le_trans ?_
    (gaussian_ldp_mean_cvar_lower_bound_fixed hσ hΔ hα (fun i ↦ (hε i).1) halg hθ_hat)
  rw [EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (sq_nonneg Δ)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hΛ := cumLDPContraction_le_sixteen_mul_sum_sq hε
  have hmul : 2 * Δ ^ 2 * cumLDPContraction ε ≤ 32 * Δ ^ 2 * ∑ i, ε i ^ 2 := by
    nlinarith [sq_nonneg Δ]
  have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg σ)
  linarith [show -32 * Δ ^ 2 * (∑ i, ε i ^ 2) / σ ^ 2 =
      -(32 * Δ ^ 2 * (∑ i, ε i ^ 2) / σ ^ 2) by ring,
    show -2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2 =
      -(2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2) by ring]

/-- Small-privacy (`0 ≤ ε i ≤ 1`) fixed-prior Bayesian CVaR lower bound for Gaussian mean
estimation on both `optimalLDPEstCVaR` and `optimalNoninteractiveEstCVaR`. -/
theorem gaussian_ldp_mean_optimal_cvar_lower_bound_fixed_simple (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {σ R Δ α : ℝ} (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * (∑ i, ε i ^ 2) / σ ^ 2)) : ℝ) : EReal) ≤
      optimalLDPEstCVaR ε (twoPointPrior Δ) (gaussianRawMeanEnv σ Z n) α ∧
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * (∑ i, ε i ^ 2) / σ ^ 2)) : ℝ) : EReal) ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior Δ) (gaussianMeanObsKernel σ) α := by
  have hseq := le_optimalLDPEstCVaR (Z := Z) fun _ halg _ hθ ↦
    gaussian_ldp_mean_cvar_lower_bound_fixed_simple hσ hΔ hα hε halg hθ
  exact ⟨hseq, hseq.trans (optimalLDPEstCVaR_le_optimalNoninteractiveEstCVaR ε (twoPointPrior Δ)
    (gaussianMeanObsKernel σ) α)⟩

/-- Squared hard-prior separation parameter
`min (R ^ 2) (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α))))`
for Gaussian mean estimation under heterogeneous LDP. -/
noncomputable def gaussianLDPMeanOptSepSq {n : ℕ} (R σ : ℝ) (ε : Fin n → ℝ) (α : ℝ) : ℝ :=
  min (R ^ 2) (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α))))

/-- Unapplied definitional equality for `gaussianLDPMeanOptSepSq`. -/
theorem gaussianLDPMeanOptSepSq_def {n : ℕ} (R σ : ℝ) (ε : Fin n → ℝ) :
    gaussianLDPMeanOptSepSq R σ ε =
      fun α ↦ min (R ^ 2) (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) :=
  by rfl

@[simp, grind =]
theorem gaussianLDPMeanOptSepSq_apply {n : ℕ} (R σ : ℝ) (ε : Fin n → ℝ) (α : ℝ) :
    gaussianLDPMeanOptSepSq R σ ε α =
      min (R ^ 2) (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) := by rfl

/-- Hard-prior separation parameter `√(gaussianLDPMeanOptSepSq R σ ε α)` for Gaussian mean
estimation under heterogeneous LDP. -/
noncomputable def gaussianLDPMeanOptSep {n : ℕ} (R σ : ℝ) (ε : Fin n → ℝ) (α : ℝ) : ℝ :=
  √(gaussianLDPMeanOptSepSq R σ ε α)

/-- Unapplied definitional equality for `gaussianLDPMeanOptSep`. -/
theorem gaussianLDPMeanOptSep_def {n : ℕ} (R σ : ℝ) (ε : Fin n → ℝ) :
    gaussianLDPMeanOptSep R σ ε = fun α ↦ √(gaussianLDPMeanOptSepSq R σ ε α) := by rfl

@[simp, grind =]
theorem gaussianLDPMeanOptSep_apply {n : ℕ} (R σ : ℝ) (ε : Fin n → ℝ) (α : ℝ) :
    gaussianLDPMeanOptSep R σ ε α = √(gaussianLDPMeanOptSepSq R σ ε α) := by rfl

/-- When `0 < R`, `0 < σ`, `0 < cumLDPContraction ε`, `α ∈ (0, 1)`, and `1 - α < 1 / 8`,
`gaussianLDPMeanOptSep R σ ε α` belongs to `Set.Ioc 0 R`. -/
theorem gaussianLDPMeanOptSep_mem_Ioc {n : ℕ} {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {ε : Fin n → ℝ} (hΛ : 0 < cumLDPContraction ε)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    gaussianLDPMeanOptSep R σ ε α ∈ Set.Ioc 0 R := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlog : 0 < Real.log (1 / (8 * (1 - α))) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have hsq_pos : 0 < gaussianLDPMeanOptSepSq R σ ε α := by
    rw [gaussianLDPMeanOptSepSq_apply]; exact lt_min (sq_pos_of_pos hR) (by positivity)
  rw [gaussianLDPMeanOptSep_apply]
  exact ⟨Real.sqrt_pos_of_pos hsq_pos, Real.sqrt_le_iff.mpr ⟨hR.le, min_le_left _ _⟩⟩

/-- Optimized fixed-prior Bayesian CVaR lower bound for Gaussian mean estimation at
`Δ = gaussianLDPMeanOptSep R σ ε α` when `0 < cumLDPContraction ε` and `1 - α < 1 / 8`. -/
theorem gaussian_ldp_mean_cvar_lower_bound_optimized (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {R σ α : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) (hΛ : 0 < cumLDPContraction ε)
    (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    gaussianLDPMeanOptSep R σ ε α ∈ Set.Ioc 0 R ∧
    ((1 / 2 * min (R ^ 2)
      (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) : ℝ) : EReal) ≤
      optimalLDPEstCVaR ε (twoPointPrior (gaussianLDPMeanOptSep R σ ε α))
        (gaussianRawMeanEnv σ Z n) α ∧
    ((1 / 2 * min (R ^ 2)
      (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) : ℝ) : EReal) ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior (gaussianLDPMeanOptSep R σ ε α))
        (gaussianMeanObsKernel σ) α := by
  let Δ := gaussianLDPMeanOptSep R σ ε α
  have hΔ_mem : Δ ∈ Set.Ioc 0 R := gaussianLDPMeanOptSep_mem_Ioc hR hσ hΛ hα hδ
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h8_pos : 0 < 1 / (8 * (1 - α)) := by positivity
  have hsq_nn : 0 ≤ gaussianLDPMeanOptSepSq R σ ε α :=
    le_min (sq_nonneg R) (mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))))
  have hΔ2 : Δ ^ 2 = gaussianLDPMeanOptSepSq R σ ε α := by
    dsimp [Δ]; rw [gaussianLDPMeanOptSep_apply, Real.sq_sqrt hsq_nn]
  have hΔ2_le : Δ ^ 2 ≤ σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α))) := by
    rw [hΔ2, gaussianLDPMeanOptSepSq_apply]; exact min_le_right _ _
  have hexp_arg : 2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2 ≤ Real.log (1 / (8 * (1 - α))) := by
    have hmul : 2 * Δ ^ 2 * cumLDPContraction ε ≤
        2 * (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) *
          cumLDPContraction ε := by nlinarith [hΛ.le]
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg σ)
    rwa [show 2 * (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) *
      cumLDPContraction ε / σ ^ 2 = Real.log (1 / (8 * (1 - α))) by field_simp [hσ.ne', hΛ.ne']]
      at hdiv
  have hexp_ge : 1 / 2 ≤ 1 / (16 * (1 - α)) *
      Real.exp (-2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2) := by
    have hneg : -Real.log (1 / (8 * (1 - α))) ≤ -2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2 := by
      linarith [show -2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2 =
        -(2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2) by ring]
    have he := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log h8_pos, one_div, inv_inv] at he
    have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (16 * (1 - α)))
    rwa [show 1 / (16 * (1 - α)) * (8 * (1 - α)) = 1 / 2 by field_simp [h1α.ne']; ring] at hm
  have hmin : Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-2 * Δ ^ 2 * cumLDPContraction ε / σ ^ 2)) =
      1 / 2 * min (R ^ 2)
        (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) := by
    rw [min_eq_left hexp_ge, hΔ2, gaussianLDPMeanOptSepSq_apply]; ring
  have hseq := gaussian_ldp_mean_optimalLDPEstCVaR_lower_bound_fixed Z hσ hΔ_mem hα hε
  rw [hmin] at hseq
  exact ⟨hΔ_mem, hseq, hseq.trans
    (optimalLDPEstCVaR_le_optimalNoninteractiveEstCVaR ε (twoPointPrior Δ)
      (gaussianMeanObsKernel σ) α)⟩

/-- Sharp rate lower bound `(1 / 128) * min (R ^ 2) (σ ^ 2 * log(1 / (1 - α)) / ∑ i, ε i ^ 2)`
at the balanced separation `gaussianLDPMeanOptSep R σ ε α` when `0 ≤ ε i ≤ 1`,
`0 < cumLDPContraction ε`, and `1 - α ≤ 1 / 64`. -/
theorem gaussian_ldp_mean_cvar_rate_of_le_one_sixtyfourth (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {R σ α : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) (hΛ : 0 < cumLDPContraction ε)
    (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α ≤ 1 / 64) :
    ((1 / 128 * min (R ^ 2) (σ ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) : ℝ) : EReal) ≤
      optimalLDPEstCVaR ε (twoPointPrior (gaussianLDPMeanOptSep R σ ε α))
        (gaussianRawMeanEnv σ Z n) α ∧
    ((1 / 128 * min (R ^ 2) (σ ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) : ℝ) : EReal) ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior (gaussianLDPMeanOptSep R σ ε α))
        (gaussianMeanObsKernel σ) α := by
  have hopt := gaussian_ldp_mean_cvar_lower_bound_optimized Z hR hσ (fun i ↦ (hε i).1) hΛ hα
    (by linarith)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hΛ_le := cumLDPContraction_le_sixteen_mul_sum_sq hε
  have hS_pos : 0 < ∑ i, ε i ^ 2 := by linarith
  set u := 1 / (1 - α)
  have hu_ge : 64 ≤ u := by dsimp [u]; rw [le_div_iff₀ h1α]; linarith
  have hu_pos : 0 < u := by positivity
  have hlog_half : (1 / 2) * Real.log u ≤ Real.log (1 / (8 * (1 - α))) := by
    have heq : 1 / (8 * (1 - α)) = u / 8 := by rw [one_div, mul_inv]; dsimp [u]; ring
    rw [heq]
    have hlog2 := Real.log_le_log hu_pos (by nlinarith : u ≤ (u / 8) ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at hlog2
    linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hbranch : (1 / 64) * (σ ^ 2 * Real.log u / ∑ i, ε i ^ 2) ≤
      σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α))) := by
    calc (1 / 64) * (σ ^ 2 * Real.log u / ∑ i, ε i ^ 2)
        = σ ^ 2 / (2 * (16 * ∑ i, ε i ^ 2)) * ((1 / 2) * Real.log u) := by ring
      _ ≤ σ ^ 2 / (2 * cumLDPContraction ε) * ((1 / 2) * Real.log u) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (sq_nonneg σ)
      _ ≤ σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α))) :=
          mul_le_mul_of_nonneg_left hlog_half (by positivity)
  have hrate : 1 / 128 * min (R ^ 2) (σ ^ 2 * Real.log u / ∑ i, ε i ^ 2) ≤
      1 / 2 * min (R ^ 2) (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) := by
    have h64 : (1 / 64) * min (R ^ 2) (σ ^ 2 * Real.log u / ∑ i, ε i ^ 2) ≤
        min (R ^ 2) (σ ^ 2 / (2 * cumLDPContraction ε) * Real.log (1 / (8 * (1 - α)))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact min_le_min (by nlinarith [sq_nonneg R]) hbranch
    linarith
  have hcoe := EReal.coe_le_coe_iff.mpr hrate
  exact ⟨hcoe.trans hopt.2.1, hcoe.trans hopt.2.2⟩

/-- Unconditional hard-prior existence rate for Gaussian mean estimation across all
`α ∈ Set.Ioo 0 1` when `0 ≤ ε i ≤ 1` and `0 < cumLDPContraction ε`: choosing
`Δ = √(min (R ^ 2) (σ ^ 2 * Real.log (1 / (1 - α)) / (32 * ∑ i, ε i ^ 2))) ∈ Set.Ioc 0 R`
achieves `(1 / 512) * min (R ^ 2) (σ ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2)`. -/
theorem exists_gaussian_ldp_mean_cvar_rate (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {R σ α : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) (hΛ : 0 < cumLDPContraction ε)
    (hα : α ∈ Set.Ioo 0 1) :
    ∃ Δ ∈ Set.Ioc 0 R,
      ((1 / 512 * min (R ^ 2) (σ ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) : ℝ) : EReal) ≤
        optimalLDPEstCVaR ε (twoPointPrior Δ) (gaussianRawMeanEnv σ Z n) α ∧
      ((1 / 512 * min (R ^ 2) (σ ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) : ℝ) : EReal) ≤
        optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior Δ)
          (gaussianMeanObsKernel σ) α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hΛ_le := cumLDPContraction_le_sixteen_mul_sum_sq hε
  set S := ∑ i, ε i ^ 2
  have hS : 0 < S := by linarith
  set L := Real.log (1 / (1 - α))
  have hL : 0 < L := Real.log_pos ((one_lt_div h1α).mpr (by linarith [hα.1]))
  set Δ_sq := min (R ^ 2) (σ ^ 2 * L / (32 * S))
  have hΔ_sq_pos : 0 < Δ_sq := lt_min (sq_pos_of_pos hR) (by positivity)
  set Δ := √Δ_sq
  have hΔ_mem : Δ ∈ Set.Ioc 0 R :=
    ⟨Real.sqrt_pos_of_pos hΔ_sq_pos, Real.sqrt_le_iff.mpr ⟨hR.le, min_le_left _ _⟩⟩
  have hΔ2 : Δ ^ 2 = Δ_sq := Real.sq_sqrt hΔ_sq_pos.le
  have hexp_le : 32 * Δ ^ 2 * S / σ ^ 2 ≤ L := by
    have hle : Δ ^ 2 ≤ σ ^ 2 * L / (32 * S) := by rw [hΔ2]; exact min_le_right _ _
    have hmul : 32 * Δ ^ 2 * S ≤ 32 * (σ ^ 2 * L / (32 * S)) * S := by nlinarith [hS.le]
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg σ)
    rwa [show 32 * (σ ^ 2 * L / (32 * S)) * S / σ ^ 2 = L by field_simp [hσ.ne', hS.ne']] at hdiv
  have hexp_ge : 1 / 16 ≤ 1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * S / σ ^ 2) := by
    have hneg : -L ≤ -32 * Δ ^ 2 * S / σ ^ 2 := by
      linarith [show -32 * Δ ^ 2 * S / σ ^ 2 = -(32 * Δ ^ 2 * S / σ ^ 2) by ring]
    have he := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (1 - α)), one_div, inv_inv] at he
    have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (16 * (1 - α)))
    rwa [show 1 / (16 * (1 - α)) * (1 - α) = 1 / 16 by field_simp [h1α.ne']] at hm
  have hmin_ge : 1 / 16 ≤ min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * S / σ ^ 2)) := le_min (by norm_num) hexp_ge
  have hΔ2_ge : (1 / 32) * min (R ^ 2) (σ ^ 2 * L / S) ≤ Δ ^ 2 := by
    rw [hΔ2, mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min (by nlinarith [sq_nonneg R]) (le_of_eq (by ring))
  have hprod : 1 / 512 * min (R ^ 2) (σ ^ 2 * L / S) ≤
      Δ ^ 2 * min (1 / 2) (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * S / σ ^ 2)) := by
    calc 1 / 512 * min (R ^ 2) (σ ^ 2 * L / S)
        = ((1 / 32) * min (R ^ 2) (σ ^ 2 * L / S)) * (1 / 16) := by ring
      _ ≤ Δ ^ 2 * min (1 / 2) (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * S / σ ^ 2)) :=
          mul_le_mul hΔ2_ge hmin_ge (by norm_num) (sq_nonneg Δ)
  have hsimple := gaussian_ldp_mean_optimal_cvar_lower_bound_fixed_simple Z hσ hΔ_mem hα hε
  have hcoe := EReal.coe_le_coe_iff.mpr hprod
  exact ⟨Δ, hΔ_mem, hcoe.trans hsimple.1, hcoe.trans hsimple.2⟩

/-- Genuine-carrier counterexample near the boundary `α = 7 / 8` (`1 - α = 1 / 8`): on `R = 1`,
`σ = 1`, `n = 1`, `Z = Bool`, and `ε = fun _ ↦ 1`, no positive universal constant `c > 0` makes
the balanced separation `gaussianLDPMeanOptSep 1 1 ε α` alone sustain a lower bound of the form
`c * min (R ^ 2) (σ ^ 2 * log(1 / (1 - α)) / ∑ i, ε i ^ 2)` across all `1 - α < 1 / 8`, because
`gaussianLDPMeanOptSep 1 1 ε α → 0` as `α → (7 / 8)⁺` while the zero estimator achieves risk at
most `Δ ^ 2`. -/
theorem gaussianLDPMeanOptSep_not_uniform_rate_on_lt_one_eighth :
    let ε : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i, 0 ≤ ε i ∧ ε i ≤ 1) ∧ 0 < cumLDPContraction ε ∧
    ∀ c > (0 : ℝ), ∃ α ∈ Set.Ioo (0 : ℝ) 1, 1 - α < 1 / 8 ∧
      optimalLDPEstCVaR ε (twoPointPrior (gaussianLDPMeanOptSep 1 1 ε α))
        (gaussianRawMeanEnv 1 Bool 1) α <
        ((c * min (1 ^ 2) (1 ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) : ℝ) : EReal) ∧
      optimalNoninteractiveEstCVaR (Z := Bool) ε
        (twoPointPrior (gaussianLDPMeanOptSep 1 1 ε α)) (gaussianMeanObsKernel 1) α <
        ((c * min (1 ^ 2) (1 ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) : ℝ) : EReal) := by
  intro ε
  have hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hΛ : 0 < cumLDPContraction ε := cumLDPContraction_pos_iff.mpr ⟨0, one_ne_zero⟩
  refine ⟨hε, hΛ, fun c hc ↦ ?_⟩
  set m₀ := min (1 : ℝ) (Real.log 8)
  have hm₀ : 0 < m₀ := lt_min zero_lt_one (Real.log_pos (by norm_num))
  set t := min (1 : ℝ) (cumLDPContraction ε * (c * m₀))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le : t ≤ cumLDPContraction ε * (c * m₀) := min_le_right _ _
  set α := 1 - (1 / 8 : ℝ) * Real.exp (-t)
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt_one : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1α_eq : 1 - α = (1 / 8 : ℝ) * Real.exp (-t) := by dsimp [α]; ring
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hδ : 1 - α < 1 / 8 := by linarith
  let Δ := gaussianLDPMeanOptSep 1 1 ε α
  have hlog_eq : Real.log (1 / (8 * (1 - α))) = t := by
    have harg : 1 / (8 * (1 - α)) = Real.exp t := by
      rw [h1α_eq, show (8 : ℝ) * ((1 / 8 : ℝ) * Real.exp (-t)) = Real.exp (-t) by ring,
        one_div, ← Real.exp_neg, neg_neg]
    rw [harg, Real.log_exp]
  have hsq_nn : 0 ≤ gaussianLDPMeanOptSepSq 1 1 ε α := by
    rw [gaussianLDPMeanOptSepSq_apply, hlog_eq]; exact le_min (by norm_num) (by positivity)
  have hΔ2_lt : Δ ^ 2 < c * m₀ := by
    dsimp [Δ]
    rw [gaussianLDPMeanOptSep_apply, Real.sq_sqrt hsq_nn, gaussianLDPMeanOptSepSq_apply, hlog_eq]
    calc min (1 ^ 2) (1 ^ 2 / (2 * cumLDPContraction ε) * t)
        ≤ 1 ^ 2 / (2 * cumLDPContraction ε) * t := min_le_right _ _
      _ ≤ 1 ^ 2 / (2 * cumLDPContraction ε) * (cumLDPContraction ε * (c * m₀)) :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = (c * m₀) / 2 := by field_simp [hΛ.ne']
      _ < c * m₀ := by linarith [mul_pos hc hm₀]
  have hrate_ge : c * m₀ ≤ c * min (1 ^ 2) (1 ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) := by
    rw [show (∑ i : Fin 1, ε i ^ 2) = 1 by simp [ε], one_pow, one_mul, div_one]
    refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hc.le
    exact (Real.log_lt_log (by norm_num)
      ((lt_div_iff₀ (sub_pos.mpr hα_mem.2)).mpr (by linarith))).le
  let W₀ : (i : Fin 1) → Kernel ℝ Bool := fun _ ↦ Kernel.const ℝ (Measure.dirac false)
  have hW₀ : ∀ i, IsLocalDPKernel (ε i) (W₀ i) :=
    fun i ↦ isLocalDPKernel_const (hε i).1 (Measure.dirac false)
  have hzero_ub :
      noninteractiveEstCVaR (twoPointPrior Δ) (gaussianMeanObsKernel 1) W₀ α (fun _ ↦ 0) ≤
        ((Δ ^ 2 : ℝ) : EReal) := by
    rw [noninteractiveEstCVaR_apply, cvarEReal_apply]
    refine iInf_le_of_le (Δ ^ 2) ?_
    rw [cvarERealObj_apply]
    have hmeas : Measurable (fun q : ℝ × (Fin 1 → Bool) ↦
        ENNReal.ofReal (max (((0 : ℝ) - q.1) ^ 2 - Δ ^ 2) 0)) := by fun_prop
    have hlin : ∫⁻ q, ENNReal.ofReal (max (((0 : ℝ) - q.1) ^ 2 - Δ ^ 2) 0)
        ∂((twoPointPrior Δ) ⊗ₘ noninteractiveSampleKernel (gaussianMeanObsKernel 1) W₀) = 0 := by
      rw [Measure.lintegral_compProd hmeas, lintegral_twoPointPrior Δ]; simp
    rw [hlin, mul_zero, EReal.coe_ennreal_zero, add_zero]
  have hni_lt :
      optimalNoninteractiveEstCVaR (Z := Bool) ε (twoPointPrior Δ) (gaussianMeanObsKernel 1) α <
        ((c * min (1 ^ 2) (1 ^ 2 * Real.log (1 / (1 - α)) / ∑ i, ε i ^ 2) : ℝ) : EReal) :=
    lt_of_le_of_lt
      ((optimalNoninteractiveEstCVaR_le_noninteractiveEstCVaR _ _ α hW₀ measurable_const).trans
        hzero_ub)
      (EReal.coe_lt_coe_iff.mpr (hΔ2_lt.trans_le hrate_ge))
  exact ⟨α, hα_mem, hδ, lt_of_le_of_lt
    (optimalLDPEstCVaR_le_optimalNoninteractiveEstCVaR ε (twoPointPrior Δ)
      (gaussianMeanObsKernel 1) α) hni_lt, hni_lt⟩

/-- Zero-contraction (`cumLDPContraction ε = 0`) boundary case for Gaussian mean estimation:
every coordinate satisfies `ε i = 0`, and at `Δ = R` the fixed-prior Bayesian CVaR is at least
`R ^ 2 * min (1 / 2) (1 / (16 * (1 - α)))`. -/
theorem gaussian_ldp_mean_cvar_lower_bound_zero_contraction (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {R σ α : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo 0 1) {ε : Fin n → ℝ} (hΛ0 : cumLDPContraction ε = 0) :
    (∀ i, ε i = 0) ∧
    ((R ^ 2 * min (1 / 2) (1 / (16 * (1 - α))) : ℝ) : EReal) ≤
      optimalLDPEstCVaR ε (twoPointPrior R) (gaussianRawMeanEnv σ Z n) α ∧
    ((R ^ 2 * min (1 / 2) (1 / (16 * (1 - α))) : ℝ) : EReal) ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior R) (gaussianMeanObsKernel σ) α := by
  have hε0 : ∀ i, ε i = 0 := cumLDPContraction_eq_zero_iff.mp hΛ0
  have hseq := gaussian_ldp_mean_optimalLDPEstCVaR_lower_bound_fixed Z hσ
    (⟨hR, le_rfl⟩ : R ∈ Set.Ioc 0 R) hα (fun i ↦ (hε0 i).ge)
  rw [show -2 * R ^ 2 * cumLDPContraction ε / σ ^ 2 = 0 by rw [hΛ0]; ring,
    Real.exp_zero, mul_one] at hseq
  exact ⟨hε0, hseq, hseq.trans
    (optimalLDPEstCVaR_le_optimalNoninteractiveEstCVaR ε (twoPointPrior R)
      (gaussianMeanObsKernel σ) α)⟩

/-! ### 3. Bounded Mean Estimation under Heterogeneous LDP -/

/-- Exact total-variation distance
`tvDist (rademacherSignMeasure Δ) (rademacherSignMeasure (-Δ)) / 2 = Δ`
between the two Rademacher distributions on `{-1, +1}` with means `±Δ` for `Δ ∈ [0, 1]`. -/
theorem tvDist_div_two_rademacherSignMeasure {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) 1) :
    tvDist (rademacherSignMeasure Δ) (rademacherSignMeasure (-Δ)) / 2 = Δ := by
  set Ppos := rademacherSignMeasure Δ
  set Pneg := rademacherSignMeasure (-Δ)
  let _ : IsProbabilityMeasure Ppos :=
    isProbabilityMeasure_rademacherSignMeasure ⟨by linarith [hΔ.1], hΔ.2⟩
  let _ : IsProbabilityMeasure Pneg :=
    isProbabilityMeasure_rademacherSignMeasure ⟨by linarith [hΔ.2], by linarith [hΔ.1]⟩
  have hmass : Ppos Set.univ = Pneg Set.univ := by rw [measure_univ, measure_univ]
  have hsplit : ENNReal.ofReal ((1 + Δ) / 2) =
      ENNReal.ofReal ((1 - Δ) / 2) + ENNReal.ofReal Δ := by
    rw [← ENNReal.ofReal_add (by linarith [hΔ.2]) hΔ.1]; congr 1; ring
  have hetv_le : etvDist Ppos Pneg ≤ 2 * ENNReal.ofReal Δ := by
    rw [etvDist_le_two_mul_iff hmass]
    intro A hA
    rw [rademacherSignMeasure_apply Δ hA, rademacherSignMeasure_apply (-Δ) hA]
    have hterm1 : ENNReal.ofReal ((1 + Δ) / 2) * A.indicator 1 1 ≤
        ENNReal.ofReal ((1 - Δ) / 2) * A.indicator 1 1 + ENNReal.ofReal Δ := by
      by_cases h1A : (1 : ℝ) ∈ A
      · simp [Set.indicator_of_mem h1A, hsplit]
      · simp [Set.indicator_of_notMem h1A]
    have hterm2 : ENNReal.ofReal ((1 - Δ) / 2) * A.indicator 1 (-1) ≤
        ENNReal.ofReal ((1 - -Δ) / 2) * A.indicator 1 (-1) :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith [hΔ.1])) bot_le
    calc ENNReal.ofReal ((1 + Δ) / 2) * A.indicator 1 1 +
            ENNReal.ofReal ((1 - Δ) / 2) * A.indicator 1 (-1)
        ≤ (ENNReal.ofReal ((1 - Δ) / 2) * A.indicator 1 1 + ENNReal.ofReal Δ) +
            ENNReal.ofReal ((1 - -Δ) / 2) * A.indicator 1 (-1) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal ((1 + -Δ) / 2) * A.indicator 1 1 +
            ENNReal.ofReal ((1 - -Δ) / 2) * A.indicator 1 (-1) + ENNReal.ofReal Δ := by
          rw [show (1 + -Δ) / 2 = (1 - Δ) / 2 by ring, add_right_comm]
  have hetv_ge : 2 * ENNReal.ofReal Δ ≤ etvDist Ppos Pneg := by
    rw [etvDist_eq_two_mul_iSup_sub hmass]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    refine le_iSup₂_of_le ({1} : Set ℝ) (MeasurableSet.singleton 1) ?_
    have hPpos : Ppos {1} = ENNReal.ofReal ((1 + Δ) / 2) := by
      rw [rademacherSignMeasure_apply Δ (MeasurableSet.singleton 1)]
      simp [show (-1 : ℝ) ≠ 1 by norm_num]
    have hPneg : Pneg {1} = ENNReal.ofReal ((1 - Δ) / 2) := by
      rw [rademacherSignMeasure_apply (-Δ) (MeasurableSet.singleton 1),
        show (1 + -Δ) / 2 = (1 - Δ) / 2 by ring]
      simp [show (-1 : ℝ) ≠ 1 by norm_num]
    rw [hPpos, hPneg, hsplit, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have hetv_eq : etvDist Ppos Pneg = ENNReal.ofReal (2 * Δ) := by
    rw [← show (2 : ℝ≥0∞) * ENNReal.ofReal Δ = ENNReal.ofReal (2 * Δ) by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]]
    exact le_antisymm hetv_le hetv_ge
  rw [← ofReal_tvDist Ppos Pneg] at hetv_eq
  have htv_eq := congrArg ENNReal.toReal hetv_eq
  rw [ENNReal.toReal_ofReal tvDist_nonneg, ENNReal.toReal_ofReal (by linarith [hΔ.1])] at htv_eq
  linarith

/-- Symmetric exact Rademacher total-variation formula
`tvDist (rademacherSignMeasure (-Δ)) (rademacherSignMeasure Δ) / 2 = Δ` for `Δ ∈ [0, 1]`. -/
theorem tvDist_div_two_rademacherSignMeasure_neg {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) 1) :
    tvDist (rademacherSignMeasure (-Δ)) (rademacherSignMeasure Δ) / 2 = Δ := by
  rw [tvDist_comm]; exact tvDist_div_two_rademacherSignMeasure hΔ

/-- Roundwise exact raw total-variation distance `= Δ` between `±Δ` in `boundedRawMeanEnv Z n`
for `Δ ∈ [0, 1]`. -/
theorem rawObsTV_boundedRawMeanEnv_eq {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (h : History Unit Z i.1) (a : Unit) :
    rawObsTV (boundedRawMeanEnv Z n) (-Δ) Δ i h a = Δ := by
  rw [rawObsTV_apply,
    boundedRawMeanEnv_rawObsKernel_apply_of_mem_Icc Z n i (-Δ, (h, a))
      ⟨by linarith [hΔ.2], by linarith [hΔ.1]⟩,
    boundedRawMeanEnv_rawObsKernel_apply_of_mem_Icc Z n i (Δ, (h, a)) ⟨by linarith [hΔ.1], hΔ.2⟩]
  exact tvDist_div_two_rademacherSignMeasure_neg hΔ

/-- Released transcript KL divergence bound `Δ ^ 2 * cumLDPContraction ε` between `-Δ` and `Δ`
in `boundedRawMeanEnv Z n` for `Δ ∈ [0, 1]`. -/
theorem klDiv_ldpTranscriptLaw_boundedRawMeanEnv_le {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (ldpTranscriptLaw (boundedRawMeanEnv Z n) alg (-Δ))
      (ldpTranscriptLaw (boundedRawMeanEnv Z n) alg Δ) ≤
      ENNReal.ofReal (Δ ^ 2 * cumLDPContraction ε) := by
  exact klDiv_ldpTranscriptLaw_le_of_rawObsTV_sq hε (boundedRawMeanEnv Z n) halg fun i hist a ↦
    le_of_eq (by rw [rawObsTV_boundedRawMeanEnv_eq hΔ i hist a])

/-- Prior-averaged reverse-KL budget `Δ ^ 2 * cumLDPContraction ε / 2` under `twoPointPrior Δ`
in `boundedRawMeanEnv Z n` for `Δ ∈ [0, 1]`. -/
theorem lintegral_klDiv_twoPointPrior_boundedRawMeanEnv_le {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ θ, klDiv (ldpTranscriptLaw (boundedRawMeanEnv Z n) alg (-Δ))
        (ldpTranscriptLaw (boundedRawMeanEnv Z n) alg θ) ∂(twoPointPrior Δ) ≤
      ENNReal.ofReal (Δ ^ 2 * cumLDPContraction ε / 2) := by
  exact lintegral_klDiv_twoPointPrior_le_of_klDiv (boundedRawMeanEnv Z n) alg
    (klDiv_ldpTranscriptLaw_boundedRawMeanEnv_le hε halg hΔ)

/-- General cumulative-contraction fixed-prior Bayesian CVaR lower bound for bounded Rademacher
mean estimation (`Δ ∈ (0, 1]`, `0 ≤ ε i`). -/
theorem bounded_ldp_mean_cvar_lower_bound_fixed_contraction {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {Δ α : ℝ}
    (hΔ : Δ ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo 0 1) {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {θ_hat : Transcript Unit Z n → ℝ} (hθ_hat : Measurable θ_hat) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-2 * Δ ^ 2 * cumLDPContraction ε)) : ℝ) : EReal) ≤
      ldpBayesianCVaR (twoPointPrior Δ) (boundedRawMeanEnv Z n) alg α
        (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  have h := twoPoint_ldp_cvar_lower_bound_of_klDiv (boundedRawMeanEnv Z n) alg hΔ.1 hα
    (mul_nonneg (sq_nonneg Δ) (cumLDPContraction_nonneg ε))
    (klDiv_ldpTranscriptLaw_boundedRawMeanEnv_le hε halg ⟨hΔ.1.le, hΔ.2⟩) hθ_hat
  rwa [show -2 * (Δ ^ 2 * cumLDPContraction ε) = -2 * Δ ^ 2 * cumLDPContraction ε by ring] at h

/-- Small-privacy (`0 ≤ ε i ≤ 1`) fixed-prior Bayesian CVaR lower bound for bounded Rademacher
mean estimation under sequential `ε`-LDP procedures and measurable transcript estimators. -/
theorem bounded_ldp_mean_cvar_lower_bound_fixed_of_nonneg {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {Δ α : ℝ}
    (hΔ : Δ ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1)
    {alg : LDPProcedure Unit ℝ Z n} (halg : IsSequentialLDP ε alg)
    {θ_hat : Transcript Unit Z n → ℝ} (hθ_hat : Measurable θ_hat) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
      ldpBayesianCVaR (twoPointPrior Δ) (boundedRawMeanEnv Z n) alg α
        (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  refine le_trans ?_
    (bounded_ldp_mean_cvar_lower_bound_fixed_contraction hΔ hα (fun i ↦ (hε i).1) halg hθ_hat)
  rw [EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (sq_nonneg Δ)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hΛ := cumLDPContraction_le_sixteen_mul_sum_sq hε
  nlinarith [sq_nonneg Δ]

/-- Fixed-prior Bayesian CVaR lower bound for bounded Rademacher mean estimation under
heterogeneous `0 < ε i ≤ 1` (`Δ ∈ (0, 1]`), simultaneously lower-bounding `optimalLDPEstCVaR`,
`optimalNoninteractiveEstCVaR`, and every feasible noninteractive estimator. -/
theorem bounded_ldp_mean_cvar_lower_bound_fixed {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} {Δ α : ℝ}
    (hΔ : Δ ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) :
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
      optimalLDPEstCVaR ε (twoPointPrior Δ) (boundedRawMeanEnv Z n) α ∧
    ((Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior Δ) boundedMeanObsKernel α ∧
    ∀ (W : (i : Fin n) → Kernel ℝ Z) [∀ i, IsMarkovKernel (W i)],
      (∀ i, IsLocalDPKernel (ε i) (W i)) →
      ∀ (θ_hat : (Fin n → Z) → ℝ), Measurable θ_hat →
        ((Δ ^ 2 * min (1 / 2)
          (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
          noninteractiveEstCVaR (twoPointPrior Δ) boundedMeanObsKernel W α θ_hat := by
  have hε_nn : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1 := fun i ↦ ⟨(hε i).1.le, (hε i).2⟩
  have hseq := le_optimalLDPEstCVaR (Z := Z) fun _ halg _ hθ ↦
    bounded_ldp_mean_cvar_lower_bound_fixed_of_nonneg hΔ hα hε_nn halg hθ
  have hni := hseq.trans (optimalLDPEstCVaR_le_optimalNoninteractiveEstCVaR ε (twoPointPrior Δ)
    boundedMeanObsKernel α)
  exact ⟨hseq, hni, fun W _ hW θ_hat hθ ↦ hni.trans
    (optimalNoninteractiveEstCVaR_le_noninteractiveEstCVaR _ _ α hW hθ)⟩

/-- Squared hard-prior separation parameter
`min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2))` for bounded mean estimation under
heterogeneous LDP. -/
noncomputable def boundedLDPMeanOptSepSq {n : ℕ} (ε : Fin n → ℝ) (α : ℝ) : ℝ :=
  min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i : Fin n, ε i ^ 2))

/-- Unapplied definitional equality for `boundedLDPMeanOptSepSq`. -/
theorem boundedLDPMeanOptSepSq_def {n : ℕ} (ε : Fin n → ℝ) :
    boundedLDPMeanOptSepSq ε =
      fun α ↦ min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i : Fin n, ε i ^ 2)) := by rfl

@[simp, grind =]
theorem boundedLDPMeanOptSepSq_apply {n : ℕ} (ε : Fin n → ℝ) (α : ℝ) :
    boundedLDPMeanOptSepSq ε α =
      min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i : Fin n, ε i ^ 2)) := by rfl

/-- Hard-prior separation parameter `√(boundedLDPMeanOptSepSq ε α)` for bounded mean estimation
under heterogeneous LDP. -/
noncomputable def boundedLDPMeanOptSep {n : ℕ} (ε : Fin n → ℝ) (α : ℝ) : ℝ :=
  √(boundedLDPMeanOptSepSq ε α)

/-- Unapplied definitional equality for `boundedLDPMeanOptSep`. -/
theorem boundedLDPMeanOptSep_def {n : ℕ} (ε : Fin n → ℝ) :
    boundedLDPMeanOptSep ε = fun α ↦ √(boundedLDPMeanOptSepSq ε α) := by rfl

@[simp, grind =]
theorem boundedLDPMeanOptSep_apply {n : ℕ} (ε : Fin n → ℝ) (α : ℝ) :
    boundedLDPMeanOptSep ε α = √(boundedLDPMeanOptSepSq ε α) := by rfl

/-- When `0 < n`, `0 < ε i`, `α ∈ (0, 1)`, and `1 - α < 1 / 8`, `boundedLDPMeanOptSep ε α`
belongs to `Set.Ioc 0 1`. -/
theorem boundedLDPMeanOptSep_mem_Ioc {n : ℕ} (hn : 0 < n) {ε : Fin n → ℝ}
    (hε : ∀ i, 0 < ε i) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    boundedLDPMeanOptSep ε α ∈ Set.Ioc (0 : ℝ) 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlog : 0 < Real.log (1 / (8 * (1 - α))) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  let i₀ : Fin n := ⟨0, hn⟩
  have hS : 0 < ∑ i : Fin n, ε i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (hε i₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ε i)) (Finset.mem_univ i₀))
  have hsq_pos : 0 < boundedLDPMeanOptSepSq ε α := by
    rw [boundedLDPMeanOptSepSq_apply]; exact lt_min zero_lt_one (by positivity)
  rw [boundedLDPMeanOptSep_apply]
  exact ⟨Real.sqrt_pos_of_pos hsq_pos, Real.sqrt_le_one.mpr (min_le_left _ _)⟩

/-- Optimized hard-prior Bayesian CVaR lower bound for bounded Rademacher mean estimation at
`Δ = boundedLDPMeanOptSep ε α` for `0 < n`, `0 < ε i ≤ 1`, `α ∈ (0, 1)`, and `1 - α < 1 / 8`. -/
theorem bounded_ldp_mean_cvar_lower_bound_optimized (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} (hn : 0 < n)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    boundedLDPMeanOptSep ε α ∈ Set.Ioc (0 : ℝ) 1 ∧
    ((1 / 2 * min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
      optimalLDPEstCVaR ε (twoPointPrior (boundedLDPMeanOptSep ε α)) (boundedRawMeanEnv Z n) α ∧
    ((1 / 2 * min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
      optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior (boundedLDPMeanOptSep ε α))
        boundedMeanObsKernel α := by
  let Δ := boundedLDPMeanOptSep ε α
  have hΔ_mem : Δ ∈ Set.Ioc (0 : ℝ) 1 :=
    boundedLDPMeanOptSep_mem_Ioc hn (fun i ↦ (hε i).1) hα hδ
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let i₀ : Fin n := ⟨0, hn⟩
  have hS : 0 < ∑ i : Fin n, ε i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (hε i₀).1)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ε i)) (Finset.mem_univ i₀))
  have hsq_nn : 0 ≤ boundedLDPMeanOptSepSq ε α :=
    le_min zero_le_one (div_nonneg
      (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))) (by positivity))
  have hΔ2 : Δ ^ 2 = boundedLDPMeanOptSepSq ε α := by
    dsimp [Δ]; rw [boundedLDPMeanOptSep_apply, Real.sq_sqrt hsq_nn]
  have hexp_le : 32 * Δ ^ 2 * ∑ i, ε i ^ 2 ≤ Real.log (1 / (8 * (1 - α))) := by
    have hle : Δ ^ 2 ≤ Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2) := by
      rw [hΔ2, boundedLDPMeanOptSepSq_apply]; exact min_le_right _ _
    have hmul : 32 * Δ ^ 2 * ∑ i, ε i ^ 2 ≤
        32 * (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2)) * ∑ i, ε i ^ 2 := by
      nlinarith [hS.le]
    rwa [show 32 * (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2)) * ∑ i, ε i ^ 2 =
      Real.log (1 / (8 * (1 - α))) by field_simp [hS.ne']] at hmul
  have hexp_ge : 1 / 2 ≤ 1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * ∑ i, ε i ^ 2) := by
    have hneg : -Real.log (1 / (8 * (1 - α))) ≤ -32 * Δ ^ 2 * ∑ i, ε i ^ 2 := by linarith
    have he := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (8 * (1 - α))), one_div,
      inv_inv] at he
    have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (16 * (1 - α)))
    rwa [show 1 / (16 * (1 - α)) * (8 * (1 - α)) = 1 / 2 by field_simp [h1α.ne']; ring] at hm
  have hmin : Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-32 * Δ ^ 2 * ∑ i, ε i ^ 2)) =
      1 / 2 * min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2)) := by
    rw [min_eq_left hexp_ge, hΔ2, boundedLDPMeanOptSepSq_apply]; ring
  have hfixed := bounded_ldp_mean_cvar_lower_bound_fixed (Z := Z) hΔ_mem hα hε
  rw [hmin] at hfixed
  exact ⟨hΔ_mem, hfixed.1, hfixed.2.1⟩

/-- Existential hard-prior rate formulation for bounded Rademacher mean estimation under
heterogeneous `0 < ε i ≤ 1` when `1 - α < 1 / 8`. -/
theorem exists_bounded_ldp_mean_cvar_rate (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {n : ℕ} (hn : 0 < n)
    {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    ∃ Δ ∈ Set.Ioc (0 : ℝ) 1,
      ((1 / 2 * min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
        optimalLDPEstCVaR ε (twoPointPrior Δ) (boundedRawMeanEnv Z n) α ∧
      ((1 / 2 * min 1 (Real.log (1 / (8 * (1 - α))) / (32 * ∑ i, ε i ^ 2)) : ℝ) : EReal) ≤
        optimalNoninteractiveEstCVaR (Z := Z) ε (twoPointPrior Δ) boundedMeanObsKernel α := by
  have h := bounded_ldp_mean_cvar_lower_bound_optimized Z hn hε hα hδ
  exact ⟨boundedLDPMeanOptSep ε α, h.1, h.2.1, h.2.2⟩

end Papers.arxiv_2610_28153
