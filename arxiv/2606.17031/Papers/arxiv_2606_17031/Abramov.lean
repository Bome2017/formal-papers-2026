module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17031.SkyscraperEquiv
public import Papers.arxiv_2606_17031.InducedGap
public import Papers.arxiv_2606_17031.RenewalPotential
public import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Abramov's Entropy Formula and Kac–Abramov Equivalence for $S$-Gap Shifts

Formalization of Abramov's entropy identity and the full Kac–Abramov inducing correspondence in
Section 2 (`\label{lem:kac-abramov}`, `\eqref{eq:induced-integral}`) of Farhod Haydarov, Shirali
Kadyrov, Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for
renewal-type potentials on $S$-gap shifts* (`arXiv:2606.17031`).

## Main declarations
- `kolmogorovSinaiEntropy_towerLift`: Abramov's entropy formula
  $h_{L(\nu)}(\sigma) = h_\nu(\sigma) / \int \tau\,d\nu$ for any shift-invariant probability
  measure $\nu$ on $Y_S$ with integrable return time $\tau$.
- `kac_abramov_forward`: forward Kac–Abramov correspondence from $\mu \in \mathcal{M}_\sigma(X_S)$
  with $\mu(\{0^\infty\}) = 0$ to its induced measure $\nu = \pi_*^{-1}(\mu|_{[1]} / \mu([1]))$
  (`\label{lem:kac-abramov}`, `\eqref{eq:induced-integral}`).
- `kac_abramov_converse`: converse Kac–Abramov correspondence from $\nu \in \mathcal{M}_\sigma(Y_S)$
  with $\int \tau\,d\nu < \infty$ to $\mu = L(\nu) \in \mathcal{M}_\sigma(X_S)$ with
  $\mu(\{0^\infty\}) = 0$ and $\mu([1]) = (\int \tau\,d\nu)^{-1}$ (`\label{lem:kac-abramov}`).

## Source correspondence
Corresponds to `main.tex`, Section 2 (`\label{lem:kac-abramov}`,
`\eqref{eq:induced-integral}`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal symmDiff

namespace Papers.arxiv_2606_17031

/-! ### Capped return-time partitions and conditional-entropy chain rules -/

private lemma measureReal_le_one_prob {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X) : μ.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

private def capReturnTime (S : Set ℕ) (M : ℕ) (y : RenewalSpace S) : Fin (M + 2) :=
  ⟨min (returnTime S y) (M + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private lemma measurable_capReturnTime (S : Set ℕ) (M : ℕ) :
    Measurable (capReturnTime S M) := by
  refine measurable_to_countable' fun i => ?_
  by_cases hi : i.1 < M + 1
  · have heq : capReturnTime S M ⁻¹' {i} = {y | returnTime S y = i.1} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, capReturnTime, Fin.ext_iff,
        Set.mem_ofPred_eq]; omega
    exact heq ▸ measurable_returnTime S (measurableSet_singleton i.1)
  · have hi_eq : i.1 = M + 1 := by omega
    have heq : capReturnTime S M ⁻¹' {i} = {y | M < returnTime S y} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, capReturnTime, Fin.ext_iff, hi_eq,
        Set.mem_ofPred_eq]; omega
    exact heq ▸ measurableSet_lt measurable_const (measurable_returnTime S)

private def capReturnPart (S : Set ℕ) (M : ℕ) :
    Finpartition (Set.univ : Set (RenewalSpace S)) :=
  Finpartition.ofFibers (capReturnTime S M)

private lemma measurableSet_of_mem_capReturnPart (S : Set ℕ) (M : ℕ) :
    ∀ E ∈ (capReturnPart S M).parts, MeasurableSet E := by
  intro E hE; obtain ⟨_, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE
  exact measurable_capReturnTime S M (measurableSet_singleton _)

private lemma skyPartIndex_capReturnPart_eq_iff (S : Set ℕ) (M : ℕ)
    (y₁ y₂ : RenewalSpace S) :
    skyPartIndex (capReturnPart S M) y₁ = skyPartIndex (capReturnPart S M) y₂ ↔
      capReturnTime S M y₁ = capReturnTime S M y₂ := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Finpartition.mem_ofFibers_parts.mp
      (skyPartIndex (capReturnPart S M) y₁).2
    have h1 : y₁ ∈ (skyPartIndex (capReturnPart S M) y₁).1 := mem_skyPartIndex _ y₁
    have h2 : y₂ ∈ (skyPartIndex (capReturnPart S M) y₁).1 := by
      rw [h]; exact mem_skyPartIndex _ y₂
    rw [← hu] at h1 h2
    exact h1.trans h2.symm
  · intro h
    have hmem : capReturnTime S M ⁻¹' {capReturnTime S M y₁} ∈ (capReturnPart S M).parts :=
      Finpartition.mem_ofFibers_parts.mpr ⟨y₁, rfl⟩
    rw [(skyPartIndex_eq_iff _ y₁ ⟨_, hmem⟩).mpr rfl,
      (skyPartIndex_eq_iff _ y₂ ⟨_, hmem⟩).mpr h.symm]

private lemma capReturnPart_anti (S : Set ℕ) {M r : ℕ} (hMr : M ≤ r) :
    capReturnPart S r ≤ capReturnPart S M := by
  intro A hA
  obtain ⟨y₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
  refine ⟨capReturnTime S M ⁻¹' {capReturnTime S M y₀},
    Finpartition.mem_ofFibers_parts.mpr ⟨y₀, rfl⟩, fun y hy => ?_⟩
  have h' : min (returnTime S y) (r + 1) = min (returnTime S y₀) (r + 1) :=
    congrArg Fin.val hy
  exact Fin.ext (by change min (returnTime S y) (M + 1) = min (returnTime S y₀) (M + 1); omega)

private lemma condPartitionEntropy_chain {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P Q R : Finpartition (Set.univ : Set X)) :
    condPartitionEntropy μ (P ⊓ Q) R =
      condPartitionEntropy μ P R + condPartitionEntropy μ Q (P ⊓ R) := by
  have heq : P ⊓ Q ⊓ R = Q ⊓ (P ⊓ R) := by ac_rfl
  rw [condPartitionEntropy_def, condPartitionEntropy_def, condPartitionEntropy_def, heq]
  ring

private lemma dynamicalPartitionEntropy_anti {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {T : X → X} (hT : Measurable T)
    {P Q : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hPQ : P ≤ Q) :
    dynamicalPartitionEntropy T μ Q ≤ dynamicalPartitionEntropy T μ P := by
  have hd_le (n : ℕ) : P.dynamicalRefinement T n ≤ Q.dynamicalRefinement T n := by
    induction n with
    | zero => simp [Finpartition.dynamicalRefinement_zero]
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
      exact inf_le_inf hPQ (Finpartition.preimage_mono ih T)
  have hbdd_Q : BddBelow ((fun n : ℕ =>
      partitionEntropy μ (Q.dynamicalRefinement T n) / (n : ℝ)) '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)
  have hne_P : ((fun n : ℕ =>
      partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)) '' Set.Ici 1).Nonempty :=
    ⟨_, 1, le_refl (1 : ℕ), rfl⟩
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
  refine le_csInf hne_P ?_
  rintro _ ⟨n, hn, rfl⟩
  exact le_trans (csInf_le hbdd_Q ⟨n, hn, rfl⟩)
    (div_le_div_of_nonneg_right
      (partitionEntropy_anti (fun _ => P.measurableSet_of_mem_dynamicalRefinement hP hT n)
        (hd_le n)) (Nat.cast_nonneg n))

private lemma dynamicalPartitionEntropy_le_condPartitionEntropy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (r : ℕ) :
    dynamicalPartitionEntropy T μ P ≤
      condPartitionEntropy μ P ((P.dynamicalRefinement T r).preimage T) := by
  have hanti : Antitone (fun n : ℕ =>
      condPartitionEntropy μ P ((P.dynamicalRefinement T n).preimage T)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have href : (P.dynamicalRefinement T (n + 1)).preimage T ≤
        (P.dynamicalRefinement T n).preimage T := by
      rw [P.dynamicalRefinement_add T n 1]
      exact Finpartition.preimage_mono inf_le_left T
    exact condPartitionEntropy_mono_right hP
      (fun _ => Finpartition.measurableSet_of_mem_preimage
        (fun _ => P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable (n + 1))
        hT.measurable) href
  exact le_of_tendsto (Dynamics.tendsto_condPartitionEntropy_dynamicalRefinement hT hP)
    ((eventually_ge_atTop r).mono fun n hn => hanti hn)

/-! ### Finiteness of Shannon and KS entropy under integrable return time -/

private lemma negMulLog_le_mul_add_two_inv_pow (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    Real.negMulLog p ≤ p * ((k : ℝ) * Real.log 2) + (2⁻¹ : ℝ) ^ k := by
  rcases eq_or_lt_of_le hp with rfl | hpos
  · simp
  · have hq_pos : 0 < (2⁻¹ : ℝ) ^ k := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hpos)
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne', Real.log_div hq_pos.ne' hpos.ne',
      Real.log_pow, Real.log_inv] at hmul
    rw [Real.negMulLog]
    linarith

private lemma summable_negMulLog_returnTime {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    Summable (fun k : ℕ => Real.negMulLog (ν.real {y | returnTime S y = k})) := by
  let a : ℕ → ℝ := fun k => ν.real {y | returnTime S y = k}
  have ha_sum : Summable (fun k : ℕ => a k * (k : ℝ)) := by
    have hlint : (∑' k : ℕ, ENNReal.ofReal (a k * (k : ℝ))) < ⊤ := by
      calc
        ∑' k : ℕ, ENNReal.ofReal (a k * (k : ℝ))
          = ∑' k : ℕ, ENNReal.ofReal (k : ℝ) * (ν.map (returnTime S)) {k} :=
              tsum_congr fun k => by
                dsimp only [a]
                rw [ENNReal.ofReal_mul measureReal_nonneg, mul_comm, Measure.real,
                  Measure.map_apply (measurable_returnTime S) (measurableSet_singleton k),
                  ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
        _ = ∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂(ν.map (returnTime S)) :=
              (lintegral_countable' _).symm
        _ = ∫⁻ y : RenewalSpace S, ENNReal.ofReal (returnTime S y : ℝ) ∂ν :=
              lintegral_map Measurable.of_discrete (measurable_returnTime S)
        _ < ⊤ := by
              have hfi := hm.hasFiniteIntegral
              rw [HasFiniteIntegral] at hfi
              refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hfi
              rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _)]
    exact (ENNReal.summable_toReal hlint.ne).congr fun k =>
      ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (Nat.cast_nonneg k))
  have hgeom : Summable (fun k : ℕ => (2⁻¹ : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hdom : Summable (fun k : ℕ => a k * ((k : ℝ) * Real.log 2) + (2⁻¹ : ℝ) ^ k) :=
    ((ha_sum.mul_right (Real.log 2)).congr fun k => by ring).add hgeom
  refine Summable.of_nonneg_of_le (fun k => ?_)
    (fun k => negMulLog_le_mul_add_two_inv_pow (a k) measureReal_nonneg k) hdom
  exact Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_prob ν _)

private lemma isSGapHolder_zero (S : Set ℕ) :
    IsSGapHolder S (1 / 2) ⟨by norm_num, by norm_num⟩ (0 : SGapSpace S → ℝ) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S (1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨zero_lt_one, le_rfl, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rintro _ ⟨_, _, rfl⟩; simp
  · rintro _ ⟨_, _, _, _, _, rfl⟩; simp

private lemma kolmogorovSinaiEntropy_renewalShift_lt_top {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    kolmogorovSinaiEntropy (renewalShift S) ν < ⊤ := by
  have _ : Nonempty ↥S := hS.to_subtype
  obtain ⟨P, hP, _⟩ := existsUnique_renewal_solution (ψ := fun _ : ↥S => 0) hS
    (isSGapHolder_zero S) (fun y => inducedPotential_zero S y)
  let p := renewalPMF (0 : ↥S → ℝ) P hP
  have hp_pos (n : ↥S) : 0 ≤ P * ((n : ℕ) + 1 : ℝ) := by
    have hle1 : renewalWeight (0 : ↥S → ℝ) P n ≤ 1 := by
      rw [← renewalPMF_toReal (0 : ↥S → ℝ) P hP n]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one n)
    rw [renewalWeight_def, Pi.zero_apply, zero_sub, Real.exp_le_one_iff] at hle1; linarith
  have hlog (n : ↥S) : (-ENNReal.log (p n)).toENNReal = ENNReal.ofReal (P * ((n : ℕ) + 1 : ℝ)) := by
    have hne : p n ≠ 0 := (renewalPMF_pos (0 : ↥S → ℝ) P hP n).ne'
    rw [ENNReal.log_pos_real hne (p.apply_ne_top n), renewalPMF_toReal, renewalWeight_def,
      Pi.zero_apply, Real.log_exp, zero_sub, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
  have hrt_cast (y : RenewalSpace S) : ((y 0 : ℕ) + 1 : ℝ) = (returnTime S y : ℝ) := by
    rw [returnTime_def]; push_cast; rfl
  have hce : pmfCrossEntropy (ν.map (· 0)).toPMF p =
      ENNReal.ofReal (P * ∫ y, (returnTime S y : ℝ) ∂ν) := by
    rw [pmfCrossEntropy_def]
    calc
      ∑' n : ↥S, (ν.map (· 0)).toPMF n * (-ENNReal.log (p n)).toENNReal
        = ∑' n : ↥S, ENNReal.ofReal (P * ((n : ℕ) + 1 : ℝ)) * (ν.map (· 0)) {n} :=
            tsum_congr fun n => by rw [Measure.toPMF_apply, hlog n, mul_comm]
      _ = ∫⁻ n : ↥S, ENNReal.ofReal (P * ((n : ℕ) + 1 : ℝ)) ∂(ν.map (· 0)) :=
            (lintegral_countable' _).symm
      _ = ∫⁻ y : RenewalSpace S, ENNReal.ofReal (P * (returnTime S y : ℝ)) ∂ν := by
            rw [lintegral_map Measurable.of_discrete (measurable_pi_apply 0)]
            exact lintegral_congr fun y => by rw [hrt_cast]
      _ = ENNReal.ofReal (∫ y, P * (returnTime S y : ℝ) ∂ν) :=
            (ofReal_integral_eq_lintegral_ofReal (hm.const_mul P) (ae_of_all _ fun y => by
              change 0 ≤ P * (returnTime S y : ℝ); rw [← hrt_cast]; exact hp_pos (y 0))).symm
      _ = ENNReal.ofReal (P * ∫ y, (returnTime S y : ℝ) ∂ν) := by rw [integral_const_mul]
  have hsh : shannonEntropy (ν.map (· 0)) = pmfShannonEntropy (ν.map (· 0)).toPMF := by
    rw [← shannonEntropy_toMeasure, Measure.toPMF_toMeasure]
  exact lt_of_le_of_lt ((kolmogorovSinaiEntropy_shift_le_shannonEntropy ν hν).trans
    (hsh.le.trans (pmfShannonEntropy_le_pmfCrossEntropy _ p))) (hce ▸ ENNReal.ofReal_lt_top)

/-! ### Top-visit orbit synchronization along cumulative return sums -/

private def cumReturnSum (S : Set ℕ) (y : RenewalSpace S) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, returnTime S ((renewalShift S)^[j + 1] y)

private lemma cumReturnSum_zero (S : Set ℕ) (y : RenewalSpace S) : cumReturnSum S y 0 = 0 := by
  simp [cumReturnSum]

private lemma cumReturnSum_succ (S : Set ℕ) (y : RenewalSpace S) (m : ℕ) :
    cumReturnSum S y (m + 1) = cumReturnSum S y m + returnTime S ((renewalShift S)^[m + 1] y) :=
  Finset.sum_range_succ _ m

private lemma cumReturnSum_ge (S : Set ℕ) (y : RenewalSpace S) (m : ℕ) :
    m ≤ cumReturnSum S y m := by
  induction m with
  | zero => simp [cumReturnSum_zero]
  | succ m ih =>
    rw [cumReturnSum_succ]; have := one_le_returnTime S ((renewalShift S)^[m + 1] y); omega

private lemma skySubMap_iterate_cumReturnSum (S : Set ℕ) (y : RenewalSpace S) (m : ℕ) :
    (skySubMap S)^[cumReturnSum S y m] (skyTopIncl S y) =
      skyTopIncl S ((renewalShift S)^[m] y) := by
  induction m with
  | zero => simp [cumReturnSum_zero]
  | succ m ih =>
    rw [cumReturnSum_succ, add_comm (cumReturnSum S y m), Function.iterate_add_apply, ih,
      Function.iterate_succ_apply', skySubMap_iterate_skyTopIncl]

private lemma skySubMap_notMem_skyTopSet_between_cumReturnSum (S : Set ℕ) (y : RenewalSpace S)
    {m t : ℕ} (ht1 : cumReturnSum S y m < t) (ht2 : t < cumReturnSum S y (m + 1)) :
    (skySubMap S)^[t] (skyTopIncl S y) ∉ skyTopSet S := by
  have heq : t = (t - cumReturnSum S y m) + cumReturnSum S y m := by omega
  rw [heq, Function.iterate_add_apply, skySubMap_iterate_cumReturnSum]
  refine skySubMap_iterate_skyTopIncl_between S ((renewalShift S)^[m] y) (by omega) ?_
  rw [← Function.iterate_succ_apply' (renewalShift S), Nat.succ_eq_add_one]
  rw [cumReturnSum_succ] at ht2; omega

private lemma mem_skyTopSet_iterate_iff_exists_cumReturnSum (S : Set ℕ) (y : RenewalSpace S)
    {t : ℕ} (ht : 1 ≤ t) :
    (skySubMap S)^[t] (skyTopIncl S y) ∈ skyTopSet S ↔
      ∃ m ≥ 1, cumReturnSum S y m = t := by
  classical
  constructor
  · intro htop
    have hex : ∃ m : ℕ, t < cumReturnSum S y m :=
      ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) (cumReturnSum_ge S y (t + 1))⟩
    let M := Nat.find hex
    have hM_gt : t < cumReturnSum S y M := Nat.find_spec hex
    have hM_pos : 1 ≤ M := by
      by_contra h0; have hM0 : M = 0 := by omega
      rw [hM0, cumReturnSum_zero] at hM_gt; omega
    have hprev_le : cumReturnSum S y (M - 1) ≤ t :=
      le_of_not_gt (Nat.find_min hex (Nat.sub_lt hM_pos zero_lt_one))
    rcases eq_or_lt_of_le hprev_le with heq | hlt
    · refine ⟨M - 1, ?_, heq⟩
      by_contra h1; have hsub0 : M - 1 = 0 := by omega
      rw [hsub0, cumReturnSum_zero] at heq; omega
    · exfalso
      have hlt2 : t < cumReturnSum S y (M - 1 + 1) := by rwa [Nat.sub_add_cancel hM_pos]
      exact skySubMap_notMem_skyTopSet_between_cumReturnSum S y hlt hlt2 htop
  · rintro ⟨m, _, rfl⟩
    rw [skySubMap_iterate_cumReturnSum]; exact skyTopIncl_mem_skyTopSet S _

/-! ### Part 1: Upper bound $h_{L(\nu)}(\sigma) \le (\int \tau\,d\nu)^{-1} h_\nu(\sigma)$ -/

private lemma trichotomy_skyTopPart_cap (S : Set ℕ) (M : ℕ) {r : ℕ} (hr : M + 1 ≤ r)
    {B : Set (skySpace S)}
    (hB : B ∈ (((skyTopPart (capReturnPart S M)).dynamicalRefinement (skySubMap S) r).preimage
      (skySubMap S)).parts) :
    B ⊆ skyTopSet S ∨ B ⊆ (skyTopSet S)ᶜ ∨
      B ⊆ {p : skySpace S |
        (p ∈ skyTopSet S ∧ M < returnTime S (renewalShift S p.1.1)) ∨
        (p ∉ skyTopSet S ∧ M < returnTime S p.1.1)} := by
  by_cases hsub1 : B ⊆ skyTopSet S
  · exact Or.inl hsub1
  · by_cases hsub2 : B ⊆ (skyTopSet S)ᶜ
    · exact Or.inr (Or.inl hsub2)
    · right; right
      obtain ⟨p₁, hp₁B, hp₁not⟩ := Set.not_subset.mp hsub1
      obtain ⟨p₀, hp₀B, hp₀not_c⟩ := Set.not_subset.mp hsub2
      have hp₀top : p₀ ∈ skyTopSet S := Set.notMem_compl_iff.mp hp₀not_c
      have hsame_step : ∀ {q₁ q₂ : skySpace S}, q₁ ∈ B → q₂ ∈ B → ∀ t : ℕ, 1 ≤ t → t ≤ r →
          skyTopLabel (capReturnPart S M) ((skySubMap S)^[t] q₁) =
            skyTopLabel (capReturnPart S M) ((skySubMap S)^[t] q₂) := by
        intro q₁ q₂ hq₁ hq₂ t ht1 htr
        obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
        obtain ⟨C, hC, hDC⟩ := Dynamics.exists_subset_preimage_of_mem_dynamicalRefinement
          (k := t - 1) (by omega) hD
        obtain ⟨u, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
        have hq₁D : skySubMap S q₁ ∈ D := hq₁
        have hq₂D : skySubMap S q₂ ∈ D := hq₂
        have h1 : skyTopLabel (capReturnPart S M)
            ((skySubMap S)^[t - 1] (skySubMap S q₁)) =
              skyTopLabel (capReturnPart S M) u := hDC hq₁D
        have h2 : skyTopLabel (capReturnPart S M)
            ((skySubMap S)^[t - 1] (skySubMap S q₂)) =
              skyTopLabel (capReturnPart S M) u := hDC hq₂D
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1] at h1 h2
        exact h1.trans h2.symm
      have hcontra_top {qtop qbot : skySpace S} (hqtopB : qtop ∈ B) (hqtop : qtop ∈ skyTopSet S)
          (hqbotB : qbot ∈ B) (hqbot : qbot ∉ skyTopSet S)
          (hle : returnTime S (renewalShift S qtop.1.1) ≤ M + 1) :
          M < returnTime S (renewalShift S qtop.1.1) := by
        by_contra hnot_gt
        have hleM : returnTime S (renewalShift S qtop.1.1) ≤ M := by omega
        let d := returnTime S (renewalShift S qtop.1.1)
        have hd1 : 1 ≤ d := one_le_returnTime S _
        have hdr : d ≤ r := by omega
        have hqtop_eq : qtop = skyTopIncl S qtop.1.1 := eq_skyTopIncl_of_mem hqtop
        have hit_top : (skySubMap S)^[d] qtop = skyTopIncl S (renewalShift S qtop.1.1) := by
          rw [hqtop_eq]; exact skySubMap_iterate_skyTopIncl S qtop.1.1
        have hlbl_eq := hsame_step hqtopB hqbotB d hd1 hdr
        have hbot_in_top : (skySubMap S)^[d] qbot ∈ skyTopSet S :=
          (skyTopLabel_eq_iff_mem hlbl_eq).mp (hit_top ▸ skyTopIncl_mem_skyTopSet S _)
        have hd_min : ∀ t : ℕ, 1 ≤ t → t < d → (skySubMap S)^[t] qbot ∉ skyTopSet S := by
          intro t ht1 htd hbot_t
          have htop_t : (skySubMap S)^[t] qtop ∈ skyTopSet S :=
            (skyTopLabel_eq_iff_mem (hsame_step hqtopB hqbotB t ht1 (by omega))).mpr hbot_t
          rw [hqtop_eq] at htop_t
          exact skySubMap_iterate_skyTopIncl_between S qtop.1.1 ht1 htd htop_t
        rcases qbot with ⟨⟨y₂, j₂⟩, hj₂⟩
        have hj₂_lt : j₂ + 1 < returnTime S y₂ := by
          have : j₂ < returnTime S y₂ := hj₂
          have : j₂ + 1 ≠ returnTime S y₂ := hqbot
          omega
        let d₂ := returnTime S y₂ - 1 - j₂
        have hd₂_pos : 1 ≤ d₂ := by omega
        have hclimb_d₂ : ((skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩).1 = (y₂, returnTime S y₂ - 1) := by
          rw [skySubMap_iterate_val, skyMap_iterate_climb S (by omega)]
          exact Prod.ext rfl (by omega)
        have hd₂_top : (skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩ ∈ skyTopSet S := by
          change ((skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩).1.2 + 1 =
            returnTime S ((skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩).1.1
          rw [hclimb_d₂]; dsimp only
          have := one_le_returnTime S y₂; omega
        have hd_le_d₂ : d ≤ d₂ := by
          by_contra hlt_d
          exact hd_min d₂ hd₂_pos (by omega) hd₂_top
        have hd_eq_d₂ : d = d₂ := by
          by_contra hne_d
          have hlt_climb : j₂ + d < returnTime S y₂ := by omega
          have hval_d : ((skySubMap S)^[d] ⟨(y₂, j₂), hj₂⟩).1 = (y₂, j₂ + d) := by
            rw [skySubMap_iterate_val, skyMap_iterate_climb S hlt_climb]
          have htop_d : ((skySubMap S)^[d] ⟨(y₂, j₂), hj₂⟩).1.2 + 1 =
              returnTime S ((skySubMap S)^[d] ⟨(y₂, j₂), hj₂⟩).1.1 := hbot_in_top
          rw [hval_d] at htop_d; dsimp only at htop_d
          omega
        rw [hit_top, skyTopLabel_of_mem _ (skyTopIncl_mem_skyTopSet S _),
          skyTopLabel_of_mem _ hbot_in_top, Option.some.injEq,
          skyPartIndex_capReturnPart_eq_iff] at hlbl_eq
        have hcap_eq : min (returnTime S (renewalShift S qtop.1.1)) (M + 1) =
            min (returnTime S y₂) (M + 1) := by
          have h12 : min (returnTime S (skyTopIncl S (renewalShift S qtop.1.1)).1.1) (M + 1) =
              min (returnTime S ((skySubMap S)^[d] ⟨(y₂, j₂), hj₂⟩).1.1) (M + 1) :=
            congrArg Fin.val hlbl_eq
          rw [hd_eq_d₂, hclimb_d₂] at h12
          exact h12
        have hy₂_eq : returnTime S y₂ = d := by
          change min d (M + 1) = min (returnTime S y₂) (M + 1) at hcap_eq
          omega
        omega
      intro p hpB
      by_cases hptop : p ∈ skyTopSet S
      · left
        refine ⟨hptop, ?_⟩
        by_cases hle : returnTime S (renewalShift S p.1.1) ≤ M + 1
        · exact hcontra_top hpB hptop hp₁B hp₁not hle
        · omega
      · right
        refine ⟨hptop, ?_⟩
        by_contra hleM
        have hle : returnTime S p.1.1 ≤ M := by omega
        rcases p with ⟨⟨y₂, j₂⟩, hj₂⟩
        have hj₂_lt : j₂ + 1 < returnTime S y₂ := by
          have : j₂ < returnTime S y₂ := hj₂
          have : j₂ + 1 ≠ returnTime S y₂ := hptop
          omega
        let d₂ := returnTime S y₂ - 1 - j₂
        have hd₂_pos : 1 ≤ d₂ := by omega
        have hd₂_r : d₂ ≤ r := by
          have : returnTime S y₂ ≤ M := hle; omega
        have hclimb_d₂ : ((skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩).1 = (y₂, returnTime S y₂ - 1) := by
          rw [skySubMap_iterate_val, skyMap_iterate_climb S (by omega)]
          exact Prod.ext rfl (by omega)
        have hd₂_top : (skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩ ∈ skyTopSet S := by
          change ((skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩).1.2 + 1 =
            returnTime S ((skySubMap S)^[d₂] ⟨(y₂, j₂), hj₂⟩).1.1
          rw [hclimb_d₂]; dsimp only
          have := one_le_returnTime S y₂; omega
        have hlbl_eq := hsame_step hp₀B hpB d₂ hd₂_pos hd₂_r
        have hp₀_top_d₂ : (skySubMap S)^[d₂] p₀ ∈ skyTopSet S :=
          (skyTopLabel_eq_iff_mem hlbl_eq).mpr hd₂_top
        have hp₀_eq : p₀ = skyTopIncl S p₀.1.1 := eq_skyTopIncl_of_mem hp₀top
        have hd₂_ge : returnTime S (renewalShift S p₀.1.1) ≤ d₂ := by
          by_contra hlt_tau
          rw [hp₀_eq] at hp₀_top_d₂
          exact skySubMap_iterate_skyTopIncl_between S p₀.1.1 hd₂_pos (by omega) hp₀_top_d₂
        have hle_p₀ : returnTime S (renewalShift S p₀.1.1) ≤ M + 1 := by
          have : returnTime S y₂ ≤ M := hle; omega
        have hgt_p₀ := hcontra_top hp₀B hp₀top hpB hptop hle_p₀
        have : returnTime S y₂ ≤ M := hle
        omega

private lemma goodCumSet_condEntropy_le {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving (renewalShift S) ν ν)
    (M q r : ℕ) :
    let P_M := capReturnPart S M
    let Ptop_M := skyTopPart P_M
    let Q_r := (((Ptop_M.dynamicalRefinement (skySubMap S) r).preimage (skySubMap S)).preimage
      (skyTopIncl S))
    condPartitionEntropy ν P_M Q_r ≤
      condPartitionEntropy ν P_M ((P_M.dynamicalRefinement (renewalShift S) q).preimage
        (renewalShift S)) +
        ν.real {y : RenewalSpace S | r < cumReturnSum S y q} *
          Real.log P_M.parts.card := by
  classical
  intro P_M Ptop_M Q_r
  let σ := renewalShift S
  let R_q := (P_M.dynamicalRefinement σ q).preimage σ
  let Good : Set (RenewalSpace S) := {y | cumReturnSum S y q ≤ r}
  have hPM_meas : ∀ E ∈ P_M.parts, MeasurableSet E := measurableSet_of_mem_capReturnPart S M
  have hPtop_meas : ∀ C ∈ Ptop_M.parts, MeasurableSet C :=
    fun _ hC => measurableSet_of_mem_skyTopPart hPM_meas hC
  have hGr_meas : ∀ B ∈ ((Ptop_M.dynamicalRefinement (skySubMap S) r).preimage
      (skySubMap S)).parts, MeasurableSet B := fun _ =>
    Finpartition.measurableSet_of_mem_preimage
      (fun _ => Ptop_M.measurableSet_of_mem_dynamicalRefinement hPtop_meas
        (measurable_skySubMap S) r)
      (measurable_skySubMap S)
  have hQr_meas : ∀ D ∈ Q_r.parts, MeasurableSet D := fun _ =>
    Finpartition.measurableSet_of_mem_preimage hGr_meas (measurable_skyTopIncl S)
  have hRq_meas : ∀ U ∈ R_q.parts, MeasurableSet U := fun _ =>
    Finpartition.measurableSet_of_mem_preimage
      (fun _ => P_M.measurableSet_of_mem_dynamicalRefinement hPM_meas hν.measurable q)
      hν.measurable
  have hGood_meas : MeasurableSet Good := by
    have hcum_meas : Measurable (fun y : RenewalSpace S => cumReturnSum S y q) :=
      Finset.measurable_sum _ fun j _ =>
        (measurable_returnTime S).comp (hν.measurable.iterate (j + 1))
    exact measurableSet_le hcum_meas measurable_const
  have hQr_step : ∀ {D : Set (RenewalSpace S)}, D ∈ Q_r.parts →
      ∀ {y₁ y₂ : RenewalSpace S}, y₁ ∈ D → y₂ ∈ D → ∀ t : ℕ, 1 ≤ t → t ≤ r →
        skyTopLabel P_M ((skySubMap S)^[t] (skyTopIncl S y₁)) =
          skyTopLabel P_M ((skySubMap S)^[t] (skyTopIncl S y₂)) := by
    intro D hD y₁ y₂ hy₁ hy₂ t ht1 htr
    obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
    obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
    obtain ⟨C, hC, hAC⟩ := Dynamics.exists_subset_preimage_of_mem_dynamicalRefinement
      (k := t - 1) (by omega) hA
    obtain ⟨u, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
    have hy₁A : skySubMap S (skyTopIncl S y₁) ∈ A := hy₁
    have hy₂A : skySubMap S (skyTopIncl S y₂) ∈ A := hy₂
    have h1 : skyTopLabel P_M ((skySubMap S)^[t - 1] (skySubMap S (skyTopIncl S y₁))) =
        skyTopLabel P_M u := hAC hy₁A
    have h2 : skyTopLabel P_M ((skySubMap S)^[t - 1] (skySubMap S (skyTopIncl S y₂))) =
        skyTopLabel P_M u := hAC hy₂A
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1] at h1 h2
    exact h1.trans h2.symm
  have hQr_cum_sync : ∀ {D : Set (RenewalSpace S)}, D ∈ Q_r.parts →
      ∀ {y₁ y₂ : RenewalSpace S}, y₁ ∈ D → y₂ ∈ D →
      ∀ k : ℕ, cumReturnSum S y₁ k ≤ r →
        cumReturnSum S y₂ k = cumReturnSum S y₁ k ∧
          (∀ j < k, skyPartIndex P_M (σ^[j + 1] y₁) = skyPartIndex P_M (σ^[j + 1] y₂)) := by
    intro D hD y₁ y₂ hy₁ hy₂ k
    induction k with
    | zero =>
      intro _
      exact ⟨by simp [cumReturnSum_zero], fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      intro hle_succ
      have hpos_tau : 1 ≤ returnTime S ((renewalShift S)^[k + 1] y₁) := one_le_returnTime S _
      have hle_k : cumReturnSum S y₁ k ≤ r := by
        rw [cumReturnSum_succ] at hle_succ; omega
      obtain ⟨hcum_k, hidx_k⟩ := ih hle_k
      let t₁ := cumReturnSum S y₁ (k + 1)
      have ht₁_gt : cumReturnSum S y₁ k < t₁ := by
        change cumReturnSum S y₁ k < cumReturnSum S y₁ (k + 1)
        rw [cumReturnSum_succ]; omega
      have ht₁_pos : 1 ≤ t₁ := by omega
      have htop_y₁ : (skySubMap S)^[t₁] (skyTopIncl S y₁) = skyTopIncl S (σ^[k + 1] y₁) :=
        skySubMap_iterate_cumReturnSum S y₁ (k + 1)
      have hlbl_t₁ := hQr_step hD hy₁ hy₂ t₁ ht₁_pos hle_succ
      have htop_y₂_mem : (skySubMap S)^[t₁] (skyTopIncl S y₂) ∈ skyTopSet S :=
        (skyTopLabel_eq_iff_mem hlbl_t₁).mp (htop_y₁ ▸ skyTopIncl_mem_skyTopSet S _)
      have hno_between_y₂ : ∀ s : ℕ, cumReturnSum S y₂ k < s → s < t₁ →
          (skySubMap S)^[s] (skyTopIncl S y₂) ∉ skyTopSet S := by
        intro s hs1 hs2 hs_top
        rw [hcum_k] at hs1
        have hs_pos : 1 ≤ s := by omega
        have hy₁_s_top : (skySubMap S)^[s] (skyTopIncl S y₁) ∈ skyTopSet S :=
          (skyTopLabel_eq_iff_mem (hQr_step hD hy₁ hy₂ s hs_pos (by omega))).mpr hs_top
        exact skySubMap_notMem_skyTopSet_between_cumReturnSum S y₁ hs1 hs2 hy₁_s_top
      have hcum_succ : cumReturnSum S y₂ (k + 1) = t₁ := by
        have hgt2 : cumReturnSum S y₂ k < cumReturnSum S y₂ (k + 1) := by
          rw [cumReturnSum_succ]
          have := one_le_returnTime S ((renewalShift S)^[k + 1] y₂); omega
        rcases lt_trichotomy (cumReturnSum S y₂ (k + 1)) t₁ with hlt | heq | hgt
        · exfalso
          exact hno_between_y₂ (cumReturnSum S y₂ (k + 1)) hgt2 hlt
            (by rw [skySubMap_iterate_cumReturnSum]; exact skyTopIncl_mem_skyTopSet S _)
        · exact heq
        · exfalso
          exact skySubMap_notMem_skyTopSet_between_cumReturnSum S y₂
            (by omega) hgt htop_y₂_mem
      have htop_y₂ : (skySubMap S)^[t₁] (skyTopIncl S y₂) = skyTopIncl S (σ^[k + 1] y₂) := by
        rw [← hcum_succ]; exact skySubMap_iterate_cumReturnSum S y₂ (k + 1)
      rw [htop_y₁, htop_y₂, skyTopLabel_of_mem _ (skyTopIncl_mem_skyTopSet S _),
        skyTopLabel_of_mem _ (skyTopIncl_mem_skyTopSet S _), Option.some.injEq] at hlbl_t₁
      refine ⟨hcum_succ, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hidx_k j hlt
      · exact hlbl_t₁
  have hGood_dichotomy : ∀ D ∈ Q_r.parts,
      (D ⊆ Good ∧ ∃ U ∈ R_q.parts, D ⊆ U) ∨ D ⊆ Goodᶜ := by
    intro D hD
    by_cases hne : (D ∩ Good).Nonempty
    · left
      obtain ⟨y₁, hy₁D, hy₁G⟩ := hne
      have hDG : D ⊆ Good := fun y₂ hy₂D => by
        change cumReturnSum S y₂ q ≤ r
        rw [(hQr_cum_sync hD hy₁D hy₂D q hy₁G).1]
        exact hy₁G
      let U₀ := (skyPartIndex R_q y₁).1
      refine ⟨hDG, U₀, (skyPartIndex R_q y₁).2, fun y₂ hy₂D => ?_⟩
      have hy₁U : y₁ ∈ U₀ := mem_skyPartIndex R_q y₁
      obtain ⟨_, V, hV, hVU⟩ := Finpartition.mem_parts_preimage_iff.mp (skyPartIndex R_q y₁).2
      change σ ⁻¹' V = U₀ at hVU
      rw [← hVU] at hy₁U ⊢
      have hsync := (hQr_cum_sync hD hy₁D hy₂D q hy₁G).2
      have hle_j (j : ℕ) (hj : j < q) :
          skyPartIndex (P_M.preimage (σ^[j])) (σ y₁) =
            skyPartIndex (P_M.preimage (σ^[j])) (σ y₂) := by
        have hj_sync := hsync j hj
        have h1 : σ^[j] (σ y₁) = σ^[j + 1] y₁ := (Function.iterate_succ_apply σ j y₁).symm
        have h2 : σ^[j] (σ y₂) = σ^[j + 1] y₂ := (Function.iterate_succ_apply σ j y₂).symm
        let E := (skyPartIndex P_M (σ^[j + 1] y₁)).1
        have hE : E ∈ P_M.parts := (skyPartIndex P_M (σ^[j + 1] y₁)).2
        have hy1E : σ^[j] (σ y₁) ∈ E := by rw [h1]; exact mem_skyPartIndex P_M _
        have hy2E : σ^[j] (σ y₂) ∈ E := by
          rw [h2, ← skyPartIndex_eq_iff P_M _ ⟨E, hE⟩, ← hj_sync]
        have hpre_mem : σ^[j] ⁻¹' E ∈ (P_M.preimage (σ^[j])).parts :=
          Finpartition.mem_parts_preimage_iff.mpr
            ⟨Set.nonempty_iff_ne_empty.mp ⟨σ y₁, hy1E⟩, E, hE, rfl⟩
        rw [(skyPartIndex_eq_iff _ (σ y₁) ⟨_, hpre_mem⟩).mpr hy1E,
          (skyPartIndex_eq_iff _ (σ y₂) ⟨_, hpre_mem⟩).mpr hy2E]
      have hne_ren : (Set.univ : Set (RenewalSpace S)) ≠ ⊥ :=
        Set.nonempty_iff_ne_empty.mp ⟨y₁, Set.mem_univ _⟩
      have hmem_dyn : ∀ n : ℕ, (∀ j < n, skyPartIndex (P_M.preimage (σ^[j])) (σ y₁) =
          skyPartIndex (P_M.preimage (σ^[j])) (σ y₂)) →
          ∀ A ∈ (P_M.dynamicalRefinement σ n).parts, σ y₁ ∈ A → σ y₂ ∈ A := by
        intro n
        induction n with
        | zero =>
          intro _ A hA _
          rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top hne_ren,
            Finset.mem_singleton] at hA
          rw [hA]; exact Set.mem_univ _
        | succ m ihm =>
          intro hle_m A hA hy₁A
          rw [P_M.dynamicalRefinement_add σ m 1, Finpartition.dynamicalRefinement_one,
            Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hA
          obtain ⟨_, ⟨B, C⟩, hBC, rfl⟩ := hA
          obtain ⟨hB, hC⟩ := Finset.mem_product.mp hBC
          refine ⟨ihm (fun j hj => hle_m j (Nat.lt_succ_of_lt hj)) B hB hy₁A.1, ?_⟩
          have hc1 := (skyPartIndex_eq_iff (P_M.preimage (σ^[m])) (σ y₁) ⟨C, hC⟩).mpr hy₁A.2
          exact (skyPartIndex_eq_iff (P_M.preimage (σ^[m])) (σ y₂) ⟨C, hC⟩).mp
            ((hle_m m (Nat.lt_succ_self m)).symm.trans hc1)
      exact hmem_dyn q hle_j V hV hy₁U
    · right
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr hne)
  let B_good := Finpartition.bipartition Good
  have hBgood_meas : ∀ W ∈ B_good.parts, MeasurableSet W :=
    fun _ => Finpartition.measurableSet_of_mem_bipartition hGood_meas
  let R_good := R_q ⊓ B_good
  have hRgood_meas : ∀ W ∈ R_good.parts, MeasurableSet W :=
    fun _ => Finpartition.measurableSet_of_mem_inf hRq_meas hBgood_meas
  let Q_hyb := Q_r ⊓ R_good
  have hQhyb_meas : ∀ W ∈ Q_hyb.parts, MeasurableSet W :=
    fun _ => Finpartition.measurableSet_of_mem_inf hQr_meas hRgood_meas
  have hQr_on_Good : ∀ D ∈ Q_r.parts, D ⊆ Good → ∃ W ∈ R_good.parts, D ⊆ W := by
    intro D hD hDG
    obtain (⟨_, U, hU, hDU⟩ | hDc) := hGood_dichotomy D hD
    · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr (Q_r.ne_bot hD)
      have hUG_ne : U ∩ Good ≠ ∅ :=
        Set.nonempty_iff_ne_empty.mp ⟨y₀, hDU hy₀, hDG hy₀⟩
      have hG_mem : Good ∈ B_good.parts :=
        Finpartition.mem_bipartition_of_ne_bot
          (Set.nonempty_iff_ne_empty.mp ⟨y₀, hDG hy₀⟩)
      have hUG_mem : U ∩ Good ∈ R_good.parts := by
        rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
        exact ⟨hUG_ne, ⟨U, Good⟩, Finset.mem_product.mpr ⟨hU, hG_mem⟩, rfl⟩
      exact ⟨U ∩ Good, hUG_mem, Set.subset_inter hDU hDG⟩
    · exfalso
      obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr (Q_r.ne_bot hD)
      exact hDc hy₀ (hDG hy₀)
  have hstep1 : condPartitionEntropy ν P_M Q_r ≤
      condPartitionEntropy ν P_M Q_hyb +
        ν.real Goodᶜ * Real.log P_M.parts.card := by
    rw [condPartitionEntropy_eq_sum_fiber hPM_meas hQr_meas,
      condPartitionEntropy_eq_sum_fiber hPM_meas hQhyb_meas]
    let QGood := Q_r.parts.filter fun D => D ⊆ Good
    let QBad := Q_r.parts.filter fun D => ¬D ⊆ Good
    have hQr_split :
        ∑ D ∈ Q_r.parts, ν.real D *
          ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D) =
        (∑ D ∈ QGood, ν.real D *
          ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D)) +
        (∑ D ∈ QBad, ν.real D *
          ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D)) :=
      (Finset.sum_filter_add_sum_filter_not Q_r.parts (fun D => D ⊆ Good) _).symm
    rw [hQr_split]
    have hgood_le :
        ∑ D ∈ QGood, ν.real D *
          ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D) ≤
        ∑ W ∈ Q_hyb.parts, ν.real W *
          ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ W) / ν.real W) := by
      have hsub : QGood ⊆ Q_hyb.parts := by
        intro D hD
        obtain ⟨hDQ, hDG⟩ := Finset.mem_filter.mp hD
        obtain ⟨W, hWR, hDW⟩ := hQr_on_Good D hDQ hDG
        rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
        exact ⟨Q_r.ne_bot hDQ, ⟨D, W⟩, Finset.mem_product.mpr ⟨hDQ, hWR⟩,
          Set.inter_eq_left.mpr hDW⟩
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => ?_
      refine mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ => ?_)
      by_cases hW0 : ν.real W = 0
      · rw [hW0, div_zero, Real.negMulLog_zero]
      · exact Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
          ((div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hW0))).mpr
            (measureReal_mono Set.inter_subset_right))
    have hbad_le :
        ∑ D ∈ QBad, ν.real D *
          ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D) ≤
        ν.real Goodᶜ * Real.log P_M.parts.card := by
      have hPM_ne : P_M.parts.Nonempty :=
        P_M.parts_nonempty (Set.nonempty_iff_ne_empty.mp
          (let ⟨y₀⟩ := nonempty_of_isProbabilityMeasure ν; ⟨y₀, Set.mem_univ y₀⟩))
      have hlog_nn : 0 ≤ Real.log P_M.parts.card :=
        Real.log_nonneg (by exact_mod_cast hPM_ne.card_pos)
      have hterm_le : ∀ D ∈ QBad,
          ν.real D * ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D) ≤
            ν.real D * Real.log P_M.parts.card := by
        intro D hD
        by_cases hD0 : ν.real D = 0
        · rw [hD0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have hsum_w : ∑ E ∈ P_M.parts, ν.real (E ∩ D) / ν.real D = 1 := by
            rw [← Finset.sum_div]
            have hsup : (⋃ E ∈ P_M.parts, E) = Set.univ := by
              simpa [Finset.sup_id_set_eq_sUnion] using P_M.sup_parts
            have hunion : (⋃ E ∈ P_M.parts, E ∩ D) = D := Set.Subset.antisymm
              (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right) fun y hy =>
                let ⟨E, hE, hyE⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ y)
                Set.mem_iUnion₂.mpr ⟨E, hE, hyE, hy⟩
            have hDQ : D ∈ Q_r.parts := (Finset.mem_filter.mp hD).1
            have hnum : ∑ E ∈ P_M.parts, ν.real (E ∩ D) = ν.real D := by
              conv_rhs => rw [← hunion]
              exact (measureReal_biUnion_finset (μ := ν) (f := fun E => E ∩ D)
                (fun _ h₁ _ h₂ hne => (P_M.disjoint h₁ h₂ hne).mono
                  Set.inter_subset_left Set.inter_subset_left)
                (fun E hE => (hPM_meas E hE).inter (hQr_meas D hDQ))).symm
            rw [hnum, div_self hD0]
          exact sum_negMulLog_le_log_card P_M.parts (fun E => ν.real (E ∩ D) / ν.real D)
            (fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg) hsum_w
      calc
        ∑ D ∈ QBad, ν.real D * ∑ E ∈ P_M.parts, Real.negMulLog (ν.real (E ∩ D) / ν.real D)
          ≤ ∑ D ∈ QBad, ν.real D * Real.log P_M.parts.card := Finset.sum_le_sum hterm_le
        _ = (∑ D ∈ QBad, ν.real D) * Real.log P_M.parts.card := (Finset.sum_mul ..).symm
        _ ≤ ν.real Goodᶜ * Real.log P_M.parts.card := by
          refine mul_le_mul_of_nonneg_right ?_ hlog_nn
          have hsub_compl : (⋃ D ∈ QBad, D) ⊆ Goodᶜ := by
            refine Set.iUnion₂_subset fun D hD => ?_
            obtain ⟨hDQ, hnotG⟩ := Finset.mem_filter.mp hD
            rcases hGood_dichotomy D hDQ with ⟨hDG, _⟩ | hDc
            · exact absurd hDG hnotG
            · exact hDc
          have hbiu : ν.real (⋃ D ∈ QBad, D) = ∑ D ∈ QBad, ν.real D :=
            measureReal_biUnion_finset (μ := ν) (s := QBad) (f := fun D => D)
              (fun _ h₁ _ h₂ hne => Q_r.disjoint (Finset.mem_filter.mp h₁).1
                (Finset.mem_filter.mp h₂).1 hne)
              (fun D hD => hQr_meas D (Finset.mem_filter.mp hD).1)
          rw [← hbiu]
          exact measureReal_mono hsub_compl
    linarith
  have hstep2 : condPartitionEntropy ν P_M Q_hyb ≤ condPartitionEntropy ν P_M R_q :=
    condPartitionEntropy_mono_right hPM_meas hQhyb_meas
      (inf_le_right.trans inf_le_left)
  have hcompl_eq : Goodᶜ = {y : RenewalSpace S | r < cumReturnSum S y q} := by
    ext y; simp [Good, not_le]
  rw [← hcompl_eq]
  linarith

private lemma kolmogorovSinaiEntropy_towerLift_le {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal ≤
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
        (kolmogorovSinaiEntropy (renewalShift S) ν).toReal := by
  let μS := skySubMeasure ν
  let FS := skySubMap S
  let TopS := skyTopSet S
  let Btop := Finpartition.bipartition TopS
  let I : ℝ := ∫ y, (returnTime S y : ℝ) ∂ν
  have : IsProbabilityMeasure μS := isProbabilityMeasure_skySubMeasure hm
  have hFS_mp := measurePreserving_skySubMap hν
  have hI_pos : 0 < I := lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  have hks_fin : kolmogorovSinaiEntropy (renewalShift S) ν ≠ ⊤ :=
    (kolmogorovSinaiEntropy_renewalShift_lt_top hS hν hm).ne
  let Bad (M : ℕ) : Set (skySpace S) :=
    {p : skySpace S |
      (p ∈ TopS ∧ M < returnTime S (renewalShift S p.1.1)) ∨
      (p ∉ TopS ∧ M < returnTime S p.1.1)}
  have hBad_meas (M : ℕ) : MeasurableSet (Bad M) :=
    ((measurableSet_skyTopSet S).inter
      (measurableSet_lt measurable_const
        ((measurable_returnTime S).comp
          ((measurable_renewalShift S).comp (measurable_fst.comp measurable_subtype_coe))))).union
      ((measurableSet_skyTopSet S).compl.inter
        (measurableSet_lt measurable_const
          ((measurable_returnTime S).comp (measurable_fst.comp measurable_subtype_coe))))
  have hstep_M (M : ℕ) :
      (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal ≤
        μS.real (Bad M) * Real.log 2 +
          I⁻¹ * (kolmogorovSinaiEntropy (renewalShift S) ν).toReal := by
    let P_M := capReturnPart S M
    let Ptop_M := skyTopPart P_M
    have hPM_meas : ∀ E ∈ P_M.parts, MeasurableSet E := measurableSet_of_mem_capReturnPart S M
    have hPtop_meas : ∀ C ∈ Ptop_M.parts, MeasurableSet C :=
      fun _ hC => measurableSet_of_mem_skyTopPart hPM_meas hC
    have hBtop_meas : ∀ W ∈ Btop.parts, MeasurableSet W :=
      fun _ => Finpartition.measurableSet_of_mem_bipartition (measurableSet_skyTopSet S)
    have hks_eq_Btop : (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal =
        dynamicalPartitionEntropy FS μS Btop :=
      (dynamicalPartitionEntropy_bipartition_skyTopSet hν hm).symm
    have hBtop_le_Ptop : dynamicalPartitionEntropy FS μS Btop ≤
        dynamicalPartitionEntropy FS μS Ptop_M :=
      dynamicalPartitionEntropy_anti μS (measurable_skySubMap S) hPtop_meas
        (skyTopPart_le_bipartition P_M)
    have hstep_q (q : ℕ) :
        dynamicalPartitionEntropy FS μS Ptop_M ≤
          μS.real (Bad M) * Real.log 2 +
            I⁻¹ * condPartitionEntropy ν P_M
              ((P_M.dynamicalRefinement (renewalShift S) q).preimage (renewalShift S)) := by
      have hstep_r : ∀ r ≥ M + 1,
          condPartitionEntropy μS Ptop_M ((Ptop_M.dynamicalRefinement FS r).preimage FS) ≤
            μS.real (Bad M) * Real.log 2 +
              I⁻¹ * condPartitionEntropy ν P_M
                ((P_M.dynamicalRefinement (renewalShift S) q).preimage (renewalShift S)) +
              I⁻¹ * (ν.real {y : RenewalSpace S | r < cumReturnSum S y q} *
                Real.log P_M.parts.card) := by
        intro r hr
        let G_r := (Ptop_M.dynamicalRefinement FS r).preimage FS
        have hGr_meas : ∀ B ∈ G_r.parts, MeasurableSet B := fun _ =>
          Finpartition.measurableSet_of_mem_preimage
            (fun _ => Ptop_M.measurableSet_of_mem_dynamicalRefinement hPtop_meas
              (measurable_skySubMap S) r)
            (measurable_skySubMap S)
        have hinf_eq : Btop ⊓ Ptop_M = Ptop_M := inf_eq_right.mpr (skyTopPart_le_bipartition P_M)
        have hchain : condPartitionEntropy μS Ptop_M G_r =
            condPartitionEntropy μS Btop G_r +
              condPartitionEntropy μS Ptop_M (G_r ⊓ Btop) := by
          conv_lhs => rw [← hinf_eq]
          rw [condPartitionEntropy_chain, inf_comm Btop G_r]
        have hBtop_cond_le : condPartitionEntropy μS Btop G_r ≤
            μS.real (Bad M) * Real.log 2 := by
          have hcov : ∀ B ∈ G_r.parts, (∃ A ∈ Btop.parts, B ⊆ A) ∨ B ⊆ Bad M := by
            intro B hB
            rcases trichotomy_skyTopPart_cap S M hr hB with h1 | h2 | h3
            · exact Or.inl ⟨TopS,
                Finpartition.mem_bipartition_of_ne_bot (ne_bot_of_le_ne_bot (G_r.ne_bot hB) h1),
                h1⟩
            · refine Or.inl ⟨TopSᶜ, ?_, h2⟩
              rw [Finpartition.parts_bipartition]
              exact Finset.mem_erase.mpr ⟨ne_bot_of_le_ne_bot (G_r.ne_bot hB) h2, by simp⟩
            · exact Or.inr h3
          have hcard_le : (Btop.parts.card : ℝ) ≤ 2 := by
            change ((Finpartition.bipartition TopS).parts.card : ℝ) ≤ 2
            rw [Finpartition.parts_bipartition]
            have h1 : (({TopS, TopSᶜ} : Finset (Set (skySpace S))).erase ⊥).card ≤ 2 :=
              Finset.card_erase_le.trans (Finset.card_insert_le _ _)
            exact_mod_cast h1
          have hBtop_ne : Btop.parts.Nonempty :=
            Btop.parts_nonempty (Set.nonempty_iff_ne_empty.mp
              (let ⟨y₀⟩ := nonempty_of_isProbabilityMeasure ν
               ⟨skyTopIncl S y₀, Set.mem_univ _⟩))
          exact (Dynamics.condPartitionEntropy_le_measureReal_mul_log_card
              hBtop_meas hGr_meas hcov).trans
            (mul_le_mul_of_nonneg_left
              (Real.log_le_log (Nat.cast_pos.mpr hBtop_ne.card_pos) hcard_le)
              measureReal_nonneg)
        have hscale : condPartitionEntropy μS Ptop_M (G_r ⊓ Btop) =
            I⁻¹ * condPartitionEntropy ν P_M (G_r.preimage (skyTopIncl S)) :=
          skyTopPart_condEntropy_eq hm hPM_meas hGr_meas
        have hgood : I⁻¹ * condPartitionEntropy ν P_M (G_r.preimage (skyTopIncl S)) ≤
            I⁻¹ * condPartitionEntropy ν P_M
              ((P_M.dynamicalRefinement (renewalShift S) q).preimage (renewalShift S)) +
            I⁻¹ * (ν.real {y : RenewalSpace S | r < cumReturnSum S y q} *
              Real.log P_M.parts.card) := by
          have hg := mul_le_mul_of_nonneg_left
            (goodCumSet_condEntropy_le hν M q r) (inv_nonneg.mpr hI_pos.le)
          simpa only [mul_add] using hg
        change condPartitionEntropy μS Ptop_M G_r ≤ _
        linarith
      have hcum_meas : Measurable (fun y : RenewalSpace S => cumReturnSum S y q) :=
        Finset.measurable_sum _ fun j _ =>
          (measurable_returnTime S).comp (hν.measurable.iterate (j + 1))
      have htail_r : Tendsto
          (fun r : ℕ => ν.real {y : RenewalSpace S | r < cumReturnSum S y q})
          atTop (𝓝 0) := by
        have hanti : Antitone (fun r : ℕ => {y : RenewalSpace S | r < cumReturnSum S y q}) :=
          fun r₁ r₂ hr12 y hy => lt_of_le_of_lt hr12 hy
        have hempty : (⋂ r : ℕ, {y : RenewalSpace S | r < cumReturnSum S y q}) = ∅ := by
          ext y
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_forall, not_lt]
          exact ⟨cumReturnSum S y q, le_rfl⟩
        have ht := tendsto_measure_iInter_atTop
          (fun r => (measurableSet_lt measurable_const hcum_meas).nullMeasurableSet)
          hanti ⟨0, measure_ne_top ν _⟩
        rw [hempty, measure_empty] at ht
        exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      have hlim_lhs := Dynamics.tendsto_condPartitionEntropy_dynamicalRefinement hFS_mp hPtop_meas
      have hlim_rhs : Tendsto (fun r : ℕ =>
          μS.real (Bad M) * Real.log 2 +
            I⁻¹ * condPartitionEntropy ν P_M
              ((P_M.dynamicalRefinement (renewalShift S) q).preimage (renewalShift S)) +
            I⁻¹ * (ν.real {y : RenewalSpace S | r < cumReturnSum S y q} *
              Real.log P_M.parts.card))
          atTop (𝓝 (μS.real (Bad M) * Real.log 2 +
            I⁻¹ * condPartitionEntropy ν P_M
              ((P_M.dynamicalRefinement (renewalShift S) q).preimage (renewalShift S)))) := by
        simpa using tendsto_const_nhds.add
          ((htail_r.mul_const (Real.log P_M.parts.card)).const_mul I⁻¹)
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ((eventually_ge_atTop (M + 1)).mono hstep_r)
    have hlim_q : Tendsto (fun q : ℕ =>
        μS.real (Bad M) * Real.log 2 +
          I⁻¹ * condPartitionEntropy ν P_M
            ((P_M.dynamicalRefinement (renewalShift S) q).preimage (renewalShift S)))
        atTop (𝓝 (μS.real (Bad M) * Real.log 2 +
          I⁻¹ * dynamicalPartitionEntropy (renewalShift S) ν P_M)) :=
      tendsto_const_nhds.add ((Dynamics.tendsto_condPartitionEntropy_dynamicalRefinement
        hν hPM_meas).const_mul I⁻¹)
    have hle_dyn := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_q
      (Eventually.of_forall hstep_q)
    have hdyn_le_ks : dynamicalPartitionEntropy (renewalShift S) ν P_M ≤
        (kolmogorovSinaiEntropy (renewalShift S) ν).toReal := by
      have hle_enn : ENNReal.ofReal (dynamicalPartitionEntropy (renewalShift S) ν P_M) ≤
          kolmogorovSinaiEntropy (renewalShift S) ν := by
        rw [kolmogorovSinaiEntropy_def]
        exact le_iSup₂ (f := fun P (_ : ∀ E ∈ P.parts, MeasurableSet E) =>
          ENNReal.ofReal (dynamicalPartitionEntropy (renewalShift S) ν P)) P_M hPM_meas
      rw [← ENNReal.ofReal_toReal hks_fin,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_enn
      exact hle_enn
    have hmul_ks := mul_le_mul_of_nonneg_left hdyn_le_ks (inv_nonneg.mpr hI_pos.le)
    linarith
  have htail_M : Tendsto (fun M : ℕ => μS.real (Bad M)) atTop (𝓝 0) := by
    have hanti : Antitone Bad := by
      intro M₁ M₂ hM p hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, lt_of_le_of_lt hM h2⟩
      · exact Or.inr ⟨h1, lt_of_le_of_lt hM h2⟩
    have hempty : (⋂ M : ℕ, Bad M) = ∅ := by
      ext p
      simp only [Set.mem_iInter, Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall]
      use max (returnTime S (renewalShift S p.1.1)) (returnTime S p.1.1)
      rintro (⟨_, hgt⟩ | ⟨_, hgt⟩)
      · exact absurd hgt (not_lt.mpr (le_max_left _ _))
      · exact absurd hgt (not_lt.mpr (le_max_right _ _))
    have ht := tendsto_measure_iInter_atTop (fun M => (hBad_meas M).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μS _⟩
    rw [hempty, measure_empty] at ht
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  have hlim_M : Tendsto (fun M : ℕ =>
      μS.real (Bad M) * Real.log 2 +
        I⁻¹ * (kolmogorovSinaiEntropy (renewalShift S) ν).toReal)
      atTop (𝓝 (I⁻¹ * (kolmogorovSinaiEntropy (renewalShift S) ν).toReal)) := by
    simpa using (htail_M.mul_const (Real.log 2)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_M (Eventually.of_forall hstep_M)

/-! ### Part 2: Lower bound $(\int \tau\,d\nu)^{-1} h_\nu(\sigma) \le h_{L(\nu)}(\sigma)$ -/

private lemma capReturnTime_fiber_eq_of_lt (S : Set ℕ) (M : ℕ) (y₀ : RenewalSpace S)
    (hlt : (capReturnTime S M y₀).1 < M + 1) :
    capReturnTime S M ⁻¹' {capReturnTime S M y₀} =
      {y | returnTime S y = (capReturnTime S M y₀).1} := by
  have hy₀_lt : min (returnTime S y₀) (M + 1) < M + 1 := hlt
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, capReturnTime,
    Set.mem_ofPred_eq]
  omega

private lemma capReturnTime_fiber_eq_of_eq (S : Set ℕ) (M : ℕ) (y₀ : RenewalSpace S)
    (heq : (capReturnTime S M y₀).1 = M + 1) :
    capReturnTime S M ⁻¹' {capReturnTime S M y₀} = {y | M < returnTime S y} := by
  ext y
  rw [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, heq]
  simp only [capReturnTime, Set.mem_ofPred_eq]
  omega

private lemma condEntropy_capReturnPart_le {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {M r : ℕ} (hMr : M ≤ r) :
    condPartitionEntropy ν (capReturnPart S r) (capReturnPart S M) ≤
      (∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)})) +
        Real.negMulLog (ν.real {y | r < returnTime S y}) := by
  classical
  let H_r := capReturnPart S r
  let H_M := capReturnPart S M
  rw [condPartitionEntropy_eq_sum_fiber (measurableSet_of_mem_capReturnPart S r)
    (measurableSet_of_mem_capReturnPart S M)]
  let tailAtom : Set (RenewalSpace S) := {y | M < returnTime S y}
  have hother_zero : ∀ B ∈ H_M.parts, B ≠ tailAtom →
      ν.real B * ∑ A ∈ H_r.parts, Real.negMulLog (ν.real (A ∩ B) / ν.real B) = 0 := by
    intro B hB hBne
    obtain ⟨y₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
    let i₀ := capReturnTime S M y₀
    have hi₀_lt : (capReturnTime S M y₀).1 < M + 1 := by
      by_contra hge
      have hi₀_eq : (capReturnTime S M y₀).1 = M + 1 := by
        have := (capReturnTime S M y₀).2; omega
      exact hBne (capReturnTime_fiber_eq_of_eq S M y₀ hi₀_eq)
    have hB_eq : capReturnTime S M ⁻¹' {i₀} = {y | returnTime S y = i₀.1} :=
      capReturnTime_fiber_eq_of_lt S M y₀ hi₀_lt
    have hB_sub : capReturnTime S M ⁻¹' {i₀} ⊆ capReturnTime S r ⁻¹' {capReturnTime S r y₀} := by
      intro y hy
      have hy_rt : returnTime S y = i₀.1 := by rwa [hB_eq] at hy
      have hy₀_rt : returnTime S y₀ = i₀.1 := by
        have : y₀ ∈ capReturnTime S M ⁻¹' {i₀} := rfl; rwa [hB_eq] at this
      exact Fin.ext (by simp [capReturnTime, hy_rt, hy₀_rt])
    by_cases hB0 : ν.real (capReturnTime S M ⁻¹' {i₀}) = 0
    · rw [hB0, zero_mul]
    · suffices h0 : ∑ A ∈ H_r.parts,
          Real.negMulLog (ν.real (A ∩ capReturnTime S M ⁻¹' {i₀}) /
            ν.real (capReturnTime S M ⁻¹' {i₀})) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun A hA => ?_
      have hA₀_mem : capReturnTime S r ⁻¹' {capReturnTime S r y₀} ∈ H_r.parts :=
        Finpartition.mem_ofFibers_parts.mpr ⟨y₀, rfl⟩
      by_cases hAEq : A = capReturnTime S r ⁻¹' {capReturnTime S r y₀}
      · rw [hAEq, Set.inter_eq_right.mpr hB_sub, div_self hB0, Real.negMulLog_one]
      · have hdisj : Disjoint A (capReturnTime S M ⁻¹' {i₀}) :=
          (H_r.disjoint hA hA₀_mem hAEq).mono_right hB_sub
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj,
          measureReal_empty, zero_div, Real.negMulLog_zero]
  let fTerm (k : ℕ) : ℝ := Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)})
  have hfTerm_nn (k : ℕ) : 0 ≤ fTerm k :=
    Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_prob ν _)
  have hsum_tail_nn : 0 ≤ (∑' k : ℕ, fTerm k) + Real.negMulLog (ν.real {y | r < returnTime S y}) :=
    add_nonneg (tsum_nonneg hfTerm_nn)
      (Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_prob ν _))
  by_cases htail_in : tailAtom ∈ H_M.parts
  · rw [Finset.sum_eq_single tailAtom (fun B hB hne => hother_zero B hB hne)
      (fun h => absurd htail_in h)]
    by_cases hq0 : ν.real tailAtom = 0
    · rw [hq0, zero_mul]; exact hsum_tail_nn
    · have hq_pos : 0 < ν.real tailAtom := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
      have hterm_le (p : ℝ) (hp0 : 0 ≤ p) :
          ν.real tailAtom * Real.negMulLog (p / ν.real tailAtom) ≤ Real.negMulLog p := by
        rcases eq_or_lt_of_le hp0 with rfl | hp_pos
        · simp
        · rw [Real.negMulLog, Real.negMulLog, Real.log_div hp_pos.ne' hq_pos.ne']
          have hlogq : Real.log (ν.real tailAtom) ≤ 0 :=
            Real.log_nonpos hq_pos.le (measureReal_le_one_prob ν _)
          have hmul : ν.real tailAtom * -((p / ν.real tailAtom) *
              (Real.log p - Real.log (ν.real tailAtom))) =
              -p * Real.log p + p * Real.log (ν.real tailAtom) := by field_simp [hq_pos.ne']; ring
          linarith [mul_nonpos_of_nonneg_of_nonpos hp_pos.le hlogq]
      rw [Finset.mul_sum]
      let HrBig := H_r.parts.filter fun A => A = {y | r < returnTime S y}
      let HrMid := H_r.parts.filter fun A => A ≠ {y | r < returnTime S y}
      have hHr_split :
          ∑ A ∈ H_r.parts, ν.real tailAtom *
            Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom) =
          (∑ A ∈ HrMid, ν.real tailAtom *
            Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom)) +
          (∑ A ∈ HrBig, ν.real tailAtom *
            Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom)) := by
        have hnot_eq : H_r.parts.filter (fun A => ¬A ≠ {y | r < returnTime S y}) = HrBig := by
          ext A; simp [HrBig]
        rw [← hnot_eq]
        exact (Finset.sum_filter_add_sum_filter_not H_r.parts
          (fun A => A ≠ {y | r < returnTime S y}) _).symm
      rw [hHr_split]
      have hbig_le :
          ∑ A ∈ HrBig, ν.real tailAtom *
            Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom) ≤
          Real.negMulLog (ν.real {y | r < returnTime S y}) := by
        by_cases hbig_mem : ({y | r < returnTime S y} : Set (RenewalSpace S)) ∈ H_r.parts
        · have hHrBig_eq : HrBig = {{y | r < returnTime S y}} := by
            ext A; simp only [HrBig, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨And.right, fun h => ⟨h ▸ hbig_mem, h⟩⟩
          have hsub : ({y : RenewalSpace S | r < returnTime S y} : Set (RenewalSpace S)) ⊆
              tailAtom := fun y hy => lt_of_le_of_lt hMr hy
          rw [hHrBig_eq, Finset.sum_singleton, Set.inter_eq_left.mpr hsub]
          exact hterm_le _ measureReal_nonneg
        · have hHrBig_empty : HrBig = ∅ := by
            ext A; simp only [HrBig, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            exact fun hA hEq => hbig_mem (hEq ▸ hA)
          rw [hHrBig_empty, Finset.sum_empty]
          exact Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_prob ν _)
      have hmid_le :
          ∑ A ∈ HrMid, ν.real tailAtom *
            Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom) ≤ ∑' k : ℕ, fTerm k := by
        let HrMidActive := HrMid.filter fun A => (A ∩ tailAtom).Nonempty
        have hmid_eq :
            ∑ A ∈ HrMid, ν.real tailAtom *
              Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom) =
            ∑ A ∈ HrMidActive, ν.real tailAtom *
              Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun A hAMid hnot => ?_
          have hnot_ne : ¬(A ∩ tailAtom).Nonempty :=
            fun hne => hnot (Finset.mem_filter.mpr ⟨hAMid, hne⟩)
          rw [Set.not_nonempty_iff_eq_empty.mp hnot_ne, measureReal_empty, zero_div,
            Real.negMulLog_zero, mul_zero]
        rw [hmid_eq]
        have hA_form : ∀ A ∈ HrMidActive,
            ∃ k ∈ Finset.range (r - M),
              A = {y | returnTime S y = k + (M + 1)} ∧ A ⊆ tailAtom := by
          intro A hA
          obtain ⟨hAMid, y₀, hy₀A, hy₀T⟩ := Finset.mem_filter.mp hA
          obtain ⟨hAH, hAne_big⟩ := Finset.mem_filter.mp hAMid
          obtain ⟨z, hAz⟩ := Finpartition.mem_ofFibers_parts.mp hAH
          have hj_lt : (capReturnTime S r z).1 < r + 1 := by
            by_contra hge
            have hj_eq : (capReturnTime S r z).1 = r + 1 := by
              have := (capReturnTime S r z).2; omega
            exact hAne_big (hAz.symm.trans (capReturnTime_fiber_eq_of_eq S r z hj_eq))
          have hA_eq : A = {y | returnTime S y = (capReturnTime S r z).1} :=
            hAz.symm.trans (capReturnTime_fiber_eq_of_lt S r z hj_lt)
          have hy₀_rt : returnTime S y₀ = (capReturnTime S r z).1 := by rwa [hA_eq] at hy₀A
          have hj_ge : M + 1 ≤ (capReturnTime S r z).1 := by
            have : M < returnTime S y₀ := hy₀T; omega
          refine ⟨(capReturnTime S r z).1 - (M + 1), Finset.mem_range.mpr (by omega), ?_,
            fun y hy => ?_⟩
          · rw [Nat.sub_add_cancel hj_ge]; exact hA_eq
          · have hy_rt : returnTime S y = (capReturnTime S r z).1 := by rwa [hA_eq] at hy
            change M < returnTime S y; omega
        calc
          ∑ A ∈ HrMidActive,
              ν.real tailAtom * Real.negMulLog (ν.real (A ∩ tailAtom) / ν.real tailAtom)
            ≤ ∑ A ∈ HrMidActive, Real.negMulLog (ν.real (A ∩ tailAtom)) :=
              Finset.sum_le_sum fun _ _ => hterm_le _ measureReal_nonneg
          _ ≤ ∑ k ∈ Finset.range (r - M), fTerm k := by
              let idx (A : Set (RenewalSpace S)) : ℕ :=
                if h : A ∈ HrMidActive then (hA_form A h).choose else 0
              have hidx_mem : ∀ A ∈ HrMidActive, idx A ∈ Finset.range (r - M) := by
                intro A hA; simp only [idx, hA, ↓reduceDIte]; exact (hA_form A hA).choose_spec.1
              have hidx_inj : Set.InjOn idx ↑HrMidActive := by
                intro A₁ h₁ A₂ h₂ heq
                simp only [Finset.mem_coe] at h₁ h₂
                simp only [idx, h₁, h₂, ↓reduceDIte] at heq
                rw [(hA_form A₁ h₁).choose_spec.2.1, heq, ← (hA_form A₂ h₂).choose_spec.2.1]
              have hval_eq : ∀ A ∈ HrMidActive,
                  Real.negMulLog (ν.real (A ∩ tailAtom)) = fTerm (idx A) := by
                intro A hA
                let k₀ := (hA_form A hA).choose
                have hspec := (hA_form A hA).choose_spec
                have hidx_eq : idx A = k₀ := dite_eq_left hA
                have hA_eq : A = {y | returnTime S y = k₀ + (M + 1)} := hspec.2.1
                rw [Set.inter_eq_left.mpr hspec.2.2, hidx_eq]; dsimp only [fTerm]; rw [hA_eq]
              rw [Finset.sum_congr rfl hval_eq, ← Finset.sum_image (f := fTerm) hidx_inj]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr hidx_mem) fun k _ _ => hfTerm_nn k
          _ ≤ ∑' k : ℕ, fTerm k :=
              ((summable_nat_add_iff (M + 1)).mpr (summable_negMulLog_returnTime hm)).sum_le_tsum
                _ fun k _ => hfTerm_nn k
      linarith
  · rw [Finset.sum_eq_zero fun B hB => hother_zero B hB (fun hEq => htail_in (hEq ▸ hB))]
    exact hsum_tail_nn

private lemma refinement_le_skyTopPart_pullback (S : Set ℕ)
    (P : Finpartition (Set.univ : Set (RenewalSpace S))) {M r : ℕ} (hMr : M ≤ r) :
    let P_r := P ⊓ capReturnPart S r
    let P_M := P ⊓ capReturnPart S M
    ((P_r.dynamicalRefinement (renewalShift S) r).preimage (renewalShift S)) ≤
      (((skyTopPart P_M).dynamicalRefinement (skySubMap S) r).preimage (skySubMap S)).preimage
        (skyTopIncl S) := by
  intro P_r P_M
  let σ := renewalShift S
  let FS := skySubMap S
  let ι := skyTopIncl S
  let Ptop_M := skyTopPart P_M
  intro A hA
  obtain ⟨hAne, V, hV, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hAne
  have hsync_step : ∀ y ∈ σ ⁻¹' V, ∀ k : ℕ, 1 ≤ k → k ≤ r →
      skyPartIndex P_M ((renewalShift S)^[k] y) = skyPartIndex P_M ((renewalShift S)^[k] y₀) ∧
        min (returnTime S ((renewalShift S)^[k] y)) (r + 1) =
          min (returnTime S ((renewalShift S)^[k] y₀)) (r + 1) := by
    intro y hy k hk1 hkr
    obtain ⟨W, hW, hVW⟩ := Dynamics.exists_subset_preimage_of_mem_dynamicalRefinement
      (k := k - 1) (by omega) hV
    have hyW : (renewalShift S)^[k] y ∈ W := by
      have : (renewalShift S)^[k - 1] (renewalShift S y) ∈ W := hVW hy
      rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1] at this
    have hy₀W : (renewalShift S)^[k] y₀ ∈ W := by
      have : (renewalShift S)^[k - 1] (renewalShift S y₀) ∈ W := hVW hy₀
      rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1] at this
    obtain ⟨WM, hWM, hWWM⟩ := (inf_le_inf_left P (capReturnPart_anti S hMr) : P_r ≤ P_M) hW
    have hPM_eq : skyPartIndex P_M ((renewalShift S)^[k] y) =
        skyPartIndex P_M ((renewalShift S)^[k] y₀) := by
      rw [(skyPartIndex_eq_iff P_M _ ⟨WM, hWM⟩).mpr (hWWM hyW),
        (skyPartIndex_eq_iff P_M _ ⟨WM, hWM⟩).mpr (hWWM hy₀W)]
    obtain ⟨Wr, hWr, hWWr⟩ := (inf_le_right : P_r ≤ capReturnPart S r) hW
    have hcap_eq : skyPartIndex (capReturnPart S r) ((renewalShift S)^[k] y) =
        skyPartIndex (capReturnPart S r) ((renewalShift S)^[k] y₀) := by
      rw [(skyPartIndex_eq_iff _ _ ⟨Wr, hWr⟩).mpr (hWWr hyW),
        (skyPartIndex_eq_iff _ _ ⟨Wr, hWr⟩).mpr (hWWr hy₀W)]
    rw [skyPartIndex_capReturnPart_eq_iff] at hcap_eq
    exact ⟨hPM_eq, congrArg Fin.val hcap_eq⟩
  have hcum_sync : ∀ y ∈ σ ⁻¹' V, ∀ m : ℕ,
      (cumReturnSum S y₀ m ≤ r → cumReturnSum S y m = cumReturnSum S y₀ m) ∧
      (cumReturnSum S y m ≤ r → cumReturnSum S y₀ m = cumReturnSum S y m) := by
    intro y hy m
    induction m with
    | zero => simp [cumReturnSum_zero]
    | succ m ihm =>
      have hm_le : ∀ {z : RenewalSpace S}, cumReturnSum S z (m + 1) ≤ r → m + 1 ≤ r :=
        fun h => (cumReturnSum_ge S _ (m + 1)).trans h
      refine ⟨fun h₀ => ?_, fun h => ?_⟩
      · have hm_r : m + 1 ≤ r := hm_le h₀
        have hprev := ihm.1 (by rw [cumReturnSum_succ] at h₀; omega)
        have htau_r : returnTime S ((renewalShift S)^[m + 1] y₀) ≤ r := by
          rw [cumReturnSum_succ] at h₀; omega
        have hmin_eq := (hsync_step y hy (m + 1) (Nat.succ_pos m) hm_r).2
        have htau_eq : returnTime S ((renewalShift S)^[m + 1] y) =
            returnTime S ((renewalShift S)^[m + 1] y₀) := by omega
        rw [cumReturnSum_succ, cumReturnSum_succ, hprev, htau_eq]
      · have hm_r : m + 1 ≤ r := hm_le h
        have hprev := ihm.2 (by rw [cumReturnSum_succ] at h; omega)
        have htau_r : returnTime S ((renewalShift S)^[m + 1] y) ≤ r := by
          rw [cumReturnSum_succ] at h; omega
        have hmin_eq := (hsync_step y hy (m + 1) (Nat.succ_pos m) hm_r).2
        have htau_eq : returnTime S ((renewalShift S)^[m + 1] y₀) =
            returnTime S ((renewalShift S)^[m + 1] y) := by omega
        rw [cumReturnSum_succ, cumReturnSum_succ, hprev, htau_eq]
  have htopLabel_sync : ∀ y ∈ σ ⁻¹' V, ∀ t : ℕ, 1 ≤ t → t ≤ r →
      skyTopLabel P_M (FS^[t] (ι y)) = skyTopLabel P_M (FS^[t] (ι y₀)) := by
    intro y hy t ht1 htr
    by_cases htop₀ : FS^[t] (ι y₀) ∈ skyTopSet S
    · obtain ⟨m, hm1, hm_eq₀⟩ :=
        (mem_skyTopSet_iterate_iff_exists_cumReturnSum S y₀ ht1).mp htop₀
      have hm_r : m ≤ r := (cumReturnSum_ge S y₀ m).trans (hm_eq₀.le.trans htr)
      have hm_eq : cumReturnSum S y m = t :=
        ((hcum_sync y hy m).1 (hm_eq₀.le.trans htr)).trans hm_eq₀
      have hhit : FS^[t] (ι y) = ι ((renewalShift S)^[m] y) := by
        rw [← hm_eq]; exact skySubMap_iterate_cumReturnSum S y m
      have hhit₀ : FS^[t] (ι y₀) = ι ((renewalShift S)^[m] y₀) := by
        rw [← hm_eq₀]; exact skySubMap_iterate_cumReturnSum S y₀ m
      rw [hhit, hhit₀, skyTopLabel_of_mem P_M (skyTopIncl_mem_skyTopSet S _),
        skyTopLabel_of_mem P_M (skyTopIncl_mem_skyTopSet S _)]
      exact congrArg some (hsync_step y hy m hm1 hm_r).1
    · have hnot_y : FS^[t] (ι y) ∉ skyTopSet S := by
        intro htop_y
        obtain ⟨m, hm1, hm_eq⟩ :=
          (mem_skyTopSet_iterate_iff_exists_cumReturnSum S y ht1).mp htop_y
        have hm_eq₀ : cumReturnSum S y₀ m = t :=
          ((hcum_sync y hy m).2 (hm_eq.le.trans htr)).trans hm_eq
        exact htop₀ ((mem_skyTopSet_iterate_iff_exists_cumReturnSum S y₀ ht1).mpr
          ⟨m, hm1, hm_eq₀⟩)
      rw [skyTopLabel_of_notMem P_M hnot_y, skyTopLabel_of_notMem P_M htop₀]
  have hne_sky : (Set.univ : Set (skySpace S)) ≠ ⊥ :=
    Set.nonempty_iff_ne_empty.mp ⟨ι y₀, Set.mem_univ _⟩
  have hmem_dyn : ∀ n : ℕ, n ≤ r →
      ∀ U ∈ (Ptop_M.dynamicalRefinement FS n).parts, FS (ι y₀) ∈ U →
        ∀ y ∈ σ ⁻¹' V, FS (ι y) ∈ U := by
    intro n
    induction n with
    | zero =>
      intro _ U hU _ _ _
      rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top hne_sky,
        Finset.mem_singleton] at hU
      rw [hU]; exact Set.mem_univ _
    | succ k ihk =>
      intro hkr U hU hu₀ y hy
      rw [Ptop_M.dynamicalRefinement_add FS k 1, Finpartition.dynamicalRefinement_one,
        Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hU
      obtain ⟨_, ⟨B, C⟩, hBC, rfl⟩ := hU
      obtain ⟨hB, hC⟩ := Finset.mem_product.mp hBC
      refine ⟨ihk (Nat.le_of_succ_le hkr) B hB hu₀.1 y hy, ?_⟩
      obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
      obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hD
      have hsync_k := htopLabel_sync y hy (k + 1) (Nat.succ_pos k) hkr
      have h0 : skyTopLabel P_M (FS^[k] (FS (ι y₀))) = skyTopLabel P_M p := hu₀.2
      change skyTopLabel P_M (FS^[k] (FS (ι y))) = skyTopLabel P_M p
      rw [← Function.iterate_succ_apply FS k] at h0 ⊢
      exact hsync_k.trans h0
  let U₀ := (skyPartIndex (Ptop_M.dynamicalRefinement FS r) (FS (ι y₀))).1
  have hU₀ : U₀ ∈ (Ptop_M.dynamicalRefinement FS r).parts :=
    (skyPartIndex (Ptop_M.dynamicalRefinement FS r) (FS (ι y₀))).2
  have hu₀_mem : FS (ι y₀) ∈ U₀ := mem_skyPartIndex _ _
  have hB₀_mem : FS ⁻¹' U₀ ∈ ((Ptop_M.dynamicalRefinement FS r).preimage FS).parts :=
    Finpartition.mem_parts_preimage_iff.mpr
      ⟨Set.nonempty_iff_ne_empty.mp ⟨ι y₀, hu₀_mem⟩, U₀, hU₀, rfl⟩
  have hD₀_mem : ι ⁻¹' (FS ⁻¹' U₀) ∈
      (((Ptop_M.dynamicalRefinement FS r).preimage FS).preimage ι).parts :=
    Finpartition.mem_parts_preimage_iff.mpr
      ⟨Set.nonempty_iff_ne_empty.mp ⟨y₀, hu₀_mem⟩, FS ⁻¹' U₀, hB₀_mem, rfl⟩
  exact ⟨ι ⁻¹' (FS ⁻¹' U₀), hD₀_mem, fun y hy => hmem_dyn r le_rfl U₀ hU₀ hu₀_mem y hy⟩

private lemma le_kolmogorovSinaiEntropy_towerLift {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
        (kolmogorovSinaiEntropy (renewalShift S) ν).toReal ≤
      (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal := by
  let μS := skySubMeasure ν
  let FS := skySubMap S
  let σ := renewalShift S
  let TopS := skyTopSet S
  let Btop := Finpartition.bipartition TopS
  let I : ℝ := ∫ y, (returnTime S y : ℝ) ∂ν
  have : IsProbabilityMeasure μS := isProbabilityMeasure_skySubMeasure hm
  have hFS_mp := measurePreserving_skySubMap hν
  have hI_pos : 0 < I := lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  have hpart_bound : ∀ {P : Finpartition (Set.univ : Set (RenewalSpace S))},
      (∀ E ∈ P.parts, MeasurableSet E) →
      dynamicalPartitionEntropy σ ν P ≤
        I * (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal := by
    intro P hP
    have hstep_M (M : ℕ) :
        dynamicalPartitionEntropy σ ν P ≤
          I * (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal +
            ∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)}) := by
      let P_M := P ⊓ capReturnPart S M
      let Ptop_M := skyTopPart P_M
      have hPM_meas : ∀ E ∈ P_M.parts, MeasurableSet E :=
        fun _ => Finpartition.measurableSet_of_mem_inf hP (measurableSet_of_mem_capReturnPart S M)
      have hPtop_meas : ∀ C ∈ Ptop_M.parts, MeasurableSet C :=
        fun _ hC => measurableSet_of_mem_skyTopPart hPM_meas hC
      have hBtop_meas : ∀ W ∈ Btop.parts, MeasurableSet W :=
        fun _ => Finpartition.measurableSet_of_mem_bipartition (measurableSet_skyTopSet S)
      have hstep_r : ∀ r ≥ M,
          dynamicalPartitionEntropy σ ν P ≤
            I * condPartitionEntropy μS Ptop_M ((Ptop_M.dynamicalRefinement FS r).preimage FS) +
              (∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)})) +
              Real.negMulLog (ν.real {y | r < returnTime S y}) := by
        intro r hMr
        let H_r := capReturnPart S r
        let P_r := P ⊓ H_r
        let R_r := (P_r.dynamicalRefinement σ r).preimage σ
        let G_r := (Ptop_M.dynamicalRefinement FS r).preimage FS
        let Q_r := G_r.preimage (skyTopIncl S)
        have hHr_meas := measurableSet_of_mem_capReturnPart S r
        have hPr_meas : ∀ E ∈ P_r.parts, MeasurableSet E :=
          fun _ => Finpartition.measurableSet_of_mem_inf hP hHr_meas
        have hRr_meas : ∀ U ∈ R_r.parts, MeasurableSet U := fun _ =>
          Finpartition.measurableSet_of_mem_preimage
            (fun _ => P_r.measurableSet_of_mem_dynamicalRefinement hPr_meas hν.measurable r)
            hν.measurable
        have hGr_meas : ∀ B ∈ G_r.parts, MeasurableSet B := fun _ =>
          Finpartition.measurableSet_of_mem_preimage
            (fun _ => Ptop_M.measurableSet_of_mem_dynamicalRefinement hPtop_meas
              (measurable_skySubMap S) r)
            (measurable_skySubMap S)
        have h1 := dynamicalPartitionEntropy_anti ν hν.measurable hPr_meas (inf_le_left : P_r ≤ P)
        have h2 := dynamicalPartitionEntropy_le_condPartitionEntropy hν hPr_meas r
        have hPr_eq : P_M ⊓ H_r = P_r := by
          change (P ⊓ capReturnPart S M) ⊓ H_r = P ⊓ H_r
          rw [inf_assoc, inf_eq_right.mpr (capReturnPart_anti S hMr)]
        have h3 : condPartitionEntropy ν P_r R_r =
            condPartitionEntropy ν P_M R_r + condPartitionEntropy ν H_r (P_M ⊓ R_r) := by
          rw [← hPr_eq, condPartitionEntropy_chain]
        have h4 := condPartitionEntropy_mono_right (μ := ν) hPM_meas hRr_meas
          (refinement_le_skyTopPart_pullback S P hMr)
        have h5 : condPartitionEntropy ν H_r (P_M ⊓ R_r) ≤
            condPartitionEntropy ν H_r (capReturnPart S M) :=
          condPartitionEntropy_mono_right hHr_meas
            (fun _ => Finpartition.measurableSet_of_mem_inf hPM_meas hRr_meas)
            (inf_le_left.trans inf_le_right)
        have h6 : condPartitionEntropy ν P_M Q_r =
            I * condPartitionEntropy μS Ptop_M (G_r ⊓ Btop) := by
          rw [skyTopPart_condEntropy_eq hm hPM_meas hGr_meas, ← mul_assoc,
            mul_inv_cancel₀ hI_pos.ne', one_mul]
        have h7 : condPartitionEntropy μS Ptop_M (G_r ⊓ Btop) ≤
            condPartitionEntropy μS Ptop_M G_r :=
          condPartitionEntropy_mono_right hPtop_meas
            (fun _ => Finpartition.measurableSet_of_mem_inf hGr_meas hBtop_meas) inf_le_left
        linarith [mul_le_mul_of_nonneg_left h7 hI_pos.le, condEntropy_capReturnPart_le hm hMr]
      have htail_rt : Tendsto
          (fun r : ℕ => Real.negMulLog (ν.real {y | r < returnTime S y})) atTop (𝓝 0) := by
        have hanti : Antitone (fun r : ℕ => {y : RenewalSpace S | r < returnTime S y}) :=
          fun _ _ hr12 _ hy => lt_of_le_of_lt hr12 hy
        have hempty : (⋂ r : ℕ, {y : RenewalSpace S | r < returnTime S y}) = ∅ := by
          ext y
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_forall, not_lt]
          exact ⟨returnTime S y, le_rfl⟩
        have ht := tendsto_measure_iInter_atTop
          (fun r => (measurableSet_lt measurable_const (measurable_returnTime S)).nullMeasurableSet)
          hanti ⟨0, measure_ne_top ν _⟩
        rw [hempty, measure_empty] at ht
        have ht_real := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
        have hcomp := (Real.continuous_negMulLog.tendsto 0).comp ht_real
        rwa [Real.negMulLog_zero] at hcomp
      have hlim_r : Tendsto (fun r : ℕ =>
          I * condPartitionEntropy μS Ptop_M ((Ptop_M.dynamicalRefinement FS r).preimage FS) +
            (∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)})) +
            Real.negMulLog (ν.real {y | r < returnTime S y}))
          atTop (𝓝 (I * dynamicalPartitionEntropy FS μS Ptop_M +
            ∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)}))) := by
        simpa using
          (((Dynamics.tendsto_condPartitionEntropy_dynamicalRefinement hFS_mp hPtop_meas).const_mul
            I).add tendsto_const_nhds).add htail_rt
      have hle_Ptop := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_r
        ((eventually_ge_atTop M).mono hstep_r)
      have hmul := mul_le_mul_of_nonneg_left
        (dynamicalPartitionEntropy_skySubMap_le_towerLift hS hν hm hPtop_meas) hI_pos.le
      linarith
    have hsum_rt := summable_negMulLog_returnTime hm
    have htail_sum : Tendsto (fun M : ℕ =>
        ∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)})) atTop (𝓝 0) := by
      let S_tot := ∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k})
      have hpart : Tendsto (fun M : ℕ =>
            ∑ k ∈ Finset.range (M + 1), Real.negMulLog (ν.real {y | returnTime S y = k}))
          atTop (𝓝 S_tot) :=
        (hsum_rt.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have hsub := (tendsto_const_nhds (x := S_tot)).sub hpart
      rw [sub_self] at hsub
      refine hsub.congr fun M => ?_
      have h := hsum_rt.sum_add_tsum_nat_add (M + 1)
      linarith
    have hlim_M : Tendsto (fun M : ℕ =>
        I * (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal +
          ∑' k : ℕ, Real.negMulLog (ν.real {y | returnTime S y = k + (M + 1)}))
        atTop (𝓝 (I * (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal)) := by
      simpa using tendsto_const_nhds.add htail_sum
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_M (Eventually.of_forall hstep_M)
  have hks_le : kolmogorovSinaiEntropy σ ν ≤
      ENNReal.ofReal (I * (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal) := by
    rw [kolmogorovSinaiEntropy_def]
    exact iSup₂_le fun P hP => ENNReal.ofReal_le_ofReal (hpart_bound hP)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hks_le
  rw [ENNReal.toReal_ofReal (mul_nonneg hI_pos.le ENNReal.toReal_nonneg)] at htoReal
  have hdiv : I⁻¹ * (kolmogorovSinaiEntropy σ ν).toReal ≤
      (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal := by
    rw [← div_eq_inv_mul, div_le_iff₀' hI_pos]
    exact htoReal
  exact hdiv

/-! ### Abramov's entropy formula and Kac–Abramov inducing theorems -/

/-- **Abramov's entropy formula** for the tower lift $L(\nu)$ on the $S$-gap shift $X_S$:
$$h_{L(\nu)}(\sigma) = \frac{h_\nu(\sigma)}{\int \tau\,d\nu}.$$ -/
theorem kolmogorovSinaiEntropy_towerLift {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal =
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
        (kolmogorovSinaiEntropy (renewalShift S) ν).toReal :=
  le_antisymm (kolmogorovSinaiEntropy_towerLift_le hS hν hm)
    (le_kolmogorovSinaiEntropy_towerLift hS hν hm)

/-- **Forward Kac–Abramov correspondence** (`\label{lem:kac-abramov}`,
`\eqref{eq:induced-integral}`): for any $\sigma$-invariant probability measure $\mu$ on $X_S$ with
$\mu(\{0^\infty\}) = 0$, we have $\mu([1]) > 0$, the induced measure
$\nu = \mathrm{inducedMeasure}\,hS\,\mu$ is a $\sigma$-invariant probability measure on $Y_S$ with
$L(\nu) = \mu$, Kac's formula $\int \tau\,d\nu = 1 / \mu([1])$ holds, Abramov's formula
$h_\mu(\sigma) = h_\nu(\sigma) / \int \tau\,d\nu$ holds, and
$\int f\,d\mu = (\int \tau\,d\nu)^{-1} \int F_f\,d\nu$ holds for every bounded measurable
$f : X_S \to \mathbb{R}$. -/
theorem kac_abramov_forward {S : Set ℕ} (hS : S.Nonempty)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    let ν := inducedMeasure hS μ
    0 < μ.real (cylinderOne S) ∧
      IsProbabilityMeasure ν ∧
      MeasurePreserving (renewalShift S) ν ν ∧
      Integrable (fun y => (returnTime S y : ℝ)) ν ∧
      (∫ y, (returnTime S y : ℝ) ∂ν) = (μ.real (cylinderOne S))⁻¹ ∧
      (kolmogorovSinaiEntropy (sGapShift S) μ).toReal =
        (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
          (kolmogorovSinaiEntropy (renewalShift S) ν).toReal ∧
      (∀ (f : SGapSpace S → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
        ∫ x, f x ∂μ = (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, returnSum f y ∂ν) := by
  intro ν
  have ⟨_, hr_pos⟩ := measure_cylinderOne_pos hμ hzero
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_inducedMeasure hS hμ hzero
  have hmp : MeasurePreserving (renewalShift S) ν ν :=
    measurePreserving_renewalShift_inducedMeasure hS hμ hzero
  have ⟨hm_int, hkac⟩ := integrable_returnTime_inducedMeasure hS hμ hzero
  have hlift : towerLift ν = μ := towerLift_inducedMeasure hS hμ hzero
  have habr : (kolmogorovSinaiEntropy (sGapShift S) μ).toReal =
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
        (kolmogorovSinaiEntropy (renewalShift S) ν).toReal := by
    rw [← hlift]; exact kolmogorovSinaiEntropy_towerLift hS hmp hm_int
  exact ⟨hr_pos, hprob, hmp, hm_int, hkac, habr,
    fun f M hf_meas hf_bdd => integral_inducedMeasure hS hμ hzero hf_meas hf_bdd⟩

/-- **Converse Kac–Abramov correspondence** (`\label{lem:kac-abramov}`):
for any $\sigma$-invariant probability measure $\nu$ on $Y_S$ with integrable return time
$\int \tau\,d\nu < \infty$, the tower lift $\mu = L(\nu)$ is a $\sigma$-invariant probability
measure on $X_S$ satisfying $\mu(\{0^\infty\}) = 0$, $\mu([1]) = (\int \tau\,d\nu)^{-1}$,
$h_\mu(\sigma) = h_\nu(\sigma) / \int \tau\,d\nu$, and
$\int f\,d\mu = (\int \tau\,d\nu)^{-1} \int F_f\,d\nu$ for every bounded measurable
$f : X_S \to \mathbb{R}$. -/
theorem kac_abramov_converse {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    let μ := towerLift ν
    IsProbabilityMeasure μ ∧
      MeasurePreserving (sGapShift S) μ μ ∧
      μ {zeroSeq S} = 0 ∧
      μ.real (cylinderOne S) = (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ ∧
      (kolmogorovSinaiEntropy (sGapShift S) μ).toReal =
        (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
          (kolmogorovSinaiEntropy (renewalShift S) ν).toReal ∧
      (∀ (f : SGapSpace S → ℝ) (M : ℝ), Measurable f → (∀ x, |f x| ≤ M) →
        ∫ x, f x ∂μ = (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ∫ y, returnSum f y ∂ν) := by
  intro μ
  have hI_pos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  have hcyl : μ.real (cylinderOne S) = (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ := by
    rw [Measure.real, towerLift_cylinderOne, ENNReal.toReal_inv, ENNReal.toReal_ofReal hI_pos.le]
  exact ⟨isProbabilityMeasure_towerLift hm, measurePreserving_sGapShift_towerLift hν hm,
    towerLift_zeroSeq_eq_zero ν, hcyl, kolmogorovSinaiEntropy_towerLift hS hν hm,
    fun f M hf_meas hf_bdd => integral_towerLift hm hf_meas hf_bdd⟩

end Papers.arxiv_2606_17031

end
