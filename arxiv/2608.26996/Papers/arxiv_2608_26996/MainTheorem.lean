module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Yehudayoff, "A note on shifting
   distributions via Poisson races", arXiv:2608.26996, https://arxiv.org/abs/2608.26996.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26996.LowerBounds
public import Papers.arxiv_2608_26996.UpperBound
public import TauCeti.Probability.PointProcess.Poisson.Basic
import PaperLib.Probability.Independence.IIDSample
import PaperLib.Probability.PointProcess.ArrivalTimeChange
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Main Theorem, Poisson Process Properties, and Separation Examples

This module completes the formalization of Amir Yehudayoff's note
*"A note on shifting distributions via Poisson races"* (`arXiv:2608.26996`), working under
standard Lean axioms.

## Main results

- `ae_pos_strictMono_of_isUnitPoissonArrivals` and
  `isPoissonRandomMeasure_of_isUnitPoissonArrivals`: Section 2 characterization of unit-rate
  Poisson arrivals $0 < T_1 < T_2 < \dots$ as a Poisson random measure of intensity `nnvolume`.
- `isPoissonRandomMeasure_dilate_rate` and `isPoissonRandomMeasure_finsetSum_rates`: Section 2
  scaling ($T_i \mapsto \alpha T_i$ scales rate $\lambda \mapsto \lambda / \alpha$) and finite
  superposition of independent Poisson processes.
- `poissonRaceMeasure`, `poissonRaceSample`, `poissonRaceArrivals`: canonical product probability
  space supporting i.i.d. samples $X_1, X_2, \dots \sim P$ and an independent rate-1 Poisson
  process $T_1 < T_2 < \dots$.
- `main_upper_bound`, `main_lower_bound_ennreal`, `main_lower_bound`,
  `no_simulator_of_klDiv_eq_top`, and `main_theorem`: the full Section 1 Theorem combining
  existence of a simulator achieving $\mathbb{E}[\log_2 I] \le D(Q \| P) + 1.45 \|Q - P\|_1$ when
  $D(Q \| P) < \infty$, the lower bound
  $\mathbb{E}[\log_2 I] \ge \frac{1}{2} \max\{D(Q \| P), \|Q - P\|_1\}$ for every simulator, and
  nonexistence when $D(Q \| P) = \infty$.
- `no_universal_kl_upper_bound` and `exists_simulator_cost_lt_klDiv`: the two Section 1
  coin-biasing separation examples showing that neither
  $\mathbb{E}[\log_2 I] \le C \cdot D(Q \| P)$ nor $\mathbb{E}[\log_2 I] \ge D(Q \| P)$ holds
  universally.
- `nonvacuity_poissonRace_nontrivial`: concrete non-degenerate joint inhabitation witness on `Bool`.

## Source correspondence

- `Correlation_Expo.tex`, Section 1 (`L186-L197`, `L225-L242`)
  and Section 2 (`L272-L292`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26996

section PoissonProcessProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Almost surely, a sequence `T : ℕ → Ω → ℝ≥0` satisfying `IsUnitPoissonArrivals μ T` satisfies
$0 < T_0 < T_1 < \dots$. -/
theorem ae_pos_strictMono_of_isUnitPoissonArrivals
    {μ : Measure Ω} {T : ℕ → Ω → ℝ≥0} (hT : IsUnitPoissonArrivals μ T) :
    ∀ᵐ ω ∂μ, 0 < T 0 ω ∧ StrictMono (fun n => T n ω) := by
  rcases (isUnitPoissonArrivals_iff μ T).mp hT with ⟨τ, _, _, hτ_law, hT_eq⟩
  have hτ_pos : ∀ᵐ ω ∂μ, ∀ n, 0 < τ n ω := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hτ_law n)] with ω hω
    exact NNReal.coe_pos.mp hω
  filter_upwards [hτ_pos] with ω hω
  have hfun : (fun n => T n ω) = fun n => TauCeti.Probability.arrival τ (n + 1) ω := by
    ext n; rw [hT_eq n]
  have h0 : 0 < T 0 ω := by
    rw [hT_eq 0]
    simpa [TauCeti.Probability.arrival_succ] using hω 0
  have hmono : StrictMono (fun n => T n ω) := by
    rw [hfun]
    exact TauCeti.Probability.strictMono_arrival_succ (T := τ) fun n => hω (n + 1)
  exact ⟨h0, hmono⟩

/-- The point process counting measure $\sum_{n=0}^{\infty} \delta_{T_n}$ of any
`IsUnitPoissonArrivals μ T` is a Poisson random measure with intensity `nnvolume`. -/
theorem isPoissonRandomMeasure_of_isUnitPoissonArrivals
    {μ : Measure Ω} {T : ℕ → Ω → ℝ≥0} (hT : IsUnitPoissonArrivals μ T) :
    IsPoissonRandomMeasure μ (fun ω => Measure.sum fun n => Measure.dirac (T n ω)) nnvolume := by
  rcases (isUnitPoissonArrivals_iff μ T).mp hT with ⟨τ, hτ_meas, hτ_indep, hτ_law, hT_eq⟩
  have hren := TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure
    (by norm_num : (0 : ℝ) < 1) hτ_meas hτ_indep hτ_law
  have hsum_eq : TauCeti.Probability.renewalArrivalMeasure τ =
      fun ω => Measure.sum fun n => Measure.dirac (T n ω) := by
    ext ω s hs
    rw [TauCeti.Probability.renewalArrivalMeasure_def,
      Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    congr 1 with n
    rw [hT_eq n]
  simpa [hsum_eq] using hren

/-- Dilation property of Poisson processes (`arXiv:2608.26996`, Section 2, `L288-L289`):
multiplying every arrival time of a rate-`r` Poisson process on `ℝ≥0` by `a > 0` produces a Poisson
random measure with rate `r / a`. -/
theorem isPoissonRandomMeasure_dilate_rate
    {μ : Measure Ω} {N : Ω → Measure ℝ≥0} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a)
    (hN : IsPoissonRandomMeasure μ N (ENNReal.ofReal r • nnvolume)) :
    IsPoissonRandomMeasure μ
      (fun ω => (N ω).map (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) * a)))
      (ENNReal.ofReal (r / a) • nnvolume) := by
  let φ : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal ((t : ℝ) * a)
  let ψ : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal ((t : ℝ) / a)
  have hφ_meas : Measurable φ := by fun_prop
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_mono : StrictMono ψ := by
    intro u v huv
    exact (Real.toNNReal_lt_toNNReal_iff (div_pos (NNReal.coe_pos.mpr huv.pos) ha)).mpr
      (div_lt_div_of_pos_right huv ha)
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  have hψ_top : Tendsto ψ atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨Real.toNNReal ((b : ℝ) * a), fun t ht => ?_⟩
    have ht' : (b : ℝ) * a ≤ (t : ℝ) := Real.toNNReal_le_iff_le_coe.mp ht
    exact (Real.le_toNNReal_iff_coe_le (div_nonneg t.coe_nonneg ha.le)).mpr
      ((le_div_iff₀ ha).mpr ht')
  have hmap_ψ : (ENNReal.ofReal (1 / a) • nnvolume).map ψ = nnvolume := by
    refine TauCeti.Probability.map_eq_nnvolume_of_Iic hψ_cont hψ_mono hψ_zero hψ_top fun t => ?_
    dsimp only [ψ]
    rw [smul_apply, smul_eq_mul, TauCeti.nnvolume_Iic, ← ENNReal.ofReal_coe_nnreal, mul_comm,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg t), one_div, ← div_eq_mul_inv,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg t.coe_nonneg ha.le)]
    congr 1
    exact (Real.toNNReal_of_nonneg (div_nonneg t.coe_nonneg ha.le)).symm
  have hcomp : φ ∘ ψ = id := by
    ext t
    simp only [Function.comp_apply, id_eq, φ, ψ]
    rw [Real.coe_toNNReal _ (div_nonneg t.coe_nonneg ha.le), div_mul_cancel₀ _ ha.ne',
      Real.toNNReal_coe]
  have hnn_map : nnvolume.map φ = ENNReal.ofReal (1 / a) • nnvolume := by
    calc nnvolume.map φ = ((ENNReal.ofReal (1 / a) • nnvolume).map ψ).map φ := by rw [hmap_ψ]
      _ = (ENNReal.ofReal (1 / a) • nnvolume).map (φ ∘ ψ) :=
          Measure.map_map hφ_meas hψ_cont.measurable
      _ = ENNReal.ofReal (1 / a) • nnvolume := by rw [hcomp, Measure.map_id]
  have hInt : (ENNReal.ofReal r • nnvolume).map φ = ENNReal.ofReal (r / a) • nnvolume := by
    rw [Measure.map_smul _ hφ_meas.aemeasurable, hnn_map, smul_smul, ← ENNReal.ofReal_mul hr,
      mul_one_div]
  simpa only [hInt] using hN.map hφ_meas

/-- Superposition of finitely many independent Poisson processes (`arXiv:2608.26996`, Section 2,
`L290-L291`): the sum of independent Poisson random measures with rates `r i ≥ 0` is a Poisson
random measure with rate `∑ i ∈ s, r i`. -/
theorem isPoissonRandomMeasure_finsetSum_rates
    {ι : Type*} {μ : Measure Ω} {s : Finset ι} {N : ι → Ω → Measure ℝ≥0}
    {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i)
    (hN : ∀ i ∈ s, IsPoissonRandomMeasure μ (N i) (ENNReal.ofReal (r i) • nnvolume))
    (hind : iIndepFun (fun i : s => N i) μ) :
    IsPoissonRandomMeasure μ (fun ω => ∑ i ∈ s, N i ω)
      (ENNReal.ofReal (∑ i ∈ s, r i) • nnvolume) := by
  have hsum := TauCeti.Probability.isPoissonRandomMeasure_finsetSum hN hind
  have hint_eq : (∑ i ∈ s, ENNReal.ofReal (r i) • nnvolume) =
      ENNReal.ofReal (∑ i ∈ s, r i) • nnvolume := by
    rw [← Finset.sum_smul, ENNReal.ofReal_sum_of_nonneg hr]
  rwa [hint_eq] at hsum

end PoissonProcessProperties

section CanonicalRaceSpace

variable {α : Type*}

/-- Coordinate projection `X n ω = ω.1 n` on the canonical Poisson race space. -/
def poissonRaceSample (n : ℕ) (ω : (ℕ → α) × (ℕ → ℝ≥0)) : α := ω.1 n

/-- Unfolding lemma for `poissonRaceSample`. -/
theorem poissonRaceSample_def (n : ℕ) (ω : (ℕ → α) × (ℕ → ℝ≥0)) :
    poissonRaceSample n ω = ω.1 n := by
  unfold poissonRaceSample
  rfl

/-- Arrival time sequence `T n ω = arrival ω.2 (n + 1)` on the canonical Poisson race space. -/
def poissonRaceArrivals (n : ℕ) (ω : (ℕ → α) × (ℕ → ℝ≥0)) : ℝ≥0 :=
  TauCeti.Probability.arrival (fun k (ω' : (ℕ → α) × (ℕ → ℝ≥0)) => ω'.2 k) (n + 1) ω

/-- Unfolding lemma for `poissonRaceArrivals`. -/
theorem poissonRaceArrivals_def (n : ℕ) (ω : (ℕ → α) × (ℕ → ℝ≥0)) :
    poissonRaceArrivals n ω =
      TauCeti.Probability.arrival (fun k (ω' : (ℕ → α) × (ℕ → ℝ≥0)) => ω'.2 k) (n + 1) ω := by
  unfold poissonRaceArrivals
  rfl

variable [MeasurableSpace α]

/-- Canonical product probability measure supporting an i.i.d. sequence from `P : PMF α` and an
independent sequence of i.i.d. `Exp(1)` interarrival times on `(ℕ → α) × (ℕ → ℝ≥0)`. -/
def poissonRaceMeasure (P : PMF α) : Measure ((ℕ → α) × (ℕ → ℝ≥0)) :=
  (Measure.infinitePi (fun _ : ℕ => P.toMeasure)).prod
    (Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1))

/-- Unfolding lemma for `poissonRaceMeasure`. -/
theorem poissonRaceMeasure_def (P : PMF α) :
    poissonRaceMeasure P =
      (Measure.infinitePi (fun _ : ℕ => P.toMeasure)).prod
        (Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1)) := by
  unfold poissonRaceMeasure
  rfl

private instance instIsProbabilityMeasure_poissonRaceMeasure (P : PMF α) :
    IsProbabilityMeasure (poissonRaceMeasure P) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure P.toMeasure := fun _ => PMF.toMeasure.isProbabilityMeasure P
  have : ∀ _ : ℕ, IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    fun _ => TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  rw [poissonRaceMeasure_def]
  infer_instance

private lemma measurable_poissonRaceSample (n : ℕ) :
    Measurable (poissonRaceSample (α := α) n) := by
  have hfun : poissonRaceSample (α := α) n = fun ω => ω.1 n := by
    ext ω; rw [poissonRaceSample_def]
  rw [hfun]
  exact (measurable_pi_apply n).comp measurable_fst

private lemma iIndepFun_poissonRaceSample (P : PMF α) :
    iIndepFun (poissonRaceSample (α := α)) (poissonRaceMeasure P) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure P.toMeasure := fun _ => PMF.toMeasure.isProbabilityMeasure P
  have : ∀ _ : ℕ, IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    fun _ => TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hiid := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ => P.toMeasure)
  let μ₁ := Measure.infinitePi (fun _ : ℕ => P.toMeasure)
  let μ₂ := Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1)
  have hmp : MeasurePreserving (Prod.fst : (ℕ → α) × (ℕ → ℝ≥0) → (ℕ → α))
      (poissonRaceMeasure P) μ₁ := by
    rw [poissonRaceMeasure_def]
    exact measurePreserving_fst
  have hind : iIndepFun (fun n (ω : (ℕ → α) × (ℕ → ℝ≥0)) => ω.1 n) (poissonRaceMeasure P) := by
    refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun s sets hsets => ?_
    have hgoal_eq :
        (⋂ i ∈ s, ((fun n (ω : (ℕ → α) × (ℕ → ℝ≥0)) => ω.1 n) i) ⁻¹' sets i) =
          Prod.fst ⁻¹' (⋂ i ∈ s, (fun x : ℕ → α => x i) ⁻¹' sets i) := by
      ext ω; simp
    have hprod_eq : ∀ i ∈ s,
        poissonRaceMeasure P (((fun n (ω : (ℕ → α) × (ℕ → ℝ≥0)) => ω.1 n) i) ⁻¹' sets i) =
          μ₁ ((fun x : ℕ → α => x i) ⁻¹' sets i) := fun i hi => by
      have hpre1 : ((fun n (ω : (ℕ → α) × (ℕ → ℝ≥0)) => ω.1 n) i) ⁻¹' sets i =
          Prod.fst ⁻¹' ((fun x : ℕ → α => x i) ⁻¹' sets i) := rfl
      rw [hpre1, hmp.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet]
    have hmeas_int : MeasurableSet (⋂ i ∈ s, (fun x : ℕ → α => x i) ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi => (measurable_pi_apply i) (hsets i hi)
    rw [hgoal_eq, hmp.measure_preimage hmeas_int.nullMeasurableSet,
      iIndepFun_iff_measure_inter_preimage_eq_mul.1 hiid s hsets,
      Finset.prod_congr rfl hprod_eq]
  have hfun : (fun n (ω : (ℕ → α) × (ℕ → ℝ≥0)) => ω.1 n) = poissonRaceSample (α := α) := by
    ext n ω; rw [poissonRaceSample_def]
  rwa [hfun] at hind

private lemma hasLaw_poissonRaceSample (P : PMF α) (n : ℕ) :
    HasLaw (poissonRaceSample n) P.toMeasure (poissonRaceMeasure P) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure P.toMeasure := fun _ => PMF.toMeasure.isProbabilityMeasure P
  have : ∀ _ : ℕ, IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    fun _ => TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  refine ⟨(measurable_poissonRaceSample n).aemeasurable, ?_⟩
  have hcomp : poissonRaceSample (α := α) n = (fun w : ℕ → α => w n) ∘ Prod.fst := by
    ext ω; rw [poissonRaceSample_def]; rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_fst, poissonRaceMeasure_def,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

private lemma isUnitPoissonArrivals_poissonRaceArrivals (P : PMF α) :
    IsUnitPoissonArrivals (poissonRaceMeasure P) (poissonRaceArrivals (α := α)) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure P.toMeasure := fun _ => PMF.toMeasure.isProbabilityMeasure P
  have hprob_exp : ∀ _ : ℕ, IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    fun _ => TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let τ : ℕ → (ℕ → α) × (ℕ → ℝ≥0) → ℝ≥0 := fun n ω => ω.2 n
  have hτ_meas : ∀ n, Measurable (τ n) := fun n => (measurable_pi_apply n).comp measurable_snd
  have hmp : MeasurePreserving (Prod.snd : (ℕ → α) × (ℕ → ℝ≥0) → (ℕ → ℝ≥0))
      (poissonRaceMeasure P)
      (Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1)) := by
    rw [poissonRaceMeasure_def]
    exact measurePreserving_snd
  have hτ_indep : iIndepFun τ (poissonRaceMeasure P) := by
    have hiid := @TauCeti.Probability.iIndepFun_eval_infinitePi ℕ (fun _ => ℝ≥0) _
      (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1) hprob_exp
    refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun s sets hsets => ?_
    have hgoal_eq : (⋂ i ∈ s, τ i ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ s, (fun x : ℕ → ℝ≥0 => x i) ⁻¹' sets i) := by
      ext ω; simp [τ]
    have hprod_eq : ∀ i ∈ s, poissonRaceMeasure P (τ i ⁻¹' sets i) =
        (Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1))
          ((fun x : ℕ → ℝ≥0 => x i) ⁻¹' sets i) := fun i hi => by
      have hpre1 : τ i ⁻¹' sets i =
          Prod.snd ⁻¹' ((fun x : ℕ → ℝ≥0 => x i) ⁻¹' sets i) := rfl
      rw [hpre1, hmp.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet]
    have hmeas_int : MeasurableSet (⋂ i ∈ s, (fun x : ℕ → ℝ≥0 => x i) ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi => (measurable_pi_apply i) (hsets i hi)
    rw [hgoal_eq, hmp.measure_preimage hmeas_int.nullMeasurableSet,
      iIndepFun_iff_measure_inter_preimage_eq_mul.1 hiid s hsets,
      Finset.prod_congr rfl hprod_eq]
  have hmap_coe : (TauCeti.Probability.nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
    have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
    rw [TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_map (by fun_prop) measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    exact Real.coe_toNNReal x hx.le
  have hpi_eval : ∀ n,
      (Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1)).map
        (fun w : ℕ → ℝ≥0 => w n) = TauCeti.Probability.nnrealExpMeasure 1 := fun n =>
    @Measure.infinitePi_map_eval ℕ (fun _ => ℝ≥0) _
      (fun _ : ℕ => TauCeti.Probability.nnrealExpMeasure 1) hprob_exp n
  have hτ_law : ∀ n, HasLaw (fun ω => (τ n ω : ℝ)) (expMeasure 1) (poissonRaceMeasure P) := by
    intro n
    have hcomp : (fun ω => (τ n ω : ℝ)) = NNReal.toReal ∘ (fun w : ℕ → ℝ≥0 => w n) ∘ Prod.snd := rfl
    refine ⟨(NNReal.continuous_coe.measurable.comp (hτ_meas n)).aemeasurable, ?_⟩
    rw [hcomp, ← Measure.map_map NNReal.continuous_coe.measurable
      ((measurable_pi_apply n).comp measurable_snd),
      ← Measure.map_map (measurable_pi_apply n) measurable_snd, hmp.map_eq,
      hpi_eval n, hmap_coe]
  rw [isUnitPoissonArrivals_iff]
  refine ⟨τ, hτ_meas, hτ_indep, hτ_law, fun n => ?_⟩
  ext ω
  rw [poissonRaceArrivals_def]

private lemma indepFun_poissonRaceSample_poissonRaceArrivals (P : PMF α) :
    IndepFun (fun ω n => poissonRaceSample n ω)
      (fun ω n => poissonRaceArrivals n ω) (poissonRaceMeasure P) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure P.toMeasure := fun _ => PMF.toMeasure.isProbabilityMeasure P
  have : ∀ _ : ℕ, IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    fun _ => TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hind_fst_snd : IndepFun (Prod.fst : (ℕ → α) × (ℕ → ℝ≥0) → (ℕ → α)) Prod.snd
      (poissonRaceMeasure P) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable,
      poissonRaceMeasure_def, Measure.map_fst_prod, Measure.map_snd_prod,
      measure_univ, measure_univ, one_smul, one_smul]
    exact Measure.map_id
  let f₁ : (ℕ → α) → (ℕ → α) := id
  let f₂ : (ℕ → ℝ≥0) → (ℕ → ℝ≥0) := fun w n =>
    TauCeti.Probability.arrival (fun k w' => w' k) (n + 1) w
  have hf₂ : Measurable f₂ := by
    refine Measurable.of_eval fun n => ?_
    exact TauCeti.Probability.measurable_arrival (fun k => measurable_pi_apply k) (n + 1)
  have hcomp := hind_fst_snd.comp measurable_id hf₂
  have h1 : f₁ ∘ Prod.fst = fun (ω : (ℕ → α) × (ℕ → ℝ≥0)) (n : ℕ) =>
      poissonRaceSample n ω := by
    ext ω n; rw [poissonRaceSample_def]; rfl
  have h2 : f₂ ∘ Prod.snd = fun (ω : (ℕ → α) × (ℕ → ℝ≥0)) (n : ℕ) =>
      poissonRaceArrivals n ω := by
    ext ω n
    simp only [Function.comp_apply, f₂, poissonRaceArrivals_def,
      TauCeti.Probability.arrival_def]
  rwa [h1, h2] at hcomp

end CanonicalRaceSpace

section MainTheoremsFinite

variable {α : Type*} [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Nonexistence of any `P`-to-`Q` simulator when $D(Q \| P) = \infty$
(`arXiv:2608.26996`, `L196`). -/
theorem no_simulator_of_klDiv_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P Q : PMF α} (hinf : klDivBase2ENNReal Q P = ∞)
    {μ : Measure Ω} {X : ℕ → Ω → α} {I : Ω → ℕ} :
    ¬ IsSimulator P Q μ X I := by
  intro hsim
  exact klDivBase2ENNReal_ne_top_of_isSimulator hsim hinf

end MainTheoremsFinite

section MainTheorems

universe u v

variable {α : Type u} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Sharp upper bound part of the main theorem (`arXiv:2608.26996`, Sections 1 and 3):
whenever `klDivBase2ENNReal Q P < ∞`, the canonical Poisson race simulator achieves
$\mathbb{E}[\log_2 I] \le D(Q \| P) + \frac{\|Q - P\|_1}{\ln 2}$ and
$\mathbb{E}[I] \le 1 + \sum_x \frac{Q(x)^2}{P(x)}$. -/
theorem main_upper_bound_sharp {P Q : PMF α} (hfin : klDivBase2ENNReal Q P < ∞) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : ℕ → Ω → α) (I : Ω → ℕ),
      IsSimulator P Q μ X I ∧
      Integrable (fun ω => Real.logb 2 (I ω)) μ ∧
      Integrable (fun ω => (I ω : ℝ)) μ ∧
      simulatorCost μ I ≤ klDivBase2 Q P + l1Dist Q P / Real.log 2 ∧
      ∫ ω, (I ω : ℝ) ∂μ ≤ 1 + ∑ x : α, ((Q x).toReal) ^ 2 / (P x).toReal := by
  have hsub : Q.support ⊆ P.support := (klDivBase2ENNReal_ne_top_iff Q P).mp hfin.ne
  refine ⟨(ℕ → α) × (ℕ → ℝ≥0), inferInstance, poissonRaceMeasure P,
    poissonRaceSample, poissonRaceIndex Q P poissonRaceSample poissonRaceArrivals,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact poissonRace_isSimulator hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)
  · exact integrable_logb_poissonRaceIndex hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)
  · exact integrable_poissonRaceIndex hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)
  · exact poissonRace_cost_upper_bound_sharp hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)
  · exact expected_poissonRaceIndex_le hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)

/-- Upper bound part of the Section 1 Theorem (`arXiv:2608.26996`, `L188-L193`):
if $D(Q \| P) < \infty$, there exists a `P`-to-`Q` simulator $I$ with
$\mathbb{E}[\log_2 I] \le D(Q \| P) + 1.45 \|Q - P\|_1$. -/
theorem main_upper_bound {P Q : PMF α} (hfin : klDivBase2ENNReal Q P < ∞) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : ℕ → Ω → α) (I : Ω → ℕ),
      IsSimulator P Q μ X I ∧
      Integrable (fun ω => Real.logb 2 (I ω)) μ ∧
      simulatorCost μ I ≤ klDivBase2 Q P + 1.45 * l1Dist Q P := by
  have hsub : Q.support ⊆ P.support := (klDivBase2ENNReal_ne_top_iff Q P).mp hfin.ne
  refine ⟨(ℕ → α) × (ℕ → ℝ≥0), inferInstance, poissonRaceMeasure P,
    poissonRaceSample, poissonRaceIndex Q P poissonRaceSample poissonRaceArrivals,
    ?_, ?_, ?_⟩
  · exact poissonRace_isSimulator hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)
  · exact integrable_logb_poissonRaceIndex hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)
  · exact poissonRace_cost_upper_bound hsub measurable_poissonRaceSample
      (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
      (isUnitPoissonArrivals_poissonRaceArrivals P)
      (indepFun_poissonRaceSample_poissonRaceArrivals P)

/-- Lower bound in `ℝ≥0∞` for every `P`-to-`Q` simulator (`arXiv:2608.26996`, `L194-L195`). -/
theorem main_lower_bound_ennreal {Ω : Type*} [MeasurableSpace Ω]
    {P Q : PMF α} {μ : Measure Ω} {X : ℕ → Ω → α} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ X I) :
    ENNReal.ofReal (max (klDivBase2 Q P) (l1Dist Q P) / 2) ≤ simulatorCostENNReal μ I :=
  cost_lower_bound_ennreal hsim

/-- Lower bound for every `P`-to-`Q` simulator with integrable logarithmic cost
(`arXiv:2608.26996`, `L194-L195`). -/
theorem main_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P Q : PMF α} {μ : Measure Ω} {X : ℕ → Ω → α} {I : Ω → ℕ}
    (hsim : IsSimulator P Q μ X I)
    (hint : Integrable (fun ω => Real.logb 2 (I ω)) μ) :
    max (klDivBase2 Q P) (l1Dist Q P) / 2 ≤ simulatorCost μ I :=
  cost_lower_bound hsim hint

/-- Main Theorem of `arXiv:2608.26996` (`Correlation_Expo.tex`, `L186-L197`):
1. If $D(Q \| P) < \infty$, there exists a `P`-to-`Q` simulator $I$ with
   $\mathbb{E}[\log_2 I] \le D(Q \| P) + 1.45 \|Q - P\|_1$ (and indeed
   $\le D(Q \| P) + \|Q - P\|_1 / \ln 2$).
2. For every `P`-to-`Q` simulator $I$,
   $\mathbb{E}[\log_2 I] \ge \frac{1}{2} \max\{ D(Q \| P), \|Q - P\|_1 \}$.
3. In particular, if $D(Q \| P) = \infty$, there is no `P`-to-`Q` simulator. -/
theorem main_theorem (P Q : PMF α) :
    (klDivBase2ENNReal Q P < ∞ →
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (X : ℕ → Ω → α) (I : Ω → ℕ),
        IsSimulator P Q μ X I ∧
        Integrable (fun ω => Real.logb 2 (I ω)) μ ∧
        simulatorCost μ I ≤ klDivBase2 Q P + 1.45 * l1Dist Q P) ∧
    (∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α} {I : Ω → ℕ},
      IsSimulator P Q μ X I →
      ENNReal.ofReal (max (klDivBase2 Q P) (l1Dist Q P) / 2) ≤ simulatorCostENNReal μ I ∧
      (Integrable (fun ω => Real.logb 2 (I ω)) μ →
        max (klDivBase2 Q P) (l1Dist Q P) / 2 ≤ simulatorCost μ I)) ∧
    (klDivBase2ENNReal Q P = ∞ →
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α} {I : Ω → ℕ},
      ¬ IsSimulator P Q μ X I) :=
  ⟨fun hfin => main_upper_bound hfin,
   fun hsim => ⟨main_lower_bound_ennreal hsim, fun hint => main_lower_bound hsim hint⟩,
   fun hinf => no_simulator_of_klDiv_eq_top hinf⟩

end MainTheorems

section SeparationExamplesAndNonVacuity

private def boolPMF (pTrue : ℝ) (hp0 : 0 ≤ pTrue) (hp1 : pTrue ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then pTrue else 1 - pTrue)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

private lemma boolPMF_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    boolPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by
  simp [boolPMF]

private lemma boolPMF_toReal_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolPMF p hp0 hp1 true).toReal = p := by
  rw [boolPMF_apply, ite_eq_left rfl, ENNReal.toReal_ofReal hp0]

private lemma boolPMF_toReal_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolPMF p hp0 hp1 false).toReal = 1 - p := by
  rw [boolPMF_apply]
  simp only [Bool.false_eq_true, ite_false]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)

/-- Impossibility of a purely linear divergence upper bound (`arXiv:2608.26996`, `L225-L230`):
for every constant `C : ℝ`, comparing an unbiased coin `P` against a slightly biased coin `Q`
yields `klDivBase2ENNReal Q P < ∞`, `0 < klDivBase2 Q P`, and `0 < l1Dist Q P`, while every
`P`-to-`Q` simulator `I` satisfies `C * klDivBase2 Q P < simulatorCost μ I`. -/
theorem no_universal_kl_upper_bound (C : ℝ) :
    ∃ P Q : PMF Bool,
      klDivBase2ENNReal Q P < ∞ ∧
      0 < klDivBase2 Q P ∧
      0 < l1Dist Q P ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool} {I : Ω → ℕ},
        IsSimulator P Q μ X I →
        (ENNReal.ofReal (C * klDivBase2 Q P) < simulatorCostENNReal μ I ∧
          (Integrable (fun ω => Real.logb 2 (I ω)) μ →
            C * klDivBase2 Q P < simulatorCost μ I)) := by
  let P : PMF Bool := boolPMF (1 / 2) (by norm_num) (by norm_num)
  let M : ℝ := max C 1
  let eps : ℝ := min (1 / 4) (Real.log 2 / (8 * M))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have heps_pos : 0 < eps := lt_min (by norm_num) (div_pos hlog2_pos (by positivity))
  have heps_le : eps ≤ 1 / 4 := min_le_left _ _
  have heps_bound : eps ≤ Real.log 2 / (8 * M) := min_le_right _ _
  have hq0 : 0 ≤ 1 / 2 + eps := by linarith
  have hq1 : 1 / 2 + eps ≤ 1 := by linarith
  let Q : PMF Bool := boolPMF (1 / 2 + eps) hq0 hq1
  have hsub : Q.support ⊆ P.support := by
    intro b _
    rw [PMF.mem_support_iff]
    dsimp only [P]
    rw [boolPMF_apply]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    · simp only [ite_true]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hfin : klDivBase2ENNReal Q P < ∞ :=
    lt_top_iff_ne_top.mpr ((klDivBase2ENNReal_ne_top_iff Q P).mpr hsub)
  have hl1 : l1Dist Q P = 2 * eps := by
    dsimp only [P, Q]
    rw [l1Dist_def, Fintype.sum_bool,
      boolPMF_toReal_true hq0 hq1, boolPMF_toReal_false hq0 hq1,
      boolPMF_toReal_true (by norm_num) (by norm_num),
      boolPMF_toReal_false (by norm_num) (by norm_num)]
    have h1 : |(1 / 2 + eps) - 1 / 2| = eps := by
      rw [show (1 / 2 + eps) - 1 / 2 = eps by ring, abs_of_pos heps_pos]
    have h2 : |(1 - (1 / 2 + eps)) - (1 - 1 / 2)| = eps := by
      rw [show (1 - (1 / 2 + eps)) - (1 - 1 / 2) = -eps by ring, abs_neg, abs_of_pos heps_pos]
    rw [h1, h2]
    ring
  have hkl_le : klDivBase2 Q P ≤ 4 * eps ^ 2 / Real.log 2 := by
    dsimp only [P, Q]
    rw [klDivBase2_def, Fintype.sum_bool,
      boolPMF_toReal_true hq0 hq1, boolPMF_toReal_false hq0 hq1,
      boolPMF_toReal_true (by norm_num) (by norm_num),
      boolPMF_toReal_false (by norm_num) (by norm_num)]
    have hr1 : (1 / 2 + eps) / (1 / 2 : ℝ) = 1 + 2 * eps := by ring
    have hr2 : (1 - (1 / 2 + eps)) / (1 - 1 / 2 : ℝ) = 1 - 2 * eps := by ring
    have h12 : 1 - (1 / 2 + eps) = 1 / 2 - eps := by ring
    rw [hr1, hr2, h12, Real.logb, Real.logb]
    have hlog1 : Real.log (1 + 2 * eps) ≤ 2 * eps := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * eps)
      linarith
    have hlog2 : Real.log (1 - 2 * eps) ≤ -(2 * eps) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - 2 * eps)
      linarith
    have hnum : (1 / 2 + eps) * Real.log (1 + 2 * eps) + (1 / 2 - eps) * Real.log (1 - 2 * eps) ≤
        4 * eps ^ 2 := by
      have hA := mul_le_mul_of_nonneg_left hlog1 (by linarith : (0 : ℝ) ≤ 1 / 2 + eps)
      have hB := mul_le_mul_of_nonneg_left hlog2 (by linarith : (0 : ℝ) ≤ 1 / 2 - eps)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum hlog2_pos.le
    calc (1 / 2 + eps) * (Real.log (1 + 2 * eps) / Real.log 2) +
          (1 / 2 - eps) * (Real.log (1 - 2 * eps) / Real.log 2)
      _ = ((1 / 2 + eps) * Real.log (1 + 2 * eps) +
            (1 / 2 - eps) * Real.log (1 - 2 * eps)) / Real.log 2 := by ring
      _ ≤ 4 * eps ^ 2 / Real.log 2 := hdiv
  have hkl_pos : 0 < klDivBase2 Q P := by
    have hstrict : (1 / 2 + eps) * Real.log (1 + 2 * eps) +
        (1 / 2 - eps) * Real.log (1 - 2 * eps) > 0 := by
      have hpos1 : Real.log (1 - 2 * eps) < -2 * eps := by
        have hlt := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - 2 * eps) (by linarith)
        linarith
      have hpos2 : 2 * eps / (1 + 2 * eps) < Real.log (1 + 2 * eps) := by
        have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + 2 * eps))
          (by
            intro heq
            have : (1 + 2 * eps)⁻¹ * (1 + 2 * eps) = 1 * (1 + 2 * eps) := by rw [heq]
            rw [inv_mul_cancel₀ (by linarith)] at this
            linarith)
        rw [Real.log_inv] at hlt
        have : 1 - (1 + 2 * eps)⁻¹ = 2 * eps / (1 + 2 * eps) := by
          field_simp [show (1 + 2 * eps) ≠ 0 by linarith]; ring
        linarith
      have hB : (1 / 2 + eps) * (2 * eps / (1 + 2 * eps)) = eps := by
        field_simp [show (1 + 2 * eps) ≠ 0 by linarith]
      have h1 : (1 / 2 + eps) * (2 * eps / (1 + 2 * eps)) <
          (1 / 2 + eps) * Real.log (1 + 2 * eps) :=
        mul_lt_mul_of_pos_left hpos2 (by linarith)
      have h2 : (1 / 2 - eps) * Real.log (1 - 2 * eps) < (1 / 2 - eps) * (-2 * eps) :=
        mul_lt_mul_of_pos_left hpos1 (by linarith)
      have hlog_inv : -(1 - 2 * eps)⁻¹ + 1 ≤ Real.log (1 - 2 * eps) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - 2 * eps))
        rw [Real.log_inv] at h
        linarith
      have hlog_sub_lb : -(2 * eps) / (1 - 2 * eps) ≤ Real.log (1 - 2 * eps) := by
        have hEq : -(1 - 2 * eps)⁻¹ + 1 = -(2 * eps) / (1 - 2 * eps) := by
          field_simp [show (1 - 2 * eps) ≠ 0 by linarith]; ring
        linarith
      have hC : (1 / 2 - eps) * (-(2 * eps) / (1 - 2 * eps)) = -eps := by
        field_simp [show (1 - 2 * eps) ≠ 0 by linarith]
      have h3 : -eps ≤ (1 / 2 - eps) * Real.log (1 - 2 * eps) := by
        calc -eps = (1 / 2 - eps) * (-(2 * eps) / (1 - 2 * eps)) := hC.symm
          _ ≤ (1 / 2 - eps) * Real.log (1 - 2 * eps) :=
              mul_le_mul_of_nonneg_left hlog_sub_lb (by linarith)
      linarith
    dsimp only [P, Q]
    rw [klDivBase2_def, Fintype.sum_bool,
      boolPMF_toReal_true hq0 hq1, boolPMF_toReal_false hq0 hq1,
      boolPMF_toReal_true (by norm_num) (by norm_num),
      boolPMF_toReal_false (by norm_num) (by norm_num)]
    have hr1 : (1 / 2 + eps) / (1 / 2 : ℝ) = 1 + 2 * eps := by ring
    have hr2 : (1 - (1 / 2 + eps)) / (1 - 1 / 2 : ℝ) = 1 - 2 * eps := by ring
    have h12 : 1 - (1 / 2 + eps) = 1 / 2 - eps := by ring
    rw [hr1, hr2, h12, Real.logb, Real.logb]
    calc (0 : ℝ) < ((1 / 2 + eps) * Real.log (1 + 2 * eps) +
          (1 / 2 - eps) * Real.log (1 - 2 * eps)) / Real.log 2 := div_pos hstrict hlog2_pos
      _ = (1 / 2 + eps) * (Real.log (1 + 2 * eps) / Real.log 2) +
          (1 / 2 - eps) * (Real.log (1 - 2 * eps) / Real.log 2) := by ring
  have hC_lt_eps : C * klDivBase2 Q P < eps := by
    rcases le_or_gt C 0 with hC0 | hC0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hC0 hkl_pos.le) heps_pos
    · have hCM : C ≤ M := le_max_left C 1
      have hmul : C * klDivBase2 Q P ≤ M * (4 * eps ^ 2 / Real.log 2) :=
        mul_le_mul hCM hkl_le hkl_pos.le hM_pos.le
      have heps2 : 4 * M * eps / Real.log 2 ≤ 1 / 2 := by
        have h1 : 8 * M * eps ≤ Real.log 2 :=
          (le_div_iff₀' (by positivity : 0 < 8 * M)).mp heps_bound
        rw [div_le_iff₀ hlog2_pos]
        linarith
      have hprod : M * (4 * eps ^ 2 / Real.log 2) ≤ (1 / 2) * eps := by
        calc M * (4 * eps ^ 2 / Real.log 2)
          _ = (4 * M * eps / Real.log 2) * eps := by ring
          _ ≤ (1 / 2) * eps := mul_le_mul_of_nonneg_right heps2 heps_pos.le
      linarith
  refine ⟨P, Q, hfin, hkl_pos, by linarith, fun hsim => ⟨?_, ?_⟩⟩
  · have hlb := cost_lower_bound_ennreal hsim
    have heps_le_max : eps ≤ max (klDivBase2 Q P) (l1Dist Q P) / 2 := by
      rw [hl1]
      exact le_trans (by linarith) (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
    exact lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le heps_pos heps_le_max)).mpr
        (lt_of_lt_of_le hC_lt_eps heps_le_max))
      hlb
  · intro hint
    have hlb := cost_lower_bound hsim hint
    have heps_le_max : eps ≤ max (klDivBase2 Q P) (l1Dist Q P) / 2 := by
      rw [hl1]
      exact le_trans (by linarith) (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
    linarith

private lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

private lemma logb_two_nat_add_one_le (n : ℕ) : Real.logb 2 ((n : ℝ) + 1) ≤ (n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc Real.logb 2 ((n : ℝ) + 1)
    _ ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (nat_add_one_le_two_pow n)
    _ = (n : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Failure of the unhalved divergence lower bound $\mathbb{E}[\log_2 I] \ge D(Q \| P)$
(`arXiv:2608.26996`, `L236-L242`): taking $P(0) = 1 - \varepsilon, P(1) = \varepsilon$ (with
$\varepsilon = 1/200$), $Q = \delta_0$, and $I$ equal to the first occurrence of $0$ yields a
$P$-to-$Q$ simulator satisfying $\mathbb{E}[\log_2 I] \le 0.7 D(Q \| P) < D(Q \| P)$. -/
theorem exists_simulator_cost_lt_klDiv :
    ∃ (P Q : PMF Bool) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : ℕ → Ω → Bool) (I : Ω → ℕ),
      klDivBase2ENNReal Q P < ∞ ∧
      0 < klDivBase2 Q P ∧
      IsSimulator P Q μ X I ∧
      Integrable (fun ω => Real.logb 2 (I ω)) μ ∧
      simulatorCost μ I ≤ 0.7 * klDivBase2 Q P ∧
      simulatorCost μ I < klDivBase2 Q P := by
  classical
  let eps : ℝ := 1 / 200
  let P : PMF Bool := boolPMF eps (by norm_num) (by norm_num)
  let Q : PMF Bool := PMF.pure false
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => P.toMeasure)
  let X : ℕ → (ℕ → Bool) → Bool := fun n ω => ω n
  let I : (ℕ → Bool) → ℕ := fun ω =>
    if h : ∃ n : ℕ, ω n = false then Nat.find h + 1 else 1
  have : IsProbabilityMeasure P.toMeasure := PMF.toMeasure.isProbabilityMeasure P
  have : ∀ _ : ℕ, IsProbabilityMeasure P.toMeasure := fun _ => inferInstance
  have : IsProbabilityMeasure μ := inferInstance
  have hP_false : (P false).toReal = 1 - eps := boolPMF_toReal_false (by norm_num) (by norm_num)
  have hP_true : (P true).toReal = eps := boolPMF_toReal_true (by norm_num) (by norm_num)
  have hsub : Q.support ⊆ P.support := by
    intro b hb
    rw [PMF.mem_support_iff] at hb ⊢
    have hb_eq : b = false := by
      by_contra hne
      apply hb
      simp [Q, PMF.pure_apply, hne]
    subst hb_eq
    dsimp only [P]
    rw [boolPMF_apply]
    simp only [Bool.false_eq_true, ite_false]
    exact (ENNReal.ofReal_pos.mpr (by norm_num [eps])).ne'
  have hfin : klDivBase2ENNReal Q P < ∞ :=
    lt_top_iff_ne_top.mpr ((klDivBase2ENNReal_ne_top_iff Q P).mpr hsub)
  have hkl_eq : klDivBase2 Q P = -Real.log (1 - eps) / Real.log 2 := by
    rw [klDivBase2_def, Fintype.sum_bool]
    have hQ_true : (Q true).toReal = 0 := by simp [Q]
    have hQ_false : (Q false).toReal = 1 := by simp [Q]
    rw [hQ_true, hQ_false, zero_mul, zero_add, one_mul, hP_false, one_div, Real.logb,
      Real.log_inv]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hkl_lb : eps / Real.log 2 ≤ klDivBase2 Q P := by
    rw [hkl_eq]
    have hlog1 : Real.log (1 - eps) ≤ -eps := by
      have := Real.log_le_sub_one_of_pos (by norm_num [eps] : (0 : ℝ) < 1 - eps)
      linarith
    exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
  have hkl_pos : 0 < klDivBase2 Q P := lt_of_lt_of_le (div_pos (by norm_num [eps]) hlog2_pos) hkl_lb
  have hiid : IsIIDSample X P.toMeasure μ := isIIDSample_eval_infinitePi P.toMeasure
  have hae_hit : ∀ᵐ ω ∂μ, ∃ n : ℕ, ω n = false := by
    have hP0 : P.toMeasure {false} ≠ 0 := by
      rw [P.toMeasure_apply_singleton false MeasurableSet.of_discrete]
      dsimp only [P]
      rw [boolPMF_apply]
      simp only [Bool.false_eq_true, ite_false]
      exact (ENNReal.ofReal_pos.mpr (by norm_num [eps])).ne'
    simpa only [X, mem_singleton_iff] using
      hiid.ae_exists_mem_of_measure_ne_zero (MeasurableSet.singleton false) hP0
  have hI_meas : Measurable I := by
    have hfib : ∀ k : ℕ, MeasurableSet (I ⁻¹' {k}) := by
      intro k
      rcases k with _ | k
      · have hemp : I ⁻¹' {0} = ∅ := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          by_cases h : ∃ n : ℕ, ω n = false
          · simp [I, h]
          · simp [I, h]
        rw [hemp]
        exact MeasurableSet.empty
      · rcases k with _ | k
        · have hset : I ⁻¹' {1} = {ω | ω 0 = false} ∪ {ω | ∀ n : ℕ, ω n ≠ false} := by
            ext ω
            simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, I]
            by_cases hex : ∃ n : ℕ, ω n = false
            · rw [dite_eq_left hex]
              constructor
              · intro h
                left
                have hf0 : Nat.find hex = 0 := by omega
                exact hf0 ▸ Nat.find_spec hex
              · rintro (h0 | hall)
                · have := Nat.find_min' hex h0
                  omega
                · obtain ⟨n, hn⟩ := hex
                  exact (hall n hn).elim
            · rw [dite_eq_right hex]
              push Not at hex
              simp [hex]
          rw [hset]
          have hm1 : MeasurableSet {ω : ℕ → Bool | ω 0 = false} :=
            measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
          have hm2 : MeasurableSet {ω : ℕ → Bool | ∀ n : ℕ, ω n ≠ false} := by
            have heq : {ω : ℕ → Bool | ∀ n : ℕ, ω n ≠ false} =
                ⋂ n : ℕ, (fun ω : ℕ → Bool => ω n) ⁻¹' {false}ᶜ := by
              ext ω; simp
            rw [heq]
            exact MeasurableSet.iInter fun n =>
              (measurable_pi_apply n) (MeasurableSet.singleton false).compl
          exact hm1.union hm2
        · have hset : I ⁻¹' {k + 2} =
              (⋂ j ∈ Finset.range (k + 1), {ω : ℕ → Bool | ω j = true}) ∩
                {ω : ℕ → Bool | ω (k + 1) = false} := by
            ext ω
            simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
              Finset.mem_range, mem_ofPred_eq, I]
            constructor
            · intro h
              by_cases hex : ∃ n : ℕ, ω n = false
              · rw [dite_eq_left hex] at h
                have hfind : Nat.find hex = k + 1 := by omega
                refine ⟨fun j hj => ?_, hfind ▸ Nat.find_spec hex⟩
                have hne : ω j ≠ false := Nat.find_min hex (hfind ▸ hj)
                cases hbj : ω j <;> simp_all
              · rw [dite_eq_right hex] at h
                omega
            · rintro ⟨hhead, hlast⟩
              have hex : ∃ n : ℕ, ω n = false := ⟨k + 1, hlast⟩
              rw [dite_eq_left hex]
              have hfind : Nat.find hex = k + 1 := by
                refine le_antisymm (Nat.find_min' hex hlast) ?_
                by_contra hlt
                push Not at hlt
                have := hhead (Nat.find hex) hlt
                rw [Nat.find_spec hex] at this
                cases this
              omega
          rw [hset]
          have hm_head : ∀ j : ℕ, MeasurableSet {ω : ℕ → Bool | ω j = true} := fun j =>
            measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℕ => Bool) j) measurable_const
          have hm_tail : MeasurableSet {ω : ℕ → Bool | ω (k + 1) = false} :=
            measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℕ => Bool) (k + 1))
              measurable_const
          exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.range (k + 1)))
            fun j _ => hm_head j).inter hm_tail
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion s.to_countable fun k _ => hfib k
  have hsim : IsSimulator P Q μ X I := by
    rw [isSimulator_iff]
    refine ⟨hiid.iIndepFun, fun n => hiid.hasLaw n, hI_meas, ?_, ?_⟩
    · refine ae_of_all _ fun ω => ?_
      dsimp [I]
      split_ifs <;> omega
    · have hae_false : (fun ω => X (I ω - 1) ω) =ᵐ[μ] fun _ => false := by
        filter_upwards [hae_hit] with ω hex
        dsimp [X, I]
        rw [dite_eq_left hex, Nat.add_sub_cancel]
        exact Nat.find_spec hex
      have hconst_law : HasLaw (fun _ : ℕ → Bool => false) Q.toMeasure μ := by
        refine ⟨measurable_const.aemeasurable, ?_⟩
        rw [Measure.map_const, measure_univ, one_smul]
        dsimp only [Q]
        rw [PMF.toMeasure_pure]
      exact hconst_law.congr hae_false
  have hcell_meas : ∀ n : ℕ, MeasurableSet (I ⁻¹' {n + 1}) :=
    fun n => hI_meas (MeasurableSet.singleton (n + 1))
  have hprob_n : ∀ n : ℕ, μ (I ⁻¹' {n + 1}) = ENNReal.ofReal (eps ^ n * (1 - eps)) := by
    intro n
    let C : Set (ℕ → Bool) :=
      (⋂ j ∈ Finset.range n, (fun ω : ℕ → Bool => ω j) ⁻¹' {true}) ∩
        (fun ω : ℕ → Bool => ω n) ⁻¹' {false}
    have hae_eq : (I ⁻¹' {n + 1} : Set (ℕ → Bool)) =ᵐ[μ] C := by
      filter_upwards [hae_hit] with ω hex
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
        Finset.mem_range, C, I, dite_eq_left hex]
      constructor
      · intro h
        have hfind : Nat.find hex = n := by omega
        refine ⟨fun j hj => ?_, hfind ▸ Nat.find_spec hex⟩
        have hne : ω j ≠ false := Nat.find_min hex (hfind ▸ hj)
        cases hbj : ω j <;> simp_all
      · rintro ⟨hhead, hlast⟩
        have hfind : Nat.find hex = n := by
          refine le_antisymm (Nat.find_min' hex hlast) ?_
          by_contra hlt
          push Not at hlt
          have := hhead (Nat.find hex) hlt
          rw [Nat.find_spec hex] at this
          cases this
        omega
    rw [measure_congr hae_eq]
    have hC_eq : C = Set.pi (↑(insert n (Finset.range n)))
        (fun j => if j = n then ({false} : Set Bool) else {true}) := by
      ext ω
      simp only [C, mem_inter_iff, mem_iInter, Finset.mem_range, mem_preimage, mem_singleton_iff,
        Set.mem_pi, Finset.mem_coe, Finset.mem_insert]
      constructor
      · rintro ⟨hhead, hlast⟩ j (rfl | hj)
        · simp [hlast]
        · have hne : j ≠ n := hj.ne
          simp [hne, hhead j hj]
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hmem := h j (Or.inr hj)
          have hne : j ≠ n := hj.ne
          simpa [hne] using hmem
        · have hmem := h n (Or.inl rfl)
          simpa using hmem
    dsimp only [μ]
    rw [hC_eq, Measure.infinitePi_pi (fun _ : ℕ => P.toMeasure)
        (fun j _ => MeasurableSet.of_discrete),
      Finset.prod_insert (Finset.notMem_range_self), ite_eq_left rfl,
      P.toMeasure_apply_singleton false MeasurableSet.of_discrete]
    rw [Finset.prod_congr rfl fun j hj => by
      have hne : j ≠ n := (Finset.mem_range.mp hj).ne
      rw [ite_eq_right hne, P.toMeasure_apply_singleton true MeasurableSet.of_discrete]]
    rw [Finset.prod_const, Finset.card_range]
    dsimp only [P]
    simp only [boolPMF_apply, ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_pow (by norm_num [eps]),
      ← ENNReal.ofReal_mul (by norm_num [eps] : (0 : ℝ) ≤ 1 - eps), mul_comm (1 - eps)]
  have hl_geom : Summable (fun n : ℕ => eps ^ n * (1 - eps) * (n : ℝ)) := by
    have hnorm : ‖eps‖ < 1 := by norm_num [eps]
    have hsum := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable).mul_left (1 - eps)
    refine hsum.congr fun n => ?_
    ring
  have hlog_enn : simulatorCostENNReal μ I ≤ ENNReal.ofReal (eps / (1 - eps)) := by
    have hunion : (⋃ n : ℕ, I ⁻¹' {n + 1}) = Set.univ := by
      ext ω
      simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      have hge : 1 ≤ I ω := by dsimp [I]; split_ifs <;> omega
      exact ⟨I ω - 1, by omega⟩
    have hdisj : Pairwise fun n m : ℕ => Disjoint (I ⁻¹' {n + 1}) (I ⁻¹' {m + 1}) := by
      intro n m hnm
      refine Set.disjoint_left.mpr fun ω hn hm => hnm ?_
      have : I ω = n + 1 := hn
      have : I ω = m + 1 := hm
      omega
    rw [simulatorCostENNReal_def, ← setLIntegral_univ, ← hunion,
      lintegral_iUnion hcell_meas hdisj]
    have hterm : ∀ n : ℕ,
        ∫⁻ ω in I ⁻¹' {n + 1}, ENNReal.ofReal (Real.logb 2 (I ω)) ∂μ =
          ENNReal.ofReal (eps ^ n * (1 - eps) * Real.logb 2 (n + 1)) := by
      intro n
      have hconst : EqOn (fun ω => ENNReal.ofReal (Real.logb 2 (I ω)))
          (fun _ => ENNReal.ofReal (Real.logb 2 (n + 1))) (I ⁻¹' {n + 1}) := by
        intro ω hω
        have hIω : I ω = n + 1 := hω
        simp [hIω]
      rw [setLIntegral_congr_fun (hcell_meas n) hconst, setLIntegral_const, hprob_n n,
        ← ENNReal.ofReal_mul (Real.logb_nonneg (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])),
        mul_comm]
    simp_rw [hterm]
    have hpt_le : ∀ n : ℕ,
        ENNReal.ofReal (eps ^ n * (1 - eps) * Real.logb 2 (n + 1)) ≤
          ENNReal.ofReal (eps ^ n * (1 - eps) * (n : ℝ)) := by
      intro n
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left (logb_two_nat_add_one_le n)
        (mul_nonneg (pow_nonneg (by norm_num [eps]) n) (by norm_num [eps]))
    have htsum_val : ∑' n : ℕ, eps ^ n * (1 - eps) * (n : ℝ) = eps / (1 - eps) := by
      have hnorm : ‖eps‖ < 1 := by norm_num [eps]
      have hg := tsum_coe_mul_geometric_of_norm_lt_one hnorm
      have hs : Summable fun n : ℕ => (n : ℝ) * eps ^ n :=
        (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
      have hfactor : (∑' n : ℕ, eps ^ n * (1 - eps) * (n : ℝ)) =
          (1 - eps) * ∑' n : ℕ, (n : ℝ) * eps ^ n := by
        rw [← hs.tsum_mul_left]
        refine tsum_congr fun n => by ring
      rw [hfactor, hg]
      field_simp [show (1 - eps) ≠ 0 by norm_num [eps]]
    calc ∑' n : ℕ, ENNReal.ofReal (eps ^ n * (1 - eps) * Real.logb 2 (n + 1))
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (eps ^ n * (1 - eps) * (n : ℝ)) := tsum_le_tsum hpt_le
      _ = ENNReal.ofReal (∑' n : ℕ, eps ^ n * (1 - eps) * (n : ℝ)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (mul_nonneg (pow_nonneg
            (by norm_num [eps]) n) (by norm_num [eps])) (Nat.cast_nonneg n)) hl_geom).symm
      _ = ENNReal.ofReal (eps / (1 - eps)) := by rw [htsum_val]
  have hint : Integrable (fun ω => Real.logb 2 (I ω)) μ := by
    have hlog_meas : Measurable (fun ω => Real.logb 2 (I ω)) :=
      (Real.measurable_log.div_const _).comp
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hI_meas)
    refine ⟨hlog_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω => ‖Real.logb 2 (I ω)‖ₑ) =
        fun ω => ENNReal.ofReal (Real.logb 2 (I ω)) := by
      ext ω
      have hge1 : 1 ≤ I ω := by dsimp [I]; split_ifs <;> omega
      have hnn : 0 ≤ Real.logb 2 (I ω) :=
        Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hge1)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    rw [hnorm, ← simulatorCostENNReal_def]
    exact lt_of_le_of_lt hlog_enn ENNReal.ofReal_lt_top
  have hI_pos_ae : ∀ᵐ ω ∂μ, 1 ≤ I ω := ae_of_all _ fun ω => by
    dsimp [I]; split_ifs <;> omega
  have hcost_le : simulatorCost μ I ≤ eps / (1 - eps) := by
    have henn : ENNReal.ofReal (simulatorCost μ I) ≤ ENNReal.ofReal (eps / (1 - eps)) := by
      rwa [← simulatorCostENNReal_eq_ofReal hI_pos_ae hint]
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num [eps])).mp henn
  have hbound07 : eps / (1 - eps) ≤ 0.7 * klDivBase2 Q P := by
    have h1 : eps / (1 - eps) ≤ 0.7 * (eps / Real.log 2) := by
      rw [show (0.7 : ℝ) * (eps / Real.log 2) = (0.7 * eps) / Real.log 2 by ring,
        div_le_div_iff₀ (by norm_num [eps]) hlog2_pos]
      nlinarith
    have h2 : 0.7 * (eps / Real.log 2) ≤ 0.7 * klDivBase2 Q P :=
      mul_le_mul_of_nonneg_left hkl_lb (by norm_num)
    exact h1.trans h2
  refine ⟨P, Q, ℕ → Bool, inferInstance, μ, X, I, hfin, hkl_pos, hsim, hint,
    hcost_le.trans hbound07, lt_of_le_of_lt (hcost_le.trans hbound07) (by linarith)⟩

/-- Concrete non-vacuity witness on `Bool` showing that the hypotheses of `main_theorem` are
jointly satisfied on a non-degenerate pair `P ≠ Q` with `0 < D(Q || P) < ∞` and
`0 < ‖Q - P‖_1`. -/
theorem nonvacuity_poissonRace_nontrivial :
    ∃ P Q : PMF Bool,
      P ≠ Q ∧
      klDivBase2ENNReal Q P < ∞ ∧
      0 < klDivBase2 Q P ∧
      0 < l1Dist Q P ∧
      IsSimulator P Q (poissonRaceMeasure P) poissonRaceSample
        (poissonRaceIndex Q P poissonRaceSample poissonRaceArrivals) ∧
      max (klDivBase2 Q P) (l1Dist Q P) / 2 ≤
        simulatorCost (poissonRaceMeasure P)
          (poissonRaceIndex Q P poissonRaceSample poissonRaceArrivals) ∧
      simulatorCost (poissonRaceMeasure P)
          (poissonRaceIndex Q P poissonRaceSample poissonRaceArrivals) ≤
        klDivBase2 Q P + 1.45 * l1Dist Q P := by
  let P : PMF Bool := boolPMF (1 / 2) (by norm_num) (by norm_num)
  let Q : PMF Bool := boolPMF (3 / 4) (by norm_num) (by norm_num)
  have hne : P ≠ Q := by
    intro h
    have hval := congrArg (fun (f : PMF Bool) => (f true).toReal) h
    dsimp only [P, Q] at hval
    rw [boolPMF_toReal_true (p := 1 / 2) (by norm_num) (by norm_num),
      boolPMF_toReal_true (p := 3 / 4) (by norm_num) (by norm_num)] at hval
    norm_num at hval
  have hsub : Q.support ⊆ P.support := by
    intro b _
    rw [PMF.mem_support_iff]
    dsimp only [P]
    rw [boolPMF_apply]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    · simp only [ite_true]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hfin : klDivBase2ENNReal Q P < ∞ :=
    lt_top_iff_ne_top.mpr ((klDivBase2ENNReal_ne_top_iff Q P).mpr hsub)
  have hl1 : 0 < l1Dist Q P := by
    dsimp only [P, Q]
    rw [l1Dist_def, Fintype.sum_bool,
      boolPMF_toReal_true (p := 3 / 4) (by norm_num) (by norm_num),
      boolPMF_toReal_false (p := 3 / 4) (by norm_num) (by norm_num),
      boolPMF_toReal_true (p := 1 / 2) (by norm_num) (by norm_num),
      boolPMF_toReal_false (p := 1 / 2) (by norm_num) (by norm_num)]
    norm_num
  have hkl_pos : 0 < klDivBase2 Q P := by
    dsimp only [P, Q]
    rw [klDivBase2_def, Fintype.sum_bool,
      boolPMF_toReal_true (p := 3 / 4) (by norm_num) (by norm_num),
      boolPMF_toReal_false (p := 3 / 4) (by norm_num) (by norm_num),
      boolPMF_toReal_true (p := 1 / 2) (by norm_num) (by norm_num),
      boolPMF_toReal_false (p := 1 / 2) (by norm_num) (by norm_num)]
    simp only [Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnum_eq : (3 / 4 : ℝ) * (Real.log ((3 / 4) / (1 / 2)) / Real.log 2) +
        (1 - 3 / 4) * (Real.log ((1 - 3 / 4) / (1 - 1 / 2)) / Real.log 2) =
        Real.log (27 / 16) / (4 * Real.log 2) := by
      have h32 : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
      have h12 : (1 - 3 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 := by norm_num
      rw [h32, h12]
      have hpow : (Real.log (3 / 2)) * 3 + Real.log (1 / 2) = Real.log (27 / 16) := by
        have h3 : (3 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) :=
          (Real.log_pow (3 / 2) 3).symm
        have hm : Real.log ((3 / 2 : ℝ) ^ 3) + Real.log (1 / 2) =
            Real.log ((3 / 2 : ℝ) ^ 3 * (1 / 2)) :=
          (Real.log_mul (by norm_num) (by norm_num)).symm
        rw [mul_comm, h3, hm]
        congr 1
        norm_num
      nlinarith [div_mul_cancel₀ (Real.log (27 / 16)) (by positivity : 4 * Real.log 2 ≠ 0),
        div_mul_cancel₀ (Real.log (3 / 2)) hlog2_pos.ne',
        div_mul_cancel₀ (Real.log (1 / 2)) hlog2_pos.ne']
    rw [hnum_eq]
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hsim := poissonRace_isSimulator hsub measurable_poissonRaceSample
    (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
    (isUnitPoissonArrivals_poissonRaceArrivals P)
    (indepFun_poissonRaceSample_poissonRaceArrivals P)
  have hint := integrable_logb_poissonRaceIndex hsub measurable_poissonRaceSample
    (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
    (isUnitPoissonArrivals_poissonRaceArrivals P)
    (indepFun_poissonRaceSample_poissonRaceArrivals P)
  have hlb := cost_lower_bound hsim hint
  have hub := poissonRace_cost_upper_bound hsub measurable_poissonRaceSample
    (iIndepFun_poissonRaceSample P) (hasLaw_poissonRaceSample P)
    (isUnitPoissonArrivals_poissonRaceArrivals P)
    (indepFun_poissonRaceSample_poissonRaceArrivals P)
  exact ⟨P, Q, hne, hfin, hkl_pos, hl1, hsim, hlb, hub⟩

end SeparationExamplesAndNonVacuity

end Papers.arxiv_2608_26996
