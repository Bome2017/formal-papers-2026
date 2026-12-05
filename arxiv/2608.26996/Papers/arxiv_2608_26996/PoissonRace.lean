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

public import Papers.arxiv_2608_26996.Defs
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
import PaperLib.Probability.Independence.IIDSample
import PaperLib.Probability.PointProcess.ArrivalTimeChange
import PaperLib.Probability.StochasticGeometry.MarkedThinning
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Poisson Marking and Correctness of the Poisson Race Simulator

This module formalizes the Poisson marking construction and the distributional correctness
lemma for the Poisson race simulator in Amir Yehudayoff's note
*"A note on shifting distributions via Poisson races"* (`arXiv:2608.26996`), working under
standard Lean axioms.

## Main declarations

- `markedArrivalMeasure`: the marked point process $\sum_{n=0}^{\infty} \delta_{(T_n, X_n)}$
  on $\mathbb{R}_{\ge 0} \times \mathcal{X}$.
- `isPoissonRandomMeasure_markedArrivalMeasure`: proof via Laplace functionals that
  `markedArrivalMeasure X T` is a Poisson random measure with intensity
  `nnvolume ⊗ₘ Kernel.const ℝ≥0 P.toMeasure`.
- `markedSubprocess`, `markedSubprocess_iIndepFun`, `markedSubprocess_isPoissonRandomMeasure`:
  the thinned mark-`x` arrival subprocesses, their mutual independence, and their Poisson
  random measure laws with intensity `P x • nnvolume`.
- `dilatedSubprocess`, `isPoissonRandomMeasure_dilatedSubprocess`: rescaling each mark-`x`
  subprocess ($x \in \mathrm{supp}(Q)$) by $1 / R(x) = P(x) / Q(x)$ yields a Poisson random
  measure of intensity `Q x • nnvolume`.
- `firstDilatedArrival`, `hasLaw_firstDilatedArrival`, `iIndepFun_firstDilatedArrival`: the
  first arrival times of the dilated subprocesses, which are independent $\mathrm{Exp}(Q(x))$
  random variables.
- `poissonRace_isSimulator`: proof that `X (poissonRaceIndex Q P X T ω - 1) ω` has law `Q`,
  establishing `IsSimulator P Q μ X (poissonRaceIndex Q P X T)`.
- `ae_poissonRaceIndex_sub_one_eq_card` and `ae_winner_eq_iff_firstDilatedArrival`: almost-sure
  structural characterizations of the winning index and winning mark for the expected-cost
  upper bound analysis.

## Source correspondence

- `Correlation_Expo.tex`, Section 2 (`L272-L307`) and
  Section 3.1 (`L311-L358`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26996

section MarkedPoissonProcess

variable {Ω α : Type*}

/-- The marked arrival point process $\sum_{n=0}^{\infty} \delta_{(T_n, X_n)}$ on
$\mathbb{R}_{\ge 0} \times \mathcal{X}$. -/
def markedArrivalMeasure [MeasurableSpace α] (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0) (ω : Ω) :
    Measure (ℝ≥0 × α) :=
  Measure.sum fun n => Measure.dirac (T n ω, X n ω)

/-- Unfolding lemma for `markedArrivalMeasure`. -/
theorem markedArrivalMeasure_def [MeasurableSpace α] (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0) (ω : Ω) :
    markedArrivalMeasure X T ω = Measure.sum fun n => Measure.dirac (T n ω, X n ω) := by
  unfold markedArrivalMeasure
  rfl

/-- Measurability of `markedArrivalMeasure X T` when every `X n` and `T n` is measurable. -/
theorem measurable_markedArrivalMeasure [MeasurableSpace α] [MeasurableSpace Ω]
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n)) (hT_meas : ∀ n, Measurable (T n)) :
    Measurable (markedArrivalMeasure X T) := by
  have hfun : markedArrivalMeasure X T =
      fun ω => Measure.sum fun n => Measure.dirac (T n ω, X n ω) := by
    ext ω; rw [markedArrivalMeasure_def]
  rw [hfun]
  exact TauCeti.MeasureTheory.measurable_sum_dirac.comp
    (Measurable.of_eval fun n => (hT_meas n).prodMk (hX_meas n))

private lemma measurable_arrivals_of_isUnitPoissonArrivals [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℕ → Ω → ℝ≥0} (hT : IsUnitPoissonArrivals μ T) :
    ∀ n, Measurable (T n) := by
  rcases (isUnitPoissonArrivals_iff μ T).mp hT with ⟨τ, hτ_meas, _, _, hT_eq⟩
  intro n
  rw [hT_eq n]
  exact TauCeti.Probability.measurable_arrival hτ_meas (n + 1)

private lemma isPoissonRandomMeasure_arrivals [MeasurableSpace Ω]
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

private lemma expNeg_neg_log_toENNReal {x : ℝ≥0∞} (hx : x ≤ 1) :
    (ENNReal.expNeg (-ENNReal.log x).toENNReal : ℝ≥0∞) = x := by
  have hlog_le : ENNReal.log x ≤ 0 := by
    rw [← ENNReal.log_one]
    exact ENNReal.logOrderIso.monotone hx
  have hneg_nonneg : (0 : EReal) ≤ -ENNReal.log x := EReal.neg_nonneg.mpr hlog_le
  rw [ENNReal.coe_expNeg, EReal.coe_toENNReal hneg_nonneg, neg_neg, ENNReal.exp_log]

private lemma tendsto_finset_range_prod_of_le_one {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≤ 1) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, a n) atTop (𝓝 (∏' n, a n)) := by
  let b : ℕ → ℝ≥0∞ := fun n => (-ENNReal.log (a n)).toENNReal
  have hb : ∀ n, (ENNReal.expNeg (b n) : ℝ≥0∞) = a n := fun n => expNeg_neg_log_toENNReal (ha n)
  have hpart : ∀ N : ℕ,
      ∏ n ∈ Finset.range N, a n = (ENNReal.expNeg (∑ n ∈ Finset.range N, b n) : ℝ≥0∞) := by
    intro N
    rw [ENNReal.expNeg_sum]
    push_cast
    exact Finset.prod_congr rfl fun n _ => (hb n).symm
  have htprod : (∏' n, a n) = (ENNReal.expNeg (∑' n, b n) : ℝ≥0∞) := by
    rw [ENNReal.coe_expNeg_tsum]
    congr 1 with n
    exact (hb n).symm
  simp_rw [hpart, htprod]
  exact (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
    (ENNReal.tendsto_nat_tsum b)

private lemma lintegral_tprod_expNeg_mark [MeasurableSpace α] [MeasurableSpace Ω]
    {P : PMF α} {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    {f : ℝ≥0 × α → ℝ≥0∞} (hf : Measurable f)
    (t : ℕ → ℝ≥0) :
    ∫⁻ ω, ∏' n, (ENNReal.expNeg (f (t n, X n ω)) : ℝ≥0∞) ∂μ =
      ∏' n, ∫⁻ x, (ENNReal.expNeg (f (t n, x)) : ℝ≥0∞) ∂P.toMeasure := by
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => (ENNReal.expNeg (f (t n, X n ω)) : ℝ≥0∞)
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (hf.comp (measurable_const.prodMk (hX_meas n))))
  have hg_indep : iIndepFun g μ := by
    refine hX_indep.comp (fun n x => (ENNReal.expNeg (f (t n, x)) : ℝ≥0∞)) ?_
    intro n
    exact measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (hf.comp (measurable_const.prodMk measurable_id)))
  have hpart_eq : ∀ N : ℕ,
      ∫⁻ ω, ∏ n ∈ Finset.range N, g n ω ∂μ =
        ∏ n ∈ Finset.range N, ∫⁻ x, (ENNReal.expNeg (f (t n, x)) : ℝ≥0∞) ∂P.toMeasure := by
    intro N
    induction N with
    | zero =>
      simp
    | succ N ih =>
      simp_rw [Finset.prod_range_succ]
      have hind_pair := hg_indep.indepFun_finsetProd_of_notMem hg_meas
        (Finset.notMem_range_self (n := N))
      have hprod_meas : Measurable (∏ j ∈ Finset.range N, g j) := by
        have hfun_eq : (∏ j ∈ Finset.range N, g j) = fun ω => ∏ j ∈ Finset.range N, g j ω := by
          funext ω; simp [Finset.prod_apply]
        rw [hfun_eq]
        exact Finset.measurable_prod (Finset.range N) fun n _ => hg_meas n
      have hmul_int : ∫⁻ ω, ((∏ j ∈ Finset.range N, g j) * g N) ω ∂μ =
          (∫⁻ ω, (∏ j ∈ Finset.range N, g j) ω ∂μ) * ∫⁻ ω, g N ω ∂μ :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hprod_meas (hg_meas N) hind_pair
      have hmul_int' : ∫⁻ ω, (∏ n ∈ Finset.range N, g n ω) * g N ω ∂μ =
          (∏ n ∈ Finset.range N, ∫⁻ x, (ENNReal.expNeg (f (t n, x)) : ℝ≥0∞) ∂P.toMeasure) *
            ∫⁻ ω, g N ω ∂μ := by
        simpa only [Finset.prod_apply, Pi.mul_apply, ih] using hmul_int
      rw [hmul_int']
      congr 1
      have hmap : Measure.map (X N) μ = P.toMeasure := (hX_law N).map_eq
      have hφ : Measurable (fun x => (ENNReal.expNeg (f (t N, x)) : ℝ≥0∞)) :=
        measurable_coe_nnreal_ennreal.comp
          (ENNReal.measurable_expNeg.comp (hf.comp (measurable_const.prodMk measurable_id)))
      rw [← hmap, lintegral_map hφ (hX_meas N)]
  have hanti : ∀ᵐ ω ∂μ, Antitone (fun N : ℕ => ∏ n ∈ Finset.range N, g n ω) := by
    refine ae_of_all _ fun ω m n hmn => ?_
    exact Finset.prod_le_prod_of_subset_of_le_one (Finset.range_mono hmn)
      (fun i _ _ => ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, g n ω) atTop
      (𝓝 (∏' n, g n ω)) :=
    ae_of_all _ fun ω => tendsto_finset_range_prod_of_le_one fun n =>
      ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  have hlim_lhs : Tendsto (fun N : ℕ => ∫⁻ ω, ∏ n ∈ Finset.range N, g n ω ∂μ) atTop
      (𝓝 (∫⁻ ω, ∏' n, g n ω ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun N => (Finset.measurable_prod _ fun n _ => hg_meas n).aemeasurable)
      hanti ?_ htend
    have h0 : (fun ω => ∏ n ∈ Finset.range 0, g n ω) = fun _ => (1 : ℝ≥0∞) := by
      ext ω; simp
    rw [h0, lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_ne_top
  have hlim_rhs : Tendsto
      (fun N : ℕ => ∏ n ∈ Finset.range N,
        ∫⁻ x, (ENNReal.expNeg (f (t n, x)) : ℝ≥0∞) ∂P.toMeasure)
      atTop (𝓝 (∏' n, ∫⁻ x, (ENNReal.expNeg (f (t n, x)) : ℝ≥0∞) ∂P.toMeasure)) := by
    refine tendsto_finset_range_prod_of_le_one fun n => ?_
    calc ∫⁻ x, (ENNReal.expNeg (f (t n, x)) : ℝ≥0∞) ∂P.toMeasure
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P.toMeasure :=
        lintegral_mono fun x => ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  simp_rw [hpart_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- The marked arrival process `markedArrivalMeasure X T` is a Poisson random measure on
$\mathbb{R}_{\ge 0} \times \mathcal{X}$ with intensity
`nnvolume ⊗ₘ Kernel.const ℝ≥0 P.toMeasure`. -/
theorem isPoissonRandomMeasure_markedArrivalMeasure
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : PMF α} {μ : Measure Ω} {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    IsPoissonRandomMeasure μ (markedArrivalMeasure X T)
      (nnvolume ⊗ₘ Kernel.const ℝ≥0 P.toMeasure) := by
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hT_meas : ∀ n, Measurable (T n) := measurable_arrivals_of_isUnitPoissonArrivals hT
  have hPRM_T := isPoissonRandomMeasure_arrivals hT
  refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
    (measurable_markedArrivalMeasure hX_meas hT_meas) fun f hf => ?_
  let φ : ℝ≥0 → ℝ≥0∞ := fun u => ∫⁻ x, (ENNReal.expNeg (f (u, x)) : ℝ≥0∞) ∂P.toMeasure
  have hφ_meas : Measurable φ :=
    (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp hf)).lintegral_prod_right'
  have hφ_le_one : ∀ u, φ u ≤ 1 := fun u => by
    calc φ u ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P.toMeasure :=
          lintegral_mono fun x => ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  let ψ : ℝ≥0 → ℝ≥0∞ := fun u => (-ENNReal.log (φ u)).toENNReal
  have hψ_meas : Measurable ψ :=
    measurable_ereal_toENNReal.comp (measurable_neg.comp (ENNReal.measurable_log.comp hφ_meas))
  have hexpNeg_ψ : ∀ u, (ENNReal.expNeg (ψ u) : ℝ≥0∞) = φ u :=
    fun u => expNeg_neg_log_toENNReal (hφ_le_one u)
  let Xseq : Ω → ℕ → α := fun ω n => X n ω
  let Tseq : Ω → ℕ → ℝ≥0 := fun ω n => T n ω
  have hX_all_meas : Measurable Xseq := Measurable.of_eval hX_meas
  have hT_all_meas : Measurable Tseq := Measurable.of_eval hT_meas
  have hmap_prod : μ.map (fun ω => (Xseq ω, Tseq ω)) = (μ.map Xseq).prod (μ.map Tseq) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_all_meas.aemeasurable hT_all_meas.aemeasurable).mp
      hXT_indep
  have hF_meas : Measurable (fun p : (ℕ → α) × (ℕ → ℝ≥0) =>
      ∏' n, (ENNReal.expNeg (f (p.2 n, p.1 n)) : ℝ≥0∞)) := by
    refine Measurable.tprod fun n => ?_
    exact measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (hf.comp
        ((measurable_pi_apply n).comp measurable_snd |>.prodMk
          ((measurable_pi_apply n).comp measurable_fst))))
  have hLHS : μ.laplaceFunctional (markedArrivalMeasure X T) f =
      ∫⁻ ω, ∏' n, φ (T n ω) ∂μ := by
    rw [Measure.laplaceFunctional_def]
    have h_eq1 :
        (fun ω => (ENNReal.expNeg (∫⁻ p, f p ∂markedArrivalMeasure X T ω) : ℝ≥0∞)) =
        fun ω => ∏' n, (ENNReal.expNeg (f (T n ω, X n ω)) : ℝ≥0∞) := by
      ext ω
      rw [markedArrivalMeasure_def, lintegral_sum_measure, ENNReal.coe_expNeg_tsum]
      congr 1 with n
      rw [lintegral_dirac' _ hf]
    rw [h_eq1]
    have h_map1 : ∫⁻ ω, ∏' n, (ENNReal.expNeg (f (T n ω, X n ω)) : ℝ≥0∞) ∂μ =
        ∫⁻ p : (ℕ → α) × (ℕ → ℝ≥0),
          ∏' n, (ENNReal.expNeg (f (p.2 n, p.1 n)) : ℝ≥0∞)
            ∂(μ.map (fun ω => (Xseq ω, Tseq ω))) := by
      rw [lintegral_map hF_meas (hX_all_meas.prodMk hT_all_meas)]
    rw [h_map1, hmap_prod, lintegral_prod _ hF_meas.aemeasurable]
    have h_swap : ∫⁻ xseq : ℕ → α, ∫⁻ t : ℕ → ℝ≥0,
        ∏' n, (ENNReal.expNeg (f (t n, xseq n)) : ℝ≥0∞) ∂(μ.map Tseq) ∂(μ.map Xseq) =
        ∫⁻ t : ℕ → ℝ≥0, ∫⁻ xseq : ℕ → α,
          ∏' n, (ENNReal.expNeg (f (t n, xseq n)) : ℝ≥0∞) ∂(μ.map Xseq) ∂(μ.map Tseq) :=
      lintegral_lintegral_swap hF_meas.aemeasurable
    rw [h_swap]
    have h_xint : ∀ t : ℕ → ℝ≥0,
        ∫⁻ xseq : ℕ → α, ∏' n, (ENNReal.expNeg (f (t n, xseq n)) : ℝ≥0∞) ∂(μ.map Xseq) =
          ∏' n, φ (t n) := by
      intro t
      have hgX : Measurable (fun xseq : ℕ → α =>
          ∏' n, (ENNReal.expNeg (f (t n, xseq n)) : ℝ≥0∞)) :=
        hF_meas.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_map hgX hX_all_meas]
      exact lintegral_tprod_expNeg_mark hX_meas hX_indep hX_law hf t
    simp_rw [h_xint]
    have hφT_meas : Measurable (fun t : ℕ → ℝ≥0 => ∏' n, φ (t n)) :=
      Measurable.tprod fun n => hφ_meas.comp (measurable_pi_apply n)
    rw [lintegral_map hφT_meas hT_all_meas]
  have hRHS_T : ∫⁻ ω, ∏' n, φ (T n ω) ∂μ =
      (ENNReal.expNeg (∫⁻ u, 1 - φ u ∂nnvolume) : ℝ≥0∞) := by
    have hL := hPRM_T.laplaceFunctional_eq_expNeg hψ_meas
    rw [Measure.laplaceFunctional_def] at hL
    have h_eq2 : (fun ω => (ENNReal.expNeg (∫⁻ u, ψ u ∂Measure.sum fun n =>
        Measure.dirac (T n ω)) : ℝ≥0∞)) = fun ω => ∏' n, φ (T n ω) := by
      ext ω
      rw [lintegral_sum_measure, ENNReal.coe_expNeg_tsum]
      congr 1 with n
      rw [lintegral_dirac' _ hψ_meas, hexpNeg_ψ]
    rw [h_eq2] at hL
    simp_rw [hexpNeg_ψ] at hL
    exact hL
  have h_int_eq : ∫⁻ u, 1 - φ u ∂nnvolume =
      ∫⁻ p, (1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) ∂(nnvolume ⊗ₘ Kernel.const ℝ≥0 P.toMeasure) := by
    have h1sub_meas : Measurable (fun p : ℝ≥0 × α => 1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) :=
      measurable_const.sub (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp hf))
    rw [Measure.lintegral_compProd h1sub_meas]
    congr 1 with u
    have hsub_u := lintegral_sub
      (μ := P.toMeasure)
      (f := fun _ : α => (1 : ℝ≥0∞))
      (g := fun x : α => (ENNReal.expNeg (f (u, x)) : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (hf.comp (measurable_const.prodMk measurable_id))))
      (by simp [φ, ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one u)])
      (ae_of_all _ fun x => ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
    simpa [φ] using hsub_u.symm
  rw [hLHS, hRHS_T, h_int_eq]

/-- The mark-`x` arrival subprocess $\sum_{n : X_n = x} \delta_{T_n}$ on $\mathbb{R}_{\ge 0}$. -/
def markedSubprocess [MeasurableSpace α] (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0)
    (x : α) (ω : Ω) : Measure ℝ≥0 :=
  ((markedArrivalMeasure X T ω).restrict (Set.univ ×ˢ {x})).map Prod.fst

/-- Unfolding lemma for `markedSubprocess`. -/
theorem markedSubprocess_def [MeasurableSpace α] (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0)
    (x : α) (ω : Ω) :
    markedSubprocess X T x ω =
      ((markedArrivalMeasure X T ω).restrict (Set.univ ×ˢ {x})).map Prod.fst := by
  unfold markedSubprocess
  rfl

/-- Evaluation of `markedSubprocess X T x ω` on a measurable set `B : Set ℝ≥0`. -/
theorem markedSubprocess_apply [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0) (x : α) (ω : Ω) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    markedSubprocess X T x ω B =
      ∑' n : ℕ, ({n : ℕ | X n ω = x ∧ T n ω ∈ B}.indicator (fun _ => (1 : ℝ≥0∞)) n) := by
  have hA : MeasurableSet ((Prod.fst ⁻¹' B) ∩ (Set.univ ×ˢ ({x} : Set α))) :=
    (measurable_fst hB).inter (MeasurableSet.univ.prod (MeasurableSet.singleton x))
  rw [markedSubprocess_def, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB), markedArrivalMeasure_def,
    Measure.sum_apply _ hA]
  congr 1 with n
  rw [Measure.dirac_apply' _ hA]
  by_cases h : X n ω = x ∧ T n ω ∈ B
  · have hmem : (T n ω, X n ω) ∈ (Prod.fst ⁻¹' B) ∩ (Set.univ ×ˢ ({x} : Set α)) :=
      ⟨h.2, trivial, h.1⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h]
    rfl
  · have hnot : (T n ω, X n ω) ∉ (Prod.fst ⁻¹' B) ∩ (Set.univ ×ˢ ({x} : Set α)) := by
      rintro ⟨h1, _, h2⟩
      exact h ⟨h2, h1⟩
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h]

/-- Measurability of `markedSubprocess X T x`. -/
theorem measurable_markedSubprocess [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n)) (hT_meas : ∀ n, Measurable (T n)) (x : α) :
    Measurable (markedSubprocess X T x) := by
  have hfun : markedSubprocess X T x =
      fun ω => ((markedArrivalMeasure X T ω).restrict (Set.univ ×ˢ {x})).map Prod.fst := by
    ext ω; rw [markedSubprocess_def]
  rw [hfun]
  have hA : MeasurableSet (Set.univ ×ˢ ({x} : Set α) : Set (ℝ≥0 × α)) :=
    MeasurableSet.univ.prod (MeasurableSet.singleton x)
  have h1 : Measurable fun μ : Measure (ℝ≥0 × α) => μ.map Prod.fst :=
    Measure.measurable_map _ measurable_fst
  have h2 : Measurable fun μ : Measure (ℝ≥0 × α) => μ.restrict (Set.univ ×ˢ {x}) := by
    refine Measure.measurable_of_measurable_coe
      (fun μ : Measure (ℝ≥0 × α) => μ.restrict (Set.univ ×ˢ {x})) fun s hs => ?_
    simp_rw [Measure.restrict_apply hs]
    exact @Measure.measurable_coe (ℝ≥0 × α) _ (s ∩ (Set.univ ×ˢ {x})) (hs.inter hA)
  exact h1.comp (h2.comp (measurable_markedArrivalMeasure hX_meas hT_meas))

/-- The mark-`x` subprocesses `markedSubprocess X T x` ($x \in \mathcal{X}$) are mutually
independent under `μ`. -/
theorem markedSubprocess_iIndepFun [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : PMF α} {μ : Measure Ω} {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    iIndepFun (fun x ω => markedSubprocess X T x ω) μ := by
  have hMarked := isPoissonRandomMeasure_markedArrivalMeasure hX_meas hX_indep hX_law hT hXT_indep
  have hCol := (hMarked.colouring_of_compProd
    (fun x => MeasurableSet.univ.prod (MeasurableSet.singleton x)) ?_).1
  · have hfun :
        (fun x ω => ((markedArrivalMeasure X T ω).restrict (Set.univ ×ˢ {x})).map Prod.fst) =
        fun x ω => markedSubprocess X T x ω := by
      ext x ω; rw [markedSubprocess_def]
    rwa [hfun] at hCol
  · intro x y hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨_, z⟩ ⟨_, hzx⟩ ⟨_, hzy⟩
    exact hxy (hzx.symm.trans hzy)

/-- For each `x : α`, `markedSubprocess X T x` is a Poisson random measure with intensity
`P x • nnvolume`. -/
theorem markedSubprocess_isPoissonRandomMeasure [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : PMF α} {μ : Measure Ω} {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    (x : α) :
    IsPoissonRandomMeasure μ (markedSubprocess X T x) (P x • nnvolume) := by
  have hMarked := isPoissonRandomMeasure_markedArrivalMeasure hX_meas hX_indep hX_law hT hXT_indep
  have hAcc := hMarked.acceptance_compProd
    (MeasurableSet.univ.prod (MeasurableSet.singleton x))
  have hint_eq : (nnvolume.withDensity fun u =>
      (Kernel.const ℝ≥0 P.toMeasure) u (Prod.mk u ⁻¹' (Set.univ ×ˢ {x}))) = P x • nnvolume := by
    have hfun : (fun u : ℝ≥0 =>
        (Kernel.const ℝ≥0 P.toMeasure) u (Prod.mk u ⁻¹' (Set.univ ×ˢ {x}))) = fun _ => P x := by
      ext u
      have hpre : Prod.mk u ⁻¹' (Set.univ ×ˢ {x}) = ({x} : Set α) := by
        ext z; simp
      rw [Kernel.const_apply, hpre, P.toMeasure_apply_singleton x MeasurableSet.of_discrete]
    rw [hfun, withDensity_const]
  have hproc_eq :
      (fun ω => ((markedArrivalMeasure X T ω).restrict (Set.univ ×ˢ {x})).map Prod.fst) =
      markedSubprocess X T x := by
    ext ω; rw [markedSubprocess_def]
  rw [hint_eq, hproc_eq] at hAcc
  exact hAcc

end MarkedPoissonProcess

section DilatedSubprocesses

variable {Ω α : Type*}

/-- The dilated mark-`x` subprocess obtained by rescaling arrival times by
$1 / R(x) = P(x) / Q(x)$. -/
def dilatedSubprocess [MeasurableSpace α] (Q P : PMF α) (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0)
    (x : α) (ω : Ω) : Measure ℝ≥0 :=
  (markedSubprocess X T x ω).map (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x))

/-- Unfolding lemma for `dilatedSubprocess`. -/
theorem dilatedSubprocess_def [MeasurableSpace α] (Q P : PMF α) (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0)
    (x : α) (ω : Ω) :
    dilatedSubprocess Q P X T x ω =
      (markedSubprocess X T x ω).map
        (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) := by
  unfold dilatedSubprocess
  rfl

private lemma nnvolume_map_div_pos {r : ℝ} (hr : 0 < r) :
    nnvolume.map (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / r)) = ENNReal.ofReal r • nnvolume := by
  let φ : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal ((t : ℝ) / r)
  let ψ : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal ((t : ℝ) * r)
  have hφ_meas : Measurable φ := by fun_prop
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_mono : StrictMono ψ := by
    intro a b hab
    exact (Real.toNNReal_lt_toNNReal_iff (mul_pos (NNReal.coe_pos.mpr hab.pos) hr)).mpr
      (mul_lt_mul_of_pos_right hab hr)
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  have hψ_top : Tendsto ψ atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨Real.toNNReal ((b : ℝ) / r), fun a ha => ?_⟩
    have ha' : (b : ℝ) / r ≤ (a : ℝ) := (Real.toNNReal_le_iff_le_coe).mp ha
    have hb' : (b : ℝ) ≤ (a : ℝ) * r := (div_le_iff₀ hr).mp ha'
    exact (Real.le_toNNReal_iff_coe_le (mul_nonneg a.coe_nonneg hr.le)).mpr hb'
  have hmap_ψ : (ENNReal.ofReal r • nnvolume).map ψ = nnvolume := by
    refine TauCeti.Probability.map_eq_nnvolume_of_Iic hψ_cont hψ_mono hψ_zero hψ_top fun t => ?_
    dsimp only [ψ]
    rw [smul_apply, smul_eq_mul, TauCeti.nnvolume_Iic,
      ← ENNReal.ofReal_coe_nnreal, mul_comm, ← ENNReal.ofReal_mul (NNReal.coe_nonneg t),
      ENNReal.ofReal_eq_coe_nnreal (mul_nonneg t.coe_nonneg hr.le)]
    congr 1
    exact (Real.toNNReal_of_nonneg (mul_nonneg t.coe_nonneg hr.le)).symm
  have hcomp : φ ∘ ψ = id := by
    ext t
    simp only [Function.comp_apply, id_eq, φ, ψ]
    rw [Real.coe_toNNReal ((t : ℝ) * r) (mul_nonneg t.coe_nonneg hr.le),
      mul_div_cancel_right₀ _ hr.ne', Real.toNNReal_coe]
  calc nnvolume.map φ = ((ENNReal.ofReal r • nnvolume).map ψ).map φ := by rw [hmap_ψ]
    _ = (ENNReal.ofReal r • nnvolume).map (φ ∘ ψ) := Measure.map_map hφ_meas hψ_cont.measurable
    _ = ENNReal.ofReal r • nnvolume := by rw [hcomp, Measure.map_id]

/-- For each `x ∈ Q.support` (with `Q.support ⊆ P.support`), `dilatedSubprocess Q P X T x` is a
Poisson random measure with intensity `Q x • nnvolume`. -/
theorem isPoissonRandomMeasure_dilatedSubprocess
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x : α} (hx : x ∈ Q.support) :
    IsPoissonRandomMeasure μ (dilatedSubprocess Q P X T x) (Q x • nnvolume) := by
  have hSub := markedSubprocess_isPoissonRandomMeasure hX_meas hX_indep hX_law hT hXT_indep x
  have hr : 0 < likelihoodRatio Q P x := likelihoodRatio_pos hsub hx
  have hφ_meas : Measurable (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) := by
    fun_prop
  have hMap := hSub.map hφ_meas
  have hInt : (P x • nnvolume).map
      (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) = Q x • nnvolume := by
    rw [Measure.map_smul _ hφ_meas.aemeasurable, nnvolume_map_div_pos hr, smul_smul]
    congr 1
    have hxP : x ∈ P.support := hsub hx
    have hP_pos : 0 < (P x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff P x).mp hxP) (P.apply_ne_top x)
    have hmul : (P x).toReal * ((Q x).toReal / (P x).toReal) = (Q x).toReal :=
      mul_div_cancel₀ _ hP_pos.ne'
    rw [likelihoodRatio_def, ← ENNReal.ofReal_toReal (P.apply_ne_top x),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, hmul,
      ENNReal.ofReal_toReal (Q.apply_ne_top x)]
  have hproc_eq : (fun ω =>
      (markedSubprocess X T x ω).map
        (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x))) =
      dilatedSubprocess Q P X T x := by
    ext ω; rw [dilatedSubprocess_def]
  rw [hInt, hproc_eq] at hMap
  exact hMap

/-- The first arrival time of the dilated mark-`x` subprocess in $\mathbb{R}$. -/
def firstDilatedArrival [MeasurableSpace α] (Q P : PMF α) (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0)
    (x : α) (ω : Ω) : ℝ :=
  ((dilatedSubprocess Q P X T x ω).occurrenceTime 0).toReal

/-- Unfolding lemma for `firstDilatedArrival`. -/
theorem firstDilatedArrival_def [MeasurableSpace α] (Q P : PMF α) (X : ℕ → Ω → α) (T : ℕ → Ω → ℝ≥0)
    (x : α) (ω : Ω) :
    firstDilatedArrival Q P X T x ω =
      ((dilatedSubprocess Q P X T x ω).occurrenceTime 0).toReal := by
  unfold firstDilatedArrival
  rfl

/-- Measurability of `firstDilatedArrival Q P X T x`. -/
theorem measurable_firstDilatedArrival [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] (Q P : PMF α) {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n)) (hT_meas : ∀ n, Measurable (T n)) (x : α) :
    Measurable (firstDilatedArrival Q P X T x) := by
  have hfun : firstDilatedArrival Q P X T x =
      fun ω => ((dilatedSubprocess Q P X T x ω).occurrenceTime 0).toReal := by
    ext ω; rw [firstDilatedArrival_def]
  rw [hfun]
  have hφ_meas : Measurable (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) := by
    fun_prop
  have hmap_meas : Measurable fun μ : Measure ℝ≥0 =>
      μ.map (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) :=
    Measure.measurable_map _ hφ_meas
  have hdil_eq : dilatedSubprocess Q P X T x =
      fun ω => (markedSubprocess X T x ω).map
        (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) := by
    ext ω; rw [dilatedSubprocess_def]
  rw [hdil_eq]
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_occurrenceTime 0).comp
      (hmap_meas.comp (measurable_markedSubprocess hX_meas hT_meas x)))

/-- For each `x ∈ Q.support` (with `Q.support ⊆ P.support`), `firstDilatedArrival Q P X T x` has
exponential distribution `expMeasure (Q x).toReal`. -/
theorem hasLaw_firstDilatedArrival
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x : α} (hx : x ∈ Q.support) :
    HasLaw (firstDilatedArrival Q P X T x) (expMeasure (Q x).toReal) μ := by
  have hDil := isPoissonRandomMeasure_dilatedSubprocess hsub hX_meas hX_indep hX_law hT hXT_indep hx
  have hQx_pos : 0 < (Q x).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff Q x).mp hx) (Q.apply_ne_top x)
  have hDil' : IsPoissonRandomMeasure μ (dilatedSubprocess Q P X T x)
      (ENNReal.ofReal (Q x).toReal • nnvolume) := by
    simpa [ENNReal.ofReal_toReal (Q.apply_ne_top x)] using hDil
  have hInter := hDil'.hasLaw_coe_interarrivalTime hQx_pos 0
  have heq : (fun ω => ((dilatedSubprocess Q P X T x ω).interarrivalTime 0 : ℝ)) =
      firstDilatedArrival Q P X T x := by
    ext ω
    rw [firstDilatedArrival_def, Measure.interarrivalTime_zero]
    rfl
  rwa [heq] at hInter

/-- The first dilated arrival times `(firstDilatedArrival Q P X T x)_{x ∈ Q.support}` are mutually
independent under `μ`. -/
theorem iIndepFun_firstDilatedArrival
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    iIndepFun (fun x : Q.support => firstDilatedArrival Q P X T x.1) μ := by
  have hInd := markedSubprocess_iIndepFun hX_meas hX_indep hX_law hT hXT_indep
  have hComp : iIndepFun (fun (x : α) (ω : Ω) =>
      (((markedSubprocess X T x ω).map
        (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x))).occurrenceTime
        0).toReal) μ := by
    refine hInd.comp
      (g := fun (x : α) (ν : Measure ℝ≥0) =>
        ((ν.map (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x))).occurrenceTime
          0).toReal)
      (hg := fun x => ?_)
    have hφ_meas : Measurable (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x)) := by
      fun_prop
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_occurrenceTime 0).comp (Measure.measurable_map _ hφ_meas))
  have hSub := hComp.precomp (g := ((↑) : Q.support → α)) Subtype.val_injective
  have hfun : (fun x : Q.support => fun ω =>
      (((markedSubprocess X T x.1 ω).map
        (fun t : ℝ≥0 => Real.toNNReal ((t : ℝ) / likelihoodRatio Q P x.1))).occurrenceTime
        0).toReal) =
      fun x : Q.support => firstDilatedArrival Q P X T x.1 := by
    ext x ω
    rw [firstDilatedArrival_def, dilatedSubprocess_def]
  rwa [hfun] at hSub

end DilatedSubprocesses

section PoissonRaceCorrectness

variable {Ω α : Type*}

private def GoodRacePath [MeasurableSpace α] (P Q : PMF α) (X : ℕ → Ω → α)
    (T : ℕ → Ω → ℝ≥0) (ω : Ω) : Prop :=
  StrictMono (fun n => T n ω) ∧
  Tendsto (fun n => T n ω) atTop atTop ∧
  (∀ x ∈ P.support, ∃ᶠ n in atTop, X n ω = x) ∧
  (∀ x ∈ Q.support, 0 < firstDilatedArrival Q P X T x ω) ∧
  (∀ x ∈ Q.support, ∀ y ∈ Q.support, x ≠ y →
    firstDilatedArrival Q P X T x ω ≠ firstDilatedArrival Q P X T y ω)

private lemma ae_goodRacePath [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    ∀ᵐ ω ∂μ, GoodRacePath P Q X T ω := by
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hT_meas : ∀ n, Measurable (T n) := measurable_arrivals_of_isUnitPoissonArrivals hT
  have hT_mono : ∀ᵐ ω ∂μ, StrictMono (fun n => T n ω) := by
    rcases (isUnitPoissonArrivals_iff μ T).mp hT with ⟨τ, _, _, hτ_law, hT_eq⟩
    have hτ_pos : ∀ᵐ ω ∂μ, ∀ n, 0 < τ n ω := by
      refine ae_all_iff.mpr fun n => ?_
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hτ_law n)] with ω hω
      exact NNReal.coe_pos.mp hω
    filter_upwards [hτ_pos] with ω hω
    have hfun : (fun n => T n ω) = fun n => TauCeti.Probability.arrival τ (n + 1) ω := by
      ext n; rw [hT_eq n]
    rw [hfun]
    exact TauCeti.Probability.strictMono_arrival_succ (T := τ) fun n => hω (n + 1)
  have hT_top : ∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop atTop := by
    rcases (isUnitPoissonArrivals_iff μ T).mp hT with ⟨τ, _, hτ_indep, hτ_law, hT_eq⟩
    filter_upwards
      [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure (r := 1) hτ_indep hτ_law]
      with ω hω
    have hfun : (fun n => T n ω) = fun n => TauCeti.Probability.arrival τ (n + 1) ω := by
      ext n; rw [hT_eq n]
    rw [hfun]
    exact hω.comp (tendsto_add_atTop_nat 1)
  have hX_freq : ∀ᵐ ω ∂μ, ∀ x ∈ P.support, ∃ᶠ n in atTop, X n ω = x := by
    have hIID : IsIIDSample X P.toMeasure μ :=
      isIIDSample_iff.mpr ⟨hX_indep, hX_meas, fun n => (hX_law n).map_eq⟩
    refine (ae_ball_iff (Set.to_countable P.support)).mpr fun x hx => ?_
    have hPx : P.toMeasure {x} ≠ 0 := by
      rw [P.toMeasure_apply_singleton x MeasurableSet.of_discrete]
      exact (PMF.mem_support_iff P x).mp hx
    simpa only [mem_singleton_iff] using
      hIID.ae_frequently_mem_of_measure_ne_zero (MeasurableSet.singleton x) hPx
  have hW_pos : ∀ᵐ ω ∂μ, ∀ x ∈ Q.support, 0 < firstDilatedArrival Q P X T x ω := by
    refine (ae_ball_iff (Set.to_countable Q.support)).mpr fun x hx => ?_
    exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep hx)
  have hW_inj : ∀ᵐ ω ∂μ, ∀ x ∈ Q.support, ∀ y ∈ Q.support, x ≠ y →
      firstDilatedArrival Q P X T x ω ≠ firstDilatedArrival Q P X T y ω := by
    refine (ae_ball_iff (Set.to_countable Q.support)).mpr fun x hx => ?_
    refine (ae_ball_iff (Set.to_countable Q.support)).mpr fun y hy => ?_
    by_cases hxy : x = y
    · exact ae_of_all _ fun _ hne => (hne hxy).elim
    · have hInd := iIndepFun_firstDilatedArrival (Q := Q) hX_meas hX_indep hX_law hT hXT_indep
      have hne_sub : (⟨x, hx⟩ : Q.support) ≠ ⟨y, hy⟩ := by
        intro h; exact hxy (congrArg Subtype.val h)
      have hPair : IndepFun (firstDilatedArrival Q P X T x) (firstDilatedArrival Q P X T y) μ :=
        hInd.indepFun hne_sub
      have hWx_meas : Measurable (firstDilatedArrival Q P X T x) :=
        measurable_firstDilatedArrival Q P hX_meas hT_meas x
      have hWy_meas : Measurable (firstDilatedArrival Q P X T y) :=
        measurable_firstDilatedArrival Q P hX_meas hT_meas y
      have hLawx := hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep hx
      have hLawy := hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep hy
      have hmap : μ.map (fun ω =>
          (firstDilatedArrival Q P X T x ω, firstDilatedArrival Q P X T y ω)) =
          (expMeasure (Q x).toReal).prod (expMeasure (Q y).toReal) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hWx_meas.aemeasurable
          hWy_meas.aemeasurable).mp hPair, hLawx.map_eq, hLawy.map_eq]
      let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
      have hdiag_meas : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
      have : IsProbabilityMeasure (expMeasure (Q y).toReal) :=
        isProbabilityMeasure_expMeasure
          (ENNReal.toReal_pos ((PMF.mem_support_iff Q y).mp hy) (Q.apply_ne_top y))
      have hnull :
          μ {ω | firstDilatedArrival Q P X T x ω = firstDilatedArrival Q P X T y ω} = 0 := by
        have hpre : {ω | firstDilatedArrival Q P X T x ω = firstDilatedArrival Q P X T y ω} =
            (fun ω => (firstDilatedArrival Q P X T x ω,
              firstDilatedArrival Q P X T y ω)) ⁻¹' diag := rfl
        rw [hpre, ← Measure.map_apply (hWx_meas.prodMk hWy_meas) hdiag_meas, hmap,
          Measure.measure_prod_null hdiag_meas]
        refine ae_of_all _ fun s => ?_
        have hsec : Prod.mk s ⁻¹' diag = ({s} : Set ℝ) := by
          ext t; simp [diag, eq_comm]
        simp [hsec, measure_singleton]
      have hae_ne : ∀ᵐ ω ∂μ,
          firstDilatedArrival Q P X T x ω ≠ firstDilatedArrival Q P X T y ω :=
        ae_iff.mpr (by simpa [ne_eq] using hnull)
      filter_upwards [hae_ne] with ω hω _ using hω
  filter_upwards [hT_mono, hT_top, hX_freq, hW_pos, hW_inj] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma exists_first_hit_of_goodRacePath
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hgood : GoodRacePath P Q X T ω) {x : α} (hx : x ∈ Q.support) :
    ∃ n_x : ℕ,
      X n_x ω = x ∧
      (∀ m : ℕ, X m ω = x → n_x ≤ m) ∧
      firstDilatedArrival Q P X T x ω = (T n_x ω : ℝ) / likelihoodRatio Q P x ∧
      scaledArrival Q P X T n_x ω = ENNReal.ofReal (firstDilatedArrival Q P X T x ω) ∧
      (∀ m : ℕ, X m ω = x → m ≠ n_x →
        scaledArrival Q P X T n_x ω < scaledArrival Q P X T m ω) := by
  classical
  have h_ex : ∃ n, X n ω = x := (hgood.2.2.1 x (hsub hx)).exists
  let n_x : ℕ := Nat.find h_ex
  have hn_spec : X n_x ω = x := Nat.find_spec h_ex
  have hn_min : ∀ m, X m ω = x → n_x ≤ m := fun m hm => Nat.find_min' h_ex hm
  have hr : 0 < likelihoodRatio Q P x := likelihoodRatio_pos hsub hx
  have hmark_Iic : ∀ t : ℝ≥0,
      (1 : ℝ≥0∞) ≤ markedSubprocess X T x ω (Iic t) ↔ T n_x ω ≤ t := by
    intro t
    rw [markedSubprocess_apply X T x ω measurableSet_Iic]
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have hzero : (∑' n : ℕ,
          {n : ℕ | X n ω = x ∧ T n ω ∈ Iic t}.indicator (fun _ => (1 : ℝ≥0∞)) n) = 0 := by
        refine tsum_eq_zero_iff.mpr fun m => ?_
        rw [Set.indicator_apply_eq_zero]
        rintro ⟨hm, hmt⟩
        have hTm : T n_x ω ≤ T m ω := hgood.1.monotone (hn_min m hm)
        exact absurd (hTm.trans hmt) (not_le.mpr hlt)
      exact not_le.mpr zero_lt_one (hzero ▸ hle)
    · intro hle
      have hmem : n_x ∈ {n : ℕ | X n ω = x ∧ T n ω ∈ Iic t} := ⟨hn_spec, hle⟩
      calc (1 : ℝ≥0∞) =
          {n : ℕ | X n ω = x ∧ T n ω ∈ Iic t}.indicator (fun _ => (1 : ℝ≥0∞)) n_x :=
          (Set.indicator_of_mem hmem (fun _ => (1 : ℝ≥0∞))).symm
        _ ≤ ∑' m : ℕ,
          {n : ℕ | X n ω = x ∧ T n ω ∈ Iic t}.indicator (fun _ => (1 : ℝ≥0∞)) m :=
          le_tsum (f := fun m : ℕ =>
            {n : ℕ | X n ω = x ∧ T n ω ∈ Iic t}.indicator (fun _ => (1 : ℝ≥0∞)) m) n_x
  let s₀ : ℝ≥0 := Real.toNNReal ((T n_x ω : ℝ) / likelihoodRatio Q P x)
  have hs₀_coe : (s₀ : ℝ) = (T n_x ω : ℝ) / likelihoodRatio Q P x :=
    Real.coe_toNNReal _ (div_nonneg (T n_x ω).coe_nonneg hr.le)
  have hdil_Iic : ∀ t : ℝ≥0,
      (1 : ℝ≥0∞) ≤ dilatedSubprocess Q P X T x ω (Iic t) ↔ s₀ ≤ t := by
    intro t
    let φ : ℝ≥0 → ℝ≥0 := fun u => Real.toNNReal ((u : ℝ) / likelihoodRatio Q P x)
    have hφ_meas : Measurable φ := by fun_prop
    rw [dilatedSubprocess_def, Measure.map_apply hφ_meas measurableSet_Iic]
    have hpre : φ ⁻¹' Iic t = Iic (Real.toNNReal ((t : ℝ) * likelihoodRatio Q P x)) := by
      ext u
      simp only [φ, mem_preimage, mem_Iic, Real.toNNReal_le_iff_le_coe]
      constructor
      · intro h
        exact (Real.le_toNNReal_iff_coe_le (mul_nonneg t.coe_nonneg hr.le)).mpr
          ((div_le_iff₀ hr).mp h)
      · intro h
        exact (div_le_iff₀ hr).mpr
          ((Real.le_toNNReal_iff_coe_le (mul_nonneg t.coe_nonneg hr.le)).mp h)
    rw [hpre, hmark_Iic]
    simp only [s₀, Real.toNNReal_le_iff_le_coe, Real.le_toNNReal_iff_coe_le
      (mul_nonneg t.coe_nonneg hr.le)]
    exact (div_le_iff₀ hr).symm
  have hocc : (dilatedSubprocess Q P X T x ω).occurrenceTime 0 = (s₀ : ℝ≥0∞) := by
    rw [Measure.occurrenceTime_def]
    simp only [Nat.cast_zero, zero_add]
    refine le_antisymm ?_ ?_
    · exact iInf₂_le s₀ ((hdil_Iic s₀).mpr le_rfl)
    · refine le_iInf₂ fun t ht => ?_
      exact ENNReal.coe_le_coe.mpr ((hdil_Iic t).mp ht)
  have hfirst : firstDilatedArrival Q P X T x ω = (T n_x ω : ℝ) / likelihoodRatio Q P x := by
    rw [firstDilatedArrival_def, hocc, ENNReal.coe_toReal, hs₀_coe]
  have hQx_ne : Q (X n_x ω) ≠ 0 := by
    rw [hn_spec]
    exact (PMF.mem_support_iff Q x).mp hx
  have hscaled :
      scaledArrival Q P X T n_x ω = ENNReal.ofReal (firstDilatedArrival Q P X T x ω) := by
    rw [scaledArrival_of_ne_zero hQx_ne, hn_spec, hfirst]
  refine ⟨n_x, hn_spec, hn_min, hfirst, hscaled, ?_⟩
  intro m hm hne
  have hlt_idx : n_x < m := lt_of_le_of_ne (hn_min m hm) hne.symm
  have hlt_T : (T n_x ω : ℝ) < (T m ω : ℝ) := NNReal.coe_lt_coe.mpr (hgood.1 hlt_idx)
  have hQm_ne : Q (X m ω) ≠ 0 := by
    rw [hm]
    exact (PMF.mem_support_iff Q x).mp hx
  rw [scaledArrival_of_ne_zero hQx_ne, scaledArrival_of_ne_zero hQm_ne, hn_spec, hm]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (div_pos (NNReal.coe_pos.mpr (pos_of_gt (hgood.1 hlt_idx))) hr)).mpr
      (div_lt_div_of_pos_right hlt_T hr)

private lemma poissonRaceIndex_of_goodRacePath
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hgood : GoodRacePath P Q X T ω) :
    let k := poissonRaceIndex Q P X T ω - 1
    X k ω ∈ Q.support ∧
    (∀ x ∈ Q.support,
      (X k ω = x ↔ ∀ y ∈ Q.support, y ≠ x →
        firstDilatedArrival Q P X T x ω < firstDilatedArrival Q P X T y ω) ∧
      (X k ω = x →
        (T k ω : ℝ) = firstDilatedArrival Q P X T x ω * likelihoodRatio Q P x)) ∧
    ((k : ℕ) : ℝ≥0∞) = ∑ y : α, markedSubprocess X T y ω (Set.Iio (T k ω)) := by
  classical
  have hsupp_ne : (Q.support.toFinset).Nonempty := by
    rcases PMF.support_nonempty Q with ⟨x₀, hx₀⟩
    exact ⟨x₀, Set.mem_toFinset.mpr hx₀⟩
  obtain ⟨x_star, hx_star_mem, hx_star_min⟩ :=
    Finset.exists_min_image Q.support.toFinset (fun y => firstDilatedArrival Q P X T y ω) hsupp_ne
  have hx_star : x_star ∈ Q.support := Set.mem_toFinset.mp hx_star_mem
  have hx_star_strict : ∀ y ∈ Q.support, y ≠ x_star →
      firstDilatedArrival Q P X T x_star ω < firstDilatedArrival Q P X T y ω := by
    intro y hy hyx
    have hle := hx_star_min y (Set.mem_toFinset.mpr hy)
    have hne := hgood.2.2.2.2 x_star hx_star y hy hyx.symm
    exact lt_of_le_of_ne hle hne
  obtain ⟨k_star, hk_star_spec, _, hfirst_star, hscaled_star, hstrict_star⟩ :=
    exists_first_hit_of_goodRacePath hsub hgood hx_star
  have hstrict_min : ∀ m : ℕ, m ≠ k_star →
      scaledArrival Q P X T k_star ω < scaledArrival Q P X T m ω := by
    intro m hm
    by_cases hQm : X m ω ∈ Q.support
    · by_cases hmx : X m ω = x_star
      · exact hstrict_star m hmx hm
      · obtain ⟨n_m, _, _, _, hscaled_nm, hstrict_nm⟩ :=
          exists_first_hit_of_goodRacePath hsub hgood hQm
        have hle_nm : scaledArrival Q P X T n_m ω ≤ scaledArrival Q P X T m ω := by
          by_cases hmn : m = n_m
          · rw [hmn]
          · exact (hstrict_nm m rfl hmn).le
        have hlt_star_nm : scaledArrival Q P X T k_star ω < scaledArrival Q P X T n_m ω := by
          rw [hscaled_star, hscaled_nm]
          exact (ENNReal.ofReal_lt_ofReal_iff (hgood.2.2.2.1 (X m ω) hQm)).mpr
            (hx_star_strict (X m ω) hQm hmx)
        exact lt_of_lt_of_le hlt_star_nm hle_nm
    · have hQ0 : Q (X m ω) = 0 := by
        by_contra hne
        exact hQm ((PMF.mem_support_iff Q (X m ω)).mpr hne)
      rw [hscaled_star, scaledArrival_of_eq_zero hQ0]
      exact ENNReal.ofReal_lt_top
  have hle_all : ∀ m : ℕ, scaledArrival Q P X T k_star ω ≤ scaledArrival Q P X T m ω := by
    intro m
    by_cases hm : m = k_star
    · rw [hm]
    · exact (hstrict_min m hm).le
  have hiInf_eq : (⨅ m : ℕ, scaledArrival Q P X T m ω) = scaledArrival Q P X T k_star ω :=
    le_antisymm (iInf_le _ k_star) (le_iInf hle_all)
  have h_att : ∃ n : ℕ, scaledArrival Q P X T n ω = ⨅ m : ℕ, scaledArrival Q P X T m ω :=
    ⟨k_star, hiInf_eq.symm⟩
  have hk_eq : poissonRaceIndex Q P X T ω - 1 = k_star := by
    rw [poissonRaceIndex_def]
    simp only [dite_eq_left, h_att]
    have hspec : scaledArrival Q P X T (Nat.find h_att) ω = scaledArrival Q P X T k_star ω := by
      rw [Nat.find_spec h_att, hiInf_eq]
    have hfind_eq : Nat.find h_att = k_star := by
      by_contra hne
      exact (hstrict_min (Nat.find h_att) hne).ne hspec.symm
    omega
  dsimp only
  rw [hk_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hk_star_spec]
    exact hx_star
  · intro x hx
    constructor
    · constructor
      · intro hkx
        have hxx : x_star = x := hk_star_spec.symm.trans hkx
        subst hxx
        exact hx_star_strict
      · intro hall
        by_contra hne
        have hne_star : x_star ≠ x := fun heq => hne (hk_star_spec.trans heq)
        have h1 := hx_star_strict x hx hne_star.symm
        have h2 := hall x_star hx_star hne_star
        exact lt_asymm h1 h2
    · intro hkx
      have hxx : x_star = x := hk_star_spec.symm.trans hkx
      subst hxx
      have hr : 0 < likelihoodRatio Q P x_star := likelihoodRatio_pos hsub hx_star
      rw [hfirst_star, div_mul_cancel₀ _ hr.ne']
  · simp_rw [markedSubprocess_apply X T _ ω measurableSet_Iio, Set.indicator_apply,
      mem_ofPred_eq]
    rw [← Summable.tsum_finsetSum (fun y _ => CompleteLattice.summable)]
    have hinner : ∀ n : ℕ,
        (∑ y ∈ Finset.univ, if X n ω = y ∧ T n ω ∈ Iio (T k_star ω) then (1 : ℝ≥0∞) else 0) =
          if n < k_star then (1 : ℝ≥0∞) else 0 := by
      intro n
      have hcard : (∑ y : α, if X n ω = y ∧ T n ω ∈ Iio (T k_star ω) then (1 : ℝ≥0∞) else 0) =
          if T n ω < T k_star ω then (1 : ℝ≥0∞) else 0 := by
        by_cases hlt : T n ω < T k_star ω
        · have h1 : (∑ y : α, if X n ω = y ∧ T n ω ∈ Iio (T k_star ω) then (1 : ℝ≥0∞) else 0) =
              ∑ y : α, if y = X n ω then (1 : ℝ≥0∞) else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [hlt, eq_comm]
          rw [h1, Finset.sum_ite_eq' Finset.univ (X n ω),
            ite_eq_left_iff.mpr fun hnot => (hnot (Finset.mem_univ _)).elim,
            ite_eq_left_iff.mpr fun hnot => (hnot hlt).elim]
        · have h0 : (∑ y : α, if X n ω = y ∧ T n ω ∈ Iio (T k_star ω) then (1 : ℝ≥0∞) else 0) =
              ∑ _y : α, (0 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [hlt]
          rw [h0, Finset.sum_const_zero, ite_eq_right_iff.mpr fun hp => (hlt hp).elim]
      have hlt_iff : T n ω < T k_star ω ↔ n < k_star := hgood.1.lt_iff_lt
      rw [hcard]
      by_cases hn : n < k_star
      · rw [ite_eq_left_iff.mpr fun hnot => (hnot (hlt_iff.mpr hn)).elim,
          ite_eq_left_iff.mpr fun hnot => (hnot hn).elim]
      · rw [ite_eq_right_iff.mpr fun hp => (hn (hlt_iff.mp hp)).elim,
          ite_eq_right_iff.mpr fun hp => (hn hp).elim]
    have htsum_inner :
        (∑' b : ℕ, ∑ i : α, if X b ω = i ∧ T b ω ∈ Iio (T k_star ω) then (1 : ℝ≥0∞) else 0) =
          ∑' b : ℕ, if b < k_star then (1 : ℝ≥0∞) else 0 := by
      congr 1 with b
      exact hinner b
    refine Eq.trans ?_ htsum_inner.symm
    rw [tsum_eq_sum (s := Finset.range k_star)]
    · rw [Finset.sum_congr rfl fun b hb => ite_eq_left (Finset.mem_range.mp hb)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      exact ite_eq_right_iff.mpr fun hp => (not_lt.mpr hn hp).elim

/-- Almost-sure card identity for `poissonRaceIndex Q P X T ω - 1`: the number of samples
preceding the winning index equals the total count of all mark subprocesses strictly before
the winning arrival time `T (poissonRaceIndex Q P X T ω - 1) ω`. -/
theorem ae_poissonRaceIndex_sub_one_eq_card
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    ∀ᵐ ω ∂μ, ((poissonRaceIndex Q P X T ω - 1 : ℕ) : ℝ≥0∞) =
      ∑ y : α, markedSubprocess X T y ω (Set.Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) := by
  filter_upwards [ae_goodRacePath hsub hX_meas hX_indep hX_law hT hXT_indep] with ω hgood
  exact (poissonRaceIndex_of_goodRacePath hsub hgood).2.2

/-- Almost-sure characterization of the winning mark `X (poissonRaceIndex Q P X T ω - 1) ω`
and winning arrival time `T (poissonRaceIndex Q P X T ω - 1) ω` in terms of the independent
exponential first dilated arrival times `firstDilatedArrival Q P X T`. -/
theorem ae_winner_eq_iff_firstDilatedArrival
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    ∀ᵐ ω ∂μ, ∀ x ∈ Q.support,
      (X (poissonRaceIndex Q P X T ω - 1) ω = x ↔
        ∀ y ∈ Q.support, y ≠ x →
          firstDilatedArrival Q P X T x ω < firstDilatedArrival Q P X T y ω) ∧
      (X (poissonRaceIndex Q P X T ω - 1) ω = x →
        (T (poissonRaceIndex Q P X T ω - 1) ω : ℝ) =
          firstDilatedArrival Q P X T x ω * likelihoodRatio Q P x) := by
  have : Fintype α := Fintype.ofFinite α
  filter_upwards [ae_goodRacePath hsub hX_meas hX_indep hX_law hT hXT_indep] with ω hgood
  exact (poissonRaceIndex_of_goodRacePath hsub hgood).2.1

private lemma measurable_poissonRaceIndex
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    (Q P : PMF α) {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n)) (hT_meas : ∀ n, Measurable (T n)) :
    Measurable (poissonRaceIndex Q P X T) := by
  classical
  have hS_meas : ∀ n : ℕ, Measurable (scaledArrival Q P X T n) := by
    intro n
    have hfun : scaledArrival Q P X T n = fun ω =>
        if Q (X n ω) = 0 then ∞
        else ENNReal.ofReal ((T n ω : ℝ) / likelihoodRatio Q P (X n ω)) := by
      ext ω; rw [scaledArrival_def]
    rw [hfun]
    have hQ_meas : Measurable (fun a : α => Q a) := fun _ _ => MeasurableSet.of_discrete
    have hR_meas : Measurable (likelihoodRatio Q P) := fun _ _ => MeasurableSet.of_discrete
    have hcond : MeasurableSet {ω | Q (X n ω) = 0} :=
      (hQ_meas.comp (hX_meas n)) (MeasurableSet.singleton 0)
    refine Measurable.ite hcond measurable_const ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact (NNReal.continuous_coe.measurable.comp (hT_meas n)).div
      (hR_meas.comp (hX_meas n))
  have hinf_meas : Measurable (fun ω => ⨅ m : ℕ, scaledArrival Q P X T m ω) :=
    Measurable.iInf hS_meas
  let A : ℕ → Set Ω := fun n =>
    {ω | scaledArrival Q P X T n ω = ⨅ m : ℕ, scaledArrival Q P X T m ω}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) :=
    fun n => measurableSet_eq_fun (hS_meas n) hinf_meas
  have hfib : ∀ k : ℕ, MeasurableSet (poissonRaceIndex Q P X T ⁻¹' {k}) := by
    intro k
    have hpre : poissonRaceIndex Q P X T ⁻¹' {k} =
        (if k = 1 then (⋃ n : ℕ, A n)ᶜ else ∅) ∪
        (if 1 ≤ k then A (k - 1) ∩ ⋂ j < k - 1, (A j)ᶜ else ∅) := by
      ext ω
      by_cases hex : ∃ n : ℕ, scaledArrival Q P X T n ω = ⨅ m : ℕ, scaledArrival Q P X T m ω
      · rw [mem_preimage, mem_singleton_iff, poissonRaceIndex_def, dite_eq_left hex]
        by_cases hk1 : k = 1
        · simp only [hk1, ite_true, le_refl, tsub_self, mem_union, mem_compl_iff, mem_iUnion,
            mem_inter_iff, mem_iInter, mem_ofPred_eq, A]
          constructor
          · intro hf0
            have hf0' : Nat.find hex = 0 := by omega
            right
            exact ⟨hf0' ▸ Nat.find_spec hex, fun j hj => (Nat.not_lt_zero j hj).elim⟩
          · rintro (himp | ⟨h0, _⟩)
            · exact (himp hex).elim
            · have hf_le : Nat.find hex ≤ 0 := Nat.find_min' hex h0
              omega
        · by_cases hk_ge : 1 ≤ k
          · simp only [hk1, ite_false, hk_ge, ite_true, false_or, mem_union, mem_empty_iff_false,
              mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, A]
            constructor
            · intro hk
              have hk_sub : Nat.find hex = k - 1 := by omega
              exact ⟨hk_sub ▸ Nat.find_spec hex, fun j hj => Nat.find_min hex (hk_sub ▸ hj)⟩
            · rintro ⟨hspec, hmin⟩
              have hfind : Nat.find hex = k - 1 := by
                refine le_antisymm (Nat.find_min' hex hspec) ?_
                by_contra hlt
                push Not at hlt
                exact hmin (Nat.find hex) hlt (Nat.find_spec hex)
              omega
          · simp only [hk1, ite_false, hk_ge, mem_union, mem_empty_iff_false, or_self,
              iff_false]
            omega
      · rw [mem_preimage, mem_singleton_iff, poissonRaceIndex_def, dite_eq_right hex]
        by_cases hk1 : k = 1
        · simp only [hk1, ite_true, mem_union, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
            true_iff, A]
          left
          exact hex
        · simp only [hk1, ite_false, mem_union, mem_empty_iff_false, false_or]
          refine ⟨fun h1k => (hk1 h1k.symm).elim, fun hmem => ?_⟩
          by_cases hk_ge : 1 ≤ k
          · simp only [hk_ge, ite_true, mem_inter_iff, mem_ofPred_eq, A] at hmem
            exact (hex ⟨k - 1, hmem.1⟩).elim
          · simp [hk_ge] at hmem
    rw [hpre]
    split_ifs <;> measurability
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion s.to_countable fun k _ => hfib k

private lemma measure_pi_expMeasure_forall_gt {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (i₀ : ι) :
    (Measure.pi (fun i : ι => expMeasure (r i)))
      {w : ι → ℝ | ∀ i : ι, i ≠ i₀ → w i₀ < w i} =
        ENNReal.ofReal (r i₀ / ∑ i : ι, r i) := by
  classical
  have : ∀ i : ι, SigmaFinite (expMeasure (r i)) := fun i => by
    have : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
    infer_instance
  let Tsub := {i : ι // i ≠ i₀}
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun i : ι => expMeasure (r i)) i₀
  let E : Set (ℝ × (Tsub → ℝ)) := {p | ∀ j : Tsub, p.1 < p.2 j}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ j : Tsub, {p : ℝ × (Tsub → ℝ) | p.1 < p.2 j} := by
      ext p; simp [E]
    rw [hE_eq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  have hpre : (Equiv.piSplitAt i₀ (fun _ : ι => ℝ)) ⁻¹' E =
      {w : ι → ℝ | ∀ i : ι, i ≠ i₀ → w i₀ < w i} := by
    ext w
    simp only [mem_preimage, Equiv.piSplitAt_apply, mem_ofPred_eq, E]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h j => h j.1 j.2⟩
  rw [← hpre, hsplit.measure_preimage hE_meas.nullMeasurableSet, Measure.prod_apply hE_meas]
  have hint_fn :
      (fun s : ℝ => (Measure.pi (fun j : Tsub => expMeasure (r j.1))) (Prod.mk s ⁻¹' E)) =
        fun s : ℝ => ∏ j : Tsub, (expMeasure (r j.1)) (Ioi s) := by
    funext s
    have hpre_s : Prod.mk s ⁻¹' E = Set.univ.pi (fun _ : Tsub => Ioi s) := by
      ext w; simp [E]
    rw [hpre_s, Measure.pi_pi]
  have hpdf_meas : ∀ rate : ℝ, Measurable (exponentialPDF rate) :=
    fun rate => (measurable_exponentialPDFReal rate).ennreal_ofReal
  rw [hint_fn, TauCeti.Probability.expMeasure_eq_withDensity (r i₀),
    lintegral_withDensity_eq_lintegral_mul _ (hpdf_meas (r i₀))]
  swap
  · refine Finset.measurable_prod _ fun j _ => ?_
    have hfun_Ioi : (fun s : ℝ => (expMeasure (r j.1)) (Ioi s)) =
        fun s : ℝ => ENNReal.ofReal (if 0 ≤ s then Real.exp (-(r j.1 * s)) else 1) := by
      ext s; rw [TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) s]
    rw [hfun_Ioi]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  let Rrem : ℝ := ∑ j : Tsub, r j.1
  let Rtot : ℝ := ∑ i : ι, r i
  have hRtot_eq : r i₀ + Rrem = Rtot := by
    have herase := Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)
    have hsort : Rrem = ∑ i ∈ Finset.univ.erase i₀, r i :=
      (Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (by simp) r).symm
    linarith
  have hRtot_pos : 0 < Rtot :=
    Finset.sum_pos (fun i _ => hr i) ⟨i₀, Finset.mem_univ i₀⟩
  have hint_eq : (fun s : ℝ => exponentialPDF (r i₀) s *
      ∏ j : Tsub, (expMeasure (r j.1)) (Ioi s)) =
      fun s : ℝ => ENNReal.ofReal (r i₀ / Rtot) * exponentialPDF Rtot s := by
    ext s
    by_cases hs : 0 ≤ s
    · rw [exponentialPDF_of_nonneg hs, exponentialPDF_of_nonneg hs]
      have hprod_j : (∏ j : Tsub, (expMeasure (r j.1)) (Ioi s)) =
          ENNReal.ofReal (Real.exp (-(Rrem * s))) := by
        have hterm : ∀ j : Tsub, (expMeasure (r j.1)) (Ioi s) =
            ENNReal.ofReal (Real.exp (-(r j.1 * s))) := by
          intro j
          rw [TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) s,
            ite_eq_left_iff.mpr fun hnot => (hnot hs).elim]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.exp_nonneg _), ← Real.exp_sum]
        congr 2
        simp_rw [← neg_mul]
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hprod_j, ← ENNReal.ofReal_mul (mul_nonneg (hr i₀).le (Real.exp_nonneg _)),
        ← ENNReal.ofReal_mul (div_nonneg (hr i₀).le hRtot_pos.le)]
      congr 1
      calc r i₀ * Real.exp (-(r i₀ * s)) * Real.exp (-(Rrem * s))
        _ = r i₀ * (Real.exp (-(r i₀ * s)) * Real.exp (-(Rrem * s))) := by ring
        _ = r i₀ * Real.exp (-(r i₀ * s) + -(Rrem * s)) := by rw [← Real.exp_add]
        _ = r i₀ * Real.exp (-(Rtot * s)) := by
              congr 2; rw [← hRtot_eq]; ring
        _ = r i₀ / Rtot * (Rtot * Real.exp (-(Rtot * s))) := by
              rw [← mul_assoc, div_mul_cancel₀ _ hRtot_pos.ne']
    · push Not at hs
      rw [exponentialPDF_of_neg hs, exponentialPDF_of_neg hs, zero_mul, mul_zero]
  simp only [Pi.mul_apply]
  rw [hint_eq, lintegral_const_mul _ (hpdf_meas Rtot),
    lintegral_exponentialPDF_eq_one hRtot_pos, mul_one]

private lemma measure_winner_eq_of_mem_support
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x : α} (hx : x ∈ Q.support) :
    μ {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} = Q x := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hT_meas : ∀ n, Measurable (T n) := measurable_arrivals_of_isUnitPoissonArrivals hT
  have hae_iff := ae_winner_eq_iff_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep
  have hset_ae : {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} =ᵐ[μ]
      {ω | ∀ y ∈ Q.support, y ≠ x →
        firstDilatedArrival Q P X T x ω < firstDilatedArrival Q P X T y ω} := by
    filter_upwards [hae_iff] with ω hω
    exact (hω x hx).1
  rw [measure_congr hset_ae]
  let W : Q.support → Ω → ℝ := fun z ω => firstDilatedArrival Q P X T z.1 ω
  have hW_meas : ∀ z : Q.support, Measurable (W z) :=
    fun z => measurable_firstDilatedArrival Q P hX_meas hT_meas z.1
  have hW_indep : iIndepFun W μ :=
    iIndepFun_firstDilatedArrival hX_meas hX_indep hX_law hT hXT_indep
  have hW_law : μ.map (fun ω (z : Q.support) => W z ω) =
      Measure.pi (fun z : Q.support => expMeasure (Q z.1).toReal) := by
    have hpi := hW_indep.map_fun_eq_pi_map (fun z => (hW_meas z).aemeasurable)
    refine hpi.trans ?_
    congr 1
    funext z
    exact (hasLaw_firstDilatedArrival hsub hX_meas hX_indep hX_law hT hXT_indep z.2).map_eq
  let hx' : Q.support := ⟨x, hx⟩
  let Eall : Set (Q.support → ℝ) := {w | ∀ z : Q.support, z ≠ hx' → w hx' < w z}
  have hEall_meas : MeasurableSet Eall := by
    have hEq : Eall = ⋂ (z : Q.support) (_ : z ≠ hx'), {w : Q.support → ℝ | w hx' < w z} := by
      ext w; simp [Eall]
    rw [hEq]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply hx') (measurable_pi_apply z)
  have hpre : {ω | ∀ y ∈ Q.support, y ≠ x →
      firstDilatedArrival Q P X T x ω < firstDilatedArrival Q P X T y ω} =
      (fun ω (z : Q.support) => W z ω) ⁻¹' Eall := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, Eall, W]
    exact ⟨fun h z hz => h z.1 z.2 (fun heq => hz (Subtype.ext heq)),
      fun h y hy hyx => h ⟨y, hy⟩ (fun heq => hyx (congrArg Subtype.val heq))⟩
  have hW_all_meas : Measurable (fun ω (z : Q.support) => W z ω) :=
    Measurable.of_eval hW_meas
  rw [hpre, ← Measure.map_apply hW_all_meas hEall_meas, hW_law]
  have hr_pos : ∀ z : Q.support, 0 < (Q z.1).toReal := fun z =>
    ENNReal.toReal_pos ((PMF.mem_support_iff Q z.1).mp z.2) (Q.apply_ne_top z.1)
  rw [measure_pi_expMeasure_forall_gt (fun z : Q.support => (Q z.1).toReal) hr_pos hx']
  have hsum_one : (∑ z : Q.support, (Q z.1).toReal) = 1 := by
    have hsum_all : (∑ y : α, (Q y).toReal) = 1 := by
      have h := congrArg ENNReal.toReal Q.tsum_coe
      rw [tsum_fintype, ENNReal.toReal_sum (fun y _ => Q.apply_ne_top y)] at h
      simpa using h
    have hsub_sum : (∑ z : Q.support, (Q z.1).toReal) = ∑ y : α, (Q y).toReal := by
      rw [← Finset.sum_subtype Q.support.toFinset (fun _ => Set.mem_toFinset)
        (fun y => (Q y).toReal)]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      rw [Set.mem_toFinset, PMF.mem_support_iff, not_not] at hy
      simp [hy]
    exact hsub_sum.trans hsum_all
  rw [hsum_one, div_one, ENNReal.ofReal_toReal (Q.apply_ne_top x)]

/-- Distributional correctness of the Poisson race (Yehudayoff, Section 3.1 Lemma):
when $Q.\mathrm{support} \subseteq P.\mathrm{support}$, the selected sample
$X_{I-1} = X(\mathrm{poissonRaceIndex}\ Q\ P\ X\ T\ \omega - 1)\ \omega$ has distribution $Q$. -/
theorem hasLaw_poissonRace_winner
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    HasLaw (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) Q.toMeasure μ := by
  have : Fintype α := Fintype.ofFinite α
  have hT_meas : ∀ n, Measurable (T n) := measurable_arrivals_of_isUnitPoissonArrivals hT
  have hI_meas : Measurable (poissonRaceIndex Q P X T) :=
    measurable_poissonRaceIndex Q P hX_meas hT_meas
  have hfib : ∀ x : α,
      MeasurableSet ((fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x}) := by
    intro x
    have hpre : (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) ⁻¹' {x} =
        ⋃ n : ℕ, {ω | poissonRaceIndex Q P X T ω - 1 = n} ∩ {ω | X n ω = x} := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨poissonRaceIndex Q P X T ω - 1, rfl, h⟩, fun ⟨n, hn, hx⟩ => hn ▸ hx⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun n => ?_
    exact ((hI_meas.sub measurable_const) (MeasurableSet.singleton n)).inter
      ((hX_meas n) (MeasurableSet.singleton x))
  have hwin_meas : Measurable (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion s.to_countable fun x _ => hfib x
  refine ⟨hwin_meas.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hwin_meas (MeasurableSet.singleton x),
    Q.toMeasure_apply_singleton x MeasurableSet.of_discrete]
  by_cases hx : x ∈ Q.support
  · exact measure_winner_eq_of_mem_support hsub hX_meas hX_indep hX_law hT hXT_indep hx
  · have hQ0 : Q x = 0 := by
      by_contra hne
      exact hx ((PMF.mem_support_iff Q x).mpr hne)
    rw [hQ0]
    have hae_supp : ∀ᵐ ω ∂μ, X (poissonRaceIndex Q P X T ω - 1) ω ∈ Q.support := by
      filter_upwards [ae_goodRacePath hsub hX_meas hX_indep hX_law hT hXT_indep] with ω hgood
      exact (poissonRaceIndex_of_goodRacePath hsub hgood).1
    have hnull : μ {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_supp)
      intro ω hω hxmem
      rw [mem_ofPred_eq] at hω
      rw [hω] at hxmem
      exact hx hxmem
    exact hnull

/-- Main theorem of Section 3.1 (`arXiv:2608.26996`): when `Q.support ⊆ P.support`, the Poisson
race stopping index `poissonRaceIndex Q P X T` is a valid `P`-to-`Q` simulator. -/
theorem poissonRace_isSimulator
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    IsSimulator P Q μ X (poissonRaceIndex Q P X T) := by
  have hT_meas : ∀ n, Measurable (T n) := measurable_arrivals_of_isUnitPoissonArrivals hT
  rw [isSimulator_iff]
  refine ⟨hX_indep, hX_law, measurable_poissonRaceIndex Q P hX_meas hT_meas, ?_, ?_⟩
  · exact ae_of_all _ fun ω => one_le_poissonRaceIndex Q P X T ω
  · exact hasLaw_poissonRace_winner hsub hX_meas hX_indep hX_law hT hXT_indep

end PoissonRaceCorrectness

end Papers.arxiv_2608_26996
