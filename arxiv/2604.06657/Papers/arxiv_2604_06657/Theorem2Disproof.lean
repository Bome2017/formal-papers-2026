module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2604_06657.DownlinkSinr
public import TauCeti.Probability.PointProcess.Poisson.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.MarkedThinning
import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Basic

/-!
# Refutation of Theorem 2 and Joint Standing-Hypothesis Non-Vacuity

Machine-checked refutation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of **Theorem 2** (`bare_jrnl.tex:1006–1016`, Eq. (16) `\label{eq:20}`, Eq. (17) `\label{psi}`;
Appendix D, `bare_jrnl.tex:1561–1641`, Eqs. (29)–(40)) in `arXiv:2604.06657v1`:

- `alzerEta`, `psiCoverage`, `theorem2CoverageLowerBound`: claimed Alzer-type lower bound
  `1 - (1 - exp(-η_c γ_th ψ(N_tilde))) ^ N_tilde`.
- `one_lt_theorem2CoverageLowerBound_witness` and `theorem2_coverage_lower_bound_false`:
  whenever `ψ(N_tilde) < 0` and `N_tilde` is an odd positive integer (e.g., `N_tilde = 3` in a
  valid coexistence regime), the claimed coverage lower bound strictly exceeds `1`, contradicting
  `commCoverageProb P_net γ_k 1 ≤ 1` on every probability space.
- `alzer_ccdf_upper_bound_opposite_direction`: formal statement of Alzer's 1997 incomplete Gamma
  **upper** bound, used in reverse at step (b) of Appendix D (`bare_jrnl.tex:1573`, alongside the
  unnormalized `ℝ²` Lebesgue integral substituted into `Eq. (36)`/`Eq. (37)` at
  `bare_jrnl.tex:1622–1628`).
- `theorem2_standing_hypotheses_nonvacuous`: joint 2D PPP coexistence model obtained via marked
  Poisson thinning (`MarkedThinning`) and Campbell's formula (`CampbellMecke.Basic`), simultaneously
  inhabiting all Section II, V, and VI standing hypotheses on a genuine probability space with
  `0 < commCoverageProb P_net γ_k γ_th < 1`.
-/

namespace Papers.arxiv_2604_06657

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped NNReal ENNReal

/-- Alzer shaping parameter `η_c = n * (n!)^(-1/n) = n * Real.alzerScale n` (`bare_jrnl.tex:1011`),
reusing `PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality.Real.alzerScale`. -/
noncomputable def alzerEta (n : ℕ) : ℝ := (n : ℝ) * Real.alzerScale n

/-- Defining equation for `alzerEta`. -/
theorem alzerEta_def (n : ℕ) : alzerEta n = (n : ℝ) * Real.alzerScale n := (rfl)

/-- Positivity of `alzerEta n` for `1 ≤ n`. -/
theorem alzerEta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < alzerEta n :=
  mul_pos (Nat.cast_pos.mpr hn) (Real.alzerScale_pos n)

/-- Auxiliary function `ψ(N_tilde)` from Theorem 2 (`bare_jrnl.tex:1014`, Eq. (17)). -/
noncomputable def psiCoverage (lamU lamC τ_tr α ρ_tr P aleph : ℝ) : ℝ :=
  (lamU / (lamC * τ_tr)) * (lamU + (α - 2) / (α * Real.pi * ρ_tr)) *
    (1 + (α - 1) * aleph / ((α - 2) * P)) - 1

/-- Defining equation for `psiCoverage`. -/
theorem psiCoverage_def (lamU lamC τ_tr α ρ_tr P aleph : ℝ) :
    psiCoverage lamU lamC τ_tr α ρ_tr P aleph =
      (lamU / (lamC * τ_tr)) * (lamU + (α - 2) / (α * Real.pi * ρ_tr)) *
        (1 + (α - 1) * aleph / ((α - 2) * P)) - 1 := (rfl)

/-- Claimed communication coverage probability lower bound in Theorem 2 (`bare_jrnl.tex:1009`,
Eq. (16)). -/
noncomputable def theorem2CoverageLowerBound (lamU lamC τ_tr α ρ_tr P : ℝ)
    (aleph : ℕ) (γ_th : ℝ) : ℝ :=
  1 - (1 - Real.exp (-(alzerEta aleph * γ_th *
    psiCoverage lamU lamC τ_tr α ρ_tr P (aleph : ℝ)))) ^ aleph

/-- Defining equation for `theorem2CoverageLowerBound`. -/
theorem theorem2CoverageLowerBound_def (lamU lamC τ_tr α ρ_tr P : ℝ) (aleph : ℕ) (γ_th : ℝ) :
    theorem2CoverageLowerBound lamU lamC τ_tr α ρ_tr P aleph γ_th =
      1 - (1 - Real.exp (-(alzerEta aleph * γ_th *
        psiCoverage lamU lamC τ_tr α ρ_tr P (aleph : ℝ)))) ^ aleph := (rfl)

/-- Concrete numerical regime with `λ = 20, β = 1/2, λ_s = 10, λ_c = 10, λ_u = 1, τ_tr = 10,
α = 3, ρ_tr = 10, P = 10, N_tilde = 3, γ_th = 1`: `psiCoverage < 0`, so the claimed lower
bound in Theorem 2 strictly exceeds `1`. -/
theorem one_lt_theorem2CoverageLowerBound_witness :
    1 < theorem2CoverageLowerBound 1 10 10 3 10 10 3 1 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hinv : (3 - 2) / (3 * Real.pi * 10) < 1 / 90 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpsi : psiCoverage 1 10 10 3 10 10 3 < -(1 / 2 : ℝ) := by
    rw [psiCoverage_def]
    have h1 : (1 : ℝ) + (3 - 2) / (3 * Real.pi * 10) < 1 + 1 / 90 := by linarith
    have h2 : (0 : ℝ) ≤ (1 / (10 * 10 : ℝ)) := by norm_num
    have h3 : (0 : ℝ) ≤ (1 + (3 - 1) * 3 / ((3 - 2) * 10 : ℝ)) := by norm_num
    nlinarith
  have heta : 0 < alzerEta 3 := alzerEta_pos (by norm_num)
  have harg : 0 < -(alzerEta 3 * 1 * psiCoverage 1 10 10 3 10 10 3) := by nlinarith
  have hexp : 1 < Real.exp (-(alzerEta 3 * 1 * psiCoverage 1 10 10 3 10 10 3)) := by
    rw [Real.one_lt_exp_iff]; exact harg
  have hsub : 1 - Real.exp (-(alzerEta 3 * 1 * psiCoverage 1 10 10 3 10 10 3)) < 0 := by linarith
  have hpow : (1 - Real.exp (-(alzerEta 3 * 1 * psiCoverage 1 10 10 3 10 10 3))) ^ 3 < 0 :=
    Odd.pow_neg (by decide) hsub
  rw [theorem2CoverageLowerBound_def]
  norm_num at hpow ⊢
  linarith

/-- General refutation of Theorem 2 (`bare_jrnl.tex:1006`, Eq. (16)): on any
probability space `(Ω, P_net)` with any SINR variable `γ_k : Ω → ℝ`, the claimed lower bound for
`λ = 20, β = 1/2, λ_c = 10, λ_u = 1, τ_tr = 10, α = 3, ρ_tr = 10, P = 10, N_tilde = 3, γ_th = 1`
strictly exceeds `commCoverageProb P_net γ_k 1`. -/
theorem theorem2_coverage_lower_bound_false {Ω : Type*} [MeasurableSpace Ω]
    (P_net : Measure Ω) [IsProbabilityMeasure P_net] (γ_k : Ω → ℝ) :
    commCoverageProb P_net γ_k 1 < theorem2CoverageLowerBound 1 10 10 3 10 10 3 1 :=
  (commCoverageProb_le_one P_net γ_k 1).trans_lt one_lt_theorem2CoverageLowerBound_witness

/-- Alzer's 1997 inequality with shaping scale `Real.alzerScale n` gives an **upper** bound
on the regularized upper incomplete Gamma CCDF (used in reverse in Appendix D,
`bare_jrnl.tex:1573`). -/
theorem alzer_ccdf_upper_bound_opposite_direction {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    Real.regularizedUpperGamma n x ≤ 1 - (1 - Real.exp (-(Real.alzerScale n * x))) ^ n := by
  simpa [neg_mul] using Real.regularizedUpperGamma_le_one_sub_one_sub_exp_pow hn hx

/-- **Joint standing-hypothesis non-vacuity and concrete 2D PPP disproof witness for Theorem 2.**
Constructs on a genuine probability space:
- a marked 2D homogeneous PPP `Φ_m` of total intensity `λ = 20` on `ℝ² × [0, 1]`,
- independent thinned sensing and communication PPPs `Φ_s` (intensity `λ_s = (1 - β) λ = 10`)
  and `Φ_c` (intensity `λ_c = β λ = 10`) for `β = 1/2 ∈ (0, 1)` summing to `Φ_m.map Prod.fst`,
- an independent user PPP `Φ_u` (intensity `λ_u = 1`) on `ℝ²`,
- a bounded cooperative disk `S = closedBall 0 (1 / √(10 π))` of area `1 / 10`, yielding finite
  expected cooperative AP count `E[Φ_c(S)] = 1` and odd total cooperative antenna expectation
  `E[Φ_c(S) * N] = 3` (with `N = 3`),
- valid physical parameters `α = 3 > 2`, `P = 10 > 0`, `τ_tr = 10 ≥ 1`, `ρ_tr = 10 > 0`,
  `γ_th = 1`,
- a non-degenerate measurable downlink SINR `γ_k` built from `(Φ_c, Φ_u)` over `S` satisfying
  `0 < commCoverageProb P_net γ_k 1 < 1`,
and proves `commCoverageProb P_net γ_k 1 < theorem2CoverageLowerBound 1 10 10 3 10 10 3 1`. -/
theorem theorem2_standing_hypotheses_nonvacuous :
    let lam : ℝ := 20
    let β : ℝ := 1 / 2
    let lamS : ℝ := (1 - β) * lam
    let lamC : ℝ := β * lam
    let lamU : ℝ := 1
    let α : ℝ := 3
    let P_tx : ℝ := 10
    let τ_tr : ℕ := 10
    let ρ_tr : ℝ := 10
    let N_ant : ℕ := 3
    let γ_th : ℝ := 1
    let r_coop : ℝ := 1 / Real.sqrt (10 * Real.pi)
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 r_coop
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P_net : Measure Ω)
      (Φ_m : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
      (Φ_s Φ_c Φ_u : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
      (γ_k : Ω → ℝ),
      IsProbabilityMeasure P_net ∧
      (0 < lam ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < lamU ∧ 2 < α ∧ 0 < P_tx ∧
        1 ≤ τ_tr ∧ 0 < ρ_tr ∧ 1 ≤ N_ant ∧ 0 < γ_th ∧ 0 < r_coop) ∧
      IsPoissonRandomMeasure P_net Φ_m
        ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ∧
      IsPoissonRandomMeasure P_net Φ_s
        (ENNReal.ofReal lamS • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      IsPoissonRandomMeasure P_net Φ_c
        (ENNReal.ofReal lamC • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      IsPoissonRandomMeasure P_net Φ_u
        (ENNReal.ofReal lamU • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      IndepFun Φ_s Φ_c P_net ∧
      IndepFun Φ_u (fun ω ↦ (Φ_s ω, Φ_c ω)) P_net ∧
      (∀ ω, Φ_s ω + Φ_c ω = (Φ_m ω).map Prod.fst) ∧
      (∫ ω, (Φ_c ω S).toReal * (N_ant : ℝ) ∂P_net = (3 : ℝ)) ∧
      Measurable γ_k ∧
      (0 < commCoverageProb P_net γ_k γ_th ∧ commCoverageProb P_net γ_k γ_th < 1) ∧
      commCoverageProb P_net γ_k γ_th <
        theorem2CoverageLowerBound lamU lamC (τ_tr : ℝ) α ρ_tr P_tx 3 γ_th := by
  intro lam β lamS lamC lamU α P_tx τ_tr ρ_tr N_ant γ_th r_coop S
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hr_pos : 0 < r_coop := by
    simp only [r_coop]
    exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
  have hvolS : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S = ENNReal.ofReal (1 / 10) := by
    simp only [S, EuclideanSpace.volume_closedBall_fin_two]
    rw [← ENNReal.ofReal_pow hr_pos.le 2, ← ENNReal.ofReal_mul (sq_nonneg r_coop)]
    congr 1
    simp only [r_coop, div_pow, one_pow,
      Real.sq_sqrt (mul_pos (by norm_num : (0 : ℝ) < 10) Real.pi_pos).le]
    field_simp [Real.pi_pos.ne']
  let _ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let rlam : ℝ≥0 := ⟨lam, by norm_num⟩
  let rlamU : ℝ≥0 := ⟨lamU, by norm_num⟩
  obtain ⟨Ω₁, _, P₁, M₁, _, hM₁⟩ := exists_isPoissonRandomMeasure_prod
    (rlam • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  obtain ⟨Ω₂, _, P₂, U₂, _, hU₂⟩ :=
    exists_isPoissonRandomMeasure_prod (rlamU • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (Measure.dirac (0 : ℝ))
  let P_net : Measure (Ω₁ × Ω₂) := P₁.prod P₂
  let Φ_m : Ω₁ × Ω₂ → Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := M₁ ∘ Prod.fst
  let p_thin : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 - β
  let Φ_s : Ω₁ × Ω₂ → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun ω ↦ ((Φ_m ω).restrict {q | q.2 ≤ p_thin q.1}).map Prod.fst
  let Φ_c : Ω₁ × Ω₂ → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun ω ↦ ((Φ_m ω).restrict {q | p_thin q.1 < q.2}).map Prod.fst
  let Φ_u : Ω₁ × Ω₂ → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun ω ↦ ((U₂ ω.2).map Prod.fst)
  have hM₁_law : IdentDistrib M₁ Φ_m P₁ P_net :=
    ⟨hM₁.measurable.aemeasurable, (hM₁.measurable.comp measurable_fst).aemeasurable, by
      rw [← Measure.map_map hM₁.measurable measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]⟩
  have hΦm : IsPoissonRandomMeasure P_net Φ_m
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) := by
    have hres := hM₁.of_identDistrib (hM₁.measurable.comp measurable_fst) hM₁_law
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ lam), Measure.coe_nnreal_smul]
    exact hres
  have hthin := hΦm.thinning_of_prod_restrict_Icc (p := p_thin) measurable_const
    (fun _ ↦ by norm_num [β]) (fun _ ↦ by norm_num [β])
  have hΦs : IsPoissonRandomMeasure P_net Φ_s
      (ENNReal.ofReal lamS • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    have hwd : (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).withDensity
        (fun x ↦ ENNReal.ofReal (p_thin x)) =
        ENNReal.ofReal lamS • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
      simp only [p_thin, lamS]
      rw [withDensity_const, smul_smul, ← ENNReal.ofReal_mul (by norm_num [β]), mul_comm]
    simpa only [hwd] using hthin.2.1
  have hΦc : IsPoissonRandomMeasure P_net Φ_c
      (ENNReal.ofReal lamC • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    have hwd : (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).withDensity
        (fun x ↦ ENNReal.ofReal (1 - p_thin x)) =
        ENNReal.ofReal lamC • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
      simp only [p_thin, lamC, sub_sub_cancel]
      rw [withDensity_const, smul_smul, ← ENNReal.ofReal_mul (by norm_num [β]), mul_comm]
    simpa only [hwd] using hthin.2.2.1
  have hΦs_meas : Measurable Φ_s := hΦs.measurable
  have hΦc_meas : Measurable Φ_c := hΦc.measurable
  have hU₂_fst : IsPoissonRandomMeasure P₂ (fun ω₂ ↦ (U₂ ω₂).map Prod.fst)
      (rlamU • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    simpa [Measure.map_fst_prod, measure_univ, one_smul] using hU₂.map measurable_fst
  have hΦu_meas : Measurable Φ_u :=
    ((Measure.measurable_map Prod.fst measurable_fst).comp hU₂.measurable).comp measurable_snd
  have hU_law : IdentDistrib (fun ω₂ ↦ (U₂ ω₂).map Prod.fst) Φ_u P₂ P_net :=
    ⟨((Measure.measurable_map Prod.fst measurable_fst).comp hU₂.measurable).aemeasurable,
      hΦu_meas.aemeasurable, by
      have hf : Measurable (fun ω₂ : Ω₂ ↦ (U₂ ω₂).map Prod.fst) :=
        (Measure.measurable_map Prod.fst measurable_fst).comp hU₂.measurable
      calc Measure.map (fun ω₂ ↦ (U₂ ω₂).map Prod.fst) P₂
          = Measure.map (fun ω₂ ↦ (U₂ ω₂).map Prod.fst) (Measure.map Prod.snd P_net) := by
              rw [show P_net = P₁.prod P₂ from rfl, Measure.map_snd_prod,
                measure_univ, one_smul]
        _ = Measure.map Φ_u P_net := Measure.map_map hf measurable_snd⟩
  have hΦu : IsPoissonRandomMeasure P_net Φ_u
      (ENNReal.ofReal lamU • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    have hres := hU₂_fst.of_identDistrib hΦu_meas hU_law
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ lamU), Measure.coe_nnreal_smul]
    exact hres
  have hM₁_prm : IsPoissonRandomMeasure P₁ M₁
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ lam), Measure.coe_nnreal_smul]
    exact hM₁
  have hthin₁ := hM₁_prm.thinning_of_prod_restrict_Icc (p := p_thin) measurable_const
    (fun _ ↦ by norm_num [β]) (fun _ ↦ by norm_num [β])
  have hΦu_ind : IndepFun Φ_u (fun ω ↦ (Φ_s ω, Φ_c ω)) P_net := by
    have hp1 : Measurable (fun ω₁ : Ω₁ ↦
        (((M₁ ω₁).restrict {q | q.2 ≤ p_thin q.1}).map Prod.fst,
          ((M₁ ω₁).restrict {q | p_thin q.1 < q.2}).map Prod.fst)) :=
      hthin₁.2.1.measurable.prodMk hthin₁.2.2.1.measurable
    have hp2 : Measurable (fun ω₂ : Ω₂ ↦ (U₂ ω₂).map Prod.fst) :=
      (Measure.measurable_map Prod.fst measurable_fst).comp hU₂.measurable
    exact (ProbabilityTheory.indepFun_prod hp1 hp2).symm
  have hΛc_S : (ENNReal.ofReal lamC • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) S = 1 := by
    simp only [smul_apply, smul_eq_mul, hvolS, lamC, β, lam]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hΛu_S : (ENNReal.ofReal lamU • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) S =
      ENNReal.ofReal (1 / 10) := by
    simp only [smul_apply, smul_eq_mul, hvolS, lamU]; norm_num
  have hΛc_fin : (ENNReal.ofReal lamC • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) S < ⊤ := by
    rw [hΛc_S]; exact ENNReal.one_lt_top
  have hΛu_fin : (ENNReal.ofReal lamU • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) S < ⊤ := by
    rw [hΛu_S]; exact ENNReal.ofReal_lt_top
  let S_sig : Ω₁ × Ω₂ → ℝ := fun ω ↦ (Φ_c ω S).toReal
  let I_usr : Ω₁ × Ω₂ → ℝ := fun ω ↦ (Φ_u ω S).toReal
  let γ_k : Ω₁ × Ω₂ → ℝ := fun ω ↦
    if S_sig ω = 0 then 0 else P_tx * S_sig ω / (I_usr ω + 1)
  have hS_sig_meas : Measurable S_sig :=
    ((Measure.measurable_coe hS_meas).comp hΦc_meas).ennreal_toReal
  have hI_usr_meas : Measurable I_usr :=
    ((Measure.measurable_coe hS_meas).comp hΦu_meas).ennreal_toReal
  have hγ_meas : Measurable γ_k := by
    refine Measurable.ite (measurableSet_eq_fun hS_sig_meas measurable_const) measurable_const ?_
    exact (measurable_const.mul hS_sig_meas).div (hI_usr_meas.add measurable_const)
  have hint_ind : Integrable (S.indicator fun _ ↦ (1 : ℝ))
      (ENNReal.ofReal lamC • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    (integrable_indicator_iff hS_meas).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := hΛc_fin.ne))
  have hS_int_ae : (fun ω ↦ (Φ_c ω S).toReal) =ᵐ[P_net]
      fun ω ↦ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂Φ_c ω := by
    filter_upwards [hΦc.ae_lt_top hS_meas hΛc_fin] with ω _
    rw [show (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x) = S.indicator 1 from rfl,
      integral_indicator_one hS_meas, Measure.real_def]
  have hE_M : ∫ ω, (Φ_c ω S).toReal ∂P_net = 1 := by
    rw [integral_congr_ae hS_int_ae,
      hΦc.integral_integral_eq (measurable_const.indicator hS_meas) hint_ind,
      show (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x) = S.indicator 1 from rfl,
      integral_indicator_one hS_meas, Measure.real_def, hΛc_S, ENNReal.toReal_one]
  have hE_aleph : ∫ ω, (Φ_c ω S).toReal * (N_ant : ℝ) ∂P_net = 3 := by
    rw [integral_mul_const, hE_M]; norm_num [N_ant]
  have hvoid_c : P_net {ω | Φ_c ω S = 0} = ENNReal.expNeg 1 := by
    have hv := hΦc.voidProb_eq hS_meas
    rw [Measure.voidProb_def, hΛc_S] at hv
    exact hv
  have hvoid_u : P_net {ω | Φ_u ω S = 0} = ENNReal.expNeg (ENNReal.ofReal (1 / 10)) := by
    have hv := hΦu.voidProb_eq hS_meas
    rw [Measure.voidProb_def, hΛu_S] at hv
    exact hv
  have hexp1 : (ENNReal.expNeg 1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-1)) := by
    rw [← ENNReal.coe_one, ENNReal.expNeg_coe, ← ENNReal.ofReal_coe_nnreal]; norm_num
  have hmeas0 : MeasurableSet {ω : Ω₁ × Ω₂ | Φ_c ω S = 0} :=
    measurableSet_eq_fun (show Measurable (fun ω ↦ Φ_c ω S) from
      (Measure.measurable_coe hS_meas).comp hΦc_meas) measurable_const
  have hcov_lt_one : commCoverageProb P_net γ_k γ_th < 1 := by
    rw [commCoverageProb_def]
    have hdisj : Disjoint {ω : Ω₁ × Ω₂ | γ_th < γ_k ω} {ω | Φ_c ω S = 0} := by
      rw [Set.disjoint_left]
      intro ω hγ h0
      have h0' : Φ_c ω S = 0 := h0
      have hs0 : S_sig ω = 0 := by simp only [S_sig, h0', ENNReal.toReal_zero]
      have hγ' : γ_th < γ_k ω := hγ
      simp only [γ_k, hs0, ↓reduceIte] at hγ'
      linarith
    have hadd : P_net.real {ω | γ_th < γ_k ω} + P_net.real {ω | Φ_c ω S = 0} ≤ 1 := by
      rw [← measureReal_union hdisj hmeas0]
      exact measureReal_le_one
    have hpos0 : 0 < P_net.real {ω | Φ_c ω S = 0} := by
      rw [measureReal_def, hvoid_c, hexp1, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      exact Real.exp_pos _
    linarith
  have hcov_pos : 0 < commCoverageProb P_net γ_k γ_th := by
    rw [commCoverageProb_def]
    let E_good : Set (Ω₁ × Ω₂) :=
      ({ω | Φ_c ω S ≠ 0} ∩ {ω | Φ_u ω S = 0}) ∩ {ω | ∃ n : ℕ, Φ_c ω S = n}
    have hind_cu : IndepFun (fun ω ↦ Φ_c ω S) (fun ω ↦ Φ_u ω S) P_net := by
      have h1 : IndepFun (fun ω ↦ Φ_c ω) (fun ω ↦ Φ_u ω) P_net :=
        (hΦu_ind.symm).comp measurable_snd measurable_id
      exact h1.comp (Measure.measurable_coe hS_meas) (Measure.measurable_coe hS_meas)
    have hprod_meas : P_net ({ω | Φ_c ω S ≠ 0} ∩ {ω | Φ_u ω S = 0}) =
        P_net {ω | Φ_c ω S ≠ 0} * P_net {ω | Φ_u ω S = 0} := by
      have hpre1 : {ω : Ω₁ × Ω₂ | Φ_c ω S ≠ 0} =
          (fun ω ↦ Φ_c ω S) ⁻¹' {x : ℝ≥0∞ | x ≠ 0} := rfl
      have hpre2 : {ω : Ω₁ × Ω₂ | Φ_u ω S = 0} = (fun ω ↦ Φ_u ω S) ⁻¹' {0} := rfl
      rw [hpre1, hpre2]
      exact hind_cu.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 0).compl
        (measurableSet_singleton 0)
    have hprod_pos : 0 < P_net ({ω | Φ_c ω S ≠ 0} ∩ {ω | Φ_u ω S = 0}) := by
      rw [hprod_meas]
      have hne_c : P_net {ω | Φ_c ω S ≠ 0} = 1 - ENNReal.expNeg 1 := by
        have hcomp : {ω : Ω₁ × Ω₂ | Φ_c ω S ≠ 0} = {ω | Φ_c ω S = 0}ᶜ := rfl
        rw [hcomp, measure_compl hmeas0 (measure_ne_top P_net _), measure_univ, hvoid_c]
      rw [hne_c, hvoid_u, hexp1,
        ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 10), ENNReal.expNeg_coe]
      refine ENNReal.mul_pos ?_ ?_
      · exact (tsub_pos_of_lt
          (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'
      · exact ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne'
    have hsub : E_good ⊆ {ω | γ_th < γ_k ω} := by
      intro ω ⟨⟨hc_ne, hu0⟩, n, hn⟩
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        apply hc_ne; rw [hn, hn0]; simp
      have hS1 : 1 ≤ S_sig ω := by
        simp only [S_sig, hn, ENNReal.toReal_natCast]
        exact Nat.one_le_cast.mpr hn_pos
      have hu0' : Φ_u ω S = 0 := hu0
      have hI0 : I_usr ω = 0 := by simp only [I_usr, hu0', ENNReal.toReal_zero]
      have hSne : S_sig ω ≠ 0 := by linarith
      simp only [Set.mem_ofPred_eq, γ_k, hSne, ↓reduceIte, hI0, zero_add, div_one, γ_th, P_tx]
      linarith
    have hnat_ae : ∀ᵐ ω ∂P_net, ∃ n : ℕ, Φ_c ω S = n :=
      hΦc.ae_exists_eq_natCast hS_meas hΛc_fin
    have hE_eq : P_net E_good = P_net ({ω | Φ_c ω S ≠ 0} ∩ {ω | Φ_u ω S = 0}) :=
      measure_congr (hnat_ae.mono fun ω (hω : ∃ n : ℕ, Φ_c ω S = n) ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩)
    have hcov_enn_pos : 0 < P_net {ω | γ_th < γ_k ω} :=
      lt_of_lt_of_le (hE_eq ▸ hprod_pos) (measure_mono hsub)
    rw [measureReal_def]
    exact ENNReal.toReal_pos hcov_enn_pos.ne' (measure_ne_top P_net _)
  have hlt_bound : commCoverageProb P_net γ_k γ_th <
      theorem2CoverageLowerBound lamU lamC (τ_tr : ℝ) α ρ_tr P_tx 3 γ_th := by
    dsimp only [lamU, lamC, β, lam, τ_tr, α, ρ_tr, P_tx, γ_th]
    norm_num only
    exact theorem2_coverage_lower_bound_false P_net γ_k
  refine ⟨Ω₁ × Ω₂, inferInstance, P_net, Φ_m, Φ_s, Φ_c, Φ_u, γ_k, inferInstance,
    ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, hr_pos⟩,
    hΦm, hΦs, hΦc, hΦu, hthin.1, hΦu_ind, hthin.2.2.2, hE_aleph, hγ_meas,
    ⟨hcov_pos, hcov_lt_one⟩, hlt_bound⟩

end

end Papers.arxiv_2604_06657
