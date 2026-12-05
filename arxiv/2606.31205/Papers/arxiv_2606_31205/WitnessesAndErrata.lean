module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atirat Meunson, Tanapat Deesuwan,
   "Cumulant-based quantum relative Rényi functional", arXiv:2606.31205 (v1),
   https://arxiv.org/abs/2606.31205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_31205.Defs
public import Papers.arxiv_2606_31205.PathIntegral
public import Papers.arxiv_2606_31205.RegularizationLimit
public import Papers.arxiv_2606_31205.RelativeQuantumness

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2606_31205.AnalyticalProperties
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Provides compiling counterexamples on genuine density-matrix carriers for two compiled-source
discrepancies in Meunson and Deesuwan, *"Cumulant-based quantum relative Rényi functional"*
(`arXiv:2606.31205v1`), together with joint intended-domain non-vacuity witnesses across the main
theorems (full-rank non-commuting pairs, rank-deficient strict-support non-commuting pairs,
equal-support rank-deficient non-commuting pairs, and commuting opposite-order eigenbasis pairs),
all proved under standard Lean axioms.

## Main declarations

- **Finite radius of convergence of the cumulant series**: `halfEyeTwo`, `coshBiasState`,
  `posDef_halfEyeTwo`, `isDensityMatrix_halfEyeTwo`, `posDef_coshBiasState`,
  `isDensityMatrix_coshBiasState`, `isAdmissiblePair_halfEyeTwo_coshBiasState`,
  `cuQCGF_halfEyeTwo_coshBiasState`, `not_summable_cuQCGF_series_of_pi_div_two_lt`,
  `exists_posDef_pair_not_summable_cumulant_series`.
- **Unnormalized scaling example**: `rescaled_half_one_not_densityMatrix`.
- **Joint intended-domain non-vacuity witnesses**: `witnessDiagState`, `witnessDiagStateSwap`,
  `witnessCohState`, `witnessPureState`, `posDef_witnessDiagState`,
  `isDensityMatrix_witnessDiagState`, `posDef_witnessDiagStateSwap`,
  `isDensityMatrix_witnessDiagStateSwap`, `posDef_witnessCohState`,
  `isDensityMatrix_witnessCohState`, `isDensityMatrix_witnessPureState`,
  `not_posDef_witnessPureState`, `exists_noncommuting_posDef_joint_witness`,
  `exists_rankDeficient_noncommuting_strict_support_witness`,
  `exists_both_rankDeficient_noncommuting_equal_support_witness`,
  `exists_commuting_opposite_order_pathIntegral_witness`.

## Source correspondence

Corresponds to `{section04,section05,section06,section07}.tex`
(`arXiv:2606.31205v1`):
- Section 4: divergence of the
  unbounded cumulant series for `|τ| > π / 2` and `α = 3 > 1`.
- Section 6 (`\label{ex:scaling}`, lines 388–395): normalization analysis for the rescaled
  identity pair `(I / d, I / (2d))` versus the properly normalized pair `(I / d, I / d)`.
- Sections 5–8.1: concrete non-commuting and commuting qubit and qutrit witnesses exercising
  `cuQRenyiReal`, `regCuQRenyi`, `relativeQuantumness`, `regRelativeQuantumness`,
  `pathIntegralSumOfBasis`, `tendsto_pathIntegralOfBasis_cuQRenyiReal`,
  `exists_common_basis_pathIntegral_collapse_of_commute`, `tendsto_regCuQRenyi_zero_right`, and
  `CoPQDPIConjecture`.

## Formalization Notes

1. In `section04.tex` (`arXiv:2606.31205v1`), Eqs. and write the cumulant power series
   for `cuQCGF` and `cuQRenyiReal` globally for `τ ∈ ℝ` and `α > 1` without a radius-of-convergence
   restriction. Although `cuQCGF` is real-analytic on all of `ℝ`, its complex continuation can have
   logarithmic branch singularities off the real axis when the generating function vanishes on `ℂ`.
   For the full-rank qubit density matrices `halfEyeTwo` and `coshBiasState`,
   `cuQCGF halfEyeTwo coshBiasState τ = log (cosh 1) * τ + log (cosh τ)`, whose complex
   continuation has singularities at `±(π / 2) i`; `not_summable_cuQCGF_series_of_pi_div_two_lt`
   and `exists_posDef_pair_not_summable_cumulant_series` show that both series diverge whenever
   `|τ| > π / 2` (in particular at `τ = 2` and `α = 3 > 1`). The sharp local expansions are proved
   in `Defs.lean` (`exists_radius_hasSum_cuQCGF`, `exists_radius_hasSum_cuQRenyiReal`).
2. In `section06.tex` (`arXiv:2606.31205v1`,
   lines 388–395), the example refers to `ρ' = I / d` and `σ' = I / (2d)` as rescaled density
   operators giving `ln 2`. Because `Tr(I / (2d)) = 1 / 2 ≠ 1`, `σ'` is not unit-trace normalized;
   `rescaled_half_one_not_densityMatrix` records that `σ'` fails `IsDensityMatrix` and
   `IsAdmissiblePair`, so the domain-guarded functional `cuQRenyi` evaluates to `⊤` while the
   unnormalized formula `cuQRenyiReal` evaluates to `ln 2`, and normalizing both arguments to
   `I / d` yields `cuQRenyi α (I / d) (I / d) = 0`.
-/

public section
noncomputable section

open Filter Matrix NormedSpace Topology
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2606_31205

/-! ### Part 1: Finite Radius of Convergence Counterexample for the Cumulant Series -/

section CumulantDivergence

private lemma cfc_diagonal_ofReal {s : Type*} [Fintype s] [DecidableEq s]
    (f : ℝ → ℝ) (d : s → ℝ) :
    cfc f (diagonal fun k : s ↦ (d k : ℂ)) = diagonal fun k : s ↦ (f (d k) : ℂ) := by
  set D : Matrix s s ℂ := diagonal fun k ↦ (d k : ℂ)
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D, conjTranspose_apply]
    · simp [D, conjTranspose_apply, h, Ne.symm h]
  ext i k
  have heig : toEuclideanLin D (PiLp.single 2 k (1 : ℂ)) =
      (d k : ℂ) • PiLp.single 2 k (1 : ℂ) := by
    apply WithLp.ofLp_injective 2; ext j; simp [D, toLpLin_apply, PiLp.single_apply, eq_comm]
  have hact := congrArg (fun v : EuclideanSpace ℂ s ↦ v.ofLp i)
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig)
  by_cases hik : i = k
  · subst hik; simpa [toLpLin_apply, mulVec_single, PiLp.single_apply] using hact
  · simpa [toLpLin_apply, mulVec_single, PiLp.single_apply, hik] using hact

private lemma exp_diagonal_ofReal {s : Type*} [Fintype s] [DecidableEq s] (d : s → ℝ) :
    exp (diagonal fun k : s ↦ (d k : ℂ)) = diagonal fun k : s ↦ Complex.exp (d k : ℂ) := by
  rw [exp_diagonal]; congr 1; funext k
  simpa only [Pi.coe_exp] using (congrFun Complex.exp_eq_exp_ℂ (d k : ℂ)).symm

/-- Maximally mixed qubit density matrix `(1 / 2) • I` on `Fin 2`. -/
def halfEyeTwo : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem halfEyeTwo_def : halfEyeTwo = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Diagonal full-rank qubit density matrix with Boltzmann-weighted eigenvalues
`e / (2 cosh 1)` and `e⁻¹ / (2 cosh 1)`. -/
def coshBiasState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.exp 1 / (2 * Real.cosh 1) : ℝ) : ℂ),
    ((Real.exp (-1) / (2 * Real.cosh 1) : ℝ) : ℂ)]

theorem coshBiasState_def : coshBiasState =
    Matrix.diagonal ![((Real.exp 1 / (2 * Real.cosh 1) : ℝ) : ℂ),
      ((Real.exp (-1) / (2 * Real.cosh 1) : ℝ) : ℂ)] := by rfl

/-- The maximally mixed qubit state `halfEyeTwo` is positive definite. -/
theorem posDef_halfEyeTwo : halfEyeTwo.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)

/-- The maximally mixed qubit state `halfEyeTwo` is a density matrix. -/
theorem isDensityMatrix_halfEyeTwo : halfEyeTwo.IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posDef_halfEyeTwo.posSemidef, ?_⟩
  rw [halfEyeTwo_def, trace_smul, trace_one, Fintype.card_fin, Complex.real_smul]; norm_num

/-- The diagonal Boltzmann-weighted qubit state `coshBiasState` is positive definite. -/
theorem posDef_coshBiasState : coshBiasState.PosDef := by
  rw [coshBiasState_def, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact Complex.zero_lt_real.mpr (div_pos (Real.exp_pos 1) (mul_pos two_pos (Real.cosh_pos 1)))
  · exact Complex.zero_lt_real.mpr (div_pos (Real.exp_pos (-1))
      (mul_pos two_pos (Real.cosh_pos 1)))

/-- The diagonal Boltzmann-weighted qubit state `coshBiasState` is a density matrix. -/
theorem isDensityMatrix_coshBiasState : coshBiasState.IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posDef_coshBiasState.posSemidef, ?_⟩
  rw [coshBiasState_def, trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← Complex.ofReal_add]
  have hsum : Real.exp 1 / (2 * Real.cosh 1) + Real.exp (-1) / (2 * Real.cosh 1) = 1 := by
    rw [← add_div, Real.cosh_eq 1, mul_div_cancel₀ _ two_ne_zero,
      div_self (add_pos (Real.exp_pos 1) (Real.exp_pos (-1))).ne']
  rw [hsum, Complex.ofReal_one]

/-- The pair `(halfEyeTwo, coshBiasState)` is admissible. -/
theorem isAdmissiblePair_halfEyeTwo_coshBiasState : IsAdmissiblePair halfEyeTwo coshBiasState :=
  IsAdmissiblePair.of_posDef posDef_halfEyeTwo posDef_coshBiasState
    isDensityMatrix_halfEyeTwo.trace isDensityMatrix_coshBiasState.trace

/-- Exact closed form of the cumulant-generating functional on `(halfEyeTwo, coshBiasState)`:
`cuQCGF halfEyeTwo coshBiasState τ = log (cosh 1) * τ + log (cosh τ)`. -/
theorem cuQCGF_halfEyeTwo_coshBiasState (τ : ℝ) :
    cuQCGF halfEyeTwo coshBiasState τ = Real.log (Real.cosh 1) * τ + Real.log (Real.cosh τ) := by
  have hc1 : 0 < Real.cosh 1 := Real.cosh_pos 1
  have h2c : (2 * Real.cosh 1 : ℝ) ≠ 0 := (mul_pos two_pos hc1).ne'
  let dρ : Fin 2 → ℝ := ![(2 : ℝ)⁻¹, (2 : ℝ)⁻¹]
  let dσ : Fin 2 → ℝ := ![Real.exp 1 / (2 * Real.cosh 1), Real.exp (-1) / (2 * Real.cosh 1)]
  let dΔ : Fin 2 → ℝ := ![Real.log (Real.cosh 1) * τ - τ, Real.log (Real.cosh 1) * τ + τ]
  have hρ_eq : halfEyeTwo = diagonal fun k : Fin 2 ↦ (dρ k : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [halfEyeTwo_def, dρ, Complex.real_smul]
  have hσ_eq : coshBiasState = diagonal fun k : Fin 2 ↦ (dσ k : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coshBiasState_def, dσ]
  have hlog_sub : τ • quantumRelSurprisal halfEyeTwo coshBiasState =
      diagonal fun k : Fin 2 ↦ (dΔ k : ℂ) := by
    rw [quantumRelSurprisal_def, hρ_eq, hσ_eq, cfc_diagonal_ofReal, cfc_diagonal_ofReal]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i
      · simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Complex.real_smul,
          dρ, dσ, dΔ, Fin.zero_eta, Matrix.cons_val_zero, ← Complex.ofReal_sub,
          ← Complex.ofReal_mul]
        congr 1; rw [Real.log_inv, Real.log_div (Real.exp_pos 1).ne' h2c, Real.log_exp,
          Real.log_mul two_ne_zero hc1.ne']; ring
      · simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Complex.real_smul,
          dρ, dσ, dΔ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 1; rw [Real.log_inv, Real.log_div (Real.exp_pos (-1)).ne' h2c, Real.log_exp,
          Real.log_mul two_ne_zero hc1.ne']; ring
    · simp [hij]
  have hgen : cuQGenFun halfEyeTwo coshBiasState τ =
      Real.exp (Real.log (Real.cosh 1) * τ) * Real.cosh τ := by
    rw [cuQGenFun_of_posDef posDef_halfEyeTwo, hlog_sub, exp_diagonal_ofReal, halfEyeTwo_def,
      Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_diagonal, Fin.sum_univ_two]
    simp only [dΔ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← Complex.ofReal_exp, ← Complex.ofReal_add, Complex.real_smul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    rw [Real.cosh_eq τ, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
  rw [cuQCGF_def, hgen, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos τ).ne', Real.log_exp]

/-- The cumulant power series of `cuQCGF halfEyeTwo coshBiasState` diverges whenever `|τ| > π / 2`,
reflecting the logarithmic branch points of `z ↦ log (cosh z)` at `±(π / 2) i`. -/
theorem not_summable_cuQCGF_series_of_pi_div_two_lt {τ : ℝ} (hτ : Real.pi / 2 < |τ|) :
    ¬ Summable (fun k : ℕ ↦
      τ ^ (k + 1) / ((k + 1).factorial : ℝ) * cuQCumulant halfEyeTwo coshBiasState (k + 1)) := by
  intro hsum
  let c : ℕ → ℝ := fun n ↦ cuQCumulant halfEyeTwo coshBiasState n / (n.factorial : ℝ)
  have hc0 : c 0 = 0 := by simp [c, cuQCumulant_zero isDensityMatrix_halfEyeTwo]
  have hsum_all : Summable (fun n : ℕ ↦ c n * τ ^ n) :=
    (summable_nat_add_iff 1).mp (hsum.congr fun k ↦ by simp only [c]; ring)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (c n : ℂ))
  let r : NNReal := ⟨|τ|, abs_nonneg τ⟩
  have hr_pos : (0 : ℝ) < r := lt_trans (half_pos Real.pi_pos) hτ
  have hrad_le : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have hnorm : Tendsto (fun n : ℕ ↦ ‖c n * τ ^ n‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using
        tendsto_norm.comp hsum_all.tendsto_atTop_zero
    refine hnorm.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_pow]; rfl
  have hrad_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr_pos) hrad_le
  have hball_sub : Metric.ball (0 : ℂ) (r : ℝ) ⊆ Metric.eball (0 : ℂ) p.radius := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right]
    calc ‖z‖ₑ = (‖z‖₊ : ENNReal) := eNorm_eq_nnNorm z
      _ < (r : ENNReal) := ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hz)
      _ ≤ p.radius := hrad_le
  have hp_an : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : ℂ) (r : ℝ)) :=
    (p.hasFPowerSeriesOnBall hrad_pos).analyticOnNhd.mono hball_sub
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (p.sum z) - Complex.exp ((Real.log (Real.cosh 1) : ℂ) * z) * Complex.cosh z
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) (r : ℝ)) :=
    (analyticOnNhd_cexp.comp hp_an (Set.mapsTo_univ _ _)).sub
      ((analyticOnNhd_cexp.comp (analyticOnNhd_const.mul analyticOnNhd_id)
        (Set.mapsTo_univ _ _)).mul Complex.analyticOnNhd_cosh)
  obtain ⟨R, hR_pos, hR_sum⟩ :=
    exists_radius_hasSum_cuQCGF isDensityMatrix_halfEyeTwo coshBiasState
  have hF_real : ∀ x : ℝ, |x| < min R (r : ℝ) → F (x : ℂ) = 0 := fun x hx ↦ by
    have hreal_sum : HasSum (fun n : ℕ ↦ c n * x ^ n) (cuQCGF halfEyeTwo coshBiasState x) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hc0, zero_mul, sub_zero]
      exact (hR_sum x (lt_of_lt_of_le hx (min_le_left _ _))).congr_fun fun k ↦ by
        simp only [c]; ring
    have hcomplex_sum : HasSum (fun n : ℕ ↦ p n (fun _ ↦ (x : ℂ)))
        ((cuQCGF halfEyeTwo coshBiasState x : ℝ) : ℂ) :=
      (hreal_sum.map Complex.ofRealCLM.toAddMonoidHom Complex.ofRealCLM.continuous).congr_fun
        fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp
    have hpsum : p.sum (x : ℂ) = ((cuQCGF halfEyeTwo coshBiasState x : ℝ) : ℂ) :=
      hcomplex_sum.tsum_eq
    simp only [F, hpsum, cuQCGF_halfEyeTwo_coshBiasState x, Complex.ofReal_add, Complex.exp_add,
      Complex.ofReal_mul, ← Complex.ofReal_exp, Real.exp_log (Real.cosh_pos x),
      Complex.ofReal_cosh, sub_self]
  let δ : ℝ := min R (r : ℝ)
  have hδ_pos : 0 < δ := lt_min hR_pos hr_pos
  have hseq_tendsto : Tendsto (fun k : ℕ ↦ ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦
      Complex.ofReal_ne_zero.mpr (div_pos hδ_pos (by positivity)).ne'⟩
    have h0 : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp h0
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 :=
    hseq_tendsto.frequently (Eventually.of_forall fun k : ℕ ↦ hF_real (δ / ((k : ℝ) + 2)) <| by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [abs_of_pos (div_pos hδ_pos hk_pos), div_lt_iff₀ hk_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]).frequently
  have hF_zero : Set.EqOn F 0 (Metric.ball (0 : ℂ) (r : ℝ)) :=
    hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) (r : ℝ)).isPreconnected (Metric.mem_ball_self hr_pos) hfreq
  let z₀ : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hFz₀ : F z₀ = 0 := hF_zero (by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm_z₀ : ‖z₀‖ = Real.pi / 2 := by simp [z₀]
    rwa [hnorm_z₀])
  have hcosh_z₀ : Complex.cosh z₀ = 0 := by
    simp only [z₀, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two,
      Complex.ofReal_zero]
  simp only [F, hcosh_z₀, mul_zero, sub_zero] at hFz₀
  exact Complex.exp_ne_zero (p.sum z₀) hFz₀

/-- Full-rank qubit counterexample showing simultaneous divergence of both the `cuQCGF` cumulant
series (at `τ = 2`) and the `cuQRenyiReal` cumulant series (at `α = 3 > 1`). -/
theorem exists_posDef_pair_not_summable_cumulant_series :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      IsAdmissiblePair ρ σ ∧ ρ.PosDef ∧ σ.PosDef ∧
      ¬ Summable (fun k : ℕ ↦
          (2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) * cuQCumulant ρ σ (k + 1)) ∧
      ¬ Summable (fun k : ℕ ↦
          ((3 : ℝ) - 1) ^ k / ((k + 1).factorial : ℝ) * cuQCumulant ρ σ (k + 1)) := by
  have hpi : Real.pi / 2 < |(2 : ℝ)| := by rw [abs_of_pos two_pos]; linarith [Real.pi_lt_four]
  have hdiv_cgf : ¬ Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
      cuQCumulant halfEyeTwo coshBiasState (k + 1)) :=
    not_summable_cuQCGF_series_of_pi_div_two_lt hpi
  refine ⟨halfEyeTwo, coshBiasState, isAdmissiblePair_halfEyeTwo_coshBiasState,
    posDef_halfEyeTwo, posDef_coshBiasState, hdiv_cgf, fun hsum_renyi ↦ hdiv_cgf ?_⟩
  refine (hsum_renyi.mul_left (2 : ℝ)).congr fun k ↦ ?_
  have h31 : (3 : ℝ) - 1 = 2 := by norm_num
  rw [h31, pow_succ']; ring

end CumulantDivergence

/-! ### Part 2: Counterexample and Repaired Normalization for the Scaling Example -/

section ScalingNormalization

/-- Normalization analysis for the rescaled identity pair `(I / d, I / (2d))`: `I / d` is a
density matrix, `I / (2d)` has trace `1 / 2` and therefore fails `IsDensityMatrix` and
`IsAdmissiblePair`, so the domain-guarded functional `cuQRenyi` evaluates to `⊤` while the
unnormalized formula `cuQRenyiReal` gives `log 2` and normalizing both states to `I / d` yields
`0`. -/
theorem rescaled_half_one_not_densityMatrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).IsDensityMatrix ∧
    ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).trace = (2 : ℂ)⁻¹ ∧
    ¬ ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).IsDensityMatrix ∧
    ¬ IsAdmissiblePair ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))
        ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) ∧
    ∀ α : ℝ, α ≠ 1 →
      cuQRenyi α ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))
        ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) = ⊤ ∧
      cuQRenyiReal α ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))
        ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) = Real.log 2 ∧
      cuQRenyi α ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))
        ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) = 0 := by
  have hdm : ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).IsDensityMatrix :=
    isDensityMatrix_inv_card_smul_one
  have htr : ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).trace = (2 : ℂ)⁻¹ := by
    have hd : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [trace_smul, trace_one, Complex.real_smul]; push_cast; field_simp [hd]
  have hnot_dm : ¬ ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)).IsDensityMatrix := fun h ↦ by
    have h1 := h.trace; rw [htr] at h1; norm_num at h1
  have hnot_adm : ¬ IsAdmissiblePair ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))
      ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) := fun h ↦ hnot_dm h.isDensityMatrix_right
  exact ⟨hdm, htr, hnot_dm, hnot_adm, fun α hα ↦
    ⟨cuQRenyi_of_not_isAdmissiblePair α hnot_adm, cuQRenyiReal_rescaled_half_one hα,
      cuQRenyi_self α hdm⟩⟩

end ScalingNormalization

/-! ### Part 3: Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Full-rank diagonal qubit density matrix `diag(3 / 4, 1 / 4)`. -/
def witnessDiagState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then (3 / 4 : ℂ) else (1 / 4 : ℂ)) else 0

theorem witnessDiagState_def : witnessDiagState =
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (3 / 4 : ℂ) else (1 / 4 : ℂ)) else 0 := by
  rfl

/-- Full-rank diagonal qubit density matrix `diag(1 / 4, 3 / 4)` with opposite eigenvalue order to
`witnessDiagState`. -/
def witnessDiagStateSwap : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 / 4 : ℂ) else (3 / 4 : ℂ)) else 0

theorem witnessDiagStateSwap_def : witnessDiagStateSwap =
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 / 4 : ℂ) else (3 / 4 : ℂ)) else 0 := by
  rfl

/-- Full-rank coherent qubit density matrix with diagonal `1 / 2` and off-diagonal `1 / 4`. -/
def witnessCohState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℂ) else (1 / 4 : ℂ)

theorem witnessCohState_def : witnessCohState =
    Matrix.of fun i j ↦ if i = j then (1 / 2 : ℂ) else (1 / 4 : ℂ) := by rfl

/-- Rank-one pure qubit density matrix `|0⟩⟨0|`. -/
def witnessPureState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

theorem witnessPureState_def : witnessPureState =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- The diagonal witness state `witnessDiagState` is positive definite. -/
theorem posDef_witnessDiagState : witnessDiagState.PosDef := by
  have heq : witnessDiagState = Matrix.diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDiagState_def]
  rw [heq, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact Complex.zero_lt_real.mpr (by norm_num)
  · exact Complex.zero_lt_real.mpr (by norm_num)

/-- The diagonal witness state `witnessDiagState` is a density matrix. -/
theorem isDensityMatrix_witnessDiagState : witnessDiagState.IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posDef_witnessDiagState.posSemidef, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, witnessDiagState_def,
    Matrix.of_apply]
  norm_num

/-- The swapped diagonal witness state `witnessDiagStateSwap` is positive definite. -/
theorem posDef_witnessDiagStateSwap : witnessDiagStateSwap.PosDef := by
  have heq : witnessDiagStateSwap = Matrix.diagonal ![((1 / 4 : ℝ) : ℂ), ((3 / 4 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDiagStateSwap_def]
  rw [heq, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact Complex.zero_lt_real.mpr (by norm_num)
  · exact Complex.zero_lt_real.mpr (by norm_num)

/-- The swapped diagonal witness state `witnessDiagStateSwap` is a density matrix. -/
theorem isDensityMatrix_witnessDiagStateSwap : witnessDiagStateSwap.IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posDef_witnessDiagStateSwap.posSemidef, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, witnessDiagStateSwap_def,
    Matrix.of_apply]
  norm_num

/-- The coherent witness state `witnessCohState` is positive definite. -/
theorem posDef_witnessCohState : witnessCohState.PosDef := by
  have hH : witnessCohState.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCohState_def, conjTranspose_apply]
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
  have hquad : star x ⬝ᵥ (witnessCohState *ᵥ x) =
      (((1 / 4 : ℝ) * (‖x 0 + x 1‖ ^ 2 + ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      witnessCohState_def, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      Complex.ofReal_mul, Complex.ofReal_add, hsq, map_add]
    norm_num; ring
  rw [hquad]
  have hne_or : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  refine Complex.zero_lt_real.mpr ?_
  rcases hne_or with h0 | h1
  · have : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    nlinarith [sq_nonneg ‖x 0 + x 1‖, sq_nonneg ‖x 1‖]
  · have : 0 < ‖x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    nlinarith [sq_nonneg ‖x 0 + x 1‖, sq_nonneg ‖x 0‖]

/-- The coherent witness state `witnessCohState` is a density matrix. -/
theorem isDensityMatrix_witnessCohState : witnessCohState.IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posDef_witnessCohState.posSemidef, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, witnessCohState_def,
    Matrix.of_apply]
  norm_num

/-- The pure witness state `witnessPureState` is a density matrix. -/
theorem isDensityMatrix_witnessPureState : witnessPureState.IsDensityMatrix := by
  have hH : witnessPureState.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessPureState_def, conjTranspose_apply]
  have hpsd : witnessPureState.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    have hquad : star x ⬝ᵥ (witnessPureState *ᵥ x) = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        witnessPureState_def, Matrix.of_apply, Fin.isValue, true_and, ↓reduceIte, and_false,
        one_ne_zero, false_and, one_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']; ring
    rw [hquad]; exact Complex.zero_le_real.mpr (sq_nonneg _)
  refine isDensityMatrix_iff.mpr ⟨hpsd, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, witnessPureState_def,
    Matrix.of_apply]
  norm_num

/-- The pure witness state `witnessPureState` is rank-deficient (not positive definite). -/
theorem not_posDef_witnessPureState : ¬ witnessPureState.PosDef := fun hpd ↦ by
  let v : Fin 2 → ℂ := Pi.single (1 : Fin 2) (1 : ℂ)
  have hv0 : witnessPureState *ᵥ v = 0 := by
    ext i; fin_cases i <;> simp [v, witnessPureState_def, mulVec, dotProduct]
  have hv_eq : v = 0 := hpd.mulVec_injective (by rw [hv0, mulVec_zero])
  have h1 := congrFun hv_eq (1 : Fin 2)
  simp [v] at h1

private lemma witnessDiagState_not_commute_witnessCohState :
    witnessDiagState * witnessCohState ≠ witnessCohState * witnessDiagState := fun h ↦ by
  have h01 := congr_fun₂ h (0 : Fin 2) (1 : Fin 2)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, witnessDiagState_def, witnessCohState_def,
    Matrix.of_apply, Fin.isValue] at h01
  norm_num at h01

private lemma witnessPureState_not_commute_witnessCohState :
    witnessPureState * witnessCohState ≠ witnessCohState * witnessPureState := fun h ↦ by
  have h01 := congr_fun₂ h (0 : Fin 2) (1 : Fin 2)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, witnessPureState_def, witnessCohState_def,
    Matrix.of_apply, Fin.isValue] at h01
  norm_num at h01

/-- Joint full-rank non-commuting qubit witness satisfying strict positivity, strict order-zero
negativity, strict relative quantumness, positive derivative and strict order monotonicity of the
regularized functional, and all hypotheses of `CoPQDPIConjecture` for both diagonal dephasing and
depolarizing channels with strict quantumness drop under diagonal dephasing. -/
theorem exists_noncommuting_posDef_joint_witness :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      IsAdmissiblePair ρ σ ∧ ρ.PosDef ∧ σ.PosDef ∧ ρ * σ ≠ σ * ρ ∧
      0 < cuQRenyiReal 2 ρ σ ∧
      regCuQRenyi 0 ρ σ (1 / 2) < 0 ∧
      0 < regRelativeQuantumness ρ σ (1 / 2) ∧
      0 < deriv (fun t ↦ regCuQRenyi t ρ σ (1 / 2)) 2 ∧
      regCuQRenyi (3 / 2) ρ σ (1 / 2) < regCuQRenyi 2 ρ σ (1 / 2) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsCoPChannel (diagDephasingChannel (n := Fin 2)) ∧
      LinearMap.ker (diagDephasingChannel (regState σ (1 / 2))).mulVecLin ≤
        LinearMap.ker (diagDephasingChannel (regState ρ (1 / 2))).mulVecLin ∧
      IsCoPChannel (depolarizingChannel (n := Fin 2) (1 / 2)) ∧
      LinearMap.ker (depolarizingChannel (1 / 2) (regState σ (1 / 2))).mulVecLin ≤
        LinearMap.ker (depolarizingChannel (1 / 2) (regState ρ (1 / 2))).mulVecLin ∧
      relativeQuantumness (diagDephasingChannel (regState ρ (1 / 2)))
        (diagDephasingChannel (regState σ (1 / 2))) = 0 ∧
      relativeQuantumness (diagDephasingChannel (regState ρ (1 / 2)))
        (diagDephasingChannel (regState σ (1 / 2))) < regRelativeQuantumness ρ σ (1 / 2) := by
  have hρ := isDensityMatrix_witnessDiagState; have hσ := isDensityMatrix_witnessCohState
  have hadm := IsAdmissiblePair.of_posDef posDef_witnessDiagState posDef_witnessCohState
    hρ.trace hσ.trace
  have hnc := witnessDiagState_not_commute_witnessCohState
  have hne : witnessDiagState ≠ witnessCohState := fun h ↦ hnc (by rw [h])
  have hε_oo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hε_oc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hε_oo
  have hcuq_pos : 0 < cuQRenyiReal 2 witnessDiagState witnessCohState :=
    lt_of_le_of_ne (cuQRenyiReal_nonneg (by norm_num) hadm)
      (Ne.symm ((cuQRenyiReal_eq_zero_iff (by norm_num) hadm).not.mpr hne))
  have hq_pos : 0 < regRelativeQuantumness witnessDiagState witnessCohState (1 / 2) :=
    (regRelativeQuantumness_pos_iff hρ hσ hε_oo).mpr hnc
  have hzero_neg : regCuQRenyi 0 witnessDiagState witnessCohState (1 / 2) < 0 := by
    rw [regRelativeQuantumness_def] at hq_pos; linarith
  have hreg_ne : regState witnessDiagState (1 / 2) ≠ regState witnessCohState (1 / 2) := by
    rw [ne_eq, regState_eq_iff]; push Not; exact ⟨by norm_num, hne⟩
  have hderiv_pos : 0 < deriv (fun t ↦ regCuQRenyi t witnessDiagState witnessCohState (1 / 2)) 2 :=
    lt_of_le_of_ne (deriv_regCuQRenyi_nonneg hρ witnessCohState hε_oc (by norm_num))
      (Ne.symm ((deriv_regCuQRenyi_eq_zero_iff hρ hσ hε_oc (by norm_num)).not.mpr hreg_ne))
  have hmono : regCuQRenyi (3 / 2) witnessDiagState witnessCohState (1 / 2) <
      regCuQRenyi 2 witnessDiagState witnessCohState (1 / 2) :=
    strictMonoOn_regCuQRenyi_of_ne hρ hσ hε_oo hne (by norm_num) (by norm_num) (by norm_num)
  have hcop_deph : IsCoPChannel (diagDephasingChannel (n := Fin 2)) :=
    isCoPChannel_diagDephasingChannel
  have hcop_depol : IsCoPChannel (depolarizingChannel (n := Fin 2) (1 / 2)) :=
    isCoPChannel_depolarizingChannel (by norm_num)
  have hker_deph := (ker_eq_of_isCPTP_of_posDef (isCoPChannel_iff.mp hcop_deph).1
    (posDef_regState hσ hε_oc) (posDef_regState hρ hε_oc)).le
  have hker_depol := (ker_eq_of_isCPTP_of_posDef (isCoPChannel_iff.mp hcop_depol).1
    (posDef_regState hσ hε_oc) (posDef_regState hρ hε_oc)).le
  have hdeph_zero := relativeQuantumness_diagDephasingChannel_regState hρ hσ hε_oc
  exact ⟨witnessDiagState, witnessCohState, hadm, posDef_witnessDiagState, posDef_witnessCohState,
    hnc, hcuq_pos, hzero_neg, hq_pos, hderiv_pos, hmono, hε_oo, hcop_deph, hker_deph, hcop_depol,
    hker_depol, hdeph_zero, by rwa [hdeph_zero]⟩

/-- Rank-deficient non-commuting qubit witness with strict support inclusion (`supp(ρ) ⊊ supp(σ)`)
satisfying strict positivity, the discrete path-integral convergence limit, and the regularization
recovery limit as `ε → 0⁺`. -/
theorem exists_rankDeficient_noncommuting_strict_support_witness :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρσ : IsAdmissiblePair ρ σ),
      ¬ ρ.PosDef ∧ σ.PosDef ∧ ρ * σ ≠ σ * ρ ∧
      0 < cuQRenyiReal 2 ρ σ ∧
      Tendsto (fun N ↦ ((2 : ℝ) - 1)⁻¹ * Real.log (pathIntegralSum 2
        hρσ.isDensityMatrix_left.isHermitian hρσ.isDensityMatrix_right.isHermitian N).re)
        atTop (𝓝 (cuQRenyiReal 2 ρ σ)) ∧
      Tendsto (fun ε : ℝ ↦ regCuQRenyi 2 ρ σ ε) (𝓝[>] 0) (𝓝 (cuQRenyiReal 2 ρ σ)) := by
  have hadm := IsAdmissiblePair.of_isDensityMatrix_posDef isDensityMatrix_witnessPureState
    posDef_witnessCohState isDensityMatrix_witnessCohState.trace
  have hnc := witnessPureState_not_commute_witnessCohState
  have hcuq_pos : 0 < cuQRenyiReal 2 witnessPureState witnessCohState :=
    lt_of_le_of_ne (cuQRenyiReal_nonneg (by norm_num) hadm)
      (Ne.symm ((cuQRenyiReal_eq_zero_iff (by norm_num) hadm).not.mpr fun h ↦ hnc (by rw [h])))
  exact ⟨witnessPureState, witnessCohState, hadm, not_posDef_witnessPureState,
    posDef_witnessCohState, hnc, hcuq_pos, tendsto_pathIntegral_cuQRenyiReal 2 hadm,
    tendsto_regCuQRenyi_zero_right (by norm_num) hadm⟩

private lemma isDensityMatrix_fromBlocks_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsDensityMatrix) :
    (Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℂ) 0
      (0 : Matrix (Fin 1) (Fin 1) ℂ)).IsDensityMatrix := by
  have hH := hA.isHermitian.fromBlocks conjTranspose_zero
    (isHermitian_zero (n := Fin 1) (α := ℂ))
  have hpsd : (Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℂ) 0
      (0 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    have hdot : star x ⬝ᵥ
        (Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℂ) 0
          (0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
      rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from (Sum.elim_comp_inl_inr x).symm,
        fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]; exact hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  refine isDensityMatrix_iff.mpr ⟨hpsd, ?_⟩
  change ∑ x : Fin 2 ⊕ Fin 1,
    Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℂ) 0 (0 : Matrix (Fin 1) (Fin 1) ℂ) x x = 1
  rw [Fintype.sum_sum_type]
  simpa [Matrix.trace] using hA.trace

private lemma mem_ker_fromBlocks_zero_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosDef)
    (x : Fin 2 ⊕ Fin 1 → ℂ) :
    x ∈ LinearMap.ker (Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℂ) 0
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).mulVecLin ↔ x ∘ Sum.inl = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  conv_lhs =>
    rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from (Sum.elim_comp_inl_inr x).symm]
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl]
  refine ⟨fun h ↦ hA.mulVec_injective ?_, fun h ↦ ?_⟩
  · rw [mulVec_zero]; ext i; simpa using congrFun h (Sum.inl i)
  · rw [h, mulVec_zero, zero_mulVec, Sum.elim_zero_zero]

private lemma not_posDef_fromBlocks_zero (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ (Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℂ) 0
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := fun hpd ↦ by
  let v : Fin 2 ⊕ Fin 1 → ℂ := Pi.single (Sum.inr (0 : Fin 1)) (1 : ℂ)
  have hvl : v ∘ Sum.inl = 0 := by ext i; simp [v]
  have hv0 : Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℂ) 0
      (0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v = 0 := by
    rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) from (Sum.elim_comp_inl_inr v).symm,
      fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, hvl,
      mulVec_zero, zero_mulVec, Sum.elim_zero_zero]
  have hv_eq : v = 0 := hpd.mulVec_injective (by rw [hv0, mulVec_zero])
  have h1 := congrFun hv_eq (Sum.inr (0 : Fin 1))
  simp [v] at h1

/-- Equal-support qutrit witness where both states are rank-deficient and non-commuting,
simultaneously realizing strict positivity of `cuQRenyiReal 2` and strict positivity of
unregularized `relativeQuantumness`. -/
theorem exists_both_rankDeficient_noncommuting_equal_support_witness :
    ∃ ρ σ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ,
      IsAdmissiblePair ρ σ ∧ ¬ ρ.PosDef ∧ ¬ σ.PosDef ∧
      LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin ∧
      ρ * σ ≠ σ * ρ ∧
      0 < cuQRenyiReal 2 ρ σ ∧
      0 < relativeQuantumness ρ σ := by
  let ρ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ := Matrix.fromBlocks witnessDiagState 0 0 0
  let σ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ := Matrix.fromBlocks witnessCohState 0 0 0
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_fromBlocks_zero isDensityMatrix_witnessDiagState
  have hσ : σ.IsDensityMatrix := isDensityMatrix_fromBlocks_zero isDensityMatrix_witnessCohState
  have hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin := by
    ext x
    rw [mem_ker_fromBlocks_zero_iff posDef_witnessDiagState,
      mem_ker_fromBlocks_zero_iff posDef_witnessCohState]
  have hadm : IsAdmissiblePair ρ σ := isAdmissiblePair_iff.mpr ⟨hρ, hσ, hker.ge⟩
  have hnc : ρ * σ ≠ σ * ρ := fun h ↦ by
    have h1 : ρ * σ = Matrix.fromBlocks (witnessDiagState * witnessCohState) 0 0 0 := by
      simp [ρ, σ, fromBlocks_multiply]
    have h2 : σ * ρ = Matrix.fromBlocks (witnessCohState * witnessDiagState) 0 0 0 := by
      simp [ρ, σ, fromBlocks_multiply]
    rw [h1, h2] at h
    exact witnessDiagState_not_commute_witnessCohState <| by
      ext i j; simpa using congr_fun₂ h (Sum.inl i) (Sum.inl j)
  have hcuq_pos : 0 < cuQRenyiReal 2 ρ σ :=
    lt_of_le_of_ne (cuQRenyiReal_nonneg (by norm_num) hadm)
      (Ne.symm ((cuQRenyiReal_eq_zero_iff (by norm_num) hadm).not.mpr fun h ↦ hnc (by rw [h])))
  exact ⟨ρ, σ, hadm, not_posDef_fromBlocks_zero witnessDiagState,
    not_posDef_fromBlocks_zero witnessCohState, hker, hnc, hcuq_pos,
    (relativeQuantumness_pos_iff_of_ker_eq hρ hσ hker).mpr hnc⟩

/-- Commuting qubit witness with opposite eigenvalue orderings `diag(3 / 4, 1 / 4)` and
`diag(1 / 4, 3 / 4)`, demonstrating arbitrary-eigenbasis Theorem 1 convergence and exact
commuting path-integral collapse (`exists_common_basis_pathIntegral_collapse_of_commute`) even
though the states' canonical descending-order eigenbases do not coincide. -/
theorem exists_commuting_opposite_order_pathIntegral_witness :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
      (φ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (p q : Fin 2 → ℝ),
      IsAdmissiblePair ρ σ ∧ ρ.PosDef ∧ σ.PosDef ∧ ρ ≠ σ ∧ ρ * σ = σ * ρ ∧
      IsOrthonormalEigenbasis ρ φ p ∧ IsOrthonormalEigenbasis σ φ q ∧
      (∀ N : ℕ, 0 < N →
        pathIntegralSumOfBasis 2 p q φ φ N =
          ((∑ i : Fin 2,
            if 0 < p i then p i ^ (2 : ℝ) * q i ^ (1 - (2 : ℝ)) else 0 : ℝ) : ℂ)) ∧
      Tendsto (fun N ↦ ((2 : ℝ) - 1)⁻¹ * Real.log (pathIntegralSumOfBasis 2 p q φ φ N).re)
        atTop (𝓝 (cuQRenyiReal 2 ρ σ)) ∧
      cuQRenyiReal 2 ρ σ = classicalRenyiDiv 2 p q := by
  have hρ := isDensityMatrix_witnessDiagState; have hσ := isDensityMatrix_witnessDiagStateSwap
  have hadm := IsAdmissiblePair.of_posDef posDef_witnessDiagState posDef_witnessDiagStateSwap
    hρ.trace hσ.trace
  have hne : witnessDiagState ≠ witnessDiagStateSwap := fun h ↦ by
    have h00 := congr_fun₂ h (0 : Fin 2) (0 : Fin 2)
    simp only [witnessDiagState_def, witnessDiagStateSwap_def, Matrix.of_apply, ↓reduceIte] at h00
    norm_num at h00
  have hcomm :
      witnessDiagState * witnessDiagStateSwap = witnessDiagStateSwap * witnessDiagState := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessDiagState_def, witnessDiagStateSwap_def, Matrix.mul_apply] <;> norm_num
  obtain ⟨φ, p, q, hφρ, hφσ, _, hsum, hcl⟩ :=
    exists_common_basis_pathIntegral_collapse_of_commute hadm hcomm
  exact ⟨witnessDiagState, witnessDiagStateSwap, φ, p, q, hadm, posDef_witnessDiagState,
    posDef_witnessDiagStateSwap, hne, hcomm, hφρ, hφσ, fun _ hN ↦ hsum 2 hN,
    tendsto_pathIntegralOfBasis_cuQRenyiReal 2 hadm hφρ hφσ, hcl two_ne_zero⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_31205
