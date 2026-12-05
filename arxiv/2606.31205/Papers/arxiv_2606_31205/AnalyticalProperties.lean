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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.TraceInequalities
public import Papers.arxiv_2606_31205.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Analytical Properties of the Cumulant-Based Quantum Relative Rényi Functional

Formalizes the analytical and structural properties of the cumulant-based quantum relative Rényi
functional from Section 6 of Meunson and Deesuwan, *"Cumulant-based quantum relative Rényi
functional"* (`arXiv:2606.31205v1`), proved under standard Lean axioms.

## Source correspondence

- **Lemma 1** (`Lem1`, Schatten–Hölder): `schatten_holder`, `schatten_holder_one_infty`.
- **Proposition 1** (`Prop:Continuity`), **Corollary 1** (`Prop:RegularizedContinuity`) &
  **Remark** (continuity): `continuousOn_cuQRenyiReal_posDef`,
  `tendsto_cuQRenyiReal_of_tendsto_schattenNorm_one`,
  `tendsto_cuQRenyi_of_tendsto_schattenNorm_one`, `continuousOn_regCuQRenyi`.
- **Proposition 2** (`Prop:Normalization`) & **Example 1** (`ex:scaling`, normalization & scaling):
  `cuQRenyiReal_self`, `cuQRenyi_self`, `cuQRenyiReal_one_half_one`,
  `cuQRenyiReal_rescaled_half_one`.
- **Proposition 3** (unitary invariance): `cuQRenyiReal_unitary_conj`, `cuQRenyi_unitary_conj`.
- **Proposition 4** (`eq:additivity`, tensor additivity): `isAdmissiblePair_kronecker`,
  `cuQGenFun_kronecker`, `cuQRenyiReal_kronecker`, `cuQRenyi_kronecker`.
- **Proposition 5** (`eq:direct-sum-mean`) & **Remark** (direct-sum generalized mean):
  `kolmogorovNagumoGen`, `kolmogorovNagumoInv`, `cuQGenFun_fromBlocks`, `cuQRenyiReal_fromBlocks`,
  `isAdmissiblePair_half_fromBlocks`, `cuQRenyiReal_half_fromBlocks`, `cuQRenyi_half_fromBlocks`.
- **Proposition 6** (`prop:classical-reduction`, Umegaki limit): `tendsto_cuQRenyiReal_one`,
  `tendsto_cuQRenyiReal_one_right`.
- **Proposition 7** (`eq:classical-reduction`, classical consistency): `cuQRenyiReal_of_commute`,
  `cuQRenyi_eq_petzRenyiDiv_of_commute`.
- **Theorem 2** (positivity & vanishing): `cuQRenyiReal_nonneg`, `cuQRenyi_nonneg`,
  `cuQRenyiReal_eq_zero_iff`, `cuQRenyi_eq_zero_iff`.
- **Theorem 3** (`Th10`, monotonicity in `α > 1`): `cuQRenyiReal_mono_alpha`,
  `cuQRenyi_mono_alpha`.

## Formalization Notes

In Section 6 (`section06.tex`, Example 1), the rescaled operator
`σ' = I / (2d)` has trace `1 / 2 ≠ 1` and therefore is not a unit-trace density operator.
`cuQRenyiReal_rescaled_half_one` proves the algebraic evaluation `Real.log 2` for the raw formula,
while `WitnessesAndErrata.lean` (`rescaled_half_one_not_densityMatrix`) and
`README.md#formalization-notes` record the trace-normalization discrepancy and the repaired
unit-trace normalization.
-/

public section
noncomputable section

open Filter Matrix NormedSpace Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2606_31205

/-! ### Section 1: Schatten–Hölder Trace Inequalities -/

section SchattenHolder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugate-exponent Schatten–Hölder trace inequality: for `1 ≤ p`, `1 ≤ q` with
`1 / p + 1 / q = 1`, `‖(A * B).trace‖ ≤ Matrix.schattenNorm p A * Matrix.schattenNorm q B`. -/
theorem schatten_holder {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1)
    (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ Matrix.schattenNorm p A * Matrix.schattenNorm q B :=
  Matrix.norm_trace_mul_le_schattenNorm hp hq hpq A B

open scoped Matrix.Norms.L2Operator in
/-- Boundary `(1, ∞)` Schatten–Hölder trace inequality:
`‖(A * B).trace‖ ≤ Matrix.schattenNorm 1 A * ‖B‖`, where `‖B‖` is the `L²` operator norm. -/
theorem schatten_holder_one_infty (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ Matrix.schattenNorm 1 A * ‖B‖ :=
  Matrix.norm_trace_mul_le_schattenNorm_one_mul_l2_opNorm A B
end SchattenHolder

/-! ### Section 2: Continuity on Full-Rank States and Regularized Continuity -/

section Continuity
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n]

private lemma continuous_matrix_trace : Continuous (Matrix.trace : Matrix n n ℂ → ℂ) := by
  change Continuous fun M : Matrix n n ℂ ↦ ∑ i, M i i; fun_prop

variable [DecidableEq n]

private lemma continuous_matrix_exp : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) := by
  open scoped Matrix.Norms.Operator in exact NormedSpace.exp_continuous

private lemma schattenNorm_one_of_isDensityMatrix {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.schattenNorm 1 ρ = 1 := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef hρ.posSemidef,
    CFC.rpow_one ρ hρ.posSemidef.nonneg, hρ.re_trace, Real.one_rpow]

/-- For every fixed `α : ℝ`, the real-valued cumulant-based quantum relative Rényi functional
`(ρ, σ) ↦ cuQRenyiReal α ρ σ` is continuous on pairs of full-rank density matrices. -/
theorem continuousOn_cuQRenyiReal_posDef (α : ℝ) :
    ContinuousOn (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ cuQRenyiReal α p.1 p.2)
      {p | p.1.IsDensityMatrix ∧ p.1.PosDef ∧ p.2.IsDensityMatrix ∧ p.2.PosDef} := by
  let S : Set (Matrix n n ℂ × Matrix n n ℂ) :=
    {p | p.1.IsDensityMatrix ∧ p.1.PosDef ∧ p.2.IsDensityMatrix ∧ p.2.PosDef}
  have hlog : ContinuousOn (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ) {P | P.PosDef} :=
    (Matrix.contDiffOn_cfc_log (k := 0)).continuousOn
  have hlog1 : ContinuousOn (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ cfc Real.log p.1) S :=
    hlog.comp continuousOn_fst fun _ hp ↦ hp.2.1
  have hlog2 : ContinuousOn (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ cfc Real.log p.2) S :=
    hlog.comp continuousOn_snd fun _ hp ↦ hp.2.2.2
  have hexp : ContinuousOn (fun p : Matrix n n ℂ × Matrix n n ℂ ↦
        exp ((α - 1) • (cfc Real.log p.1 - cfc Real.log p.2))) S :=
    continuous_matrix_exp.comp_continuousOn ((hlog1.sub hlog2).const_smul (α - 1))
  have hgen : ContinuousOn (fun p : Matrix n n ℂ × Matrix n n ℂ ↦
        (p.1 * exp ((α - 1) • (cfc Real.log p.1 - cfc Real.log p.2))).trace.re) S :=
    Complex.continuous_re.comp_continuousOn
      (continuous_matrix_trace.comp_continuousOn (continuousOn_fst.mul hexp))
  have hne : ∀ p ∈ S,
      (p.1 * exp ((α - 1) • (cfc Real.log p.1 - cfc Real.log p.2))).trace.re ≠ 0 := fun p hp ↦ by
    rw [← quantumRelSurprisal_def, ← cuQGenFun_of_posDef hp.2.1 p.2 (α - 1)]
    exact (cuQGenFun_pos_of_isDensityMatrix hp.1 p.2 (α - 1)).ne'
  refine ((hgen.log hne).const_mul (α - 1)⁻¹).congr fun p hp ↦ ?_
  rw [cuQRenyiReal_def, cuQCGF_def, cuQGenFun_of_posDef hp.2.1 p.2 (α - 1), quantumRelSurprisal_def]

/-- Trace-norm sequential continuity of `cuQRenyiReal` on full-rank density matrices: for any fixed
`α : ℝ`, if sequences of full-rank density matrices `(ρs k, σs k)` converge to full-rank density
matrices `(ρ, σ)` in trace norm (`Matrix.schattenNorm 1`), then
`cuQRenyiReal α (ρs k) (σs k) → cuQRenyiReal α ρ σ`. -/
theorem tendsto_cuQRenyiReal_of_tendsto_schattenNorm_one (α : ℝ)
    {ρs σs : ℕ → Matrix n n ℂ} {ρ σ : Matrix n n ℂ}
    (hρs : ∀ k, (ρs k).IsDensityMatrix ∧ (ρs k).PosDef)
    (hσs : ∀ k, (σs k).IsDensityMatrix ∧ (σs k).PosDef)
    (hρ : ρ.IsDensityMatrix ∧ ρ.PosDef) (hσ : σ.IsDensityMatrix ∧ σ.PosDef)
    (hρ_lim : Tendsto (fun k ↦ Matrix.schattenNorm 1 (ρs k - ρ)) atTop (𝓝 0))
    (hσ_lim : Tendsto (fun k ↦ Matrix.schattenNorm 1 (σs k - σ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ cuQRenyiReal α (ρs k) (σs k)) atTop (𝓝 (cuQRenyiReal α ρ σ)) := by
  have hlog_lim {As : ℕ → Matrix n n ℂ} {A : Matrix n n ℂ} (hAs : ∀ k, (As k).PosDef)
      (hA : A.PosDef) (hlim : Tendsto (fun k ↦ Matrix.schattenNorm 1 (As k - A)) atTop (𝓝 0)) :
      Tendsto (fun k ↦ cfc Real.log (As k)) atTop (𝓝 (cfc Real.log A)) :=
    ((Matrix.contDiffOn_cfc_log (k := 0)).continuousOn A hA).tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ Matrix.l2_opNorm_le_schattenNorm zero_lt_one (As k - A)) hlim)
        (Eventually.of_forall hAs)
  let X : ℕ → Matrix n n ℂ := fun k ↦ (α - 1) • quantumRelSurprisal (ρs k) (σs k)
  let X₀ : Matrix n n ℂ := (α - 1) • quantumRelSurprisal ρ σ
  have hexp : Tendsto (fun k ↦ exp (X k)) atTop (𝓝 (exp X₀)) :=
    (continuous_matrix_exp.tendsto X₀).comp <| by
      simpa only [X, X₀, quantumRelSurprisal_def] using
        ((hlog_lim (fun k ↦ (hρs k).2) hρ.2 hρ_lim).sub
          (hlog_lim (fun k ↦ (hσs k).2) hσ.2 hσ_lim)).const_smul (α - 1)
  have hgen : Tendsto (fun k ↦ cuQGenFun (ρs k) (σs k) (α - 1)) atTop
      (𝓝 (cuQGenFun ρ σ (α - 1))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by
        simpa using (hρ_lim.mul hexp.norm).add (tendsto_iff_norm_sub_tendsto_zero.mp hexp))
    rw [cuQGenFun_of_posDef (hρs k).2 (σs k) (α - 1), cuQGenFun_of_posDef hρ.2 σ (α - 1)]
    change ‖((ρs k * exp (X k)).trace - (ρ * exp X₀).trace).re‖ ≤ _
    calc ‖((ρs k * exp (X k)).trace - (ρ * exp X₀).trace).re‖
        ≤ ‖(ρs k * exp (X k)).trace - (ρ * exp X₀).trace‖ := Complex.abs_re_le_norm _
      _ = ‖((ρs k - ρ) * exp (X k)).trace + (ρ * (exp (X k) - exp X₀)).trace‖ := by
          congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub]; ring
      _ ≤ ‖((ρs k - ρ) * exp (X k)).trace‖ + ‖(ρ * (exp (X k) - exp X₀)).trace‖ := norm_add_le _ _
      _ ≤ Matrix.schattenNorm 1 (ρs k - ρ) * ‖exp (X k)‖ +
            Matrix.schattenNorm 1 ρ * ‖exp (X k) - exp X₀‖ :=
          add_le_add (schatten_holder_one_infty _ _) (schatten_holder_one_infty _ _)
      _ = Matrix.schattenNorm 1 (ρs k - ρ) * ‖exp (X k)‖ + ‖exp (X k) - exp X₀‖ := by
          rw [schattenNorm_one_of_isDensityMatrix hρ.1, one_mul]
  simpa only [Function.comp_def, cuQRenyiReal_def, cuQCGF_def] using
    ((Real.continuousAt_log (cuQGenFun_pos_of_isDensityMatrix hρ.1 σ (α - 1)).ne').tendsto.comp
      hgen).const_mul (α - 1)⁻¹

/-- Trace-norm sequential continuity of the `EReal`-valued functional `cuQRenyi` on pairs of
full-rank density matrices for any fixed `α : ℝ`. -/
theorem tendsto_cuQRenyi_of_tendsto_schattenNorm_one (α : ℝ)
    {ρs σs : ℕ → Matrix n n ℂ} {ρ σ : Matrix n n ℂ}
    (hρs : ∀ k, (ρs k).IsDensityMatrix ∧ (ρs k).PosDef)
    (hσs : ∀ k, (σs k).IsDensityMatrix ∧ (σs k).PosDef)
    (hρ : ρ.IsDensityMatrix ∧ ρ.PosDef) (hσ : σ.IsDensityMatrix ∧ σ.PosDef)
    (hρ_lim : Tendsto (fun k ↦ Matrix.schattenNorm 1 (ρs k - ρ)) atTop (𝓝 0))
    (hσ_lim : Tendsto (fun k ↦ Matrix.schattenNorm 1 (σs k - σ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ cuQRenyi α (ρs k) (σs k)) atTop (𝓝 (cuQRenyi α ρ σ)) := by
  have hadm := IsAdmissiblePair.of_posDef hρ.2 hσ.2 hρ.1.trace hσ.1.trace
  have hadms (k : ℕ) :=
    IsAdmissiblePair.of_posDef (hρs k).2 (hσs k).2 (hρs k).1.trace (hσs k).1.trace
  simp_rw [cuQRenyi_of_isAdmissiblePair α (hadms _), cuQRenyi_of_isAdmissiblePair α hadm]
  exact ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _).comp
    (tendsto_cuQRenyiReal_of_tendsto_schattenNorm_one α hρs hσs hρ hσ hρ_lim hσ_lim)

/-- Continuity of the regularized functional: for any density matrices `ρ, σ` and any fixed
`α : ℝ`, the map `ε ↦ regCuQRenyi α ρ σ ε` is continuous on `(0, 1]`. -/
theorem continuousOn_regCuQRenyi (α : ℝ) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ContinuousOn (fun ε ↦ regCuQRenyi α ρ σ ε) (Set.Ioc 0 1) := by
  have hreg (M : Matrix n n ℂ) : Continuous (regState M) := by
    rw [show regState M = fun ε : ℝ ↦
        (1 - ε) • M + (ε / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ) from funext (regState_def M)]
    fun_prop
  simpa only [Function.comp_def, regCuQRenyi_def] using
    (continuousOn_cuQRenyiReal_posDef α).comp ((hreg ρ).prodMk (hreg σ)).continuousOn
      fun ε hε ↦ ⟨isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε), posDef_regState hρ hε,
        isDensityMatrix_regState hσ (Set.Ioc_subset_Icc_self hε), posDef_regState hσ hε⟩
end Continuity

/-! ### Section 3: Normalization and Unnormalized Scaling Example -/

section NormalizationAndScaling
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Normalization of `cuQRenyiReal`: for every `α : ℝ` and every density matrix `ρ`,
`cuQRenyiReal α ρ ρ = 0`. -/
theorem cuQRenyiReal_self (α : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    cuQRenyiReal α ρ ρ = 0 := by
  rw [cuQRenyiReal_def, cuQCGF_def, cuQGenFun_of_posSemidef hρ.posSemidef,
    supportRelSurprisal_eq_conj, quantumRelSurprisal_def, sub_self, Matrix.mul_zero,
    Matrix.zero_mul, smul_zero, exp_zero, Matrix.mul_one, trace_supportState, hρ.trace,
    Complex.one_re, Real.log_one, mul_zero]

/-- Normalization of `cuQRenyi`: for every `α : ℝ` and every density matrix `ρ`,
`cuQRenyi α ρ ρ = 0`. -/
theorem cuQRenyi_self (α : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    cuQRenyi α ρ ρ = 0 := by
  rw [cuQRenyi_of_isAdmissiblePair α (IsAdmissiblePair.refl hρ), cuQRenyiReal_self α hρ,
    EReal.coe_zero]

private lemma cfc_log_smul_one (a : ℝ) :
    cfc Real.log (a • (1 : Matrix n n ℂ)) = Real.log a • (1 : Matrix n n ℂ) := by
  rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma exp_smul_one (c : ℝ) :
    exp (c • (1 : Matrix n n ℂ)) = Real.exp c • (1 : Matrix n n ℂ) := by
  have hH : (c • (1 : Matrix n n ℂ)).IsHermitian := isHermitian_one.smul (IsSelfAdjoint.all c)
  rw [← hH.cfc_exp, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one]

private lemma cuQGenFun_smul_one_smul_one {a b : ℝ} (ha : 0 < a) (τ : ℝ) :
    cuQGenFun (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)) τ =
      a * Real.exp (τ * (Real.log a - Real.log b)) * (Fintype.card n : ℝ) := by
  rw [cuQGenFun_of_posDef (PosDef.one.smul ha), quantumRelSurprisal_def, cfc_log_smul_one,
    cfc_log_smul_one, ← sub_smul, smul_smul, exp_smul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, trace_smul, trace_one, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.natCast_re]

/-- Unnormalized scaling example for `1` and `2⁻¹ • 1`: on a nonempty finite index type `n` of
cardinality `d = Fintype.card n` and any `α ≠ 1`,
`cuQRenyiReal α 1 (2⁻¹ • 1) = Real.log 2 + Real.log d / (α - 1)`. -/
theorem cuQRenyiReal_one_half_one [Nonempty n] {α : ℝ} (hα : α ≠ 1) :
    cuQRenyiReal α (1 : Matrix n n ℂ) ((2 : ℝ)⁻¹ • (1 : Matrix n n ℂ)) =
      Real.log 2 + Real.log (Fintype.card n) / (α - 1) := by
  have hd : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hgen := cuQGenFun_smul_one_smul_one (n := n) (b := (2 : ℝ)⁻¹) zero_lt_one (α - 1)
  rw [one_smul, one_mul, Real.log_one, Real.log_inv, sub_neg_eq_add, zero_add] at hgen
  rw [cuQRenyiReal_def, cuQCGF_def, hgen, Real.log_mul (Real.exp_ne_zero _) hd.ne', Real.log_exp]
  field_simp [hα']

/-- Rescaled scaling example for `d⁻¹ • 1` and `(2 * d)⁻¹ • 1`: on a nonempty finite index type `n`
of cardinality `d = Fintype.card n` and any `α ≠ 1`,
`cuQRenyiReal α (d⁻¹ • 1) ((2 * d)⁻¹ • 1) = Real.log 2`. -/
theorem cuQRenyiReal_rescaled_half_one [Nonempty n] {α : ℝ} (hα : α ≠ 1) :
    cuQRenyiReal α ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))
      ((2 * Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) = Real.log 2 := by
  have hd : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [cuQRenyiReal_def, cuQCGF_def, cuQGenFun_smul_one_smul_one (inv_pos.mpr hd),
    mul_right_comm, inv_mul_cancel₀ hd.ne', one_mul, Real.log_exp, Real.log_inv, Real.log_inv,
    Real.log_mul (by norm_num) hd.ne']
  field_simp [hα']; ring
/-! ### Section 4: Unitary Invariance -/

/-- Unitary invariance of `cuQRenyiReal`: for any `α : ℝ`, unitary matrix `U`, and matrices `ρ, σ`,
`cuQRenyiReal α (U * ρ * Uᴴ) (U * σ * Uᴴ) = cuQRenyiReal α ρ σ`. -/
theorem cuQRenyiReal_unitary_conj (α : ℝ) (U : Matrix.unitaryGroup n ℂ) (ρ σ : Matrix n n ℂ) :
    cuQRenyiReal α (U.1 * ρ * U.1ᴴ) (U.1 * σ * U.1ᴴ) = cuQRenyiReal α ρ σ :=
  cuQRenyiReal_eq_of_isometry_conj
    (by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U) α ρ σ

/-- Unitary invariance of `cuQRenyi`: for any `α : ℝ`, unitary matrix `U`, and matrices `ρ, σ`,
`cuQRenyi α (U * ρ * Uᴴ) (U * σ * Uᴴ) = cuQRenyi α ρ σ`. -/
theorem cuQRenyi_unitary_conj (α : ℝ) (U : Matrix.unitaryGroup n ℂ) (ρ σ : Matrix n n ℂ) :
    cuQRenyi α (U.1 * ρ * U.1ᴴ) (U.1 * σ * U.1ᴴ) = cuQRenyi α ρ σ :=
  cuQRenyi_eq_of_isometry_conj
    (by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U) α ρ σ
end NormalizationAndScaling

/-! ### Section 5: Support-Factorization and Scaling Infrastructure -/

section SupportFactorization

private lemma mul_supportIsometry {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : ρ * supportIsometry hρ = supportIsometry hρ * supportState hρ := by
  calc ρ * supportIsometry hρ
      = (supportIsometry hρ * supportState hρ * (supportIsometry hρ)ᴴ) * supportIsometry hρ := by
        rw [supportIsometry_conj_supportState hρ]
    _ = supportIsometry hρ * supportState hρ := by
        rw [Matrix.mul_assoc (supportIsometry hρ * _), conjTranspose_mul_supportIsometry hρ,
          Matrix.mul_one]

private lemma exp_conj_of_unitary_isHermitian {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {U : Matrix m k ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    {B : Matrix m m ℂ} (hB : B.IsHermitian) : exp (Uᴴ * B * U) = Uᴴ * exp B * U := by
  have hB' : (Uᴴ * B * U).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hB.eq,
      Matrix.mul_assoc]
  have hcfc := hB'.cfc_mul_eq_mul_cfc hB (by rw [Matrix.mul_assoc, hU2, Matrix.mul_one]) Real.exp
  rw [hB'.cfc_exp, hB.cfc_exp] at hcfc
  rw [← Matrix.mul_one (exp (Uᴴ * B * U)), ← hU1, ← Matrix.mul_assoc, hcfc]

private lemma proj_eq_cfc_indicator_of_posDef {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {V : Matrix n k ℂ} (hV : Vᴴ * V = 1)
    {A : Matrix k k ℂ} (hA : A.PosDef) :
    V * Vᴴ = cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) (V * A * Vᴴ) := by
  have hA1 : cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) A = 1 := by
    rw [cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun x hx ↦ by
        simp [(isStrictlyPositive_iff_posDef.mpr hA).spectrum_pos hx |>.ne'],
      cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint]
  rw [cfc_conj_of_conjTranspose_mul_self hV (by simp) A, hA1, Matrix.mul_one]

/-- Support-basis invariance of `cuQGenFun`: if `Vᴴ * V = 1` and `A.PosDef`, then
`cuQGenFun (V * A * Vᴴ) σ τ = re Tr(A exp(τ (ln A - Vᴴ (ln σ) V)))`. -/
private lemma cuQGenFun_eq_of_support_factorization {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {V : Matrix n k ℂ} (hV : Vᴴ * V = 1)
    {A : Matrix k k ℂ} (hA : A.PosDef) (σ : Matrix n n ℂ) (τ : ℝ) :
    cuQGenFun (V * A * Vᴴ) σ τ =
      (A * exp (τ • (cfc Real.log A - Vᴴ * cfc Real.log σ * V))).trace.re := by
  set ρ : Matrix n n ℂ := V * A * Vᴴ
  have hρ : ρ.PosSemidef := hA.posSemidef.mul_mul_conjTranspose_same V
  rw [cuQGenFun_of_posSemidef hρ]
  set W := supportIsometry hρ; set U := Wᴴ * V
  have hW : Wᴴ * W = 1 := conjTranspose_mul_supportIsometry hρ
  have hproj : W * Wᴴ = V * Vᴴ := by
    rw [proj_eq_cfc_indicator_of_posDef hW (posDef_supportState hρ),
      supportIsometry_conj_supportState hρ, ← proj_eq_cfc_indicator_of_posDef hV hA]
  have hU1 : Uᴴ * U = 1 := by
    rw [show Uᴴ * U = Vᴴ * (W * Wᴴ) * V by
        simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc],
      hproj, show Vᴴ * (V * Vᴴ) * V = (Vᴴ * V) * (Vᴴ * V) by simp only [Matrix.mul_assoc],
      hV, Matrix.one_mul]
  have hU2 : U * Uᴴ = 1 := by
    rw [show U * Uᴴ = Wᴴ * (V * Vᴴ) * W by
        simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc],
      ← hproj, show Wᴴ * (W * Wᴴ) * W = (Wᴴ * W) * (Wᴴ * W) by simp only [Matrix.mul_assoc],
      hW, Matrix.one_mul]
  have hS : Uᴴ * supportState hρ * U = A := by
    rw [show Uᴴ * supportState hρ * U = Vᴴ * (W * supportState hρ * Wᴴ) * V by
        simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc],
      supportIsometry_conj_supportState hρ,
      show Vᴴ * ρ * V = (Vᴴ * V) * A * (Vᴴ * V) by simp only [ρ, Matrix.mul_assoc],
      hV, Matrix.one_mul, Matrix.mul_one]
  have hΔ : Uᴴ * supportRelSurprisal hρ σ * U = cfc Real.log A - Vᴴ * cfc Real.log σ * V := by
    rw [supportRelSurprisal_eq_conj hρ,
      show Uᴴ * (Wᴴ * quantumRelSurprisal ρ σ * W) * U =
          Vᴴ * (W * Wᴴ) * quantumRelSurprisal ρ σ * (W * Wᴴ) * V by
        simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc],
      hproj, show Vᴴ * (V * Vᴴ) * quantumRelSurprisal ρ σ * (V * Vᴴ) * V =
          (Vᴴ * V) * (Vᴴ * quantumRelSurprisal ρ σ * V) * (Vᴴ * V) by simp only [Matrix.mul_assoc],
      hV, Matrix.one_mul, Matrix.mul_one, quantumRelSurprisal_def,
      cfc_conj_of_conjTranspose_mul_self hV Real.log_zero A, Matrix.mul_sub, Matrix.sub_mul]
    congr 1; simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hexp : exp (τ • (cfc Real.log A - Vᴴ * cfc Real.log σ * V)) =
      Uᴴ * exp (τ • supportRelSurprisal hρ σ) * U := by
    rw [← hΔ, show τ • (Uᴴ * supportRelSurprisal hρ σ * U) =
        Uᴴ * (τ • supportRelSurprisal hρ σ) * U by simp only [Matrix.mul_smul, Matrix.smul_mul]]
    exact exp_conj_of_unitary_isHermitian hU1 hU2
      ((isHermitian_supportRelSurprisal hρ σ).smul (IsSelfAdjoint.all τ))
  rw [hexp, ← hS]; congr 1; symm
  rw [show Uᴴ * supportState hρ * U * (Uᴴ * exp (τ • supportRelSurprisal hρ σ) * U) =
        (Uᴴ * supportState hρ * (U * Uᴴ) * exp (τ • supportRelSurprisal hρ σ)) * U by
      simp only [Matrix.mul_assoc],
    trace_mul_comm _ U, hU2, Matrix.mul_one, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U Uᴴ, hU2,
    Matrix.one_mul]

private lemma mul_supportProj_of_ker_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    ρ * (supportIsometry hσ * (supportIsometry hσ)ᴴ) = ρ ∧
      (supportIsometry hσ * (supportIsometry hσ)ᴴ) * ρ = ρ := by
  set P := supportIsometry hσ * (supportIsometry hσ)ᴴ
  have hP : P.IsHermitian := by simp [P, IsHermitian, conjTranspose_mul]
  have hσQ : σ * (1 - P) = 0 := by
    simpa only [P, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP.eq,
      hσ.isHermitian.eq, conjTranspose_zero] using
      congrArg conjTranspose (one_sub_supportIsometry_mul_conjTranspose_mul hσ)
  have hρQ : ρ * (1 - P) = 0 := by
    ext i j
    have hvec : (ρ * (1 - P)) *ᵥ Pi.single j (1 : ℂ) = 0 := by
      rw [← mulVec_mulVec]
      exact hker (by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hσQ, zero_mulVec])
    simpa [mulVec_single] using congrFun hvec i
  have hright : ρ * P = ρ :=
    (by simpa only [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] using hρQ : ρ = ρ * P).symm
  exact ⟨hright, by
    simpa only [conjTranspose_mul, hP.eq, hρ.eq] using congrArg conjTranspose hright⟩

private lemma trace_mul_im_eq_zero {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma cfc_log_smul_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • S) = cfc Real.log S + Real.log c • (1 : Matrix n n ℂ) := by
  have hH : (cfc Real.log S + Real.log c • (1 : Matrix n n ℂ)).IsHermitian :=
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log S)).add
      (isHermitian_one.smul (IsSelfAdjoint.all (Real.log c)))
  have hexp : exp (cfc Real.log S + Real.log c • (1 : Matrix n n ℂ)) = c • S := by
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right (Real.log c)),
      hS.exp_cfc_log, exp_smul_one, Real.exp_log hc, Matrix.mul_smul, Matrix.mul_one]
  rw [← hexp, hH.cfc_log_exp]

private lemma cuQGenFun_smul_same {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : 0 < c) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) (τ : ℝ) :
    cuQGenFun (c • ρ) (c • σ) τ = c * cuQGenFun ρ σ τ := by
  set V := supportIsometry hρ; set W := supportIsometry hσ
  have hV : Vᴴ * V = 1 := conjTranspose_mul_supportIsometry hρ
  have hW : Wᴴ * W = 1 := conjTranspose_mul_supportIsometry hσ
  have hσ_log : cfc Real.log (c • σ) = cfc Real.log σ + Real.log c • (W * Wᴴ) := by
    rw [show c • σ = W * (c • supportState hσ) * Wᴴ by
        rw [Matrix.mul_smul, Matrix.smul_mul, supportIsometry_conj_supportState hσ],
      cfc_conj_of_conjTranspose_mul_self hW Real.log_zero,
      cfc_log_smul_of_posDef (posDef_supportState hσ) hc, Matrix.mul_add, Matrix.add_mul,
      ← cfc_conj_of_conjTranspose_mul_self hW Real.log_zero, supportIsometry_conj_supportState hσ,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hWV : (W * Wᴴ) * V = V := by
    have h1 : (W * Wᴴ) * V * supportState hρ = V * supportState hρ := by
      rw [Matrix.mul_assoc (W * Wᴴ), ← mul_supportIsometry hρ, ← Matrix.mul_assoc,
        (mul_supportProj_of_ker_le hρ.isHermitian hσ hker).2, mul_supportIsometry hρ]
    obtain ⟨Sinv, hSinv⟩ := (posDef_supportState hρ).isUnit.exists_right_inv
    rw [← Matrix.mul_one ((W * Wᴴ) * V), ← hSinv, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, hSinv,
      Matrix.mul_one]
  have hΔ : cfc Real.log (c • supportState hρ) - Vᴴ * cfc Real.log (c • σ) * V =
      supportRelSurprisal hρ σ := by
    rw [cfc_log_smul_of_posDef (posDef_supportState hρ) hc, hσ_log, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc Vᴴ (W * Wᴴ) V, hWV, hV,
      supportRelSurprisal_def]; abel
  rw [show c • ρ = V * (c • supportState hρ) * Vᴴ by
        rw [Matrix.mul_smul, Matrix.smul_mul, supportIsometry_conj_supportState hρ],
    cuQGenFun_eq_of_support_factorization hV ((posDef_supportState hρ).smul hc), hΔ,
    Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    cuQGenFun_of_posSemidef hρ]
end SupportFactorization

/-! ### Section 6: Additivity under Tensor Products -/

section TensorAdditivity
variable {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Admissibility is preserved under Kronecker (tensor) products of state pairs. -/
theorem isAdmissiblePair_kronecker {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) :
    IsAdmissiblePair (ρ ⊗ₖ η) (σ ⊗ₖ Ω) := by
  classical
  have hρ := h₁.isDensityMatrix_left; have hσ := h₁.isDensityMatrix_right
  have hη := h₂.isDensityMatrix_left; have hΩ := h₂.isDensityMatrix_right
  refine isAdmissiblePair_iff.mpr
    ⟨isDensityMatrix_iff.mpr ⟨hρ.posSemidef.kronecker hη.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.trace, hη.trace, mul_one]⟩,
      isDensityMatrix_iff.mpr ⟨hσ.posSemidef.kronecker hΩ.posSemidef, by
        rw [Matrix.trace_kronecker, hσ.trace, hΩ.trace, mul_one]⟩, fun x hx ↦ ?_⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  set W := supportIsometry hσ.posSemidef ⊗ₖ supportIsometry hΩ.posSemidef
  have hW : Wᴴ * W = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_mul_supportIsometry,
      conjTranspose_mul_supportIsometry, one_kronecker_one]
  have hσΩ : σ ⊗ₖ Ω = W * (supportState hσ.posSemidef ⊗ₖ supportState hΩ.posSemidef) * Wᴴ := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      supportIsometry_conj_supportState, supportIsometry_conj_supportState]
  have hWx : Wᴴ *ᵥ x = 0 := by
    have h0 : (supportState hσ.posSemidef ⊗ₖ supportState hΩ.posSemidef) *ᵥ (Wᴴ *ᵥ x) = 0 := by
      have := congrArg (Wᴴ *ᵥ ·) (hσΩ ▸ hx)
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul,
        ← mulVec_mulVec, mulVec_zero] at this
    exact ((posDef_supportState hσ.posSemidef).kronecker
      (posDef_supportState hΩ.posSemidef)).mulVec_injective (by simpa using h0)
  have hρη : (ρ ⊗ₖ η) * (W * Wᴴ) = ρ ⊗ₖ η := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      (mul_supportProj_of_ker_le hρ.isHermitian hσ.posSemidef h₁.ker_le).1,
      (mul_supportProj_of_ker_le hη.isHermitian hΩ.posSemidef h₂.ker_le).1]
  rw [← hρη, ← Matrix.mul_assoc, ← mulVec_mulVec, hWx, mulVec_zero]

variable [DecidableEq n₁] [DecidableEq n₂]

/-- Multiplicativity of `cuQGenFun` under tensor products on all admissible state pairs. -/
theorem cuQGenFun_kronecker {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) (τ : ℝ) :
    cuQGenFun (ρ ⊗ₖ η) (σ ⊗ₖ Ω) τ = cuQGenFun ρ σ τ * cuQGenFun η Ω τ := by
  have hρ := h₁.isDensityMatrix_left; have hσ := h₁.isDensityMatrix_right
  have hη := h₂.isDensityMatrix_left; have hΩ := h₂.isDensityMatrix_right
  set W₁ := supportIsometry hσ.posSemidef; set W₂ := supportIsometry hΩ.posSemidef
  have hW₁ : W₁ᴴ * W₁ = 1 := conjTranspose_mul_supportIsometry hσ.posSemidef
  have hW₂ : W₂ᴴ * W₂ = 1 := conjTranspose_mul_supportIsometry hΩ.posSemidef
  set ρ' := W₁ᴴ * ρ * W₁; set σ' := supportState hσ.posSemidef
  set η' := W₂ᴴ * η * W₂; set Ω' := supportState hΩ.posSemidef
  have hρ_eq : W₁ * ρ' * W₁ᴴ = ρ := by
    have hP := mul_supportProj_of_ker_le hρ.isHermitian hσ.posSemidef h₁.ker_le
    rw [show W₁ * ρ' * W₁ᴴ = (W₁ * W₁ᴴ) * ρ * (W₁ * W₁ᴴ) by simp only [ρ', Matrix.mul_assoc],
      hP.2, hP.1]
  have hη_eq : W₂ * η' * W₂ᴴ = η := by
    have hP := mul_supportProj_of_ker_le hη.isHermitian hΩ.posSemidef h₂.ker_le
    rw [show W₂ * η' * W₂ᴴ = (W₂ * W₂ᴴ) * η * (W₂ * W₂ᴴ) by simp only [η', Matrix.mul_assoc],
      hP.2, hP.1]
  have hW_iso : (W₁ ⊗ₖ W₂)ᴴ * (W₁ ⊗ₖ W₂) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hW₁, hW₂, one_kronecker_one]
  rw [show cuQGenFun (ρ ⊗ₖ η) (σ ⊗ₖ Ω) τ = cuQGenFun (ρ' ⊗ₖ η') (σ' ⊗ₖ Ω') τ by
        rw [← cuQGenFun_eq_of_isometry_conj hW_iso]
        congr 1 <;> rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
        · rw [hρ_eq, hη_eq]
        · rw [supportIsometry_conj_supportState, supportIsometry_conj_supportState],
      show cuQGenFun ρ σ τ = cuQGenFun ρ' σ' τ by
        rw [← cuQGenFun_eq_of_isometry_conj hW₁, hρ_eq, supportIsometry_conj_supportState],
      show cuQGenFun η Ω τ = cuQGenFun η' Ω' τ by
        rw [← cuQGenFun_eq_of_isometry_conj hW₂, hη_eq, supportIsometry_conj_supportState]]
  have hρ' := hρ.posSemidef.conjTranspose_mul_mul_same W₁
  have hη' := hη.posSemidef.conjTranspose_mul_mul_same W₂
  set V₁ := supportIsometry hρ'; set V₂ := supportIsometry hη'
  have hV₁ := conjTranspose_mul_supportIsometry hρ'
  have hV₂ := conjTranspose_mul_supportIsometry hη'
  have hV_iso : (V₁ ⊗ₖ V₂)ᴴ * (V₁ ⊗ₖ V₂) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hV₁, hV₂, one_kronecker_one]
  rw [show ρ' ⊗ₖ η' = (V₁ ⊗ₖ V₂) * (supportState hρ' ⊗ₖ supportState hη') * (V₁ ⊗ₖ V₂)ᴴ by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
        supportIsometry_conj_supportState, supportIsometry_conj_supportState],
    cuQGenFun_eq_of_support_factorization hV_iso
      ((posDef_supportState hρ').kronecker (posDef_supportState hη'))]
  have hΔ : cfc Real.log (supportState hρ' ⊗ₖ supportState hη') -
        (V₁ ⊗ₖ V₂)ᴴ * cfc Real.log (σ' ⊗ₖ Ω') * (V₁ ⊗ₖ V₂) =
      Matrix.kroneckerSum (supportRelSurprisal hρ' σ') (supportRelSurprisal hη' Ω') := by
    rw [(posDef_supportState hρ').cfc_log_kronecker (posDef_supportState hη'),
      (posDef_supportState hσ.posSemidef).cfc_log_kronecker (posDef_supportState hΩ.posSemidef),
      conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_one, hV₁, hV₂, Matrix.kroneckerSum_def, supportRelSurprisal_def,
      supportRelSurprisal_def]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]; ring
  rw [hΔ, Matrix.smul_kroneckerSum, Matrix.exp_kroneckerSum, ← mul_kronecker_mul,
    Matrix.trace_kronecker, Complex.mul_re,
    trace_mul_im_eq_zero (posDef_supportState hρ').isHermitian
      ((isHermitian_supportRelSurprisal hρ' σ').smul (IsSelfAdjoint.all τ)).exp,
    zero_mul, sub_zero, cuQGenFun_of_posSemidef hρ', cuQGenFun_of_posSemidef hη']

/-- Additivity of `cuQRenyiReal` under Kronecker (tensor) products for any `α : ℝ` and admissible
state pairs `(ρ, σ)` and `(η, Ω)`. -/
theorem cuQRenyiReal_kronecker (α : ℝ) {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) :
    cuQRenyiReal α (ρ ⊗ₖ η) (σ ⊗ₖ Ω) = cuQRenyiReal α ρ σ + cuQRenyiReal α η Ω := by
  rw [cuQRenyiReal_def, cuQRenyiReal_def, cuQRenyiReal_def, cuQCGF_def, cuQCGF_def, cuQCGF_def,
    cuQGenFun_kronecker h₁ h₂,
    Real.log_mul (cuQGenFun_pos_of_isDensityMatrix h₁.isDensityMatrix_left σ (α - 1)).ne'
      (cuQGenFun_pos_of_isDensityMatrix h₂.isDensityMatrix_left Ω (α - 1)).ne', mul_add]

/-- Additivity of `cuQRenyi` under Kronecker (tensor) products for any `α : ℝ` and admissible
state pairs `(ρ, σ)` and `(η, Ω)`. -/
theorem cuQRenyi_kronecker (α : ℝ) {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) :
    cuQRenyi α (ρ ⊗ₖ η) (σ ⊗ₖ Ω) = cuQRenyi α ρ σ + cuQRenyi α η Ω := by
  rw [cuQRenyi_of_isAdmissiblePair α (isAdmissiblePair_kronecker h₁ h₂),
    cuQRenyi_of_isAdmissiblePair α h₁, cuQRenyi_of_isAdmissiblePair α h₂, ← EReal.coe_add,
    cuQRenyiReal_kronecker α h₁ h₂]
end TensorAdditivity

/-! ### Section 7: Generalized Mean under Direct Sums -/

section DirectSumMean

/-- Exponential Kolmogorov–Nagumo generator `x ↦ Real.exp ((α - 1) * x)` of order `α`. -/
def kolmogorovNagumoGen (α x : ℝ) : ℝ := Real.exp ((α - 1) * x)
theorem kolmogorovNagumoGen_def (α x : ℝ) : kolmogorovNagumoGen α x = Real.exp ((α - 1) * x) := by
  rfl

/-- Inverse exponential Kolmogorov–Nagumo generator `y ↦ (α - 1)⁻¹ * Real.log y` of order `α`. -/
def kolmogorovNagumoInv (α y : ℝ) : ℝ := (α - 1)⁻¹ * Real.log y
theorem kolmogorovNagumoInv_def (α y : ℝ) : kolmogorovNagumoInv α y = (α - 1)⁻¹ * Real.log y := by
  rfl

/-- Right-inverse identity for the Kolmogorov–Nagumo generator when `α ≠ 1` and `0 < y`. -/
theorem kolmogorovNagumoGen_inv {α y : ℝ} (hα : α ≠ 1) (hy : 0 < y) :
    kolmogorovNagumoGen α (kolmogorovNagumoInv α y) = y := by
  rw [kolmogorovNagumoGen_def, kolmogorovNagumoInv_def, ← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr hα), one_mul, Real.exp_log hy]

/-- Left-inverse identity for the Kolmogorov–Nagumo generator when `α ≠ 1`. -/
theorem kolmogorovNagumoInv_gen {α x : ℝ} (hα : α ≠ 1) :
    kolmogorovNagumoInv α (kolmogorovNagumoGen α x) = x := by
  rw [kolmogorovNagumoInv_def, kolmogorovNagumoGen_def, Real.log_exp, ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr hα), one_mul]

variable {n₁ n₂ : Type*}

private lemma dotProduct_fromBlocks_diag_mulVec [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ ℂ) (D : Matrix n₂ n₂ ℂ) (x : n₁ ⊕ n₂ → ℂ) :
    star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
  rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from (Sum.elim_comp_inl_inr x).symm,
    fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  simp [dotProduct, Fintype.sum_sum_type]

private lemma posSemidef_fromBlocks_diag [Finite n₁] [Finite n₂]
    {A : Matrix n₁ n₁ ℂ} {D : Matrix n₂ n₂ ℂ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) : (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have := Fintype.ofFinite n₁; have := Fintype.ofFinite n₂
  exact PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks conjTranspose_zero hD.isHermitian) fun x ↦ by
      rw [dotProduct_fromBlocks_diag_mulVec]
      exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_diag [Finite n₁] [Finite n₂]
    {A : Matrix n₁ n₁ ℂ} {D : Matrix n₂ n₂ ℂ}
    (hA : A.PosDef) (hD : D.PosDef) : (Matrix.fromBlocks A 0 0 D).PosDef := by
  have := Fintype.ofFinite n₁; have := Fintype.ofFinite n₂
  exact PosDef.of_dotProduct_mulVec_pos
    (hA.isHermitian.fromBlocks conjTranspose_zero hD.isHermitian) fun x hx ↦ by
      rw [dotProduct_fromBlocks_diag_mulVec]
      by_cases hl : x ∘ Sum.inl = 0
      · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
          (hD.dotProduct_mulVec_pos fun hr ↦ hx <| funext fun i ↦ by
            cases i with | inl a => exact congrFun hl a | inr b => exact congrFun hr b)
      · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
          (hD.posSemidef.dotProduct_mulVec_nonneg _)

variable [Fintype n₁] [Fintype n₂]

private lemma trace_fromBlocks_diag (A : Matrix n₁ n₁ ℂ) (D : Matrix n₂ n₂ ℂ) :
    (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma ker_fromBlocks_diag_le {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    (h₂ : LinearMap.ker Ω.mulVecLin ≤ LinearMap.ker η.mulVecLin) :
    LinearMap.ker (Matrix.fromBlocks σ 0 0 Ω).mulVecLin ≤
      LinearMap.ker (Matrix.fromBlocks ρ 0 0 η).mulVecLin := fun x hx ↦ by
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) from (Sum.elim_comp_inl_inr x).symm,
    fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl,
    Sum.elim_comp_inr] at hx ⊢
  rw [show ρ *ᵥ (x ∘ Sum.inl) = 0 from h₁ (funext fun i ↦ congrFun hx (Sum.inl i)),
    show η *ᵥ (x ∘ Sum.inr) = 0 from h₂ (funext fun j ↦ congrFun hx (Sum.inr j)),
    Sum.elim_zero_zero]

/-- Equal-weight normalized block-diagonal direct sums of admissible state pairs remain
admissible. -/
theorem isAdmissiblePair_half_fromBlocks {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) :
    IsAdmissiblePair ((2 : ℝ)⁻¹ • Matrix.fromBlocks ρ 0 0 η)
      ((2 : ℝ)⁻¹ • Matrix.fromBlocks σ 0 0 Ω) := by
  have hhalf : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hdm : ∀ {A : Matrix n₁ n₁ ℂ} {D : Matrix n₂ n₂ ℂ}, A.IsDensityMatrix → D.IsDensityMatrix →
      ((2 : ℝ)⁻¹ • Matrix.fromBlocks A 0 0 D).IsDensityMatrix := fun hA hD ↦
    isDensityMatrix_iff.mpr ⟨(posSemidef_fromBlocks_diag hA.posSemidef hD.posSemidef).smul hhalf.le,
      by rw [trace_smul, trace_fromBlocks_diag, hA.trace, hD.trace, Complex.real_smul]; norm_num⟩
  refine isAdmissiblePair_iff.mpr ⟨hdm h₁.isDensityMatrix_left h₂.isDensityMatrix_left,
    hdm h₁.isDensityMatrix_right h₂.isDensityMatrix_right, fun x hx ↦ ?_⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, smul_mulVec] at hx ⊢
  have hx0 := (smul_eq_zero.mp hx).resolve_left hhalf.ne'
  rw [show Matrix.fromBlocks ρ 0 0 η *ᵥ x = 0 from ker_fromBlocks_diag_le h₁.ker_le h₂.ker_le hx0,
    smul_zero]

variable [DecidableEq n₁] [DecidableEq n₂]

private lemma cfc_fromBlocks_diag {A : Matrix n₁ n₁ ℂ} {D : Matrix n₂ n₂ ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks A 0 0 D) = Matrix.fromBlocks (cfc f A) 0 0 (cfc f D) := by
  set M := Matrix.fromBlocks A 0 0 D
  have hM : M.IsHermitian := hA.fromBlocks conjTranspose_zero hD
  let E₁ : Matrix (n₁ ⊕ n₂) n₁ ℂ :=
    of fun i j ↦ match i with | Sum.inl a => (1 : Matrix n₁ n₁ ℂ) a j | Sum.inr _ => 0
  let E₂ : Matrix (n₁ ⊕ n₂) n₂ ℂ :=
    of fun i j ↦ match i with | Sum.inl _ => 0 | Sum.inr b => (1 : Matrix n₂ n₂ ℂ) b j
  have hE₁ : M * E₁ = E₁ * A := by
    ext i j; cases i <;> simp [M, E₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hE₂ : M * E₂ = E₂ * D := by
    ext i j; cases i <;> simp [M, E₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hc₁ := hM.cfc_mul_eq_mul_cfc hA hE₁ f; have hc₂ := hM.cfc_mul_eq_mul_cfc hD hE₂ f
  ext i j; rcases j with j₁ | j₂ <;> rcases i with a | b
  · simpa [E₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
      congr_fun₂ hc₁ (Sum.inl a) j₁
  · simpa [E₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
      congr_fun₂ hc₁ (Sum.inr b) j₁
  · simpa [E₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
      congr_fun₂ hc₂ (Sum.inl a) j₂
  · simpa [E₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
      congr_fun₂ hc₂ (Sum.inr b) j₂

private lemma exp_fromBlocks_diag {A : Matrix n₁ n₁ ℂ} {D : Matrix n₂ n₂ ℂ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    exp (Matrix.fromBlocks A 0 0 D) = Matrix.fromBlocks (exp A) 0 0 (exp D) := by
  have hM : (Matrix.fromBlocks A 0 0 D).IsHermitian := hA.fromBlocks conjTranspose_zero hD
  rw [← hM.cfc_exp, cfc_fromBlocks_diag hA hD Real.exp, hA.cfc_exp, hD.cfc_exp]

private lemma kolmogorovNagumoGen_cuQRenyiReal {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : α ≠ 1) {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    kolmogorovNagumoGen α (cuQRenyiReal α ρ σ) = cuQGenFun ρ σ (α - 1) := by
  rw [cuQRenyiReal_def, cuQCGF_def, ← kolmogorovNagumoInv_def,
    kolmogorovNagumoGen_inv hα (cuQGenFun_pos_of_isDensityMatrix hρ σ (α - 1))]

/-- Additivity of the generating functional `cuQGenFun` under block-diagonal direct sums. -/
theorem cuQGenFun_fromBlocks {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (hρ : ρ.PosSemidef) (hη : η.PosSemidef) (hσ : σ.IsHermitian) (hΩ : Ω.IsHermitian) (τ : ℝ) :
    cuQGenFun (Matrix.fromBlocks ρ 0 0 η) (Matrix.fromBlocks σ 0 0 Ω) τ =
      cuQGenFun ρ σ τ + cuQGenFun η Ω τ := by
  set V := Matrix.fromBlocks (supportIsometry hρ) 0 0 (supportIsometry hη)
  set A := Matrix.fromBlocks (supportState hρ) 0 0 (supportState hη)
  have hV : Vᴴ * V = 1 := by
    simp [V, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_mul_supportIsometry]
  have hfac : Matrix.fromBlocks ρ 0 0 η = V * A * Vᴴ := by
    simp [V, A, fromBlocks_conjTranspose, fromBlocks_multiply, supportIsometry_conj_supportState]
  have hΔ : cfc Real.log A - Vᴴ * cfc Real.log (Matrix.fromBlocks σ 0 0 Ω) * V =
      Matrix.fromBlocks (supportRelSurprisal hρ σ) 0 0 (supportRelSurprisal hη Ω) := by
    rw [cfc_fromBlocks_diag (posDef_supportState hρ).isHermitian
        (posDef_supportState hη).isHermitian, cfc_fromBlocks_diag hσ hΩ]
    simp [V, fromBlocks_conjTranspose, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, supportRelSurprisal_def]
  rw [hfac, cuQGenFun_eq_of_support_factorization hV
      (posDef_fromBlocks_diag (posDef_supportState hρ) (posDef_supportState hη)), hΔ]
  simp only [fromBlocks_smul, smul_zero]
  rw [exp_fromBlocks_diag ((isHermitian_supportRelSurprisal hρ σ).smul (IsSelfAdjoint.all τ))
      ((isHermitian_supportRelSurprisal hη Ω).smul (IsSelfAdjoint.all τ))]
  simp [fromBlocks_multiply, trace_fromBlocks_diag, cuQGenFun_of_posSemidef hρ,
    cuQGenFun_of_posSemidef hη]

/-- Kolmogorov–Nagumo generalized-mean formula for `cuQRenyiReal` on unnormalized block-diagonal
direct sums: for `α ≠ 1` and admissible pairs `(ρ, σ)` and `(η, Ω)`,
`cuQRenyiReal α (ρ ⊕ η) (σ ⊕ Ω) = g⁻¹ (g (cuQRenyiReal α ρ σ) + g (cuQRenyiReal α η Ω))`. -/
theorem cuQRenyiReal_fromBlocks {α : ℝ} (hα : α ≠ 1)
    {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) :
    cuQRenyiReal α (Matrix.fromBlocks ρ 0 0 η) (Matrix.fromBlocks σ 0 0 Ω) =
      kolmogorovNagumoInv α (kolmogorovNagumoGen α (cuQRenyiReal α ρ σ) +
        kolmogorovNagumoGen α (cuQRenyiReal α η Ω)) := by
  rw [cuQRenyiReal_def, cuQCGF_def, kolmogorovNagumoInv_def,
    kolmogorovNagumoGen_cuQRenyiReal hα h₁.isDensityMatrix_left,
    kolmogorovNagumoGen_cuQRenyiReal hα h₂.isDensityMatrix_left,
    cuQGenFun_fromBlocks h₁.isDensityMatrix_left.posSemidef h₂.isDensityMatrix_left.posSemidef
      h₁.isDensityMatrix_right.isHermitian h₂.isDensityMatrix_right.isHermitian]

/-- Kolmogorov–Nagumo quasi-arithmetic mean formula for `cuQRenyiReal` on equal-weight normalized
block-diagonal direct sums of admissible pairs `(ρ, σ)` and `(η, Ω)` for `α ≠ 1`. -/
theorem cuQRenyiReal_half_fromBlocks {α : ℝ} (hα : α ≠ 1)
    {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) :
    cuQRenyiReal α ((2 : ℝ)⁻¹ • Matrix.fromBlocks ρ 0 0 η)
      ((2 : ℝ)⁻¹ • Matrix.fromBlocks σ 0 0 Ω) =
      kolmogorovNagumoInv α ((2 : ℝ)⁻¹ * kolmogorovNagumoGen α (cuQRenyiReal α ρ σ) +
        (2 : ℝ)⁻¹ * kolmogorovNagumoGen α (cuQRenyiReal α η Ω)) := by
  rw [cuQRenyiReal_def, cuQCGF_def, kolmogorovNagumoInv_def,
    kolmogorovNagumoGen_cuQRenyiReal hα h₁.isDensityMatrix_left,
    kolmogorovNagumoGen_cuQRenyiReal hα h₂.isDensityMatrix_left,
    cuQGenFun_smul_same (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      (posSemidef_fromBlocks_diag h₁.isDensityMatrix_left.posSemidef
        h₂.isDensityMatrix_left.posSemidef)
      (posSemidef_fromBlocks_diag h₁.isDensityMatrix_right.posSemidef
        h₂.isDensityMatrix_right.posSemidef) (ker_fromBlocks_diag_le h₁.ker_le h₂.ker_le),
    cuQGenFun_fromBlocks h₁.isDensityMatrix_left.posSemidef h₂.isDensityMatrix_left.posSemidef
      h₁.isDensityMatrix_right.isHermitian h₂.isDensityMatrix_right.isHermitian, mul_add]

/-- Kolmogorov–Nagumo quasi-arithmetic mean formula for `cuQRenyi` on equal-weight normalized
block-diagonal direct sums of admissible pairs `(ρ, σ)` and `(η, Ω)` for `α ≠ 1`. -/
theorem cuQRenyi_half_fromBlocks {α : ℝ} (hα : α ≠ 1)
    {ρ σ : Matrix n₁ n₁ ℂ} {η Ω : Matrix n₂ n₂ ℂ}
    (h₁ : IsAdmissiblePair ρ σ) (h₂ : IsAdmissiblePair η Ω) :
    cuQRenyi α ((2 : ℝ)⁻¹ • Matrix.fromBlocks ρ 0 0 η)
      ((2 : ℝ)⁻¹ • Matrix.fromBlocks σ 0 0 Ω) =
      (kolmogorovNagumoInv α ((2 : ℝ)⁻¹ * kolmogorovNagumoGen α (cuQRenyiReal α ρ σ) +
        (2 : ℝ)⁻¹ * kolmogorovNagumoGen α (cuQRenyiReal α η Ω)) : EReal) := by
  rw [cuQRenyi_of_isAdmissiblePair α (isAdmissiblePair_half_fromBlocks h₁ h₂),
    cuQRenyiReal_half_fromBlocks hα h₁ h₂]
end DirectSumMean

/-! ### Section 8: Umegaki Limit, Commuting Case, Positivity & Monotonicity -/

section LimitAndInequalities
variable {n : Type*} [Fintype n]

private lemma mulVec_eq_zero_of_dotProduct_mulVec_eq_zero {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {v : n → ℂ} (hv : star v ⬝ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  classical
  set S : Matrix n n ℂ := CFC.sqrt A
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSh : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSv0 : star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, hSh.eq, mulVec_mulVec, hS, hv]
  have hSv : S *ᵥ v = 0 := funext fun i ↦ by
    have hsum : ∑ j : n, ‖(S *ᵥ v) j‖ ^ 2 = 0 := by
      simpa only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.re_sum,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hSv0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
  rw [← hS, ← mulVec_mulVec, hSv, mulVec_zero]

variable [DecidableEq n]

/-- Punctured limit as `α → 1`: for any admissible pair `(ρ, σ)`,
`cuQRenyiReal α ρ σ → (ρ.relativeEntropy σ).toReal` along `𝓝[≠] 1`. -/
theorem tendsto_cuQRenyiReal_one {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    Tendsto (fun α : ℝ ↦ cuQRenyiReal α ρ σ) (𝓝[≠] 1) (𝓝 (ρ.relativeEntropy σ).toReal) := by
  have hρ := h.isDensityMatrix_left
  have hderiv : HasDerivAt (cuQCGF ρ σ) (ρ.relativeEntropy σ).toReal 0 := by
    have hd := hasDerivAt_cuQCGF hρ σ 0
    rwa [zero_smul, exp_zero, Matrix.mul_one, cuQGenFun_zero_of_isDensityMatrix hρ, div_one,
      ← toReal_relativeEntropy_eq_re_trace_supportState h] at hd
  have hslope : Tendsto (fun τ : ℝ ↦ τ⁻¹ * cuQCGF ρ σ τ) (𝓝[≠] 0)
      (𝓝 (ρ.relativeEntropy σ).toReal) := by
    simpa only [zero_add, cuQCGF_zero hρ σ, sub_zero, smul_eq_mul] using hderiv.tendsto_slope_zero
  simpa only [Function.comp_def, cuQRenyiReal_def] using hslope.comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun α : ℝ ↦ α - 1)
      (by simpa using ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun α (hα : α ≠ 1) ↦ sub_ne_zero.mpr hα)

/-- Right-hand limit as `α → 1⁺`: for any admissible pair `(ρ, σ)`,
`cuQRenyiReal α ρ σ → (ρ.relativeEntropy σ).toReal` along `𝓝[>] 1`. -/
theorem tendsto_cuQRenyiReal_one_right {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    Tendsto (fun α : ℝ ↦ cuQRenyiReal α ρ σ) (𝓝[>] 1) (𝓝 (ρ.relativeEntropy σ).toReal) :=
  (tendsto_cuQRenyiReal_one h).mono_left (nhdsWithin_mono 1 fun _ hx ↦ ne_of_gt hx)

/-- Commuting reduction for `cuQRenyiReal`: for `1 < α` and commuting admissible density matrices
`ρ, σ`, `cuQRenyiReal α ρ σ = (α - 1)⁻¹ * Real.log ((ρ ^ α * σ ^ (1 - α)).trace.re)`. -/
theorem cuQRenyiReal_of_commute {α : ℝ} (hα : 1 < α) {ρ σ : Matrix n n ℂ}
    (h : IsAdmissiblePair ρ σ) (hcomm : ρ * σ = σ * ρ) :
    cuQRenyiReal α ρ σ = (α - 1)⁻¹ * Real.log ((ρ ^ α * σ ^ (1 - α)).trace.re) := by
  have hρ := h.isDensityMatrix_left.posSemidef; have hσ := h.isDensityMatrix_right.posSemidef
  set V := supportIsometry hρ; set ρhat := supportState hρ; set σhat := Vᴴ * σ * V
  have hV : Vᴴ * V = 1 := conjTranspose_mul_supportIsometry hρ
  have hρhat : ρhat.PosDef := posDef_supportState hρ
  have hP_comm : (V * Vᴴ) * σ = σ * (V * Vᴴ) := by
    rw [proj_eq_cfc_indicator_of_posDef hV hρhat, supportIsometry_conj_supportState hρ]
    exact hρ.isHermitian.cfc_mul_eq_mul_cfc hρ.isHermitian hcomm _
  have hρV : ρ * V = V * ρhat := mul_supportIsometry hρ
  have hσV : σ * V = V * σhat := by
    calc σ * V = (σ * (V * Vᴴ)) * V := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ, hV, Matrix.mul_one]
      _ = V * σhat := by rw [← hP_comm]; simp only [σhat, Matrix.mul_assoc]
  have hσhat : σhat.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (hσ.conjTranspose_mul_mul_same V).isHermitian fun x hx ↦
      ?_
    rw [show star x ⬝ᵥ (σhat *ᵥ x) = star (V *ᵥ x) ⬝ᵥ (σ *ᵥ (V *ᵥ x)) by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]]
    refine lt_of_le_of_ne (hσ.dotProduct_mulVec_nonneg (V *ᵥ x)) fun heq ↦ hx ?_
    have hρVx := h.ker_le (mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hσ heq.symm)
    rw [LinearMap.mem_ker, mulVecLin_apply] at hρVx
    exact hρhat.mulVec_injective (by
      rw [show ρhat *ᵥ x = Vᴴ *ᵥ (ρ *ᵥ (V *ᵥ x)) by
          dsimp only [ρhat, V]; rw [supportState_def, ← mulVec_mulVec, ← mulVec_mulVec],
        hρVx, mulVec_zero, mulVec_zero])
  have hcomm_hat : ρhat * σhat = σhat * ρhat := by
    have h1 : V * (ρhat * σhat) = V * (σhat * ρhat) := by
      calc V * (ρhat * σhat) = ρ * (V * σhat) := by rw [← Matrix.mul_assoc, ← hρV, Matrix.mul_assoc]
        _ = (σ * ρ) * V := by rw [← hσV, ← Matrix.mul_assoc, hcomm]
        _ = V * (σhat * ρhat) := by
            rw [Matrix.mul_assoc, hρV, ← Matrix.mul_assoc, hσV, Matrix.mul_assoc]
    rw [← Matrix.one_mul (ρhat * σhat), ← hV, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hV,
      Matrix.one_mul]
  have hσ_cfc (f : ℝ → ℝ) : cfc f σ * V = V * cfc f σhat :=
    hσ.isHermitian.cfc_mul_eq_mul_cfc hσhat.isHermitian hσV f
  have hΔ : supportRelSurprisal hρ σ = cfc Real.log ρhat - cfc Real.log σhat := by
    rw [supportRelSurprisal_def, Matrix.mul_assoc Vᴴ, hσ_cfc Real.log, ← Matrix.mul_assoc Vᴴ V,
      hV, Matrix.one_mul]
  have hcomm_log : Commute ((α - 1) • cfc Real.log ρhat) ((1 - α) • cfc Real.log σhat) := by
    have h1 := hρhat.isHermitian.cfc_mul_eq_mul_cfc hρhat.isHermitian hcomm_hat Real.log
    have h2 : Commute (cfc Real.log ρhat) (cfc Real.log σhat) :=
      (hσhat.isHermitian.cfc_mul_eq_mul_cfc hσhat.isHermitian h1.symm Real.log).symm
    exact (h2.smul_left (α - 1)).smul_right (1 - α)
  have hexp : exp ((α - 1) • supportRelSurprisal hρ σ) = ρhat ^ (α - 1) * σhat ^ (1 - α) := by
    rw [hΔ, smul_sub, sub_eq_add_neg, ← neg_smul, show -(α - 1) = 1 - α by ring,
      Matrix.exp_add_of_commute _ _ hcomm_log, ← hρhat.rpow_eq_exp_smul_cfc_log,
      ← hσhat.rpow_eq_exp_smul_cfc_log]
  have hmul : ρhat * exp ((α - 1) • supportRelSurprisal hρ σ) = ρhat ^ α * σhat ^ (1 - α) := by
    rw [hexp, ← Matrix.mul_assoc]; congr 1
    have h1 := CFC.rpow_add (x := (1 : ℝ)) (y := α - 1) hρhat.isUnit
    rw [CFC.rpow_one ρhat hρhat.posSemidef.nonneg, add_sub_cancel] at h1; exact h1.symm
  have hρ_rpow : ρ ^ α = V * ρhat ^ α * Vᴴ := by
    rw [CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hρhat.posSemidef.nonneg]
    conv_lhs => rw [← supportIsometry_conj_supportState hρ]
    exact cfc_conj_of_conjTranspose_mul_self hV (Real.zero_rpow (x := α) (by linarith)) ρhat
  have hσ_rpow : σ ^ (1 - α) * V = V * σhat ^ (1 - α) := by
    rw [CFC.rpow_eq_cfc_real hσ.nonneg, CFC.rpow_eq_cfc_real hσhat.posSemidef.nonneg]
    exact hσ_cfc (fun x : ℝ ↦ x ^ (1 - α))
  have htr : (ρ ^ α * σ ^ (1 - α)).trace = (ρhat ^ α * σhat ^ (1 - α)).trace := by
    rw [hρ_rpow, show V * ρhat ^ α * Vᴴ * σ ^ (1 - α) = V * (ρhat ^ α * Vᴴ * σ ^ (1 - α)) by
        simp only [Matrix.mul_assoc],
      trace_mul_comm, show ρhat ^ α * Vᴴ * σ ^ (1 - α) * V = ρhat ^ α * (Vᴴ * (σ ^ (1 - α) * V)) by
        simp only [Matrix.mul_assoc],
      hσ_rpow, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  rw [cuQRenyiReal_def, cuQCGF_def, cuQGenFun_of_posSemidef hρ, hmul, ← htr]

/-- Commuting reduction for `cuQRenyi`: for `1 < α` and commuting admissible density matrices
`ρ, σ`, `cuQRenyi α ρ σ = petzRenyiDiv α ρ σ`. -/
theorem cuQRenyi_eq_petzRenyiDiv_of_commute {α : ℝ} (hα : 1 < α) {ρ σ : Matrix n n ℂ}
    (h : IsAdmissiblePair ρ σ) (hcomm : ρ * σ = σ * ρ) :
    cuQRenyi α ρ σ = petzRenyiDiv α ρ σ := by
  rw [cuQRenyi_of_isAdmissiblePair α h, petzRenyiDiv_of_isAdmissiblePair α h,
    cuQRenyiReal_of_commute hα h hcomm]

private lemma exp_mul_toReal_relativeEntropy_le_cuQGenFun {α : ℝ} {ρ σ : Matrix n n ℂ}
    (h : IsAdmissiblePair ρ σ) :
    Real.exp ((α - 1) * (ρ.relativeEntropy σ).toReal) ≤ cuQGenFun ρ σ (α - 1) := by
  have hρ := h.isDensityMatrix_left
  have hpb := (isDensityMatrix_iff.mpr ⟨(posDef_supportState hρ.posSemidef).posSemidef,
      (trace_supportState hρ.posSemidef).trans hρ.trace⟩).exp_re_trace_mul_le_re_trace_exp
    ((isHermitian_supportRelSurprisal hρ.posSemidef σ).smul (IsSelfAdjoint.all (α - 1)))
  simp only [RCLike.re_to_complex, Matrix.mul_smul, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul] at hpb
  rwa [← toReal_relativeEntropy_eq_re_trace_supportState h,
    ← cuQGenFun_of_posSemidef hρ.posSemidef] at hpb

private lemma toReal_relativeEntropy_nonneg {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    0 ≤ (ρ.relativeEntropy σ).toReal := by
  have hnn := h.isDensityMatrix_left.relativeEntropy_nonneg h.isDensityMatrix_right
  rw [relativeEntropy_of_ker_le h.ker_le] at hnn ⊢; simpa using hnn

/-- Nonnegativity of `cuQRenyiReal` for `1 < α`: for every admissible pair `(ρ, σ)`,
`0 ≤ cuQRenyiReal α ρ σ`, proved via the Peierls–Bogoliubov and Klein inequalities. -/
theorem cuQRenyiReal_nonneg {α : ℝ} (hα : 1 < α) {ρ σ : Matrix n n ℂ}
    (h : IsAdmissiblePair ρ σ) : 0 ≤ cuQRenyiReal α ρ σ := by
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  rw [cuQRenyiReal_def, cuQCGF_def]
  exact mul_nonneg (inv_pos.mpr hα_pos).le (Real.log_nonneg <|
    (Real.one_le_exp (mul_nonneg hα_pos.le (toReal_relativeEntropy_nonneg h))).trans
      (exp_mul_toReal_relativeEntropy_le_cuQGenFun h))

/-- Nonnegativity of `cuQRenyi` for `1 < α`: `0 ≤ cuQRenyi α ρ σ` for all matrices `ρ, σ`. -/
theorem cuQRenyi_nonneg {α : ℝ} (hα : 1 < α) (ρ σ : Matrix n n ℂ) : 0 ≤ cuQRenyi α ρ σ := by
  by_cases h : IsAdmissiblePair ρ σ
  · rw [cuQRenyi_of_isAdmissiblePair α h]; exact EReal.coe_nonneg.mpr (cuQRenyiReal_nonneg hα h)
  · rw [cuQRenyi_of_not_isAdmissiblePair α h]; exact le_top

/-- Sharp vanishing characterization for `1 < α`: for an admissible pair `(ρ, σ)`,
`cuQRenyiReal α ρ σ = 0 ↔ ρ = σ`. -/
theorem cuQRenyiReal_eq_zero_iff {α : ℝ} (hα : 1 < α) {ρ σ : Matrix n n ℂ}
    (h : IsAdmissiblePair ρ σ) : cuQRenyiReal α ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ cuQRenyiReal_self α h.isDensityMatrix_left⟩
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα
  rw [cuQRenyiReal_def, cuQCGF_def] at h0
  have hgen1 : cuQGenFun ρ σ (α - 1) = 1 := by
    rw [← Real.exp_log (cuQGenFun_pos_of_isDensityMatrix h.isDensityMatrix_left σ (α - 1)),
      (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hα_pos.ne'), Real.exp_zero]
  have hexp1 : Real.exp ((α - 1) * (ρ.relativeEntropy σ).toReal) = 1 :=
    le_antisymm ((exp_mul_toReal_relativeEntropy_le_cuQGenFun h).trans_eq hgen1)
      (Real.one_le_exp (mul_nonneg hα_pos.le (toReal_relativeEntropy_nonneg h)))
  have hrel0 : (ρ.relativeEntropy σ).toReal = 0 :=
    (mul_eq_zero.mp (Real.exp_injective (hexp1.trans Real.exp_zero.symm))).resolve_left hα_pos.ne'
  exact (h.isDensityMatrix_left.relativeEntropy_eq_zero_iff h.isDensityMatrix_right).mp (by
    rw [relativeEntropy_of_ker_le h.ker_le] at hrel0 ⊢
    rw [EReal.toReal_coe] at hrel0; rw [hrel0, EReal.coe_zero])

/-- Sharp vanishing characterization (`EReal`-valued form): for `1 < α` and a density matrix `ρ`,
`cuQRenyi α ρ σ = 0 ↔ ρ = σ`. -/
theorem cuQRenyi_eq_zero_iff {α : ℝ} (hα : 1 < α) {ρ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) : cuQRenyi α ρ σ = 0 ↔ ρ = σ := by
  by_cases h : IsAdmissiblePair ρ σ
  · rw [cuQRenyi_of_isAdmissiblePair α h, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    exact cuQRenyiReal_eq_zero_iff hα h
  · rw [cuQRenyi_of_not_isAdmissiblePair α h]
    exact ⟨fun htop ↦ absurd htop EReal.top_ne_zero,
      fun heq ↦ absurd (heq ▸ IsAdmissiblePair.refl hρ) h⟩

/-- Monotonicity of `cuQRenyiReal` in the order parameter: for `1 < γ ≤ α` and any admissible pair
`(ρ, σ)`, `cuQRenyiReal γ ρ σ ≤ cuQRenyiReal α ρ σ`. -/
theorem cuQRenyiReal_mono_alpha {γ α : ℝ} (hγ : 1 < γ) (hγα : γ ≤ α)
    {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    cuQRenyiReal γ ρ σ ≤ cuQRenyiReal α ρ σ := by
  have hρ := h.isDensityMatrix_left
  have hγ_pos : 0 < γ - 1 := sub_pos.mpr hγ
  have hα_pos : 0 < α - 1 := sub_pos.mpr (hγ.trans_le hγα)
  set m : ℝ := (α - 1) / (γ - 1)
  have hm : 1 ≤ m := (one_le_div hγ_pos).mpr (sub_le_sub_right hγα 1)
  set hΔ := isHermitian_supportRelSurprisal hρ.posSemidef σ
  set w : SupportIdx hρ.posSemidef → ℝ := fun j ↦
    (⟪hΔ.eigenvectorBasis j,
      (supportState hρ.posSemidef).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re
  set R : SupportIdx hρ.posSemidef → ℝ := fun j ↦ Real.exp ((γ - 1) * hΔ.eigenvalues j)
  have hjensen := (convexOn_rpow hm).map_sum_le
    (fun j _ ↦ (re_inner_supportState_eigenvector_pos hρ.posSemidef σ j).le)
    (by simpa only [w, hΔ, hρ.trace, Complex.one_re] using
      sum_re_inner_supportState_eigenvector hρ.posSemidef σ)
    (fun j _ ↦ show R j ∈ Set.Ici (0 : ℝ) from (Real.exp_pos _).le)
  have hsum_α : ∑ j ∈ Finset.univ, w j * R j ^ m = cuQGenFun ρ σ (α - 1) := by
    rw [cuQGenFun_eq_sum_exp hρ.posSemidef σ (α - 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1
    dsimp only [m]; field_simp [hγ_pos.ne']
  simp only [smul_eq_mul] at hjensen
  rw [show ∑ j ∈ Finset.univ, w j * R j = cuQGenFun ρ σ (γ - 1) by
        simpa only [w, R, hΔ] using (cuQGenFun_eq_sum_exp hρ.posSemidef σ (γ - 1)).symm,
      hsum_α] at hjensen
  have hgenγ_pos := cuQGenFun_pos_of_isDensityMatrix hρ σ (γ - 1)
  have hlog_le : m * Real.log (cuQGenFun ρ σ (γ - 1)) ≤ Real.log (cuQGenFun ρ σ (α - 1)) := by
    rw [← Real.log_rpow hgenγ_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hgenγ_pos m) hjensen
  rw [cuQRenyiReal_def, cuQRenyiReal_def, cuQCGF_def, cuQCGF_def]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_le (inv_pos.mpr hα_pos).le)
  apply le_of_eq; dsimp only [m]; field_simp [hα_pos.ne', hγ_pos.ne']

/-- Monotonicity of `cuQRenyi` in the order parameter: for `1 < γ ≤ α` and all matrices `ρ, σ`,
`cuQRenyi γ ρ σ ≤ cuQRenyi α ρ σ`. -/
theorem cuQRenyi_mono_alpha {γ α : ℝ} (hγ : 1 < γ) (hγα : γ ≤ α) (ρ σ : Matrix n n ℂ) :
    cuQRenyi γ ρ σ ≤ cuQRenyi α ρ σ := by
  by_cases h : IsAdmissiblePair ρ σ
  · rw [cuQRenyi_of_isAdmissiblePair γ h, cuQRenyi_of_isAdmissiblePair α h, EReal.coe_le_coe_iff]
    exact cuQRenyiReal_mono_alpha hγ hγα h
  · rw [cuQRenyi_of_not_isAdmissiblePair γ h, cuQRenyi_of_not_isAdmissiblePair α h]
end LimitAndInequalities

end Papers.arxiv_2606_31205
