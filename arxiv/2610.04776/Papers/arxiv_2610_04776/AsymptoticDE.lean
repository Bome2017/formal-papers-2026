module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_04776.AsymptoticConcentration
public import Papers.arxiv_2610_04776.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Papers.arxiv_2610_04776.HadamardQuarticDE
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Single-Snapshot Concentration Bounds for MRC Cell-Free MIMO

This module proves the single-snapshot `L⁴` and `L²` concentration inequalities needed for
Section 3 of Li, Adve, Bahceci, and Ahmed (`arXiv:2610.04776v1`) under maximum ratio combining
(MRC); asymptotic almost-sure and expected-rate convergence (`tendsto_ae_siqnr_sub_siqnrDE`,
`tendsto_integral_achievableRate_sub_rateDE`, etc.) reside in `AsymptoticDEConvergence.lean`:

* Single-snapshot `L⁴`/`L²` concentration bounds for all eight stochastic components `sgnlStoch`,
  `nsStoch`, `impfStoch`, `intfStoch`, and `qn1Stoch`–`qn4Stoch` relative to their deterministic
  equivalents `sgnlDE`–`qn4DE` (Eqs. (456)–(505)).
* Combined numerator and denominator `L²` variance bounds `mrc_num_den_l2_bounds` and uniform
  deterministic upper bound on `sgnlDE`.

## Main declarations

* `Papers.arxiv_2610_04776.sgnl_linear_fluctuation_moments`,
  `Papers.arxiv_2610_04776.sgnl_fluctuation_l2`: desired-signal linear and quadratic bounds.
* `Papers.arxiv_2610_04776.ns_fluctuation_bounds`,
  `Papers.arxiv_2610_04776.impf_fluctuation_bounds`,
  `Papers.arxiv_2610_04776.intf_fluctuation_bounds`: thermal, channel-error, and interference
  fluctuation bounds.
* `Papers.arxiv_2610_04776.qn1_fluctuation_bounds`,
  `Papers.arxiv_2610_04776.qn2_fluctuation_bounds`,
  `Papers.arxiv_2610_04776.qn3_fluctuation_bounds`,
  `Papers.arxiv_2610_04776.qn4_fluctuation_bounds`: quantization-noise fluctuation bounds.
* `Papers.arxiv_2610_04776.mrc_num_den_l2_bounds`: combined numerator/denominator `L²` bounds.

## Source correspondence

* `GC2026_FINAL_Oct2.tex`:
  - Section 3 (Eqs. `\label{eqn:de_siqnr}`–`\label{eq:QN4u}`, L452–506): single-snapshot
    fluctuations of the eight MRC SIQNR numerator and denominator terms.

## Formalization Notes

* Eq. (457) omits `p_u` in `sgnlDE`; `sgnl_linear_fluctuation_moments` and `sgnl_fluctuation_l2`
  use the repaired `sgnlDE` with `p_u`.
* Eq. (503) omits `∑_{r ∈ C_u}` in `qn4DE`; `qn4_fluctuation_bounds` uses the repaired `qn4DE`
  summing over `r ∈ C`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_04776

section Helpers

private lemma card_fin_prod_coe {R : Type*} (M : ℕ) (C : Finset R) :
    Fintype.card (Fin M × ↥C) = M * C.card := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

private lemma norm_diagonal_real_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ i, |d i| ≤ K) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm
      (Matrix.diagonal (fun i ↦ (d i : ℂ))) ≤ K := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : Finset.univ.sup (fun i ↦ ‖(d i : ℂ)‖₊) ≤ ⟨K, hK⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    change ‖(d i : ℂ)‖ ≤ K
    rw [Complex.norm_real]
    exact hd i
  exact NNReal.coe_le_coe.mpr hsup

private lemma trace_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) : B.trace.im = 0 := by
  rw [Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := congrArg Complex.im (hB.apply i i)
  simp only [Matrix.diag_apply, Complex.star_def, Complex.conj_im] at h ⊢
  linarith

private lemma trace_re_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {B : Matrix ι ι ℂ}
    (hB : B.PosSemidef) : 0 ≤ B.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp (hB.diag_nonneg (i := i))).1

private lemma trace_vecMulVec_mul {ι : Type*} [Fintype ι] (v : ι → ℂ) (B : Matrix ι ι ℂ) :
    (Matrix.vecMulVec v (star v) * B).trace = star v ⬝ᵥ (B *ᵥ v) := by
  rw [Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma star_dotProduct_diagonal_hadamard_vecMulVec_symm {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → ℂ) (v w : ι → ℂ) :
    star v ⬝ᵥ ((Matrix.diagonal d ⊙ Matrix.vecMulVec w (star w)) *ᵥ v) =
      star w ⬝ᵥ ((Matrix.diagonal d ⊙ Matrix.vecMulVec v (star v)) *ᵥ w) := by
  rw [diagonal_hadamard, diagonal_hadamard]
  simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.vecMulVec_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma trace_mul_diagonal_hadamard_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (d v : ι → ℂ) :
    (B * (Matrix.diagonal d ⊙ Matrix.vecMulVec v (star v))).trace =
      star v ⬝ᵥ ((Matrix.diagonal d ⊙ B) *ᵥ v) := by
  rw [diagonal_hadamard, diagonal_hadamard, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma clusterBlockDiag_diagonal_hadamard {R : Type*} [DecidableEq R] {M : ℕ}
    (C : Finset R) (κ : R → ℝ) (A : R → Matrix (Fin M) (Fin M) ℂ) :
    Matrix.diagonal (fun x : Fin M × ↥C ↦ (κ x.2.1 : ℂ)) ⊙ clusterBlockDiag C A =
      clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ A r) := by
  rw [← clusterBlockDiag_diagonalGainMatrix M C κ, clusterBlockDiag_hadamard]

private lemma memLp_re_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} {p : ℝ≥0∞} (hf : MemLp f p P) :
    MemLp (fun ω ↦ (f ω).re) p P :=
  Complex.reCLM.comp_memLp' hf

private lemma integrable_sq_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private lemma integrable_pow_four_of_memLp_four {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 4) P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h2 : MemLp (fun ω ↦ ‖f ω‖ ^ 2) 2 P := by simpa only [sq] using hf.norm.fun_mul hf.norm
  exact (integrable_sq_of_memLp_two h2).congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; ring)

private lemma integral_re_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω).re ^ 2 ∂P ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  have h1 : Integrable (fun ω ↦ (f ω).re ^ 2) P :=
    (integrable_sq_of_memLp_two (memLp_re_of_memLp hf)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have h2 := integrable_sq_of_memLp_two hf
  refine integral_mono h1 h2 fun ω ↦ ?_
  rw [← sq_abs ((f ω).re)]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f ω)) 2

private lemma integral_re_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 4 P) :
    ∫ ω, (f ω).re ^ 4 ∂P ≤ ∫ ω, ‖f ω‖ ^ 4 ∂P := by
  have hpow4 : ∀ x : ℝ, ‖x‖ ^ 4 = x ^ 4 := fun x ↦ by
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have h1 : Integrable (fun ω ↦ (f ω).re ^ 4) P :=
    (integrable_pow_four_of_memLp_four (memLp_re_of_memLp hf)).congr
      (.of_forall fun ω ↦ by dsimp only; rw [hpow4])
  have h2 := integrable_pow_four_of_memLp_four hf
  refine integral_mono h1 h2 fun ω ↦ ?_
  rw [← hpow4 ((f ω).re), Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f ω)) 4

private lemma integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {Bf Bg : ℝ}
    (hfB : ∫ ω, f ω ^ 2 ∂P ≤ Bf) (hgB : ∫ ω, g ω ^ 2 ∂P ≤ Bg) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P ≤ 2 * (Bf + Bg) := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P :=
    (integrable_sq_of_memLp_two hf).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    (integrable_sq_of_memLp_two hg).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hfg2 : Integrable (fun ω ↦ (f ω + g ω) ^ 2) P :=
    (integrable_sq_of_memLp_two (hf.add hg)).congr (.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, sq_abs])
  have hpt : ∀ ω, (f ω + g ω) ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2) := fun ω ↦ by
    nlinarith [sq_nonneg (f ω - g ω)]
  refine (integral_mono hfg2 ((hf2.add hg2).const_mul 2) hpt).trans ?_
  rw [integral_const_mul]
  dsimp only [Pi.add_apply]
  rw [integral_add hf2 hg2]
  linarith

private lemma integral_add_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) {Bf Bg : ℝ}
    (hfB : ∫ ω, f ω ^ 4 ∂P ≤ Bf) (hgB : ∫ ω, g ω ^ 4 ∂P ≤ Bg) :
    ∫ ω, (f ω + g ω) ^ 4 ∂P ≤ 8 * (Bf + Bg) := by
  have hpow4 : ∀ x : ℝ, ‖x‖ ^ 4 = x ^ 4 := fun x ↦ by
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hf4 : Integrable (fun ω ↦ f ω ^ 4) P :=
    (integrable_pow_four_of_memLp_four hf).congr (.of_forall fun ω ↦ by dsimp only; rw [hpow4])
  have hg4 : Integrable (fun ω ↦ g ω ^ 4) P :=
    (integrable_pow_four_of_memLp_four hg).congr (.of_forall fun ω ↦ by dsimp only; rw [hpow4])
  have hfg4 : Integrable (fun ω ↦ (f ω + g ω) ^ 4) P :=
    (integrable_pow_four_of_memLp_four (hf.add hg)).congr (.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [hpow4])
  have hpt : ∀ ω, (f ω + g ω) ^ 4 ≤ 8 * (f ω ^ 4 + g ω ^ 4) := fun ω ↦ by
    have h1 : (f ω + g ω) ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2) := by nlinarith [sq_nonneg (f ω - g ω)]
    have h2 : (f ω ^ 2 + g ω ^ 2) ^ 2 ≤ 2 * (f ω ^ 4 + g ω ^ 4) := by
      nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]
    calc (f ω + g ω) ^ 4 = ((f ω + g ω) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (f ω ^ 2 + g ω ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (f ω ^ 2 + g ω ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (f ω ^ 4 + g ω ^ 4)) := by linarith
      _ = 8 * (f ω ^ 4 + g ω ^ 4) := by ring
  refine (integral_mono hfg4 ((hf4.add hg4).const_mul 8) hpt).trans ?_
  rw [integral_const_mul]
  dsimp only [Pi.add_apply]
  rw [integral_add hf4 hg4]
  linarith

private lemma integral_sum7_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f0 f1 f2 f3 f4 f5 f6 : Ω → ℝ} {B0 B1 B2 B3 B4 B5 B6 : ℝ}
    (h0 : MemLp f0 2 P) (h1 : MemLp f1 2 P) (h2 : MemLp f2 2 P) (h3 : MemLp f3 2 P)
    (h4 : MemLp f4 2 P) (h5 : MemLp f5 2 P) (h6 : MemLp f6 2 P)
    (hb0 : ∫ ω, f0 ω ^ 2 ∂P ≤ B0) (hb1 : ∫ ω, f1 ω ^ 2 ∂P ≤ B1)
    (hb2 : ∫ ω, f2 ω ^ 2 ∂P ≤ B2) (hb3 : ∫ ω, f3 ω ^ 2 ∂P ≤ B3)
    (hb4 : ∫ ω, f4 ω ^ 2 ∂P ≤ B4) (hb5 : ∫ ω, f5 ω ^ 2 ∂P ≤ B5)
    (hb6 : ∫ ω, f6 ω ^ 2 ∂P ≤ B6) :
    MemLp (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) 2 P ∧
      ∫ ω, (f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) ^ 2 ∂P ≤
        7 * (B0 + B1 + B2 + B3 + B4 + B5 + B6) := by
  have hmem : MemLp (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) 2 P :=
    (((((h0.add h1).add h2).add h3).add h4).add h5).add h6
  refine ⟨hmem, ?_⟩
  have hint : ∀ {g : Ω → ℝ}, MemLp g 2 P → Integrable (fun ω ↦ g ω ^ 2) P := fun hg ↦
    (integrable_sq_of_memLp_two hg).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hi0 := hint h0
  have hi1 := hint h1
  have hi2 := hint h2
  have hi3 := hint h3
  have hi4 := hint h4
  have hi5 := hint h5
  have hi6 := hint h6
  have hisum := hint hmem
  have hpt : ∀ ω, (f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) ^ 2 ≤
      7 * (f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2 + f3 ω ^ 2 + f4 ω ^ 2 + f5 ω ^ 2 + f6 ω ^ 2) := by
    intro ω
    have hid : 7 * (f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2 + f3 ω ^ 2 + f4 ω ^ 2 + f5 ω ^ 2 + f6 ω ^ 2) -
        (f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω + f6 ω) ^ 2 =
        (f0 ω - f1 ω) ^ 2 + (f0 ω - f2 ω) ^ 2 + (f0 ω - f3 ω) ^ 2 + (f0 ω - f4 ω) ^ 2 +
        (f0 ω - f5 ω) ^ 2 + (f0 ω - f6 ω) ^ 2 + (f1 ω - f2 ω) ^ 2 + (f1 ω - f3 ω) ^ 2 +
        (f1 ω - f4 ω) ^ 2 + (f1 ω - f5 ω) ^ 2 + (f1 ω - f6 ω) ^ 2 + (f2 ω - f3 ω) ^ 2 +
        (f2 ω - f4 ω) ^ 2 + (f2 ω - f5 ω) ^ 2 + (f2 ω - f6 ω) ^ 2 + (f3 ω - f4 ω) ^ 2 +
        (f3 ω - f5 ω) ^ 2 + (f3 ω - f6 ω) ^ 2 + (f4 ω - f5 ω) ^ 2 + (f4 ω - f6 ω) ^ 2 +
        (f5 ω - f6 ω) ^ 2 := by ring
    have hnn : 0 ≤ (f0 ω - f1 ω) ^ 2 + (f0 ω - f2 ω) ^ 2 + (f0 ω - f3 ω) ^ 2 +
        (f0 ω - f4 ω) ^ 2 + (f0 ω - f5 ω) ^ 2 + (f0 ω - f6 ω) ^ 2 + (f1 ω - f2 ω) ^ 2 +
        (f1 ω - f3 ω) ^ 2 + (f1 ω - f4 ω) ^ 2 + (f1 ω - f5 ω) ^ 2 + (f1 ω - f6 ω) ^ 2 +
        (f2 ω - f3 ω) ^ 2 + (f2 ω - f4 ω) ^ 2 + (f2 ω - f5 ω) ^ 2 + (f2 ω - f6 ω) ^ 2 +
        (f3 ω - f4 ω) ^ 2 + (f3 ω - f5 ω) ^ 2 + (f3 ω - f6 ω) ^ 2 + (f4 ω - f5 ω) ^ 2 +
        (f4 ω - f6 ω) ^ 2 + (f5 ω - f6 ω) ^ 2 := by positivity
    linarith
  have hi01 : Integrable (fun ω ↦ f0 ω ^ 2 + f1 ω ^ 2) P := hi0.add hi1
  have hi02 : Integrable (fun ω ↦ f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2) P := hi01.add hi2
  have hi03 : Integrable (fun ω ↦ f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2 + f3 ω ^ 2) P := hi02.add hi3
  have hi04 : Integrable (fun ω ↦
      f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2 + f3 ω ^ 2 + f4 ω ^ 2) P := hi03.add hi4
  have hi05 : Integrable (fun ω ↦
      f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2 + f3 ω ^ 2 + f4 ω ^ 2 + f5 ω ^ 2) P := hi04.add hi5
  have hi06 : Integrable (fun ω ↦
      f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2 + f3 ω ^ 2 + f4 ω ^ 2 + f5 ω ^ 2 + f6 ω ^ 2) P :=
    hi05.add hi6
  have hi_rhs : Integrable (fun ω ↦
      7 * (f0 ω ^ 2 + f1 ω ^ 2 + f2 ω ^ 2 + f3 ω ^ 2 + f4 ω ^ 2 + f5 ω ^ 2 + f6 ω ^ 2)) P :=
    hi06.const_mul 7
  refine (integral_mono hisum hi_rhs hpt).trans ?_
  rw [integral_const_mul, integral_add hi05 hi6, integral_add hi04 hi5,
    integral_add hi03 hi4, integral_add hi02 hi3, integral_add hi01 hi2, integral_add hi0 hi1]
  linarith

open scoped Matrix.Norms.L2Operator in
private lemma frobenius_sqrt_vecMulVec_sqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ba Bu : Matrix ι ι ℂ} {KΨ : ℝ} (hKΨ : 0 ≤ KΨ)
    (hBa_psd : Ba.PosSemidef) (hBu_psd : Bu.PosSemidef)
    (hBa_op : ‖Ba‖ ≤ KΨ) (hBu_op : ‖Bu‖ ≤ KΨ) (v : ι → ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (CFC.sqrt Ba * Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v)) *
          CFC.sqrt Ba) ≤
      KΨ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h1 := frobenius_mul_l2_opNorm_le
    (CFC.sqrt Ba * Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v))) (CFC.sqrt Ba)
  have h2 := frobenius_mul_le_l2_opNorm_mul_frobenius (CFC.sqrt Ba)
    (Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v)))
  rw [frobenius_vecMulVec_self] at h2
  have hmul : @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (CFC.sqrt Ba * Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v)) *
        CFC.sqrt Ba) ≤
      ‖CFC.sqrt Ba‖ * (∑ i, ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2) * ‖CFC.sqrt Ba‖ :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hsq_a : ‖CFC.sqrt Ba‖ ^ 2 ≤ KΨ := by rw [l2_opNorm_cfcSqrt_sq hBa_psd]; exact hBa_op
  have hsq_u : ‖CFC.sqrt Bu‖ ^ 2 ≤ KΨ := by rw [l2_opNorm_cfcSqrt_sq hBu_psd]; exact hBu_op
  have hv := sum_norm_sq_mulVec_le (CFC.sqrt Bu) v
  refine hmul.trans ?_
  calc
    ‖CFC.sqrt Ba‖ * (∑ i, ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2) * ‖CFC.sqrt Ba‖
        = ‖CFC.sqrt Ba‖ ^ 2 * ∑ i, ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2 := by ring
    _ ≤ KΨ * (‖CFC.sqrt Bu‖ ^ 2 * ∑ i, ‖v i‖ ^ 2) :=
          mul_le_mul hsq_a hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hKΨ
    _ ≤ KΨ * (KΨ * ∑ i, ‖v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_u (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hKΨ
    _ = KΨ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by ring

open scoped Matrix.Norms.L2Operator in
private lemma frobenius_sqrt_diag_vecMulVec_sqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ba Bu : Matrix ι ι ℂ} {dK : ι → ℂ} {KΨ Kκ : ℝ} (hKΨ : 0 ≤ KΨ) (hKκ : 0 ≤ Kκ)
    (hBa_psd : Ba.PosSemidef) (hBu_psd : Bu.PosSemidef)
    (hBa_op : ‖Ba‖ ≤ KΨ) (hBu_op : ‖Bu‖ ≤ KΨ) (hdK : ∀ i, ‖dK i‖ ≤ Kκ) (v : ι → ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (CFC.sqrt Ba * (Matrix.diagonal dK ⊙
          Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v))) * CFC.sqrt Ba) ≤
      (Kκ * KΨ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have hdiag_frob : @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (Matrix.diagonal dK ⊙ Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v))) ≤
      Kκ * ∑ i, ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2 := by
    rw [diagonal_hadamard]
    refine (frobenius_diagonal_le_sum _).trans ?_
    have hterm : ∀ i : ι, ‖dK i * ((CFC.sqrt Bu *ᵥ v) i *
        star ((CFC.sqrt Bu *ᵥ v) i))‖ ≤ Kκ * ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2 := fun i ↦ by
      rw [norm_mul, norm_mul, norm_star, ← sq]
      exact mul_le_mul_of_nonneg_right (hdK i) (sq_nonneg _)
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.mul_sum _ _ _).symm
  have h1 := frobenius_mul_l2_opNorm_le
    (CFC.sqrt Ba * (Matrix.diagonal dK ⊙
      Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v)))) (CFC.sqrt Ba)
  have h2 := frobenius_mul_le_l2_opNorm_mul_frobenius (CFC.sqrt Ba)
    (Matrix.diagonal dK ⊙ Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v)))
  have hmul : @Norm.norm (Matrix ι ι ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (CFC.sqrt Ba * (Matrix.diagonal dK ⊙
        Matrix.vecMulVec (CFC.sqrt Bu *ᵥ v) (star (CFC.sqrt Bu *ᵥ v))) * CFC.sqrt Ba) ≤
      ‖CFC.sqrt Ba‖ * (Kκ * ∑ i, ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2) * ‖CFC.sqrt Ba‖ :=
    h1.trans (mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hdiag_frob (norm_nonneg _))) (norm_nonneg _))
  have hsq_a : ‖CFC.sqrt Ba‖ ^ 2 ≤ KΨ := by rw [l2_opNorm_cfcSqrt_sq hBa_psd]; exact hBa_op
  have hsq_u : ‖CFC.sqrt Bu‖ ^ 2 ≤ KΨ := by rw [l2_opNorm_cfcSqrt_sq hBu_psd]; exact hBu_op
  have hv := sum_norm_sq_mulVec_le (CFC.sqrt Bu) v
  refine hmul.trans ?_
  calc
    ‖CFC.sqrt Ba‖ * (Kκ * ∑ i, ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2) * ‖CFC.sqrt Ba‖
        = Kκ * (‖CFC.sqrt Ba‖ ^ 2 * ∑ i, ‖(CFC.sqrt Bu *ᵥ v) i‖ ^ 2) := by ring
    _ ≤ Kκ * (KΨ * (‖CFC.sqrt Bu‖ ^ 2 * ∑ i, ‖v i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq_a hv
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hKΨ) hKκ
    _ ≤ Kκ * (KΨ * (KΨ * ∑ i, ‖v i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_u (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hKΨ)
            hKκ
    _ = (Kκ * KΨ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by ring

end Helpers

section SingleSnapshotBounds

open scoped Matrix.Norms.L2Operator

/-- Linear quadratic-form `L⁴`/`L²` concentration for `b_u = Ψ_{C_u u}^{1/2} z_u` in `Sgnl_u`,
together with the pointwise deterministic Lipschitz gap bound for `|sgnlStoch - sgnlDE|`. -/
theorem sgnl_linear_fluctuation_moments {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ Kp : ℝ} (hKΨ : 0 ≤ KΨ)
    (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ)
    (hp_nn : 0 ≤ p u) (hp_le : p u ≤ Kp)
    (hz : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let B := clusterBlockDiag C (fun r ↦ Ψ r u)
    let b := fun ω ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u ω)
    let f : Ω → ℂ := fun ω ↦ star (b ω) ⬝ᵥ b ω -
      (Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) * B.trace
    MemLp f 4 P ∧
      ∫ ω, ‖f ω‖ ^ 4 ∂P ≤ 131392 * KΨ ^ 4 / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ 363 * KΨ ^ 2 / ((M * C.card : ℕ) : ℝ) ∧
      ∀ ω, |sgnlStoch C (fun _ ↦ b ω) p u - sgnlDE M C Ψ p u| ≤
        Kp * (‖f ω‖ ^ 2 + 2 * KΨ * ‖f ω‖) := by
  classical
  dsimp only
  set B := clusterBlockDiag C (fun r ↦ Ψ r u)
  set b := fun ω ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u ω)
  have hB_psd : B.PosSemidef := clusterBlockDiag_posSemidef C hΨ_psd
  have hB_op : ‖B‖ ≤ KΨ := clusterBlockDiag_l2_opNorm_le C hKΨ hΨ_op
  have hz' : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal (Fintype.card (Fin M × ↥C) : ℝ)⁻¹) • 1)) P := by
    rwa [card_fin_prod_coe]
  obtain ⟨hmem, h4, h2⟩ := quadForm_centered_moments hB_psd hKΨ (by norm_num : (0 : ℝ) ≤ 1)
    hB_op Matrix.l2_opNorm_one_le hz'
  rw [card_fin_prod_coe, Matrix.mul_one] at hmem h4 h2
  rw [mul_one] at h4 h2
  have hb_eq : ∀ ω, star (CFC.sqrt B *ᵥ z u ω) ⬝ᵥ ((1 : Matrix (Fin M × ↥C) _ ℂ) *ᵥ
      (CFC.sqrt B *ᵥ z u ω)) = star (b ω) ⬝ᵥ b ω := fun ω ↦ by
    dsimp only [b]; rw [Matrix.one_mulVec, mrcNormalizedChannel_def]
  simp_rw [hb_eq] at hmem h4 h2
  refine ⟨hmem, h4, h2, fun ω ↦ ?_⟩
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  set T : ℂ := (Complex.ofReal N⁻¹) * B.trace
  have hT_im : T.im = 0 := by
    rw [show T = (N⁻¹ : ℝ) • B.trace by rfl, Complex.smul_im, smul_eq_mul,
      trace_im_eq_zero_of_isHermitian hB_psd.isHermitian, mul_zero]
  have hT_re_nn : 0 ≤ T.re := by
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (trace_re_nonneg_of_posSemidef hB_psd)
  have hT_norm : ‖T‖ = N⁻¹ * (∑ r ∈ C, ((Ψ r u).trace).re) := by
    rw [show T = (T.re : ℂ) from Complex.ext rfl (by simp [hT_im]),
      Complex.norm_real, Real.norm_of_nonneg hT_re_nn, Complex.re_ofReal_mul,
      show B.trace = ∑ r ∈ C, (Ψ r u).trace from clusterBlockDiag_trace C _, Complex.re_sum]
  have hT_le : ‖T‖ ≤ KΨ := by
    have htr := abs_normalized_re_trace_mul_le B (1 : Matrix (Fin M × ↥C) _ ℂ) hB_op
      Matrix.l2_opNorm_one_le
    rw [card_fin_prod_coe, Matrix.mul_one, mul_one,
      show B.trace = ∑ r ∈ C, (Ψ r u).trace from clusterBlockDiag_trace C _, Complex.re_sum] at htr
    rw [hT_norm]
    dsimp only [N]
    exact (le_abs_self _).trans htr
  have hsgnl_eq : sgnlDE M C Ψ p u = p u * ‖T‖ ^ 2 := by
    rw [sgnlDE_def, hT_norm, div_eq_mul_inv]; dsimp only [N]; ring
  rw [sgnlStoch_def, hsgnl_eq, ← mul_sub, abs_mul, abs_of_nonneg hp_nn]
  have hdiff : |‖star (b ω) ⬝ᵥ b ω‖ ^ 2 - ‖T‖ ^ 2| ≤
      ‖star (b ω) ⬝ᵥ b ω - T‖ ^ 2 + 2 * KΨ * ‖star (b ω) ⬝ᵥ b ω - T‖ := by
    have h1 : |‖star (b ω) ⬝ᵥ b ω‖ - ‖T‖| ≤ ‖star (b ω) ⬝ᵥ b ω - T‖ := abs_norm_sub_norm_le _ _
    have h2' : ‖star (b ω) ⬝ᵥ b ω‖ + ‖T‖ ≤ ‖star (b ω) ⬝ᵥ b ω - T‖ + 2 * KΨ := by
      have htri : ‖star (b ω) ⬝ᵥ b ω‖ ≤ ‖star (b ω) ⬝ᵥ b ω - T‖ + ‖T‖ := by
        simpa using norm_le_norm_sub_add (star (b ω) ⬝ᵥ b ω) T
      linarith
    calc
      |‖star (b ω) ⬝ᵥ b ω‖ ^ 2 - ‖T‖ ^ 2|
          = |‖star (b ω) ⬝ᵥ b ω‖ - ‖T‖| * (‖star (b ω) ⬝ᵥ b ω‖ + ‖T‖) := by
              rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
                mul_comm]
      _ ≤ ‖star (b ω) ⬝ᵥ b ω - T‖ * (‖star (b ω) ⬝ᵥ b ω - T‖ + 2 * KΨ) :=
            mul_le_mul h1 h2' (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖star (b ω) ⬝ᵥ b ω - T‖ ^ 2 + 2 * KΨ * ‖star (b ω) ⬝ᵥ b ω - T‖ := by ring
  exact mul_le_mul hp_le hdiff (abs_nonneg _) (hp_nn.trans hp_le)

/-- Single-snapshot `L²` concentration bound for `sgnlStoch - sgnlDE`. -/
theorem sgnl_fluctuation_l2 {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ Kp : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ)
    (hp_nn : 0 ≤ p u) (hp_le : p u ≤ Kp)
    (hz : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) 2 P ∧
      ∫ ω, (sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) ^ 2 ∂P ≤
        265688 * Kp ^ 2 * KΨ ^ 4 / ((M * C.card : ℕ) : ℝ) := by
  classical
  dsimp only
  let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
  obtain ⟨hmem_f, hf4, hf2, hpt⟩ :=
    sgnl_linear_fluctuation_moments M C Ψ p u z hKΨ hΨ_psd hΨ_op hp_nn hp_le hz
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  have hN_ge1 : (1 : ℝ) ≤ N := by
    dsimp only [N]; exact_mod_cast Nat.succ_le_of_lt (mul_pos hM hC.card_pos)
  set B := clusterBlockDiag C (fun r ↦ Ψ r u)
  set T : ℂ := (Complex.ofReal N⁻¹) * B.trace
  set f : Ω → ℂ := fun ω ↦
    star (mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u ω)) ⬝ᵥ
      mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u ω) - T
  have hmem_add : MemLp (fun ω ↦ f ω + T) 4 P := hmem_f.add (memLp_const T)
  have hmem_norm_sq : MemLp (fun ω ↦ ‖f ω + T‖ ^ 2) 2 P := by
    let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    simpa only [sq] using hmem_add.norm.fun_mul hmem_add.norm
  have hmem_sgnl : MemLp (fun ω ↦ sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) 2 P := by
    have heq : (fun ω ↦ sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) =
        fun ω ↦ p u * ‖f ω + T‖ ^ 2 - sgnlDE M C Ψ p u := by
      ext ω
      rw [sgnlStoch_def]
      dsimp only [b, f, T]
      rw [sub_add_cancel]
    rw [heq]
    exact (hmem_norm_sq.const_mul (p u)).sub (memLp_const _)
  refine ⟨hmem_sgnl, ?_⟩
  have hf_int4 : Integrable (fun ω ↦ ‖f ω‖ ^ 4) P := integrable_pow_four_of_memLp_four hmem_f
  have hf_int2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    integrable_sq_of_memLp_two (hmem_f.mono_exponent (by norm_num))
  have hsgnl_int2 : Integrable (fun ω ↦ (sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) ^ 2) P :=
    (integrable_sq_of_memLp_two hmem_sgnl).congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hpt2 : ∀ ω, (sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) ^ 2 ≤
      2 * Kp ^ 2 * ‖f ω‖ ^ 4 + 8 * Kp ^ 2 * KΨ ^ 2 * ‖f ω‖ ^ 2 := fun ω ↦ by
    have h1' : |sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u| ≤
        Kp * ‖f ω‖ ^ 2 + 2 * Kp * KΨ * ‖f ω‖ := by
      have h0 : |sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u| ≤
          Kp * (‖f ω‖ ^ 2 + 2 * KΨ * ‖f ω‖) := by
        have h := hpt ω
        dsimp only at h
        rw [sgnlStoch_def] at h ⊢
        simpa only [b, f, T, N] using h
      exact h0.trans_eq (by ring)
    have hsq : (sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) ^ 2 ≤
        (Kp * ‖f ω‖ ^ 2 + 2 * Kp * KΨ * ‖f ω‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have h2 : (Kp * ‖f ω‖ ^ 2 + 2 * Kp * KΨ * ‖f ω‖) ^ 2 ≤
        2 * ((Kp * ‖f ω‖ ^ 2) ^ 2 + (2 * Kp * KΨ * ‖f ω‖) ^ 2) := by
      nlinarith [sq_nonneg (Kp * ‖f ω‖ ^ 2 - 2 * Kp * KΨ * ‖f ω‖)]
    refine hsq.trans (h2.trans_eq ?_); ring
  have hint_rhs : Integrable (fun ω ↦
      2 * Kp ^ 2 * ‖f ω‖ ^ 4 + 8 * Kp ^ 2 * KΨ ^ 2 * ‖f ω‖ ^ 2) P :=
    (hf_int4.const_mul _).add (hf_int2.const_mul _)
  refine (integral_mono hsgnl_int2 hint_rhs hpt2).trans ?_
  rw [integral_add (hf_int4.const_mul _) (hf_int2.const_mul _),
    integral_const_mul, integral_const_mul]
  have hN2_ge : N ≤ N ^ 2 := by nlinarith
  have hinv_le : N⁻¹ ^ 2 ≤ N⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (by linarith) hN2_ge
  have h4' : ∫ ω, ‖f ω‖ ^ 4 ∂P ≤ 131392 * KΨ ^ 4 / N := by
    refine hf4.trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
  calc
    2 * Kp ^ 2 * ∫ ω, ‖f ω‖ ^ 4 ∂P + 8 * Kp ^ 2 * KΨ ^ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂P
        ≤ 2 * Kp ^ 2 * (131392 * KΨ ^ 4 / N) +
            8 * Kp ^ 2 * KΨ ^ 2 * (363 * KΨ ^ 2 / N) :=
          add_le_add (mul_le_mul_of_nonneg_left h4' (by positivity))
            (mul_le_mul_of_nonneg_left hf2 (by positivity))
    _ = 265688 * Kp ^ 2 * KΨ ^ 4 / N := by ring

/-- Single-snapshot `L⁴` and `L²` concentration bounds for `nsStoch - nsDE`. -/
theorem ns_fluctuation_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ Kn : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKn : 0 ≤ Kn) (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef)
    (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ) (hN_op : ∀ r ∈ C, ‖noiseCov r‖ ≤ Kn)
    (hz : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ nsStoch M C (b ω) noiseCov u - nsDE M C Ψ noiseCov u) 4 P ∧
      ∫ ω, (nsStoch M C (b ω) noiseCov u - nsDE M C Ψ noiseCov u) ^ 4 ∂P ≤
        131392 * (KΨ * Kn) ^ 4 / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (nsStoch M C (b ω) noiseCov u - nsDE M C Ψ noiseCov u) ^ 2 ∂P ≤
        363 * (KΨ * Kn) ^ 2 / ((M * C.card : ℕ) : ℝ) := by
  classical
  dsimp only
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (mul_pos hM hC.card_pos)
  set B := clusterBlockDiag C (fun r ↦ Ψ r u)
  set D : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ :=
    (Complex.ofReal N⁻¹) • clusterBlockDiag C noiseCov
  have hB_psd : B.PosSemidef := clusterBlockDiag_posSemidef C hΨ_psd
  have hB_op : ‖B‖ ≤ KΨ := clusterBlockDiag_l2_opNorm_le C hKΨ hΨ_op
  have hD_op : ‖D‖ ≤ Kn := by
    rw [show D = (Complex.ofReal N⁻¹) • clusterBlockDiag C noiseCov from rfl, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have h1 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by dsimp only [N]; exact_mod_cast Nat.succ_le_of_lt (mul_pos hM hC.card_pos))
    exact (mul_le_mul h1 (clusterBlockDiag_l2_opNorm_le C hKn hN_op)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hz' : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal (Fintype.card (Fin M × ↥C) : ℝ)⁻¹) • 1)) P := by
    rwa [card_fin_prod_coe]
  obtain ⟨hmem, h4, h2⟩ := quadForm_centered_moments hB_psd hKΨ hKn hB_op hD_op hz'
  rw [card_fin_prod_coe] at hmem h4 h2
  have heq : ∀ ω, nsStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u')
      (z u' ω)) noiseCov u - nsDE M C Ψ noiseCov u =
      (star (CFC.sqrt B *ᵥ z u ω) ⬝ᵥ (D *ᵥ (CFC.sqrt B *ᵥ z u ω)) -
        (Complex.ofReal N⁻¹) * (B * D).trace).re := fun ω ↦ by
    rw [nsStoch_def, nsDE_def, Complex.sub_re]
    dsimp only [D]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, show B * clusterBlockDiag C noiseCov =
        clusterBlockDiag C (fun r ↦ Ψ r u * noiseCov r) from (clusterBlockDiag_mul C _ _).symm,
      clusterBlockDiag_trace, Complex.re_sum]
    simp only [mrcNormalizedChannel_def, B]
    dsimp only [N]
    ring
  simp_rw [heq]
  exact ⟨memLp_re_of_memLp hmem,
    (integral_re_pow_four_le hmem).trans h4,
    (integral_re_sq_le (hmem.mono_exponent (by norm_num))).trans h2⟩

/-- Single-snapshot `L⁴` and `L²` concentration bounds for `impfStoch - impfDE`. -/
theorem impf_fluctuation_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] [Fintype U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ KΨt Kp ρ : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ)
    (hΨt_op : ∀ r ∈ C, ∀ u', ‖Ψtilde r u'‖ ≤ KΨt)
    (hp_nn : ∀ u', 0 ≤ p u') (hp_le : ∀ u', p u' ≤ Kp)
    (hcard : (Fintype.card U : ℝ) ≤ ρ * ((M * C.card : ℕ) : ℝ))
    (hz : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ impfStoch M C (b ω) Ψtilde p u - impfDE M C Ψ Ψtilde p u) 4 P ∧
      ∫ ω, (impfStoch M C (b ω) Ψtilde p u - impfDE M C Ψ Ψtilde p u) ^ 4 ∂P ≤
        131392 * (KΨ * (ρ * Kp * KΨt)) ^ 4 / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (impfStoch M C (b ω) Ψtilde p u - impfDE M C Ψ Ψtilde p u) ^ 2 ∂P ≤
        363 * (KΨ * (ρ * Kp * KΨt)) ^ 2 / ((M * C.card : ℕ) : ℝ) := by
  classical
  dsimp only
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (mul_pos hM hC.card_pos)
  have hρ : 0 ≤ ρ := by
    have h1 : 0 ≤ ρ * N := (Nat.cast_nonneg _).trans hcard
    exact nonneg_of_mul_nonneg_left h1 hN_pos
  set B := clusterBlockDiag C (fun r ↦ Ψ r u)
  set D : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ :=
    (Complex.ofReal N⁻¹) • ∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')
  have hB_psd : B.PosSemidef := clusterBlockDiag_posSemidef C hΨ_psd
  have hB_op : ‖B‖ ≤ KΨ := clusterBlockDiag_l2_opNorm_le C hKΨ hΨ_op
  have hD_op : ‖D‖ ≤ ρ * Kp * KΨt := by
    rw [show D = (Complex.ofReal N⁻¹) • _ from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_le : ‖∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')‖ ≤
        (Fintype.card U : ℝ) * (Kp * KΨt) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ u' : U, ‖(p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')‖ ≤
          Kp * KΨt := fun u' ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp_nn u')]
        exact mul_le_mul (hp_le u') (clusterBlockDiag_l2_opNorm_le C hKΨt fun r hr ↦
          hΨt_op r hr u') (norm_nonneg _) hKp
      refine (Finset.sum_le_sum fun u' _ ↦ hterm u').trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      N⁻¹ * ‖∑ u' : U, (p u' : ℂ) • clusterBlockDiag C (fun r ↦ Ψtilde r u')‖
          ≤ N⁻¹ * ((Fintype.card U : ℝ) * (Kp * KΨt)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
      _ ≤ N⁻¹ * ((ρ * N) * (Kp * KΨt)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (mul_nonneg hKp hKΨt))
              (inv_nonneg.mpr hN_pos.le)
      _ = ρ * Kp * KΨt := by field_simp [hN_pos.ne']
  have hz' : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal (Fintype.card (Fin M × ↥C) : ℝ)⁻¹) • 1)) P := by
    rwa [card_fin_prod_coe]
  obtain ⟨hmem, h4, h2⟩ := quadForm_centered_moments hB_psd hKΨ
    (mul_nonneg (mul_nonneg hρ hKp) hKΨt) hB_op hD_op hz'
  rw [card_fin_prod_coe] at hmem h4 h2
  have heq : ∀ ω, impfStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u')
      (z u' ω)) Ψtilde p u - impfDE M C Ψ Ψtilde p u =
      (star (CFC.sqrt B *ᵥ z u ω) ⬝ᵥ (D *ᵥ (CFC.sqrt B *ᵥ z u ω)) -
        (Complex.ofReal N⁻¹) * (B * D).trace).re := fun ω ↦ by
    rw [impfStoch_def, impfDE_def, Complex.sub_re]
    dsimp only [D]
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (∑ u' : U, (star (CFC.sqrt B *ᵥ z u ω) ⬝ᵥ (((p u' : ℂ) •
        clusterBlockDiag C (fun r ↦ Ψtilde r u')) *ᵥ (CFC.sqrt B *ᵥ z u ω))).re) =
        ∑ u' : U, p u' * (star (CFC.sqrt B *ᵥ z u ω) ⬝ᵥ
          (clusterBlockDiag C (fun r ↦ Ψtilde r u') *ᵥ (CFC.sqrt B *ᵥ z u ω))).re := by
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h2' : ((Complex.ofReal N⁻¹) * (B * ((Complex.ofReal N⁻¹) • ∑ u' : U, (p u' : ℂ) •
        clusterBlockDiag C (fun r ↦ Ψtilde r u'))).trace).re =
        ∑ u' : U, (p u' / N ^ 2) * ∑ r ∈ C, ((Ψ r u * Ψtilde r u').trace).re := by
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        show B * clusterBlockDiag C (fun r ↦ Ψtilde r u') =
          clusterBlockDiag C (fun r ↦ Ψ r u * Ψtilde r u') from (clusterBlockDiag_mul C _ _).symm,
        clusterBlockDiag_trace, Complex.re_sum, div_eq_mul_inv]
      ring
    rw [h1, h2']
    simp_rw [mrcNormalizedChannel_def]
    dsimp only [B, N]
  simp_rw [heq]
  exact ⟨memLp_re_of_memLp hmem,
    (integral_re_pow_four_le hmem).trans h4,
    (integral_re_sq_le (hmem.mono_exponent (by norm_num))).trans h2⟩

/-- Single-snapshot `L⁴` and `L²` concentration bounds for `qn1Stoch - qn1DE`. -/
theorem qn1_fluctuation_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (u : U) (z : U → Ω → Fin M × ↥C → ℂ)
    {KΨ Kκ Kn : ℝ} (hM : 0 < M) (hC : C.Nonempty) (hKΨ : 0 ≤ KΨ) (hKκ : 0 ≤ Kκ) (hKn : 0 ≤ Kn)
    (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ)
    (hκ_abs : ∀ r ∈ C, |κ r| ≤ Kκ) (hN_op : ∀ r ∈ C, ‖noiseCov r‖ ≤ Kn)
    (hz : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ qn1Stoch M C (b ω) κ noiseCov u - qn1DE M C Ψ κ noiseCov u) 4 P ∧
      ∫ ω, (qn1Stoch M C (b ω) κ noiseCov u - qn1DE M C Ψ κ noiseCov u) ^ 4 ∂P ≤
        131392 * (KΨ * (Kκ * Kn)) ^ 4 / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (qn1Stoch M C (b ω) κ noiseCov u - qn1DE M C Ψ κ noiseCov u) ^ 2 ∂P ≤
        363 * (KΨ * (Kκ * Kn)) ^ 2 / ((M * C.card : ℕ) : ℝ) := by
  have hgain_op : ∀ r ∈ C, ‖diagonalGainMatrix (κ r) M ⊙ noiseCov r‖ ≤ Kκ * Kn := fun r hr ↦ by
    rw [diagonalGainMatrix_def, show ((κ r : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
        Matrix.diagonal (fun _ ↦ (κ r : ℂ)) by
      ext i j; by_cases h : i = j <;> simp [h]]
    exact (l2_opNorm_diagonal_hadamard_le hKκ (fun _ ↦ hκ_abs r hr) (noiseCov r)).trans
      (mul_le_mul_of_nonneg_left (hN_op r hr) hKκ)
  have hns := ns_fluctuation_bounds M C Ψ (fun r ↦ diagonalGainMatrix (κ r) M ⊙ noiseCov r)
    u z hM hC hKΨ (mul_nonneg hKκ hKn) hΨ_psd hΨ_op hgain_op hz
  simpa only [qn1Stoch_def, qn1DE_def, nsStoch_def, nsDE_def] using hns

/-- Single-snapshot `L⁴` and `L²` concentration bounds for `qn2Stoch - qn2DE`. -/
theorem qn2_fluctuation_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] [Fintype U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ KΨt Kκ Kp ρ : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ)
    (hΨt_op : ∀ r ∈ C, ∀ u', ‖Ψtilde r u'‖ ≤ KΨt) (hκ_abs : ∀ r ∈ C, |κ r| ≤ Kκ)
    (hp_nn : ∀ u', 0 ≤ p u') (hp_le : ∀ u', p u' ≤ Kp)
    (hcard : (Fintype.card U : ℝ) ≤ ρ * ((M * C.card : ℕ) : ℝ))
    (hz : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ qn2Stoch M C (b ω) Ψtilde κ p u - qn2DE M C Ψ Ψtilde κ p u) 4 P ∧
      ∫ ω, (qn2Stoch M C (b ω) Ψtilde κ p u - qn2DE M C Ψ Ψtilde κ p u) ^ 4 ∂P ≤
        131392 * (KΨ * (ρ * Kp * (Kκ * KΨt))) ^ 4 / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (qn2Stoch M C (b ω) Ψtilde κ p u - qn2DE M C Ψ Ψtilde κ p u) ^ 2 ∂P ≤
        363 * (KΨ * (ρ * Kp * (Kκ * KΨt))) ^ 2 / ((M * C.card : ℕ) : ℝ) := by
  have hgain_op : ∀ r ∈ C, ∀ u', ‖diagonalGainMatrix (κ r) M ⊙ Ψtilde r u'‖ ≤ Kκ * KΨt :=
    fun r hr u' ↦ by
      rw [diagonalGainMatrix_def, show ((κ r : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
          Matrix.diagonal (fun _ ↦ (κ r : ℂ)) by
        ext i j; by_cases h : i = j <;> simp [h]]
      exact (l2_opNorm_diagonal_hadamard_le hKκ (fun _ ↦ hκ_abs r hr) (Ψtilde r u')).trans
        (mul_le_mul_of_nonneg_left (hΨt_op r hr u') hKκ)
  have himpf := impf_fluctuation_bounds M C Ψ
    (fun r u' ↦ diagonalGainMatrix (κ r) M ⊙ Ψtilde r u') p u z hM hC hKΨ
    (mul_nonneg hKκ hKΨt) hKp hΨ_psd hΨ_op hgain_op hp_nn hp_le hcard hz
  simpa only [qn2Stoch_def, qn2DE_def, impfStoch_def, impfDE_def] using himpf

/-- Single-snapshot `L⁴` and `L²` concentration bounds for `intfStoch - intfDE`. -/
theorem intf_fluctuation_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (p : U → ℝ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ Kp ρ : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef)
    (hΨ_op : ∀ r ∈ C, ∀ u', ‖Ψ r u'‖ ≤ KΨ)
    (hp_nn : ∀ u', 0 ≤ p u') (hp_le : ∀ u', p u' ≤ Kp)
    (hcard : (Fintype.card U : ℝ) ≤ ρ * ((M * C.card : ℕ) : ℝ))
    (hindep : iIndepFun z P)
    (hz : ∀ u', HasLaw (z u') (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ intfStoch C (b ω) p u - intfDE M C Ψ p u) 4 P ∧
      ∫ ω, (intfStoch C (b ω) p u - intfDE M C Ψ p u) ^ 4 ∂P ≤
        8 * (24 * (131392 * ρ * (Kp * KΨ ^ 2) ^ 4 +
            48 * ρ ^ 2 * (Kp * KΨ ^ 2) ^ 4) +
          131392 * (KΨ * (ρ * Kp * KΨ)) ^ 4) / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (intfStoch C (b ω) p u - intfDE M C Ψ p u) ^ 2 ∂P ≤
        2 * (Real.sqrt (24 * (131392 * ρ * (Kp * KΨ ^ 2) ^ 4 +
          48 * ρ ^ 2 * (Kp * KΨ ^ 2) ^ 4)) + 363 * (KΨ * (ρ * Kp * KΨ)) ^ 2) /
          ((M * C.card : ℕ) : ℝ) := by
  classical
  dsimp only
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (mul_pos hM hC.card_pos)
  have hρ : 0 ≤ ρ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hcard) hN_pos
  let s : Finset U := Finset.univ.erase u
  have hus : u ∉ s := Finset.notMem_erase u Finset.univ
  have hcard_s : (s.card : ℝ) ≤ ρ * (Fintype.card (Fin M × ↥C) : ℝ) := by
    rw [card_fin_prod_coe]
    exact le_trans (by exact_mod_cast Finset.card_le_univ s) hcard
  set B : U → Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := fun u' ↦
    clusterBlockDiag C (fun r ↦ Ψ r u')
  have hB_psd (u' : U) : (B u').PosSemidef :=
    clusterBlockDiag_posSemidef C (fun r hr ↦ hΨ_psd r hr u')
  have hB_op (u' : U) : ‖B u'‖ ≤ KΨ :=
    clusterBlockDiag_l2_opNorm_le C hKΨ (fun r hr ↦ hΨ_op r hr u')
  have hS_herm (u' : U) : (CFC.sqrt (B u')).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B u'))).isHermitian
  let A : ↥s → (Fin M × ↥C → ℂ) → Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := fun a v ↦
    CFC.sqrt (B a.1) * Matrix.vecMulVec (CFC.sqrt (B u) *ᵥ v) (star (CFC.sqrt (B u) *ᵥ v)) *
      CFC.sqrt (B a.1)
  have hA_meas (a : ↥s) : Measurable (A a) := by
    change Measurable fun v (i j : Fin M × ↥C) ↦ A a v i j
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    dsimp only [A]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, Complex.star_def]
    fun_prop
  have hA_frob : ∀ a v, @Norm.norm (Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ)
      Matrix.frobeniusSeminormedAddCommGroup.toNorm (A a v) ≤ KΨ ^ 2 * ∑ i, ‖v i‖ ^ 2 :=
    fun a v ↦ frobenius_sqrt_vecMulVec_sqrt_le hKΨ (hB_psd a.1) (hB_psd u) (hB_op a.1) (hB_op u) v
  have hz' : ∀ u', HasLaw (z u') (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal (Fintype.card (Fin M × ↥C) : ℝ)⁻¹) • 1)) P := fun u' ↦ by
    rw [card_fin_prod_coe]; exact hz u'
  obtain ⟨hT1_mem, hT1_4, hT1_2⟩ := multiUserSum_fluctuation_pow_four_le hindep hz' hus p
    (fun a _ ↦ hp_nn a) (fun a _ ↦ hp_le a) hKp hρ hcard_s A hA_meas hA_frob
  rw [card_fin_prod_coe] at hT1_mem hT1_4 hT1_2
  set D : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ :=
    (Complex.ofReal N⁻¹) • ∑ u' ∈ s, (p u' : ℂ) • B u'
  have hD_op : ‖D‖ ≤ ρ * Kp * KΨ := by
    rw [show D = (Complex.ofReal N⁻¹) • _ from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_le : ‖∑ u' ∈ s, (p u' : ℂ) • B u'‖ ≤ (Fintype.card U : ℝ) * (Kp * KΨ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ u' ∈ s, ‖(p u' : ℂ) • B u'‖ ≤ Kp * KΨ := fun u' _ ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp_nn u')]
        exact mul_le_mul (hp_le u') (hB_op u') (norm_nonneg _) hKp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s)
        (mul_nonneg hKp hKΨ)
    calc
      N⁻¹ * ‖∑ u' ∈ s, (p u' : ℂ) • B u'‖
          ≤ N⁻¹ * ((Fintype.card U : ℝ) * (Kp * KΨ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
      _ ≤ N⁻¹ * ((ρ * N) * (Kp * KΨ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (mul_nonneg hKp hKΨ))
              (inv_nonneg.mpr hN_pos.le)
      _ = ρ * Kp * KΨ := by field_simp [hN_pos.ne']
  obtain ⟨hT2_mem, hT2_4, hT2_2⟩ := quadForm_centered_moments (hB_psd u) hKΨ
    (mul_nonneg (mul_nonneg hρ hKp) hKΨ) (hB_op u) hD_op (hz' u)
  rw [card_fin_prod_coe] at hT2_mem hT2_4 hT2_2
  let T1 : Ω → ℂ := fun ω ↦ ∑ a : ↥s, (p a.1 : ℂ) *
    (star (z a.1 ω) ⬝ᵥ (A a (z u ω) *ᵥ z a.1 ω) -
      (Complex.ofReal N⁻¹) * (A a (z u ω)).trace)
  let T2 : Ω → ℂ := fun ω ↦
    star (CFC.sqrt (B u) *ᵥ z u ω) ⬝ᵥ (D *ᵥ (CFC.sqrt (B u) *ᵥ z u ω)) -
      (Complex.ofReal N⁻¹) * (B u * D).trace
  have hsplit : ∀ ω, intfStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u')
      (z u' ω)) p u - intfDE M C Ψ p u = (T1 ω).re + (T2 ω).re := fun ω ↦ by
    set bu := mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u ω)
    have hbu_eq : CFC.sqrt (B u) *ᵥ z u ω = bu := by
      dsimp only [B, bu]; rw [mrcNormalizedChannel_def]
    have hterm_id : ∀ u' : U,
        (star (z u' ω) ⬝ᵥ ((CFC.sqrt (B u') * Matrix.vecMulVec bu (star bu) *
          CFC.sqrt (B u')) *ᵥ z u' ω) -
          (Complex.ofReal N⁻¹) * (CFC.sqrt (B u') * Matrix.vecMulVec bu (star bu) *
            CFC.sqrt (B u')).trace).re =
        ‖star bu ⬝ᵥ (CFC.sqrt (B u') *ᵥ z u' ω)‖ ^ 2 -
          N⁻¹ * (star bu ⬝ᵥ (B u' *ᵥ bu)).re := fun u' ↦ by
      have hq : star (z u' ω) ⬝ᵥ ((CFC.sqrt (B u') * Matrix.vecMulVec bu (star bu) *
          CFC.sqrt (B u')) *ᵥ z u' ω) =
          ((‖star bu ⬝ᵥ (CFC.sqrt (B u') *ᵥ z u' ω)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        have hS' : star (z u' ω) ⬝ᵥ (CFC.sqrt (B u') *ᵥ ((Matrix.vecMulVec bu (star bu) *
            CFC.sqrt (B u')) *ᵥ z u' ω)) =
            star (CFC.sqrt (B u') *ᵥ z u' ω) ⬝ᵥ
              ((Matrix.vecMulVec bu (star bu) * CFC.sqrt (B u')) *ᵥ z u' ω) := by
          rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, (hS_herm u').eq]
        rw [hS', ← Matrix.mulVec_mulVec, star_dotProduct_vecMulVec_self_mulVec]
      have htr : (CFC.sqrt (B u') * Matrix.vecMulVec bu (star bu) * CFC.sqrt (B u')).trace =
          star bu ⬝ᵥ (B u' *ᵥ bu) := by
        rw [(hB_psd u').trace_sqrt_mul_mul_sqrt _, trace_vecMulVec_mul]
      rw [hq, htr, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have hT1_eq : (T1 ω).re = intfStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u')
        (z u' ω)) p u -
        ∑ u' ∈ s, p u' * (N⁻¹ * (star bu ⬝ᵥ (B u' *ᵥ bu)).re) := by
      dsimp only [T1, A]
      rw [Complex.re_sum]
      simp_rw [Complex.re_ofReal_mul, hbu_eq, hterm_id]
      rw [Finset.sum_coe_sort s (fun u' ↦ p u' *
        (‖star bu ⬝ᵥ (CFC.sqrt (B u') *ᵥ z u' ω)‖ ^ 2 -
          N⁻¹ * (star bu ⬝ᵥ (B u' *ᵥ bu)).re))]
      simp_rw [mul_sub, Finset.sum_sub_distrib, intfStoch_def]
      congr 1
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      dsimp only [B, bu]
      simp_rw [mrcNormalizedChannel_def]
    have hT2_eq : (T2 ω).re =
        (∑ u' ∈ s, p u' * (N⁻¹ * (star bu ⬝ᵥ (B u' *ᵥ bu)).re)) - intfDE M C Ψ p u := by
      dsimp only [T2, D]
      rw [hbu_eq, Complex.sub_re, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
        dotProduct_sum, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
      have hL : (∑ u' ∈ s, N⁻¹ * (star bu ⬝ᵥ (((p u' : ℂ) • B u') *ᵥ bu)).re) =
          ∑ u' ∈ s, p u' * (N⁻¹ * (star bu ⬝ᵥ (B u' *ᵥ bu)).re) := by
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
      have hR : ((Complex.ofReal N⁻¹) * (B u * ((Complex.ofReal N⁻¹) •
          ∑ u' ∈ s, (p u' : ℂ) • B u')).trace).re = intfDE M C Ψ p u := by
        rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum,
          intfDE_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
          show B u * B u' = clusterBlockDiag C (fun r ↦ Ψ r u * Ψ r u') from
            (clusterBlockDiag_mul C _ _).symm, clusterBlockDiag_trace, Complex.re_sum,
          div_eq_mul_inv]
        dsimp only [N]; ring
      rw [hL, hR]
    rw [hT1_eq, hT2_eq]; ring
  simp_rw [hsplit]
  have h1m := memLp_re_of_memLp hT1_mem
  have h2m := memLp_re_of_memLp hT2_mem
  refine ⟨h1m.add h2m,
    (integral_add_pow_four_le h1m h2m ((integral_re_pow_four_le hT1_mem).trans hT1_4)
      ((integral_re_pow_four_le hT2_mem).trans hT2_4)).trans_eq (by ring), ?_⟩
  have h2_bd := integral_add_sq_le (h1m.mono_exponent (by norm_num))
    (h2m.mono_exponent (by norm_num))
    ((integral_re_sq_le (hT1_mem.mono_exponent (by norm_num))).trans hT1_2)
    ((integral_re_sq_le (hT2_mem.mono_exponent (by norm_num))).trans hT2_2)
  exact h2_bd.trans_eq (by ring)

private lemma qn3_term_re_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℝ) (B_u : Matrix ι ι ℂ) (dK z_u bu : ι → ℂ) (hB : B_u.PosSemidef) :
    let Kdiag := Matrix.diagonal dK
    (star z_u ⬝ᵥ ((CFC.sqrt B_u * (Kdiag ⊙ Matrix.vecMulVec bu (star bu)) *
        CFC.sqrt B_u) *ᵥ z_u) -
      (Complex.ofReal N⁻¹) * (CFC.sqrt B_u * (Kdiag ⊙ Matrix.vecMulVec bu (star bu)) *
        CFC.sqrt B_u).trace).re =
    (star bu ⬝ᵥ ((Kdiag ⊙ Matrix.vecMulVec (CFC.sqrt B_u *ᵥ z_u)
        (star (CFC.sqrt B_u *ᵥ z_u))) *ᵥ bu)).re -
      N⁻¹ * (star bu ⬝ᵥ ((Kdiag ⊙ B_u) *ᵥ bu)).re := by
  intro Kdiag
  have hS_herm : (CFC.sqrt B_u).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B_u)).isHermitian
  have hq : star z_u ⬝ᵥ ((CFC.sqrt B_u * (Kdiag ⊙ Matrix.vecMulVec bu (star bu)) *
      CFC.sqrt B_u) *ᵥ z_u) =
      star bu ⬝ᵥ ((Kdiag ⊙ Matrix.vecMulVec (CFC.sqrt B_u *ᵥ z_u)
        (star (CFC.sqrt B_u *ᵥ z_u))) *ᵥ bu) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have hS' : star z_u ⬝ᵥ (CFC.sqrt B_u *ᵥ (((Kdiag ⊙
        Matrix.vecMulVec bu (star bu)) * CFC.sqrt B_u) *ᵥ z_u)) =
        star (CFC.sqrt B_u *ᵥ z_u) ⬝ᵥ
          (((Kdiag ⊙ Matrix.vecMulVec bu (star bu)) * CFC.sqrt B_u) *ᵥ z_u) := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hS_herm.eq]
    rw [hS', ← Matrix.mulVec_mulVec]
    exact star_dotProduct_diagonal_hadamard_vecMulVec_symm dK (CFC.sqrt B_u *ᵥ z_u) bu
  have htr : (CFC.sqrt B_u * (Kdiag ⊙ Matrix.vecMulVec bu (star bu)) *
      CFC.sqrt B_u).trace = star bu ⬝ᵥ ((Kdiag ⊙ B_u) *ᵥ bu) := by
    rw [hB.trace_sqrt_mul_mul_sqrt _, Matrix.trace_mul_comm]
    exact trace_mul_diagonal_hadamard_vecMulVec B_u dK bu
  rw [hq, htr, Complex.sub_re, Complex.re_ofReal_mul]

private lemma qn3_fluctuation_split {R U : Type*} [DecidableEq R] [Fintype U] [DecidableEq U]
    (M : ℕ) (C : Finset R) (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ)
    (u : U) (z : U → Fin M × ↥C → ℂ) (hΨ_psd : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef) :
    let N : ℝ := ((M * C.card : ℕ) : ℝ)
    let B : U → Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := fun u' ↦
      clusterBlockDiag C (fun r ↦ Ψ r u')
    let Kdiag : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := Matrix.diagonal (fun x ↦ (κ x.2.1 : ℂ))
    let s : Finset U := Finset.univ.erase u
    let D : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ :=
      (Complex.ofReal N⁻¹) • ∑ u' ∈ s, (p u' : ℂ) • (Kdiag ⊙ B u')
    let A : ↥s → (Fin M × ↥C → ℂ) → Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := fun a v ↦
      CFC.sqrt (B a.1) * (Kdiag ⊙ Matrix.vecMulVec (CFC.sqrt (B u) *ᵥ v)
        (star (CFC.sqrt (B u) *ᵥ v))) * CFC.sqrt (B a.1)
    let T1 : ℂ := ∑ a : ↥s, (p a.1 : ℂ) *
      (star (z a.1) ⬝ᵥ (A a (z u) *ᵥ z a.1) - (Complex.ofReal N⁻¹) * (A a (z u)).trace)
    let T2 : ℂ := star (CFC.sqrt (B u) *ᵥ z u) ⬝ᵥ (D *ᵥ (CFC.sqrt (B u) *ᵥ z u)) -
      (Complex.ofReal N⁻¹) * (B u * D).trace
    qn3Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u')) κ p u -
      qn3DE M C Ψ κ p u = T1.re + T2.re := by
  intro N B Kdiag s D A T1 T2
  have hB_psd (u' : U) : (B u').PosSemidef :=
    clusterBlockDiag_posSemidef C (fun r hr ↦ hΨ_psd r hr u')
  set bu := mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u)
  have hbu_eq : CFC.sqrt (B u) *ᵥ z u = bu := by dsimp only [B, bu]; rw [mrcNormalizedChannel_def]
  have hterm_id : ∀ u' : U,
      (star (z u') ⬝ᵥ ((CFC.sqrt (B u') * (Kdiag ⊙ Matrix.vecMulVec bu (star bu)) *
        CFC.sqrt (B u')) *ᵥ z u') -
        (Complex.ofReal N⁻¹) * (CFC.sqrt (B u') * (Kdiag ⊙ Matrix.vecMulVec bu (star bu)) *
          CFC.sqrt (B u')).trace).re =
      (star bu ⬝ᵥ ((Kdiag ⊙ Matrix.vecMulVec (CFC.sqrt (B u') *ᵥ z u')
        (star (CFC.sqrt (B u') *ᵥ z u'))) *ᵥ bu)).re -
        N⁻¹ * (star bu ⬝ᵥ ((Kdiag ⊙ B u') *ᵥ bu)).re := fun u' ↦
    qn3_term_re_eq N (B u') (fun x ↦ (κ x.2.1 : ℂ)) (z u') bu (hB_psd u')
  have hT1_eq : T1.re = qn3Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u')
      (z u')) κ p u -
      ∑ u' ∈ s, p u' * (N⁻¹ * (star bu ⬝ᵥ ((Kdiag ⊙ B u') *ᵥ bu)).re) := by
    dsimp only [T1, A]
    rw [Complex.re_sum]
    simp_rw [Complex.re_ofReal_mul, hbu_eq, hterm_id]
    rw [Finset.sum_coe_sort s (fun u' ↦ p u' *
      ((star bu ⬝ᵥ ((Kdiag ⊙ Matrix.vecMulVec (CFC.sqrt (B u') *ᵥ z u')
        (star (CFC.sqrt (B u') *ᵥ z u'))) *ᵥ bu)).re -
        N⁻¹ * (star bu ⬝ᵥ ((Kdiag ⊙ B u') *ᵥ bu)).re))]
    simp_rw [mul_sub, Finset.sum_sub_distrib, qn3Stoch_def]
    congr 1
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    dsimp only [B, bu, Kdiag]
    simp_rw [mrcNormalizedChannel_def]
  have hT2_eq : T2.re =
      (∑ u' ∈ s, p u' * (N⁻¹ * (star bu ⬝ᵥ ((Kdiag ⊙ B u') *ᵥ bu)).re)) - qn3DE M C Ψ κ p u := by
    dsimp only [T2, D]
    rw [hbu_eq, Complex.sub_re, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
      dotProduct_sum, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    have hL : (∑ u' ∈ s, N⁻¹ * (star bu ⬝ᵥ (((p u' : ℂ) • (Kdiag ⊙ B u')) *ᵥ bu)).re) =
        ∑ u' ∈ s, p u' * (N⁻¹ * (star bu ⬝ᵥ ((Kdiag ⊙ B u') *ᵥ bu)).re) := by
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      ring
    have hR : ((Complex.ofReal N⁻¹) * (B u * ((Complex.ofReal N⁻¹) •
        ∑ u' ∈ s, (p u' : ℂ) • (Kdiag ⊙ B u'))).trace).re = qn3DE M C Ψ κ p u := by
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum,
        qn3DE_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        show Kdiag ⊙ B u' = clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ Ψ r u')
          from clusterBlockDiag_diagonal_hadamard C κ (fun r ↦ Ψ r u'),
        show B u * clusterBlockDiag C (fun r ↦ diagonalGainMatrix (κ r) M ⊙ Ψ r u') =
          clusterBlockDiag C (fun r ↦ Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψ r u')) from
          (clusterBlockDiag_mul C _ _).symm,
        clusterBlockDiag_trace, Complex.re_sum, div_eq_mul_inv]
      dsimp only [N]; ring
    rw [hL, hR]
  rw [hT1_eq, hT2_eq]; ring

/-- Single-snapshot `L⁴` and `L²` concentration bounds for `qn3Stoch - qn3DE`. -/
theorem qn3_fluctuation_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ Kκ Kp ρ : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef)
    (hΨ_op : ∀ r ∈ C, ∀ u', ‖Ψ r u'‖ ≤ KΨ) (hκ_abs : ∀ r ∈ C, |κ r| ≤ Kκ)
    (hp_nn : ∀ u', 0 ≤ p u') (hp_le : ∀ u', p u' ≤ Kp)
    (hcard : (Fintype.card U : ℝ) ≤ ρ * ((M * C.card : ℕ) : ℝ))
    (hindep : iIndepFun z P)
    (hz : ∀ u', HasLaw (z u') (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ qn3Stoch C (b ω) κ p u - qn3DE M C Ψ κ p u) 4 P ∧
      ∫ ω, (qn3Stoch C (b ω) κ p u - qn3DE M C Ψ κ p u) ^ 4 ∂P ≤
        8 * (24 * (131392 * ρ * (Kp * (Kκ * KΨ ^ 2)) ^ 4 +
            48 * ρ ^ 2 * (Kp * (Kκ * KΨ ^ 2)) ^ 4) +
          131392 * (KΨ * (ρ * Kp * (Kκ * KΨ))) ^ 4) / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (qn3Stoch C (b ω) κ p u - qn3DE M C Ψ κ p u) ^ 2 ∂P ≤
        2 * (Real.sqrt (24 * (131392 * ρ * (Kp * (Kκ * KΨ ^ 2)) ^ 4 +
          48 * ρ ^ 2 * (Kp * (Kκ * KΨ ^ 2)) ^ 4)) + 363 * (KΨ * (ρ * Kp * (Kκ * KΨ))) ^ 2) /
          ((M * C.card : ℕ) : ℝ) := by
  dsimp only
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (mul_pos hM hC.card_pos)
  have hρ : 0 ≤ ρ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hcard) hN_pos
  let s : Finset U := Finset.univ.erase u
  have hus : u ∉ s := Finset.notMem_erase u Finset.univ
  have hcard_s : (s.card : ℝ) ≤ ρ * (Fintype.card (Fin M × ↥C) : ℝ) := by
    rw [card_fin_prod_coe]
    exact le_trans (by exact_mod_cast Finset.card_le_univ s) hcard
  set B : U → Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := fun u' ↦
    clusterBlockDiag C (fun r ↦ Ψ r u')
  have hB_psd (u' : U) : (B u').PosSemidef :=
    clusterBlockDiag_posSemidef C (fun r hr ↦ hΨ_psd r hr u')
  have hB_op (u' : U) : ‖B u'‖ ≤ KΨ :=
    clusterBlockDiag_l2_opNorm_le C hKΨ (fun r hr ↦ hΨ_op r hr u')
  let dK : Fin M × ↥C → ℂ := fun x ↦ (κ x.2.1 : ℂ)
  let Kdiag : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := Matrix.diagonal dK
  have hKdiag_op : ‖Kdiag‖ ≤ Kκ := norm_diagonal_real_le _ hKκ fun x ↦ hκ_abs x.2.1 x.2.2
  let A : ↥s → (Fin M × ↥C → ℂ) → Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ := fun a v ↦
    CFC.sqrt (B a.1) * (Kdiag ⊙ Matrix.vecMulVec (CFC.sqrt (B u) *ᵥ v)
      (star (CFC.sqrt (B u) *ᵥ v))) * CFC.sqrt (B a.1)
  have hA_meas (a : ↥s) : Measurable (A a) := by
    change Measurable fun v (i j : Fin M × ↥C) ↦ A a v i j
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    dsimp only [A]
    simp only [Matrix.mul_apply, Matrix.hadamard_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def]
    fun_prop
  have hA_frob : ∀ a v, @Norm.norm (Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ)
      Matrix.frobeniusSeminormedAddCommGroup.toNorm (A a v) ≤ (Kκ * KΨ ^ 2) * ∑ i, ‖v i‖ ^ 2 :=
    fun a v ↦ frobenius_sqrt_diag_vecMulVec_sqrt_le hKΨ hKκ (hB_psd a.1) (hB_psd u)
      (hB_op a.1) (hB_op u)
      (fun i ↦ by dsimp only [dK]; rw [Complex.norm_real]; exact hκ_abs _ i.2.2) v
  have hz' : ∀ u', HasLaw (z u') (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal (Fintype.card (Fin M × ↥C) : ℝ)⁻¹) • 1)) P := fun u' ↦ by
    rw [card_fin_prod_coe]; exact hz u'
  obtain ⟨hT1_mem, hT1_4, hT1_2⟩ := multiUserSum_fluctuation_pow_four_le hindep hz' hus p
    (fun a _ ↦ hp_nn a) (fun a _ ↦ hp_le a) hKp hρ hcard_s A hA_meas hA_frob
  rw [card_fin_prod_coe] at hT1_mem hT1_4 hT1_2
  set D : Matrix (Fin M × ↥C) (Fin M × ↥C) ℂ :=
    (Complex.ofReal N⁻¹) • ∑ u' ∈ s, (p u' : ℂ) • (Kdiag ⊙ B u')
  have hD_op : ‖D‖ ≤ ρ * Kp * (Kκ * KΨ) := by
    rw [show D = (Complex.ofReal N⁻¹) • _ from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_le : ‖∑ u' ∈ s, (p u' : ℂ) • (Kdiag ⊙ B u')‖ ≤
        (Fintype.card U : ℝ) * (Kp * (Kκ * KΨ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ u' ∈ s, ‖(p u' : ℂ) • (Kdiag ⊙ B u')‖ ≤ Kp * (Kκ * KΨ) := fun u' _ ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp_nn u')]
        have hKB := (l2_opNorm_diagonal_hadamard_le hKκ (fun x ↦ hκ_abs x.2.1 x.2.2) (B u')).trans
          (mul_le_mul_of_nonneg_left (hB_op u') hKκ)
        exact mul_le_mul (hp_le u') hKB (norm_nonneg _) hKp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s)
        (mul_nonneg hKp (mul_nonneg hKκ hKΨ))
    calc
      N⁻¹ * ‖∑ u' ∈ s, (p u' : ℂ) • (Kdiag ⊙ B u')‖
          ≤ N⁻¹ * ((Fintype.card U : ℝ) * (Kp * (Kκ * KΨ))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
      _ ≤ N⁻¹ * ((ρ * N) * (Kp * (Kκ * KΨ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard
              (mul_nonneg hKp (mul_nonneg hKκ hKΨ))) (inv_nonneg.mpr hN_pos.le)
      _ = ρ * Kp * (Kκ * KΨ) := by field_simp [hN_pos.ne']
  obtain ⟨hT2_mem, hT2_4, hT2_2⟩ := quadForm_centered_moments (hB_psd u) hKΨ
    (mul_nonneg (mul_nonneg hρ hKp) (mul_nonneg hKκ hKΨ)) (hB_op u) hD_op (hz' u)
  rw [card_fin_prod_coe] at hT2_mem hT2_4 hT2_2
  let T1 : Ω → ℂ := fun ω ↦ ∑ a : ↥s, (p a.1 : ℂ) *
    (star (z a.1 ω) ⬝ᵥ (A a (z u ω) *ᵥ z a.1 ω) -
      (Complex.ofReal N⁻¹) * (A a (z u ω)).trace)
  let T2 : Ω → ℂ := fun ω ↦
    star (CFC.sqrt (B u) *ᵥ z u ω) ⬝ᵥ (D *ᵥ (CFC.sqrt (B u) *ᵥ z u ω)) -
      (Complex.ofReal N⁻¹) * (B u * D).trace
  have hsplit : ∀ ω, qn3Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u')
      (z u' ω)) κ p u - qn3DE M C Ψ κ p u = (T1 ω).re + (T2 ω).re := fun ω ↦
    qn3_fluctuation_split M C Ψ κ p u (fun u' ↦ z u' ω) hΨ_psd
  simp_rw [hsplit]
  have h1m := memLp_re_of_memLp hT1_mem
  have h2m := memLp_re_of_memLp hT2_mem
  refine ⟨h1m.add h2m,
    (integral_add_pow_four_le h1m h2m ((integral_re_pow_four_le hT1_mem).trans hT1_4)
      ((integral_re_pow_four_le hT2_mem).trans hT2_4)).trans_eq (by ring), ?_⟩
  have h2_bd := integral_add_sq_le (h1m.mono_exponent (by norm_num))
    (h2m.mono_exponent (by norm_num))
    ((integral_re_sq_le (hT1_mem.mono_exponent (by norm_num))).trans hT1_2)
    ((integral_re_sq_le (hT2_mem.mono_exponent (by norm_num))).trans hT2_2)
  exact h2_bd.trans_eq (by ring)

/-- Single-snapshot `L²` concentration bound for `qn4Stoch - qn4DE` via
`HadamardQuarticDE.integral_hadamard_quartic_gap_sq_le_of_opNorm`. -/
theorem qn4_fluctuation_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] (M : ℕ) (C : Finset R)
    (Ψ : R → U → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U)
    (z : U → Ω → Fin M × ↥C → ℂ) {KΨ Kκ Kp : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKκ : 0 ≤ Kκ)
    (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ)
    (hκ_abs : ∀ r ∈ C, |κ r| ≤ Kκ) (hp_nn : 0 ≤ p u) (hp_le : p u ≤ Kp)
    (hz : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    MemLp (fun ω ↦ qn4Stoch C (b ω) κ p u - qn4DE M C Ψ κ p u) 2 P ∧
      ∫ ω, (qn4Stoch C (b ω) κ p u - qn4DE M C Ψ κ p u) ^ 2 ∂P ≤
        20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4 / ((M * C.card : ℕ) : ℝ) ^ 2 ∧
      ∫ ω, (qn4Stoch C (b ω) κ p u - qn4DE M C Ψ κ p u) ^ 2 ∂P ≤
        20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4 / ((M * C.card : ℕ) : ℝ) := by
  classical
  dsimp only
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  have hN_ge1 : (1 : ℝ) ≤ N := by
    dsimp only [N]; exact_mod_cast Nat.succ_le_of_lt (mul_pos hM hC.card_pos)
  set B := clusterBlockDiag C (fun r ↦ Ψ r u)
  let a : Fin M × ↥C → ℝ := fun x ↦ κ x.2.1
  have hB_psd : B.PosSemidef := clusterBlockDiag_posSemidef C hΨ_psd
  have hB_op : ‖B‖ ≤ KΨ := clusterBlockDiag_l2_opNorm_le C hKΨ hΨ_op
  have ha_op : ‖Matrix.diagonal (fun x ↦ (a x : ℂ))‖ ≤ Kκ :=
    norm_diagonal_real_le a hKκ fun x ↦ hκ_abs x.2.1 x.2.2
  have hz' : HasLaw (z u) (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      (((Fintype.card (Fin M × ↥C) : ℝ)⁻¹ : ℂ) • 1)) P := by
    rwa [card_fin_prod_coe, ← Complex.ofReal_inv]
  have hb_law := hasLaw_sqrt_card_smul_sqrt_mulVec hB_psd hz'
  have hmem_gap := memLp_two_hadamard_quartic_gap a B hb_law
  have hsq_gap := integral_hadamard_quartic_gap_sq_le_of_opNorm a hB_psd hb_law ha_op hB_op
  rw [card_fin_prod_coe] at hmem_gap hsq_gap
  have h_eq : ∀ ω, qn4Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u')
      (z u' ω)) κ p u - qn4DE M C Ψ κ p u =
      p u * ((1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
        (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
          (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) := fun ω ↦ by
    have hdiff := hadamard_quartic_vecMulVec_sub_trace_eq a hB_psd (z u ω)
    rw [card_fin_prod_coe] at hdiff
    have hre := congrArg Complex.re hdiff
    rw [Complex.ofReal_re] at hre
    rw [qn4Stoch_def, qn4DE_def, mrcNormalizedChannel_def]
    have htr : ((2 / (N : ℂ) ^ 2) * (B * (Matrix.diagonal (fun x ↦ (a x : ℂ)) ⊙ B)).trace).re =
        (2 / N ^ 2) * ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψ r u)).trace).re := by
      rw [show (2 / (N : ℂ) ^ 2) = ((2 / N ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, trace_clusterBlockDiag_mul_hadamard_diagonalGainMatrix]
    rw [Complex.sub_re, htr] at hre
    have hre' : (star (CFC.sqrt B *ᵥ z u ω) ⬝ᵥ
        ((Matrix.diagonal (fun x ↦ (a x : ℂ)) ⊙
          Matrix.vecMulVec (CFC.sqrt B *ᵥ z u ω) (star (CFC.sqrt B *ᵥ z u ω))) *ᵥ
          (CFC.sqrt B *ᵥ z u ω))).re -
        (2 / N ^ 2) * ∑ r ∈ C, ((Ψ r u * (diagonalGainMatrix (κ r) M ⊙ Ψ r u)).trace).re =
        (1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
          (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
            (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2) := by
      simpa only [card_fin_prod_coe] using hre
    rw [← hre']; ring
  simp_rw [h_eq]
  have hmem_p := hmem_gap.const_mul (p u)
  refine ⟨by simpa only [card_fin_prod_coe] using hmem_p, ?_, ?_⟩
  · have hsq_eq : (fun ω ↦ (p u * ((1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
        (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
          (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2))) ^ 2) =
        fun ω ↦ p u ^ 2 * ((1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
          (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
            (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 := by
      ext ω; ring
    rw [hsq_eq, integral_const_mul]
    have hsq_gap' : ∫ ω, ((1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
        (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
          (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 ∂P ≤
        20 * (Kκ ^ 2 * KΨ ^ 4) / N ^ 2 := by
      simpa only [card_fin_prod_coe] using hsq_gap
    refine (mul_le_mul (pow_le_pow_left₀ hp_nn hp_le 2) hsq_gap'
      (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg Kp)).trans_eq ?_
    ring
  · have hsq_eq : (fun ω ↦ (p u * ((1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
        (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
          (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2))) ^ 2) =
        fun ω ↦ p u ^ 2 * ((1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
          (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
            (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 := by
      ext ω; ring
    rw [hsq_eq, integral_const_mul]
    have hsq_gap' : ∫ ω, ((1 / N ^ 2) * ∑ i : Fin M × ↥C, a i *
        (‖((Real.sqrt (Fintype.card (Fin M × ↥C) : ℝ) : ℂ) •
          (CFC.sqrt B *ᵥ z u ω)) i‖ ^ 4 - 2 * ((B i i).re) ^ 2)) ^ 2 ∂P ≤
        20 * (Kκ ^ 2 * KΨ ^ 4) / N ^ 2 := by
      simpa only [card_fin_prod_coe] using hsq_gap
    have hN2_ge : N ≤ N ^ 2 := by nlinarith
    have hinv_le : (N ^ 2)⁻¹ ≤ N⁻¹ := inv_anti₀ (by linarith) hN2_ge
    refine (mul_le_mul (pow_le_pow_left₀ hp_nn hp_le 2) hsq_gap'
      (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg Kp)).trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      Kp ^ 2 * (20 * (Kκ ^ 2 * KΨ ^ 4) * (N ^ 2)⁻¹)
          = (20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4) * (N ^ 2)⁻¹ := by ring
      _ ≤ (20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4) * N⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)

/-- Combined single-snapshot `L²` concentration bounds for the MRC SIQNR numerator (`sgnlStoch`)
and denominator (`nsStoch + impfStoch + intfStoch + qn1Stoch + qn2Stoch + qn3Stoch + qn4Stoch`),
along with uniform deterministic upper bounds on `sgnlDE` and the DE denominator. -/
theorem mrc_num_den_l2_bounds {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (p : U → ℝ) (u : U) (z : U → Ω → Fin M × ↥C → ℂ)
    {KΨ KΨt Kn Kκ Kp ρ : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef) (hΨ_op : ∀ r ∈ C, ∀ u', ‖Ψ r u'‖ ≤ KΨ)
    (hΨt_op : ∀ r ∈ C, ∀ u', ‖Ψtilde r u'‖ ≤ KΨt) (hN_op : ∀ r ∈ C, ‖noiseCov r‖ ≤ Kn)
    (hκ_abs : ∀ r ∈ C, |κ r| ≤ Kκ) (hp_nn : ∀ u', 0 ≤ p u') (hp_le : ∀ u', p u' ≤ Kp)
    (hcard : (Fintype.card U : ℝ) ≤ ρ * ((M * C.card : ℕ) : ℝ))
    (hindep : iIndepFun z P)
    (hz : ∀ u', HasLaw (z u') (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
    let denStoch : Ω → ℝ := fun ω ↦ nsStoch M C (b ω) noiseCov u +
      impfStoch M C (b ω) Ψtilde p u + intfStoch C (b ω) p u +
      qn1Stoch M C (b ω) κ noiseCov u + qn2Stoch M C (b ω) Ψtilde κ p u +
      qn3Stoch C (b ω) κ p u + qn4Stoch C (b ω) κ p u
    let denDE : ℝ := nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u +
      intfDE M C Ψ p u + qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u +
      qn3DE M C Ψ κ p u + qn4DE M C Ψ κ p u
    let Cnum : ℝ := 265688 * Kp ^ 2 * KΨ ^ 4
    let Cden : ℝ := 7 * (363 * (KΨ * Kn) ^ 2 + 363 * (KΨ * (ρ * Kp * KΨt)) ^ 2 +
      2 * (Real.sqrt (24 * (131392 * ρ * (Kp * KΨ ^ 2) ^ 4 +
        48 * ρ ^ 2 * (Kp * KΨ ^ 2) ^ 4)) + 363 * (KΨ * (ρ * Kp * KΨ)) ^ 2) +
      363 * (KΨ * (Kκ * Kn)) ^ 2 + 363 * (KΨ * (ρ * Kp * (Kκ * KΨt))) ^ 2 +
      2 * (Real.sqrt (24 * (131392 * ρ * (Kp * (Kκ * KΨ ^ 2)) ^ 4 +
        48 * ρ ^ 2 * (Kp * (Kκ * KΨ ^ 2)) ^ 4)) +
        363 * (KΨ * (ρ * Kp * (Kκ * KΨ))) ^ 2) +
      20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4)
    MemLp (fun ω ↦ sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) 2 P ∧
      ∫ ω, (sgnlStoch C (b ω) p u - sgnlDE M C Ψ p u) ^ 2 ∂P ≤
        Cnum / ((M * C.card : ℕ) : ℝ) ∧
      MemLp (fun ω ↦ denStoch ω - denDE) 2 P ∧
      ∫ ω, (denStoch ω - denDE) ^ 2 ∂P ≤ Cden / ((M * C.card : ℕ) : ℝ) ∧
      sgnlDE M C Ψ p u ≤ Kp * KΨ ^ 2 := by
  classical
  dsimp only
  set N : ℝ := ((M * C.card : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (mul_pos hM hC.card_pos)
  obtain ⟨hsgnl_m, hsgnl_2⟩ := sgnl_fluctuation_l2 M C Ψ p u z hM hC hKΨ
    (fun r hr ↦ hΨ_psd r hr u) (fun r hr ↦ hΨ_op r hr u) (hp_nn u) (hp_le u) (hz u)
  obtain ⟨hns_m, _, hns_2⟩ := ns_fluctuation_bounds M C Ψ noiseCov u z hM hC hKΨ hKn
    (fun r hr ↦ hΨ_psd r hr u) (fun r hr ↦ hΨ_op r hr u) hN_op (hz u)
  obtain ⟨himpf_m, _, himpf_2⟩ := impf_fluctuation_bounds M C Ψ Ψtilde p u z hM hC hKΨ hKΨt hKp
    (fun r hr ↦ hΨ_psd r hr u) (fun r hr ↦ hΨ_op r hr u) hΨt_op hp_nn hp_le hcard (hz u)
  obtain ⟨hintf_m, _, hintf_2⟩ := intf_fluctuation_bounds M C Ψ p u z hM hC hKΨ hKp
    hΨ_psd hΨ_op hp_nn hp_le hcard hindep hz
  obtain ⟨hqn1_m, _, hqn1_2⟩ := qn1_fluctuation_bounds M C Ψ κ noiseCov u z hM hC hKΨ hKκ hKn
    (fun r hr ↦ hΨ_psd r hr u) (fun r hr ↦ hΨ_op r hr u) hκ_abs hN_op (hz u)
  obtain ⟨hqn2_m, _, hqn2_2⟩ := qn2_fluctuation_bounds M C Ψ Ψtilde κ p u z hM hC hKΨ hKΨt hKκ
    hKp (fun r hr ↦ hΨ_psd r hr u) (fun r hr ↦ hΨ_op r hr u) hΨt_op hκ_abs hp_nn hp_le hcard
    (hz u)
  obtain ⟨hqn3_m, _, hqn3_2⟩ := qn3_fluctuation_bounds M C Ψ κ p u z hM hC hKΨ hKκ hKp
    hΨ_psd hΨ_op hκ_abs hp_nn hp_le hcard hindep hz
  obtain ⟨hqn4_m, _, hqn4_2⟩ := qn4_fluctuation_bounds M C Ψ κ p u z hM hC hKΨ hKκ
    (fun r hr ↦ hΨ_psd r hr u) (fun r hr ↦ hΨ_op r hr u) hκ_abs (hp_nn u) (hp_le u) (hz u)
  obtain ⟨hden_mem, hden_2⟩ := integral_sum7_sq_le
    (hns_m.mono_exponent (by norm_num)) (himpf_m.mono_exponent (by norm_num))
    (hintf_m.mono_exponent (by norm_num)) (hqn1_m.mono_exponent (by norm_num))
    (hqn2_m.mono_exponent (by norm_num)) (hqn3_m.mono_exponent (by norm_num))
    hqn4_m hns_2 himpf_2 hintf_2 hqn1_2 hqn2_2 hqn3_2 hqn4_2
  have hden_eq : ∀ ω,
      (nsStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) noiseCov u -
        nsDE M C Ψ noiseCov u) +
      (impfStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) Ψtilde p u -
        impfDE M C Ψ Ψtilde p u) +
      (intfStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) p u -
        intfDE M C Ψ p u) +
      (qn1Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ noiseCov u -
        qn1DE M C Ψ κ noiseCov u) +
      (qn2Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) Ψtilde κ p u -
        qn2DE M C Ψ Ψtilde κ p u) +
      (qn3Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u -
        qn3DE M C Ψ κ p u) +
      (qn4Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u -
        qn4DE M C Ψ κ p u) =
      (nsStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) noiseCov u +
        impfStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω))
          Ψtilde p u +
        intfStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) p u +
        qn1Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ noiseCov u +
        qn2Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω))
          Ψtilde κ p u +
        qn3Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u +
        qn4Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u) -
      (nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u +
        qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u + qn3DE M C Ψ κ p u +
        qn4DE M C Ψ κ p u) := fun ω ↦ by ring
  dsimp only at hden_mem hden_2
  simp_rw [hden_eq] at hden_mem hden_2
  have hden_2' : ∫ ω,
      ((nsStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) noiseCov u +
          impfStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω))
            Ψtilde p u +
          intfStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) p u +
          qn1Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ noiseCov u +
          qn2Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω))
            Ψtilde κ p u +
          qn3Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u +
          qn4Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u) -
        (nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u +
          qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u + qn3DE M C Ψ κ p u +
          qn4DE M C Ψ κ p u)) ^ 2 ∂P ≤
      7 * (363 * (KΨ * Kn) ^ 2 + 363 * (KΨ * (ρ * Kp * KΨt)) ^ 2 +
        2 * (Real.sqrt (24 * (131392 * ρ * (Kp * KΨ ^ 2) ^ 4 +
          48 * ρ ^ 2 * (Kp * KΨ ^ 2) ^ 4)) + 363 * (KΨ * (ρ * Kp * KΨ)) ^ 2) +
        363 * (KΨ * (Kκ * Kn)) ^ 2 + 363 * (KΨ * (ρ * Kp * (Kκ * KΨt))) ^ 2 +
        2 * (Real.sqrt (24 * (131392 * ρ * (Kp * (Kκ * KΨ ^ 2)) ^ 4 +
          48 * ρ ^ 2 * (Kp * (Kκ * KΨ ^ 2)) ^ 4)) +
          363 * (KΨ * (ρ * Kp * (Kκ * KΨ))) ^ 2) +
        20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4) / N := by
    refine hden_2.trans_eq ?_
    dsimp only [N]
    ring
  have hsgnl_ub : sgnlDE M C Ψ p u ≤ Kp * KΨ ^ 2 := by
    set B := clusterBlockDiag C (fun r ↦ Ψ r u)
    have hB_psd : B.PosSemidef := clusterBlockDiag_posSemidef C fun r hr ↦ hΨ_psd r hr u
    have hB_op : ‖B‖ ≤ KΨ := clusterBlockDiag_l2_opNorm_le C hKΨ fun r hr ↦ hΨ_op r hr u
    have htr := abs_normalized_re_trace_mul_le B (1 : Matrix (Fin M × ↥C) _ ℂ) hB_op
      Matrix.l2_opNorm_one_le
    rw [card_fin_prod_coe, Matrix.mul_one, mul_one, show B.trace = ∑ r ∈ C, (Ψ r u).trace from
      clusterBlockDiag_trace C _, Complex.re_sum] at htr
    have htr_nn : 0 ≤ N⁻¹ * ∑ r ∈ C, ((Ψ r u).trace).re :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun r hr ↦ trace_re_nonneg_of_posSemidef (hΨ_psd r hr u))
    have htr_le : N⁻¹ * ∑ r ∈ C, ((Ψ r u).trace).re ≤ KΨ := by
      dsimp only [N]
      exact (le_abs_self _).trans htr
    rw [sgnlDE_def, show (p u / ((M * C.card : ℕ) : ℝ) ^ 2) * (∑ r ∈ C, ((Ψ r u).trace).re) ^ 2 =
        p u * (N⁻¹ * ∑ r ∈ C, ((Ψ r u).trace).re) ^ 2 by dsimp only [N]; ring]
    exact mul_le_mul (hp_le u) (pow_le_pow_left₀ htr_nn htr_le 2) (sq_nonneg _) hKp
  exact ⟨hsgnl_m, hsgnl_2, hden_mem, hden_2', hsgnl_ub⟩

end SingleSnapshotBounds

end Papers.arxiv_2610_04776

