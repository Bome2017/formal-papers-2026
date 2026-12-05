module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CompactAbelianMercer
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_05967.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Spectral Bounds on the Population KRR Lebesgue Constant and Fourier Diagonalization

Spectral theory of the population KRR Lebesgue constant `lebesgueConst` in `arXiv:2605.05967v1`:
`L¹` kernel duality (`lem:lebegen`), effective-dimension bound (`thm:boundlebe`), logarithmic
spectral Lebesgue growth (`ass:spectrallebesgue`) for the 1D real Fourier basis, periodic Fourier
Mercer diagonalization on `[-1, 1]^m` (`thm:boch`) with a discontinuous counterexample, Abel
finite-difference bounds (`thm:lebker`), and monotone-spectrum bounds (`lem:trace_eigen`,
`cor:loglam`), all under standard Lean axioms.

## Source correspondence & formalization notes
- `main.tex`: `\label{lem:lebegen}`, `\label{cor:loglam}`.
- `\label{thm:boch}` (`main.tex:425-428`): Fourier Mercer diagonalization of `k(x, y) = K₀(x - y)`
  requires continuity of `K₀` (and `1 ≤ m` for `ℕ`-indexed bases);
  `not_fourierMercer_of_discontinuous_periodic` gives a discontinuous `2`-periodic counterexample.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_05967

open Filter Finset Matrix MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. L² Integral Kernel of Population KRR and Lebesgue Constant Duality -/
section LebesgueRepresentation

private lemma nonempty_of_isProb {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] : Nonempty X := not_isEmpty_iff.mp fun h ↦ by
  simpa [Set.univ_eq_empty_iff.mpr h] using (measure_univ : D Set.univ = 1)

/-- Cauchy-Schwarz `L¹ ≤ L²` norm inequality on a probability space. -/
theorem integral_abs_le_l2Norm {X : Type*} [MeasurableSpace X] {D : Measure X}
    [IsProbabilityMeasure D] (u : Lp ℝ 2 D) : ∫ y, |u y| ∂D ≤ ‖u‖ := by
  have h1 : MemLp (fun _ : X ↦ (1 : ℝ)) 2 D := memLp_const 1
  have hu : MemLp (fun y ↦ |u y|) 2 D := (Lp.memLp u).abs
  have heq : ∫ y, |u y| ∂D = ⟪hu.toLp (fun y ↦ |u y|), h1.toLp (fun _ ↦ 1)⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, h1.coeFn_toLp] with y hy h1y
    rw [RCLike.inner_apply, conj_trivial, h1y, hy, one_mul]
  have hno : ‖h1.toLp (fun _ ↦ 1)‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) (by norm_num) (NeZero.ne D)]; simp
  have hna : ‖hu.toLp (fun y ↦ |u y|)‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]; exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      hu.aestronglyMeasurable (Lp.aestronglyMeasurable u) (.of_forall fun _ ↦ by simp))
  exact heq.symm ▸ (real_inner_le_norm _ _).trans
    (by simpa [hna] using mul_le_mul_of_nonneg_left hno (norm_nonneg u))
section MercerKernelLp
variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}

/-- Every Mercer eigenfunction belongs to `L²(D)`. -/
theorem memLp_mercerEigenfun (M : MercerDecomposition k D) (i : ℕ) :
    MemLp (M.eigenfun i) 2 D :=
  (memLp_two_iff_integrable_sq (M.measurable_eigenfun i).aestronglyMeasurable).mpr <| by
    rw [show (fun x ↦ M.eigenfun i x ^ 2) = fun x ↦ M.eigenfun i x * M.eigenfun i x by ext; ring]
    by_contra hni; have h1 := M.orthonormal_eigenfun i i; rw [integral_undef hni] at h1; simp at h1

/-- The `i`-th Mercer eigenfunction embedded into `Lp ℝ 2 D`. -/
def mercerEigenfunLp (M : MercerDecomposition k D) (i : ℕ) : Lp ℝ 2 D :=
  (memLp_mercerEigenfun M i).toLp (M.eigenfun i)
/-- Almost-everywhere agreement of `mercerEigenfunLp M i` with `M.eigenfun i`. -/
theorem coeFn_mercerEigenfunLp (M : MercerDecomposition k D) (i : ℕ) :
    (mercerEigenfunLp M i : X → ℝ) =ᵐ[D] M.eigenfun i := (memLp_mercerEigenfun M i).coeFn_toLp
/-- The family `mercerEigenfunLp M` is orthonormal in `Lp ℝ 2 D`. -/
theorem orthonormal_mercerEigenfunLp (M : MercerDecomposition k D) :
    Orthonormal ℝ (mercerEigenfunLp M) := by
  rw [orthonormal_iff_ite]; intro i j; rw [L2.inner_def, integral_congr_ae (by
    filter_upwards [coeFn_mercerEigenfunLp M i, coeFn_mercerEigenfunLp M j] with x hi hj
    rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]), M.orthonormal_eigenfun i j]

/-- Regularized population KRR kernel slice `y ↦ ∑' i, (μ_i φ_i(x) / (τ + μ_i)) φ_i(y)`. -/
def popKRRKernelLp (M : MercerDecomposition k D) (tau : ℝ) (x : X) : Lp ℝ 2 D :=
  ∑' i : ℕ, (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) • mercerEigenfunLp M i
/-- Definitional expansion of `popKRRKernelLp`. -/
lemma popKRRKernelLp_def (M : MercerDecomposition k D) (tau : ℝ) (x : X) :
    popKRRKernelLp M tau x = ∑' i : ℕ,
      (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) • mercerEigenfunLp M i := by rfl

private lemma summable_popKRRKernelCoeff_sq (M : MercerDecomposition k D) {tau : ℝ}
    (htau : 0 < tau) (x : X) :
    Summable (fun i : ℕ ↦ (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) ^ 2) ∧
      (∑' i : ℕ, (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) ^ 2) ≤ k x x / tau := by
  have ht (i : ℕ) : (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) ^ 2 ≤
      (1 / tau) * (M.eigenval i * M.eigenfun i x * M.eigenfun i x) := by
    have hμ := M.eigenval_nonneg i; have hd : 0 < tau + M.eigenval i := by linarith
    have h1 : M.eigenval i / (tau + M.eigenval i) ^ 2 ≤ 1 / tau := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hd) htau]; nlinarith [sq_nonneg (M.eigenval i)]
    rw [show (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) ^ 2 = (M.eigenval i /
      (tau + M.eigenval i) ^ 2) * (M.eigenval i * M.eigenfun i x * M.eigenfun i x) by
      field_simp [hd.ne']]
    exact mul_le_mul_of_nonneg_right h1 (by rw [mul_assoc, ← sq]; positivity)
  have hdom := (M.hasSum_kernel x x).summable.mul_left (1 / tau)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ht hdom
  exact ⟨hs, (hs.tsum_le_tsum ht hdom).trans_eq
    (by rw [tsum_mul_left, (M.hasSum_kernel x x).tsum_eq, one_div_mul_eq_div])⟩

private lemma memℓp_popKRRKernelCoeff (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (x : X) : Memℓp (fun i : ℕ ↦ M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) 2 :=
  memℓp_gen <| by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    using (summable_popKRRKernelCoeff_sq M htau x).1

/-- Unconditional `L²(D)` series convergence for `popKRRKernelLp M tau x` when `tau > 0`. -/
theorem hasSum_popKRRKernelLp (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau) (x : X) :
    HasSum (fun i : ℕ ↦ (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) •
      mercerEigenfunLp M i) (popKRRKernelLp M tau x) :=
  ((orthonormal_mercerEigenfunLp M).orthogonalFamily.summable_of_lp
    ⟨_, memℓp_popKRRKernelCoeff M htau x⟩).hasSum

/-- Squared `L²(D)` norm identity for `popKRRKernelLp M tau x`. -/
theorem norm_popKRRKernelLp_sq_eq (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (x : X) : ‖popKRRKernelLp M tau x‖ ^ 2 =
      ∑' i : ℕ, (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) ^ 2 := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨_, memℓp_popKRRKernelCoeff M htau x⟩
  have hlin := (orthonormal_mercerEigenfunLp M).orthogonalFamily.linearIsometry.norm_map c
  rw [OrthogonalFamily.linearIsometry_apply] at hlin
  change ‖popKRRKernelLp M tau x‖ = ‖c‖ at hlin
  rw [hlin, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun i ↦ by change c.1 i * c.1 i = _; simp [c, sq]

/-- Squared `L²(D)` norm upper bound `‖popKRRKernelLp M tau x‖ ^ 2 ≤ k x x / tau`. -/
theorem norm_popKRRKernelLp_sq_le (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (x : X) : ‖popKRRKernelLp M tau x‖ ^ 2 ≤ k x x / tau :=
  (norm_popKRRKernelLp_sq_eq M htau x).trans_le (summable_popKRRKernelCoeff_sq M htau x).2
end MercerKernelLp
section ProbabilitySpace
variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X} [IsProbabilityMeasure D]

/-- Integral representation `popKRR M tau g x = ∫ y, popKRRKernelLp M tau x y * g y ∂D`. -/
theorem popKRR_eq_integral_popKRRKernelLp (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : BddAbove (Set.range fun y ↦ |g y|)) (x : X) :
    popKRR M tau g x = ∫ y, popKRRKernelLp M tau x y * g y ∂D := by
  have hg_memLp : MemLp g 2 D := MemLp.of_bound hg_meas.aestronglyMeasurable (supNorm g)
    (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact abs_le_supNorm hg_bdd y)
  let gLp := hg_memLp.toLp g
  have h_in : HasSum (fun i : ℕ ↦ (M.eigenval i * (∫ z, M.eigenfun i z * g z ∂D) /
      (tau + M.eigenval i)) * M.eigenfun i x) ⟪gLp, popKRRKernelLp M tau x⟫_ℝ := by
    refine ((hasSum_popKRRKernelLp M htau x).map (innerSL ℝ gLp)
      (innerSL ℝ gLp).continuous).congr_fun fun i ↦ ?_
    change _ = ⟪gLp, (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) •
      mercerEigenfunLp M i⟫_ℝ
    have hint : ∫ z, ⟪gLp z, mercerEigenfunLp M i z⟫_ℝ ∂D = ∫ z, M.eigenfun i z * g z ∂D :=
      integral_congr_ae <| by
        filter_upwards [coeFn_mercerEigenfunLp M i, hg_memLp.coeFn_toLp] with z hi hg
        rw [RCLike.inner_apply, conj_trivial, hi, hg]
    rw [inner_smul_right, L2.inner_def, hint]; ring
  rw [popKRR_def, h_in.tsum_eq, L2.inner_def]
  exact integral_congr_ae <| hg_memLp.coeFn_toLp.mono fun y hy ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]

private lemma abs_popKRR_le_l1Norm_mul_supNorm (M : MercerDecomposition k D) {tau : ℝ}
    (htau : 0 < tau) {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : BddAbove (Set.range fun y ↦ |g y|)) (x : X) :
    |popKRR M tau g x| ≤ (∫ y, |popKRRKernelLp M tau x y| ∂D) * supNorm g := by
  rw [popKRR_eq_integral_popKRRKernelLp M htau hg_meas hg_bdd x]
  have hK := ((Lp.memLp (popKRRKernelLp M tau x)).integrable one_le_two).norm
  have hle (y : X) : |popKRRKernelLp M tau x y * g y| ≤ |popKRRKernelLp M tau x y| * supNorm g :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (abs_le_supNorm hg_bdd y) (abs_nonneg _))
  exact abs_integral_le_integral_abs.trans ((integral_mono ((hK.mul_const _).mono'
    ((Lp.aestronglyMeasurable _).mul hg_meas.aestronglyMeasurable).norm
    (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hle y))
    (hK.mul_const _) hle).trans_eq (integral_mul_const _ _))

private lemma lebesgueConst_quot_le_sSup (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (hBdd : BddAbove (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D))
    (g : {g : X → ℝ // Measurable g ∧ BddAbove (Set.range fun x ↦ |g x|) ∧ supNorm g ≠ 0}) :
    supNorm (popKRR M tau g.1) / supNorm g.1 ≤
      sSup (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D) := by
  have : Nonempty X := nonempty_of_isProb D
  rw [div_le_iff₀ (lt_of_le_of_ne (supNorm_nonneg g.1) (Ne.symm g.2.2.2))]
  exact supNorm_le fun x ↦ (abs_popKRR_le_l1Norm_mul_supNorm M htau g.2.1 g.2.2.1 x).trans
    (mul_le_mul_of_nonneg_right (le_csSup hBdd ⟨x, rfl⟩) (supNorm_nonneg g.1))

/-- Boundedness of `L¹(D)` kernel norms implies boundedness of `|popKRR M tau g|`. -/
theorem bddAbove_popKRR_range (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (hBdd : BddAbove (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D))
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : BddAbove (Set.range fun y ↦ |g y|)) :
    BddAbove (Set.range fun x ↦ |popKRR M tau g x|) := by
  obtain ⟨B, hB⟩ := hBdd; refine ⟨max B 0 * supNorm g, ?_⟩; rintro _ ⟨x, rfl⟩
  exact (abs_popKRR_le_l1Norm_mul_supNorm M htau hg_meas hg_bdd x).trans
    (mul_le_mul_of_nonneg_right ((hB ⟨x, rfl⟩).trans (le_max_left B 0)) (supNorm_nonneg g))

/-- Boundedness of `L¹(D)` kernel norms implies `BddAbove` of the `lebesgueConst` quotients. -/
theorem bddAbove_lebesgueConst_range_of_l1Norm (M : MercerDecomposition k D) {tau : ℝ}
    (htau : 0 < tau)
    (hBdd : BddAbove (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D)) :
    BddAbove (Set.range fun g : {g : X → ℝ // Measurable g ∧
      BddAbove (Set.range fun x ↦ |g x|) ∧ supNorm g ≠ 0} ↦
      supNorm (popKRR M tau g.1) / supNorm g.1) :=
  ⟨_, by rintro _ ⟨g, rfl⟩; exact lebesgueConst_quot_le_sSup M htau hBdd g⟩

/-- Any upper bound on `x ↦ k x x` implies boundedness of `L¹(D)` norms of `popKRRKernelLp`. -/
theorem bddAbove_l1Norm_popKRRKernelLp_of_bddAbove_diag (M : MercerDecomposition k D) {tau : ℝ}
    (htau : 0 < tau) (hDiag : BddAbove (Set.range fun x : X ↦ k x x)) :
    BddAbove (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D) := by
  obtain ⟨B, hB⟩ := hDiag; refine ⟨Real.sqrt (max B 0 / tau), ?_⟩; rintro _ ⟨x, rfl⟩
  refine (integral_abs_le_l2Norm _).trans ?_; rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((norm_popKRRKernelLp_sq_le M htau x).trans
    (div_le_div_of_nonneg_right ((hB ⟨x, rfl⟩).trans (le_max_left B 0)) htau.le))

/-- Exact `L¹(D)` integral-kernel duality formula for `lebesgueConst`. -/
theorem lebesgueConst_eq_sSup_l1Norm (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau)
    (hBdd : BddAbove (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D)) :
    lebesgueConst M tau = sSup (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D) := by
  have : Nonempty X := nonempty_of_isProb D
  refine le_antisymm (Real.sSup_le
      (by rintro _ ⟨g, rfl⟩; exact lebesgueConst_quot_le_sSup M htau hBdd g)
      (Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ integral_nonneg fun _ ↦ abs_nonneg _))
    (csSup_le (Set.range_nonempty _) fun _ ⟨x₀, hx₀⟩ ↦ hx₀ ▸ ?_)
  have hm := (Lp.aestronglyMeasurable (popKRRKernelLp M tau x₀)).aemeasurable
  let g₀ : X → ℝ := fun y ↦ if 0 ≤ hm.mk (popKRRKernelLp M tau x₀) y then 1 else -1
  have hg_m : Measurable g₀ :=
    Measurable.ite (measurableSet_Ici.preimage hm.measurable_mk) measurable_const measurable_const
  have hg_a (y : X) : |g₀ y| = 1 := by dsimp only [g₀]; split_ifs <;> norm_num
  have hg_b : BddAbove (Set.range fun y ↦ |g₀ y|) := ⟨1, by rintro _ ⟨y, rfl⟩; exact (hg_a y).le⟩
  have hg_s : supNorm g₀ = 1 := le_antisymm (supNorm_le fun y ↦ (hg_a y).le)
    (by simpa [hg_a (Classical.arbitrary X)] using abs_le_supNorm hg_b (Classical.arbitrary X))
  have hpop : popKRR M tau g₀ x₀ = ∫ y, |popKRRKernelLp M tau x₀ y| ∂D := by
    rw [popKRR_eq_integral_popKRRKernelLp M htau hg_m hg_b x₀]
    refine integral_congr_ae (hm.ae_eq_mk.mono fun y hy ↦ ?_)
    dsimp only [g₀]; rw [hy]; split_ifs with hnn <;>
      [rw [mul_one, abs_of_nonneg hnn]; (push Not at hnn; rw [mul_neg_one, abs_of_neg hnn])]
  calc (∫ y, |popKRRKernelLp M tau x₀ y| ∂D) = popKRR M tau g₀ x₀ := hpop.symm
    _ ≤ supNorm (popKRR M tau g₀) / supNorm g₀ := by
        rw [hg_s, div_one]; exact (le_abs_self _).trans
          (abs_le_supNorm (bddAbove_popKRR_range M htau hBdd hg_m hg_b) x₀)
    _ ≤ lebesgueConst M tau := le_csSup (bddAbove_lebesgueConst_range_of_l1Norm M htau hBdd)
        ⟨⟨g₀, hg_m, hg_b, by rw [hg_s]; exact one_ne_zero⟩, rfl⟩

/-- Upper bound `lebesgueConst M tau ≤ B` from uniform `L¹` bounds on `popKRRKernelLp`. -/
theorem lebesgueConst_le_of_l1Norm_le (M : MercerDecomposition k D) {tau B : ℝ}
    (htau : 0 < tau) (hl1 : ∀ x : X, ∫ y, |popKRRKernelLp M tau x y| ∂D ≤ B) :
    lebesgueConst M tau ≤ B := by
  have : Nonempty X := nonempty_of_isProb D
  rw [lebesgueConst_eq_sSup_l1Norm M htau ⟨_, by rintro _ ⟨x, rfl⟩; exact hl1 x⟩]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hl1 x)

/-- Bound `lebesgueConst M tau ≤ C * √(effectiveDim M tau)` for uniformly bounded
eigenfunctions. -/
theorem lebesgueConst_le_mul_sqrt_effectiveDim (M : MercerDecomposition k D) {tau C : ℝ}
    (htau : 0 < tau) (hφ : ∀ i x, |M.eigenfun i x| ≤ C) :
    lebesgueConst M tau ≤ C * Real.sqrt (effectiveDim M tau) := by
  have : Nonempty X := nonempty_of_isProb D
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0 (Classical.arbitrary X))
  refine lebesgueConst_le_of_l1Norm_le M htau fun x ↦ (integral_abs_le_l2Norm _).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  refine Real.sqrt_le_sqrt ?_; rw [norm_popKRRKernelLp_sq_eq M htau x, effectiveDim_def,
    ← tsum_mul_left]
  refine (summable_popKRRKernelCoeff_sq M htau x).1.tsum_le_tsum (fun i ↦ ?_)
    ((summable_effectiveDim_term M htau).mul_left (C ^ 2))
  have hd : 0 < tau + M.eigenval i := by linarith [M.eigenval_nonneg i]
  have hdn := div_nonneg (M.eigenval_nonneg i) hd.le
  rw [show (M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)) ^ 2 = M.eigenfun i x ^ 2 *
    ((M.eigenval i / (tau + M.eigenval i)) * (M.eigenval i / (tau + M.eigenval i))) by ring]
  exact (mul_le_mul (sq_le_sq.mpr (by rw [abs_of_nonneg hC]; exact hφ i x))
    (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) hd.le) hdn)
    (mul_nonneg hdn hdn) (sq_nonneg C)).trans_eq (by ring)

/-- Bound `lebesgueConst M tau ≤ √(effectiveDim M tau)` when eigenfunctions satisfy `|φ| ≤ 1`. -/
theorem lebesgueConst_le_sqrt_effectiveDim (M : MercerDecomposition k D) {tau : ℝ}
    (htau : 0 < tau) (hφ : ∀ i x, |M.eigenfun i x| ≤ 1) :
    lebesgueConst M tau ≤ Real.sqrt (effectiveDim M tau) := by
  simpa using lebesgueConst_le_mul_sqrt_effectiveDim M htau hφ
end ProbabilitySpace
/-- Exact `L¹(D)` representation of `lebesgueConst` for any stationary bounded kernel. -/
theorem lebesgueConst_eq_sSup_l1Norm_of_stationaryBounded {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {k : X → X → ℝ} {κ : ℝ} {D : Measure X}
    [IsProbabilityMeasure D] (hk : IsStationaryBoundedKernel k κ) (M : MercerDecomposition k D)
    {tau : ℝ} (htau : 0 < tau) :
    lebesgueConst M tau = sSup (Set.range fun x : X ↦ ∫ y, |popKRRKernelLp M tau x y| ∂D) :=
  lebesgueConst_eq_sSup_l1Norm M htau (bddAbove_l1Norm_popKRRKernelLp_of_bddAbove_diag M htau
    ⟨κ, fun _ ⟨x, hx⟩ ↦ hx ▸ hk.diag_le x⟩)
end LebesgueRepresentation
/-! ### 2. Spectral Lebesgue Growth and the 1D Real Fourier Basis -/
section SpectralLebesgueAndFourier1D
section GeneralGrowth
variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}

/-- Spectral Lebesgue partial-sum supremum `B_i = sup_x ∫ y, |∑_{j ≤ i} φ_j(x) φ_j(y)| dD(y)`. -/
def spectralLebesgueSeq (M : MercerDecomposition k D) (i : ℕ) : ℝ := sSup (Set.range fun x : X ↦
  ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D)
/-- Definitional expansion of `spectralLebesgueSeq`. -/
lemma spectralLebesgueSeq_def (M : MercerDecomposition k D) (i : ℕ) : spectralLebesgueSeq M i =
    sSup (Set.range fun x : X ↦
      ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D) := by rfl
/-- Every entry of `spectralLebesgueSeq M` is nonnegative. -/
theorem spectralLebesgueSeq_nonneg (M : MercerDecomposition k D) (i : ℕ) :
    0 ≤ spectralLebesgueSeq M i :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ integral_nonneg fun _ ↦ abs_nonneg _
/-- Pointwise `L¹(D)` partial-sum bound by `spectralLebesgueSeq M i` when bounded above. -/
theorem integral_abs_sum_eigenfun_le_spectralLebesgueSeq (M : MercerDecomposition k D) {i : ℕ}
    (hBdd : BddAbove (Set.range fun x : X ↦
      ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D)) (x : X) :
    (∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D) ≤
      spectralLebesgueSeq M i := le_csSup hBdd ⟨x, rfl⟩
/-- Congruence of `spectralLebesgueSeq` under equal eigenfunctions. -/
theorem spectralLebesgueSeq_congr_eigenfun {k₂ : X → X → ℝ} (M₁ : MercerDecomposition k D)
    (M₂ : MercerDecomposition k₂ D) (hφ : M₁.eigenfun = M₂.eigenfun) (i : ℕ) :
    spectralLebesgueSeq M₁ i = spectralLebesgueSeq M₂ i := by
  simp only [spectralLebesgueSeq_def, hφ]

/-- Logarithmic spectral Lebesgue growth `spectralLebesgueSeq M i ≤ C_B * log (e + i + 1)`. -/
def HasLogSpectralLebesgueGrowth (M : MercerDecomposition k D) (C_B : ℝ) : Prop :=
  0 < C_B ∧ (∀ i : ℕ, BddAbove (Set.range fun x : X ↦
      ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D)) ∧
    ∀ i : ℕ, spectralLebesgueSeq M i ≤ C_B * Real.log (Real.exp 1 + (i + 1 : ℝ))
/-- Definitional expansion of `HasLogSpectralLebesgueGrowth`. -/
lemma hasLogSpectralLebesgueGrowth_def (M : MercerDecomposition k D) (C_B : ℝ) :
    HasLogSpectralLebesgueGrowth M C_B ↔ 0 < C_B ∧
      (∀ i : ℕ, BddAbove (Set.range fun x : X ↦
        ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D)) ∧
      ∀ i : ℕ, spectralLebesgueSeq M i ≤ C_B * Real.log (Real.exp 1 + (i + 1 : ℝ)) := by rfl
/-- Simp unfolding equivalence for `HasLogSpectralLebesgueGrowth`. -/
@[simp, grind =] lemma hasLogSpectralLebesgueGrowth_iff (M : MercerDecomposition k D) (C_B : ℝ) :
    HasLogSpectralLebesgueGrowth M C_B ↔ 0 < C_B ∧
      (∀ i : ℕ, BddAbove (Set.range fun x : X ↦
        ∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D)) ∧
      ∀ i : ℕ, spectralLebesgueSeq M i ≤ C_B * Real.log (Real.exp 1 + (i + 1 : ℝ)) := by rfl

/-- Uniform lower bound `1 ≤ log (e + i + 1)` for every `i : ℕ`. -/
theorem one_le_log_exp_one_add_nat (i : ℕ) : 1 ≤ Real.log (Real.exp 1 + (i + 1 : ℝ)) :=
  (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (by positivity)))

/-- Pointwise characterization of `HasLogSpectralLebesgueGrowth`. -/
theorem hasLogSpectralLebesgueGrowth_iff_forall_le (M : MercerDecomposition k D) (C_B : ℝ) :
    HasLogSpectralLebesgueGrowth M C_B ↔ 0 < C_B ∧ ∀ i : ℕ, ∀ x : X,
      (∫ y, |∑ j ∈ Finset.range (i + 1), M.eigenfun j x * M.eigenfun j y| ∂D) ≤
        C_B * Real.log (Real.exp 1 + (i + 1 : ℝ)) :=
  ⟨fun ⟨hC, hB, hle⟩ ↦ ⟨hC, fun i x ↦ (le_csSup (hB i) ⟨x, rfl⟩).trans (hle i)⟩,
   fun ⟨hC, h⟩ ↦ ⟨hC, fun i ↦ ⟨_, by rintro _ ⟨x, rfl⟩; exact h i x⟩, fun i ↦ Real.sSup_le
     (by rintro _ ⟨x, rfl⟩; exact h i x)
     (mul_nonneg hC.le (zero_le_one.trans (one_le_log_exp_one_add_nat i)))⟩⟩

/-- Invariance of `HasLogSpectralLebesgueGrowth` under preserving the Mercer eigenfunctions. -/
theorem HasLogSpectralLebesgueGrowth.of_eigenfun_eq {k₂ : X → X → ℝ}
    {M₁ : MercerDecomposition k D} {M₂ : MercerDecomposition k₂ D} {C_B : ℝ}
    (h : HasLogSpectralLebesgueGrowth M₁ C_B) (hφ : M₂.eigenfun = M₁.eigenfun) :
    HasLogSpectralLebesgueGrowth M₂ C_B := by
  rw [hasLogSpectralLebesgueGrowth_iff_forall_le] at h ⊢; simpa only [hφ] using h
end GeneralGrowth
/-- Complete 1D real Fourier orthonormal basis on `unitCube 1` under `witnessMeasure`. -/
def realFourierBasis1D : ℕ → unitCube 1 → ℝ | 0 => fun _ ↦ 1 | i + 1 => witnessEigenfun i
/-- Definitional expansion of `realFourierBasis1D`. -/
lemma realFourierBasis1D_def (j : ℕ) (x : unitCube 1) : realFourierBasis1D j x =
    match j with | 0 => 1 | i + 1 => witnessEigenfun i x := by cases j <;> rfl
/-- Evaluation of `realFourierBasis1D` at mode `0`. -/
@[simp, grind =] lemma realFourierBasis1D_zero (x : unitCube 1) :
    realFourierBasis1D 0 x = 1 := by rfl
/-- Evaluation of `realFourierBasis1D` at mode `i + 1`. -/
@[simp, grind =] lemma realFourierBasis1D_succ (i : ℕ) (x : unitCube 1) :
    realFourierBasis1D (i + 1) x = witnessEigenfun i x := by rfl

private lemma witnessEigenfun_eq (i : ℕ) (x : unitCube 1) :
    witnessEigenfun i x = Real.sqrt 2 * Real.cos (((i / 2 + 1 : ℕ) : ℝ) * Real.pi * x.1 0 -
      ((i % 2 : ℕ) : ℝ) * (Real.pi / 2)) := rfl
private lemma witnessMeasure_eq : witnessMeasure =
    Measure.map projToUnitCube ((1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)) := rfl
private lemma projToUnitCube_val_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (projToUnitCube t).1 0 = t :=
  congrArg Subtype.val (Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ht)
private lemma continuous_projToUnitCube' : Continuous projToUnitCube :=
  Continuous.subtype_mk (((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)).comp (continuous_subtype_val.comp continuous_projIcc)) _

/-- Odd-index cosine formula `realFourierBasis1D (2 * k - 1) x = √2 * cos (k * π * x₀)`. -/
theorem realFourierBasis1D_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) (x : unitCube 1) :
    realFourierBasis1D (2 * k - 1) x = Real.sqrt 2 * Real.cos ((k : ℝ) * Real.pi * x.1 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, realFourierBasis1D_succ, witnessEigenfun_eq]
  simp [show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega]

/-- Even-index sine formula `realFourierBasis1D (2 * k) x = √2 * sin (k * π * x₀)`. -/
theorem realFourierBasis1D_two_mul {k : ℕ} (hk : 1 ≤ k) (x : unitCube 1) :
    realFourierBasis1D (2 * k) x = Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * x.1 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, realFourierBasis1D_succ, witnessEigenfun_eq]
  simp only [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega, Nat.cast_one,
    one_mul, Real.cos_sub_pi_div_two]

/-- Continuity of `realFourierBasis1D i` on `unitCube 1`. -/
theorem continuous_realFourierBasis1D (i : ℕ) : Continuous (realFourierBasis1D i) := by
  cases i with
  | zero => exact continuous_const
  | succ i =>
    rw [funext (realFourierBasis1D_succ i), funext (witnessEigenfun_eq i)]
    exact continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val)).sub
      continuous_const))

/-- Measurability of `realFourierBasis1D i` on `unitCube 1`. -/
theorem measurable_realFourierBasis1D (i : ℕ) : Measurable (realFourierBasis1D i) :=
  (continuous_realFourierBasis1D i).measurable

/-- Uniform magnitude bound `|realFourierBasis1D i x| ≤ √2` for `i : ℕ` and `x : unitCube 1`. -/
theorem abs_realFourierBasis1D_le (i : ℕ) (x : unitCube 1) :
    |realFourierBasis1D i x| ≤ Real.sqrt 2 := by
  cases i with
  | zero =>
    rw [realFourierBasis1D_zero, abs_one, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  | succ i =>
    rw [realFourierBasis1D_succ, witnessEigenfun_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

private lemma integral_witnessMeasure_continuous {f : unitCube 1 → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂witnessMeasure = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, f (projToUnitCube t) := by
  rw [witnessMeasure_eq, integral_map continuous_projToUnitCube'.measurable.aemeasurable
    hf.aestronglyMeasurable, integral_smul_measure,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
    smul_eq_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

private lemma integral_witnessEigenfun_zero (i : ℕ) :
    ∫ x, witnessEigenfun i x ∂witnessMeasure = 0 := by
  rw [integral_witnessMeasure_continuous (by
    rw [← funext (realFourierBasis1D_succ i)]; exact continuous_realFourierBasis1D (i + 1))]
  set m : ℕ := i / 2 + 1; set θ : ℝ := ((i % 2 : ℕ) : ℝ) * (Real.pi / 2)
  have hm_ne : (m : ℝ) * Real.pi ≠ 0 := by positivity
  have heq : Set.EqOn (fun t ↦ witnessEigenfun i (projToUnitCube t))
      (fun t ↦ Real.sqrt 2 * (Real.cos θ * Real.cos ((m : ℝ) * Real.pi * t) +
        Real.sin θ * Real.sin ((m : ℝ) * Real.pi * t))) (Set.uIcc (-1 : ℝ) 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    dsimp only; rw [witnessEigenfun_eq, projToUnitCube_val_of_mem ht, Real.cos_sub]; ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by continuity) _ _)
      (Continuous.intervalIntegrable (by continuity) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.cos hm_ne,
    intervalIntegral.integral_comp_mul_left Real.sin hm_ne, integral_cos, integral_sin]
  have hsin : Real.sin ((m : ℝ) * Real.pi) = 0 := by exact_mod_cast Real.sin_int_mul_pi (m : ℤ)
  simp [hsin]

/-- Orthonormality of `realFourierBasis1D` in `L²(unitCube 1; witnessMeasure)`. -/
theorem orthonormal_realFourierBasis1D (i j : ℕ) :
    ∫ x, realFourierBasis1D i x * realFourierBasis1D j x ∂witnessMeasure =
      if i = j then 1 else 0 := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  rcases i with _ | i <;> rcases j with _ | j
  · simp
  · simp [integral_witnessEigenfun_zero j]
  · simp [mul_comm, integral_witnessEigenfun_zero i]
  · simp only [realFourierBasis1D_succ, Nat.add_right_cancel_iff]
    exact witnessMercer.orthonormal_eigenfun i j

private lemma sum_realFourierBasis1D_even (m : ℕ) (x y : unitCube 1) :
    (∑ j ∈ Finset.range (2 * m + 1), realFourierBasis1D j x * realFourierBasis1D j y) =
      1 + ∑ k ∈ Finset.range m, 2 * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (y.1 0 - x.1 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show 2 * m + 1 = 2 * (m + 1) - 1 by omega, realFourierBasis1D_two_mul_sub_one (by omega),
      realFourierBasis1D_two_mul_sub_one (by omega), realFourierBasis1D_two_mul (by omega),
      realFourierBasis1D_two_mul (by omega), mul_sub, Real.cos_sub]
    linear_combination (Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x.1 0) *
      Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * y.1 0) + Real.sin (((m + 1 : ℕ) : ℝ) *
      Real.pi * x.1 0) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * y.1 0)) *
      Real.mul_self_sqrt zero_le_two

private def evenDirichletSum (m : ℕ) (θ : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range m, 2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ)

private lemma evenDirichletSum_neg (m : ℕ) (θ : ℝ) :
    evenDirichletSum m (-θ) = evenDirichletSum m θ := by
  simp only [evenDirichletSum, mul_neg, Real.cos_neg]

private lemma evenDirichletSum_periodic (m : ℕ) :
    Function.Periodic (evenDirichletSum m) (2 * Real.pi) := fun θ ↦ by
  simp only [evenDirichletSum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by rfl,
    Real.cos_add_nat_mul_two_pi]

private lemma sin_mul_evenDirichletSum (m : ℕ) (u : ℝ) :
    Real.sin u * evenDirichletSum m (2 * u) = Real.sin ((2 * (m : ℝ) + 1) * u) := by
  induction m with
  | zero => simp [evenDirichletSum]
  | succ m ih =>
    rw [evenDirichletSum, Finset.sum_range_succ, ← add_assoc, ← evenDirichletSum, mul_add, ih]
    set a : ℝ := ((m + 1 : ℕ) : ℝ) * (2 * u)
    have hid : Real.sin (a + u) - Real.sin (a - u) = 2 * Real.cos a * Real.sin u := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have ha1 : a + u = (2 * ((m + 1 : ℕ) : ℝ) + 1) * u := by dsimp [a]; push_cast; ring
    have ha2 : a - u = (2 * (m : ℝ) + 1) * u := by dsimp [a]; push_cast; ring
    rw [ha1, ha2] at hid
    change Real.sin ((2 * (m : ℝ) + 1) * u) + Real.sin u * (2 * Real.cos a) =
      Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * u)
    linarith

private lemma abs_evenDirichletSum_le (m : ℕ) (θ : ℝ) :
    |evenDirichletSum m θ| ≤ 2 * (m : ℝ) + 1 := by
  rw [evenDirichletSum]; refine (abs_add_le _ _).trans ?_
  have hs : |∑ k ∈ Finset.range m, 2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ)| ≤ 2 * (m : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun k _ ↦ ?_).trans_eq
      (by simp [mul_comm])
    rw [abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_of_le_one_right zero_le_two (Real.abs_cos_le_one _)
  rw [abs_one]; linarith

private lemma integral_abs_sum_realFourierBasis1D_even_le (m : ℕ) (x : unitCube 1) :
    (∫ y, |∑ j ∈ Finset.range (2 * m + 1), realFourierBasis1D j x * realFourierBasis1D j y|
      ∂witnessMeasure) ≤ 2 + Real.log ((m : ℝ) + 1) := by
  have hcont_d : Continuous (evenDirichletSum m) := continuous_const.add (continuous_finsetSum _
    fun _ _ ↦ continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  let F : unitCube 1 → ℝ := fun y ↦ |evenDirichletSum m (Real.pi * (y.1 0 - x.1 0))|
  have hnorm (y : unitCube 1) : |∑ j ∈ Finset.range (2 * m + 1),
      realFourierBasis1D j x * realFourierBasis1D j y| = F y := by
    rw [sum_realFourierBasis1D_even]; dsimp [F, evenDirichletSum]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hcontF : Continuous F := (hcont_d.comp (continuous_const.mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).sub
      continuous_const))).abs
  simp_rw [hnorm]; change ∫ y, F y ∂witnessMeasure ≤ _
  rw [integral_witnessMeasure_continuous hcontF]
  have heq : Set.EqOn (fun t : ℝ ↦ F (projToUnitCube t))
      (fun t : ℝ ↦ |evenDirichletSum m (Real.pi * t - Real.pi * x.1 0)|)
      (Set.uIcc (-1 : ℝ) 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    dsimp only [F]; rw [projToUnitCube_val_of_mem ht, mul_sub]
  have hper : Function.Periodic (fun θ ↦ |evenDirichletSum m θ|) (2 * Real.pi) :=
    fun θ ↦ congrArg abs (evenDirichletSum_periodic m θ)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hstep1 : (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, F (projToUnitCube t) =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, |evenDirichletSum m θ| := by
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_mul_sub
      (fun θ ↦ |evenDirichletSum m θ|) hpi.ne' (Real.pi * x.1 0), smul_eq_mul,
      show Real.pi * 1 - Real.pi * x.1 0 = (Real.pi * (-1) - Real.pi * x.1 0) + 2 * Real.pi
        by ring,
      hper.intervalIntegral_add_eq (Real.pi * (-1) - Real.pi * x.1 0) (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]; ring
  have heven_int : ∫ θ in (-Real.pi)..Real.pi, |evenDirichletSum m θ| =
      4 * ∫ u in (0 : ℝ)..(Real.pi / 2), |evenDirichletSum m (2 * u)| := by
    have hsplit : (∫ θ in (-Real.pi)..0, |evenDirichletSum m θ|) +
        (∫ θ in (0 : ℝ)..Real.pi, |evenDirichletSum m θ|) =
        ∫ θ in (-Real.pi)..Real.pi, |evenDirichletSum m θ| :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.abs.intervalIntegrable (-Real.pi) 0) (hcont_d.abs.intervalIntegrable 0 Real.pi)
    have hneg : ∫ θ in (-Real.pi)..0, |evenDirichletSum m θ| =
        ∫ θ in (0 : ℝ)..Real.pi, |evenDirichletSum m θ| := by
      have hc := intervalIntegral.integral_comp_neg
        (a := -Real.pi) (b := 0) (fun θ ↦ |evenDirichletSum m θ|)
      simpa [evenDirichletSum_neg] using hc
    have hmul : ∫ u in (0 : ℝ)..(Real.pi / 2), |evenDirichletSum m (2 * u)| =
        (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, |evenDirichletSum m θ| := by
      have hc := intervalIntegral.integral_comp_mul_left (fun θ ↦ |evenDirichletSum m θ|)
        (a := (0 : ℝ)) (b := Real.pi / 2) two_ne_zero
      simpa [smul_eq_mul, show 2 * (Real.pi / 2) = Real.pi by ring] using hc
    linarith
  rw [hstep1, heven_int]
  set a : ℝ := Real.pi / (2 * (2 * (m : ℝ) + 1))
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hapi : a ≤ Real.pi / 2 := by
    dsimp [a]; rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hcont2 : Continuous fun u : ℝ ↦ |evenDirichletSum m (2 * u)| :=
    (hcont_d.comp (continuous_const.mul continuous_id)).abs
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hcont2.intervalIntegrable (μ := volume) 0 a)
    (hcont2.intervalIntegrable (μ := volume) a (Real.pi / 2))
  have hp1 : (2 / Real.pi) * ∫ u in (0 : ℝ)..a, |evenDirichletSum m (2 * u)| ≤ 1 := by
    have hi : ∫ u in (0 : ℝ)..a, |evenDirichletSum m (2 * u)| ≤
        ∫ _ : ℝ in (0 : ℝ)..a, (2 * (m : ℝ) + 1) :=
      intervalIntegral.integral_mono_on ha0.le (hcont2.intervalIntegrable 0 a)
        intervalIntegrable_const fun u _ ↦ abs_evenDirichletSum_le m (2 * u)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    calc (2 / Real.pi) * ∫ u in (0 : ℝ)..a, |evenDirichletSum m (2 * u)|
        ≤ (2 / Real.pi) * (a * (2 * (m : ℝ) + 1)) := by gcongr
      _ = 1 := by dsimp [a]; field_simp [hpi.ne']
  have hp2 : (2 / Real.pi) * ∫ u in a..(Real.pi / 2), |evenDirichletSum m (2 * u)| ≤
      1 + Real.log ((m : ℝ) + 1) := by
    have hinv_int : IntervalIntegrable (fun u : ℝ ↦ (Real.pi / 2) * u⁻¹) volume a (Real.pi / 2) :=
      ((continuousOn_inv₀.mono fun u (hu : u ∈ Set.Icc a (Real.pi / 2)) ↦
        (lt_of_lt_of_le ha0 hu.1).ne').const_mul _).intervalIntegrable_of_Icc hapi
    have hi : ∫ u in a..(Real.pi / 2), |evenDirichletSum m (2 * u)| ≤
        ∫ u in a..(Real.pi / 2), (Real.pi / 2) * u⁻¹ := by
      refine intervalIntegral.integral_mono_on hapi (hcont2.intervalIntegrable a (Real.pi / 2))
        hinv_int fun u hu ↦ ?_
      have hsin_lb : 0 < 2 / Real.pi * u := mul_pos (by positivity) (lt_of_lt_of_le ha0 hu.1)
      have hsin : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin (ha0.le.trans hu.1) hu.2
      have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le hsin_lb hsin
      have hnum : |Real.sin u * evenDirichletSum m (2 * u)| ≤ 1 := by
        rw [sin_mul_evenDirichletSum]; exact Real.abs_sin_le_one _
      rw [abs_mul, abs_of_pos hsin_pos] at hnum
      calc |evenDirichletSum m (2 * u)| ≤ 1 / Real.sin u := (le_div_iff₀' hsin_pos).mpr hnum
        _ ≤ 1 / (2 / Real.pi * u) := one_div_le_one_div_of_le hsin_lb hsin
        _ = (Real.pi / 2) * u⁻¹ := by field_simp [hpi.ne']
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by positivity)] at hi
    have hlog_eq : Real.log ((Real.pi / 2) / a) = Real.log (2 * (m : ℝ) + 1) := by
      congr 1; dsimp [a]; field_simp [hpi.ne']
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hl2m : Real.log (2 * (m : ℝ) + 1) ≤ Real.log 2 + Real.log ((m : ℝ) + 1) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    calc (2 / Real.pi) * ∫ u in a..(Real.pi / 2), |evenDirichletSum m (2 * u)|
        ≤ (2 / Real.pi) * ((Real.pi / 2) * Real.log ((Real.pi / 2) / a)) := by gcongr
      _ = Real.log (2 * (m : ℝ) + 1) := by rw [hlog_eq]; field_simp [hpi.ne']
      _ ≤ 1 + Real.log ((m : ℝ) + 1) := by linarith
  calc (1 / (2 * Real.pi)) * (4 * ∫ u in (0 : ℝ)..(Real.pi / 2), |evenDirichletSum m (2 * u)|)
      = (2 / Real.pi) * (∫ u in (0 : ℝ)..a, |evenDirichletSum m (2 * u)|) +
          (2 / Real.pi) * (∫ u in a..(Real.pi / 2), |evenDirichletSum m (2 * u)|) := by
        rw [← hsp]; ring
    _ ≤ 1 + (1 + Real.log ((m : ℝ) + 1)) := add_le_add hp1 hp2
    _ = 2 + Real.log ((m : ℝ) + 1) := by ring

/-- Uniform logarithmic `L¹(witnessMeasure)` bound on all Dirichlet-type partial sums of
`realFourierBasis1D`: `∫ y, |∑_{j = 0}^i φ_j(x) φ_j(y)| dD(y) ≤ 6 * log (e + i + 1)`. -/
theorem integral_abs_sum_realFourierBasis1D_le (i : ℕ) (x : unitCube 1) :
    (∫ y, |∑ j ∈ Finset.range (i + 1), realFourierBasis1D j x * realFourierBasis1D j y|
      ∂witnessMeasure) ≤ 6 * Real.log (Real.exp 1 + (i + 1 : ℝ)) := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have : CompactSpace (unitCube 1) := isCompact_iff_compactSpace.mp (isCompact_unitCube 1)
  have h_even (r k : ℕ) (hrk : 2 * r ≤ k) :
      2 + Real.log ((r : ℝ) + 1) ≤ 3 * Real.log (Real.exp 1 + (k + 1 : ℝ)) := by
    have hrk' : (r : ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
    have hlr := Real.log_le_log (by positivity : (0 : ℝ) < r + 1)
      (by linarith [Real.exp_pos 1] : (r : ℝ) + 1 ≤ Real.exp 1 + (k + 1 : ℝ))
    linarith [one_le_log_exp_one_add_nat k]
  rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
  · exact (integral_abs_sum_realFourierBasis1D_even_le r x).trans
      (by linarith [h_even r (2 * r) le_rfl, one_le_log_exp_one_add_nat (2 * r)])
  · have hsplit (y : unitCube 1) :
        |∑ j ∈ Finset.range (2 * r + 2), realFourierBasis1D j x * realFourierBasis1D j y| ≤
          |∑ j ∈ Finset.range (2 * r + 1), realFourierBasis1D j x *
            realFourierBasis1D j y| + 2 := by
      rw [Finset.sum_range_succ]; refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]; exact (mul_le_mul (abs_realFourierBasis1D_le _ _)
        (abs_realFourierBasis1D_le _ _) (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq
        (Real.mul_self_sqrt zero_le_two)
    have hint (N : ℕ) : Integrable (fun y : unitCube 1 ↦ |∑ j ∈ Finset.range N,
        realFourierBasis1D j x * realFourierBasis1D j y|) witnessMeasure :=
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
        (continuous_realFourierBasis1D j)).abs.integrable_of_hasCompactSupport
          (.of_compactSpace _)
    refine (integral_mono (hint _) ((hint _).add (integrable_const 2)) hsplit).trans ?_
    dsimp only [Pi.add_apply]; rw [integral_add (hint _) (integrable_const 2), integral_const,
      probReal_univ, one_smul]
    linarith [integral_abs_sum_realFourierBasis1D_even_le r x, h_even r (2 * r + 1) (by omega),
      one_le_log_exp_one_add_nat (2 * r + 1)]

/-- Any Mercer decomposition on `unitCube 1` under `witnessMeasure` with eigenfunctions
`realFourierBasis1D` satisfies `HasLogSpectralLebesgueGrowth` with universal constant `6`. -/
theorem hasLogSpectralLebesgueGrowth_of_realFourierBasis1D {k : unitCube 1 → unitCube 1 → ℝ}
    (M : MercerDecomposition k witnessMeasure) (hφ : M.eigenfun = realFourierBasis1D) :
    HasLogSpectralLebesgueGrowth M 6 :=
  (hasLogSpectralLebesgueGrowth_iff_forall_le M 6).mpr ⟨by norm_num, fun i x ↦ by
    simpa only [hφ] using integral_abs_sum_realFourierBasis1D_le i x⟩
end SpectralLebesgueAndFourier1D
/-! ### 3. Uniform Cube Measure and Periodic Fourier Diagonalization on the Torus -/
section TorusFourierMercer

local instance instFactTwoPos : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

/-- Coordinate homeomorphism `(Fin m → unitCube 1) ≃ₜ unitCube m` identifying `[-1, 1]^m`. -/
def unitCubePiHomeomorph (m : ℕ) : (Fin m → unitCube 1) ≃ₜ unitCube m where
  toFun z := ⟨(EuclideanSpace.equiv (Fin m) ℝ).symm (fun j ↦ (z j).1 0), fun j ↦ (z j).2 0⟩
  invFun x j := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x.1 j), fun _ ↦ x.2 j⟩
  left_inv z := by ext j i; fin_cases i; simp
  right_inv x := by ext j; simp
  continuous_toFun := Continuous.subtype_mk ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_subtype_val.comp (continuous_apply j)))) _
  continuous_invFun := continuous_pi fun j ↦ Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_subtype_val)) _
/-- Coordinate projection of `unitCubePiHomeomorph`. -/
@[simp, grind =] lemma unitCubePiHomeomorph_apply (m : ℕ) (z : Fin m → unitCube 1) (j : Fin m) :
    (unitCubePiHomeomorph m z).1 j = (z j).1 0 := by
  change (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ (z i).1 0) j = (z j).1 0; simp
/-- Coordinate projection of `(unitCubePiHomeomorph m).symm`. -/
@[simp, grind =] lemma unitCubePiHomeomorph_symm_apply (m : ℕ) (x : unitCube m) (j : Fin m) :
    ((unitCubePiHomeomorph m).symm x j).1 0 = x.1 j := by
  change (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x.1 j) 0 = x.1 j; simp

/-- Uniform probability measure on `unitCube m` (`[-1, 1]^m`). -/
def uniformCubeMeasure (m : ℕ) : Measure (unitCube m) :=
  Measure.map (unitCubePiHomeomorph m) (Measure.pi fun _ : Fin m ↦ witnessMeasure)
/-- Definitional expansion of `uniformCubeMeasure`. -/
lemma uniformCubeMeasure_def (m : ℕ) : uniformCubeMeasure m =
    Measure.map (unitCubePiHomeomorph m) (Measure.pi fun _ : Fin m ↦ witnessMeasure) := by rfl
/-- `uniformCubeMeasure m` is a probability measure for every dimension `m : ℕ`. -/
instance isProbabilityMeasure_uniformCubeMeasure (m : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure m) :=
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  (Measure.isProbabilityMeasure_map_iff
    (unitCubePiHomeomorph m).continuous.measurable.aemeasurable).mpr inferInstance
/-- `unitCubePiHomeomorph m` is measure-preserving onto `uniformCubeMeasure m`. -/
theorem measurePreserving_unitCubePiHomeomorph (m : ℕ) :
    MeasurePreserving (unitCubePiHomeomorph m)
      (Measure.pi fun _ : Fin m ↦ witnessMeasure) (uniformCubeMeasure m) :=
  ⟨(unitCubePiHomeomorph m).continuous.measurable, rfl⟩
/-- In dimension `1`, `uniformCubeMeasure 1` coincides with `witnessMeasure`. -/
@[simp, grind =] theorem uniformCubeMeasure_one : uniformCubeMeasure 1 = witnessMeasure := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  rw [uniformCubeMeasure_def, show unitCubePiHomeomorph 1 = fun z : Fin 1 → unitCube 1 ↦ z 0 by
    ext z i; fin_cases i; simp]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ witnessMeasure) 0).map_eq

/-- Canonical quotient map from `unitCube m` onto `Fin m → AddCircle (2 : ℝ)`. -/
def unitCubeToTorus (m : ℕ) (x : unitCube m) : Fin m → AddCircle (2 : ℝ) :=
  fun j ↦ (x.1 j : AddCircle (2 : ℝ))
/-- Definitional expansion of `unitCubeToTorus`. -/
lemma unitCubeToTorus_def (m : ℕ) (x : unitCube m) :
    unitCubeToTorus m x = fun j ↦ (x.1 j : AddCircle (2 : ℝ)) := by rfl
/-- Coordinate evaluation of `unitCubeToTorus`. -/
@[simp, grind =] lemma unitCubeToTorus_apply (m : ℕ) (x : unitCube m) (j : Fin m) :
    unitCubeToTorus m x j = (x.1 j : AddCircle (2 : ℝ)) := by rfl

private lemma continuous_unitCubeToTorus (m : ℕ) : Continuous (unitCubeToTorus m) :=
  continuous_pi fun j ↦ QuotientAddGroup.continuous_mk.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_subtype_val)

private lemma measurePreserving_unitCubeToTorus (m : ℕ) :
    MeasurePreserving (unitCubeToTorus m) (uniformCubeMeasure m)
      (Measure.pi fun _ : Fin m ↦ (AddCircle.haarAddCircle : Measure (AddCircle (2 : ℝ)))) := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have h1 : MeasurePreserving (fun x : unitCube 1 ↦ (x.1 0 : AddCircle (2 : ℝ)))
      witnessMeasure (AddCircle.haarAddCircle : Measure (AddCircle (2 : ℝ))) := by
    have hm1 : Measurable (fun x : unitCube 1 ↦ (x.1 0 : AddCircle (2 : ℝ))) :=
      QuotientAddGroup.continuous_mk.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val) |>.measurable
    refine ⟨hm1, ?_⟩
    have hae : (fun x : unitCube 1 ↦ (x.1 0 : AddCircle (2 : ℝ))) ∘ projToUnitCube =ᵐ[
        (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)] ((↑) : ℝ → AddCircle (2 : ℝ)) :=
      Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        simp [projToUnitCube_val_of_mem ht]) _
    rw [witnessMeasure_eq, Measure.map_map hm1 continuous_projToUnitCube'.measurable,
      Measure.map_congr hae,
      show ((1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)) =
        TauCeti.Probability.uniformMeasure (-1 : ℝ) ((-1 : ℝ) + 2) from by
        rw [TauCeti.Probability.uniformMeasure_eq_smul, show (-1 : ℝ) + 2 = 1 by ring,
          show (1 : ℝ) - (-1) = 2 by ring, show (ENNReal.ofReal 2)⁻¹ = (1 / 2 : ℝ≥0∞) by norm_num,
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]]
    exact TauCeti.Probability.map_coe_uniformMeasure (T := (2 : ℝ)) (-1)
  refine ⟨(continuous_unitCubeToTorus m).measurable, ?_⟩
  rw [uniformCubeMeasure_def, Measure.map_map (continuous_unitCubeToTorus m).measurable
    (unitCubePiHomeomorph m).continuous.measurable]
  exact (measurePreserving_pi _ _ fun _ ↦ h1).map_eq

private lemma periodic_coord_zsmul {m : ℕ} {K0 : EuclideanSpace ℝ (Fin m) → ℝ}
    (hper : ∀ u j, K0 (u + (2 : ℝ) • EuclideanSpace.single j 1) = K0 u)
    (u : Fin m → ℝ) (j : Fin m) (z : ℤ) :
    K0 ((EuclideanSpace.equiv (Fin m) ℝ).symm (Function.update u j (u j + (z : ℝ) * 2))) =
      K0 ((EuclideanSpace.equiv (Fin m) ℝ).symm u) := by
  let eE := EuclideanSpace.equiv (Fin m) ℝ
  let upd (w : ℤ) := Function.update u j (u j + (w : ℝ) * 2)
  have hsucc (w : ℤ) : K0 (eE.symm (upd (w + 1))) = K0 (eE.symm (upd w)) := by
    rw [show eE.symm (upd (w + 1)) = eE.symm (upd w) + (2 : ℝ) • EuclideanSpace.single j 1 by
      ext i; by_cases hij : i = j <;> simp [eE, upd, EuclideanSpace.single, hij]; ring, hper]
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => exact (hsucc k).trans ih
  | pred k ih =>
    change K0 (eE.symm (upd (-(k : ℤ) - 1))) = _
    rw [← hsucc (-(k : ℤ) - 1), show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega]; exact ih

private lemma periodic_torus_wellDefined {m : ℕ} {K0 : EuclideanSpace ℝ (Fin m) → ℝ}
    (hper : ∀ u j, K0 (u + (2 : ℝ) • EuclideanSpace.single j 1) = K0 u)
    {a b : Fin m → ℝ} (hab : ∀ j : Fin m, (a j : AddCircle (2 : ℝ)) = (b j : AddCircle (2 : ℝ))) :
    K0 ((EuclideanSpace.equiv (Fin m) ℝ).symm a) =
      K0 ((EuclideanSpace.equiv (Fin m) ℝ).symm b) := by
  let mix (s : Finset (Fin m)) (j : Fin m) : ℝ := if j ∈ s then a j else b j
  have hsuff (s : Finset (Fin m)) : K0 ((EuclideanSpace.equiv (Fin m) ℝ).symm (mix s)) =
      K0 ((EuclideanSpace.equiv (Fin m) ℝ).symm b) := by
    induction s using Finset.induction_on with
    | empty => rw [show mix ∅ = b by ext j; simp [mix]]
    | insert j s hj ih =>
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (hab j))
      rw [zsmul_eq_mul] at hz
      rw [show mix (insert j s) = Function.update (mix s) j (mix s j + ((-z : ℤ) : ℝ) * 2) by
        ext i; by_cases hij : i = j
        · subst hij; simp [mix, hj]; linarith
        · simp [mix, hij], periodic_coord_zsmul hper, ih]
  rw [← show mix Finset.univ = a by ext j; simp [mix]]; exact hsuff Finset.univ

private lemma exists_torusKernel_of_periodic {m : ℕ} {K0 : EuclideanSpace ℝ (Fin m) → ℝ}
    {k : unitCube m → unitCube m → ℝ} {κ : ℝ} (hK0_cont : Continuous K0)
    (hper : ∀ u j, K0 (u + (2 : ℝ) • EuclideanSpace.single j 1) = K0 u)
    (hk_eq : ∀ x y : unitCube m, k x y = K0 (x.1 - y.1)) (hk : IsStationaryBoundedKernel k κ) :
    ∃ kG : (Fin m → AddCircle (2 : ℝ)) → (Fin m → AddCircle (2 : ℝ)) → ℝ,
      Continuous (Function.uncurry kG) ∧ Matrix.PosSemidef kG ∧
      (∀ x y z, kG (x + z) (y + z) = kG x y) ∧
      ∀ x y : unitCube m, k x y = kG (unitCubeToTorus m x) (unitCubeToTorus m y) := by
  let eE := EuclideanSpace.equiv (Fin m) ℝ
  let q : (Fin m → ℝ) → (Fin m → AddCircle (2 : ℝ)) :=
    Pi.map fun _ ↦ ((↑) : ℝ → AddCircle (2 : ℝ))
  have hq : Topology.IsQuotientMap q := (IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
    (.of_forall fun _ t ↦ ⟨Quotient.out t, Quotient.out_eq t⟩)).isQuotientMap
    (continuous_pi fun j ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply j))
    (fun g ↦ ⟨fun j ↦ Quotient.out (g j), funext fun j ↦ Quotient.out_eq (g j)⟩)
  let K0_t (g : Fin m → AddCircle (2 : ℝ)) : ℝ := K0 (eE.symm fun j ↦ Quotient.out (g j))
  have hKc (u : Fin m → ℝ) : K0_t (q u) = K0 (eE.symm u) :=
    periodic_torus_wellDefined hper fun j ↦ Quotient.out_eq (u j : AddCircle (2 : ℝ))
  let kG (g₁ g₂ : Fin m → AddCircle (2 : ℝ)) : ℝ := K0_t (g₁ - g₂)
  have hkG_pull (x y : unitCube m) : k x y = kG (unitCubeToTorus m x) (unitCubeToTorus m y) := by
    rw [hk_eq x y]; dsimp [kG]
    rw [show unitCubeToTorus m x - unitCubeToTorus m y = q (eE (x.1 - y.1)) by
      ext j; simp [q, eE, QuotientAddGroup.mk_sub], hKc, eE.symm_apply_apply]
  let liftCube (g : Fin m → AddCircle (2 : ℝ)) : unitCube m :=
    ⟨eE.symm (fun j ↦ (AddCircle.equivIco (2 : ℝ) (-1) (g j) : ℝ)), fun j ↦
      have hm := (AddCircle.equivIco (2 : ℝ) (-1) (g j)).2; ⟨hm.1, hm.2.le.trans (by norm_num)⟩⟩
  have hlift (g : Fin m → AddCircle (2 : ℝ)) : unitCubeToTorus m (liftCube g) = g := by
    ext j; simp [unitCubeToTorus, liftCube, eE]
  have hK0_t : Continuous K0_t := hq.continuous_iff.mpr (by
    change Continuous fun u : Fin m → ℝ ↦ K0_t (q u); simp_rw [hKc]
    exact hK0_cont.comp eE.symm.continuous)
  refine ⟨kG, hK0_t.comp (continuous_fst.sub continuous_snd), ?_,
    fun x y z ↦ by dsimp [kG]; simp, hkG_pull⟩
  refine TauCeti.posSemidef_of_support_posSemidef kG ?_ fun v ↦ by
    classical
    let eFin : Fin v.support.card ≃ v.support := v.support.equivFin.symm
    convert (hk.posSemidef v.support.card (fun r ↦ liftCube (eFin r).1)).submatrix
      eFin.symm using 1
    ext a b; simp [Equiv.apply_symm_apply, hkG_pull, hlift]
  · ext g₁ g₂; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← hlift g₁, ← hlift g₂, ← hkG_pull, ← hkG_pull, hk.symm]

private lemma infinite_realCharIndex_torus {m : ℕ} (hm : 1 ≤ m) :
    Infinite (PontryaginDual.RealCharIndex (Fin m → AddCircle (2 : ℝ))) := by
  let j₀ : Fin m := ⟨0, hm⟩
  let mkChar (z : ℤ) : PontryaginDual (Multiplicative (Fin m → AddCircle (2 : ℝ))) :=
    { toFun := fun g ↦ TauCeti.fourierPontryaginDual (T := (2 : ℝ)) z
        (Multiplicative.ofAdd (Multiplicative.toAdd g j₀))
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by rw [toAdd_mul, Pi.add_apply, ofAdd_add, _root_.map_mul]
      continuous_toFun := (map_continuous _).comp
        (Continuous.comp continuous_id ((continuous_apply j₀).comp continuous_id)) }
  have hmk_coe (w : ℤ) (g : Multiplicative (Fin m → AddCircle (2 : ℝ))) :
      (mkChar w g : ℂ) = fourier w (Multiplicative.toAdd g j₀) := by
    change (TauCeti.fourierPontryaginDual (T := (2 : ℝ)) w _ : ℂ) = _
    rw [TauCeti.coe_fourierPontryaginDual, toAdd_ofAdd]
  have hmk_inv (z : ℤ) : (mkChar z)⁻¹ = mkChar (-z) := PontryaginDual.ext fun g ↦ Circle.ext <| by
    rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, hmk_coe, hmk_coe, fourier_apply,
      fourier_apply, neg_smul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  have hmk_inj : Function.Injective mkChar := fun z₁ z₂ hz ↦
    TauCeti.fourierPontryaginDual_injective (by norm_num : (2 : ℝ) ≠ 0) <| PontryaginDual.ext
      fun t ↦ Circle.ext <| by
        rw [TauCeti.coe_fourierPontryaginDual, TauCeti.coe_fourierPontryaginDual]
        simpa only [hmk_coe, toAdd_ofAdd, Function.update_self] using congrArg
          (fun χ : PontryaginDual (Multiplicative (Fin m → AddCircle (2 : ℝ))) ↦
            (χ (Multiplicative.ofAdd (Function.update 0 j₀ (Multiplicative.toAdd t))) : ℂ)) hz
  refine Infinite.of_injective (fun n : ℕ ↦ PontryaginDual.RealCharIndex.cosPart (Quotient.mk _
    ⟨mkChar ((n + 1 : ℕ) : ℤ), fun h ↦ by have hz := hmk_inj (h.trans (hmk_inv _)); omega⟩))
    fun a b hab ↦ ?_
  injection hab with hp; rcases Quotient.exact hp with h1 | h1 <;>
    [have hz := hmk_inj h1; have hz := hmk_inj (h1.trans (hmk_inv _))] <;> omega

/-- Periodic stationary positive-semidefinite kernels on `unitCube m` (`1 ≤ m`) with continuous
`2`-periodic profile `K0` admit a Mercer decomposition under `uniformCubeMeasure m` whose
eigenfunctions are pullbacks of the real Fourier basis on `Fin m → AddCircle (2 : ℝ)`. -/
theorem exists_fourierMercer_of_periodic {m : ℕ} (hm : 1 ≤ m)
    {K0 : EuclideanSpace ℝ (Fin m) → ℝ} {k : unitCube m → unitCube m → ℝ} {κ : ℝ}
    (hK0_cont : Continuous K0)
    (hper : ∀ u j, K0 (u + (2 : ℝ) • EuclideanSpace.single j 1) = K0 u)
    (hk_eq : ∀ x y : unitCube m, k x y = K0 (x.1 - y.1)) (hk : IsStationaryBoundedKernel k κ) :
    ∃ (M : MercerDecomposition k (uniformCubeMeasure m))
      (e : ℕ ≃ PontryaginDual.RealCharIndex (Fin m → AddCircle (2 : ℝ))),
      (∀ i x, M.eigenfun i x = PontryaginDual.realCharFun (e i) (unitCubeToTorus m x)) ∧
      (∀ i x, |M.eigenfun i x| ≤ Real.sqrt 2) := by
  obtain ⟨kG, hkG_c, hkG_psd, hkG_t, hkG_p⟩ :=
    exists_torusKernel_of_periodic hK0_cont hper hk_eq hk
  let haarG : Measure (Fin m → AddCircle (2 : ℝ)) :=
    Measure.pi fun _ : Fin m ↦ (AddCircle.haarAddCircle : Measure (AddCircle (2 : ℝ)))
  have : Infinite (PontryaginDual.RealCharIndex (Fin m → AddCircle (2 : ℝ))) :=
    infinite_realCharIndex_torus hm
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ)
    (β := PontryaginDual.RealCharIndex (Fin m → AddCircle (2 : ℝ)))
  have hmp := measurePreserving_unitCubeToTorus m
  refine ⟨{
    eigenval := fun i ↦ MeasureTheory.compactAbelianEigenvalue haarG kG (e i)
    eigenfun := fun i x ↦ PontryaginDual.realCharFun (e i) (unitCubeToTorus m x)
    eigenval_nonneg := fun i ↦
      MeasureTheory.compactAbelianEigenvalue_nonneg haarG hkG_c hkG_psd hkG_t (e i)
    summable_eigenval := e.summable_iff.mpr
      (MeasureTheory.summable_compactAbelianEigenvalue haarG hkG_c hkG_psd hkG_t)
    measurable_eigenfun := fun i ↦ ((PontryaginDual.realCharFun (e i)).continuous.comp
      (continuous_unitCubeToTorus m)).measurable
    orthonormal_eigenfun := fun i j ↦ by
      classical
      have hmap : ∫ x, PontryaginDual.realCharFun (e i) (unitCubeToTorus m x) *
          PontryaginDual.realCharFun (e j) (unitCubeToTorus m x) ∂uniformCubeMeasure m =
          ∫ g, PontryaginDual.realCharFun (e i) g *
            PontryaginDual.realCharFun (e j) g ∂haarG := by
        dsimp [haarG]; rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸
          ((PontryaginDual.realCharFun (e i)).continuous.mul
            (PontryaginDual.realCharFun (e j)).continuous).aestronglyMeasurable)]
      have horth :=
        orthonormal_iff_ite.mp (MeasureTheory.orthonormal_realCharLp haarG) (e i) (e j)
      rw [L2.inner_def, integral_congr_ae (by
        filter_upwards [PontryaginDual.coeFn_realCharLp haarG (e i),
          PontryaginDual.coeFn_realCharLp haarG (e j)] with g hi hj
        rw [RCLike.inner_apply, conj_trivial, hi, hj, mul_comm]), e.injective.eq_iff] at horth
      rw [hmap]; convert horth
    hasSum_kernel := fun x y ↦ hkG_p x y ▸ e.hasSum_iff.mpr
      (MeasureTheory.hasSum_compactAbelian_mercer haarG hkG_c hkG_psd hkG_t _ _)
  }, e, fun _ _ ↦ rfl, fun i _ ↦ PontryaginDual.abs_realCharFun_le_sqrt_two (e i) _⟩

private lemma fourier_two_coe_re_im (z : ℤ) (t : ℝ) :
    (TauCeti.fourierPontryaginDual (T := (2 : ℝ)) z
      (Multiplicative.ofAdd (t : AddCircle (2 : ℝ))) : ℂ) =
      ⟨Real.cos ((z : ℝ) * Real.pi * t), Real.sin ((z : ℝ) * Real.pi * t)⟩ := by
  rw [TauCeti.coe_fourierPontryaginDual, toAdd_ofAdd, fourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ↑z * ↑t / ((2 : ℝ) : ℂ) =
      (((z : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add,
    add_zero, and_self]

private noncomputable def idxOfChar
    (χ : PontryaginDual (Multiplicative (AddCircle (2 : ℝ)))) : ℤ :=
  Multiplicative.toAdd ((TauCeti.fourierPontryaginDualEquiv (T := (2 : ℝ))).symm χ)
private lemma fourier_idxOfChar (χ : PontryaginDual (Multiplicative (AddCircle (2 : ℝ)))) :
    TauCeti.fourierPontryaginDual (T := (2 : ℝ)) (idxOfChar χ) = χ :=
  TauCeti.fourierPontryaginDualEquiv_apply_symm_apply χ
private lemma idxOfChar_fourier (z : ℤ) :
    idxOfChar (TauCeti.fourierPontryaginDual (T := (2 : ℝ)) z) = z := by
  dsimp [idxOfChar]; rw [← toAdd_ofAdd z, ← TauCeti.fourierPontryaginDualEquiv_apply,
    MulEquiv.symm_apply_apply, toAdd_ofAdd]
private lemma idxOfChar_inv (χ : PontryaginDual (Multiplicative (AddCircle (2 : ℝ)))) :
    idxOfChar χ⁻¹ = -idxOfChar χ := by dsimp [idxOfChar]; rw [map_inv, toAdd_inv]
private lemma fourier_zero_eq_one : TauCeti.fourierPontryaginDual (T := (2 : ℝ)) 0 = 1 := by
  simpa only [toAdd_one, _root_.map_one] using
    (TauCeti.fourierPontryaginDualEquiv_apply (T := (2 : ℝ)) 1).symm
private noncomputable def pair1D (r : ℕ) : PontryaginDual.ConjPairClass (AddCircle (2 : ℝ)) :=
  Quotient.mk _ ⟨TauCeti.fourierPontryaginDual (T := (2 : ℝ)) ((r + 1 : ℕ) : ℤ), fun h ↦ by
    have hz := congrArg idxOfChar h; rw [idxOfChar_inv, idxOfChar_fourier] at hz; omega⟩
private lemma pair1D_rep_cases (r : ℕ) :
    (pair1D r).rep = TauCeti.fourierPontryaginDual (T := (2 : ℝ)) ((r + 1 : ℕ) : ℤ) ∨
      (pair1D r).rep = TauCeti.fourierPontryaginDual (T := (2 : ℝ)) (-((r + 1 : ℕ) : ℤ)) := by
  rcases PontryaginDual.ConjPairClass.eq_rep_or_eq_inv (fun h ↦ by
    have hz := congrArg idxOfChar h; rw [idxOfChar_inv, idxOfChar_fourier] at hz; omega :
    TauCeti.fourierPontryaginDual (T := (2 : ℝ)) ((r + 1 : ℕ) : ℤ) ≠ _) with h | h
  · exact Or.inl h.symm
  · right; have hi := congrArg Inv.inv h; rw [inv_inv] at hi
    change _ = (pair1D r).rep at hi
    rw [← hi, ← fourier_idxOfChar (_⁻¹), idxOfChar_inv, idxOfChar_fourier]

private noncomputable def realCharEquiv1D :
    ℕ ≃ PontryaginDual.RealCharIndex (AddCircle (2 : ℝ)) :=
  let natOf (p : PontryaginDual.ConjPairClass (AddCircle (2 : ℝ))) : ℕ :=
    (idxOfChar p.rep).natAbs - 1
  { toFun := fun j ↦ match j with
      | 0 => .selfConj ⟨1, inv_one.symm⟩
      | n + 1 => if n % 2 = 0 then .cosPart (pair1D (n / 2)) else .sinPart (pair1D (n / 2))
    invFun := fun idx ↦ match idx with
      | .selfConj _ => 0 | .cosPart p => 2 * natOf p + 1 | .sinPart p => 2 * natOf p + 2
    left_inv := fun j ↦ by
      have hl (r : ℕ) : natOf (pair1D r) = r := by
        dsimp [natOf]
        rcases pair1D_rep_cases r with h | h <;> rw [h, idxOfChar_fourier] <;> omega
      rcases j with _ | n; · rfl
      · rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm, hl] <;> omega
    right_inv := fun idx ↦ by
      have hr (p : PontryaginDual.ConjPairClass (AddCircle (2 : ℝ))) : pair1D (natOf p) = p := by
        have hz0 : idxOfChar p.rep ≠ 0 := fun hz ↦
          p.rep_ne_inv (by rw [← fourier_idxOfChar p.rep, hz, fourier_zero_eq_one, inv_one])
        have hge1 : 1 ≤ (idxOfChar p.rep).natAbs := Int.natAbs_pos.mpr hz0
        nth_rw 2 [← Quotient.out_eq p]; apply Quotient.sound
        change TauCeti.fourierPontryaginDual (T := (2 : ℝ)) ((natOf p + 1 : ℕ) : ℤ) = p.rep ∨
          TauCeti.fourierPontryaginDual (T := (2 : ℝ)) ((natOf p + 1 : ℕ) : ℤ) = p.rep⁻¹
        rw [show ((natOf p + 1 : ℕ) : ℤ) = ((idxOfChar p.rep).natAbs : ℤ) by dsimp [natOf]; omega]
        rcases Int.natAbs_eq (idxOfChar p.rep) with h | h
        · left; rw [← h, fourier_idxOfChar]
        · right; rw [show ((idxOfChar p.rep).natAbs : ℤ) = -idxOfChar p.rep by omega,
            ← idxOfChar_inv, fourier_idxOfChar]
      rcases idx with χ | p | p
      · exact congrArg PontryaginDual.RealCharIndex.selfConj <| Subtype.ext <| by
          have hz := congrArg idxOfChar χ.2; rw [idxOfChar_inv] at hz
          rw [← fourier_idxOfChar χ.1, show idxOfChar χ.1 = 0 by omega, fourier_zero_eq_one]
      · change (if (2 * natOf p) % 2 = 0 then _ else _) = _; simp [hr]
      · change (if (2 * natOf p + 1) % 2 = 0 then _ else _) = _
        simp [show (2 * natOf p + 1) % 2 = 1 by omega,
          show (2 * natOf p + 1) / 2 = natOf p by omega, hr] }

private lemma realCharFun_realCharEquiv1D_mul (j : ℕ) (x y : unitCube 1) :
    realFourierBasis1D j x * realFourierBasis1D j y =
      PontryaginDual.realCharFun (realCharEquiv1D j) (x.1 0 : AddCircle (2 : ℝ)) *
        PontryaginDual.realCharFun (realCharEquiv1D j) (y.1 0 : AddCircle (2 : ℝ)) := by
  rcases j with _ | n; · simp [realCharEquiv1D]
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · rw [show realCharEquiv1D (2 * r + 1) = .cosPart (pair1D r) by
        change (if (2 * r) % 2 = 0 then _ else _) = _; simp,
      show 2 * r + 1 = 2 * (r + 1) - 1 by omega, realFourierBasis1D_two_mul_sub_one (by omega),
      realFourierBasis1D_two_mul_sub_one (by omega),
      PontryaginDual.realCharFun_cosPart, PontryaginDual.realCharFun_cosPart]
    rcases pair1D_rep_cases r with h | h <;> rw [h, fourier_two_coe_re_im, fourier_two_coe_re_im]
    · simp
    · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
  · rw [show realCharEquiv1D (2 * r + 1 + 1) = .sinPart (pair1D r) by
        change (if (2 * r + 1) % 2 = 0 then _ else _) = _
        simp [show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega],
      show 2 * r + 1 + 1 = 2 * (r + 1) by omega, realFourierBasis1D_two_mul (by omega),
      realFourierBasis1D_two_mul (by omega),
      PontryaginDual.realCharFun_sinPart, PontryaginDual.realCharFun_sinPart]
    rcases pair1D_rep_cases r with h | h <;> rw [h, fourier_two_coe_re_im, fourier_two_coe_re_im]
    · simp
    · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg]; ring

/-- One-dimensional specialization of periodic Fourier diagonalization: continuous `2`-periodic
stationary bounded kernels on `unitCube 1` admit a `MercerDecomposition` under `witnessMeasure`
with exact eigenfunction sequence `realFourierBasis1D`. -/
theorem exists_realFourierBasis1DMercer_of_periodic {K0 : EuclideanSpace ℝ (Fin 1) → ℝ}
    {k : unitCube 1 → unitCube 1 → ℝ} {κ : ℝ} (hK0_cont : Continuous K0)
    (hper : ∀ u, K0 (u + (2 : ℝ) • EuclideanSpace.single 0 1) = K0 u)
    (hk_eq : ∀ x y : unitCube 1, k x y = K0 (x.1 - y.1)) (hk : IsStationaryBoundedKernel k κ) :
    ∃ M : MercerDecomposition k witnessMeasure, M.eigenfun = realFourierBasis1D := by
  obtain ⟨kG, hkG_c, hkG_psd, hkG_t, hkG_p⟩ :=
    exists_torusKernel_of_periodic hK0_cont (fun u j ↦ by fin_cases j; exact hper u) hk_eq hk
  let k1 : AddCircle (2 : ℝ) → AddCircle (2 : ℝ) → ℝ := fun a b ↦ kG (fun _ ↦ a) (fun _ ↦ b)
  have hk1_c : Continuous (Function.uncurry k1) := hkG_c.comp
    ((continuous_pi fun _ ↦ continuous_fst).prodMk (continuous_pi fun _ ↦ continuous_snd))
  have hk1_psd : Matrix.PosSemidef k1 := hkG_psd.submatrix (fun a _ ↦ a)
  have hk1_t : ∀ a b c, k1 (a + c) (b + c) = k1 a b :=
    fun a b c ↦ hkG_t (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c)
  let haar1 : Measure (AddCircle (2 : ℝ)) := AddCircle.haarAddCircle
  refine ⟨{
    eigenval := fun j ↦ MeasureTheory.compactAbelianEigenvalue haar1 k1 (realCharEquiv1D j)
    eigenfun := realFourierBasis1D
    eigenval_nonneg := fun j ↦
      MeasureTheory.compactAbelianEigenvalue_nonneg haar1 hk1_c hk1_psd hk1_t (realCharEquiv1D j)
    summable_eigenval := realCharEquiv1D.summable_iff.mpr
      (MeasureTheory.summable_compactAbelianEigenvalue haar1 hk1_c hk1_psd hk1_t)
    measurable_eigenfun := measurable_realFourierBasis1D
    orthonormal_eigenfun := orthonormal_realFourierBasis1D
    hasSum_kernel := fun x y ↦ by
      rw [show k x y = k1 (x.1 0 : AddCircle (2 : ℝ)) (y.1 0 : AddCircle (2 : ℝ)) by
        rw [hkG_p x y]; congr 1 <;> (ext i; fin_cases i; rfl),
        show (fun j : ℕ ↦ MeasureTheory.compactAbelianEigenvalue haar1 k1 (realCharEquiv1D j) *
            realFourierBasis1D j x * realFourierBasis1D j y) = fun j : ℕ ↦
          MeasureTheory.compactAbelianEigenvalue haar1 k1 (realCharEquiv1D j) *
          PontryaginDual.realCharFun (realCharEquiv1D j) (x.1 0 : AddCircle (2 : ℝ)) *
          PontryaginDual.realCharFun (realCharEquiv1D j) (y.1 0 : AddCircle (2 : ℝ)) by
        ext j; rw [mul_assoc, mul_assoc, realCharFun_realCharEquiv1D_mul j x y]]
      exact realCharEquiv1D.hasSum_iff.mpr
        (MeasureTheory.hasSum_compactAbelian_mercer haar1 hk1_c hk1_psd hk1_t _ _)
  }, rfl⟩

/-- Discontinuous `2`-periodic stationary positive-semidefinite kernel counterexample on
`unitCube 1`: `K0 u = 1` on `2ℤ` and `0` elsewhere defines a `2`-periodic stationary bounded
kernel with `k 0 0 = 1` whose integral quadratic form vanishes on `realFourierBasis1D`, so no
`MercerDecomposition k witnessMeasure` can have `M.eigenfun = realFourierBasis1D`. -/
theorem not_fourierMercer_of_discontinuous_periodic :
    ∃ (K0 : EuclideanSpace ℝ (Fin 1) → ℝ) (k : unitCube 1 → unitCube 1 → ℝ),
      (∀ u, (∃ z : ℤ, u 0 = 2 * (z : ℝ)) → K0 u = 1) ∧
      (∀ u, (¬ ∃ z : ℤ, u 0 = 2 * (z : ℝ)) → K0 u = 0) ∧
      (∀ x y : unitCube 1, k x y = K0 (x.1 - y.1)) ∧
      (∀ u, K0 (u + (2 : ℝ) • EuclideanSpace.single 0 1) = K0 u) ∧
      IsStationaryBoundedKernel k 1 ∧
      (∀ i : ℕ, ∫ x, ∫ y, k x y * realFourierBasis1D i x * realFourierBasis1D i y
        ∂witnessMeasure ∂witnessMeasure = 0) ∧
      ¬ ∃ M : MercerDecomposition k witnessMeasure, M.eigenfun = realFourierBasis1D := by
  classical
  let K0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ if ∃ z : ℤ, u 0 = 2 * (z : ℝ) then 1 else 0
  let k : unitCube 1 → unitCube 1 → ℝ := fun x y ↦ K0 (x.1 - y.1)
  let clsCube (x : unitCube 1) : AddCircle (2 : ℝ) := (x.1 0 : AddCircle (2 : ℝ))
  have hper (u : EuclideanSpace ℝ (Fin 1)) :
      K0 (u + (2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) = K0 u := by
    have hu0 : (u + (2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0 =
        u 0 + 2 := by simp [EuclideanSpace.single]
    exact if_congr ⟨fun ⟨z, hz⟩ ↦ ⟨z - 1, by rw [hu0] at hz; push_cast; linarith⟩,
      fun ⟨z, hz⟩ ↦ ⟨z + 1, by rw [hu0]; push_cast; linarith⟩⟩ rfl rfl
  have hk_torus (x y : unitCube 1) : k x y = if clsCube x = clsCube y then 1 else 0 :=
    if_congr (by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, PiLp.sub_apply]
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by rw [zsmul_eq_mul]; push_cast; linarith⟩,
        fun ⟨z, hz⟩ ↦ ⟨-z, by rw [zsmul_eq_mul] at hz; push_cast; linarith⟩⟩) rfl rfl
  have hk_sb : IsStationaryBoundedKernel k 1 := by
    refine ⟨fun n xs ↦ ?_, ⟨K0, fun _ _ ↦ rfl, fun x y ↦ ?_⟩, le_rfl⟩
    · let cls (r : Fin n) : AddCircle (2 : ℝ) := clsCube (xs r)
      have hmat : Matrix.of (fun r s : Fin n ↦ k (xs r) (xs s)) =
          ∑ c ∈ Finset.univ.image cls, Matrix.of (fun r s : Fin n ↦
            (if cls r = c then (1 : ℝ) else 0) * (if cls s = c then 1 else 0)) := by
        ext r s; simp only [Matrix.sum_apply, Matrix.of_apply, hk_torus]
        change (if cls r = cls s then (1 : ℝ) else 0) = _
        rw [Finset.sum_eq_single (cls r) (fun c _ hc ↦ by simp [hc.symm])
          (fun hc ↦ (hc (Finset.mem_image_of_mem cls (Finset.mem_univ r))).elim)]
        split_ifs <;> simp_all
      rw [hmat]; exact Finset.sum_induction _ (fun M ↦ Matrix.PosSemidef M)
        (fun _ _ ha hb ↦ ha.add hb) .zero fun c _ ↦ TauCeti.posSemidef_rankOne _
    · change |k x y| ≤ 1; rw [hk_torus]; split_ifs <;> norm_num
  have hae_zero (x : unitCube 1) : ∀ᵐ y ∂witnessMeasure, k x y = 0 := by
    have hm0 : Measurable (fun y : unitCube 1 ↦ y.1 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val).measurable
    let T : Set ℝ := {x.1 0 - 2, x.1 0, x.1 0 + 2}
    have hTfin : T.Finite := ((Set.finite_singleton _).insert _).insert _
    have hT0 : witnessMeasure ((fun y : unitCube 1 ↦ y.1 0) ⁻¹' T) = 0 := by
      rw [witnessMeasure_eq, Measure.map_apply continuous_projToUnitCube'.measurable
        (hTfin.measurableSet.preimage hm0), smul_apply, smul_eq_mul,
        Measure.restrict_apply' measurableSet_Icc, measure_mono_null (fun t ht ↦ by
          simpa [Set.mem_preimage, projToUnitCube_val_of_mem ht.2] using ht.1)
          (hTfin.measure_zero _), mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hT0] with y hy
    dsimp only [k, K0]; rw [PiLp.sub_apply, ite_eq_right_iff]; rintro ⟨z, hz⟩
    have hx := x.2 0; have hym := y.2 0; rw [Set.mem_Icc] at hx hym
    have hzl : -1 ≤ z := Int.le_of_sub_one_lt
      (by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith)
    have hzh : z ≤ 1 := Int.le_of_lt_add_one (by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith)
    have hy' : y.1 0 ≠ x.1 0 - 2 ∧ y.1 0 ≠ x.1 0 ∧ y.1 0 ≠ x.1 0 + 2 := by
      simpa [T, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hy
    rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl <;>
      [exact (hy'.2.2 (by push_cast at hz; linarith)).elim;
       exact (hy'.2.1 (by push_cast at hz; linarith)).elim;
       exact (hy'.1 (by push_cast at hz; linarith)).elim]
  have hint_zero (i : ℕ) (x : unitCube 1) :
      ∫ y, k x y * realFourierBasis1D i y ∂witnessMeasure = 0 := by
    rw [integral_congr_ae (f := fun y ↦ k x y * realFourierBasis1D i y) (g := fun _ ↦ (0 : ℝ))
      ((hae_zero x).mono fun y hy ↦ by simp [hy]), integral_zero]
  refine ⟨K0, k, fun u hu ↦ by simp [K0, hu], fun u hu ↦ by simp [K0, hu], fun _ _ ↦ rfl, hper,
    hk_sb, fun i ↦ by simp [show ∀ x : unitCube 1,
        ∫ y, k x y * realFourierBasis1D i x * realFourierBasis1D i y ∂witnessMeasure = 0 from
      fun x ↦ by rw [show (fun y ↦ k x y * realFourierBasis1D i x * realFourierBasis1D i y) =
        fun y ↦ realFourierBasis1D i x * (k x y * realFourierBasis1D i y) by ext; ring,
        integral_const_mul, hint_zero i x, mul_zero]], ?_⟩
  rintro ⟨M, hφ⟩
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have : CompactSpace (unitCube 1) := isCompact_iff_compactSpace.mp (isCompact_unitCube 1)
  have hμ_zero (i : ℕ) : M.eigenval i = 0 := by
    have hpt (x : unitCube 1) : M.eigenval i * realFourierBasis1D i x = 0 := by
      let F (j : ℕ) (y : unitCube 1) : ℝ :=
        M.eigenval j * realFourierBasis1D j x * realFourierBasis1D j y * realFourierBasis1D i y
      have hF_int (j : ℕ) : Integrable (F j) witnessMeasure :=
        (((continuous_const.mul (continuous_realFourierBasis1D j)).mul
          (continuous_realFourierBasis1D i))).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hF_sum : Summable (fun j : ℕ ↦ ∫ y, ‖F j y‖ ∂witnessMeasure) :=
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun j ↦ (integral_mono (hF_int j).norm (integrable_const (2 * Real.sqrt 2 *
            M.eigenval j)) fun y ↦ by
            have hb := mul_le_mul (mul_le_mul (abs_realFourierBasis1D_le j x)
              (abs_realFourierBasis1D_le j y) (abs_nonneg _) (Real.sqrt_nonneg 2))
              (abs_realFourierBasis1D_le i y) (abs_nonneg _) (by positivity)
            rw [Real.mul_self_sqrt zero_le_two] at hb
            have hle := (mul_le_mul_of_nonneg_left hb (M.eigenval_nonneg j)).trans_eq
              (show M.eigenval j * (2 * Real.sqrt 2) = 2 * Real.sqrt 2 * M.eigenval j by ring)
            simpa [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.eigenval_nonneg j), mul_assoc]
              using hle).trans_eq (by simp))
          (M.summable_eigenval.mul_left (2 * Real.sqrt 2))
      have hcomm := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
      rw [← funext fun y ↦ show k x y * realFourierBasis1D i y = ∑' j : ℕ, F j y from by
        have hs := M.hasSum_kernel x y; rw [hφ] at hs; rw [← hs.tsum_eq, ← tsum_mul_right],
        hint_zero i x] at hcomm
      simp_rw [show ∀ j : ℕ, (∫ y, F j y ∂witnessMeasure) =
          if j = i then M.eigenval i * realFourierBasis1D i x else 0 from fun j ↦ by
        rw [show F j = fun y ↦ (M.eigenval j * realFourierBasis1D j x) *
            (realFourierBasis1D j y * realFourierBasis1D i y) by ext; dsimp [F]; ring,
          integral_const_mul, orthonormal_realFourierBasis1D j i]
        split_ifs with hji <;> [subst hji; skip] <;> ring, tsum_ite_eq] at hcomm; exact hcomm.symm
    have hmul : ∫ x : unitCube 1,
        M.eigenval i * (realFourierBasis1D i x * realFourierBasis1D i x) ∂witnessMeasure = 0 := by
      simp [← mul_assoc, hpt]
    rw [integral_const_mul, orthonormal_realFourierBasis1D i i] at hmul; simpa using hmul
  let x₀ : unitCube 1 := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hk00 : k x₀ x₀ = 0 := (M.hasSum_kernel x₀ x₀).unique (by simp [hμ_zero, hasSum_zero])
  linarith [hk00, (ite_eq_left_iff.mpr fun h ↦ (h ⟨(0 : ℤ), by simp [x₀]⟩).elim : k x₀ x₀ = 1)]
end TorusFourierMercer
end Papers.arxiv_2605_05967
end
