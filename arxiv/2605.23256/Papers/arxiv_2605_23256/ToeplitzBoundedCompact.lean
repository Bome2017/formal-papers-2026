module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.Berezin
public import Papers.arxiv_2605_23256.CarlesonMeasures

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.Lp.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Bounded, Compact, and Trace-Class Toeplitz Operators on $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$

Formalization of Section 3.0–3.2 and Subsection 3.3 (`L543–549`) of
`Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`):
kernel symmetry and $L^\infty$ Toeplitz operators `toeplitzBoundedSymbol` (`L374–381`),
admissible Borel measures `IsAdmissibleToeplitzMeasure` and raw Toeplitz integrals
`toeplitzMeasureRaw` (`L383–397`), bounded Toeplitz operators `toeplitzMeasureOp` and
`isCarlesonMeasure_iff_bounded_toeplitzMeasureRaw` (`L403–442`), compactness characterization
`isCompactOperator_toeplitzMeasureOp_iff` (`L484–504`), measure Berezin transform
`measureBerezinTransform` and trace-class characterization `memSchatten_one_toeplitzMeasureOp_iff`
(`L505–540`), and $L^p(dA)$ function-symbol Toeplitz operators `toeplitzFunctionOp` (`L543–549`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None for Section 3.0–3.2 (`L373–549`).
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate InnerProduct

namespace Papers.arxiv_2605_23256

private lemma rpow_two_weighted_eq {α : ℝ} {n : ℕ}
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) ^ (2 : ℝ) =
      ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) := by
  rw [Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; congr 2; ring

private lemma integrable_norm_mul_exp_of_sq {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} {u v : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_nn : ∀ w, 0 ≤ u w) (hv_nn : ∀ w, 0 ≤ v w)
    (hum : AEStronglyMeasurable u μ) (hvm : AEStronglyMeasurable v μ)
    (hu : Integrable (fun w ↦ u w ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ)
    (hv : Integrable (fun w ↦ v w ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ) :
    Integrable (fun w ↦ u w * v w * Real.exp (-‖w‖ ^ 2 / α)) μ := by
  refine ((hu.add hv).div_const 2).mono' ((hum.mul hvm).mul (Continuous.aestronglyMeasurable
    (by fun_prop))) (ae_of_all _ fun w ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hu_nn w) (hv_nn w)) (Real.exp_nonneg _))]
  nlinarith [sq_nonneg (u w - v w), Real.exp_nonneg (-‖w‖ ^ 2 / α)]

/-! ### 1. Kernel Reality/Symmetry and $L^\infty$ Toeplitz Operator (`L374–381`) -/

section BoundedSymbol

/-- The pluriharmonic reproducing kernel is real-valued:
`conj (K_{ph,α}(z, w)) = K_{ph,α}(z, w)`. -/
theorem conj_pluriharmonicKernel {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z w : EuclideanSpace ℂ (Fin n)) :
    conj (pluriharmonicKernel α n z w) = pluriharmonicKernel α n z w := by
  rw [pluriharmonicKernel_apply]
  simp only [map_sub, map_add, map_one, ← Complex.exp_conj, map_div₀,
    Complex.conj_ofReal, inner_conj_symm]
  ring

/-- Symmetry of the pluriharmonic reproducing kernel:
`K_{ph,α}(z, w) = K_{ph,α}(w, z)`. -/
theorem pluriharmonicKernel_comm {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z w : EuclideanSpace ℂ (Fin n)) :
    pluriharmonicKernel α n z w = pluriharmonicKernel α n w z := by
  rw [pluriharmonicKernel_apply, pluriharmonicKernel_apply, add_comm]

private theorem gaussianMeasure_absolutelyContinuous_volume (α p : ℝ) (n : ℕ) :
    gaussianMeasure α p n ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Toeplitz operator `T_g : PH^2_α(ℂⁿ) →L[ℂ] PH^2_α(ℂⁿ)` with bounded symbol
`g ∈ L^∞(ℂⁿ, dA)`, defined by `T_g f = P^{ph}_{2,α}(g f)` (`L374–378`). -/
def toeplitzBoundedSymbol (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (g : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n :=
  let g_gauss : Lp ℂ ∞ (gaussianMeasure α 2 n) :=
    MeasureTheory.Lp.linftyOfAbsolutelyContinuous ℂ
      (gaussianMeasure_absolutelyContinuous_volume α 2 n) g
  pluriharmonicProj α n ∘L MeasureTheory.Lp.multiplicationOperator g_gauss ∘L
    (PluriharmonicFock.toLpₗᵢ α n).toContinuousLinearMap

/-- Operator norm bound `‖T_g‖ ≤ ‖g‖_∞` (`L378`). -/
theorem norm_toeplitzBoundedSymbol_le (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (g : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    ‖toeplitzBoundedSymbol α n g‖ ≤ ‖g‖ := by
  let g_gauss := MeasureTheory.Lp.linftyOfAbsolutelyContinuous ℂ
    (gaussianMeasure_absolutelyContinuous_volume α 2 n) g
  have hproj : ‖pluriharmonicProj α n‖ ≤ 1 := by
    rw [pluriharmonicProj_def]; exact Submodule.orthogonalProjectionOnto_norm_le _
  have hmul : ‖MeasureTheory.Lp.multiplicationOperator (E := ℂ) g_gauss‖ ≤ ‖g‖ :=
    (MeasureTheory.Lp.norm_multiplicationOperator_le g_gauss).trans
      (MeasureTheory.Lp.norm_linftyOfAbsolutelyContinuous_le _ g)
  have hto : ‖(PluriharmonicFock.toLpₗᵢ α n).toContinuousLinearMap‖ ≤ 1 :=
    (PluriharmonicFock.toLpₗᵢ α n).norm_toContinuousLinearMap_le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ 1 * (‖MeasureTheory.Lp.multiplicationOperator (E := ℂ) g_gauss‖ *
          ‖(PluriharmonicFock.toLpₗᵢ α n).toContinuousLinearMap‖) :=
        mul_le_mul hproj (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖g‖ * 1) := by gcongr
    _ = ‖g‖ := by ring

/-- Inner product representation of `toeplitzBoundedSymbol`:
`⟪h, T_g f⟫_ℂ = ∫ w, conj (h w) * (g w * f w) ∂gaussianMeasure α 2 n`. -/
theorem inner_toeplitzBoundedSymbol_right {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (g : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (h f : PluriharmonicFock α n) :
    ⟪h, toeplitzBoundedSymbol α n g f⟫_ℂ =
      ∫ w, conj (h w) * (g w * f w) ∂gaussianMeasure α 2 n := by
  let g_gauss := MeasureTheory.Lp.linftyOfAbsolutelyContinuous ℂ
    (gaussianMeasure_absolutelyContinuous_volume α 2 n) g
  change ⟪h, pluriharmonicProj α n
    (MeasureTheory.Lp.multiplicationOperator g_gauss f.toLp)⟫_ℂ = _
  rw [inner_pluriharmonicProj_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_ae_eq, f.coeFn_ae_eq,
    MeasureTheory.Lp.multiplicationOperator_ae g_gauss f.toLp,
    MeasureTheory.Lp.coeFn_linftyOfAbsolutelyContinuous (𝕜 := ℂ)
      (gaussianMeasure_absolutelyContinuous_volume α 2 n) g] with w hw hf hmul hg
  change ⟪(h.toLp : _ → _) w,
    (MeasureTheory.Lp.multiplicationOperator g_gauss f.toLp : _ → _) w⟫_ℂ = _
  rw [hmul, hw, RCLike.inner_apply, smul_eq_mul, hg, hf, mul_comm]

/-- Integral kernel representation of `T_g f z` (`L380`). -/
theorem toeplitzBoundedSymbol_apply {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (g : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    toeplitzBoundedSymbol α n g f z =
      ((α * Real.pi)⁻¹ ^ n : ℂ) *
        ∫ w, f w * g w * pluriharmonicKernel α n z w *
          ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) := by
  rw [← inner_pluriharmonicKernel_left z (toeplitzBoundedSymbol α n g f),
    inner_toeplitzBoundedSymbol_right, integral_gaussianMeasure hα.out two_pos n,
    Complex.real_smul]
  have hcoeff : (((2 / (2 * Real.pi * α)) ^ n : ℝ) : ℂ) = ((α * Real.pi)⁻¹ ^ n : ℂ) := by
    push_cast; congr 1
    rw [show (2 : ℂ) / (2 * (Real.pi : ℂ) * (α : ℂ)) = ((α : ℂ) * (Real.pi : ℂ))⁻¹ by
      field_simp]
  rw [hcoeff]; congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [conj_pluriharmonicKernel, Complex.real_smul,
    show (-2 * ‖w‖ ^ 2 / (2 * α)) = -‖w‖ ^ 2 / α by ring]
  ring

end BoundedSymbol

/-! ### 2. Measure Admissibility and Raw Measure Toeplitz Operator (`L383–397`) -/

section MeasureAdmissibility

/-- A Borel measure `μ` on `ℂⁿ` satisfies the kernel integrability admissibility condition
(`eq:condition-for-measures-for-toeplitz-operator`, `L387–390`) if
`∫ |K_{ph,α}(z, w)|^2 exp (-‖w‖^2 / α) dμ(w) < ∞` for every `z ∈ ℂⁿ`. -/
@[expose] def IsAdmissibleToeplitzMeasure (α : ℝ) (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∀ z : EuclideanSpace ℂ (Fin n),
    Integrable (fun w ↦
      ‖Complex.exp (⟪z, w⟫_ℂ / (α : ℂ)) + Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) - 1‖ ^ 2 *
        Real.exp (-‖w‖ ^ 2 / α)) μ

theorem isAdmissibleToeplitzMeasure_def (α : ℝ) (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) :
    IsAdmissibleToeplitzMeasure α n μ ↔
      ∀ z : EuclideanSpace ℂ (Fin n),
        Integrable (fun w ↦
          ‖Complex.exp (⟪z, w⟫_ℂ / (α : ℂ)) + Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) - 1‖ ^ 2 *
            Real.exp (-‖w‖ ^ 2 / α)) μ :=
  Iff.rfl

/-- Characterization of `IsAdmissibleToeplitzMeasure` in terms of `pluriharmonicKernel`. -/
@[simp] theorem isAdmissibleToeplitzMeasure_iff {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} :
    IsAdmissibleToeplitzMeasure α n μ ↔
      ∀ z : EuclideanSpace ℂ (Fin n),
        Integrable (fun w ↦ ‖pluriharmonicKernel α n z w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ := by
  simp only [isAdmissibleToeplitzMeasure_def, pluriharmonicKernel_apply]

/-- Setting `z = 0` in `IsAdmissibleToeplitzMeasure` yields `μ`-integrability of
`w ↦ exp (-‖w‖^2 / α)` (`L396`). -/
theorem IsAdmissibleToeplitzMeasure.integrable_exp {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsAdmissibleToeplitzMeasure α n μ) :
    Integrable (fun w ↦ Real.exp (-‖w‖ ^ 2 / α)) μ := by
  refine (hμ 0).congr (ae_of_all _ fun w ↦ ?_)
  simp only [inner_zero_left, inner_zero_right, zero_div, Complex.exp_zero]; norm_num

/-- For an admissible measure `μ`, `w ↦ ‖K_{ph,α}(z, w)‖ * exp (-‖w‖^2 / α)` is `μ`-integrable
for every `z ∈ ℂⁿ` (`L392–395`). -/
theorem IsAdmissibleToeplitzMeasure.integrable_norm_kernel_mul_exp {α : ℝ} [Fact (0 < α)]
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsAdmissibleToeplitzMeasure α n μ)
    (z : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun w ↦ ‖pluriharmonicKernel α n z w‖ * Real.exp (-‖w‖ ^ 2 / α)) μ := by
  have hone : Integrable (fun w ↦ (1 : ℝ) ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ := by
    simpa only [one_pow, one_mul] using hμ.integrable_exp
  simpa only [mul_one] using integrable_norm_mul_exp_of_sq (fun _ ↦ norm_nonneg _)
    (fun _ ↦ zero_le_one) (pluriharmonicKernel α n z).continuous.norm.aestronglyMeasurable
    aestronglyMeasurable_const (isAdmissibleToeplitzMeasure_iff.mp hμ z) hone

/-- For an admissible measure `μ`, the raw Toeplitz integrand
`w ↦ K_{ph,α}(z, w) * f w * exp (-‖w‖^2 / α)` is `μ`-integrable for every `z ∈ ℂⁿ` and every
`f` in the linear span of reproducing kernels (`L397`). -/
theorem IsAdmissibleToeplitzMeasure.integrable_kernel_mul_span_mul_exp {α : ℝ} [Fact (0 < α)]
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsAdmissibleToeplitzMeasure α n μ)
    (z : EuclideanSpace ℂ (Fin n)) {f : PluriharmonicFock α n}
    (hf : f ∈ Submodule.span ℂ (Set.range (pluriharmonicKernel α n))) :
    Integrable (fun w ↦ pluriharmonicKernel α n z w * f w *
      ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)) μ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨u, rfl⟩
    have hdom := integrable_norm_mul_exp_of_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (pluriharmonicKernel α n z).continuous.norm.aestronglyMeasurable
      (pluriharmonicKernel α n u).continuous.norm.aestronglyMeasurable
      (isAdmissibleToeplitzMeasure_iff.mp hμ z) (isAdmissibleToeplitzMeasure_iff.mp hμ u)
    refine hdom.mono' ((((pluriharmonicKernel α n z).continuous.mul
      (pluriharmonicKernel α n u).continuous).mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  · exact (integrable_zero _ ℂ μ).congr (ae_of_all _ fun _ ↦ by simp)
  · intro f₁ f₂ _ _ h₁ h₂
    exact (h₁.add h₂).congr (ae_of_all _ fun w ↦ by
      simp only [Pi.add_apply, PluriharmonicFock.add_apply]; ring)
  · intro c f₁ _ h₁
    exact (h₁.const_mul c).congr (ae_of_all _ fun w ↦ by
      simp only [PluriharmonicFock.smul_apply]; ring)

/-- Raw measure Toeplitz operator
`T_μ(f)(z) = ∫ w, K_{ph,α}(z, w) * f w * exp (-‖w‖^2 / α) ∂μ` (`L385`). -/
@[expose] def toeplitzMeasureRaw (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ w, pluriharmonicKernel α n z w * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ

theorem toeplitzMeasureRaw_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    toeplitzMeasureRaw α n μ f z =
      ∫ w, pluriharmonicKernel α n z w * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := rfl

/-- Every `p`-Carleson measure (`0 < α`, `0 < p`) is finite on compact sets. -/
theorem IsCarlesonMeasure.isFiniteMeasureOnCompacts {α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α p n μ) :
    IsFiniteMeasureOnCompacts μ := by
  obtain ⟨C, hCpos, hC⟩ := hμ
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  have hsub : K ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) (max R 0 + 1) := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]
    exact (mem_closedBall_zero_iff.mp (hKR hz)).trans_lt
      (lt_add_of_le_of_pos (le_max_left R 0) one_pos)
  exact (measure_mono hsub).trans_lt
    ((measure_ball_le_of_carleson_const hα hp hCpos hC 0 (max R 0 + 1)).trans_lt
      ENNReal.ofReal_lt_top)

/-- Every `2`-Carleson measure (`α > 0`) satisfies `IsAdmissibleToeplitzMeasure α n μ`. -/
theorem IsCarlesonMeasure.isAdmissibleToeplitzMeasure {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ) :
    IsAdmissibleToeplitzMeasure α n μ := by
  rw [isAdmissibleToeplitzMeasure_iff]; intro z
  have hm : MemLp (pluriharmonicKernel α n z : EuclideanSpace ℂ (Fin n) → ℂ)
      (ENNReal.ofReal 2) (gaussianMeasure α 2 n) := by simpa using (pluriharmonicKernel α n z).memLp
  exact (integrable_weighted_rpow_of_isCarlesonMeasure (hp := two_pos) hμ
    (pluriharmonicKernel α n z).isPluriharmonic hm).congr
    (ae_of_all _ fun w ↦ rpow_two_weighted_eq _ w)

end MeasureAdmissibility

/-! ### 3. Bounded Toeplitz Operator $T_\mu$ (`L403–442`) -/

section MeasureToeplitzOp

private lemma integrable_norm_sq_mul_exp_of_isCarleson {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (f : PluriharmonicFock α n) :
    Integrable (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ := by
  have hm : MemLp (f : EuclideanSpace ℂ (Fin n) → ℂ) (ENNReal.ofReal 2)
      (gaussianMeasure α 2 n) := by simpa using f.memLp
  exact (integrable_weighted_rpow_of_isCarlesonMeasure (hp := two_pos) hμ f.isPluriharmonic
    hm).congr (ae_of_all _ fun w ↦ rpow_two_weighted_eq _ w)

private lemma eLpNorm_ofReal_two_coeFn {α : ℝ} {n : ℕ} (f : PluriharmonicFock α n) :
    (eLpNorm (f : EuclideanSpace ℂ (Fin n) → ℂ) (ENNReal.ofReal 2)
      (gaussianMeasure α 2 n)).toReal = ‖f‖ := by
  rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
    eLpNorm_congr_ae f.coeFn_ae_eq.symm, ← Lp.norm_def, f.norm_toLp]

private lemma exists_carleson_const_sq_bound {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PluriharmonicFock α n,
      ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ ≤ C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := (isCarlesonMeasure_iff_integral two_pos (μ := μ)).mp hμ
  refine ⟨C, hCpos, fun f ↦ ?_⟩
  obtain ⟨_, hbound⟩ := hC f f.isPluriharmonic (by simpa using f.memLp)
  rw [eLpNorm_ofReal_two_coeFn, one_div, integral_congr_ae (ae_of_all _ fun w ↦
    rpow_two_weighted_eq _ w)] at hbound
  have hsq_nn : 0 ≤ ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsq_nn _) hbound (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← Real.rpow_mul hsq_nn, inv_mul_cancel₀ two_ne_zero, Real.rpow_one, Real.rpow_two,
    mul_pow] at hrpow

private lemma integrable_conj_mul_exp_of_isCarleson {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (g f : PluriharmonicFock α n) :
    Integrable (fun w ↦ conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)) μ := by
  have hdom := integrable_norm_mul_exp_of_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    g.continuous.norm.aestronglyMeasurable f.continuous.norm.aestronglyMeasurable
    (integrable_norm_sq_mul_exp_of_isCarleson hμ g)
    (integrable_norm_sq_mul_exp_of_isCarleson hμ f)
  refine hdom.mono' ((((Complex.continuous_conj.comp g.continuous).mul f.continuous).mul
    (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

private lemma norm_integral_conj_mul_exp_le_of_integrable {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} {g f : PluriharmonicFock α n}
    (hg : Integrable (fun w ↦ ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ)
    (hf : Integrable (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ) :
    ‖∫ w, conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ‖ ^ 2 ≤
      (∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ) *
        (∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ) := by
  let A := ∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ
  let B := ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ
  let I := ∫ w, ‖g w‖ * ‖f w‖ * Real.exp (-‖w‖ ^ 2 / α) ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hI_int := integrable_norm_mul_exp_of_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    g.continuous.norm.aestronglyMeasurable f.continuous.norm.aestronglyMeasurable hg hf
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have hnorm_le_I :
      ‖∫ w, conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ‖ ≤ I :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only; rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := fun t ↦ by
    have hge : 0 ≤ ∫ w, (t ^ 2 * (‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) -
        2 * t * (‖g w‖ * ‖f w‖ * Real.exp (-‖w‖ ^ 2 / α)) +
        ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) ∂μ :=
      (integral_nonneg fun w ↦
        mul_nonneg (sq_nonneg (t * ‖g w‖ - ‖f w‖)) (Real.exp_nonneg _)).trans_eq
        (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
    have h12 : Integrable (fun w ↦ t ^ 2 * (‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) -
        2 * t * (‖g w‖ * ‖f w‖ * Real.exp (-‖w‖ ^ 2 / α))) μ :=
      (hg.const_mul (t ^ 2)).sub (hI_int.const_mul (2 * t))
    have hadd := integral_add h12 hf
    have hsub := integral_sub (hg.const_mul (t ^ 2)) (hI_int.const_mul (2 * t))
    rw [integral_const_mul, integral_const_mul] at hsub
    linarith
  have hI_sq : I ^ 2 ≤ A * B := by
    rcases hA.eq_or_lt with hA0 | hApos
    · have hI0 : I = 0 := by_contra fun hIne ↦ by
        have hIpos : 0 < I := lt_of_le_of_ne hI (Ne.symm hIne)
        have hq := hquad ((B + 1) / (2 * I))
        rw [← hA0, mul_zero, zero_sub] at hq
        have hmul := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * I)
        field_simp [hIpos.ne'] at hmul; linarith
      rw [hI0, ← hA0]; norm_num
    · have hq := mul_nonneg hApos.le (hquad (I / A))
      field_simp [hApos.ne'] at hq; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_I 2).trans hI_sq

private lemma norm_integral_conj_mul_exp_le {α : ℝ} {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ) {C : ℝ}
    (hC : ∀ f : PluriharmonicFock α n,
      ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ ≤ C ^ 2 * ‖f‖ ^ 2)
    (g f : PluriharmonicFock α n) :
    ‖∫ w, conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ‖ ≤
      C ^ 2 * ‖g‖ * ‖f‖ := by
  have hsq := norm_integral_conj_mul_exp_le_of_integrable
    (integrable_norm_sq_mul_exp_of_isCarleson hμ g)
    (integrable_norm_sq_mul_exp_of_isCarleson hμ f)
  have hprod : (∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ) *
      (∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ) ≤ (C ^ 2 * ‖g‖ * ‖f‖) ^ 2 :=
    (mul_le_mul (hC g) (hC f) (integral_nonneg fun _ ↦ by positivity)
      (by positivity)).trans_eq (by ring)
  exact le_of_sq_le_sq (hsq.trans hprod) (by positivity)

private def toeplitzSesqDual {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    {C : ℝ} (hC : ∀ f : PluriharmonicFock α n,
      ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ ≤ C ^ 2 * ‖f‖ ^ 2)
    (f : PluriharmonicFock α n) : PluriharmonicFock α n →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ w, conj (f w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ
      map_add' := fun g₁ g₂ ↦ by
        rw [← integral_add (integrable_conj_mul_exp_of_isCarleson hμ f g₁)
          (integrable_conj_mul_exp_of_isCarleson hμ f g₂)]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [PluriharmonicFock.add_apply]; ring)
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [PluriharmonicFock.smul_apply]; ring) }
    (C ^ 2 * ‖f‖) (norm_integral_conj_mul_exp_le hμ hC f)

private def toeplitzSesqBilin {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    PluriharmonicFock α n →L⋆[ℂ] PluriharmonicFock α n →L[ℂ] ℂ :=
  let C := (exists_carleson_const_sq_bound hμ).choose
  let hC := (exists_carleson_const_sq_bound hμ).choose_spec
  LinearMap.mkContinuous
    { toFun := toeplitzSesqDual μ hμ hC.2
      map_add' := fun f₁ f₂ ↦ by
        ext g
        simp only [toeplitzSesqDual, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, add_apply]
        rw [← integral_add (integrable_conj_mul_exp_of_isCarleson hμ f₁ g)
          (integrable_conj_mul_exp_of_isCarleson hμ f₂ g)]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [PluriharmonicFock.add_apply, map_add]; ring)
      map_smul' := fun c f ↦ by
        ext g
        simp only [toeplitzSesqDual, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, smul_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [PluriharmonicFock.smul_apply, map_mul]; ring) }
    (C ^ 2) (fun f ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      norm_integral_conj_mul_exp_le hμ hC.2 f g)

/-- Bounded Toeplitz operator `T_μ : PH^2_α(ℂⁿ) →L[ℂ] PH^2_α(ℂⁿ)` associated with a
`2`-Carleson measure `μ`, constructed via Riesz representation on the sesquilinear form
`B(g, f) = ∫ conj (g w) * f w * exp (-‖w‖^2 / α) ∂μ` (`L423–430`). -/
def toeplitzMeasureOp (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n :=
  InnerProductSpace.continuousLinearMapOfBilin (toeplitzSesqBilin μ hμ)

/-- Weak inner-product formula for `toeplitzMeasureOp`:
`⟪g, T_μ f⟫_ℂ = ∫ w, conj (g w) * f w * exp (-‖w‖^2 / α) ∂μ`. -/
theorem inner_toeplitzMeasureOp {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (g f : PluriharmonicFock α n) :
    ⟪g, toeplitzMeasureOp α n μ hμ f⟫_ℂ =
      ∫ w, conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [← inner_conj_symm g (toeplitzMeasureOp α n μ hμ f), toeplitzMeasureOp,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  change conj (∫ w, conj (f w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ) = _
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring

private theorem inner_self_toeplitzMeasureOp {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (f : PluriharmonicFock α n) :
    ⟪f, toeplitzMeasureOp α n μ hμ f⟫_ℂ =
      ((∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ : ℝ) : ℂ) := by
  rw [inner_toeplitzMeasureOp, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only; rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- Quadratic form identity for `toeplitzMeasureOp`:
`(⟪f, T_μ f⟫_ℂ).re = ∫ w, ‖f w‖ ^ 2 * exp (-‖w‖^2 / α) ∂μ`. -/
theorem re_inner_self_toeplitzMeasureOp {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (f : PluriharmonicFock α n) :
    (⟪f, toeplitzMeasureOp α n μ hμ f⟫_ℂ).re =
      ∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ := by
  rw [inner_self_toeplitzMeasureOp, Complex.ofReal_re]

/-- `toeplitzMeasureOp` is a positive operator on `PluriharmonicFock α n`. -/
theorem toeplitzMeasureOp_isPositive {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    (toeplitzMeasureOp α n μ hμ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro f
  have heq : ⟪toeplitzMeasureOp α n μ hμ f, f⟫_ℂ =
      ((∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ : ℝ) : ℂ) := by
    rw [← inner_conj_symm _ f, inner_self_toeplitzMeasureOp, Complex.conj_ofReal]
  rw [heq, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ ↦ by positivity⟩

/-- `toeplitzMeasureOp` is self-adjoint on `PluriharmonicFock α n`. -/
theorem toeplitzMeasureOp_isSelfAdjoint {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    IsSelfAdjoint (toeplitzMeasureOp α n μ hμ) :=
  (toeplitzMeasureOp_isPositive μ hμ).isSelfAdjoint

/-- Pointwise integral kernel evaluation of `toeplitzMeasureOp` (`L429`). -/
theorem toeplitzMeasureOp_apply (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    toeplitzMeasureOp α n μ hμ f z = toeplitzMeasureRaw α n μ f z := by
  rw [← inner_pluriharmonicKernel_left z (toeplitzMeasureOp α n μ hμ f),
    inner_toeplitzMeasureOp, toeplitzMeasureRaw_def]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [conj_pluriharmonicKernel])

/-- Uniqueness of `toeplitzMeasureOp` from agreement with `toeplitzMeasureRaw` on the dense
linear span of reproducing kernels. -/
theorem eq_toeplitzMeasureOp_of_eqOn_span {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n}
    (hT : ∀ f ∈ Submodule.span ℂ (Set.range (pluriharmonicKernel α n)), ∀ z,
      T f z = toeplitzMeasureRaw α n μ f z) :
    T = toeplitzMeasureOp α n μ hμ := by
  have hdense : Dense (Submodule.span ℂ (Set.range (pluriharmonicKernel α n)) :
      Set (PluriharmonicFock α n)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_span_pluriharmonicKernel α n)
  exact ContinuousLinearMap.ext_on hdense fun f hf ↦ PluriharmonicFock.ext fun z ↦
    (hT f (Submodule.subset_span hf) z).trans (toeplitzMeasureOp_apply α n μ hμ f z).symm

private lemma inner_eq_integral_of_mem_span {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ_adm : IsAdmissibleToeplitzMeasure α n μ)
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n}
    (hT : ∀ f ∈ Submodule.span ℂ (Set.range (pluriharmonicKernel α n)), ∀ z,
      T f z = toeplitzMeasureRaw α n μ f z)
    {g h : PluriharmonicFock α n}
    (hg : g ∈ Submodule.span ℂ (Set.range (pluriharmonicKernel α n)))
    (hh : h ∈ Submodule.span ℂ (Set.range (pluriharmonicKernel α n))) :
    Integrable (fun w ↦ conj (h w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)) μ ∧
      ⟪h, T g⟫_ℂ = ∫ w, conj (h w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨z, rfl⟩
    refine ⟨(hμ_adm.integrable_kernel_mul_span_mul_exp z hg).congr (ae_of_all _ fun w ↦ by
        dsimp only; rw [conj_pluriharmonicKernel]), ?_⟩
    rw [inner_pluriharmonicKernel_left, hT g hg z, toeplitzMeasureRaw_def]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [conj_pluriharmonicKernel])
  · refine ⟨(integrable_zero _ ℂ μ).congr (ae_of_all _ fun _ ↦ by simp), ?_⟩
    simp only [inner_zero_left, PluriharmonicFock.zero_apply, map_zero, zero_mul, integral_zero]
  · rintro h₁ h₂ - - ⟨hi₁, he₁⟩ ⟨hi₂, he₂⟩
    have hadd : ∀ w, conj ((h₁ + h₂) w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) =
        conj (h₁ w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) +
          conj (h₂ w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) := fun w ↦ by
      simp only [PluriharmonicFock.add_apply, map_add]; ring
    refine ⟨(hi₁.add hi₂).congr (ae_of_all _ fun w ↦ (hadd w).symm), ?_⟩
    rw [inner_add_left, he₁, he₂, ← integral_add hi₁ hi₂]
    exact integral_congr_ae (ae_of_all _ fun w ↦ (hadd w).symm)
  · rintro c h₁ - ⟨hi₁, he₁⟩
    have hsm : ∀ w, conj ((c • h₁) w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) =
        conj c * (conj (h₁ w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)) := fun w ↦ by
      simp only [PluriharmonicFock.smul_apply, map_mul]; ring
    refine ⟨(hi₁.const_mul (conj c)).congr (ae_of_all _ fun w ↦ (hsm w).symm), ?_⟩
    rw [inner_smul_left, he₁, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ (hsm w).symm)

/-- **Proposition `prop:correspondence-between-FC-measures-and-boundedness` (`L403–442`)**:
for an admissible positive Borel measure `μ` on `ℂⁿ`, `μ` is `2`-Carleson if and only if
`toeplitzMeasureRaw α n μ` extends from the span of reproducing kernels to a bounded linear
operator on `PluriharmonicFock α n`. -/
theorem isCarlesonMeasure_iff_bounded_toeplitzMeasureRaw (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ_adm : IsAdmissibleToeplitzMeasure α n μ) :
    IsCarlesonMeasure α 2 n μ ↔
      ∃ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n,
        ∀ f ∈ Submodule.span ℂ (Set.range (pluriharmonicKernel α n)), ∀ z,
          T f z = toeplitzMeasureRaw α n μ f z := by
  constructor
  · intro hμ
    exact ⟨toeplitzMeasureOp α n μ hμ, fun f _ z ↦ toeplitzMeasureOp_apply α n μ hμ f z⟩
  · rintro ⟨T, hT⟩
    let S := Submodule.span ℂ (Set.range (pluriharmonicKernel α n))
    have hspan_bound : ∀ g ∈ S,
        ∫⁻ w, ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) ∂μ ≤
          ENNReal.ofReal (‖T‖ * ‖g‖ ^ 2) := fun g hg ↦ by
      obtain ⟨hint_c, heq⟩ := inner_eq_integral_of_mem_span hμ_adm hT hg hg
      have heq_real : ⟪g, T g⟫_ℂ =
          ((∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ : ℝ) : ℂ) := by
        rw [heq, ← integral_complex_ofReal]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul])
      have hint_r : Integrable (fun w ↦ ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ :=
        (RCLike.reCLM.integrable_comp hint_c).congr (ae_of_all _ fun w ↦ by
          change (conj (g w) * g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)).re = _
          rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re])
      have hreal_le : ∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ ≤ ‖T‖ * ‖g‖ ^ 2 := by
        have hnn : 0 ≤ ∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ :=
          integral_nonneg fun _ ↦ by positivity
        calc ∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ
            = ‖((∫ w, ‖g w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hnn]
          _ = ‖⟪g, T g⟫_ℂ‖ := by rw [← heq_real]
          _ ≤ ‖g‖ * (‖T‖ * ‖g‖) := (norm_inner_le_norm _ _).trans (by gcongr; exact T.le_opNorm g)
          _ = ‖T‖ * ‖g‖ ^ 2 := by ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    let C : ℝ := Real.sqrt ‖T‖ + 1
    have hCpos : 0 < C := by positivity
    have hT_le_Csq : ‖T‖ ≤ C ^ 2 := by
      nlinarith [Real.sq_sqrt (norm_nonneg T), Real.sqrt_nonneg ‖T‖]
    refine ⟨C, hCpos, fun f hf hm ↦ ?_⟩
    have hm2 : MemLp f 2 (gaussianMeasure α 2 n) := by simpa using hm
    let F : PluriharmonicFock α n := PluriharmonicFock.ofPluriharmonic hf hm2
    have hF_fun : (F : EuclideanSpace ℂ (Fin n) → ℂ) = f :=
      funext (PluriharmonicFock.ofPluriharmonic_apply hf hm2)
    have hdense : Dense (S : Set (PluriharmonicFock α n)) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (topologicalClosure_span_pluriharmonicKernel α n)
    have hex : ∀ m : ℕ, ∃ g : PluriharmonicFock α n, g ∈ S ∧ dist g F < 1 / ((m : ℝ) + 1) :=
      fun m ↦ by
        obtain ⟨b, hb, hdb⟩ :=
          Metric.mem_closure_iff.mp (hdense F) (1 / ((m : ℝ) + 1)) (by positivity)
        exact ⟨b, hb, by rwa [dist_comm]⟩
    choose g hgS hg_dist using hex
    have hg_tend : Tendsto g atTop (𝓝 F) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun m hmN ↦ (hg_dist m).trans (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmN)) hN)⟩
    have hg_pt : ∀ w, Tendsto (fun m ↦ g m w) atTop (𝓝 (f w)) := fun w ↦ by
      rw [← hF_fun, tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (g := fun m ↦ ‖pluriharmonicKernel α n w‖ * ‖g m - F‖)
        (fun _ ↦ norm_nonneg _)
        (fun m ↦ by
          rw [← PluriharmonicFock.sub_apply, ← inner_pluriharmonicKernel_left w (g m - F)]
          exact norm_inner_le_norm _ _)
        (by simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend).const_mul ‖pluriharmonicKernel α n w‖)
    let ψ : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α))
    have hfatou : ∫⁻ w, ψ w ∂μ ≤ ENNReal.ofReal (‖T‖ * ‖F‖ ^ 2) := by
      have hlim : ψ = fun w ↦ liminf (fun m ↦
          ENNReal.ofReal (‖g m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α))) atTop := funext fun w ↦
        (ENNReal.continuous_ofReal.tendsto _ |>.comp
          (((hg_pt w).norm.pow 2).mul tendsto_const_nhds)).liminf_eq.symm
      have hrhs : Tendsto (fun m ↦ ENNReal.ofReal (‖T‖ * ‖g m‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (‖T‖ * ‖F‖ ^ 2))) :=
        ENNReal.continuous_ofReal.tendsto _ |>.comp (tendsto_const_nhds.mul (hg_tend.norm.pow 2))
      rw [hlim]
      refine (lintegral_liminf_le fun m ↦
        (((g m).continuous.norm.pow 2).mul (by fun_prop)).measurable.ennreal_ofReal).trans ?_
      rw [← hrhs.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall fun m ↦ hspan_bound (g m) (hgS m))
    have hF_norm : ENNReal.ofReal ‖F‖ = eLpNorm f (ENNReal.ofReal 2) (gaussianMeasure α 2 n) := by
      rw [← eLpNorm_ofReal_two_coeFn F, hF_fun, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne]
    rw [show (∫⁻ w, ENNReal.ofReal ((‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) ^ (2 : ℝ)) ∂μ) =
      ∫⁻ w, ψ w ∂μ from lintegral_congr fun w ↦ by dsimp only [ψ]; rw [rpow_two_weighted_eq]]
    calc (∫⁻ w, ψ w ∂μ) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal (‖T‖ * ‖F‖ ^ 2) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hfatou (by positivity)
      _ ≤ ENNReal.ofReal (C ^ 2 * ‖F‖ ^ 2) ^ (1 / (2 : ℝ)) := by gcongr
      _ = ENNReal.ofReal (C * ‖F‖) := by
          rw [← mul_pow, ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
      _ = ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal 2) (gaussianMeasure α 2 n) := by
          rw [ENNReal.ofReal_mul hCpos.le, hF_norm]

/-- Full characterization of `2`-Carleson measures via `toeplitzMeasureRaw` without
pre-assuming admissibility. -/
theorem isCarlesonMeasure_iff_admissible_and_bounded_toeplitzMeasureRaw (α : ℝ) [Fact (0 < α)]
    (n : ℕ) (μ : Measure (EuclideanSpace ℂ (Fin n))) :
    IsCarlesonMeasure α 2 n μ ↔
      IsAdmissibleToeplitzMeasure α n μ ∧
        ∃ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n,
          ∀ f ∈ Submodule.span ℂ (Set.range (pluriharmonicKernel α n)), ∀ z,
            T f z = toeplitzMeasureRaw α n μ f z :=
  ⟨fun hμ ↦ ⟨hμ.isAdmissibleToeplitzMeasure,
      (isCarlesonMeasure_iff_bounded_toeplitzMeasureRaw α n μ
        hμ.isAdmissibleToeplitzMeasure).mp hμ⟩,
    fun ⟨hadm, hT⟩ ↦ (isCarlesonMeasure_iff_bounded_toeplitzMeasureRaw α n μ hadm).mpr hT⟩

end MeasureToeplitzOp

/-! ### 4. Compactness Characterization (`L484–504`) -/

section Compactness

private lemma countable_orthonormal_hilbertBasis {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [SeparableSpace H]
    (v : ι → H) (hv : Orthonormal 𝕜 v) : Countable ι := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hd : ∀ i : ι, ∃ y : D, y.1 ∈ ball (v i) (1 / 2) := fun i ↦ by
    obtain ⟨y, hyB, hyD⟩ := hDd.inter_open_nonempty _ (isOpen_ball (ε := 1 / 2))
      ⟨v i, mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    exact ⟨⟨y, hyD⟩, hyB⟩
  choose d hd using hd
  have hinj : Function.Injective d := fun i j hij ↦ by
    by_contra hne
    have hdist : dist (v i) (v j) < 1 := (dist_triangle (v i) (d i).1 (v j)).trans_lt (by
      have h1 : dist (v i) (d i).1 < 1 / 2 := by rw [dist_comm]; exact mem_ball.mp (hd i)
      have h2 : dist (d i).1 (v j) < 1 / 2 := by rw [hij]; exact mem_ball.mp (hd j)
      linarith)
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hv.1 i, hv.1 j, hv.2 hne, map_zero]; norm_num
    rw [dist_eq_norm] at hdist; nlinarith [hsq, norm_nonneg (v i - v j)]
  have : Countable D := hDc.to_subtype
  exact hinj.countable

private lemma extraction_of_frequently_atTop {P : ℕ → Prop} (h : ∀ N, ∃ m ≥ N, P m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  have h0 := h 0
  have hstep : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ P m := fun k ↦ by
    obtain ⟨m, hm1, hm2⟩ := h (k + 1); exact ⟨m, by omega, hm2⟩
  let φ : ℕ → ℕ := Nat.rec h0.choose fun _ prev ↦ (hstep prev).choose
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hstep (φ k)).choose_spec.1, fun k ↦ ?_⟩
  cases k with | zero => exact h0.choose_spec.2 | succ k => exact (hstep (φ k)).choose_spec.2

/-- A bounded linear endomorphism on a separable Hilbert space is compact if it maps every
bounded sequence converging weakly to `0` to a sequence converging strongly in norm to `0`. -/
theorem isCompactOperator_of_tendsto_norm_apply_weak_zero {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [SeparableSpace H]
    {T : H →L[𝕜] H}
    (hT : ∀ u : ℕ → H, (∀ m, ‖u m‖ ≤ 1) →
      (∀ v : H, Tendsto (fun m ↦ ⟪v, u m⟫_𝕜) atTop (𝓝 0)) →
      Tendsto (fun m ↦ ‖T (u m)‖) atTop (𝓝 0)) :
    IsCompactOperator T := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis 𝕜 H
  have hcnt : Countable ι := countable_orthonormal_hilbertBasis b b.orthonormal
  rcases isEmpty_or_nonempty ι with hι_empty | hι_ne
  · have hzero : T = 0 := ContinuousLinearMap.ext fun x ↦ by
      have hsum := (b.hasSum_norm_sq_inner x).tsum_eq; rw [tsum_empty] at hsum
      simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hsum.symm)]
    rw [hzero]; exact isCompactOperator_zero
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    let s : ℕ → Finset ι := fun m ↦ (Finset.range m).image e
    let P : ℕ → H →L[𝕜] H := fun m ↦ ∑ j ∈ s m, InnerProductSpace.rankOne 𝕜 (b j) (b j)
    have hP_comp : ∀ m, IsCompactOperator (T ∘L P m) := fun m ↦ by
      have hsub : LinearMap.range (T ∘L P m : H →ₗ[𝕜] H) ≤
          Submodule.span 𝕜 (Set.image (fun j ↦ T (b j)) (s m)) := by
        rintro _ ⟨x, rfl⟩
        have hPx : P m x = ∑ j ∈ s m, ⟪b j, x⟫_𝕜 • b j := by
          simp [P, InnerProductSpace.rankOne_apply]
        change T (P m x) ∈ _; rw [hPx, map_sum]
        exact Submodule.sum_mem _ fun j hj ↦
          (map_smul T _ _).symm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      exact LinearMap.HasFiniteRange.isCompactOperator
        (Submodule.FG.of_le ⟨(s m).image (fun j ↦ T (b j)), by simp⟩ hsub)
    have hP_symm : ∀ m x y, ⟪x, P m y⟫_𝕜 = ⟪P m x, y⟫_𝕜 := fun m x y ↦ by
      simp only [P, sum_apply, InnerProductSpace.rankOne_apply, inner_sum, sum_inner,
        inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
    have hP_ortho : ∀ m x, ⟪P m x, x - P m x⟫_𝕜 = 0 := fun m x ↦ by
      have hPx : P m x = ∑ j ∈ s m, ⟪b j, x⟫_𝕜 • b j := by
        simp [P, InnerProductSpace.rankOne_apply]
      rw [hPx, inner_sub_right, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [inner_smul_left, inner_smul_left, inner_sum]
      have hj_eq : ∑ i ∈ s m, ⟪b j, ⟪b i, x⟫_𝕜 • b i⟫_𝕜 = ⟪b j, x⟫_𝕜 := by
        simp only [inner_smul_right]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [b.orthonormal.2 hij.symm, mul_zero])
          (fun hjn ↦ absurd hj hjn), inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; simp
      rw [hj_eq, sub_self]
    have hP_norm_le : ∀ m x, ‖x - P m x‖ ≤ ‖x‖ := fun m x ↦ by
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (P m x) (x - P m x) (hP_ortho m x)
      rw [add_sub_cancel] at hpyth; simp only [← sq] at hpyth
      exact le_of_sq_le_sq (by linarith [sq_nonneg ‖P m x‖]) (norm_nonneg x)
    have hP_tend : ∀ v : H, Tendsto (fun m ↦ P m v) atTop (𝓝 v) := fun v ↦ by
      have hs_top : Tendsto s atTop atTop := Filter.tendsto_atTop_atTop.mpr fun t ↦ by
        choose k hk using fun j : ι ↦ he j
        exact ⟨t.sup (fun j ↦ k j + 1), fun m hm j hj ↦ Finset.mem_image.mpr
          ⟨k j, Finset.mem_range.mpr ((Nat.lt_succ_self _).trans_le ((Finset.le_sup hj).trans hm)),
            hk j⟩⟩
      rw [show (fun m ↦ P m v) = fun m ↦ ∑ j ∈ s m, ⟪b j, v⟫_𝕜 • b j from funext fun m ↦ by
        simp [P, InnerProductSpace.rankOne_apply]]
      exact ((b.hasSum_repr v).congr_fun fun j ↦ by rw [b.repr_apply_apply]).comp hs_top
    have htend : Tendsto (fun m ↦ T ∘L P m) atTop (𝓝 T) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot; push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      obtain ⟨φ, hφ_mono, hφ_norm⟩ := extraction_of_frequently_atTop fun N ↦ by
        obtain ⟨m, hmN, hm⟩ := hfreq N; rw [dist_eq_norm, norm_sub_rev] at hm
        exact ⟨m, hmN, (half_lt_self hε).trans_le hm⟩
      have hex_u : ∀ k : ℕ, ∃ x : H, ‖x‖ = 1 ∧ ε / 2 < ‖(T - T ∘L P (φ k)) x‖ := fun k ↦ by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le hle)
          (hφ_norm k)
      choose x hx_norm hx_gt using hex_u
      let u : ℕ → H := fun k ↦ x k - P (φ k) (x k)
      have hu_weak : ∀ v : H, Tendsto (fun k ↦ ⟪v, u k⟫_𝕜) atTop (𝓝 0) := fun v ↦ by
        have hdiff : Tendsto (fun k ↦ ‖v - P (φ k) v‖) atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp ((hP_tend v).comp hφ_mono.tendsto_atTop)).congr
            fun k ↦ norm_sub_rev _ _
        refine squeeze_zero_norm (fun k ↦ ?_) hdiff
        rw [show ⟪v, u k⟫_𝕜 = ⟪v - P (φ k) v, x k⟫_𝕜 by
          simp only [u, inner_sub_right, inner_sub_left, hP_symm (φ k) v (x k)]]
        exact (norm_inner_le_norm _ _).trans_eq (by rw [hx_norm k, mul_one])
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hT u
        (fun k ↦ (hP_norm_le (φ k) (x k)).trans_eq (hx_norm k)) hu_weak)) (ε / 2) (half_pos hε)
      have hK_lt : ‖T (u K)‖ < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK K le_rfl
      have hK_gt : ε / 2 < ‖T (u K)‖ := by
        simpa [u, sub_apply, ContinuousLinearMap.comp_apply, map_sub] using hx_gt K
      exact absurd hK_lt (not_lt_of_gt hK_gt)
    exact isCompactOperator_of_tendsto htend (Eventually.of_forall hP_comp)

/-- **Compactness characterization (`L484–504`)**:
`toeplitzMeasureOp α n μ hμ` is a compact operator on `PluriharmonicFock α n` if and only if
`μ` is a vanishing `2`-Carleson measure. -/
theorem isCompactOperator_toeplitzMeasureOp_iff {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ) :
    IsCompactOperator (toeplitzMeasureOp α n μ hμ) ↔ IsVanishingCarlesonMeasure α 2 n μ := by
  constructor
  · intro hT f hf hm ⟨B, hB⟩ hunif
    let F : ℕ → PluriharmonicFock α n := fun m ↦
      PluriharmonicFock.ofPluriharmonic (hf m) (by simpa using hm m)
    have hF_fun : ∀ m, (F m : EuclideanSpace ℂ (Fin n) → ℂ) = f m := fun m ↦
      funext (PluriharmonicFock.ofPluriharmonic_apply (hf m) (by simpa using hm m))
    have hF_bdd : ∀ m, ‖F m‖ ≤ max B 0 := fun m ↦ by
      rw [← eLpNorm_ofReal_two_coeFn (F m), hF_fun m]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hB m).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))).trans_eq
        (ENNReal.toReal_ofReal (le_max_right B 0))
    have hTF_tend := tendsto_norm_apply_zero_of_isCompactOperator_of_weak hT
      (Eventually.of_forall hF_bdd)
      ((tendsto_weak_zero_iff_bounded_and_tendstoUniformlyOn_compact).mpr
        ⟨⟨max B 0, hF_bdd⟩, fun K hK ↦ by simpa only [hF_fun] using hunif K hK⟩)
    have hint_tend : Tendsto (fun m ↦ ∫ w, ‖f m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_)
        (by simpa only [mul_zero] using hTF_tend.const_mul (max B 0))
      have hnn : 0 ≤ ∫ w, ‖f m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ :=
        integral_nonneg fun _ ↦ by positivity
      rw [Real.norm_of_nonneg hnn]
      calc ∫ w, ‖f m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ
          = ‖((∫ w, ‖F m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ : ℝ) : ℂ)‖ := by
            simp only [hF_fun, Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖⟪F m, toeplitzMeasureOp α n μ hμ (F m)⟫_ℂ‖ := by rw [← inner_self_toeplitzMeasureOp]
        _ ≤ max B 0 * ‖toeplitzMeasureOp α n μ hμ (F m)‖ :=
            (norm_inner_le_norm _ _).trans (by gcongr; exact hF_bdd m)
    have heq_lint : ∀ m,
        (∫⁻ w, ENNReal.ofReal ((‖f m w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) ^ (2 : ℝ)) ∂μ) =
          ENNReal.ofReal (∫ w, ‖f m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ) := fun m ↦ by
      have hint_m := integrable_weighted_rpow_of_isCarlesonMeasure (hp := two_pos) hμ (hf m) (hm m)
      rw [← integral_congr_ae (ae_of_all _ fun w ↦ rpow_two_weighted_eq (f m) w),
        ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun _ ↦ by positivity)]
    simp_rw [heq_lint]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hint_tend
  · intro hvan
    obtain ⟨C, hCpos, hC⟩ := exists_carleson_const_sq_bound hμ
    refine isCompactOperator_of_tendsto_norm_apply_weak_zero fun u hu_norm hu_weak ↦ ?_
    obtain ⟨_, hu_unif⟩ :=
      (tendsto_weak_zero_iff_bounded_and_tendstoUniformlyOn_compact).mp hu_weak
    have hu_sq_tend : Tendsto (fun m ↦ ∫ w, ‖u m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ)
        atTop (𝓝 0) :=
      (tendsto_integral_of_isVanishingCarlesonMeasure hα.out (by norm_num) hvan
        (fun m ↦ (u m).isPluriharmonic) (fun m ↦ by simpa using (u m).memLp)
        ⟨1, fun m ↦ by
          rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
            eLpNorm_congr_ae (u m).coeFn_ae_eq.symm,
            ← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (u m).toLp).ne, ← Lp.norm_def,
            (u m).norm_toLp]
          exact ENNReal.ofReal_le_ofReal (hu_norm m)⟩
        hu_unif).congr fun m ↦ integral_congr_ae (ae_of_all _ fun w ↦ rpow_two_weighted_eq _ w)
    have hnorm_sq_le : ∀ m, ‖toeplitzMeasureOp α n μ hμ (u m)‖ ^ 2 ≤
        C ^ 2 * ∫ w, ‖u m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ := fun m ↦ by
      let v := toeplitzMeasureOp α n μ hμ (u m)
      have hv_sq : ‖v‖ ^ 2 = ‖⟪v, toeplitzMeasureOp α n μ hμ (u m)⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, sq_abs]
      have hcs : ‖v‖ ^ 4 ≤ (C ^ 2 * ‖v‖ ^ 2) *
          ∫ w, ‖u m w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ := by
        conv_lhs => rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hv_sq, inner_toeplitzMeasureOp]
        exact (norm_integral_conj_mul_exp_le_of_integrable
          (integrable_norm_sq_mul_exp_of_isCarleson hμ v)
          (integrable_norm_sq_mul_exp_of_isCarleson hμ (u m))).trans
          (mul_le_mul_of_nonneg_right (hC v) (integral_nonneg fun _ ↦ by positivity))
      rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
      · rw [← hv0, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg C) (integral_nonneg fun _ ↦ by positivity)
      · exact le_of_mul_le_mul_left (by linarith [show ‖v‖ ^ 4 = ‖v‖ ^ 2 * ‖v‖ ^ 2 by ring])
          (sq_pos_of_pos hvpos)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (squeeze_zero (fun _ ↦ sq_nonneg _) hnorm_sq_le
        (by simpa only [mul_zero] using hu_sq_tend.const_mul (C ^ 2)))
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

end Compactness

/-! ### 5. Berezin Transform of a Measure and Trace Class (`L505–540`) -/

section MeasureBerezinAndTraceClass

/-- Berezin transform of a positive Borel measure `μ` (`L507–508`):
`μ̃(z) = ∫ u, |K_{ph,α}(z, u)|^2 / (exp (‖u‖^2 / α) * (2 exp (‖z‖^2 / α) - 1)) dμ(u)`. -/
@[expose] def measureBerezinTransform (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∫ u, ‖pluriharmonicKernel α n z u‖ ^ 2 /
    (Real.exp (‖u‖ ^ 2 / α) * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) ∂μ

theorem measureBerezinTransform_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    measureBerezinTransform α n μ z =
      ∫ u, ‖pluriharmonicKernel α n z u‖ ^ 2 /
        (Real.exp (‖u‖ ^ 2 / α) * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) ∂μ := rfl

private lemma norm_normPluriharmonicKernel_sq_mul_exp {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (z u : EuclideanSpace ℂ (Fin n)) :
    ‖normPluriharmonicKernel α n z u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / α) =
      ‖pluriharmonicKernel α n z u‖ ^ 2 /
        (Real.exp (‖u‖ ^ 2 / α) * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) := by
  have hpos : 0 < 2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by
    linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖z‖) hα.out.le)]
  rw [normPluriharmonicKernel_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hpos.le, neg_div,
    Real.exp_neg]
  field_simp [hpos.ne', (Real.exp_pos (‖u‖ ^ 2 / α)).ne']

/-- The Berezin transform of the Toeplitz operator `T_μ` coincides with
`measureBerezinTransform α n μ` (`L519`). -/
theorem coe_measureBerezinTransform_eq_berezinTransform (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ((measureBerezinTransform α n μ z : ℝ) : ℂ) =
      berezinTransform α n (toeplitzMeasureOp α n μ hμ) z := by
  rw [berezinTransform_def, inner_self_toeplitzMeasureOp, measureBerezinTransform_def]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun u ↦ (norm_normPluriharmonicKernel_sq_mul_exp z u).symm)

/-- Nonnegativity of `measureBerezinTransform`. -/
theorem measureBerezinTransform_nonneg (α : ℝ) [hα : Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ measureBerezinTransform α n μ z := by
  rw [measureBerezinTransform_def]
  refine integral_nonneg fun u ↦ ?_
  have hpos : 0 < 2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by
    linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖z‖) hα.out.le)]
  positivity

/-- Boundedness of `measureBerezinTransform` by the operator norm `‖T_μ‖` (`L521`). -/
theorem measureBerezinTransform_le_norm (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (z : EuclideanSpace ℂ (Fin n)) :
    |measureBerezinTransform α n μ z| ≤ ‖toeplitzMeasureOp α n μ hμ‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    coe_measureBerezinTransform_eq_berezinTransform α n μ hμ z]
  exact norm_berezinTransform_le α n (toeplitzMeasureOp α n μ hμ) z

/-- Every finite positive Borel measure on `ℂⁿ` is a `p`-Carleson measure (`0 < α`, `1 ≤ p`). -/
theorem isCarlesonMeasure_of_isFiniteMeasure {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : μ Set.univ < ⊤) :
    IsCarlesonMeasure α p n μ := by
  refine (isCarlesonMeasure_iff_bddAbove_ball hα hp one_pos).mpr
    ⟨μ.real Set.univ + 1, by positivity, fun a ↦ ?_⟩
  exact (measure_mono (subset_univ _)).trans
    ((ofReal_measureReal hμ.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith)))

/-- Exact `ℝ≥0∞` nuclear-norm sandwich for `toeplitzMeasureOp` (`L531–540`):
`μ(ℂⁿ) ≤ ‖T_μ‖₁ ≤ 2 μ(ℂⁿ)`. -/
theorem nuclearENorm_toeplitzMeasureOp_bounds (α : ℝ) [hα : Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    μ Set.univ ≤ (toeplitzMeasureOp α n μ hμ).nuclearENorm ∧
      (toeplitzMeasureOp α n μ hμ).nuclearENorm ≤ 2 * μ Set.univ := by
  let _ : IsFiniteMeasureOnCompacts μ := hμ.isFiniteMeasureOnCompacts hα.out two_pos
  have : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
  have hadm := hμ.isAdmissibleToeplitzMeasure
  rw [nuclearENorm_eq_lintegral_berezinTransform_of_isPositive
    (toeplitzMeasureOp_isPositive μ hμ)]
  have hinner_eq : ∀ z : EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal ((berezinTransform α n (toeplitzMeasureOp α n μ hμ) z).re *
        (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) =
      ∫⁻ u, ENNReal.ofReal (‖pluriharmonicKernel α n z u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / α)) ∂μ :=
    fun z ↦ by
      rw [← coe_measureBerezinTransform_eq_berezinTransform α n μ hμ z, Complex.ofReal_re,
        measureBerezinTransform_def, ← integral_mul_const]
      have heq_f : (fun u ↦ ‖pluriharmonicKernel α n z u‖ ^ 2 /
          (Real.exp (‖u‖ ^ 2 / α) * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) *
          (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) =
          fun u ↦ ‖pluriharmonicKernel α n z u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / α) := funext fun u ↦ by
        have hpos : 0 < 2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by
          linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖z‖) hα.out.le)]
        rw [neg_div, Real.exp_neg]; field_simp [hpos.ne']
      rw [heq_f, ofReal_integral_eq_lintegral_ofReal (isAdmissibleToeplitzMeasure_iff.mp hadm z)
        (ae_of_all _ fun _ ↦ by positivity)]
  have hmeas_uncurry : Measurable (Function.uncurry fun (z u : EuclideanSpace ℂ (Fin n)) ↦
      ENNReal.ofReal (‖pluriharmonicKernel α n z u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / α))) := by
    rw [show (Function.uncurry fun (z u : EuclideanSpace ℂ (Fin n)) ↦
        ENNReal.ofReal (‖pluriharmonicKernel α n z u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / α))) =
        fun p ↦ ENNReal.ofReal (‖Complex.exp (⟪p.1, p.2⟫_ℂ / (α : ℂ)) +
          Complex.exp (⟪p.2, p.1⟫_ℂ / (α : ℂ)) - 1‖ ^ 2 * Real.exp (-‖p.2‖ ^ 2 / α)) by
      ext ⟨z, u⟩; simp [pluriharmonicKernel_apply]]
    exact (by fun_prop : Continuous fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      ‖Complex.exp (⟪p.1, p.2⟫_ℂ / (α : ℂ)) + Complex.exp (⟪p.2, p.1⟫_ℂ / (α : ℂ)) - 1‖ ^ 2 *
        Real.exp (-‖p.2‖ ^ 2 / α)).measurable.ennreal_ofReal
  have hu_eq : ∀ u : EuclideanSpace ℂ (Fin n),
      (∫⁻ z, ENNReal.ofReal (‖pluriharmonicKernel α n z u‖ ^ 2 *
        Real.exp (-‖u‖ ^ 2 / α)) ∂gaussianMeasure α 2 n) =
      ENNReal.ofReal ((2 * Real.exp (‖u‖ ^ 2 / α) - 1) * Real.exp (-‖u‖ ^ 2 / α)) := fun u ↦ by
    have hint_u : Integrable (fun z ↦ ‖pluriharmonicKernel α n u z‖ ^ 2)
        (gaussianMeasure α 2 n) := by
      simpa [Real.rpow_two] using
        (pluriharmonicKernel α n u).memLp.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hnorm_eq : (∫⁻ z, ENNReal.ofReal (‖pluriharmonicKernel α n u z‖ ^ 2)
        ∂gaussianMeasure α 2 n) = ENNReal.ofReal (2 * Real.exp (‖u‖ ^ 2 / α) - 1) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← PluriharmonicFock.norm_sq_eq_integral, norm_pluriharmonicKernel_sq]
    rw [show (fun z ↦ ENNReal.ofReal (‖pluriharmonicKernel α n z u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / α)))
        = fun z ↦ ENNReal.ofReal (‖pluriharmonicKernel α n u z‖ ^ 2) *
          ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / α)) from funext fun z ↦ by
        rw [pluriharmonicKernel_comm, ENNReal.ofReal_mul (sq_nonneg _)],
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hnorm_eq,
      ← ENNReal.ofReal_mul (by linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖u‖) hα.out.le)])]
  simp_rw [hinner_eq]
  rw [lintegral_lintegral_swap hmeas_uncurry.aemeasurable]
  simp_rw [hu_eq]
  refine ⟨?_, ?_⟩
  · calc μ Set.univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by rw [lintegral_const, one_mul]
      _ ≤ _ := lintegral_mono fun u ↦
          (ENNReal.ofReal_le_ofReal (berezinWeight_mem_Ico hα.out u).1).trans_eq'
            (by rw [ENNReal.ofReal_one])
  · calc _ ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂μ := lintegral_mono fun u ↦
          (ENNReal.ofReal_le_ofReal (berezinWeight_mem_Ico hα.out u).2.le).trans_eq (by norm_num)
      _ = 2 * μ Set.univ := lintegral_const 2

private lemma memSchatten_one_iff_nuclearENorm_lt_top {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : H →L[𝕜] H) :
    T.MemSchatten 1 ↔ T.nuclearENorm < ⊤ := by
  rw [ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top,
    ContinuousLinearMap.schattenQuasiGauge_eq_gauge_schatten le_rfl,
    TauCeti.OperatorIdealFamily.schatten_one, TauCeti.OperatorIdealFamily.gauge_traceClass]

/-- **Trace-class characterization (`L523–540`)**:
for a `2`-Carleson measure `μ`, `toeplitzMeasureOp α n μ hμ` belongs to the trace class `S₁`
if and only if `μ Set.univ < ⊤`. -/
theorem memSchatten_one_toeplitzMeasureOp_iff (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    (toeplitzMeasureOp α n μ hμ).MemSchatten 1 ↔ μ Set.univ < ⊤ := by
  rw [memSchatten_one_iff_nuclearENorm_lt_top]
  obtain ⟨hlo, hhi⟩ := nuclearENorm_toeplitzMeasureOp_bounds α n μ hμ
  exact ⟨fun hlt ↦ hlo.trans_lt hlt,
    fun hfin ↦ hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin)⟩

/-- `IsFiniteMeasure` form of the trace-class characterization (`L523–540`). -/
theorem memSchatten_one_toeplitzMeasureOp_iff_isFiniteMeasure (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    (toeplitzMeasureOp α n μ hμ).MemSchatten 1 ↔ IsFiniteMeasure μ := by
  rw [memSchatten_one_toeplitzMeasureOp_iff]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.measure_univ_lt_top⟩

/-- Alias for `memSchatten_one_toeplitzMeasureOp_iff_isFiniteMeasure`. -/
theorem memSchatten_one_iff_isFiniteMeasure (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    (toeplitzMeasureOp α n μ hμ).MemSchatten 1 ↔ IsFiniteMeasure μ :=
  memSchatten_one_toeplitzMeasureOp_iff_isFiniteMeasure α n μ hμ

end MeasureBerezinAndTraceClass

/-! ### 6. Function-Symbol Toeplitz Operators $T_\varphi$ for $\varphi \in L^p(dA)$ (`L543–549`) -/

section FunctionSymbol

/-- Positive Borel measure `φ⁺ dA` associated with a real symbol `φ : ℂⁿ → ℝ`. -/
@[expose] def symbolMeasure {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℂ (Fin n)) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (φ z)

theorem symbolMeasure_def {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → ℝ) :
    symbolMeasure φ = volume.withDensity fun z ↦ ENNReal.ofReal (φ z) := rfl

theorem symbolMeasure_apply {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℂ (Fin n))) :
    symbolMeasure φ s = ∫⁻ z in s, ENNReal.ofReal (φ z) :=
  withDensity_apply' _ s

private lemma symbolMeasure_ball_le_of_memLp {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → ℝ} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (a : EuclideanSpace ℂ (Fin n)) :
    symbolMeasure φ (ball a 1) ≤
      (∫⁻ z in ball a 1, ‖φ z‖ₑ ^ p) ^ (1 / p) *
        (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ^ (1 - 1 / p) := by
  rw [symbolMeasure_apply]
  have hle_enorm : ∫⁻ z in ball a 1, ENNReal.ofReal (φ z) ≤ ∫⁻ z in ball a 1, ‖φ z‖ₑ :=
    setLIntegral_mono' measurableSet_ball fun z _ ↦
      (ENNReal.ofReal_le_ofReal (le_abs_self (φ z))).trans_eq
        (by rw [← Real.norm_eq_abs, ofReal_norm])
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [div_one, sub_self, ENNReal.rpow_zero, mul_one, ENNReal.rpow_one]; exact hle_enorm
  · let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
      dsimp only [q]; field_simp [hp_pos.ne', hp1_ne]; ring⟩
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball a 1)) hpq
      (f := fun w ↦ ‖φ w‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
      hφ.aestronglyMeasurable.eNorm.restrict aemeasurable_const
    have hball_vol : volume (ball a 1) = volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
      have hpre : (fun z : EuclideanSpace ℂ (Fin n) ↦ a + z) ⁻¹' ball a 1 = ball 0 1 := by
        ext z; simp [mem_ball]
      rw [← hpre]
      exact ((measurePreserving_add_left volume a).measure_preimage_emb
        (MeasurableEquiv.addLeft a).measurableEmbedding (ball a 1)).symm
    have hq_eq : 1 / q = 1 - 1 / p := by
      simp only [one_div]; linarith [hpq.inv_add_inv_eq_one]
    refine hle_enorm.trans ?_
    calc ∫⁻ z in ball a 1, ‖φ z‖ₑ
        = ∫⁻ z in ball a 1, ‖φ z‖ₑ * (1 : ℝ≥0∞) := by simp only [mul_one]
      _ ≤ (∫⁻ z in ball a 1, ‖φ z‖ₑ ^ p) ^ (1 / p) *
            (∫⁻ _ in ball a 1, (1 : ℝ≥0∞) ^ q) ^ (1 / q) := hholder
      _ = (∫⁻ z in ball a 1, ‖φ z‖ₑ ^ p) ^ (1 / p) *
            (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ^ (1 - 1 / p) := by
          simp only [ENNReal.one_rpow, setLIntegral_const, one_mul, hball_vol, hq_eq]

/-- Every `φ ∈ L^p(ℂⁿ, dA)` (`1 ≤ p`) induces a `q`-Carleson measure `symbolMeasure φ` for
every `1 ≤ q` and `α > 0` (`L543–547`). -/
theorem isCarlesonMeasure_symbolMeasure_of_memLp {α q p : ℝ} (hα : 0 < α) (hq : 1 ≤ q)
    (hp : 1 ≤ p) {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    IsCarlesonMeasure α q n (symbolMeasure φ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have heLp_eq : (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) = eLpNorm φ (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hφ.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hvol_lt : volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall 0 1).measure_lt_top
  have hbound_lt : eLpNorm φ (ENNReal.ofReal p) volume *
      (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ^ (1 - 1 / p) < ⊤ :=
    ENNReal.mul_lt_top hφ.eLpNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (div_le_self zero_le_one hp)) hvol_lt.ne)
  let B : ℝ := (eLpNorm φ (ENNReal.ofReal p) volume *
    (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ^ (1 - 1 / p)).toReal + 1
  refine (isCarlesonMeasure_iff_bddAbove_ball hα hq one_pos).mpr ⟨B, by positivity, fun a ↦ ?_⟩
  have hball_le : symbolMeasure φ (ball a 1) ≤ eLpNorm φ (ENNReal.ofReal p) volume *
      (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ^ (1 - 1 / p) :=
    (symbolMeasure_ball_le_of_memLp hp hφ a).trans (heLp_eq ▸ mul_le_mul_of_nonneg_right
      (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)) bot_le)
  exact hball_le.trans ((ENNReal.ofReal_toReal hbound_lt.ne).symm ▸
    ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))

/-- Every `φ ∈ L^p(ℂⁿ, dA)` with `1 < p` induces a vanishing `q`-Carleson measure
`symbolMeasure φ` for every `1 ≤ q` and `α > 0`. -/
theorem isVanishingCarlesonMeasure_symbolMeasure_of_memLp_gt_one {α q p : ℝ} (hα : 0 < α)
    (hq : 1 ≤ q) (hp : 1 < p) {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    IsVanishingCarlesonMeasure α q n (symbolMeasure φ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let _ : IsFiniteMeasureOnCompacts (symbolMeasure φ) :=
    (isCarlesonMeasure_symbolMeasure_of_memLp hα hq hp.le hφ).isFiniteMeasureOnCompacts
      hα (zero_lt_one.trans_le hq)
  rw [isVanishingCarlesonMeasure_iff_tendsto_cocompact hα hq one_pos,
    ← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℂ (Fin n))).tendsto_iff
      ENNReal.nhds_zero_basis]
  intro ε hε
  have hvol_lt : volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall 0 1).measure_lt_top
  let M : ℝ≥0∞ := (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ^ (1 - 1 / p) + 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one le_add_self
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (div_le_self zero_le_one hp.le)) hvol_lt.ne,
      ENNReal.one_lt_top⟩
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ^ (1 / p) * M < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, one_pos, by simpa only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] using hM_lt⟩
    · have hdiv_lt : ε / M < ⊤ := ENNReal.div_lt_top hε_top hM_pos.ne'
      have hdiv_pos : 0 < (ε / M).toReal :=
        ENNReal.toReal_pos (ENNReal.div_pos hε.ne' hM_lt.ne).ne' hdiv_lt.ne
      let r : ℝ := (ε / M).toReal / 2
      have hr_pos : 0 < r := half_pos hdiv_pos
      refine ⟨r ^ p, Real.rpow_pos_of_pos hr_pos p, ?_⟩
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr_pos.le p) (by positivity),
        ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hr_lt : ENNReal.ofReal r < ε / M := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hdiv_lt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hdiv_pos).mpr (half_lt_self hdiv_pos)
      calc ENNReal.ofReal r * M = M * ENNReal.ofReal r := mul_comm _ _
        _ < M * (ε / M) := ENNReal.mul_lt_mul_right hM_pos.ne' hM_lt.ne hr_lt
        _ = (ε / M) * M := mul_comm _ _
        _ = ε := ENNReal.div_mul_cancel hM_pos.ne' hM_lt.ne
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ_ex
  have hpow_int : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖φ z‖ ^ p) volume := by
    have h := hφ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have htend_tail : Tendsto (fun m : ℕ ↦
      ∫ z, ((closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ).indicator
        (fun w ↦ ‖φ w‖ ^ p) z) atTop (𝓝 0) := by
    refine (tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      (fun z ↦ ‖φ z‖ ^ p)
      (fun m ↦ hpow_int.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
      hpow_int (fun m ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ by positivity) z)
      (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
    have hev : ∀ᶠ m : ℕ in atTop, z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) m :=
      eventually_atTop.mpr ⟨Nat.ceil ‖z‖, fun m hm ↦ by
        rw [mem_closedBall_zero_iff]; exact (Nat.le_ceil ‖z‖).trans (by exact_mod_cast hm)⟩
    exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦
      (Set.indicator_of_notMem (not_not.mpr hm) _).symm)
  obtain ⟨m, hm⟩ := (htend_tail.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨(m : ℝ) + 1, trivial, fun a ha ↦ ?_⟩
  have hsub : ball a 1 ⊆ (closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ := fun z hz ↦ by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have ha' : (m : ℝ) + 1 < ‖a‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using ha
    have hz' : ‖a - z‖ < 1 := by simpa [mem_ball, dist_eq_norm_sub'] using hz
    linarith [show ‖a‖ ≤ ‖a - z‖ + ‖z‖ by simpa [sub_add_cancel] using norm_add_le (a - z) z]
  have hlint_tail : ∫⁻ z in ball a 1, ‖φ z‖ₑ ^ p ≤ ENNReal.ofReal δ := by
    rw [show (fun z ↦ ‖φ z‖ₑ ^ p) = fun z ↦ ENNReal.ofReal (‖φ z‖ ^ p) from funext fun z ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]]
    calc ∫⁻ z in ball a 1, ENNReal.ofReal (‖φ z‖ ^ p)
        ≤ ∫⁻ z in (closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ,
            ENNReal.ofReal (‖φ z‖ ^ p) := lintegral_mono_set hsub
      _ = ∫⁻ z, ENNReal.ofReal (((closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ).indicator
            (fun w ↦ ‖φ w‖ ^ p) z) := by
          rw [← lintegral_indicator isClosed_closedBall.measurableSet.compl]
          exact lintegral_congr fun z ↦ by
            by_cases hz : z ∈ (closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ <;> simp [hz]
      _ = ENNReal.ofReal (∫ z, ((closedBall (0 : EuclideanSpace ℂ (Fin n)) m)ᶜ).indicator
            (fun w ↦ ‖φ w‖ ^ p) z) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hpow_int.indicator isClosed_closedBall.measurableSet.compl)
            (ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) z)]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hm.le
  calc symbolMeasure φ (ball a 1)
      ≤ (∫⁻ z in ball a 1, ‖φ z‖ₑ ^ p) ^ (1 / p) *
          (volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ^ (1 - 1 / p) :=
        symbolMeasure_ball_le_of_memLp hp.le hφ a
    _ ≤ ENNReal.ofReal δ ^ (1 / p) * M := by gcongr; exact le_self_add
    _ < ε := hδ_lt

/-- Every `φ ∈ L^1(ℂⁿ, dA)` with compact support induces a vanishing `q`-Carleson measure
`symbolMeasure φ` for every `1 ≤ q` and `α > 0` (`L549`). -/
theorem isVanishingCarlesonMeasure_symbolMeasure_of_memLp_one_compact {α q : ℝ} (hα : 0 < α)
    (hq : 1 ≤ q) {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal 1) volume) (hsupp : HasCompactSupport φ) :
    IsVanishingCarlesonMeasure α q n (symbolMeasure φ) := by
  let _ : IsFiniteMeasureOnCompacts (symbolMeasure φ) :=
    (isCarlesonMeasure_symbolMeasure_of_memLp hα hq le_rfl hφ).isFiniteMeasureOnCompacts
      hα (zero_lt_one.trans_le hq)
  rw [isVanishingCarlesonMeasure_iff_tendsto_cocompact hα hq one_pos,
    ← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℂ (Fin n))).tendsto_iff
      ENNReal.nhds_zero_basis]
  obtain ⟨R, hKR⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  intro ε hε; refine ⟨max R 0 + 1, trivial, fun a ha ↦ ?_⟩
  rw [symbolMeasure_apply]
  have hzero : ∫⁻ z in ball a 1, ENNReal.ofReal (φ z) = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ z in ball a 1, ENNReal.ofReal (φ z)
        ≤ ∫⁻ _ in ball a 1, (0 : ℝ≥0∞) := setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
      _ = 0 := by simp
    have hz_ball : ‖a - z‖ < 1 := by simpa [mem_ball, dist_eq_norm_sub'] using hz
    have ha_gt : max R 0 + 1 < ‖a‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using ha
    have hz_gt : R < ‖z‖ := by
      linarith [le_max_left R 0,
        show ‖a‖ ≤ ‖a - z‖ + ‖z‖ by simpa [sub_add_cancel] using norm_add_le (a - z) z]
    have hφ0 : φ z = 0 := by_contra fun hne ↦
      not_lt_of_ge (mem_closedBall_zero_iff.mp (hKR (subset_tsupport φ hne))) hz_gt
    simp [hφ0]
  rwa [hzero]

private lemma memLp_four_parts {p : ℝ} {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    MemLp (fun z ↦ max (φ z).re 0) (ENNReal.ofReal p) volume ∧
      MemLp (fun z ↦ max (-(φ z).re) 0) (ENNReal.ofReal p) volume ∧
      MemLp (fun z ↦ max (φ z).im 0) (ENNReal.ofReal p) volume ∧
      MemLp (fun z ↦ max (-(φ z).im) 0) (ENNReal.ofReal p) volume :=
  have mk {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hm : AEStronglyMeasurable ψ volume)
      (hle : ∀ z, |ψ z| ≤ ‖φ z‖) : MemLp (fun z ↦ max (ψ z) 0) (ENNReal.ofReal p) volume :=
    hφ.of_le (hm.aemeasurable.sup aemeasurable_const |>.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hle z)) (norm_nonneg _))
  let hre := Complex.continuous_re.comp_aestronglyMeasurable hφ.aestronglyMeasurable
  let him := Complex.continuous_im.comp_aestronglyMeasurable hφ.aestronglyMeasurable
  ⟨mk hre fun z ↦ Complex.abs_re_le_norm (φ z),
    mk hre.neg fun z ↦ (abs_neg _).trans_le (Complex.abs_re_le_norm (φ z)),
    mk him fun z ↦ Complex.abs_im_le_norm (φ z),
    mk him.neg fun z ↦ (abs_neg _).trans_le (Complex.abs_im_le_norm (φ z))⟩

/-- Toeplitz operator `T_φ : PH^2_α(ℂⁿ) →L[ℂ] PH^2_α(ℂⁿ)` with `φ ∈ L^p(ℂⁿ, dA)` (`1 ≤ p`,
`α > 0`), constructed via the 4-part positive decomposition
`φ = (φ₁ - φ₂) + i (φ₃ - φ₄)` (`L543–548`). -/
def toeplitzFunctionOp (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n :=
  let h := memLp_four_parts hφ
  let hc {ψ} (hψ : MemLp ψ (ENNReal.ofReal p) volume) :=
    isCarlesonMeasure_symbolMeasure_of_memLp (α := α) (q := 2) hα.out (by norm_num) hp hψ
  (toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (φ z).re 0) (hc h.1) -
      toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (-(φ z).re) 0) (hc h.2.1)) +
    Complex.I • (toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (φ z).im 0) (hc h.2.2.1) -
      toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (-(φ z).im) 0) (hc h.2.2.2))

private lemma integrable_and_integral_symbolMeasure_eq {p : ℝ} {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ : MemLp ψ (ENNReal.ofReal p) volume)
    (hψ_nn : ∀ w, 0 ≤ ψ w) {H : EuclideanSpace ℂ (Fin n) → ℂ}
    (hH : Integrable H (symbolMeasure ψ)) :
    Integrable (fun w ↦ H w * ((ψ w : ℝ) : ℂ)) volume ∧
      ∫ w, H w ∂symbolMeasure ψ = ∫ w, H w * ((ψ w : ℝ) : ℂ) := by
  let ψ₀ : EuclideanSpace ℂ (Fin n) → ℝ := hψ.aestronglyMeasurable.mk ψ
  have hψ₀_meas : Measurable ψ₀ := hψ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψ_ae : ψ =ᵐ[volume] ψ₀ := hψ.aestronglyMeasurable.ae_eq_mk
  rw [show symbolMeasure ψ = volume.withDensity fun w ↦ ENNReal.ofReal (ψ₀ w) from
    withDensity_congr_ae (hψ_ae.mono fun w hw ↦ by simp [hw])] at hH ⊢
  have hint_smul : Integrable (fun w ↦ (ENNReal.ofReal (ψ₀ w)).toReal • H w) volume :=
    (integrable_withDensity_iff_integrable_smul' hψ₀_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hH
  have heq_smul : (fun w ↦ (ENNReal.ofReal (ψ₀ w)).toReal • H w) =ᵐ[volume]
      fun w ↦ H w * ((ψ w : ℝ) : ℂ) := by
    filter_upwards [hψ_ae] with w hw
    rw [← hw, ENNReal.toReal_ofReal (hψ_nn w), Complex.real_smul, mul_comm]
  refine ⟨hint_smul.congr heq_smul, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hψ₀_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae heq_smul

private lemma symbolPart_integral {α p : ℝ} [Fact (0 < α)] {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ : MemLp ψ (ENNReal.ofReal p) volume)
    (hψ_nn : ∀ w, 0 ≤ ψ w) (hc : IsCarlesonMeasure α 2 n (symbolMeasure ψ))
    (g f : PluriharmonicFock α n) :
    Integrable (fun w ↦ conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) *
      ((ψ w : ℝ) : ℂ)) volume ∧
      ⟪g, toeplitzMeasureOp α n (symbolMeasure ψ) hc f⟫_ℂ =
        ∫ w, conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) * ((ψ w : ℝ) : ℂ) := by
  obtain ⟨hi, he⟩ := integrable_and_integral_symbolMeasure_eq hψ hψ_nn
    (integrable_conj_mul_exp_of_isCarleson hc g f)
  exact ⟨hi, (inner_toeplitzMeasureOp (symbolMeasure ψ) hc g f).trans he⟩

private lemma inner_fourPartToeplitz {α p : ℝ} [Fact (0 < α)] {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hμ₁ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (φ z).re 0))
    (hμ₂ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (-(φ z).re) 0))
    (hμ₃ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (φ z).im 0))
    (hμ₄ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (-(φ z).im) 0))
    (g f : PluriharmonicFock α n) :
    ⟪g, ((toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (φ z).re 0) hμ₁ -
        toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (-(φ z).re) 0) hμ₂) +
      Complex.I • (toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (φ z).im 0) hμ₃ -
        toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (-(φ z).im) 0) hμ₄)) f⟫_ℂ =
      ∫ w, conj (g w) * f w * φ w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) := by
  have hm := memLp_four_parts hφ
  obtain ⟨hi1, he1⟩ := symbolPart_integral hm.1 (fun _ ↦ le_max_right _ _) hμ₁ g f
  obtain ⟨hi2, he2⟩ := symbolPart_integral hm.2.1 (fun _ ↦ le_max_right _ _) hμ₂ g f
  obtain ⟨hi3, he3⟩ := symbolPart_integral hm.2.2.1 (fun _ ↦ le_max_right _ _) hμ₃ g f
  obtain ⟨hi4, he4⟩ := symbolPart_integral hm.2.2.2 (fun _ ↦ le_max_right _ _) hμ₄ g f
  have h12 : Integrable (fun w ↦
      conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) * ((max (φ w).re 0 : ℝ) : ℂ) -
      conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) * ((max (-(φ w).re) 0 : ℝ) : ℂ))
      volume := hi1.sub hi2
  have h34 : Integrable (fun w ↦ Complex.I *
      (conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) * ((max (φ w).im 0 : ℝ) : ℂ) -
      conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) * ((max (-(φ w).im) 0 : ℝ) : ℂ)))
      volume := (hi3.sub hi4).const_mul Complex.I
  rw [add_apply, smul_apply, sub_apply, sub_apply, inner_add_right, inner_smul_right,
    inner_sub_right, inner_sub_right, he1, he2, he3, he4, ← integral_sub hi1 hi2,
    ← integral_sub hi3 hi4, ← integral_const_mul, ← integral_add h12 h34]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hdec : φ w = ((max (φ w).re 0 - max (-(φ w).re) 0 : ℝ) : ℂ) +
      Complex.I * ((max (φ w).im 0 - max (-(φ w).im) 0 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      rcases le_total 0 (φ w).re with h | h <;> simp [h]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      rcases le_total 0 (φ w).im with h | h <;> simp [h]
  dsimp only; conv_rhs => rw [hdec]
  push_cast; ring

/-- Inner product representation of `toeplitzFunctionOp`:
`⟪g, T_φ f⟫_ℂ = ∫ w, conj (g w) * f w * φ w * exp (-‖w‖^2 / α)`. -/
theorem inner_toeplitzFunctionOp {α p : ℝ} [Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (g f : PluriharmonicFock α n) :
    ⟪g, toeplitzFunctionOp α n hp φ hφ f⟫_ℂ =
      ∫ w, conj (g w) * f w * φ w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) := by
  dsimp only [toeplitzFunctionOp]
  exact inner_fourPartToeplitz hφ _ _ _ _ g f

/-- Definitional 4-part decomposition of `toeplitzFunctionOp`. -/
theorem toeplitzFunctionOp_def (α : ℝ) [Fact (0 < α)] (n : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hμ₁ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (φ z).re 0))
    (hμ₂ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (-(φ z).re) 0))
    (hμ₃ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (φ z).im 0))
    (hμ₄ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (-(φ z).im) 0)) :
    toeplitzFunctionOp α n hp φ hφ =
      (toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (φ z).re 0) hμ₁ -
        toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (-(φ z).re) 0) hμ₂) +
      Complex.I • (toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (φ z).im 0) hμ₃ -
        toeplitzMeasureOp α n (symbolMeasure fun z ↦ max (-(φ z).im) 0) hμ₄) :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦
    (inner_toeplitzFunctionOp hp φ hφ g f).trans
      (inner_fourPartToeplitz hφ hμ₁ hμ₂ hμ₃ hμ₄ g f).symm

/-- Pointwise integral formula for `toeplitzFunctionOp`:
`T_φ f z = ∫ w, K_{ph,α}(z, w) * f w * φ w * exp (-‖w‖^2 / α)`. -/
theorem toeplitzFunctionOp_apply {α p : ℝ} [Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    toeplitzFunctionOp α n hp φ hφ f z =
      ∫ w, pluriharmonicKernel α n z w * f w * φ w *
        ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) := by
  rw [← inner_pluriharmonicKernel_left z (toeplitzFunctionOp α n hp φ hφ f),
    inner_toeplitzFunctionOp]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [conj_pluriharmonicKernel])

/-- When `φ` is real and nonnegative everywhere, `toeplitzFunctionOp` coincides with
`toeplitzMeasureOp` for `symbolMeasure (fun z ↦ (φ z).re)`. -/
theorem toeplitzFunctionOp_eq_toeplitzMeasureOp_of_nonneg {α p : ℝ} [Fact (0 < α)] {n : ℕ}
    (hp : 1 ≤ p) {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hnn : ∀ z, (φ z).im = 0 ∧ 0 ≤ (φ z).re)
    (hμ : IsCarlesonMeasure α 2 n (symbolMeasure fun z ↦ (φ z).re)) :
    toeplitzFunctionOp α n hp φ hφ =
      toeplitzMeasureOp α n (symbolMeasure fun z ↦ (φ z).re) hμ := by
  ext f z
  rw [toeplitzFunctionOp_apply, toeplitzMeasureOp_apply, toeplitzMeasureRaw_def]
  have hre : MemLp (fun z ↦ (φ z).re) (ENNReal.ofReal p) volume :=
    (memLp_four_parts hφ).1.ae_eq (ae_of_all _ fun w ↦ max_eq_left (hnn w).2)
  have hint : Integrable (fun w ↦ pluriharmonicKernel α n z w * f w *
      ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)) (symbolMeasure fun z ↦ (φ z).re) :=
    (integrable_conj_mul_exp_of_isCarleson hμ (pluriharmonicKernel α n z) f).congr
      (ae_of_all _ fun w ↦ by dsimp only; rw [conj_pluriharmonicKernel])
  obtain ⟨_, he⟩ := integrable_and_integral_symbolMeasure_eq hre (fun w ↦ (hnn w).2) hint
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hφw : φ w = (((φ w).re : ℝ) : ℂ) := Complex.ext rfl (by simp [(hnn w).1])
  dsimp only
  conv_lhs => rw [hφw]
  ring

private lemma isCompactOperator_toeplitzFunctionOp_of_vanishing {α p : ℝ} [Fact (0 < α)]
    (hp : 1 ≤ p) {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (h1 : IsVanishingCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (φ z).re 0))
    (h2 : IsVanishingCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (-(φ z).re) 0))
    (h3 : IsVanishingCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (φ z).im 0))
    (h4 : IsVanishingCarlesonMeasure α 2 n (symbolMeasure fun z ↦ max (-(φ z).im) 0)) :
    IsCompactOperator (toeplitzFunctionOp α n hp φ hφ) :=
  (((isCompactOperator_toeplitzMeasureOp_iff _).mpr h1).sub
      ((isCompactOperator_toeplitzMeasureOp_iff _).mpr h2)).add
    ((((isCompactOperator_toeplitzMeasureOp_iff _).mpr h3).sub
      ((isCompactOperator_toeplitzMeasureOp_iff _).mpr h4)).smul Complex.I)

/-- Every `φ ∈ L^p(ℂⁿ, dA)` with `1 < p` defines a compact Toeplitz operator `T_φ` (`L543–548`). -/
theorem isCompactOperator_toeplitzFunctionOp_of_memLp_gt_one (α : ℝ) [hα : Fact (0 < α)]
    {p : ℝ} (hp : 1 < p) {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal p) volume) :
    IsCompactOperator (toeplitzFunctionOp α n hp.le φ hφ) :=
  let h := memLp_four_parts hφ
  let hv {ψ} (hψ : MemLp ψ (ENNReal.ofReal p) volume) :=
    isVanishingCarlesonMeasure_symbolMeasure_of_memLp_gt_one (q := 2) hα.out (by norm_num) hp hψ
  isCompactOperator_toeplitzFunctionOp_of_vanishing hp.le hφ
    (hv h.1) (hv h.2.1) (hv h.2.2.1) (hv h.2.2.2)

private lemma memLp_one_of_memLp_of_hasCompactSupport {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ : MemLp ψ (ENNReal.ofReal p) volume)
    (hsupp : HasCompactSupport ψ) :
    MemLp ψ (ENNReal.ofReal 1) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow : Integrable (fun z ↦ ‖ψ z‖ ^ p) volume := by
    have h := hψ.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hK : Integrable ((tsupport ψ).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const hsupp.measure_lt_top.ne).integrable_indicator hsupp.isClosed.measurableSet
  rw [ENNReal.ofReal_one]
  refine memLp_one_iff_integrable.mpr ((hK.add hpow).mono' hψ.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_))
  dsimp only [Pi.add_apply]
  by_cases hz : z ∈ tsupport ψ
  · rw [Set.indicator_of_mem hz]
    rcases le_or_gt ‖ψ z‖ 1 with h1 | h1
    · linarith [Real.rpow_nonneg (norm_nonneg (ψ z)) p]
    · calc ‖ψ z‖ = ‖ψ z‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖ψ z‖ ^ p := Real.rpow_le_rpow_of_exponent_le h1.le hp
        _ ≤ 1 + ‖ψ z‖ ^ p := le_add_of_nonneg_left zero_le_one
  · have hψ0 : ψ z = 0 := by_contra fun hne ↦ hz (subset_tsupport ψ hne)
    rw [Set.indicator_of_notMem hz, zero_add, hψ0, norm_zero, Real.zero_rpow hp0.ne']

/-- Every `φ ∈ L^p(ℂⁿ, dA)` (`1 ≤ p`, in particular `φ ∈ L^1(dA)`) with compact support defines
a compact Toeplitz operator `T_φ` (`L549`). -/
theorem isCompactOperator_toeplitzFunctionOp_of_compactSupport (α : ℝ) [hα : Fact (0 < α)]
    {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal p) volume) (hsupp : HasCompactSupport φ) :
    IsCompactOperator (toeplitzFunctionOp α n hp φ hφ) :=
  let h := memLp_four_parts hφ
  let hvan {ψ} (hψ : MemLp ψ (ENNReal.ofReal p) volume) (h0 : ∀ z, φ z = 0 → ψ z = 0) :=
    have hs : HasCompactSupport ψ := hsupp.mono fun z hz h' ↦ hz (h0 z h')
    isVanishingCarlesonMeasure_symbolMeasure_of_memLp_one_compact hα.out (by norm_num)
      (memLp_one_of_memLp_of_hasCompactSupport hp hψ hs) hs
  isCompactOperator_toeplitzFunctionOp_of_vanishing hp hφ
    (hvan h.1 fun _ h ↦ by simp [h]) (hvan h.2.1 fun _ h ↦ by simp [h])
    (hvan h.2.2.1 fun _ h ↦ by simp [h]) (hvan h.2.2.2 fun _ h ↦ by simp [h])

end FunctionSymbol

end Papers.arxiv_2605_23256
