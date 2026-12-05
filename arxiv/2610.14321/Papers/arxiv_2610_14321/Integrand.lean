module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.MuElliptic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Admissible Integrands, Recession Functions, and Witnesses for `BV_loc` Variational Integrals

This module defines the standing admissibility class `IsAdmissibleIntegrand` on
`Matrix (Fin 2) (Fin N) ℝ → ℝ`, establishes its analytic consequences (convexity, Lipschitz
continuity, Hessian bounds, and fundamental theorem of calculus identities), develops the recession
function $f_\infty(p) = \lim_{t \to \infty} t^{-1} f(t p)$ and its strict directional gradient
inequality $Df(q)(p) < f_\infty(p)$, and constructs radial and non-radial even admissible
integrand witnesses under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.14321».IsAdmissibleIntegrand`: standing admissibility hypotheses for a $C^2$
  nonnegative integrand `f : Matrix (Fin 2) (Fin N) ℝ → ℝ`.
* `Papers.«arxiv-2610.14321».recessionIntegrand`: the recession function
  $f_\infty(p) = \lim_{t \to \infty} t^{-1} f(t p)$ and its analytic properties.
* `Papers.«arxiv-2610.14321».areaIntegrand`, `anisotropicAreaIntegrand`: radial and non-radial
  even admissible integrand witnesses.

## Source correspondence

Read against `main.tex`: Equations `(1.2)`–`(1.6)` and Remark `2.2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section MatrixInstances

/-- Frobenius normed group on real matrices aligned with `instTopologicalSpaceMatrix`. -/
noncomputable scoped instance instNormedAddCommGroupMatrix {m n : ℕ} :
    NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) :=
  { Matrix.frobeniusNormedAddCommGroup with
    toAddCommGroup := Matrix.addCommGroup
    toUniformSpace := @UniformSpace.replaceTopology (Matrix (Fin m) (Fin n) ℝ)
      instTopologicalSpaceMatrix Matrix.frobeniusNormedAddCommGroup.toUniformSpace rfl }

/-- Frobenius normed space on real matrices aligned with `instTopologicalSpaceMatrix`. -/
noncomputable scoped instance instNormedSpaceMatrix {m n : ℕ} :
    NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  { Matrix.frobeniusNormedSpace with toModule := Matrix.module }

/-- Pseudometrizability of real `m × n` matrices aligned with `instTopologicalSpaceMatrix`. -/
scoped instance instPseudoMetrizableSpaceMatrix {m n : ℕ} :
    PseudoMetrizableSpace (Matrix (Fin m) (Fin n) ℝ) :=
  ⟨⟨instNormedAddCommGroupMatrix.toUniformSpace, rfl,
    (@Metric.uniformity_basis_dist_inv_nat_succ _
      instNormedAddCommGroupMatrix.toPseudoMetricSpace).isCountablyGenerated⟩⟩

/-- Second-countability of real `m × n` matrices aligned with `instTopologicalSpaceMatrix`. -/
scoped instance instSecondCountableTopologyMatrix {m n : ℕ} :
    SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))

end MatrixInstances

/-- Frobenius norm of a single-entry matrix `Matrix.single i j c`. -/
lemma norm_matrix_single_eq {m n : ℕ} (i : Fin m) (j : Fin n) (c : ℝ) :
    ‖(Matrix.single i j c : Matrix (Fin m) (Fin n) ℝ)‖ = ‖c‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : ∑ i' : Fin m, ∑ j' : Fin n, ‖Matrix.single i j c i' j'‖ ^ (2 : ℝ) =
      ‖c‖ ^ (2 : ℝ) := by
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply, and_self, ↓reduceIte]
    · intro _ _ hj'; simp only [Matrix.single_apply, hj'.symm, and_false, ↓reduceIte, norm_zero,
        Real.zero_rpow two_ne_zero]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    · intro _ _ hi'; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Matrix.single_apply, hi'.symm, false_and, ↓reduceIte, norm_zero,
          Real.zero_rpow two_ne_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rw [hsum, Real.rpow_two, Real.sqrt_sq (norm_nonneg c)]

/-! ### Section 1: Standing Integrand Hypotheses and Analytic Consequences -/

section AdmissibleIntegrand

/-- Standing admissibility conditions for a `C²` nonnegative integrand on `2 × N` real matrices. -/
class IsAdmissibleIntegrand {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ) : Prop where
  /-- `C²` regularity of the integrand. -/
  contDiff : ContDiff ℝ 2 f
  /-- Pointwise nonnegativity of the integrand. -/
  nonneg : ∀ p, 0 ≤ f p
  /-- Two-sided linear growth bounds with positive constants. -/
  linearGrowth :
    ∃ a > 0, ∃ b > 0, ∃ A > 0, ∃ B > 0, ∀ p, a * ‖p‖ - b ≤ f p ∧ f p ≤ A * ‖p‖ + B
  /-- Strict positivity of the second derivative on nonzero matrices in nonzero directions. -/
  hessian_pos : ∀ p q, p ≠ 0 → q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q
  /-- Vanishing of the first derivative at the origin. -/
  deriv_zero : fderiv ℝ f 0 = 0
  /-- Essential boundedness of the second derivative with respect to Lebesgue measure. -/
  hessian_memLp : MemLp (fderiv ℝ (fderiv ℝ f)) ⊤ volume

/-- Characterization of `IsAdmissibleIntegrand f` as an explicit conjunction of its fields. -/
theorem isAdmissibleIntegrand_iff {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} :
    IsAdmissibleIntegrand f ↔ ContDiff ℝ 2 f ∧ (∀ p, 0 ≤ f p) ∧
      (∃ a > 0, ∃ b > 0, ∃ A > 0, ∃ B > 0, ∀ p, a * ‖p‖ - b ≤ f p ∧ f p ≤ A * ‖p‖ + B) ∧
      (∀ p q, p ≠ 0 → q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q) ∧
      fderiv ℝ f 0 = 0 ∧ MemLp (fderiv ℝ (fderiv ℝ f)) ⊤ volume :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Definitional equality expanding `IsAdmissibleIntegrand f`. -/
theorem isAdmissibleIntegrand_def {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ) :
    IsAdmissibleIntegrand f = (ContDiff ℝ 2 f ∧ (∀ p, 0 ≤ f p) ∧
      (∃ a > 0, ∃ b > 0, ∃ A > 0, ∃ B > 0, ∀ p, a * ‖p‖ - b ≤ f p ∧ f p ≤ A * ‖p‖ + B) ∧
      (∀ p q, p ≠ 0 → q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p q q) ∧
      fderiv ℝ f 0 = 0 ∧ MemLp (fderiv ℝ (fderiv ℝ f)) ⊤ volume) :=
  propext isAdmissibleIntegrand_iff

namespace IsAdmissibleIntegrand

private lemma continuous_fderiv_fderiv {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] : Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (hf.contDiff.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

private lemma hasDerivAt_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} (hg : ContDiff ℝ 2 g) (x d : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x + s • d)) (fderiv ℝ g (x + t • d) d) t :=
  ((hg.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp_hasDerivAt t
    (by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x)

private lemma hasDerivAt_line_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} (hg : ContDiff ℝ 2 g) (x d q : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (x + s • d) q)
      (fderiv ℝ (fderiv ℝ g) (x + t • d) d q) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) (x + t • d) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  exact (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp_hasDerivAt t
    (hfd.hasFDerivAt.comp_hasDerivAt t hline)

/-- The Hessian quadratic form `q ↦ D²f(p)(q, q)` is nonnegative everywhere. -/
theorem hessian_nonneg {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    (p q : Matrix (Fin 2) (Fin N) ℝ) : 0 ≤ fderiv ℝ (fderiv ℝ f) p q q := by
  by_cases hq : q = 0
  · subst hq; simp
  · by_cases hp : p = 0
    · subst hp
      have hpos : ∀ n : ℕ, 0 ≤ fderiv ℝ (fderiv ℝ f) ((n + 1 : ℝ)⁻¹ • q) q q := fun n ↦
        (hf.hessian_pos _ q (smul_ne_zero (inv_ne_zero (by positivity)) hq) hq).le
      have hcd1 : ContDiff ℝ 1 (fun x : Matrix (Fin 2) (Fin N) ℝ ↦ fderiv ℝ f x q) :=
        (hf.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      have hcont : Continuous (fun x : Matrix (Fin 2) (Fin N) ℝ ↦ fderiv ℝ (fderiv ℝ f) x q q) := by
        have heq : (fun x : Matrix (Fin 2) (Fin N) ℝ ↦ fderiv ℝ (fderiv ℝ f) x q q) =
            fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y q) x q := by
          ext x
          have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
            ((hf.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable
              (by norm_num)).differentiableAt
          have h0 : HasFDerivAt (fun _ : Matrix (Fin 2) (Fin N) ℝ ↦ q)
              (0 : Matrix (Fin 2) (Fin N) ℝ →L[ℝ] Matrix (Fin 2) (Fin N) ℝ) x :=
            hasFDerivAt_const q x
          have h1 := DFunLike.congr_fun (hdiff.hasFDerivAt.clm_apply h0).fderiv q
          rw [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h1
          exact h1.symm
        rw [heq]
        exact (hcd1.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hzero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ • q)) atTop
          (𝓝 (0 : Matrix (Fin 2) (Fin N) ℝ)) := by
        simpa only [zero_smul, Function.comp_apply] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).smul_const q
      exact ge_of_tendsto' ((hcont.tendsto 0).comp hzero) hpos
    · exact (hf.hessian_pos p q hp hq).le

/-- Symmetry of the second Fréchet derivative `D²f(p)(q₁, q₂) = D²f(p)(q₂, q₁)` everywhere. -/
theorem hessian_symm {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    (p q₁ q₂ : Matrix (Fin 2) (Fin N) ℝ) :
    fderiv ℝ (fderiv ℝ f) p q₁ q₂ = fderiv ℝ (fderiv ℝ f) p q₂ q₁ :=
  ((hf.contDiff.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)).eq q₁ q₂

/-- Cauchy–Schwarz inequality for `D²f(p)`. -/
theorem hessian_cauchy_schwarz {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (p q₁ q₂ : Matrix (Fin 2) (Fin N) ℝ) :
    |fderiv ℝ (fderiv ℝ f) p q₁ q₂| ^ 2 ≤
      fderiv ℝ (fderiv ℝ f) p q₁ q₁ * fderiv ℝ (fderiv ℝ f) p q₂ q₂ := by
  let B : Matrix (Fin 2) (Fin N) ℝ → Matrix (Fin 2) (Fin N) ℝ → ℝ :=
    fun u v ↦ fderiv ℝ (fderiv ℝ f) p u v
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * B q₁ q₁ + 2 * t * B q₁ q₂ + B q₂ q₂ := fun t ↦ by
    have hnn : 0 ≤ B (t • q₁ + q₂) (t • q₁ + q₂) := hf.hessian_nonneg p (t • q₁ + q₂)
    have hexp : B (t • q₁ + q₂) (t • q₁ + q₂) = t ^ 2 * B q₁ q₁ + 2 * t * B q₁ q₂ + B q₂ q₂ := by
      simp only [B, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        hf.hessian_symm p q₂ q₁]
      ring
    rwa [hexp] at hnn
  rw [sq_abs]
  change B q₁ q₂ ^ 2 ≤ B q₁ q₁ * B q₂ q₂
  rcases eq_or_lt_of_le (hf.hessian_nonneg p q₁) with h0 | hpos
  · have hB0 : B q₁ q₁ = 0 := h0.symm
    rw [hB0, zero_mul]; by_contra hlt; push Not at hlt
    have hne : B q₁ q₂ ≠ 0 := by intro he; rw [he] at hlt; norm_num at hlt
    have hq := hquad (-(B q₂ q₂ + 1) / (2 * B q₁ q₂)); rw [hB0, mul_zero, zero_add] at hq
    have hsimp : 2 * (-(B q₂ q₂ + 1) / (2 * B q₁ q₂)) * B q₁ q₂ + B q₂ q₂ = -1 := by
      rw [mul_assoc, mul_comm (-(B q₂ q₂ + 1) / (2 * B q₁ q₂)) (B q₁ q₂), ← mul_assoc,
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)]; ring
    linarith
  · have hmul := mul_nonneg hpos.le (hquad (-B q₁ q₂ / B q₁ q₁))
    have hident : B q₁ q₁ * ((-B q₁ q₂ / B q₁ q₁) ^ 2 * B q₁ q₁ +
        2 * (-B q₁ q₂ / B q₁ q₁) * B q₁ q₂ + B q₂ q₂) = B q₁ q₁ * B q₂ q₂ - B q₁ q₂ ^ 2 := by
      have hdiv : B q₁ q₁ * (-B q₁ q₂ / B q₁ q₁) = -B q₁ q₂ := mul_div_cancel₀ _ hpos.ne'
      calc B q₁ q₁ * ((-B q₁ q₂ / B q₁ q₁) ^ 2 * B q₁ q₁ +
            2 * (-B q₁ q₂ / B q₁ q₁) * B q₁ q₂ + B q₂ q₂)
          = (B q₁ q₁ * (-B q₁ q₂ / B q₁ q₁)) ^ 2 +
              2 * (B q₁ q₁ * (-B q₁ q₂ / B q₁ q₁)) * B q₁ q₂ + B q₁ q₁ * B q₂ q₂ := by ring
        _ = (-B q₁ q₂) ^ 2 + 2 * (-B q₁ q₂) * B q₁ q₂ + B q₁ q₁ * B q₂ q₂ := by rw [hdiv]
        _ = B q₁ q₁ * B q₂ q₂ - B q₁ q₂ ^ 2 := by ring
    rw [hident, sub_nonneg] at hmul; exact hmul

/-- Uniform pointwise norm bound on the second Fréchet derivative `D²f`. -/
theorem hessian_bound {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ) [hf : IsAdmissibleIntegrand f] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M := by
  let M : ℝ := (eLpNorm (fderiv ℝ (fderiv ℝ f)) ⊤ volume).toReal
  refine ⟨M, ENNReal.toReal_nonneg, fun p ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let S : Set (Matrix (Fin 2) (Fin N) ℝ) := {x | M < ‖fderiv ℝ (fderiv ℝ f) x‖}
  have hopen : IsOpen S := isOpen_lt continuous_const (continuous_fderiv_fderiv (f := f)).norm
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin 2) (n := Fin N) (α := ℝ) 2
  let φ : EuclideanSpace ℝ (Fin N × Fin 2) → Matrix (Fin 2) (Fin N) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x.ofLp (j, i)
  have hφ_cont : Continuous φ := by fun_prop
  have he_symm_eq : (⇑e.symm : EuclideanSpace ℝ (Fin N × Fin 2) → Matrix (Fin 2) (Fin N) ℝ) = φ :=
    funext fun x ↦ by ext i j; simp [e, φ]
  have he_symm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N × Fin 2) ↦ e.symm x) :=
    he_symm_eq ▸ hφ_cont
  have hopen_euc : IsOpen (e.symm ⁻¹' S) := hopen.preimage he_symm_cont
  have hp_mem : e p ∈ e.symm ⁻¹' S := by simp [S, hlt]
  have hpos_euc : 0 < volume (e.symm ⁻¹' S) := hopen_euc.measure_pos volume ⟨e p, hp_mem⟩
  have hpre : volume (e ⁻¹' (e.symm ⁻¹' S)) = volume (e.symm ⁻¹' S) :=
    (TauCeti.volume_preserving_matrixVecMeasurableEquiv (m := Fin 2)
      (n := Fin N)).measure_preimage hopen_euc.measurableSet.nullMeasurableSet
  have hS_eq : e ⁻¹' (e.symm ⁻¹' S) = S := by ext x; simp
  have hpos : 0 < volume S := hS_eq ▸ hpre ▸ hpos_euc
  have hae : ∀ᵐ x ∂volume, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
    have hae' : ∀ᵐ x ∂volume, ‖fderiv ℝ (fderiv ℝ f) x‖ₑ ≤
        eLpNormEssSup (fderiv ℝ (fderiv ℝ f)) volume := ae_le_eLpNormEssSup
    filter_upwards [hae'] with x hx
    rw [← eLpNorm_exponent_top (continuous_fderiv_fderiv (f := f)).aestronglyMeasurable] at hx
    rwa [← ENNReal.ofReal_toReal hf.hessian_memLp.eLpNorm_ne_top, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
  exact hpos.ne' (by simpa only [S, ae_iff, not_le] using hae)

/-- Every admissible integrand is globally convex on `Matrix (Fin 2) (Fin N) ℝ`. -/
theorem convexOn {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f] :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let d : Matrix (Fin 2) (Fin N) ℝ := y - x
  have hg_d1 : deriv (fun t : ℝ ↦ f (x + t • d)) = fun t ↦ fderiv ℝ f (x + t • d) d :=
    funext fun t ↦ (hasDerivAt_line hf.contDiff x d t).deriv
  have hconv := convexOn_univ_of_deriv2_nonneg
    (fun t ↦ (hasDerivAt_line hf.contDiff x d t).differentiableAt)
    (by rw [hg_d1]; exact fun t ↦ (hasDerivAt_line_fderiv hf.contDiff x d d t).differentiableAt)
    fun t ↦ by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply]
      have hd2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • d) d)
          (fderiv ℝ (fderiv ℝ f) (x + t • d) d d) t :=
        hasDerivAt_line_fderiv hf.contDiff x d d t
      rw [hg_d1, hd2.deriv]
      exact hf.hessian_nonneg (x + t • d) d
  have hle := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul] at hle
  have hpt : x + b • d = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]; abel
  simpa only [hpt, show x + d = y by simp only [d, add_sub_cancel], smul_eq_mul] using hle

/-- Convexity together with the linear upper bound implies global Lipschitz continuity of `f`. -/
theorem lipschitzWith {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f] :
    ∃ A : ℝ≥0, 0 < A ∧ LipschitzWith A f := by
  obtain ⟨_, _, _, _, A, hA, B, _, hgrowth⟩ := hf.linearGrowth
  refine ⟨⟨A, hA.le⟩, hA, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hsub : ∀ u v : Matrix (Fin 2) (Fin N) ℝ, f u - f v ≤ A * ‖u - v‖ := fun u v ↦ by
    have hle : ∀ s : ℝ, 1 < s → f u - f v ≤ A * ‖u - v‖ + s⁻¹ * (A * ‖v‖ + B - f v) :=
      fun s hs ↦ by
        have hs_pos : 0 < s := lt_trans zero_lt_one hs
        have hconv := hf.convexOn.2 (mem_univ v) (mem_univ (v + s • (u - v)))
          (sub_nonneg.2 (inv_le_one_of_one_le₀ hs.le)) (inv_pos.2 hs_pos).le (sub_add_cancel 1 s⁻¹)
        have hpt : (1 - s⁻¹) • v + s⁻¹ • (v + s • (u - v)) = u := by
          rw [sub_smul, one_smul, smul_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]; abel
        rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
        have hnorm : ‖v + s • (u - v)‖ ≤ ‖v‖ + s * ‖u - v‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hs_pos.le])
        have hbound : f (v + s • (u - v)) - f v ≤ s * (A * ‖u - v‖) + (A * ‖v‖ + B - f v) := by
          nlinarith [(hgrowth (v + s • (u - v))).2]
        calc f u - f v ≤ s⁻¹ * (f (v + s • (u - v)) - f v) := by linarith
          _ ≤ s⁻¹ * (s * (A * ‖u - v‖) + (A * ‖v‖ + B - f v)) :=
              mul_le_mul_of_nonneg_left hbound (inv_pos.2 hs_pos).le
          _ = A * ‖u - v‖ + s⁻¹ * (A * ‖v‖ + B - f v) := by
              rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
    have htend : Tendsto (fun s : ℝ ↦ A * ‖u - v‖ + s⁻¹ * (A * ‖v‖ + B - f v))
        atTop (𝓝 (A * ‖u - v‖)) := by
      simpa only [mul_zero, zero_mul, add_zero] using
        (tendsto_const_nhds (x := A * ‖u - v‖)).add
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_const_nhds (x := A * ‖v‖ + B - f v)))
    exact ge_of_tendsto htend ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ hle s hs)
  rw [Real.dist_eq, dist_eq_norm]; erw [NNReal.coe_mk]
  have hyx : f y - f x ≤ A * ‖x - y‖ := by simpa only [norm_sub_rev y x] using hsub y x
  exact abs_le.2 ⟨by linarith [hyx], hsub x y⟩

/-- Uniform global operator-norm bound on the first Fréchet derivative `Df`. -/
theorem norm_fderiv_le {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f] :
    ∃ A > 0, ∀ p, ‖fderiv ℝ f p‖ ≤ A := by
  obtain ⟨A, hA, hlip⟩ := hf.lipschitzWith
  exact ⟨A, hA, fun p ↦ norm_fderiv_le_of_lipschitz ℝ hlip⟩

/-- Fundamental theorem of calculus representation for differences of `Df`. -/
theorem fderiv_sub_eq_integral_hessian {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (p₁ p₂ q : Matrix (Fin 2) (Fin N) ℝ) :
    fderiv ℝ f p₂ q - fderiv ℝ f p₁ q =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (p₁ + t • (p₂ - p₁)) (p₂ - p₁) q := by
  have hcont : Continuous (fun t : ℝ ↦
      fderiv ℝ (fderiv ℝ f) (p₁ + t • (p₂ - p₁)) (p₂ - p₁) q) :=
    (((continuous_fderiv_fderiv (f := f)).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_line_fderiv hf.contDiff p₁ (p₂ - p₁) q t)
    (hcont.intervalIntegrable 0 1)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hftc; exact hftc.symm

/-- Fundamental theorem of calculus representation for `Df`. -/
theorem fderiv_self_eq_integral_hessian {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (p q : Matrix (Fin 2) (Fin N) ℝ) :
    fderiv ℝ f p q = ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (t • p) p q := by
  simpa only [zero_add, sub_zero, hf.deriv_zero, zero_apply, sub_zero] using
    hf.fderiv_sub_eq_integral_hessian 0 p q

end IsAdmissibleIntegrand

end AdmissibleIntegrand

/-! ### Section 2: Recession Function -/

section RecessionFunction

/-- The recession function `f_∞(p) = lim_{t → ∞} t⁻¹ f(t p)` of an integrand `f`. -/
@[expose] noncomputable def recessionIntegrand {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (p : Matrix (Fin 2) (Fin N) ℝ) : ℝ :=
  TauCeti.realRecessionFun f p

/-- Definitional equality expanding `recessionIntegrand f p`. -/
theorem recessionIntegrand_def {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    (p : Matrix (Fin 2) (Fin N) ℝ) :
    recessionIntegrand f p = TauCeti.realRecessionFun f p := rfl

private lemma convex_epigraph_coe {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) :
    Convex ℝ {q : Matrix (Fin 2) (Fin N) ℝ × ℝ | (f q.1 : EReal) ≤ (q.2 : EReal)} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  have h := hconv.2 (mem_univ q₁.1) (mem_univ q₂.1) ha hb hab
  simp only [smul_eq_mul] at h; exact h.trans (by nlinarith)

private lemma recessionFun_ereal_bounds {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] {a b A B : ℝ}
    (hgrowth : ∀ p, a * ‖p‖ - b ≤ f p ∧ f p ≤ A * ‖p‖ + B)
    (p : Matrix (Fin 2) (Fin N) ℝ) :
    ((a * ‖p‖ : ℝ) : EReal) ≤ TauCeti.recessionFun (fun x ↦ (f x : EReal)) p ∧
      TauCeti.recessionFun (fun x ↦ (f x : EReal)) p ≤ ((A * ‖p‖ : ℝ) : EReal) := by
  let φ : Matrix (Fin 2) (Fin N) ℝ → EReal := fun x ↦ (f x : EReal)
  have hlim := TauCeti.tendsto_recessionQuotient_atTop_recessionFun (TauCeti.isProper_coe f)
    (convex_epigraph_coe hf.convexOn)
    ((continuous_coe_real_ereal.comp hf.contDiff.continuous).lowerSemicontinuous)
    (x₀ := 0) (EReal.coe_ne_top (f 0)) p
  have hlow_tend : Tendsto (fun t : ℝ ↦ ((a * ‖p‖ - (b + f 0) / t : ℝ) : EReal)) atTop
      (𝓝 ((a * ‖p‖ : ℝ) : EReal)) := EReal.tendsto_coe.2 (by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))))
  have hup_tend : Tendsto (fun t : ℝ ↦ ((A * ‖p‖ + (B - f 0) / t : ℝ) : EReal)) atTop
      (𝓝 ((A * ‖p‖ : ℝ) : EReal)) := EReal.tendsto_coe.2 (by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))))
  have hlow_ev : ∀ᶠ t : ℝ in atTop, ((a * ‖p‖ - (b + f 0) / t : ℝ) : EReal) ≤
      ((t⁻¹ : ℝ) : EReal) * (φ (0 + t • p) - (φ 0).toReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [φ, zero_add, EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    have hlb := (hgrowth (t • p)).1; rw [norm_smul, Real.norm_of_nonneg ht.le] at hlb
    have h1 : t⁻¹ * (a * (t * ‖p‖) - b - f 0) ≤ t⁻¹ * (f (t • p) - f 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 ht).le
    have h2 : a * ‖p‖ - (b + f 0) / t = t⁻¹ * (a * (t * ‖p‖) - b - f 0) := by
      field_simp [ht.ne']; ring
    linarith
  have hup_ev : ∀ᶠ t : ℝ in atTop, ((t⁻¹ : ℝ) : EReal) * (φ (0 + t • p) - (φ 0).toReal) ≤
      ((A * ‖p‖ + (B - f 0) / t : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [φ, zero_add, EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    have hub := (hgrowth (t • p)).2; rw [norm_smul, Real.norm_of_nonneg ht.le] at hub
    have h1 : t⁻¹ * (f (t • p) - f 0) ≤ t⁻¹ * (A * (t * ‖p‖) + B - f 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 ht).le
    have h2 : t⁻¹ * (A * (t * ‖p‖) + B - f 0) = A * ‖p‖ + (B - f 0) / t := by
      field_simp [ht.ne']; ring
    linarith
  exact ⟨le_of_tendsto_of_tendsto hlow_tend hlim hlow_ev,
    le_of_tendsto_of_tendsto hlim hup_tend hup_ev⟩

private lemma recessionFun_eq_coe {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (p : Matrix (Fin 2) (Fin N) ℝ) :
    TauCeti.recessionFun (fun x ↦ (f x : EReal)) p = (recessionIntegrand f p : EReal) := by
  obtain ⟨_, _, _, _, _, _, _, _, hgrowth⟩ := hf.linearGrowth
  obtain ⟨hlb, hub⟩ := recessionFun_ereal_bounds hgrowth p
  rw [recessionIntegrand_def, TauCeti.realRecessionFun_def]
  exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hub)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlb)).symm

/-- Two-sided linear norm bounds `a * ‖p‖ ≤ recessionIntegrand f p ≤ A * ‖p‖`. -/
theorem recessionIntegrand_bounds {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] :
    ∃ a > 0, ∃ A > 0, ∀ p, a * ‖p‖ ≤ recessionIntegrand f p ∧ recessionIntegrand f p ≤ A * ‖p‖ := by
  obtain ⟨a, ha, _, _, A, hA, _, _, hgrowth⟩ := hf.linearGrowth
  refine ⟨a, ha, A, hA, fun p ↦ ?_⟩
  obtain ⟨hlb, hub⟩ := recessionFun_ereal_bounds hgrowth p
  exact ⟨EReal.coe_le_coe_iff.1 (by rwa [recessionFun_eq_coe p] at hlb),
    EReal.coe_le_coe_iff.1 (by rwa [recessionFun_eq_coe p] at hub)⟩

/-- Ray limit formula `t⁻¹ * f(t • p) → recessionIntegrand f p` as `t → ∞`. -/
theorem tendsto_recessionIntegrand {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (p : Matrix (Fin 2) (Fin N) ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * f (t • p)) atTop (𝓝 (recessionIntegrand f p)) := by
  have hlim_ereal := TauCeti.tendsto_recessionQuotient_atTop_recessionFun
    (TauCeti.isProper_coe f) (convex_epigraph_coe hf.convexOn)
    ((continuous_coe_real_ereal.comp hf.contDiff.continuous).lowerSemicontinuous)
    (x₀ := 0) (EReal.coe_ne_top (f 0)) p
  rw [recessionFun_eq_coe p] at hlim_ereal
  have hlim_real : Tendsto (fun s : ℝ ↦ s⁻¹ * (f (s • p) - f 0)) atTop
      (𝓝 (recessionIntegrand f p)) :=
    EReal.tendsto_coe.1 <| hlim_ereal.congr fun s ↦ by simp [EReal.coe_mul, EReal.coe_sub]
  have hadd := hlim_real.add ((tendsto_const_nhds (x := f 0)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  rw [mul_zero, add_zero] at hadd
  refine hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
  dsimp only; rw [mul_sub, mul_comm s⁻¹ (f 0), sub_add_cancel]

/-- Pointwise nonnegativity of `recessionIntegrand f`. -/
theorem recessionIntegrand_nonneg {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (p : Matrix (Fin 2) (Fin N) ℝ) :
    0 ≤ recessionIntegrand f p := by
  obtain ⟨a, ha, _, _, hb⟩ := recessionIntegrand_bounds (f := f)
  exact (mul_nonneg ha.le (norm_nonneg p)).trans (hb p).1

/-- Vanishing of `recessionIntegrand f` at the origin. -/
@[simp]
theorem recessionIntegrand_zero {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} :
    recessionIntegrand f 0 = 0 := by
  rw [recessionIntegrand_def, TauCeti.realRecessionFun_def,
    TauCeti.recessionFun_zero (TauCeti.isProper_coe f), EReal.toReal_zero]

/-- Positive homogeneity of degree `1` of `recessionIntegrand f`. -/
theorem recessionIntegrand_smul {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] {t : ℝ} (ht : 0 ≤ t) (p : Matrix (Fin 2) (Fin N) ℝ) :
    recessionIntegrand f (t • p) = t * recessionIntegrand f p := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_smul, zero_mul, recessionIntegrand_zero]
  · rw [← EReal.coe_eq_coe_iff, ← recessionFun_eq_coe (t • p),
      TauCeti.recessionFun_smul_of_pos ht_pos p, recessionFun_eq_coe p, EReal.coe_mul]

/-- Subadditivity of `recessionIntegrand f`. -/
theorem recessionIntegrand_add_le {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (p₁ p₂ : Matrix (Fin 2) (Fin N) ℝ) :
    recessionIntegrand f (p₁ + p₂) ≤ recessionIntegrand f p₁ + recessionIntegrand f p₂ := by
  have hsub := TauCeti.recessionFun_add_le_of_isProper (TauCeti.isProper_coe f) p₁ p₂
  rw [recessionFun_eq_coe (p₁ + p₂), recessionFun_eq_coe p₁, recessionFun_eq_coe p₂,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
  exact hsub

/-- Global convexity of `recessionIntegrand f`. -/
theorem recessionIntegrand_convexOn {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] : ConvexOn ℝ Set.univ (recessionIntegrand f) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc recessionIntegrand f (a • p₁ + b • p₂)
      ≤ recessionIntegrand f (a • p₁) + recessionIntegrand f (b • p₂) :=
        recessionIntegrand_add_le _ _
    _ = a * recessionIntegrand f p₁ + b * recessionIntegrand f p₂ := by
        rw [recessionIntegrand_smul ha p₁, recessionIntegrand_smul hb p₂]

/-- Global Lipschitz continuity of `recessionIntegrand f`. -/
theorem recessionIntegrand_lipschitzWith {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] : ∃ A : ℝ≥0, 0 < A ∧ LipschitzWith A (recessionIntegrand f) := by
  obtain ⟨_, _, A, hA, hb⟩ := recessionIntegrand_bounds (f := f)
  refine ⟨⟨A, hA.le⟩, hA, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have hsub : ∀ u v : Matrix (Fin 2) (Fin N) ℝ,
      recessionIntegrand f u - recessionIntegrand f v ≤ A * ‖u - v‖ := fun u v ↦ by
    have hadd := recessionIntegrand_add_le (f := f) v (u - v)
    rw [add_sub_cancel] at hadd; linarith [(hb (u - v)).2]
  rw [Real.dist_eq, dist_eq_norm]; erw [NNReal.coe_mk]
  have hyx : recessionIntegrand f q - recessionIntegrand f p ≤ A * ‖p - q‖ := by
    simpa only [norm_sub_rev q p] using hsub q p
  exact abs_le.2 ⟨by linarith [hyx], hsub p q⟩

/-- Continuity of `recessionIntegrand f`. -/
theorem recessionIntegrand_continuous {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] : Continuous (recessionIntegrand f) :=
  let ⟨_, _, hlip⟩ := recessionIntegrand_lipschitzWith (f := f); hlip.continuous

/-- Evenness of `f` passes to `recessionIntegrand f`. -/
theorem recessionIntegrand_even {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (heven : ∀ p, f (-p) = f p) (p : Matrix (Fin 2) (Fin N) ℝ) :
    recessionIntegrand f (-p) = recessionIntegrand f p :=
  tendsto_nhds_unique (tendsto_recessionIntegrand (-p))
    ((tendsto_recessionIntegrand p).congr fun t ↦ by rw [smul_neg, heven (t • p)])

/-- When `1 ≤ N` and `f` is radial, `recessionIntegrand f` is a positive scalar multiple of the
Frobenius norm. -/
theorem recessionIntegrand_radial_pos {N : ℕ} (hN : 1 ≤ N) {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (hrad : ∃ g : ℝ → ℝ, ∀ p, f p = g ‖p‖) :
    ∃ c > 0, ∀ p, recessionIntegrand f p = c * ‖p‖ := by
  obtain ⟨g, hg⟩ := hrad
  let e : Matrix (Fin 2) (Fin N) ℝ := Matrix.single 0 ⟨0, hN⟩ 1
  have he_norm : ‖e‖ = 1 := by simpa [e] using norm_matrix_single_eq (0 : Fin 2) ⟨0, hN⟩ 1
  obtain ⟨a, ha, _, _, hb⟩ := recessionIntegrand_bounds (f := f)
  have hc_pos : 0 < recessionIntegrand f e := by
    have h1 := (hb e).1; rw [he_norm, mul_one] at h1; exact lt_of_lt_of_le ha h1
  refine ⟨recessionIntegrand f e, hc_pos, fun p ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp; simp
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp
    have hmul := ((tendsto_recessionIntegrand (f := f) e).comp
      (tendsto_id.atTop_mul_const hp_pos)).const_mul ‖p‖
    rw [mul_comm ‖p‖ (recessionIntegrand f e)] at hmul
    refine tendsto_nhds_unique (tendsto_recessionIntegrand p)
      (hmul.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_))
    have hnorm_eq : ‖t • p‖ = ‖(t * ‖p‖) • e‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
        Real.norm_of_nonneg (mul_pos ht hp_pos).le, he_norm, mul_one]
    dsimp only [Function.comp_apply, id_eq]
    rw [hg (t • p), hnorm_eq, ← hg ((t * ‖p‖) • e), mul_comm t ‖p‖]
    field_simp [ht.ne', hp_pos.ne']

/-- Radial symmetry of `f` forces `recessionIntegrand f p = c * ‖p‖` with `c ≥ 0`. -/
theorem recessionIntegrand_radial {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [IsAdmissibleIntegrand f] (hrad : ∃ g : ℝ → ℝ, ∀ p, f p = g ‖p‖) :
    ∃ c ≥ 0, ∀ p, recessionIntegrand f p = c * ‖p‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, le_rfl, fun p ↦ by obtain rfl : p = 0 := Subsingleton.elim p 0; simp⟩
  · obtain ⟨c, hc, h⟩ := recessionIntegrand_radial_pos hN hrad; exact ⟨c, hc.le, h⟩

/-- Strict directional gradient bound `Df(q)(p) < f_∞(p)` for all `q` and all `p ≠ 0`. -/
theorem fderiv_lt_recessionIntegrand {N : ℕ} {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    [hf : IsAdmissibleIntegrand f] (q : Matrix (Fin 2) (Fin N) ℝ)
    {p : Matrix (Fin 2) (Fin N) ℝ} (hp : p ≠ 0) :
    fderiv ℝ f q p < recessionIntegrand f p := by
  let φ : ℝ → ℝ := fun t ↦ f (q + t • p)
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ f (q + t • p) p
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t :=
    fun t ↦ IsAdmissibleIntegrand.hasDerivAt_line hf.contDiff q p t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (fderiv ℝ (fderiv ℝ f) (q + t • p) p p) t :=
    fun t ↦ IsAdmissibleIntegrand.hasDerivAt_line_fderiv hf.contDiff q p p t
  have hψ_mono : Monotone ψ := monotone_of_deriv_nonneg
    (fun t ↦ (hψ_deriv t).differentiableAt) fun t ↦ by
      rw [(hψ_deriv t).deriv]; exact hf.hessian_nonneg (q + t • p) p
  have hψ_strict : ψ 0 < ψ 3 := by
    have hs : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 2 ∧ q + s • p ≠ 0 := by
      by_cases h1 : q + (1 : ℝ) • p = 0
      · refine ⟨2, by norm_num, le_rfl, fun h2 ↦ hp ?_⟩
        have hsub : (q + (2 : ℝ) • p) - (q + (1 : ℝ) • p) = p := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
        rw [h1, h2, sub_zero] at hsub; exact hsub.symm
      · exact ⟨1, zero_le_one, by norm_num, h1⟩
    obtain ⟨s, hs0, hs2, hqs⟩ := hs
    have hpos : 0 < fderiv ℝ (fderiv ℝ f) (q + s • p) p p := hf.hessian_pos (q + s • p) p hqs hp
    have htend : Tendsto (fun h : ℝ ↦ (ψ (s + h) - ψ s) / h) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (fderiv ℝ f) (q + s • p) p p)) := by
      have hd := (hψ_deriv s).tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun _ hx ↦ ne_of_gt hx)
      simpa only [smul_eq_mul, div_eq_inv_mul] using hd
    have hev := Eventually.and (htend.eventually (Ioi_mem_nhds hpos))
      (Eventually.and self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))))
    obtain ⟨h, hh_pos, hh_gt, _⟩ := hev.exists
    have hlt_s : ψ s < ψ (s + h) := by
      have hmul := mul_pos hh_pos hh_gt; rw [div_mul_cancel₀ _ hh_gt.ne'] at hmul; linarith
    exact lt_of_le_of_lt (hψ_mono hs0) (lt_of_lt_of_le hlt_s (hψ_mono (by linarith)))
  have hψ_cont : Continuous ψ :=
    ((hf.contDiff.continuous_fderiv (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  obtain ⟨L, _, hlip⟩ := hf.lipschitzWith
  have hle_rec : ψ 3 ≤ recessionIntegrand f p := by
    have hbound : ∀ t : ℝ, 3 ≤ t →
        ψ 3 + (φ 3 - 3 * ψ 3 - L * ‖q‖) * t⁻¹ ≤ t⁻¹ * f (t • p) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
      have hftc : ∫ s in (3 : ℝ)..t, ψ s = φ t - φ 3 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
          (hψ_cont.intervalIntegrable 3 t)
      have hmono_int : ∫ s in (3 : ℝ)..t, ψ 3 ≤ ∫ s in (3 : ℝ)..t, ψ s :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const
          (hψ_cont.intervalIntegrable 3 t) fun s hs ↦ hψ_mono hs.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono_int
      have hφ_lb : φ 3 + (t - 3) * ψ 3 ≤ f (q + t • p) := by
        change φ 3 + (t - 3) * ψ 3 ≤ φ t; linarith
      have hlip_q : f (q + t • p) - f (t • p) ≤ L * ‖q‖ := by
        have h1 := hlip.dist_le_mul (q + t • p) (t • p)
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_right] at h1; exact (le_abs_self _).trans h1
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : φ 3 - 3 * ψ 3 - L * ‖q‖ + t * ψ 3 ≤ f (t • p)) (inv_pos.2 ht_pos).le
      have hident : t⁻¹ * (φ 3 - 3 * ψ 3 - L * ‖q‖ + t * ψ 3) =
          ψ 3 + (φ 3 - 3 * ψ 3 - L * ‖q‖) * t⁻¹ := by field_simp [ht_pos.ne']; ring
      linarith
    have htend_lb : Tendsto (fun t : ℝ ↦ ψ 3 + (φ 3 - 3 * ψ 3 - L * ‖q‖) * t⁻¹)
        atTop (𝓝 (ψ 3)) := by
      have h0 : Tendsto (fun t : ℝ ↦ ψ 3 + (φ 3 - 3 * ψ 3 - L * ‖q‖) * t⁻¹)
          atTop (𝓝 (ψ 3 + (φ 3 - 3 * ψ 3 - L * ‖q‖) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      simpa only [mul_zero, add_zero] using h0
    exact le_of_tendsto_of_tendsto htend_lb (tendsto_recessionIntegrand p)
      (eventually_ge_atTop 3 |>.mono hbound)
  exact lt_of_lt_of_le (by simpa only [ψ, zero_smul, add_zero] using hψ_strict) hle_rec

end RecessionFunction

/-! ### Section 3: Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- The minimal-surface area integrand `√(1 + ‖p‖²) - 1` on `2 × N` real matrices with respect
to the Frobenius norm. -/
@[expose] noncomputable def areaIntegrand (N : ℕ) (p : Matrix (Fin 2) (Fin N) ℝ) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2) - 1

/-- Definitional equality expanding `areaIntegrand N p`. -/
theorem areaIntegrand_def (N : ℕ) (p : Matrix (Fin 2) (Fin N) ℝ) :
    areaIntegrand N p = Real.sqrt (1 + ‖p‖ ^ 2) - 1 := rfl

private noncomputable def rowScaleCLM (N : ℕ) (c₀ c₁ : ℝ) :
    Matrix (Fin 2) (Fin N) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun idx : Fin 2 × Fin N ↦
        if idx.1 = 0 then c₀ * p 0 idx.2 else c₁ * p 1 idx.2
      map_add' := fun p q ↦ by ext ⟨i, j⟩; fin_cases i <;> simp [mul_add]
      map_smul' := fun r p ↦ by ext ⟨i, j⟩; fin_cases i <;> simp [mul_left_comm] }

private lemma norm_rowScaleCLM_sq {N : ℕ} (c₀ c₁ : ℝ) (p : Matrix (Fin 2) (Fin N) ℝ) :
    ‖rowScaleCLM N c₀ c₁ p‖ ^ 2 =
      c₀ ^ 2 * ∑ j : Fin N, (p 0 j) ^ 2 + c₁ ^ 2 * ∑ j : Fin N, (p 1 j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [rowScaleCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, Real.norm_eq_abs, sq_abs, mul_pow, Finset.mul_sum]

private lemma norm_frobenius_sq {N : ℕ} (p : Matrix (Fin 2) (Fin N) ℝ) :
    ‖p‖ ^ 2 = ∑ j : Fin N, (p 0 j) ^ 2 + ∑ j : Fin N, (p 1 j) ^ 2 := by
  have h1 := norm_rowScaleCLM_sq 1 1 p
  have h2 : ‖rowScaleCLM N 1 1 p‖ = ‖p‖ := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases i <;> simp [rowScaleCLM]
  rw [h2] at h1; simpa only [one_pow, one_mul] using h1

private lemma norm_rowScaleCLM_bounds {N : ℕ} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (p : Matrix (Fin 2) (Fin N) ℝ) :
    min c₀ c₁ * ‖p‖ ≤ ‖rowScaleCLM N c₀ c₁ p‖ ∧ ‖rowScaleCLM N c₀ c₁ p‖ ≤ max c₀ c₁ * ‖p‖ := by
  have hmin : 0 < min c₀ c₁ := lt_min hc₀ hc₁
  have hmax : 0 < max c₀ c₁ := lt_max_of_lt_left hc₀
  have hlow_sq : (min c₀ c₁ * ‖p‖) ^ 2 ≤ ‖rowScaleCLM N c₀ c₁ p‖ ^ 2 := by
    rw [mul_pow, norm_frobenius_sq p, norm_rowScaleCLM_sq, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmin.le (min_le_left c₀ c₁) 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmin.le (min_le_right c₀ c₁) 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hhigh_sq : ‖rowScaleCLM N c₀ c₁ p‖ ^ 2 ≤ (max c₀ c₁ * ‖p‖) ^ 2 := by
    rw [mul_pow, norm_frobenius_sq p, norm_rowScaleCLM_sq, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₀.le (le_max_left c₀ c₁) 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₁.le (le_max_right c₀ c₁) 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact ⟨(abs_le_of_sq_le_sq' hlow_sq (norm_nonneg _)).2,
    (abs_le_of_sq_le_sq' hhigh_sq (mul_nonneg hmax.le (norm_nonneg _))).2⟩

private lemma isAdmissibleIntegrand_sqrt_comp {N : ℕ}
    (T : Matrix (Fin 2) (Fin N) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin N))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hT : ∀ p, c₁ * ‖p‖ ≤ ‖T p‖ ∧ ‖T p‖ ≤ c₂ * ‖p‖) :
    IsAdmissibleIntegrand (fun p ↦ Real.sqrt (1 + ‖T p‖ ^ 2) - 1) := by
  let V := EuclideanSpace ℝ (Fin 2 × Fin N)
  let g : V → ℝ := fun y ↦ TauCeti.areaTypeIntegrand 2 y - 1
  have hfg : (fun p ↦ Real.sqrt (1 + ‖T p‖ ^ 2) - 1) = g ∘ T := by
    ext p; simp only [Function.comp_apply, g, TauCeti.areaTypeIntegrand_def, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
  rw [hfg]
  have hg_cd : ContDiff ℝ 2 g :=
    TauCeti.isMuEllipticWith_areaTypeIntegrand_two.contDiff.sub contDiff_const
  have hcd : ContDiff ℝ 2 (g ∘ T) := hg_cd.comp T.contDiff
  have hnonneg : ∀ p, 0 ≤ (g ∘ T) p := fun p ↦ by
    have h2 : Real.sqrt 1 ≤ Real.sqrt (1 + ‖T p‖ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖T p‖])
    rw [Real.sqrt_one] at h2
    simp only [Function.comp_apply, g, TauCeti.areaTypeIntegrand_def, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    linarith
  have hgrowth : ∃ a > 0, ∃ b > 0, ∃ A > 0, ∃ B > 0,
      ∀ p, a * ‖p‖ - b ≤ (g ∘ T) p ∧ (g ∘ T) p ≤ A * ‖p‖ + B := by
    refine ⟨c₁, hc₁, 1, zero_lt_one, c₂, hc₂, 1, zero_lt_one, fun p ↦ ?_⟩
    simp only [Function.comp_apply, g, TauCeti.areaTypeIntegrand_def, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    have hlo : ‖T p‖ ≤ Real.sqrt (1 + ‖T p‖ ^ 2) :=
      calc ‖T p‖ = Real.sqrt (‖T p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (T p))).symm
        _ ≤ Real.sqrt (1 + ‖T p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hhi : Real.sqrt (1 + ‖T p‖ ^ 2) ≤ 1 + ‖T p‖ :=
      calc Real.sqrt (1 + ‖T p‖ ^ 2)
          ≤ Real.sqrt ((1 + ‖T p‖) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (T p)])
        _ = 1 + ‖T p‖ := Real.sqrt_sq (by positivity)
    exact ⟨by linarith [(hT p).1], by linarith [(hT p).2]⟩
  have hf1 : ∀ p, fderiv ℝ (fun x ↦ g (T x)) p = (fderiv ℝ g (T p)).comp (T : _ →L[ℝ] V) :=
    fun p ↦ ((hg_cd.differentiable (by norm_num) (T p)).hasFDerivAt.comp p T.hasFDerivAt).fderiv
  have hfd_g : fderiv ℝ g = fderiv ℝ (TauCeti.areaTypeIntegrand (V := V) 2) := by
    ext y v
    exact (((TauCeti.isMuEllipticWith_areaTypeIntegrand_two.contDiff.differentiable
      (by norm_num) y).hasFDerivAt.sub_const (1 : ℝ)).fderiv) ▸ rfl
  have hf2 : ∀ p q₁ q₂,
      fderiv ℝ (fderiv ℝ (g ∘ T)) p q₁ q₂ =
        fderiv ℝ (fderiv ℝ (TauCeti.areaTypeIntegrand (V := V) 2)) (T p) (T q₁) (T q₂) := by
    intro p q₁ q₂
    have hsymm_gt : fderiv ℝ (fderiv ℝ (g ∘ T)) p q₁ q₂ = fderiv ℝ (fderiv ℝ (g ∘ T)) p q₂ q₁ :=
      ((hcd.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)).eq q₁ q₂
    have hdiff_gt : Differentiable ℝ (fderiv ℝ (g ∘ T)) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have hsnd : fderiv ℝ (fderiv ℝ (g ∘ T)) p q₂ q₁ =
        fderiv ℝ (fun y ↦ fderiv ℝ (g ∘ T) y q₁) p q₂ := by
      have h0 : HasFDerivAt (fun _ : Matrix (Fin 2) (Fin N) ℝ ↦ q₁)
          (0 : Matrix (Fin 2) (Fin N) ℝ →L[ℝ] Matrix (Fin 2) (Fin N) ℝ) p :=
        hasFDerivAt_const q₁ p
      have h1 := DFunLike.congr_fun ((hdiff_gt p).hasFDerivAt.clm_apply h0).fderiv q₂
      rw [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h1
      exact h1.symm
    have hdiff_fg : DifferentiableAt ℝ (fderiv ℝ g) (T p) :=
      ((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
    have hder_comp : HasFDerivAt (fun y ↦ fderiv ℝ (fun x ↦ g (T x)) y q₁)
        (((ContinuousLinearMap.apply ℝ ℝ (T q₁)).comp (fderiv ℝ (fderiv ℝ g) (T p))).comp
          (T : _ →L[ℝ] V)) p := by
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (T q₁)).hasFDerivAt.comp (T p)
        hdiff_fg.hasFDerivAt).comp p T.hasFDerivAt
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        change fderiv ℝ (fun x ↦ g (T x)) y q₁ = fderiv ℝ g (T y) (T q₁)
        rw [hf1 y, ContinuousLinearMap.comp_apply])
    have hcomp_der := DFunLike.congr_fun hder_comp.fderiv q₂
    refine (hsymm_gt.trans hsnd).trans ?_
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ g (T x)) y q₁) p q₂ = _
    rw [hcomp_der]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hfd_g]
    exact ((TauCeti.isMuEllipticWith_areaTypeIntegrand_two.contDiff.contDiffAt
      (x := T p)).isSymmSndFDerivAt (by simp)).eq (T q₂) (T q₁)
  have hhess_pos : ∀ p q, p ≠ 0 → q ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (g ∘ T)) p q q := by
    intro p q _ hq
    rw [hf2 p q q]
    have hTq : T q ≠ 0 := fun h0 ↦ by
      have hle := (hT q).1; rw [h0, norm_zero] at hle
      exact hq (norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hle hc₁) (norm_nonneg q)))
    exact TauCeti.isMuEllipticWith_areaTypeIntegrand_two.hessian_pos_of_ne_zero (T p) hTq
  have hderiv_zero : fderiv ℝ (g ∘ T) 0 = 0 := by
    have hmin0 : IsMinOn (g : V → ℝ) Set.univ 0 := fun y _ ↦ by
      simp only [g, TauCeti.areaTypeIntegrand_def, norm_zero, Real.rpow_two, ← Real.sqrt_eq_rpow,
        mem_ofPred_eq]
      have h2 := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖] : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2)
      rw [Real.sqrt_one] at h2
      have h0 : (1 : ℝ) + 0 ^ 2 = 1 := by norm_num
      rw [h0, Real.sqrt_one]; linarith
    have h0 : fderiv ℝ g 0 = 0 := (hmin0.isLocalMin Filter.univ_mem).fderiv_eq_zero
    ext q; change fderiv ℝ (fun x ↦ g (T x)) 0 q = 0
    rw [hf1 0, ContinuousLinearMap.comp_apply, map_zero, h0]; simp
  have hmemLp : MemLp (fderiv ℝ (fderiv ℝ (g ∘ T))) ⊤ volume := by
    have hcd2 : Continuous (fderiv ℝ (fderiv ℝ (g ∘ T))) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    obtain ⟨C, hC0, hC⟩ := T.bound
    let M : ℝ := 2 * C ^ 2
    refine memLp_top_of_bound (E := Matrix (Fin 2) (Fin N) ℝ →L[ℝ] Matrix (Fin 2) (Fin N) ℝ →L[ℝ] ℝ)
      (μ := volume) hcd2.aestronglyMeasurable M (Eventually.of_forall fun p ↦ ?_)
    refine ContinuousLinearMap.opNorm_le_bound (F := Matrix (Fin 2) (Fin N) ℝ →L[ℝ] ℝ)
      _ (by positivity) fun q₁ ↦
      ContinuousLinearMap.opNorm_le_bound (F := ℝ) _ (by positivity) fun q₂ ↦ ?_
    rw [Real.norm_eq_abs, hf2 p q₁ q₂]
    let B : V →L[ℝ] V →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (TauCeti.areaTypeIntegrand (V := V) 2)) (T p)
    have hdiag : ∀ v : V, 0 ≤ B v v ∧ B v v ≤ ‖v‖ ^ 2 := fun v ↦ by
      have hlo := TauCeti.isMuEllipticWith_areaTypeIntegrand_two.hessian_lower (T p) v
      have hhi := TauCeti.isMuEllipticWith_areaTypeIntegrand_two.hessian_upper (T p) v
      have h1 : (1 : ℝ) ≤ (1 + ‖T p‖ ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by linarith [sq_nonneg ‖T p‖]) (by norm_num)
      exact ⟨(by positivity : 0 ≤ 1 * ‖v‖ ^ 2 / (1 + ‖T p‖ ^ 2) ^ ((3 : ℝ) / 2)).trans hlo,
        hhi.trans (by rw [one_mul]; exact div_le_self (sq_nonneg ‖v‖) h1)⟩
    have habs : ∀ x y : V, |B x y| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := fun x y ↦ by
      have hsymm : B x y = B y x :=
        ((TauCeti.isMuEllipticWith_areaTypeIntegrand_two.contDiff.contDiffAt
          (x := T p)).isSymmSndFDerivAt (by simp)).eq x y
      have hpol : 4 * B x y = B (x + y) (x + y) - B (x - y) (x - y) := by
        simp only [map_add, map_sub, add_apply, sub_apply, hsymm]; ring
      have hpar := parallelogram_law_with_norm ℝ x y
      set m₁ : ℝ := ‖x‖
      set m₂ : ℝ := ‖y‖
      have h1 := (hdiag (x + y)).1
      have h2 := (hdiag (x + y)).2
      have h3 := (hdiag (x - y)).1
      have h4 := (hdiag (x - y)).2
      exact abs_le.2 ⟨by linarith [h1, h4, hpol, hpar, sq_nonneg m₁, sq_nonneg m₂],
        by linarith [h2, h3, hpol, hpar, sq_nonneg m₁, sq_nonneg m₂]⟩
    by_cases hq₁ : q₁ = 0
    · subst hq₁; simp
    by_cases hq₂ : q₂ = 0
    · subst hq₂; simp
    let u : Matrix (Fin 2) (Fin N) ℝ := ‖q₁‖⁻¹ • q₁
    let v : Matrix (Fin 2) (Fin N) ℝ := ‖q₂‖⁻¹ • q₂
    have hnu : ‖u‖ = 1 := norm_smul_inv_norm hq₁
    have hnv : ‖v‖ = 1 := norm_smul_inv_norm hq₂
    have hTu : ‖T u‖ ≤ C := (hC u).trans_eq (by rw [hnu, mul_one])
    have hTv : ‖T v‖ ≤ C := (hC v).trans_eq (by rw [hnv, mul_one])
    have huv : |B (T u) (T v)| ≤ M := by
      have h1 := habs (T u) (T v)
      have hsq1 : ‖T u‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTu 2
      have hsq2 : ‖T v‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTv 2
      change |B (T u) (T v)| ≤ 2 * C ^ 2
      linarith
    have hbilin : B (T q₁) (T q₂) = (‖q₁‖ * ‖q₂‖) * B (T u) (T v) := by
      have hq₁_eq : q₁ = ‖q₁‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.2 hq₁) q₁).symm
      have hq₂_eq : q₂ = ‖q₂‖ • v := (smul_inv_smul₀ (norm_ne_zero_iff.2 hq₂) q₂).symm
      conv_lhs => rw [hq₁_eq, hq₂_eq]
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [hbilin, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg q₁) (norm_nonneg q₂))]
    calc (‖q₁‖ * ‖q₂‖) * |B (T u) (T v)|
        ≤ (‖q₁‖ * ‖q₂‖) * M := mul_le_mul_of_nonneg_left huv (by positivity)
      _ = M * ‖q₁‖ * ‖q₂‖ := by ring
  exact ⟨hcd, hnonneg, hgrowth, hhess_pos, hderiv_zero, hmemLp⟩

/-- The minimal-surface area integrand `areaIntegrand N` is an admissible integrand for every
`N : ℕ`. -/
instance instIsAdmissibleIntegrandAreaIntegrand (N : ℕ) :
    IsAdmissibleIntegrand (areaIntegrand N) := by
  have heq : areaIntegrand N = fun p ↦ Real.sqrt (1 + ‖rowScaleCLM N 1 1 p‖ ^ 2) - 1 := by
    ext p
    have hn : ‖rowScaleCLM N 1 1 p‖ = ‖p‖ := by
      have h := norm_rowScaleCLM_bounds (N := N) zero_lt_one zero_lt_one p
      simp only [min_self, max_self, one_mul] at h; exact le_antisymm h.2 h.1
    rw [areaIntegrand_def, hn]
  rw [heq]
  exact isAdmissibleIntegrand_sqrt_comp (rowScaleCLM N 1 1) zero_lt_one zero_lt_one
    fun p ↦ by simpa using norm_rowScaleCLM_bounds (N := N) zero_lt_one zero_lt_one p

/-- Admissibility of `areaIntegrand N` for every `N : ℕ`. -/
theorem isAdmissibleIntegrand_areaIntegrand (N : ℕ) :
    IsAdmissibleIntegrand (areaIntegrand N) :=
  instIsAdmissibleIntegrandAreaIntegrand N

/-- Anisotropic area-type integrand obtained by scaling row `0` by `1` and row `1` by `2`. -/
@[expose] noncomputable def anisotropicAreaIntegrand (N : ℕ) (p : Matrix (Fin 2) (Fin N) ℝ) : ℝ :=
  Real.sqrt (1 + ‖(Matrix.of fun i : Fin 2 ↦ fun j : Fin N ↦
    if i = 0 then p 0 j else 2 * p 1 j)‖ ^ 2) - 1

/-- Definitional equality expanding `anisotropicAreaIntegrand N p`. -/
theorem anisotropicAreaIntegrand_def (N : ℕ) (p : Matrix (Fin 2) (Fin N) ℝ) :
    anisotropicAreaIntegrand N p =
      Real.sqrt (1 + ‖(Matrix.of fun i : Fin 2 ↦ fun j : Fin N ↦
        if i = 0 then p 0 j else 2 * p 1 j)‖ ^ 2) - 1 := rfl

/-- The anisotropic area-type integrand `anisotropicAreaIntegrand N` is an admissible integrand for
every `N : ℕ`. -/
theorem isAdmissibleIntegrand_anisotropicAreaIntegrand (N : ℕ) :
    IsAdmissibleIntegrand (anisotropicAreaIntegrand N) := by
  have heq : anisotropicAreaIntegrand N =
      fun p ↦ Real.sqrt (1 + ‖rowScaleCLM N 1 2 p‖ ^ 2) - 1 := by
    ext p
    have hn : ‖rowScaleCLM N 1 2 p‖ =
        ‖(Matrix.of fun i : Fin 2 ↦ fun j : Fin N ↦ if i = 0 then p 0 j else 2 * p 1 j)‖ := by
      rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      fin_cases i <;> simp [rowScaleCLM]
    rw [anisotropicAreaIntegrand_def, hn]
  rw [heq]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h12 : min (1 : ℝ) 2 = 1 := min_eq_left (by norm_num)
  have hmax12 : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
  exact isAdmissibleIntegrand_sqrt_comp (rowScaleCLM N 1 2) zero_lt_one h2
    fun p ↦ by
      have h := norm_rowScaleCLM_bounds zero_lt_one h2 p
      rwa [h12, hmax12] at h

/-- Existence of a `C²`-radial admissible integrand for every target dimension `N`. -/
theorem exists_radial_admissibleIntegrand (N : ℕ) :
    ∃ f : Matrix (Fin 2) (Fin N) ℝ → ℝ,
      IsAdmissibleIntegrand f ∧ ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ∀ p, f p = g ‖p‖ :=
  ⟨areaIntegrand N, isAdmissibleIntegrand_areaIntegrand N,
    fun r : ℝ ↦ Real.sqrt (1 + r ^ 2) - 1,
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun r ↦ by positivity).sub contDiff_const,
    fun _ ↦ rfl⟩

/-- Existence of an even, non-radial admissible integrand for every target dimension `1 ≤ N`. -/
theorem exists_nonradial_even_admissibleIntegrand {N : ℕ} (hN : 1 ≤ N) :
    ∃ f : Matrix (Fin 2) (Fin N) ℝ → ℝ,
      IsAdmissibleIntegrand f ∧ (∀ p, f (-p) = f p) ∧ ¬ ∃ g : ℝ → ℝ, ∀ p, f p = g ‖p‖ := by
  refine ⟨anisotropicAreaIntegrand N, isAdmissibleIntegrand_anisotropicAreaIntegrand N,
    fun p ↦ ?_, ?_⟩
  · have hneg :
        (Matrix.of fun i : Fin 2 ↦ fun j : Fin N ↦ if i = 0 then (-p) 0 j else 2 * (-p) 1 j) =
        -(Matrix.of fun i : Fin 2 ↦ fun j : Fin N ↦ if i = 0 then p 0 j else 2 * p 1 j) := by
      ext i j; fin_cases i <;> simp
    rw [anisotropicAreaIntegrand_def, anisotropicAreaIntegrand_def, hneg, norm_neg]
  · rintro ⟨g, hg⟩
    let j₀ : Fin N := ⟨0, hN⟩
    let p₁ : Matrix (Fin 2) (Fin N) ℝ := Matrix.single 0 j₀ 1
    let p₂ : Matrix (Fin 2) (Fin N) ℝ := Matrix.single 1 j₀ 1
    have hp₁_norm : ‖p₁‖ = 1 := by simpa [p₁] using norm_matrix_single_eq (0 : Fin 2) j₀ 1
    have hp₂_norm : ‖p₂‖ = 1 := by simpa [p₂] using norm_matrix_single_eq (1 : Fin 2) j₀ 1
    have hval1 : anisotropicAreaIntegrand N p₁ = Real.sqrt 2 - 1 := by
      have hm1 : (Matrix.of fun i : Fin 2 ↦ fun j : Fin N ↦
          if i = 0 then p₁ 0 j else 2 * p₁ 1 j) = p₁ := by
        ext i j; fin_cases i <;> simp [p₁]
      rw [anisotropicAreaIntegrand_def, hm1, hp₁_norm]; norm_num
    have hval2 : anisotropicAreaIntegrand N p₂ = Real.sqrt 5 - 1 := by
      have hm2 : (Matrix.of fun i : Fin 2 ↦ fun j : Fin N ↦
          if i = 0 then p₂ 0 j else 2 * p₂ 1 j) = (2 : ℝ) • p₂ := by
        ext i j; fin_cases i <;> simp [p₂]
      rw [anisotropicAreaIntegrand_def, hm2, norm_smul, Real.norm_of_nonneg (by norm_num),
        hp₂_norm]
      norm_num
    have heq_val : Real.sqrt 2 - 1 = Real.sqrt 5 - 1 := by
      rw [← hval1, ← hval2, hg p₁, hg p₂, hp₁_norm, hp₂_norm]
    have hsq : Real.sqrt 2 ^ 2 = Real.sqrt 5 ^ 2 :=
      congrArg (· ^ 2) (by linarith : Real.sqrt 2 = Real.sqrt 5)
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end ConcreteWitnesses

end Papers.arxiv_2610_14321

end
