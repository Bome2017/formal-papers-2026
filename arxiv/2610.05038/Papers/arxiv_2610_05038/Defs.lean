module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Core Definitions for Finite-Sum Monotone Inclusions

Core problem definitions (Assumption 1), regularized and shifted monotone operators, observable
forward--backward residuals, $L^2$ (RMS) norms, finite product probability measures for stochastic
iterations, and algorithm parameter schedules for `arXiv:2610.05038`.

## Main declarations

- `Papers.arxiv_2610_05038.meanOp`, `Papers.arxiv_2610_05038.IsMeanSquareLipschitz`,
  `Papers.arxiv_2610_05038.MainAssumption`
- `Papers.arxiv_2610_05038.regOp`, `Papers.arxiv_2610_05038.shiftedOp`,
  `Papers.arxiv_2610_05038.fbResidual`
- `Papers.arxiv_2610_05038.rmsNorm`, `Papers.arxiv_2610_05038.rmsNorm_add_le`,
  `Papers.arxiv_2610_05038.rmsNorm_sum_le_of_finite`,
  `Papers.arxiv_2610_05038.integral_norm_le_rmsNorm`
- `Papers.arxiv_2610_05038.unifFinMeasure`, `Papers.arxiv_2610_05038.bernMeasure`,
  `Papers.arxiv_2610_05038.FinStep`, `Papers.arxiv_2610_05038.finStepMeasure`
- `Papers.arxiv_2610_05038.muParam`, `Papers.arxiv_2610_05038.stageLam`,
  `Papers.arxiv_2610_05038.totalStages`, `Papers.arxiv_2610_05038.switchStage`,
  `Papers.arxiv_2610_05038.centeredTau`, `Papers.arxiv_2610_05038.centeredSteps`,
  `Papers.arxiv_2610_05038.trackBatchSize`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators ENNReal RealInnerProductSpace

universe u

@[expose] public section

/-- Recursive product space of `k` samples drawn from `α`, structured to support direct
`MeasureTheory.integral_prod` peeling of the last draw. -/
def FinStep (α : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => FinStep α k × α

instance instFintypeFinStep {α : Type u} [Fintype α] : ∀ k : ℕ, Fintype (FinStep α k)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | k + 1 =>
    let _ := instFintypeFinStep (α := α) k
    inferInstanceAs (Fintype (FinStep α k × α))

instance instFiniteFinStep {α : Type u} [Finite α] : ∀ k : ℕ, Finite (FinStep α k)
  | 0 => inferInstanceAs (Finite PUnit.{u + 1})
  | k + 1 =>
    have := instFiniteFinStep (α := α) k
    inferInstanceAs (Finite (FinStep α k × α))

instance instMeasurableSpaceFinStep {α : Type u} [MeasurableSpace α] :
    ∀ k : ℕ, MeasurableSpace (FinStep α k)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u + 1})
  | k + 1 =>
    let _ := instMeasurableSpaceFinStep (α := α) k
    inferInstanceAs (MeasurableSpace (FinStep α k × α))

instance instMeasurableSingletonClassFinStep {α : Type u} [MeasurableSpace α]
    [MeasurableSingletonClass α] : ∀ k : ℕ, MeasurableSingletonClass (FinStep α k)
  | 0 => inferInstanceAs (MeasurableSingletonClass PUnit.{u + 1})
  | k + 1 =>
    have := instMeasurableSingletonClassFinStep (α := α) k
    inferInstanceAs (MeasurableSingletonClass (FinStep α k × α))

instance instDiscreteMeasurableSpaceFinStep {α : Type u} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : ∀ k : ℕ, DiscreteMeasurableSpace (FinStep α k)
  | _ => ⟨fun s ↦ (Set.toFinite s).measurableSet⟩

end

public section

/-! ### Finite-sum monotone inclusion setup (Section 2.1, Assumption 1) -/

/-- The mean operator `F(x) = (1/n) ∑ᵢ Fᵢ(x)` of a finite-sum family on `ℝᵈ`. -/
noncomputable def meanOp {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, F i x

theorem meanOp_def {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    meanOp F = fun x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, F i x := by
  funext x
  unfold meanOp
  rfl

@[simp]
theorem meanOp_apply {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    meanOp F x = ((n : ℝ)⁻¹) • ∑ i : Fin n, F i x := by
  unfold meanOp
  rfl

/-- Mean-square `L`-Lipschitz continuity (eq. (2)):
`(1/n) ∑ᵢ ‖Fᵢ(x) - Fᵢ(y)‖² ≤ L² ‖x - y‖²` for all `x, y ∈ ℝᵈ`. -/
def IsMeanSquareLipschitz {n d : ℕ} (L : ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d),
    ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2

theorem isMeanSquareLipschitz_def {n d : ℕ} (L : ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMeanSquareLipschitz L F =
      (∀ x y : EuclideanSpace ℝ (Fin d),
        ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2) := by
  unfold IsMeanSquareLipschitz
  rfl

@[simp]
theorem isMeanSquareLipschitz_iff {n d : ℕ} {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsMeanSquareLipschitz L F ↔
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖F i x - F i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  unfold IsMeanSquareLipschitz
  rfl

/-- Standing Assumption 1 (`ass:main`): `F = (1/n) ∑ᵢ Fᵢ` is monotone, `G` is maximally monotone,
`Fᵢ` are mean-square `L`-Lipschitz, and `zer(F + G)` contains a point within distance `R` of `u₀`,
with `n ≥ 1` and `L, R > 0`. -/
structure MainAssumption {n d : ℕ} (L R : ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Number of components is positive (`n ≥ 1`). -/
  hn : 0 < n
  /-- Mean-square Lipschitz parameter is positive (`L > 0`). -/
  hL : 0 < L
  /-- Solution distance bound is positive (`R > 0`). -/
  hR : 0 < R
  /-- The mean operator `F` is monotone. -/
  hF_mono : IsMonotoneOperator (meanOp F)
  /-- The set-valued operator `G` is maximally monotone. -/
  hG_max : IsMaximalMonotone G
  /-- The component family `Fᵢ` is mean-square `L`-Lipschitz. -/
  hF_msl : IsMeanSquareLipschitz L F
  /-- There exists `u* ∈ zer(F + G)` with `‖u₀ - u*‖ ≤ R`. -/
  hexists_zero :
    ∃ uStar ∈ zeroSet (opAdd (ofFun (meanOp F)) G), ‖u₀ - uStar‖ ≤ R

/-! ### Auxiliary regularized operators and forward--backward residual -/

/-- The regularized set-valued operator `B_{λ, b}(x) = G(x) + λ x - b`. -/
def regOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → Set H) (lam : ℝ) (b : H) : H → Set H :=
  opAdd G (ofFun (fun x ↦ lam • x - b))

theorem regOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (G : H → Set H) (lam : ℝ) (b : H) :
    regOp G lam b = opAdd G (ofFun (fun x ↦ lam • x - b)) := by
  unfold regOp
  rfl

@[simp]
theorem mem_regOp_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {G : H → Set H} {lam : ℝ} {b x w : H} :
    w ∈ regOp G lam b x ↔ ∃ u ∈ G x, u + (lam • x - b) = w := by
  simp [regOp, mem_opAdd_iff, mem_ofFun_iff]

/-- The shifted regularized stage operator `H̃ = F + B_{λ, b} + e`. -/
def shiftedOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) (lam : ℝ) (b e : H) : H → Set H :=
  opAdd (ofFun (fun x ↦ F x + e)) (regOp G lam b)

theorem shiftedOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) (lam : ℝ) (b e : H) :
    shiftedOp F G lam b e = opAdd (ofFun (fun x ↦ F x + e)) (regOp G lam b) := by
  unfold shiftedOp
  rfl

@[simp]
theorem mem_shiftedOp_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {F : H → H} {G : H → Set H} {lam : ℝ} {b e x w : H} :
    w ∈ shiftedOp F G lam b e x ↔
      ∃ u ∈ G x, F x + e + (u + (lam • x - b)) = w := by
  simp [shiftedOp, mem_opAdd_iff, mem_ofFun_iff]

/-- The observable forward--backward residual mapping
`P_η(u) = η⁻¹ (u - J_{η G}(u - η F(u)))` (Section 2.2). -/
noncomputable def fbResidual {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) (η : ℝ) (u : H) : H :=
  η⁻¹ • (u - resolvent G η (u - η • F u))

theorem fbResidual_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) (η : ℝ) :
    fbResidual F G η = fun u ↦ η⁻¹ • (u - resolvent G η (u - η • F u)) := by
  funext u
  unfold fbResidual
  rfl

@[simp]
theorem fbResidual_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F : H → H) (G : H → Set H) (η : ℝ) (u : H) :
    fbResidual F G η u = η⁻¹ • (u - resolvent G η (u - η • F u)) := by
  unfold fbResidual
  rfl

/-! ### $L^2$ (RMS) norm and basic Hilbert/Minkowski inequalities -/

/-- The root-mean-square ($L^2$) norm `‖X‖_{L^2} = (∫ ‖X(ω)‖² dμ(ω))^{1/2}`. -/
noncomputable def rmsNorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) : ℝ :=
  Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ)

theorem rmsNorm_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) :
    rmsNorm μ X = Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) := by
  unfold rmsNorm
  rfl

theorem rmsNorm_nonneg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) : 0 ≤ rmsNorm μ X :=
  Real.sqrt_nonneg _

theorem rmsNorm_sq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) :
    (rmsNorm μ X) ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  rw [rmsNorm_def, Real.sq_sqrt]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem rmsNorm_le_of_integral_sq_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {X : Ω → E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ c ^ 2) :
    rmsNorm μ X ≤ c := by
  rw [rmsNorm_def]
  exact (Real.sqrt_le_left hc).2 h

theorem rmsNorm_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : E) :
    rmsNorm μ (fun _ ↦ c) = ‖c‖ := by
  rw [rmsNorm_def, integral_const, probReal_univ, one_smul, Real.sqrt_sq (norm_nonneg c)]

theorem rmsNorm_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) :
    rmsNorm μ (fun _ : Ω ↦ (0 : E)) = 0 := by
  simp [rmsNorm_def]

theorem rmsNorm_neg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) :
    rmsNorm μ (fun ω ↦ -X ω) = rmsNorm μ X := by
  simp [rmsNorm_def]

theorem rmsNorm_smul {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) (c : ℝ) (X : Ω → E) :
    rmsNorm μ (fun ω ↦ c • X ω) = |c| * rmsNorm μ X := by
  rw [rmsNorm_def, rmsNorm_def]
  have h1 : (fun ω ↦ ‖c • X ω‖ ^ 2) = fun ω ↦ c ^ 2 * ‖X ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem rmsNorm_mono {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Ω} {X : Ω → E} {Y : Ω → F}
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ)
    (hle : ∀ ω, ‖X ω‖ ≤ ‖Y ω‖) :
    rmsNorm μ X ≤ rmsNorm μ Y := by
  rw [rmsNorm_def, rmsNorm_def]
  apply Real.sqrt_le_sqrt
  exact integral_mono hX hY fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hle ω) 2

theorem rmsNorm_add_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {X Y : Ω → E}
    (hX_m : AEStronglyMeasurable X μ) (hY_m : AEStronglyMeasurable Y μ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    rmsNorm μ (fun ω ↦ X ω + Y ω) ≤ rmsNorm μ X + rmsNorm μ Y := by
  set a := rmsNorm μ X
  set b := rmsNorm μ Y
  have ha : 0 ≤ a := rmsNorm_nonneg μ X
  have hb : 0 ≤ b := rmsNorm_nonneg μ Y
  have ha2 : ∫ ω, ‖X ω‖ ^ 2 ∂μ = a ^ 2 := (rmsNorm_sq μ X).symm
  have hb2 : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = b ^ 2 := (rmsNorm_sq μ Y).symm
  have hXY : Integrable (fun ω ↦ ‖X ω‖ * ‖Y ω‖) μ := by
    have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2)) μ :=
      (hX.add hY).const_mul (1 / 2 : ℝ)
    refine Integrable.mono' hdom (hX_m.norm.mul hY_m.norm) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]
  apply rmsNorm_le_of_integral_sq_le (add_nonneg ha hb)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a ^ 2 - 2 * t * (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) + b ^ 2 := by
    intro t
    have h0 : 0 ≤ ∫ ω, (t ^ 2 * ‖X ω‖ ^ 2 - 2 * t * (‖X ω‖ * ‖Y ω‖) + ‖Y ω‖ ^ 2) ∂μ := by
      refine integral_nonneg fun ω ↦ ?_
      have : t ^ 2 * ‖X ω‖ ^ 2 - 2 * t * (‖X ω‖ * ‖Y ω‖) + ‖Y ω‖ ^ 2 =
          (t * ‖X ω‖ - ‖Y ω‖) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
    have h1 : Integrable (fun ω ↦ t ^ 2 * ‖X ω‖ ^ 2) μ := hX.const_mul _
    have h2 : Integrable (fun ω ↦ 2 * t * (‖X ω‖ * ‖Y ω‖)) μ := hXY.const_mul _
    have h12 : Integrable (fun ω ↦ t ^ 2 * ‖X ω‖ ^ 2 - 2 * t * (‖X ω‖ * ‖Y ω‖)) μ := h1.sub h2
    have hsplit : ∫ ω, (t ^ 2 * ‖X ω‖ ^ 2 - 2 * t * (‖X ω‖ * ‖Y ω‖) + ‖Y ω‖ ^ 2) ∂μ =
        t ^ 2 * a ^ 2 - 2 * t * (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) + b ^ 2 := by
      rw [integral_add h12 hY, integral_sub h1 h2, integral_const_mul, integral_const_mul,
        ha2, hb2]
    linarith
  have hcs : ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ ≤ a * b := by
    by_cases ha0 : a = 0
    · have hlin : ∀ t : ℝ, 2 * t * (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) ≤ b ^ 2 := by
        intro t; have := hquad t; rw [ha0] at this; linarith
      by_contra hlt
      push Not at hlt
      rw [ha0, zero_mul] at hlt
      have hbad := hlin ((b ^ 2 + 1) / (2 * ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ))
      have hsimp : 2 * ((b ^ 2 + 1) / (2 * ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ)) *
          (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) = b ^ 2 + 1 := by
        field_simp [hlt.ne']
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hb0 : b = 0
      · have hlin : ∀ t : ℝ, 0 ≤ t ^ 2 * a ^ 2 - 2 * t * (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) := by
          intro t; have := hquad t; rw [hb0] at this; linarith
        have hspec2 := hlin ((∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) / a ^ 2)
        have hsimp2 : ((∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) / a ^ 2) ^ 2 * a ^ 2 -
            2 * ((∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) / a ^ 2) * (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) =
            -((∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) ^ 2 / a ^ 2) := by
          field_simp [hapos.ne']
          ring
        rw [hsimp2] at hspec2
        have hI0 : (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) ^ 2 ≤ 0 := by
          have := mul_le_mul_of_nonneg_right
            (by linarith : (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) ^ 2 / a ^ 2 ≤ 0) (sq_nonneg a)
          rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hapos.ne'), zero_mul] at this
        have hIeq : ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ = 0 := by
          nlinarith [sq_nonneg (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ)]
        rw [hIeq, hb0, mul_zero]
      · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hspec := hquad (b / a)
        have hsimp : (b / a) ^ 2 * a ^ 2 - 2 * (b / a) * (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) + b ^ 2 =
            2 * b * (b - (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) / a) := by
          field_simp [hapos.ne']
          ring
        rw [hsimp] at hspec
        have hdiv : (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) / a ≤ b := by nlinarith
        have := (div_le_iff₀ hapos).1 hdiv
        linarith
  have h12 : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * (‖X ω‖ * ‖Y ω‖)) μ :=
    hX.add (hXY.const_mul 2)
  have hsum_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * (‖X ω‖ * ‖Y ω‖) + ‖Y ω‖ ^ 2) μ :=
    h12.add hY
  have hnorm_le : ∀ ω, ‖X ω + Y ω‖ ^ 2 ≤ ‖X ω‖ ^ 2 + 2 * (‖X ω‖ * ‖Y ω‖) + ‖Y ω‖ ^ 2 := by
    intro ω
    have htri : ‖X ω + Y ω‖ ≤ ‖X ω‖ + ‖Y ω‖ := norm_add_le _ _
    nlinarith [norm_nonneg (X ω + Y ω), norm_nonneg (X ω), norm_nonneg (Y ω)]
  have hint_add : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) μ := by
    refine Integrable.mono' hsum_int ((hX_m.add hY_m).norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hnorm_le ω
  have hle := integral_mono hint_add hsum_int hnorm_le
  have hsplit : ∫ ω, (‖X ω‖ ^ 2 + 2 * (‖X ω‖ * ‖Y ω‖) + ‖Y ω‖ ^ 2) ∂μ =
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ) + (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
    rw [integral_add h12 hY, integral_add hX (hXY.const_mul 2), integral_const_mul]
  rw [hsplit, ha2, hb2] at hle
  nlinarith

theorem rmsNorm_add_le_of_finite {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → E) :
    rmsNorm μ (fun ω ↦ X ω + Y ω) ≤ rmsNorm μ X + rmsNorm μ Y :=
  rmsNorm_add_le (Integrable.of_finite (f := X) (μ := μ)).aestronglyMeasurable
    (Integrable.of_finite (f := Y) (μ := μ)).aestronglyMeasurable
    Integrable.of_finite Integrable.of_finite

theorem rmsNorm_sub_le_of_finite {Ω E : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → E) :
    rmsNorm μ (fun ω ↦ X ω - Y ω) ≤ rmsNorm μ X + rmsNorm μ Y := by
  have h : (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (-Y ω) := by
    ext ω; exact sub_eq_add_neg _ _
  rw [h]
  calc rmsNorm μ (fun ω ↦ X ω + (-Y ω))
      ≤ rmsNorm μ X + rmsNorm μ (fun ω ↦ -Y ω) := rmsNorm_add_le_of_finite μ X (fun ω ↦ -Y ω)
    _ = rmsNorm μ X + rmsNorm μ Y := by rw [rmsNorm_neg]

theorem rmsNorm_sum_le_of_finite {Ω E ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (X : ι → Ω → E) :
    rmsNorm μ (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, rmsNorm μ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [rmsNorm_zero]
  | insert a t ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a t, X i ω) = fun ω ↦ X a ω + ∑ i ∈ t, X i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    have hadd := rmsNorm_add_le_of_finite μ (X a) (fun ω ↦ ∑ i ∈ t, X i ω)
    linarith

/-- Jensen's inequality `E‖X‖ ≤ ‖X‖_{L^2}` on a probability space. -/
theorem integral_norm_le_rmsNorm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E}
    (hX_n : Integrable (fun ω ↦ ‖X ω‖) μ) (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    ∫ ω, ‖X ω‖ ∂μ ≤ rmsNorm μ X := by
  have hnn : 0 ≤ ∫ ω, ‖X ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [rmsNorm_def, Real.le_sqrt hnn (integral_nonneg fun _ ↦ sq_nonneg _)]
  set m := ∫ ω, ‖X ω‖ ∂μ
  have hpt : ∀ ω, 2 * m * ‖X ω‖ - m ^ 2 ≤ ‖X ω‖ ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (‖X ω‖ - m)]
  have hint := integral_mono ((hX_n.const_mul (2 * m)).sub (integrable_const (m ^ 2))) hX2 hpt
  have hsub : ∫ ω, (2 * m * ‖X ω‖ - m ^ 2) ∂μ = 2 * m * m - m ^ 2 := by
    rw [integral_sub (hX_n.const_mul (2 * m)) (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  change ∫ ω, (2 * m * ‖X ω‖ - m ^ 2) ∂μ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ at hint
  rw [hsub] at hint
  linarith

/-! ### Finite product probability measures for stochastic algorithms -/

/-- The uniform probability measure on `Fin n` (for `n ≥ 1`). -/
noncomputable def unifFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ℝ≥0∞)⁻¹) • Measure.count

theorem unifFinMeasure_def (n : ℕ) :
    unifFinMeasure n = ((n : ℝ≥0∞)⁻¹) • Measure.count := by
  unfold unifFinMeasure
  rfl

theorem isProbabilityMeasure_unifFinMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (unifFinMeasure n) := by
  constructor
  rw [unifFinMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top n)

theorem integral_unifFinMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hn : 0 < n) (f : Fin n → E) :
    ∫ i, f i ∂unifFinMeasure n = ((n : ℝ)⁻¹) • ∑ i : Fin n, f i := by
  have : IsProbabilityMeasure (unifFinMeasure n) := isProbabilityMeasure_unifFinMeasure hn
  rw [integral_fintype Integrable.of_finite]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreal : (unifFinMeasure n).real {i} = (n : ℝ)⁻¹ := by
    rw [Measure.real, unifFinMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hreal]

/-- The Bernoulli(`p`) probability measure on `Bool` (for `0 ≤ p ≤ 1`). -/
noncomputable def bernMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem bernMeasure_def (p : ℝ) :
    bernMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by
  unfold bernMeasure
  rfl

theorem isProbabilityMeasure_bernMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernMeasure p) := by
  constructor
  rw [bernMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem integral_bernMeasure {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → E) :
    ∫ b, f b ∂bernMeasure p = p • f true + (1 - p) • f false := by
  have : IsProbabilityMeasure (bernMeasure p) := isProbabilityMeasure_bernMeasure hp0 hp1
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have ht : (bernMeasure p).real {true} = p := by
    rw [Measure.real, bernMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [ENNReal.toReal_ofReal hp0]
  have hf : (bernMeasure p).real {false} = 1 - p := by
    rw [Measure.real, bernMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
  rw [ht, hf]

/-- The `k`-fold product probability measure on `FinStep α k`. -/
noncomputable def finStepMeasure {α : Type u} [MeasurableSpace α] (μ : Measure α) :
    ∀ k : ℕ, Measure (FinStep α k)
  | 0 => Measure.dirac PUnit.unit
  | k + 1 => (finStepMeasure μ k).prod μ

theorem isProbabilityMeasure_finStepMeasure {α : Type u} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ k : ℕ, IsProbabilityMeasure (finStepMeasure μ k)
  | 0 => by
    change IsProbabilityMeasure (Measure.dirac PUnit.unit)
    exact ⟨by simp⟩
  | k + 1 => by
    have : IsProbabilityMeasure (finStepMeasure μ k) := isProbabilityMeasure_finStepMeasure μ k
    change IsProbabilityMeasure ((finStepMeasure μ k).prod μ)
    exact ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]⟩

theorem integral_finStepMeasure_zero {α : Type u} {E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure α)
    (f : FinStep α 0 → E) :
    ∫ x, f x ∂finStepMeasure μ 0 = f PUnit.unit := by
  change ∫ x : PUnit.{u + 1}, f x ∂Measure.dirac PUnit.unit = f PUnit.unit
  have hf : f = fun _ : PUnit.{u + 1} ↦ f PUnit.unit := funext fun ⟨⟩ ↦ rfl
  rw [hf, integral_const]
  simp

theorem integral_finStepMeasure_succ {α : Type u} {E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) (f : FinStep α (k + 1) → E) :
    ∫ x, f x ∂finStepMeasure μ (k + 1) =
      ∫ h, (∫ a, f (h, a) ∂μ) ∂finStepMeasure μ k := by
  have : IsProbabilityMeasure (finStepMeasure μ k) := isProbabilityMeasure_finStepMeasure μ k
  have : IsProbabilityMeasure ((finStepMeasure μ k).prod μ) :=
    isProbabilityMeasure_finStepMeasure μ (k + 1)
  change ∫ x : FinStep α k × α, f x ∂((finStepMeasure μ k).prod μ) =
    ∫ h, (∫ a, f (h, a) ∂μ) ∂finStepMeasure μ k
  exact integral_prod f Integrable.of_finite

/-! ### Algorithm parameter schedule (eqs. (4), (6), (7)) -/

/-- Base regularization strength `μ = ε / (4 R)` (eq. (4)). -/
noncomputable def muParam (R eps : ℝ) : ℝ := eps / (4 * R)

theorem muParam_def (R eps : ℝ) : muParam R eps = eps / (4 * R) := by
  unfold muParam
  rfl

theorem muParam_pos {R eps : ℝ} (hR : 0 < R) (heps : 0 < eps) : 0 < muParam R eps := by
  rw [muParam_def]; positivity

/-- Stage regularization strength `λ_s = μ 2^s` (eq. (4)). -/
noncomputable def stageLam (R eps : ℝ) (s : ℕ) : ℝ := muParam R eps * (2 : ℝ) ^ s

theorem stageLam_def (R eps : ℝ) (s : ℕ) :
    stageLam R eps s = muParam R eps * (2 : ℝ) ^ s := by
  unfold stageLam
  rfl

@[simp]
theorem stageLam_zero (R eps : ℝ) : stageLam R eps 0 = muParam R eps := by
  simp [stageLam_def]

theorem stageLam_succ (R eps : ℝ) (s : ℕ) :
    stageLam R eps (s + 1) = 2 * stageLam R eps s := by
  rw [stageLam_def, stageLam_def, pow_succ]
  ring

theorem stageLam_pos {R eps : ℝ} (hR : 0 < R) (heps : 0 < eps) (s : ℕ) :
    0 < stageLam R eps s := by
  rw [stageLam_def]
  exact mul_pos (muParam_pos hR heps) (by positivity)

/-- Final stage index `S = max(0, ⌈log₂(L / μ)⌉)` (eq. (4)). -/
noncomputable def totalStages (L R eps : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (L / muParam R eps))

theorem totalStages_def (L R eps : ℝ) :
    totalStages L R eps = Nat.ceil (Real.logb 2 (L / muParam R eps)) := by
  unfold totalStages
  rfl

/-- Switching stage index `K = max(0, ⌈log₂(L / (μ √n))⌉)` (eq. (4)). -/
noncomputable def switchStage (n : ℕ) (L R eps : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (L / (muParam R eps * Real.sqrt (n : ℝ))))

theorem switchStage_def (n : ℕ) (L R eps : ℝ) :
    switchStage n L R eps =
      Nat.ceil (Real.logb 2 (L / (muParam R eps * Real.sqrt (n : ℝ)))) := by
  unfold switchStage
  rfl

theorem switchStage_le_totalStages {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    switchStage n L R eps ≤ totalStages L R eps := by
  rw [switchStage_def, totalStages_def]
  apply Nat.ceil_mono
  have hmu : 0 < muParam R eps := muParam_pos hR heps
  have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hn
  have hdiv : L / (muParam R eps * Real.sqrt (n : ℝ)) ≤ L / muParam R eps := by
    rw [div_le_div_iff₀ (by positivity) hmu]
    have hmul : muParam R eps ≤ muParam R eps * Real.sqrt (n : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_left hmul hL.le
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv

theorem le_stageLam_totalStages {L R eps : ℝ} (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    L ≤ stageLam R eps (totalStages L R eps) := by
  have hmu : 0 < muParam R eps := muParam_pos hR heps
  have hceil : Real.logb 2 (L / muParam R eps) ≤ (totalStages L R eps : ℝ) := by
    rw [totalStages_def]
    exact Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ Real.logb 2 (L / muParam R eps) ≤
      (2 : ℝ) ^ (totalStages L R eps : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hrpow
  rw [stageLam_def]
  have := mul_le_mul_of_nonneg_left hrpow hmu.le
  rwa [mul_div_cancel₀ _ hmu.ne'] at this

theorem le_stageLam_switchStage {n : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) :
    L / Real.sqrt (n : ℝ) ≤ stageLam R eps (switchStage n L R eps) := by
  have hmu : 0 < muParam R eps := muParam_pos hR heps
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hceil : Real.logb 2 (L / (muParam R eps * Real.sqrt (n : ℝ))) ≤
      (switchStage n L R eps : ℝ) := by
    rw [switchStage_def]
    exact Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ Real.logb 2 (L / (muParam R eps * Real.sqrt (n : ℝ))) ≤
      (2 : ℝ) ^ (switchStage n L R eps : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hrpow
  rw [stageLam_def]
  have := mul_le_mul_of_nonneg_left hrpow hmu.le
  have hlhs : muParam R eps * (L / (muParam R eps * Real.sqrt (n : ℝ))) =
      L / Real.sqrt (n : ℝ) := by
    field_simp [hmu.ne', hsn.ne']
  rwa [hlhs] at this

/-- Step size `τ = λ / (256 (L² + λ²))` for centered stochastic proximal iteration (eq. (6)). -/
noncomputable def centeredTau (L lam : ℝ) : ℝ := lam / (256 * (L ^ 2 + lam ^ 2))

theorem centeredTau_def (L lam : ℝ) :
    centeredTau L lam = lam / (256 * (L ^ 2 + lam ^ 2)) := by
  unfold centeredTau
  rfl

theorem centeredTau_pos {L lam : ℝ} (hlam : 0 < lam) : 0 < centeredTau L lam := by
  rw [centeredTau_def]
  have hden : 0 < L ^ 2 + lam ^ 2 := by nlinarith [sq_nonneg L]
  positivity

/-- Iteration count `N = ⌈log(128) / (τ λ)⌉` for centered stochastic proximal iteration
(eq. (6)). -/
noncomputable def centeredSteps (L lam : ℝ) : ℕ :=
  Nat.ceil (Real.log 128 / (centeredTau L lam * lam))

theorem centeredSteps_def (L lam : ℝ) :
    centeredSteps L lam = Nat.ceil (Real.log 128 / (centeredTau L lam * lam)) := by
  unfold centeredSteps
  rfl

/-- Transition batch size `m_s = ⌈81 L² / λ²⌉` for updating the stored estimate (Section 3.3). -/
noncomputable def trackBatchSize (L lam : ℝ) : ℕ :=
  Nat.ceil (81 * L ^ 2 / lam ^ 2)

theorem trackBatchSize_def (L lam : ℝ) :
    trackBatchSize L lam = Nat.ceil (81 * L ^ 2 / lam ^ 2) := by
  unfold trackBatchSize
  rfl

theorem trackBatchSize_pos {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    0 < trackBatchSize L lam := by
  rw [trackBatchSize_def, Nat.ceil_pos]
  positivity

end

end Papers.arxiv_2610_05038
