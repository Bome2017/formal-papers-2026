module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.KearnsSaul
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.ConvexOrder.IntegratedSurvival
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2609_02398.Hinge
import Papers.arxiv_2609_02398.LaplaceTransport
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Laplace.Affine

/-!
# Core Definitions, Rescaling, Two-Point Family, and Projection Reductions

This module establishes the core definitions and structural reductions for `arXiv:2609.02398v1`:

1. **Two-parameter sub-exponential class (`dfn:SE`, `eqn:subexp`)**: `InSubExpClass X v α P`,
   with structural closure (congruence, pushforward, negation, scaling, monotonicity, independent
   sums `rk:sums`), automatic integrability and centering (`lem:center`), inclusion into
   `HasTwoSidedSubGammaMGF`, bidirectional bridge to `TauCeti.Probability.HasSubexponentialMGF`,
   inclusion of `HasSubgaussianMGF`, and the common Bernstein tail bound (`eqn:set-bernstein`).
2. **Sub-Gamma integrability & centering (`lem:sgcenter`)**: local exponential integrability of
   `|X|` alongside `HasTwoSidedSubGammaMGF.{integrable, integral_eq_zero}` and rescaling.
3. **Admissible constants, optimal constants, rescaling, and half-line reduction**:
   `IsAdmissibleSubGamma`, `IsAdmissibleSubExp`, `subGammaOptConst` (`eqn:defcSG`),
   `subExpOptConst` (`eqn:defc`), rescaling identities (`eqn:normalize`), extremal pairs
   (`eqn:extremal`), and reduction of Laplace convex-order domination to `t ≥ 0` (`lem:half`).
4. **Tangent functional (`eqn:Lambda`)**: `tangentFun p = p * (1 + Real.log (1 / (2 * p)))`,
   strict monotonicity on `(0, 1 / 2]`, and restatement of the Laplace tangent lower bound.
5. **Two-point laws (`eqn:Ypnu`, `eqn:SY`, `eqn:MY`)**: `twoPointLaw p ν`, Bernoulli pushforward
   identification, moments, MGF formula, Hoeffding interval support, and explicit stop-loss formula.
6. **Conditional two-point projection (`lem:Y`, `eqn:order`, `lem:sgproj`)**: projection of any
   centered probability measure onto `{x | t < x}` (`0 ≤ t`), preserving `callPriceMeasure _ t`
   and dominating MGFs pointwise, transferring both `InSubExpClass` and `HasTwoSidedSubGammaMGF`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_02398

/-! ### 1. Two-parameter sub-exponential class (`dfn:SE`, `lem:center`, `rk:sums`) -/

section SubExponentialClass

/-- Two-parameter bilateral sub-exponential class `SE(v, α)` (`dfn:SE`, `eqn:subexp`):
`0 ≤ v`, `0 < α`, `ω ↦ exp (l * X ω)` is `P`-integrable and `mgf X P l ≤ exp (v * l ^ 2 / 2)`
for every `l : ℝ` with `|l| ≤ α⁻¹`. Nonpositive `α` and negative `v` evaluate to `False`. -/
def InSubExpClass {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (v α : ℝ)
    (P : Measure Ω) : Prop :=
  0 ≤ v ∧ 0 < α ∧
    (∀ l : ℝ, |l| ≤ α⁻¹ → Integrable (fun ω ↦ Real.exp (l * X ω)) P) ∧
      ∀ l : ℝ, |l| ≤ α⁻¹ → mgf X P l ≤ Real.exp (v * l ^ 2 / 2)

/-- Unfolding characterization of `InSubExpClass`. -/
@[simp]
theorem inSubExpClass_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {v α : ℝ}
    {P : Measure Ω} :
    InSubExpClass X v α P ↔
      0 ≤ v ∧ 0 < α ∧
        (∀ l : ℝ, |l| ≤ α⁻¹ → Integrable (fun ω ↦ Real.exp (l * X ω)) P) ∧
          ∀ l : ℝ, |l| ≤ α⁻¹ → mgf X P l ≤ Real.exp (v * l ^ 2 / 2) := by
  rfl

section SubExpAPI

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {v v' α α' : ℝ} {P : Measure Ω}

theorem InSubExpClass.v_nonneg (h : InSubExpClass X v α P) : 0 ≤ v := h.1

theorem InSubExpClass.α_pos (h : InSubExpClass X v α P) : 0 < α := h.2.1

theorem InSubExpClass.integrable_exp_mul (h : InSubExpClass X v α P) {l : ℝ}
    (hl : |l| ≤ α⁻¹) : Integrable (fun ω ↦ Real.exp (l * X ω)) P :=
  h.2.2.1 l hl

theorem InSubExpClass.mgf_le (h : InSubExpClass X v α P) {l : ℝ} (hl : |l| ≤ α⁻¹) :
    mgf X P l ≤ Real.exp (v * l ^ 2 / 2) :=
  h.2.2.2 l hl

/-- Log-MGF (CGF) bound on `|l| ≤ α⁻¹` for `InSubExpClass`. -/
theorem InSubExpClass.cgf_le (h : InSubExpClass X v α P) {l : ℝ} (hl : |l| ≤ α⁻¹) :
    cgf X P l ≤ v * l ^ 2 / 2 := by
  by_cases hP : P = 0
  · simp only [hP, cgf_zero_measure, Pi.zero_apply]
    exact div_nonneg (mul_nonneg h.v_nonneg (sq_nonneg l)) (by norm_num)
  · exact (Real.log_le_log (mgf_pos' hP (h.integrable_exp_mul hl)) (h.mgf_le hl)).trans_eq
      (Real.log_exp _)

/-- Sign-flip closure of `InSubExpClass`. -/
theorem InSubExpClass.symm (h : InSubExpClass X v α P) : InSubExpClass (-X) v α P := by
  refine ⟨h.v_nonneg, h.α_pos, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · simpa only [Pi.neg_apply, mul_neg, neg_mul] using
      h.integrable_exp_mul (l := -l) (by simpa [abs_neg] using hl)
  · simpa only [mgf_neg, neg_sq] using h.mgf_le (l := -l) (by simpa [abs_neg] using hl)

/-- Equivalence of `InSubExpClass` under negation. -/
theorem inSubExpClass_neg_iff : InSubExpClass (-X) v α P ↔ InSubExpClass X v α P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.symm, fun h ↦ h.symm⟩

/-- Monotonicity of `InSubExpClass` in variance proxy `v ≤ v'` and scale `α ≤ α'`
(larger `α` shrinks the window `|l| ≤ α⁻¹`). -/
theorem InSubExpClass.mono (h : InSubExpClass X v α P) (hv : v ≤ v') (hα : α ≤ α') :
    InSubExpClass X v' α' P := by
  have hα' : 0 < α' := h.α_pos.trans_le hα
  have hwin : (α')⁻¹ ≤ α⁻¹ := inv_anti₀ h.α_pos hα
  refine ⟨h.v_nonneg.trans hv, hα', fun l hl ↦ h.integrable_exp_mul (hl.trans hwin),
    fun l hl ↦ (h.mgf_le (hl.trans hwin)).trans (Real.exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg l)) (by norm_num)

/-- Almost-everywhere congruence for `InSubExpClass`. -/
theorem InSubExpClass.congr (h : InSubExpClass X v α P) (hXY : X =ᵐ[P] Y) :
    InSubExpClass Y v α P :=
  ⟨h.v_nonneg, h.α_pos,
    fun l hl ↦ (h.integrable_exp_mul hl).congr (hXY.mono fun _ hω ↦ by dsimp; rw [hω]),
    fun l hl ↦ (mgf_congr hXY.symm).trans_le (h.mgf_le hl)⟩

/-- Almost-everywhere equivalence of `InSubExpClass`. -/
theorem inSubExpClass_congr (hXY : X =ᵐ[P] Y) :
    InSubExpClass X v α P ↔ InSubExpClass Y v α P :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr hXY.symm⟩

/-- Pullback of `InSubExpClass` along an a.e.-measurable map. -/
theorem InSubExpClass.of_map {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {T : Ω' → Ω} (hT : AEMeasurable T Q) (h : InSubExpClass X v α (Q.map T)) :
    InSubExpClass (X ∘ T) v α Q :=
  ⟨h.v_nonneg, h.α_pos,
    fun _ hl ↦ (integrable_map_measure
      (h.integrable_exp_mul hl).aestronglyMeasurable hT).mp (h.integrable_exp_mul hl),
    fun _ hl ↦ (mgf_map hT (h.integrable_exp_mul hl).aestronglyMeasurable).symm.trans_le
      (h.mgf_le hl)⟩

/-- Pushforward characterization of `InSubExpClass` under `P.map X`. -/
theorem InSubExpClass.id_map_iff (hX : AEMeasurable X P) :
    InSubExpClass id v α (P.map X) ↔ InSubExpClass X v α P :=
  ⟨fun h ↦ Function.id_comp X ▸ InSubExpClass.of_map hX h,
    fun h ↦ ⟨h.v_nonneg, h.α_pos,
      fun _ hl ↦ (integrable_map_measure (by fun_prop) hX).mpr (h.integrable_exp_mul hl),
      fun l hl ↦ mgf_id_map hX ▸ h.mgf_le hl⟩⟩

/-- Scaling by a nonzero real `b` transforms `SE(v, α)` to `SE(b ^ 2 * v, |b| * α)`. -/
theorem InSubExpClass.const_mul (h : InSubExpClass X v α P) {b : ℝ} (hb : b ≠ 0) :
    InSubExpClass (fun ω ↦ b * X ω) (b ^ 2 * v) (|b| * α) P := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hα_pos : 0 < |b| * α := mul_pos hb_pos h.α_pos
  have hwin : ∀ l : ℝ, |l| ≤ (|b| * α)⁻¹ → |b * l| ≤ α⁻¹ := fun l hl ↦ by
    rw [abs_mul]
    calc |b| * |l| ≤ |b| * (|b| * α)⁻¹ := mul_le_mul_of_nonneg_left hl hb_pos.le
      _ = α⁻¹ := by
        rw [mul_inv_rev, mul_comm α⁻¹ |b|⁻¹, ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
  refine ⟨mul_nonneg (sq_nonneg b) h.v_nonneg, hα_pos, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · simpa only [mul_assoc, mul_left_comm l b] using h.integrable_exp_mul (hwin l hl)
  · rw [mgf_const_mul]
    exact (h.mgf_le (hwin l hl)).trans_eq (by congr 1; ring)

/-- Rescaling characterization of `InSubExpClass` by a nonzero scalar `b`. -/
theorem inSubExpClass_const_mul_iff {b : ℝ} (hb : b ≠ 0) :
    InSubExpClass (fun ω ↦ b * X ω) (b ^ 2 * v) (|b| * α) P ↔ InSubExpClass X v α P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul hb⟩
  have hinv := h.const_mul (inv_ne_zero hb)
  have hfn : (fun ω ↦ b⁻¹ * (b * X ω)) = X := funext fun ω ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  have hv : (b⁻¹) ^ 2 * (b ^ 2 * v) = v := by field_simp [hb]
  have hα : |b⁻¹| * (|b| * α) = α := by
    rw [abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hb), one_mul]
  rw [hfn, hv, hα] at hinv
  exact hinv

/-- Normalization scaling `X / σ ∈ SE(1, α / σ) ↔ X ∈ SE(σ ^ 2, α)` for `σ > 0`
(`eqn:normalize`). -/
theorem inSubExpClass_div_const_iff {σ : ℝ} (hσ : 0 < σ) :
    InSubExpClass (fun ω ↦ X ω / σ) 1 (α / σ) P ↔ InSubExpClass X (σ ^ 2) α P := by
  have h := inSubExpClass_const_mul_iff (X := X) (v := σ ^ 2) (α := α) (P := P)
    (inv_ne_zero hσ.ne')
  have hfn : (fun ω ↦ σ⁻¹ * X ω) = fun ω ↦ X ω / σ := funext fun ω ↦ by rw [div_eq_inv_mul]
  have hv : (σ⁻¹) ^ 2 * σ ^ 2 = 1 := by field_simp [hσ.ne']
  have hα : |σ⁻¹| * α = α / σ := by rw [abs_of_pos (inv_pos.mpr hσ), div_eq_inv_mul]
  simpa only [hfn, hv, hα] using h

/-- Every variable in `InSubExpClass` is `AEMeasurable`. -/
theorem InSubExpClass.aemeasurable (h : InSubExpClass X v α P) : AEMeasurable X P :=
  Real.aemeasurable_of_aemeasurable_exp_mul (inv_pos.mpr h.α_pos).ne'
    (h.integrable_exp_mul (by
      rw [abs_of_pos (inv_pos.mpr h.α_pos)])).aemeasurable

/-- Every variable in `InSubExpClass` is `AEStronglyMeasurable`. -/
theorem InSubExpClass.aestronglyMeasurable (h : InSubExpClass X v α P) :
    AEStronglyMeasurable X P :=
  h.aemeasurable.aestronglyMeasurable

/-- Local exponential integrability of `|X|` at frequency `α⁻¹` for `InSubExpClass`. -/
theorem InSubExpClass.integrable_exp_abs_inv (h : InSubExpClass X v α P) :
    Integrable (fun ω ↦ Real.exp (α⁻¹ * |X ω|)) P := by
  have hpos : Integrable (fun ω ↦ Real.exp (α⁻¹ * X ω)) P :=
    h.integrable_exp_mul (by rw [abs_of_pos (inv_pos.mpr h.α_pos)])
  have hneg : Integrable (fun ω ↦ Real.exp ((-α⁻¹) * X ω)) P :=
    h.integrable_exp_mul (by rw [abs_neg, abs_of_pos (inv_pos.mpr h.α_pos)])
  have hm : AEMeasurable (fun ω ↦ Real.exp (α⁻¹ * |X ω|)) P :=
    Real.continuous_exp.measurable.comp_aemeasurable
      ((continuous_const.mul continuous_abs).measurable.comp_aemeasurable h.aemeasurable)
  refine (hpos.add hneg).mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 (X ω) with hX | hX
  · rw [abs_of_nonneg hX]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hX, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Quantitative first-moment bound (`lem:center`): for `X ∈ SE(v, α)`,
`∫ ω, |X ω| ∂P ≤ 2 * α * Real.exp (v / (2 * α ^ 2))`. -/
theorem InSubExpClass.integral_abs_le (h : InSubExpClass X v α P) :
    ∫ ω, |X ω| ∂P ≤ 2 * α * Real.exp (v / (2 * α ^ 2)) := by
  have hpos : Integrable (fun ω ↦ Real.exp (α⁻¹ * X ω)) P :=
    h.integrable_exp_mul (by rw [abs_of_pos (inv_pos.mpr h.α_pos)])
  have hneg : Integrable (fun ω ↦ Real.exp ((-α⁻¹) * X ω)) P :=
    h.integrable_exp_mul (by rw [abs_neg, abs_of_pos (inv_pos.mpr h.α_pos)])
  have hX_int : Integrable X P := by
    refine (h.integrable_exp_abs_inv.const_mul α).mono' h.aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hexp : α⁻¹ * |X ω| ≤ Real.exp (α⁻¹ * |X ω|) :=
      le_trans (by linarith) (Real.add_one_le_exp (α⁻¹ * |X ω|))
    calc |X ω| = α * (α⁻¹ * |X ω|) := by field_simp [h.α_pos.ne']
      _ ≤ α * Real.exp (α⁻¹ * |X ω|) := mul_le_mul_of_nonneg_left hexp h.α_pos.le
  have hpt : ∀ ω, |X ω| ≤ α * (Real.exp (α⁻¹ * X ω) + Real.exp ((-α⁻¹) * X ω)) := fun ω ↦ by
    have h1 : α⁻¹ * |X ω| ≤ Real.exp (α⁻¹ * |X ω|) :=
      le_trans (by linarith) (Real.add_one_le_exp (α⁻¹ * |X ω|))
    have h2 : Real.exp (α⁻¹ * |X ω|) ≤ Real.exp (α⁻¹ * X ω) + Real.exp ((-α⁻¹) * X ω) := by
      rcases le_total 0 (X ω) with hX | hX
      · rw [abs_of_nonneg hX]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hX, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    calc |X ω| = α * (α⁻¹ * |X ω|) := by field_simp [h.α_pos.ne']
      _ ≤ α * (Real.exp (α⁻¹ * X ω) + Real.exp ((-α⁻¹) * X ω)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) h.α_pos.le
  have hint := integral_mono hX_int.abs ((hpos.add hneg).const_mul α) hpt
  have hadd : ∫ a, ((fun ω ↦ Real.exp (α⁻¹ * X ω)) + fun ω ↦ Real.exp ((-α⁻¹) * X ω)) a ∂P =
      ∫ a, Real.exp (α⁻¹ * X a) ∂P + ∫ a, Real.exp ((-α⁻¹) * X a) ∂P := integral_add hpos hneg
  rw [integral_const_mul, hadd] at hint
  have hmgf1 := h.mgf_le (l := α⁻¹) (by rw [abs_of_pos (inv_pos.mpr h.α_pos)])
  have hmgf2 := h.mgf_le (l := -α⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.mpr h.α_pos)])
  have hexp_eq : Real.exp (v * (α⁻¹) ^ 2 / 2) = Real.exp (v / (2 * α ^ 2)) := by
    congr 1; field_simp [h.α_pos.ne']
  have hexp_eq2 : Real.exp (v * (-α⁻¹) ^ 2 / 2) = Real.exp (v / (2 * α ^ 2)) := by
    congr 1; field_simp [h.α_pos.ne']
  change ∫ ω, |X ω| ∂P ≤ α * (mgf X P α⁻¹ + mgf X P (-α⁻¹)) at hint
  rw [hexp_eq] at hmgf1; rw [hexp_eq2] at hmgf2
  exact hint.trans (by nlinarith [h.α_pos])

/-- Automatic integrability for `InSubExpClass` (`lem:center`). -/
theorem InSubExpClass.integrable (h : InSubExpClass X v α P) : Integrable X P := by
  refine (h.integrable_exp_abs_inv.const_mul α).mono' h.aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hexp : α⁻¹ * |X ω| ≤ Real.exp (α⁻¹ * |X ω|) :=
    le_trans (by linarith) (Real.add_one_le_exp (α⁻¹ * |X ω|))
  calc |X ω| = α * (α⁻¹ * |X ω|) := by field_simp [h.α_pos.ne']
    _ ≤ α * Real.exp (α⁻¹ * |X ω|) := mul_le_mul_of_nonneg_left hexp h.α_pos.le

/-- Zero belongs to the interior of `integrableExpSet X P` for `InSubExpClass`. -/
theorem InSubExpClass.zero_mem_interior_integrableExpSet (h : InSubExpClass X v α P) :
    (0 : ℝ) ∈ interior (integrableExpSet X P) := by
  have hαinv : 0 < α⁻¹ := inv_pos.mpr h.α_pos
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hαinv) hαinv) fun l hl ↦ ?_
  exact h.integrable_exp_mul (abs_lt.mpr hl).le

/-- Every member of `InSubExpClass` belongs to `L^p(P)` for every finite `p : ℝ≥0`. -/
theorem InSubExpClass.memLp (h : InSubExpClass X v α P) (p : ℝ≥0) : MemLp X p P :=
  memLp_of_mem_interior_integrableExpSet h.zero_mem_interior_integrableExpSet p

/-- Automatic centering (`lem:center`): on a probability space, every `X ∈ SE(v, α)` has mean zero
(`P[X] = 0`). -/
theorem InSubExpClass.integral_eq_zero [IsProbabilityMeasure P] (h : InSubExpClass X v α P) :
    P[X] = 0 := by
  have hnonpos : ∀ {Y : Ω → ℝ}, InSubExpClass Y v α P → P[Y] ≤ 0 := fun {Y} hY ↦ by
    have hαinv : 0 < α⁻¹ := inv_pos.mpr hY.α_pos
    have hbound : ∀ l ∈ Set.Ioo 0 α⁻¹, P[Y] ≤ v * l / 2 := fun l hl ↦ by
      have hl_abs : |l| ≤ α⁻¹ := by rw [abs_of_pos hl.1]; exact hl.2.le
      have hjensen : Real.exp (l * P[Y]) ≤ mgf Y P l := by
        rw [mgf, ← integral_const_mul]
        exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (by simp) (hY.integrable.const_mul l) (hY.integrable_exp_mul hl_abs)
      have hle := Real.exp_le_exp.mp (hjensen.trans (hY.mgf_le hl_abs))
      have hmul : l * P[Y] ≤ l * (v * l / 2) := by linarith
      exact le_of_mul_le_mul_left hmul hl.1
    have htend : Tendsto (fun l : ℝ ↦ v * l / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun l : ℝ ↦ v * l / 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hαinv) hbound)
  have h1 : P[X] ≤ 0 := hnonpos h
  have h2 : P[-X] ≤ 0 := hnonpos h.symm
  simp only [Pi.neg_apply, integral_neg] at h2
  linarith

/-- Sub-exponential variables are two-sided sub-gamma (`intro.tex:156`): `SE(v, α) ⊆ SG(v, α)`. -/
theorem InSubExpClass.hasTwoSidedSubGammaMGF (h : InSubExpClass X v α P) :
    HasTwoSidedSubGammaMGF X (Real.toNNReal v) (Real.toNNReal α) P := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hv : (Real.toNNReal v : ℝ) = v := Real.coe_toNNReal v h.v_nonneg
  have hα : (Real.toNNReal α : ℝ) = α := Real.coe_toNNReal α h.α_pos.le
  refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hα] at hl
    have hl' : |l| ≤ α⁻¹ := by
      have := (lt_div_iff₀' h.α_pos).mpr hl
      simpa only [one_div] using this.le
    exact h.integrable_exp_mul hl'
  · rw [hα] at hl ⊢
    rw [hv]
    have hl' : |l| ≤ α⁻¹ := by
      have := (lt_div_iff₀' h.α_pos).mpr hl
      simpa only [one_div] using this.le
    refine (h.mgf_le hl').trans (Real.exp_le_exp.mpr ?_)
    have hden1 : 0 < 1 - α * |l| := sub_pos.mpr hl
    have hden2 : 1 - α * |l| ≤ 1 := sub_le_self 1 (mul_nonneg h.α_pos.le (abs_nonneg l))
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg h.v_nonneg (sq_nonneg l)]

/-- Every sub-Gaussian random variable with parameter `v : ℝ≥0` belongs to `InSubExpClass X v α P`
for every `α > 0` (`intro.tex:36`). -/
theorem hasSubgaussianMGF_inSubExpClass {v : ℝ≥0} (h : HasSubgaussianMGF X v P) {α : ℝ}
    (hα : 0 < α) : InSubExpClass X (v : ℝ) α P :=
  ⟨v.coe_nonneg, hα, fun l _ ↦ h.integrable_exp_mul l, fun l _ ↦ h.mgf_le l⟩

/-- Bridge from `InSubExpClass` to `TauCeti.Probability.HasSubexponentialMGF`: any member of
`InSubExpClass X v α P` on a probability space satisfies `HasSubexponentialMGF X K P` with
`K = max (Real.sqrt (v / 2)) α`. -/
theorem InSubExpClass.hasSubexponentialMGF [IsProbabilityMeasure P] (h : InSubExpClass X v α P) :
    TauCeti.Probability.HasSubexponentialMGF X (max (Real.sqrt (v / 2)) α) P := by
  let K : ℝ := max (Real.sqrt (v / 2)) α
  have hK_pos : 0 < K := lt_of_lt_of_le h.α_pos (le_max_right _ _)
  have hwin : K⁻¹ ≤ α⁻¹ := inv_anti₀ h.α_pos (le_max_right _ _)
  have hmean : P[X] = 0 := h.integral_eq_zero
  refine ⟨hK_pos, h.integrable, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [hmean, sub_zero] using h.integrable_exp_mul (ht.trans hwin)
  · rw [show (fun ω ↦ X ω - P[X]) = X by funext ω; rw [hmean, sub_zero]]
    refine (h.mgf_le (ht.trans hwin)).trans (Real.exp_le_exp.mpr ?_)
    have hv : v / 2 ≤ K ^ 2 := by
      calc v / 2 = (Real.sqrt (v / 2)) ^ 2 := (Real.sq_sqrt (by linarith [h.v_nonneg])).symm
        _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
    nlinarith [sq_nonneg t]

/-- Reverse bridge from `TauCeti.Probability.HasSubexponentialMGF`: if `X` satisfies
`HasSubexponentialMGF X K P`, then `X - P[X]` belongs to `InSubExpClass _ (2 * K ^ 2) K P`. -/
theorem inSubExpClass_sub_of_hasSubexponentialMGF [IsProbabilityMeasure P] {K : ℝ}
    (h : TauCeti.Probability.HasSubexponentialMGF X K P) :
    InSubExpClass (fun ω ↦ X ω - P[X]) (2 * K ^ 2) K P := by
  refine ⟨by positivity, h.parameter_pos, h.integrable_exp_mul_centered, fun l hl ↦ ?_⟩
  refine (h.centered_mgf_le l hl).trans_eq ?_
  congr 1; ring

/-- Closure under independent sums (`rk:sums`): sum of two independent sub-exponential variables
belongs to `InSubExpClass _ (v + v') (max α α') P`. -/
theorem InSubExpClass.add_of_indepFun (hX : InSubExpClass X v α P) (hY : InSubExpClass Y v' α' P)
    (hindep : X ⟂ᵢ[P] Y) :
    InSubExpClass (fun ω ↦ X ω + Y ω) (v + v') (max α α') P := by
  have hX' := hX.mono le_rfl (le_max_left α α')
  have hY' := hY.mono le_rfl (le_max_right α α')
  refine ⟨add_nonneg hX.v_nonneg hY.v_nonneg, hX'.α_pos,
    fun l hl ↦ hindep.integrable_exp_mul_add (hX'.integrable_exp_mul hl)
      (hY'.integrable_exp_mul hl), fun l hl ↦ ?_⟩
  change mgf (X + Y) P l ≤ _
  rw [hindep.mgf_add (hX'.integrable_exp_mul hl).aestronglyMeasurable
    (hY'.integrable_exp_mul hl).aestronglyMeasurable]
  calc mgf X P l * mgf Y P l
      ≤ Real.exp (v * l ^ 2 / 2) * Real.exp (v' * l ^ 2 / 2) :=
        mul_le_mul (hX'.mgf_le hl) (hY'.mgf_le hl) mgf_nonneg (Real.exp_nonneg _)
    _ = Real.exp ((v + v') * l ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Closure under finite nonempty independent sums (`rk:sums`): if `(X i)` is mutually independent
and each `X i ∈ SE(v i, α i)` (`i ∈ s`), then `∑ i ∈ s, X i ∈ SE(∑ i ∈ s, v i, s.sup' hs α)`. -/
theorem InSubExpClass.sum_of_iIndepFun [IsProbabilityMeasure P] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {v α : ι → ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hX : ∀ i ∈ s, InSubExpClass (X i) (v i) (α i) P) :
    InSubExpClass (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) (s.sup' hs α) P := by
  set A : ℝ := s.sup' hs α
  obtain ⟨i₀, hi₀⟩ := hs
  have hA_pos : 0 < A := (hX i₀ hi₀).α_pos.trans_le (Finset.le_sup' α hi₀)
  have hX_meas : ∀ i ∈ s, AEMeasurable (X i) P := fun i hi ↦ (hX i hi).aemeasurable
  have hX_mono : ∀ i ∈ s, InSubExpClass (X i) (v i) A P :=
    fun i hi ↦ (hX i hi).mono le_rfl (Finset.le_sup' α hi)
  refine ⟨Finset.sum_nonneg fun i hi ↦ (hX i hi).v_nonneg, hA_pos,
    fun l hl ↦ h_indep.integrable_exp_mul_sum_of_aemeasurable hX_meas
      fun i hi ↦ (hX_mono i hi).integrable_exp_mul hl, fun l hl ↦ ?_⟩
  rw [h_indep.mgf_sum_of_aemeasurable hX_meas]
  calc ∏ i ∈ s, mgf (X i) P l
      ≤ ∏ i ∈ s, Real.exp (v i * l ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦ (hX_mono i hi).mgf_le hl
    _ = Real.exp ((∑ i ∈ s, v i) * l ^ 2 / 2) := by
        rw [← Real.exp_sum]; congr 1; rw [Finset.sum_mul, Finset.sum_div]

/-- Common two-regime Bernstein tail bound (`eqn:set-bernstein`, `intro.tex:149`) for `SE`:
if `X ∈ SE(σ^2, α)`, then `P(X ≥ √(2 σ^2 x) + α x) ≤ exp (-x)` for `x ≥ 0`. -/
theorem InSubExpClass.measureReal_ge_quantile_le {σ : ℝ}
    (h : InSubExpClass X (σ ^ 2) α P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | √(2 * σ ^ 2 * x) + α * x ≤ X ω} ≤ Real.exp (-x) := by
  have hsg := h.hasTwoSidedSubGammaMGF.right
  have hα_pos : 0 < Real.toNNReal α := Real.toNNReal_pos.mpr h.α_pos
  have hv : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hα : ((Real.toNNReal α : ℝ≥0) : ℝ) = α := Real.coe_toNNReal _ h.α_pos.le
  simpa only [hv, hα] using hsg.measureReal_ge_quantile_le (Or.inr hα_pos) hx

/-- Left-tail Bernstein bound (`eqn:set-bernstein`) for `SE`:
`P(-X ≥ √(2 σ^2 x) + α x) ≤ exp (-x)` for `x ≥ 0`. -/
theorem InSubExpClass.measureReal_neg_ge_quantile_le {σ : ℝ}
    (h : InSubExpClass X (σ ^ 2) α P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | √(2 * σ ^ 2 * x) + α * x ≤ -X ω} ≤ Real.exp (-x) :=
  h.symm.measureReal_ge_quantile_le hx

end SubExpAPI

end SubExponentialClass

/-! ### 2. Sub-Gamma local exponential integrability and rescaling (`lem:sgcenter`) -/

section SubGammaHelpers

/-- Local exponential integrability of `|X|` for `HasTwoSidedSubGammaMGF` (`lem:sgcenter`):
alongside `HasTwoSidedSubGammaMGF.integrable` and `HasTwoSidedSubGammaMGF.integral_eq_zero`,
there exists `l₀ > 0` with `exp (l₀ * |X|)` integrable. -/
theorem exists_pos_integrable_exp_mul_abs_of_hasTwoSidedSubGammaMGF {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {v c : ℝ≥0} {P : Measure Ω} (h : HasTwoSidedSubGammaMGF X v c P) :
    ∃ l₀ > 0, Integrable (fun ω ↦ Real.exp (l₀ * |X ω|)) P := by
  refine ⟨((c : ℝ) + 1)⁻¹, by positivity, ?_⟩
  have hlt : (c : ℝ) * |((c : ℝ) + 1)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity), mul_inv_lt_iff₀ (by positivity)]
    linarith
  have hpos := h.integrable_exp_mul hlt
  have hneg := h.integrable_exp_mul (t := -((c : ℝ) + 1)⁻¹) (by simpa [abs_neg] using hlt)
  have hm : AEMeasurable (fun ω ↦ Real.exp (((c : ℝ) + 1)⁻¹ * |X ω|)) P :=
    Real.continuous_exp.measurable.comp_aemeasurable
      ((continuous_const.mul continuous_abs).measurable.comp_aemeasurable h.right.aemeasurable)
  refine (hpos.add hneg).mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 (X ω) with hX | hX
  · rw [abs_of_nonneg hX]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hX, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Sub-Gamma normalization scaling (`eqn:normalize`): for `σ > 0` and `α > 0`,
`X / σ ∈ SG(1, α / σ) ↔ X ∈ SG(σ^2, α)`. -/
theorem hasTwoSidedSubGammaMGF_div_const_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {P : Measure Ω} :
    HasTwoSidedSubGammaMGF (fun ω ↦ X ω / σ) 1 (Real.toNNReal (α / σ)) P ↔
      HasTwoSidedSubGammaMGF X (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) P := by
  have hinv_pos : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hv_eq : ‖σ‖₊ ^ 2 * (1 : ℝ≥0) = Real.toNNReal (σ ^ 2) := by
    ext; simp [coe_nnNorm, Real.norm_of_nonneg hσ.le, Real.coe_toNNReal _ (sq_nonneg σ)]
  have hc_eq : ‖σ‖₊ * Real.toNNReal (α / σ) = Real.toNNReal α := by
    ext
    simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg hσ.le,
      Real.coe_toNNReal _ (div_pos hα hσ).le, Real.coe_toNNReal _ hα.le]
    field_simp [hσ.ne']
  have hv_inv : ‖σ⁻¹‖₊ ^ 2 * Real.toNNReal (σ ^ 2) = 1 := by
    ext; simp [coe_nnNorm, Real.norm_of_nonneg hσ.le, Real.coe_toNNReal _ (sq_nonneg σ)]
    field_simp [hσ.ne']
  have hc_inv : ‖σ⁻¹‖₊ * Real.toNNReal α = Real.toNNReal (α / σ) := by
    ext
    simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg hinv_pos.le,
      Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ (div_pos hα hσ).le]
    rw [div_eq_inv_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := h.const_mul σ
    rw [hv_eq, hc_eq] at hmul
    exact hmul.congr (.of_forall fun ω ↦ mul_div_cancel₀ (X ω) hσ.ne')
  · have hmul := h.const_mul σ⁻¹
    rw [hv_inv, hc_inv] at hmul
    exact hmul.congr (.of_forall fun ω ↦ by simp only [inv_mul_eq_div])

/-- Sign-flip invariance of the centered Laplace measure `laplaceMeasure 0 c`. -/
theorem laplaceMeasure_zero_map_neg (c : ℝ) :
    (TauCeti.Probability.laplaceMeasure 0 c).map Neg.neg =
      TauCeti.Probability.laplaceMeasure 0 c := by
  have haff := TauCeti.Probability.laplaceMeasure_map_affine 0 c 0 (c := -1) (by norm_num)
  simpa only [zero_add, neg_one_mul, mul_zero, abs_neg, abs_one, one_mul] using haff

/-- Stop-loss reflection for the centered Laplace measure `laplaceMeasure 0 c` (`c > 0`):
`callPriceMeasure (laplaceMeasure 0 c) (-t) = callPriceMeasure (laplaceMeasure 0 c) t + t`. -/
theorem callPriceMeasure_laplaceMeasure_neg_eq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) (-t) =
      callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t + t := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hc 0
  have h1 := callPriceMeasure_map_neg_eq
    (TauCeti.Probability.integrable_id_laplaceMeasure (b := c) 0)
    (TauCeti.Probability.integral_id_laplaceMeasure hc 0) t
  rwa [laplaceMeasure_zero_map_neg] at h1

/-- Scaling invariance of `IsConvexOrderLe` under nonzero scalar multiplication on `ℝ`. -/
theorem isConvexOrderLe_map_const_mul_iff {μ ν : Measure ℝ} {r : ℝ} (hr : r ≠ 0) :
    IsConvexOrderLe (μ.map (fun x ↦ r * x)) (ν.map (fun y ↦ r * y)) ↔ IsConvexOrderLe μ ν := by
  have hcont : Continuous (fun x : ℝ ↦ r * x) := continuous_const.mul continuous_id
  have hμ_map_int : ∀ {ξ : Measure ℝ}, Integrable (id : ℝ → ℝ) (ξ.map (fun x ↦ r * x)) ↔
      Integrable (id : ℝ → ℝ) ξ := fun {ξ} ↦ by
    rw [integrable_map_measure aestronglyMeasurable_id hcont.measurable.aemeasurable]
    refine ⟨fun h ↦ (h.const_mul r⁻¹).congr (.of_forall fun x ↦ ?_),
      fun h ↦ (h.const_mul r).congr (.of_forall fun x ↦ rfl)⟩
    simp only [Function.comp_apply, id_eq, inv_mul_cancel_left₀ hr]
  constructor
  · intro h
    refine isConvexOrderLe_iff.mpr ⟨hμ_map_int.mp h.integrable_left,
      hμ_map_int.mp h.integrable_right, fun f hf hfμ hfν ↦ ?_⟩
    have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    let g : ℝ → ℝ := fun y ↦ f (r⁻¹ * y)
    have hg_conv : ConvexOn ℝ Set.univ g :=
      hf.comp_linearMap (r⁻¹ • LinearMap.id (R := ℝ) (M := ℝ))
    have hgc : Continuous g := hfc.comp (continuous_const.mul continuous_id)
    have hg_comp : ∀ x : ℝ, g (r * x) = f x := fun x ↦ by
      simp only [g, inv_mul_cancel_left₀ hr]
    have hgμ : Integrable g (μ.map (fun x ↦ r * x)) :=
      (integrable_map_measure hgc.aestronglyMeasurable hcont.measurable.aemeasurable).mpr
        (hfμ.congr (.of_forall fun x ↦ (hg_comp x).symm))
    have hgν : Integrable g (ν.map (fun y ↦ r * y)) :=
      (integrable_map_measure hgc.aestronglyMeasurable hcont.measurable.aemeasurable).mpr
        (hfν.congr (.of_forall fun y ↦ (hg_comp y).symm))
    have hres := h.integral_le hg_conv hgμ hgν
    rw [integral_map hcont.measurable.aemeasurable hgc.aestronglyMeasurable,
      integral_map hcont.measurable.aemeasurable hgc.aestronglyMeasurable] at hres
    simpa only [hg_comp] using hres
  · intro h
    refine isConvexOrderLe_iff.mpr ⟨hμ_map_int.mpr h.integrable_left,
      hμ_map_int.mpr h.integrable_right, fun f hf hfμr hfνr ↦ ?_⟩
    have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
    have hfμ : Integrable (fun x ↦ f (r * x)) μ :=
      (integrable_map_measure hfc.aestronglyMeasurable hcont.measurable.aemeasurable).mp hfμr
    have hfν : Integrable (fun y ↦ f (r * y)) ν :=
      (integrable_map_measure hfc.aestronglyMeasurable hcont.measurable.aemeasurable).mp hfνr
    have hf_conv : ConvexOn ℝ Set.univ (fun x ↦ f (r * x)) :=
      hf.comp_linearMap (r • LinearMap.id (R := ℝ) (M := ℝ))
    rw [integral_map hcont.measurable.aemeasurable hfc.aestronglyMeasurable,
      integral_map hcont.measurable.aemeasurable hfc.aestronglyMeasurable]
    exact h.integral_le hf_conv hfμ hfν

/-- Normalization scaling for Laplace convex order: for `σ > 0` and `c > 0`,
`IsConvexOrderLe μ (laplaceMeasure 0 c) ↔
IsConvexOrderLe (μ.map (· / σ)) (laplaceMeasure 0 (c / σ))`. -/
theorem isConvexOrderLe_laplaceMeasure_div_const_iff {μ : Measure ℝ} {σ c : ℝ}
    (hσ : 0 < σ) :
    IsConvexOrderLe μ (TauCeti.Probability.laplaceMeasure 0 c) ↔
      IsConvexOrderLe (μ.map (fun x ↦ x / σ)) (TauCeti.Probability.laplaceMeasure 0 (c / σ)) := by
  have hmap : (TauCeti.Probability.laplaceMeasure 0 c).map (fun x ↦ σ⁻¹ * x) =
      TauCeti.Probability.laplaceMeasure 0 (c / σ) := by
    rw [laplaceMeasure_map_const_mul (inv_ne_zero hσ.ne'),
      abs_of_pos (inv_pos.mpr hσ), inv_mul_eq_div]
  have hμ : μ.map (fun x ↦ σ⁻¹ * x) = μ.map (fun x ↦ x / σ) := by
    congr 1; funext x; exact inv_mul_eq_div σ x
  rw [← hmap, ← hμ]
  exact (isConvexOrderLe_map_const_mul_iff (inv_ne_zero hσ.ne')).symm

end SubGammaHelpers

/-! ### 3. Comparison constants, rescaling, extremal pairs, and half-line reduction -/

section ComparisonConstants

/-- Admissibility of scale `c > 0` for `SG(σ^2, α)` (`σ > 0`, `α > 0`):
`X ≤cx c L` holds for every member `X ∈ SG(σ^2, α)` (characterized via pushforward laws on `ℝ`).
Evaluates to `False` when `σ ≤ 0`, `α ≤ 0`, or `c ≤ 0`. -/
def IsAdmissibleSubGamma (σ α c : ℝ) : Prop :=
  0 < σ ∧ 0 < α ∧ 0 < c ∧
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      HasTwoSidedSubGammaMGF id (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) μ →
        IsConvexOrderLe μ (TauCeti.Probability.laplaceMeasure 0 c)

/-- Admissibility of scale `c > 0` for `SE(σ^2, α)` (`σ > 0`, `α > 0`):
`X ≤cx c L` holds for every member `X ∈ SE(σ^2, α)` (characterized via pushforward laws on `ℝ`).
Evaluates to `False` when `σ ≤ 0`, `α ≤ 0`, or `c ≤ 0`. -/
def IsAdmissibleSubExp (σ α c : ℝ) : Prop :=
  0 < σ ∧ 0 < α ∧ 0 < c ∧
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      InSubExpClass id (σ ^ 2) α μ →
        IsConvexOrderLe μ (TauCeti.Probability.laplaceMeasure 0 c)

/-- Optimal convex-order Laplace comparison constant `c^{SG}(σ, α)` (`eqn:defcSG`). -/
noncomputable def subGammaOptConst (σ α : ℝ) : ℝ :=
  sInf {c : ℝ | IsAdmissibleSubGamma σ α c}

/-- Optimal convex-order Laplace comparison constant `c^{SE}(σ, α)` (`eqn:defc`). -/
noncomputable def subExpOptConst (σ α : ℝ) : ℝ :=
  sInf {c : ℝ | IsAdmissibleSubExp σ α c}

theorem subGammaOptConst_def (σ α : ℝ) :
    subGammaOptConst σ α = sInf {c : ℝ | IsAdmissibleSubGamma σ α c} := by rfl

theorem subExpOptConst_def (σ α : ℝ) :
    subExpOptConst σ α = sInf {c : ℝ | IsAdmissibleSubExp σ α c} := by rfl

/-- Universe-polymorphic forward implication: `IsAdmissibleSubGamma σ α c` dominates `P.map X`
by `laplaceMeasure 0 c` (and equivalently by `(laplaceMeasure 0 1).map (c * ·)`) for any
probability space `(Ω, P)` and any `X ∈ SG(σ^2, α)`. -/
theorem IsAdmissibleSubGamma.isConvexOrderLe {σ α c : ℝ} (hc : IsAdmissibleSubGamma σ α c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasTwoSidedSubGammaMGF X (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) P) :
    IsConvexOrderLe (P.map X) (TauCeti.Probability.laplaceMeasure 0 c) := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.right.aemeasurable).mpr ‹_›
  exact hc.2.2.2 (P.map X) ((HasTwoSidedSubGammaMGF.id_map_iff hX.right.aemeasurable).mpr hX)

/-- Variant of `IsAdmissibleSubGamma.isConvexOrderLe` with target written explicitly as the scaled
benchmark `(laplaceMeasure 0 1).map (fun x ↦ c * x)`. -/
theorem IsAdmissibleSubGamma.isConvexOrderLe_map {σ α c : ℝ} (hc : IsAdmissibleSubGamma σ α c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasTwoSidedSubGammaMGF X (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) P) :
    IsConvexOrderLe (P.map X) ((TauCeti.Probability.laplaceMeasure 0 1).map (fun x ↦ c * x)) := by
  rw [laplaceMeasure_map_const_mul hc.2.2.1.ne', abs_of_pos hc.2.2.1, mul_one]
  exact hc.isConvexOrderLe hX

/-- Universe-polymorphic forward implication for `IsAdmissibleSubExp`. -/
theorem IsAdmissibleSubExp.isConvexOrderLe {σ α c : ℝ} (hc : IsAdmissibleSubExp σ α c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : InSubExpClass X (σ ^ 2) α P) :
    IsConvexOrderLe (P.map X) (TauCeti.Probability.laplaceMeasure 0 c) := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  exact hc.2.2.2 (P.map X) ((InSubExpClass.id_map_iff hX.aemeasurable).mpr hX)

/-- Variant of `IsAdmissibleSubExp.isConvexOrderLe` with target
`(laplaceMeasure 0 1).map (c * ·)`. -/
theorem IsAdmissibleSubExp.isConvexOrderLe_map {σ α c : ℝ} (hc : IsAdmissibleSubExp σ α c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : InSubExpClass X (σ ^ 2) α P) :
    IsConvexOrderLe (P.map X) ((TauCeti.Probability.laplaceMeasure 0 1).map (fun x ↦ c * x)) := by
  rw [laplaceMeasure_map_const_mul hc.2.2.1.ne', abs_of_pos hc.2.2.1, mul_one]
  exact hc.isConvexOrderLe hX

/-- Every sub-Gamma admissible constant is sub-exponential admissible (`SE ⊆ SG`). -/
theorem IsAdmissibleSubGamma.isAdmissibleSubExp {σ α c : ℝ}
    (hc : IsAdmissibleSubGamma σ α c) : IsAdmissibleSubExp σ α c :=
  ⟨hc.1, hc.2.1, hc.2.2.1, fun μ _ hμ ↦ hc.2.2.2 μ hμ.hasTwoSidedSubGammaMGF⟩

/-- Rescaling of sub-Gamma admissibility (`eqn:normalize`): for `σ > 0`, `α > 0`,
`IsAdmissibleSubGamma σ α c ↔ IsAdmissibleSubGamma 1 (α / σ) (c / σ)`. -/
theorem isAdmissibleSubGamma_iff_div {σ α c : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsAdmissibleSubGamma σ α c ↔ IsAdmissibleSubGamma 1 (α / σ) (c / σ) := by
  have h1 : (Real.toNNReal ((1 : ℝ) ^ 2)) = 1 := by ext; simp
  constructor
  · rintro ⟨_, _, hc, hdom⟩
    have hcs : 0 < c / σ := div_pos hc hσ
    refine ⟨zero_lt_one, div_pos hα hσ, hcs, fun ν hν_prob hν_sg ↦ ?_⟩
    have hmul_meas : Measurable (fun x : ℝ ↦ σ * x) := measurable_const.mul measurable_id
    have hdiv_meas : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
    let μ := ν.map (fun x ↦ σ * x)
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hmul_meas.aemeasurable).mpr hν_prob
    have hμ_sg : HasTwoSidedSubGammaMGF id (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) μ := by
      dsimp only [μ]
      rw [HasTwoSidedSubGammaMGF.id_map_iff (X := fun x ↦ σ * x) (μ := ν) hmul_meas.aemeasurable]
      have hmul : (fun x : ℝ ↦ (σ * x) / σ) = id := funext fun x ↦ by
        rw [mul_div_cancel_left₀ x hσ.ne', id_eq]
      rw [← hasTwoSidedSubGammaMGF_div_const_iff hσ hα]
      simpa only [hmul, h1] using hν_sg
    have hcx := hdom μ hμ_sg
    rw [isConvexOrderLe_laplaceMeasure_div_const_iff hσ] at hcx
    have hcomp : μ.map (fun x ↦ x / σ) = ν := by
      dsimp only [μ]
      rw [Measure.map_map hdiv_meas hmul_meas]
      have hcomp_id : (fun x : ℝ ↦ x / σ) ∘ (fun x ↦ σ * x) = id :=
        funext fun x ↦ mul_div_cancel_left₀ x hσ.ne'
      rw [hcomp_id, Measure.map_id]
    rwa [hcomp] at hcx
  · rintro ⟨_, _, hcs, hdom⟩
    have hc : 0 < c := by nlinarith [div_mul_cancel₀ c hσ.ne']
    refine ⟨hσ, hα, hc, fun μ hμ_prob hμ_sg ↦ ?_⟩
    rw [isConvexOrderLe_laplaceMeasure_div_const_iff hσ]
    have hdiv_meas : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
    let ν := μ.map (fun x ↦ x / σ)
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hdiv_meas.aemeasurable).mpr hμ_prob
    have hν_sg : HasTwoSidedSubGammaMGF id (Real.toNNReal ((1 : ℝ) ^ 2))
        (Real.toNNReal (α / σ)) ν := by
      dsimp only [ν]
      rw [HasTwoSidedSubGammaMGF.id_map_iff (X := fun x ↦ x / σ) (μ := μ)
          hdiv_meas.aemeasurable, h1, hasTwoSidedSubGammaMGF_div_const_iff hσ hα]
      exact hμ_sg
    exact hdom ν hν_sg

/-- Rescaling of sub-exponential admissibility (`eqn:normalize`): for `σ > 0`, `α > 0`,
`IsAdmissibleSubExp σ α c ↔ IsAdmissibleSubExp 1 (α / σ) (c / σ)`. -/
theorem isAdmissibleSubExp_iff_div {σ α c : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsAdmissibleSubExp σ α c ↔ IsAdmissibleSubExp 1 (α / σ) (c / σ) := by
  constructor
  · rintro ⟨_, _, hc, hdom⟩
    have hcs : 0 < c / σ := div_pos hc hσ
    refine ⟨zero_lt_one, div_pos hα hσ, hcs, fun ν hν_prob hν_se ↦ ?_⟩
    have hmul_meas : Measurable (fun x : ℝ ↦ σ * x) := measurable_const.mul measurable_id
    have hdiv_meas : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
    let μ := ν.map (fun x ↦ σ * x)
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hmul_meas.aemeasurable).mpr hν_prob
    have hμ_se : InSubExpClass id (σ ^ 2) α μ := by
      dsimp only [μ]
      rw [InSubExpClass.id_map_iff (X := fun x ↦ σ * x) (P := ν) hmul_meas.aemeasurable,
        ← inSubExpClass_div_const_iff hσ]
      have hmul_id : (fun ω : ℝ ↦ (σ * ω) / σ) = id :=
        funext fun ω ↦ mul_div_cancel_left₀ ω hσ.ne'
      rw [hmul_id]
      rwa [one_pow] at hν_se
    have hcx := hdom μ hμ_se
    rw [isConvexOrderLe_laplaceMeasure_div_const_iff hσ] at hcx
    have hcomp : μ.map (fun x ↦ x / σ) = ν := by
      dsimp only [μ]
      rw [Measure.map_map hdiv_meas hmul_meas]
      have hcomp_id : (fun x : ℝ ↦ x / σ) ∘ (fun x ↦ σ * x) = id :=
        funext fun x ↦ mul_div_cancel_left₀ x hσ.ne'
      rw [hcomp_id, Measure.map_id]
    rwa [hcomp] at hcx
  · rintro ⟨_, _, hcs, hdom⟩
    have hc : 0 < c := by nlinarith [div_mul_cancel₀ c hσ.ne']
    refine ⟨hσ, hα, hc, fun μ hμ_prob hμ_se ↦ ?_⟩
    rw [isConvexOrderLe_laplaceMeasure_div_const_iff hσ]
    have hdiv_meas : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
    let ν := μ.map (fun x ↦ x / σ)
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hdiv_meas.aemeasurable).mpr hμ_prob
    have hν_se : InSubExpClass id (1 ^ 2) (α / σ) ν := by
      dsimp only [ν]
      rw [one_pow, InSubExpClass.id_map_iff (X := fun x ↦ x / σ) (P := μ) hdiv_meas.aemeasurable,
        inSubExpClass_div_const_iff hσ]
      exact hμ_se
    exact hdom ν hν_se

/-- Rescaling identity for `subGammaOptConst` (`eqn:normalize`): for `σ > 0` and `α > 0`,
`subGammaOptConst σ α = σ * subGammaOptConst 1 (α / σ)`. -/
theorem subGammaOptConst_eq {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    subGammaOptConst σ α = σ * subGammaOptConst 1 (α / σ) := by
  rw [subGammaOptConst_def, subGammaOptConst_def, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg hσ.le]
  congr 1
  ext c
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · intro hc
    exact ⟨c / σ, (isAdmissibleSubGamma_iff_div hσ hα).mp hc, mul_div_cancel₀ c hσ.ne'⟩
  · rintro ⟨c', hc', rfl⟩
    refine (isAdmissibleSubGamma_iff_div hσ hα).mpr ?_
    simpa only [mul_div_cancel_left₀ c' hσ.ne'] using hc'

/-- Rescaling identity for `subExpOptConst` (`eqn:normalize`): for `σ > 0` and `α > 0`,
`subExpOptConst σ α = σ * subExpOptConst 1 (α / σ)`. -/
theorem subExpOptConst_eq {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    subExpOptConst σ α = σ * subExpOptConst 1 (α / σ) := by
  rw [subExpOptConst_def, subExpOptConst_def, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg hσ.le]
  congr 1
  ext c
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · intro hc
    exact ⟨c / σ, (isAdmissibleSubExp_iff_div hσ hα).mp hc, mul_div_cancel₀ c hσ.ne'⟩
  · rintro ⟨c', hc', rfl⟩
    refine (isAdmissibleSubExp_iff_div hσ hα).mpr ?_
    simpa only [mul_div_cancel_left₀ c' hσ.ne'] using hc'

/-- A convex non-affine test function `f : ℝ → ℝ` integrable against `c L` (`eqn:extremal`). -/
def IsExtremalTest (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ (¬ ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b) ∧
    Integrable f (TauCeti.Probability.laplaceMeasure 0 c)

/-- An extremal pair `(X, f)` for `c L` inside `SG(σ^2, α)` (`eqn:extremal`). -/
def IsExtremalPairSubGamma {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σ α : ℝ)
    (P : Measure Ω) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  0 < σ ∧ 0 < α ∧ 0 < c ∧
    HasTwoSidedSubGammaMGF X (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) P ∧
    IsExtremalTest f c ∧ Integrable (fun ω ↦ f (X ω)) P ∧
    ∫ ω, f (X ω) ∂P = ∫ y, f y ∂TauCeti.Probability.laplaceMeasure 0 c

/-- An extremal pair `(X, f)` for `c L` inside `SE(σ^2, α)` (`eqn:extremal`). -/
def IsExtremalPairSubExp {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σ α : ℝ)
    (P : Measure Ω) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  0 < σ ∧ 0 < α ∧ 0 < c ∧
    InSubExpClass X (σ ^ 2) α P ∧
    IsExtremalTest f c ∧ Integrable (fun ω ↦ f (X ω)) P ∧
    ∫ ω, f (X ω) ∂P = ∫ y, f y ∂TauCeti.Probability.laplaceMeasure 0 c

/-- Half-line stop-loss transfer (`lem:half`, core lemma): if `μ` and `μ.map Neg.neg` are
centered probability measures whose stop-loss transforms at `s ≥ 0` are bounded by
`callPriceMeasure (laplaceMeasure 0 c) s`, then `callPriceMeasure μ t ≤
callPriceMeasure (laplaceMeasure 0 c) t` for all `t : ℝ`. -/
theorem callPriceMeasure_le_laplaceMeasure_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) (hμ_int : Integrable id μ) (hμ_mean : ∫ x, x ∂μ = 0)
    (hnonneg : ∀ s : ℝ, 0 ≤ s →
      callPriceMeasure μ s ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) s)
    (hneg : ∀ s : ℝ, 0 ≤ s →
      callPriceMeasure (μ.map Neg.neg) s ≤
        callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) s)
    (t : ℝ) :
    callPriceMeasure μ t ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t := by
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg t ht
  · have ht_pos : 0 ≤ -t := (neg_pos.mpr ht).le
    have hflip_μ : callPriceMeasure μ t + t = callPriceMeasure (μ.map Neg.neg) (-t) :=
      (callPriceMeasure_map_neg_eq hμ_int hμ_mean t).symm
    have hflip_L : callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t + t =
        callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) (-t) :=
      (callPriceMeasure_laplaceMeasure_neg_eq hc t).symm
    linarith [hneg (-t) ht_pos]

/-- Half-line reduction (`lem:half`) for `SE(σ^2, α)`: admissibility of `c > 0` reduces to
stop-loss comparison on `t ≥ 0`. -/
theorem isAdmissibleSubExp_iff_forall_callPriceMeasure {σ α c : ℝ} (hσ : 0 < σ)
    (hα : 0 < α) (hc : 0 < c) :
    IsAdmissibleSubExp σ α c ↔
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], InSubExpClass id (σ ^ 2) α μ →
        ∀ t : ℝ, 0 ≤ t →
          callPriceMeasure μ t ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t := by
  have hL_prob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hc 0
  have hL_int : Integrable id (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.integrable_id_laplaceMeasure (b := c) 0
  have hL_mean : ∫ y, y ∂TauCeti.Probability.laplaceMeasure 0 c = 0 :=
    TauCeti.Probability.integral_id_laplaceMeasure hc 0
  constructor
  · intro hadm μ _ hμ t _
    exact (isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le.mp (hadm.2.2.2 μ hμ)).2.2.2 t
  · intro hnonneg
    refine ⟨hσ, hα, hc, fun μ _ hμ ↦ ?_⟩
    rw [isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le]
    have hμ_int : Integrable id μ := hμ.integrable
    have hμ_mean : ∫ x, x ∂μ = 0 := by simpa using hμ.integral_eq_zero
    refine ⟨hμ_int, hL_int, hμ_mean.trans hL_mean.symm, fun t ↦ ?_⟩
    have hμ_neg_prob : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    have hμ_neg_se : InSubExpClass id (σ ^ 2) α (μ.map Neg.neg) :=
      (InSubExpClass.id_map_iff measurable_neg.aemeasurable).mpr hμ.symm
    exact callPriceMeasure_le_laplaceMeasure_of_nonneg hc hμ_int hμ_mean (hnonneg μ hμ)
      (hnonneg (μ.map Neg.neg) hμ_neg_se) t

/-- Half-line reduction (`lem:half`) for `SG(σ^2, α)`: admissibility of `c > 0` reduces to
stop-loss comparison on `t ≥ 0`. -/
theorem isAdmissibleSubGamma_iff_forall_callPriceMeasure {σ α c : ℝ} (hσ : 0 < σ)
    (hα : 0 < α) (hc : 0 < c) :
    IsAdmissibleSubGamma σ α c ↔
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        HasTwoSidedSubGammaMGF id (Real.toNNReal (σ ^ 2)) (Real.toNNReal α) μ →
        ∀ t : ℝ, 0 ≤ t →
          callPriceMeasure μ t ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t := by
  have hL_prob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hc 0
  have hL_int : Integrable id (TauCeti.Probability.laplaceMeasure 0 c) :=
    TauCeti.Probability.integrable_id_laplaceMeasure (b := c) 0
  have hL_mean : ∫ y, y ∂TauCeti.Probability.laplaceMeasure 0 c = 0 :=
    TauCeti.Probability.integral_id_laplaceMeasure hc 0
  constructor
  · intro hadm μ _ hμ t _
    exact (isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le.mp (hadm.2.2.2 μ hμ)).2.2.2 t
  · intro hnonneg
    refine ⟨hσ, hα, hc, fun μ _ hμ ↦ ?_⟩
    rw [isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le]
    have hμ_int : Integrable id μ := hμ.integrable
    have hμ_mean : ∫ x, x ∂μ = 0 := by simpa using hμ.integral_eq_zero
    refine ⟨hμ_int, hL_int, hμ_mean.trans hL_mean.symm, fun t ↦ ?_⟩
    have hμ_neg_prob : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    have hμ_neg_sg : HasTwoSidedSubGammaMGF id (Real.toNNReal (σ ^ 2)) (Real.toNNReal α)
        (μ.map Neg.neg) :=
      (HasTwoSidedSubGammaMGF.id_map_iff measurable_neg.aemeasurable).mpr hμ.symm
    exact callPriceMeasure_le_laplaceMeasure_of_nonneg hc hμ_int hμ_mean (hnonneg μ hμ)
      (hnonneg (μ.map Neg.neg) hμ_neg_sg) t

end ComparisonConstants

/-! ### 4. Tangent functional `Λ(p)` (`eqn:Lambda`) -/

section TangentFunctional

/-- The Laplace stop-loss tangent functional `Λ(p) = p * (1 + log (1 / (2 * p)))` (`eqn:Lambda`). -/
noncomputable def tangentFun (p : ℝ) : ℝ :=
  p * (1 + Real.log (1 / (2 * p)))

theorem tangentFun_def : tangentFun = fun p ↦ p * (1 + Real.log (1 / (2 * p))) := by rfl

theorem tangentFun_apply (p : ℝ) : tangentFun p = p * (1 + Real.log (1 / (2 * p))) := by rfl

theorem tangentFun_half : tangentFun (1 / 2) = 1 / 2 := by
  simp [tangentFun_apply]

theorem one_add_log_one_div_two_mul_eq {p : ℝ} (hp : 0 < p) :
    1 + Real.log (1 / (2 * p)) = Real.log (1 / p) + (1 - Real.log 2) := by
  have h2p : 1 / (2 * p) = (1 / 2 : ℝ) * (1 / p) := by ring
  rw [h2p, Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv]
  ring

theorem one_add_log_one_div_two_mul_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 < 1 + Real.log (1 / (2 * p)) := by
  have h1 : 1 ≤ 1 / (2 * p) := (one_le_div (by positivity)).mpr (by linarith)
  linarith [Real.log_nonneg h1]

theorem tangentFun_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) : 0 < tangentFun p :=
  mul_pos hp0 (one_add_log_one_div_two_mul_pos hp0 hp1)

/-- Strict monotonicity of `tangentFun` on `(0, 1 / 2]`. -/
theorem strictMonoOn_tangentFun : StrictMonoOn tangentFun (Set.Ioc 0 (1 / 2)) := by
  have hderiv : ∀ p ∈ Set.Ioi (0 : ℝ),
      HasDerivAt tangentFun (Real.log (1 / (2 * p))) p := fun p (hp : 0 < p) ↦ by
    have hsub : (fun x : ℝ ↦ 1 + Real.log (1 / (2 * x))) =ᶠ[𝓝 p]
        fun x ↦ (1 - Real.log 2) + (-Real.log x) := by
      filter_upwards [eventually_gt_nhds hp] with x hx
      have h2x : 1 / (2 * x) = (2⁻¹ : ℝ) * x⁻¹ := by ring
      rw [h2x, Real.log_mul (by norm_num) (inv_ne_zero hx.ne'), Real.log_inv, Real.log_inv]
      ring
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - Real.log 2) + (-Real.log x)) (-p⁻¹) p :=
      (Real.hasDerivAt_log hp.ne').neg.const_add (1 - Real.log 2)
    have hlog : HasDerivAt (fun x : ℝ ↦ 1 + Real.log (1 / (2 * x))) (-(1 / p)) p :=
      (hd.congr_of_eventuallyEq hsub).congr_deriv (by rw [one_div])
    have hprod := ((hasDerivAt_id p).mul hlog).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hd_eq : (1 : ℝ) * (1 + Real.log (1 / (2 * p))) + p * -(1 / p) =
        Real.log (1 / (2 * p)) := by
      field_simp [hp.ne']; ring
    rw [tangentFun_def]
    exact hprod.congr_deriv hd_eq
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun p ↦ Real.log (1 / (2 * p)))
    (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_
  · intro p hp
    exact (hderiv p hp.1).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioc, Set.mem_Ioo] at hp
    exact (hderiv p hp.1).hasDerivWithinAt
  · intro p hp
    rw [interior_Ioc, Set.mem_Ioo] at hp
    exact Real.log_pos ((one_lt_div (by linarith [hp.1] : 0 < 2 * p)).mpr (by linarith [hp.2]))

theorem tangentFun_le_half {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    tangentFun p ≤ 1 / 2 := by
  simpa only [tangentFun_half] using
    strictMonoOn_tangentFun.monotoneOn hp (Set.right_mem_Ioc.mpr (by norm_num)) hp.2

/-- Tangent lower bound (`eqn:lb`) expressed via `tangentFun`: for `b > 0`, `p ∈ (0, 1 / 2]`,
and all `t : ℝ`, `b * tangentFun p - p * t ≤ callPriceMeasure (laplaceMeasure 0 b) t`. -/
theorem callPriceMeasure_laplaceMeasure_ge_tangentFun {b p : ℝ} (hb : 0 < b)
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (t : ℝ) :
    b * tangentFun p - p * t ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t :=
  callPriceMeasure_laplaceMeasure_ge_tangent hb hp t

end TangentFunctional

/-! ### 5. Two-point family `Y_{p, ν}` (`eqn:Ypnu`, `eqn:SY`, `eqn:MY`) -/

section TwoPointLaw

/-- Centered two-point law `Y_{p, ν} ~ p δ_{(1 - p) ν} + (1 - p) δ_{-p ν}` (`eqn:Ypnu`). -/
noncomputable def twoPointLaw (p ν : ℝ) : Measure ℝ :=
  bernoulliMeasure ((1 - p) * ν) (-p * ν) (Set.projIcc 0 1 zero_le_one p)

theorem twoPointLaw_def (p ν : ℝ) :
    twoPointLaw p ν =
      bernoulliMeasure ((1 - p) * ν) (-p * ν) (Set.projIcc 0 1 zero_le_one p) := by rfl

instance isProbabilityMeasure_twoPointLaw (p ν : ℝ) : IsProbabilityMeasure (twoPointLaw p ν) :=
  inferInstanceAs (IsProbabilityMeasure
    (bernoulliMeasure ((1 - p) * ν) (-p * ν) (Set.projIcc 0 1 zero_le_one p)))

/-- Pushforward representation of `twoPointLaw p ν` from `bernoulliMeasure 1 0 ⟨p, hp⟩`. -/
theorem twoPointLaw_eq_map_bernoulliMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ν : ℝ) :
    twoPointLaw p ν =
      (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩).map (fun x ↦ ν * (x - p)) := by
  rw [twoPointLaw_def, Set.projIcc_of_mem zero_le_one hp,
    map_bernoulliMeasure (1 : ℝ) 0 (fun x ↦ ν * (x - p)) ⟨p, hp⟩]
  congr 1 <;> ring

/-- Sign-flip symmetry of the two-point family: `-Y_{p, ν}` has law `twoPointLaw (1 - p) ν`. -/
theorem twoPointLaw_map_neg (p ν : ℝ) :
    (twoPointLaw p ν).map Neg.neg = twoPointLaw (1 - p) ν := by
  have hq1 : unitInterval.symm (Set.projIcc 0 1 zero_le_one p) =
      Set.projIcc 0 1 zero_le_one (1 - p) := unitInterval.symm_projIcc p
  have hq2 : unitInterval.symm (Set.projIcc 0 1 zero_le_one (1 - p)) =
      Set.projIcc 0 1 zero_le_one p := by
    rw [← hq1, unitInterval.symm_symm]
  rw [twoPointLaw_def, twoPointLaw_def, map_bernoulliMeasure _ _ Neg.neg _,
    bernoulliMeasure_def, bernoulliMeasure_def, add_comm, hq1, hq2]
  congr 2 <;> ring_nf

/-- Every function `f : ℝ → E` is integrable under `twoPointLaw p ν`. -/
theorem integrable_twoPointLaw {E : Type*} [NormedAddCommGroup E] (p ν : ℝ) (f : ℝ → E) :
    Integrable f (twoPointLaw p ν) :=
  integrable_bernoulliMeasure _ _ _ f

/-- Expectation against `twoPointLaw p ν` for `p ∈ [0, 1]`. -/
theorem integral_twoPointLaw {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ν : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂twoPointLaw p ν = p * f ((1 - p) * ν) + (1 - p) * f (-p * ν) := by
  rw [twoPointLaw_def, Set.projIcc_of_mem zero_le_one hp, integral_bernoulliMeasure]
  simp only [smul_eq_mul]

/-- Every `twoPointLaw p ν` (`p ∈ [0, 1]`) has mean zero. -/
theorem integral_id_twoPointLaw {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ν : ℝ) :
    ∫ x, x ∂twoPointLaw p ν = 0 := by
  rw [integral_twoPointLaw hp ν (fun x ↦ x)]; ring

/-- Second moment of `twoPointLaw p ν` for `p ∈ [0, 1]`:
`∫ x, x^2 ∂twoPointLaw p ν = p * (1 - p) * ν^2`. -/
theorem integral_sq_twoPointLaw {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ν : ℝ) :
    ∫ x, x ^ 2 ∂twoPointLaw p ν = p * (1 - p) * ν ^ 2 := by
  rw [integral_twoPointLaw hp ν (fun x ↦ x ^ 2)]; ring

/-- Almost-everywhere support interval `[-p ν, (1 - p) ν]` for `twoPointLaw p ν`
(`p ∈ [0, 1]`, `0 ≤ ν`). -/
theorem twoPointLaw_ae_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᵐ x ∂twoPointLaw p ν, x ∈ Set.Icc (-p * ν) ((1 - p) * ν) := by
  have hs : MeasurableSet (Set.Icc (-p * ν) ((1 - p) * ν)) := measurableSet_Icc
  rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hmem1 : (1 - p) * ν ∈ Set.Icc (-p * ν) ((1 - p) * ν) :=
    ⟨by nlinarith [hν], le_rfl⟩
  have hmem2 : -p * ν ∈ Set.Icc (-p * ν) ((1 - p) * ν) :=
    ⟨le_rfl, by nlinarith [hν]⟩
  change (twoPointLaw p ν).real (Set.Icc (-p * ν) ((1 - p) * ν))ᶜ = 0
  rw [twoPointLaw_def, Set.projIcc_of_mem zero_le_one hp,
    probReal_compl_eq_one_sub hs,
    bernoulliMeasure_real_apply_of_mem_of_mem ⟨p, hp⟩ hs hmem1 hmem2, sub_self]

/-- Exact moment generating function of `twoPointLaw p ν` (`eqn:MY`). -/
theorem mgf_id_twoPointLaw {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ν l : ℝ) :
    mgf id (twoPointLaw p ν) l =
      p * Real.exp (l * (1 - p) * ν) + (1 - p) * Real.exp (-l * p * ν) := by
  rw [mgf]
  simp only [id_eq]
  rw [integral_twoPointLaw hp ν (fun x ↦ Real.exp (l * x))]
  congr 2 <;> congr 1 <;> ring

/-- Identification with `ProbabilityTheory.bernoulliCenteredCgf`:
`mgf id (twoPointLaw p ν) l = Real.exp (bernoulliCenteredCgf p (l * ν))`. -/
theorem mgf_id_twoPointLaw_eq_bernoulliCenteredCgf {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ν l : ℝ) :
    mgf id (twoPointLaw p ν) l = Real.exp (bernoulliCenteredCgf p (l * ν)) := by
  have hm : AEMeasurable (fun x : ℝ ↦ ν * (x - p)) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).measurable.aemeasurable
  rw [twoPointLaw_eq_map_bernoulliMeasure hp ν, mgf_id_map hm,
    ← mgf_sub_bernoulliMeasure ⟨p, hp⟩ (l * ν), mgf, mgf]
  congr 1; ext x; ring_nf

/-- Explicit stop-loss transform of `twoPointLaw p ν` (`eqn:SY`): for `p ∈ [0, 1]`, `0 ≤ ν`, and
all `t : ℝ`, `callPriceMeasure (twoPointLaw p ν) t = max (max 0 (-t)) (p * ((1 - p) * ν - t))`. -/
theorem callPriceMeasure_twoPointLaw_eq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {ν : ℝ}
    (hν : 0 ≤ ν) (t : ℝ) :
    callPriceMeasure (twoPointLaw p ν) t = max (max 0 (-t)) (p * ((1 - p) * ν - t)) := by
  rw [callPriceMeasure_apply, integral_twoPointLaw hp ν (callPayoff t)]
  simp only [callPayoff_apply]
  have hord : -p * ν ≤ (1 - p) * ν := by nlinarith [hν]
  rcases le_total t (-p * ν) with ht1 | ht1
  · have ht2 : t ≤ (1 - p) * ν := ht1.trans hord
    rw [max_eq_left (sub_nonneg.mpr ht2), max_eq_left (sub_nonneg.mpr ht1)]
    have hval : p * ((1 - p) * ν - t) + (1 - p) * (-p * ν - t) = -t := by ring
    have hnn : 0 ≤ -t := by nlinarith [hp.1, hν]
    have hge : p * ((1 - p) * ν - t) ≤ -t := by nlinarith [hp.2, ht1]
    rw [hval, max_eq_left (by rw [max_eq_right hnn]; exact hge), max_eq_right hnn]
  · rcases le_total t ((1 - p) * ν) with ht2 | ht2
    · rw [max_eq_left (sub_nonneg.mpr ht2), max_eq_right (sub_nonpos.mpr ht1), mul_zero, add_zero]
      have hnn : 0 ≤ p * ((1 - p) * ν - t) := mul_nonneg hp.1 (sub_nonneg.mpr ht2)
      have hge : -t ≤ p * ((1 - p) * ν - t) := by nlinarith [hp.2, ht1]
      rw [max_eq_right (max_le hnn hge)]
    · rw [max_eq_right (sub_nonpos.mpr ht2), max_eq_right (sub_nonpos.mpr ht1),
        mul_zero, mul_zero, add_zero]
      have ht_nn : 0 ≤ t := by nlinarith [hp.2, hν, ht2]
      have hlin_np : p * ((1 - p) * ν - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.1 (sub_nonpos.mpr ht2)
      have hm : max 0 (-t) = 0 := max_eq_left (neg_nonpos.mpr ht_nn)
      rw [hm, max_eq_left hlin_np]

end TwoPointLaw

/-! ### 6. Conditional two-point projection (`lem:Y`, `eqn:order`, `lem:sgproj`) -/

section ConditionalProjection

/-- A centered integrable probability measure on `ℝ` cannot assign mass `1` to `(t, ∞)`
for `t ≥ 0`. -/
theorem measureReal_Ioi_lt_one_of_integral_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) (hμ_mean : ∫ x, x ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Set.Ioi t) < 1 := by
  have hle1 : μ.real (Set.Ioi t) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine lt_of_le_of_ne hle1 fun heq ↦ ?_
  have hcompl_zero : μ (Set.Ioi t)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top μ _),
      probReal_compl_eq_one_sub measurableSet_Ioi, heq, sub_self]
  have hae : ∀ᵐ x ∂μ, 0 < x - t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcompl_zero] with x hx
    exact sub_pos.mpr (by simpa using hx)
  have hpos_int : 0 < ∫ x, (x - t) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ h ↦ h.le)
      (hμ_int.sub (integrable_const t))).mpr ?_
    have hsub : μ (Set.Ioi t) ≤ μ (Function.support (fun x ↦ x - t)) :=
      measure_mono fun x (hx : t < x) ↦ by simp [sub_ne_zero.mpr hx.ne']
    have h1 : μ (Set.Ioi t) = 1 := by
      rw [← ofReal_measureReal, heq, ENNReal.ofReal_one]
    exact lt_of_lt_of_le (by rw [h1]; exact zero_lt_one) hsub
  rw [integral_sub (show Integrable (fun x : ℝ ↦ x) μ from hμ_int) (integrable_const t),
    integral_const, probReal_univ, one_smul, hμ_mean, zero_sub] at hpos_int
  linarith

/-- If `μ.real (Set.Ioi t) = 0`, then `callPriceMeasure μ t = 0`. -/
theorem callPriceMeasure_eq_zero_of_measureReal_Ioi_eq_zero {μ : Measure ℝ}
    [IsFiniteMeasure μ] {t : ℝ} (hp : μ.real (Set.Ioi t) = 0) : callPriceMeasure μ t = 0 := by
  have hnull : μ (Set.Ioi t) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hp
  have hae : ∀ᵐ x ∂μ, callPayoff t x = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    simp only [callPayoff_apply, Set.mem_Ioi, not_lt] at hx ⊢
    exact max_eq_right (sub_nonpos.mpr hx)
  rw [callPriceMeasure_apply, integral_eq_zero_of_ae hae]

/-- Core conditional two-point projection (`lem:Y`, `eqn:order`, `lem:sgproj`) on `ℝ`:
for a centered integrable probability measure `μ`, `0 ≤ t`, and `0 < μ.real (Set.Ioi t)`,
conditioning on `{x | t < x}` and `{x | x ≤ t}` produces `p = μ.real (Set.Ioi t) ∈ (0, 1)`
and `ν > 0` with `(1 - p) * ν > t`, `-p * ν < 0`, `callPriceMeasure (twoPointLaw p ν) t =
callPriceMeasure μ t`, and `mgf id (twoPointLaw p ν) l ≤ mgf id μ l` at every `l : ℝ` where
`x ↦ exp (l * x)` is `μ`-integrable. -/
theorem exists_twoPointLaw_projection_of_measure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) (hμ_mean : ∫ x, x ∂μ = 0) {t : ℝ} (ht : 0 ≤ t)
    (hp_pos : 0 < μ.real (Set.Ioi t)) :
    ∃ ν > 0,
      let p := μ.real (Set.Ioi t)
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
      -p * ν < 0 ∧ t < (1 - p) * ν ∧
      callPriceMeasure (twoPointLaw p ν) t = callPriceMeasure μ t ∧
      ∀ l : ℝ, Integrable (fun x ↦ Real.exp (l * x)) μ →
        mgf id (twoPointLaw p ν) l ≤ mgf id μ l := by
  let p : ℝ := μ.real (Set.Ioi t)
  have hp_lt : p < 1 := measureReal_Ioi_lt_one_of_integral_eq_zero hμ_int hμ_mean ht
  have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_pos, hp_lt⟩
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp_Ioo
  have hs_ne : μ (Set.Ioi t) ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ _)).mp hp_pos.ne'
  have hsc_pos : 0 < μ.real (Set.Ioi t)ᶜ := by
    rw [probReal_compl_eq_one_sub measurableSet_Ioi]; exact sub_pos.mpr hp_lt
  have hsc_ne : μ (Set.Ioi t)ᶜ ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top μ _)).mp hsc_pos.ne'
  let μ_pos : Measure ℝ := μ[|Set.Ioi t]
  let μ_neg : Measure ℝ := μ[|(Set.Ioi t)ᶜ]
  have hμ_pos_prob : IsProbabilityMeasure μ_pos := cond_isProbabilityMeasure hs_ne
  have hμ_neg_prob : IsProbabilityMeasure μ_neg := cond_isProbabilityMeasure hsc_ne
  have hint_cond : ∀ (s : Set ℝ) {f : ℝ → ℝ}, μ s ≠ 0 → Integrable f μ →
      Integrable f (μ[|s]) := fun s f hs0 hf ↦
    hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hs0)
  have hμ_pos_int : Integrable id μ_pos := hint_cond _ hs_ne hμ_int
  have hμ_neg_int : Integrable id μ_neg := hint_cond _ hsc_ne hμ_int
  let m_pos : ℝ := ∫ x, x ∂μ_pos
  let m_neg : ℝ := ∫ x, x ∂μ_neg
  have hm_eq : ∀ (s : Set ℝ) {f : ℝ → ℝ},
      μ.real s * ∫ x, f x ∂(μ[|s]) = ∫ x in s, f x ∂μ := fun s f ↦ by
    have hsm := MeasureTheory.Measure.toNNReal_smul_integral_cond_eq_setIntegral μ s f
      (measure_ne_top μ s)
    rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at hsm
    exact hsm
  have hmean_split : p * m_pos + (1 - p) * m_neg = 0 := by
    have h1 : p * m_pos = ∫ x in Set.Ioi t, x ∂μ := hm_eq (Set.Ioi t)
    have h2 : (1 - p) * m_neg = ∫ x in (Set.Ioi t)ᶜ, x ∂μ := by
      rw [← probReal_compl_eq_one_sub measurableSet_Ioi]
      exact hm_eq (Set.Ioi t)ᶜ
    have hsplit := integral_add_compl (measurableSet_Ioi (a := t)) hμ_int
    simp only [id_eq] at hsplit
    rw [h1, h2, hsplit]
    exact hμ_mean
  have hm_pos_gt : t < m_pos := by
    have hae : ∀ᵐ x ∂μ_pos, 0 < x - t :=
      (ae_cond_mem measurableSet_Ioi).mono fun x (hx : t < x) ↦ sub_pos.mpr hx
    have hpos_int : 0 < ∫ x, (x - t) ∂μ_pos := by
      refine (integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ h ↦ h.le)
        (hμ_pos_int.sub (integrable_const t))).mpr ?_
      have hsub : μ_pos (Set.Ioi t) ≤ μ_pos (Function.support (fun x ↦ x - t)) :=
        measure_mono fun x (hx : t < x) ↦ by simp [sub_ne_zero.mpr hx.ne']
      have h1 : μ_pos (Set.Ioi t) = 1 := cond_apply_self hs_ne (measure_ne_top μ _)
      exact lt_of_lt_of_le (by rw [h1]; exact zero_lt_one) hsub
    rw [integral_sub (show Integrable (fun x : ℝ ↦ x) μ_pos from hμ_pos_int) (integrable_const t),
      integral_const, probReal_univ, one_smul] at hpos_int
    linarith
  let ν : ℝ := m_pos / (1 - p)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt
  have hν_pos : 0 < ν := div_pos (ht.trans_lt hm_pos_gt) h1p_pos
  have h_upper : (1 - p) * ν = m_pos := mul_div_cancel₀ m_pos h1p_pos.ne'
  have h_lower : -p * ν = m_neg := by
    have h1 : (1 - p) * (-p * ν) = (1 - p) * m_neg := by
      calc (1 - p) * (-p * ν) = -(p * ((1 - p) * ν)) := by ring
        _ = -(p * m_pos) := by rw [h_upper]
        _ = (1 - p) * m_neg := by linarith [hmean_split]
    exact mul_left_cancel₀ h1p_pos.ne' h1
  have hcall_eq : callPriceMeasure (twoPointLaw p ν) t = callPriceMeasure μ t := by
    have hcall_Y : callPriceMeasure (twoPointLaw p ν) t = p * ((1 - p) * ν - t) := by
      rw [callPriceMeasure_twoPointLaw_eq hp_Icc hν_pos.le t]
      have hnn : 0 ≤ p * ((1 - p) * ν - t) :=
        mul_nonneg hp_pos.le (by linarith [h_upper, hm_pos_gt])
      have hge : -t ≤ p * ((1 - p) * ν - t) := by nlinarith [hp_lt, hν_pos, h_upper, hm_pos_gt]
      rw [max_eq_right (max_le hnn hge)]
    have hcall_μ : callPriceMeasure μ t = p * (m_pos - t) := by
      rw [callPriceMeasure_apply, ← integral_add_compl (measurableSet_Ioi (a := t))
        (integrable_callPayoff_of_integrable_id hμ_int t)]
      have hc0 : ∫ x in (Set.Ioi t)ᶜ, callPayoff t x ∂μ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
        simp [callPayoff_apply, max_eq_right (sub_nonpos.mpr hx)]
      have hc1 : ∫ x in Set.Ioi t, callPayoff t x ∂μ = ∫ x in Set.Ioi t, (x - t) ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : t < x) ↦ ?_
        simp [callPayoff_apply, max_eq_left (sub_nonneg.mpr hx.le)]
      have hc2 : ∫ x in Set.Ioi t, (x - t) ∂μ = p * (m_pos - t) := by
        rw [← hm_eq (Set.Ioi t) (f := fun x ↦ x - t),
          integral_sub (show Integrable (fun x : ℝ ↦ x) μ_pos from hμ_pos_int)
            (integrable_const t), integral_const, probReal_univ, one_smul]
      rw [hc1, hc2, hc0, add_zero]
    rw [hcall_Y, h_upper, hcall_μ]
  refine ⟨ν, hν_pos, hp_Ioo, mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp_pos) hν_pos,
    by rw [h_upper]; exact hm_pos_gt, hcall_eq, fun l hl_int ↦ ?_⟩
  have hexp_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (l * x)) :=
    convexOn_exp.comp_linearMap (l • LinearMap.id (R := ℝ) (M := ℝ))
  have hj1 : Real.exp (l * m_pos) ≤ ∫ x, Real.exp (l * x) ∂μ_pos :=
    hexp_conv.map_integral_le
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      isClosed_univ (by simp) hμ_pos_int (hint_cond _ hs_ne hl_int)
  have hj2 : Real.exp (l * m_neg) ≤ ∫ x, Real.exp (l * x) ∂μ_neg :=
    hexp_conv.map_integral_le
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      isClosed_univ (by simp) hμ_neg_int (hint_cond _ hsc_ne hl_int)
  rw [mgf_id_twoPointLaw hp_Icc ν l]
  have hleft : p * Real.exp (l * (1 - p) * ν) + (1 - p) * Real.exp (-l * p * ν) =
      p * Real.exp (l * m_pos) + (1 - p) * Real.exp (l * m_neg) := by
    rw [show l * (1 - p) * ν = l * m_pos by rw [mul_assoc, h_upper],
      show -l * p * ν = l * m_neg by rw [← h_lower]; ring]
  have h_neg_eq : (1 - p) * ∫ x, Real.exp (l * x) ∂μ_neg =
      ∫ x in (Set.Ioi t)ᶜ, Real.exp (l * x) ∂μ := by
    rw [← probReal_compl_eq_one_sub measurableSet_Ioi]
    exact hm_eq (Set.Ioi t)ᶜ (f := fun x ↦ Real.exp (l * x))
  rw [hleft, mgf]
  simp only [id_eq]
  rw [← integral_add_compl measurableSet_Ioi hl_int,
    ← hm_eq (Set.Ioi t) (f := fun x ↦ Real.exp (l * x)), ← h_neg_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left hj1 hp_pos.le)
    (mul_le_mul_of_nonneg_left hj2 h1p_pos.le)

/-- Conditional two-point projection (`lem:Y`) for `InSubExpClass` on any probability space. -/
theorem exists_twoPointLaw_projection_of_inSubExpClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v α t : ℝ}
    (hX : InSubExpClass X v α P) (ht : 0 ≤ t) (hp_pos : 0 < P.real {ω | t < X ω}) :
    ∃ ν > 0,
      let p := P.real {ω | t < X ω}
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
      -p * ν < 0 ∧ t < (1 - p) * ν ∧
      InSubExpClass id v α (twoPointLaw p ν) ∧
      callPriceMeasure (twoPointLaw p ν) t = callPriceMeasure (P.map X) t := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hμ_se : InSubExpClass id v α (P.map X) :=
    (InSubExpClass.id_map_iff hX.aemeasurable).mpr hX
  have hμ_int : Integrable id (P.map X) := hμ_se.integrable
  have hμ_mean : ∫ x, x ∂(P.map X) = 0 := by simpa using hμ_se.integral_eq_zero
  have hp_eq : (P.map X).real (Set.Ioi t) = P.real {ω | t < X ω} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi,
      measureReal_def]
    rfl
  obtain ⟨ν, hν_pos, hp_Ioo, hlo, hhi, hcall, hmgf⟩ :=
    exists_twoPointLaw_projection_of_measure hμ_int hμ_mean ht (hp_eq ▸ hp_pos)
  refine ⟨ν, hν_pos, hp_eq ▸ hp_Ioo, hp_eq ▸ hlo, hp_eq ▸ hhi, ?_, hp_eq ▸ hcall⟩
  refine ⟨hX.v_nonneg, hX.α_pos, fun l _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
  rw [← hp_eq]
  exact (hmgf l (hμ_se.integrable_exp_mul hl)).trans (hμ_se.mgf_le hl)

/-- Conditional two-point projection (`lem:sgproj`) for `HasTwoSidedSubGammaMGF` on any
probability space. -/
theorem exists_twoPointLaw_projection_of_hasTwoSidedSubGammaMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v c : ℝ≥0} {t : ℝ}
    (hX : HasTwoSidedSubGammaMGF X v c P) (ht : 0 ≤ t) (hp_pos : 0 < P.real {ω | t < X ω}) :
    ∃ ν > 0,
      let p := P.real {ω | t < X ω}
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
      -p * ν < 0 ∧ t < (1 - p) * ν ∧
      HasTwoSidedSubGammaMGF id v c (twoPointLaw p ν) ∧
      callPriceMeasure (twoPointLaw p ν) t = callPriceMeasure (P.map X) t := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.right.aemeasurable).mpr ‹_›
  have hμ_sg : HasTwoSidedSubGammaMGF id v c (P.map X) :=
    (HasTwoSidedSubGammaMGF.id_map_iff hX.right.aemeasurable).mpr hX
  have hμ_int : Integrable id (P.map X) := hμ_sg.integrable
  have hμ_mean : ∫ x, x ∂(P.map X) = 0 := by simpa using hμ_sg.integral_eq_zero
  have hp_eq : (P.map X).real (Set.Ioi t) = P.real {ω | t < X ω} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX.right.aemeasurable measurableSet_Ioi,
      measureReal_def]
    rfl
  obtain ⟨ν, hν_pos, hp_Ioo, hlo, hhi, hcall, hmgf⟩ :=
    exists_twoPointLaw_projection_of_measure hμ_int hμ_mean ht (hp_eq ▸ hp_pos)
  refine ⟨ν, hν_pos, hp_eq ▸ hp_Ioo, hp_eq ▸ hlo, hp_eq ▸ hhi, ?_, hp_eq ▸ hcall⟩
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun l _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
  rw [← hp_eq]
  exact (hmgf l (hμ_sg.integrable_exp_mul hl)).trans (hμ_sg.mgf_le hl)

end ConditionalProjection

end Papers.arxiv_2609_02398
