module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, Stephen J. Wright,
   "Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions",
   arXiv:2602.10470, https://arxiv.org/abs/2602.10470v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10470.Defs
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize
public import PaperLib.Optimization.MonotoneEquation.ErrorBound

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.Ekeland
import PaperLib.Optimization.VariationalAnalysis.ConvexErrorBound
import TauCeti.Analysis.Convex.Differentiability

/-!
# Variational Analysis and Convex Error-Bound Tools

First-principles Lean 4 proofs (under standard Lean axioms) of the cited convex-analytic,
variational, and proximal-gradient results used in Sections 2–4 of `arXiv:2602.10470`:

- `[DruL16a]` Theorem 3.5 (`eq:rtosubgrad`): `fbResNorm_le_norm_of_mem_opAdd`,
  `fbResNorm_le_infDist_opAdd`, `subdifferential_coe_eq_singleton`,
  `subdifferential_erealCompositeObj_eq`, `fbResNorm_le_norm_of_mem_subdifferential_composite`,
  `psi_ne_top_of_mem_solSet`, `compositeObj_sub_nonneg_of_mem_solSet`,
  `compositeObj_eq_of_mem_solSet`.
- `[TseY09a]` Lemma 3 (`eq:RL`): `min_mul_fbResNorm_le_norm_gradMapping` and
  `norm_gradMapping_le_max_mul_fbResNorm`.
- `[BecT09a]` Lemma 2.3 (`eq:pgbound`), `eq:pg`, `eq:easy`, and `[LeeW19a]` (34):
  `compositeObj_proxGradStep_le_self`,
  `compositeObj_proxGradStep_sub_le_norm_gradMapping_mul_infDist`,
  `sub_le_norm_grad_mul_infDist`, `infDist_proxGradStep_le`.
- `eq:subdiff` and `[MorO15a]` Theorem 3.4 (`eq:sharp`) proved from Ekeland's variational
  principle and Moreau–Rockafellar subdifferential calculus:
  `compositeObj_sub_le_of_mem_subdifferential`, `compositeObj_growth_of_holderErrorBound`.
- `[XiaLWZ16a]` Lemma 3.5 and subproblem quadratic-model descent (`eq:stop`):
  `inner_fderiv_nonneg_of_isMonotone`, `inner_fderiv_nonneg_of_isMaximalMonotone`,
  `inner_add_psi_sub_le_of_subprobQuad`.

## Source correspondence

- `degeneratePN_new.tex` (`arXiv:2602.10470`, `CC BY 4.0`):
  Section 1 (`L215`), Section 3 (`eq:rtosubgrad`, `eq:pg`, `L1153–1158`, `eq:pgbound`,
  `eq:RL`, `eq:subdiff`, `eq:sharp`, `L1449–1450`), Section 4 (`eq:easy`, `L1598`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

section CompositeOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma subdifferential_innerₗ_add_coe [CompleteSpace H] {φ : H → EReal} {u : H → ℝ}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hu_conv : ConvexOn ℝ univ u) (hu_cont : Continuous u) (x : H) :
    TauCeti.subdifferential (innerₗ H) (φ + fun z ↦ (u z : EReal)) x =
      TauCeti.subdifferential (innerₗ H) φ x +
        TauCeti.subdifferential (innerₗ H) (fun z ↦ (u z : EReal)) x := by
  have hu_epi : Convex ℝ {q : H × ℝ | (u q.1 : EReal) ≤ q.2} := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hu_conv
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  have hqual : ∃ z₀ : H, φ z₀ ≠ ⊤ ∧ (u z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (u w : EReal) ≤ M :=
    ⟨z₀, hz₀, EReal.coe_ne_top _, u z₀ + 1,
      ((hu_cont.tendsto z₀).eventually (gt_mem_nhds (lt_add_one (u z₀)))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  exact TauCeti.subdifferential_innerₗ_add_eq hφ_conv hu_epi hφ.ne_bot
    (fun _ ↦ EReal.coe_ne_bot _) hqual x

/-- Residual bound by any element of `(g + B)(x)` (`[DruL16a]` Theorem 3.5 core). -/
theorem fbResNorm_le_norm_of_mem_opAdd [CompleteSpace H] {g : H → H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {x w : H}
    (hw : w ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun g) B x) :
    fbResNorm g B x ≤ ‖w‖ := by
  rw [MonotoneOperator.mem_opAdd_iff] at hw
  obtain ⟨a, ha, u, huB, haw⟩ := hw
  rw [MonotoneOperator.mem_ofFun_iff] at ha; subst ha
  have hres : x = MonotoneOperator.resolvent B 1 (x + u) :=
    (hB.eq_resolvent_iff_mem zero_lt_one).mpr (by simpa using huB)
  have hlip := (lipschitzWith_one_resolvent hB).dist_le_mul (x + u) (x - g x)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hres] at hlip
  rw [fbResNorm_def, fbStep_def]
  exact hlip.trans_eq (by rw [show (x + u) - (x - g x) = w by rw [← haw]; abel])

/-- Residual bound by the distance from `0` to `(ofFun g + B)(x)` (`eq:rtosubgrad`). -/
theorem fbResNorm_le_infDist_opAdd [CompleteSpace H] {g : H → H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {x : H}
    (hne : (MonotoneOperator.opAdd (MonotoneOperator.ofFun g) B x).Nonempty) :
    fbResNorm g B x ≤
      Metric.infDist (0 : H) (MonotoneOperator.opAdd (MonotoneOperator.ofFun g) B x) :=
  (Metric.le_infDist hne).2 fun w hw ↦ (fbResNorm_le_norm_of_mem_opAdd hB hw).trans_eq
    (dist_zero_left w).symm

/-- Subdifferential of a differentiable convex function `f : H → ℝ` is `{g x}`. -/
theorem subdifferential_coe_eq_singleton {f : H → ℝ} {g : H → H} {x : H}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ (g x)) x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x = {g x} := by
  ext y; rw [Set.mem_singleton_iff]
  have hfd : HasFDerivAt (fun x' ↦ ((f x' : ℝ) : EReal).toReal) (innerSL ℝ (g x)) x := by
    simpa only [EReal.toReal_coe] using hf_deriv
  constructor
  · intro hy
    refine (innerSL_inj (𝕜 := ℝ) (E := H)).mp (ContinuousLinearMap.ext fun v ↦ ?_)
    have h1 := TauCeti.fderiv_apply_eq_of_mem_subdifferential (innerₗ H) hy
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hfd.differentiableAt v
    rw [hfd.fderiv] at h1
    simpa only [innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm] using h1.symm
  · rintro rfl
    have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
      simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hf_conv
    refine TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ H) hepi
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hfd fun v ↦ ?_
    simp only [innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- Moreau–Rockafellar subdifferential sum rule: `∂(erealCompositeObj f ψ)(x) = (ofFun g + ∂ψ)(x)`.
-/
theorem subdifferential_erealCompositeObj_eq [CompleteSpace H] {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) (x : H) :
    TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f ψ) x =
      MonotoneOperator.opAdd (MonotoneOperator.ofFun g)
        (TauCeti.subdifferential (innerₗ H) ψ) x := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun z ↦ (hf_deriv z).continuousAt
  have hcomp_eq : TauCeti.erealCompositeObj f ψ = ψ + fun z ↦ (f z : EReal) := by
    funext z; simp [TauCeti.erealCompositeObj_def, add_comm]
  rw [hcomp_eq, subdifferential_innerₗ_add_coe hψ hconv hf_conv hf_cont x,
    subdifferential_coe_eq_singleton hf_conv (hf_deriv x)]
  ext w
  simp only [Set.mem_add, Set.mem_singleton_iff, MonotoneOperator.mem_opAdd_iff,
    MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨g x, rfl, u, hu, by rw [← huv, hv, add_comm]⟩,
    fun ⟨_, rfl, u, hu, hgu⟩ ↦ ⟨u, hu, g x, rfl, by rw [← hgu, add_comm]⟩⟩

/-- Forward-backward residual bound by any composite subgradient (`eq:rtosubgrad`,
`[DruL16a]` Theorem 3.5). -/
theorem fbResNorm_le_norm_of_mem_subdifferential_composite [CompleteSpace H] {f : H → ℝ}
    {g : H → H} {ψ : H → EReal} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    {x w : H} (hw : w ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f ψ) x) :
    fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) x ≤ ‖w‖ := by
  rw [subdifferential_erealCompositeObj_eq hψ hconv hf_conv hf_deriv x] at hw
  exact fbResNorm_le_norm_of_mem_opAdd (MonotoneOperator.isMaximalMonotone_subdifferential hψ
    hconv hlsc) hw

/-- Every stationary point `xBar ∈ solSet g (∂ψ)` satisfies `ψ xBar ≠ ⊤`. -/
theorem psi_ne_top_of_mem_solSet [CompleteSpace H] {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    {xBar : H} (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ)) :
    ψ xBar ≠ ⊤ := by
  have hmin := (mem_solSet_subdifferential_iff_forall_erealCompositeObj_le hψ hconv hlsc hf_conv
    hf_deriv xBar).mp hxBar
  obtain ⟨z₀, hz₀⟩ := hψ.exists_ne_top
  intro htop
  have hle := hmin z₀
  rw [TauCeti.erealCompositeObj_eq_top_iff.mpr htop, top_le_iff,
    TauCeti.erealCompositeObj_eq_top_iff] at hle
  exact hz₀ hle

/-- Every `xBar ∈ solSet g (∂ψ)` globally minimizes `compositeObj f ψ` on `dom ψ`. -/
theorem compositeObj_sub_nonneg_of_mem_solSet [CompleteSpace H] {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    {xBar : H} (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    {z : H} (hz : ψ z ≠ ⊤) :
    0 ≤ TauCeti.compositeObj f ψ z - TauCeti.compositeObj f ψ xBar := by
  have hxBar_top := psi_ne_top_of_mem_solSet hψ hconv hlsc hf_conv hf_deriv hxBar
  have hmin := (mem_solSet_subdifferential_iff_forall_erealCompositeObj_le hψ hconv hlsc hf_conv
    hf_deriv xBar).mp hxBar z
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xBar) hxBar_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z) hz,
    EReal.coe_le_coe_iff] at hmin
  linarith

/-- Any two points in `solSet g (∂ψ)` attain the same optimal value `compositeObj f ψ`. -/
theorem compositeObj_eq_of_mem_solSet [CompleteSpace H] {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    {x₁ x₂ : H} (hx₁ : x₁ ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    (hx₂ : x₂ ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ)) :
    TauCeti.compositeObj f ψ x₁ = TauCeti.compositeObj f ψ x₂ :=
  le_antisymm
    (sub_nonneg.mp (compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_deriv hx₁
      (psi_ne_top_of_mem_solSet hψ hconv hlsc hf_conv hf_deriv hx₂)))
    (sub_nonneg.mp (compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_deriv hx₂
      (psi_ne_top_of_mem_solSet hψ hconv hlsc hf_conv hf_deriv hx₁)))

end CompositeOptimality

section StepSizeComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toNNReal_inv_pos {L : ℝ} (hL : 0 < L) : (0 : ℝ≥0) < Real.toNNReal L⁻¹ := by
  change (0 : ℝ) < (Real.toNNReal L⁻¹ : ℝ)
  rw [Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le]
  exact inv_pos.mpr hL

private lemma fbResNorm_eq_proximalOp_one {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (g : H → H) (x : H) :
    fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) x =
      ‖x - VariationalAnalysis.proximalOp ψ 1 (x - ((1 : ℝ≥0) : ℝ) • g x)‖ := by
  simpa only [fbResNorm_def, NNReal.coe_one, one_smul] using
    congrArg norm (fbStep_subdifferential_eq_proximalOp hψ hconv hlsc g x)

private lemma norm_gradMapping_eq_proximalOp {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (g : H → H) {L : ℝ} (hL : 0 < L) (x : H) :
    ‖TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) x‖ =
      L * ‖x - VariationalAnalysis.proximalOp ψ (Real.toNNReal L⁻¹)
        (x - (Real.toNNReal L⁻¹ : ℝ) • g x)‖ := by
  have hcoe : (Real.toNNReal L⁻¹ : ℝ) = L⁻¹ := Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le
  rw [gradMapping_subdifferential_eq hψ hconv hlsc g hL x, hcoe, norm_smul,
    Real.norm_of_nonneg hL.le]

/-- Lower bound relating `fbResNorm` and `gradMapping` (`[TseY09a]` Lemma 3, `eq:RL`). -/
theorem min_mul_fbResNorm_le_norm_gradMapping {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (g : H → H) {L : ℝ} (hL : 0 < L) (x : H) :
    min 1 L * fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) x ≤
      ‖TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) x‖ := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ_coe : (τ : ℝ) = L⁻¹ := Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le
  have hinv_eq : (τ : ℝ)⁻¹ = L := by rw [hτ_coe, inv_inv]
  have hfb := fbResNorm_eq_proximalOp_one hψ hconv hlsc g x
  have hgm := norm_gradMapping_eq_proximalOp hψ hconv hlsc g hL x
  rcases le_total L 1 with hL1 | h1L
  · have h1τ : (1 : ℝ≥0) ≤ τ := by
      change (1 : ℝ) ≤ (τ : ℝ); rw [hτ_coe]; exact (one_le_inv₀ hL).mpr hL1
    have hstep := VariationalAnalysis.norm_sub_proximalOp_sub_smul_le hψ hconv hlsc zero_lt_one h1τ
      x (g x)
    rw [min_eq_right hL1, hfb, hgm]
    exact mul_le_mul_of_nonneg_left hstep hL.le
  · have hτ1 : τ ≤ 1 := by
      change (τ : ℝ) ≤ (1 : ℝ); rw [hτ_coe]; exact inv_le_one_of_one_le₀ h1L
    have hdiv := VariationalAnalysis.norm_sub_proximalOp_sub_smul_div_le hψ hconv hlsc
      (toNNReal_inv_pos hL) hτ1 x (g x)
    rw [div_eq_inv_mul, div_eq_inv_mul, hinv_eq, ← hgm, ← hfb, NNReal.coe_one, inv_one,
      one_mul] at hdiv
    simpa [min_eq_left h1L] using hdiv

/-- Upper bound relating `gradMapping` and `fbResNorm` (`[TseY09a]` Lemma 3, `eq:RL`). -/
theorem norm_gradMapping_le_max_mul_fbResNorm {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (g : H → H) {L : ℝ} (hL : 0 < L) (x : H) :
    ‖TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) x‖ ≤
      max 1 L * fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) x := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ_coe : (τ : ℝ) = L⁻¹ := Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le
  have hinv_eq : (τ : ℝ)⁻¹ = L := by rw [hτ_coe, inv_inv]
  have hfb := fbResNorm_eq_proximalOp_one hψ hconv hlsc g x
  have hgm := norm_gradMapping_eq_proximalOp hψ hconv hlsc g hL x
  rcases le_total L 1 with hL1 | h1L
  · have h1τ : (1 : ℝ≥0) ≤ τ := by
      change (1 : ℝ) ≤ (τ : ℝ); rw [hτ_coe]; exact (one_le_inv₀ hL).mpr hL1
    have hdiv := VariationalAnalysis.norm_sub_proximalOp_sub_smul_div_le hψ hconv hlsc zero_lt_one
      h1τ x (g x)
    rw [div_eq_inv_mul, div_eq_inv_mul, hinv_eq, ← hgm, ← hfb, NNReal.coe_one, inv_one,
      one_mul] at hdiv
    simpa [max_eq_left hL1] using hdiv
  · have hτ1 : τ ≤ 1 := by
      change (τ : ℝ) ≤ (1 : ℝ); rw [hτ_coe]; exact inv_le_one_of_one_le₀ h1L
    have hstep := VariationalAnalysis.norm_sub_proximalOp_sub_smul_le hψ hconv hlsc
      (toNNReal_inv_pos hL) hτ1 x (g x)
    rw [max_eq_right h1L, hfb, hgm]
    exact mul_le_mul_of_nonneg_left hstep hL.le

end StepSizeComparison

section ProxGradDescentAndErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma exists_mem_mul_norm_sub_le_mul_infDist_add {S : Set H} (hS : S.Nonempty)
    (v x : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ S, ‖v‖ * ‖x - z‖ ≤ ‖v‖ * Metric.infDist x S + δ := by
  obtain ⟨z, hz, hz_dist⟩ := (Metric.infDist_lt_iff hS).1
    (lt_add_of_pos_right _ (div_pos hδ (by positivity : 0 < ‖v‖ + 1)))
  rw [dist_eq_norm] at hz_dist
  have h1 := mul_le_mul_of_nonneg_left hz_dist.le (norm_nonneg v)
  have hdiv : ‖v‖ * (δ / (‖v‖ + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1), mul_add, mul_one, mul_comm]
    exact le_add_of_nonneg_right hδ.le
  exact ⟨z, hz, h1.trans (by rw [mul_add]; exact add_le_add le_rfl hdiv)⟩

/-- Proximal-gradient monotone descent (`eq:pg`). -/
theorem compositeObj_proxGradStep_le_self {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (hf_lip : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x : H} (hx : ψ x ≠ ⊤) :
    TauCeti.compositeObj f ψ (TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) x) ≤
      TauCeti.compositeObj f ψ x := by
  have hψ' : TauCeti.IsProper ψ := TauCeti.isProper_iff.mpr ⟨hψ.ne_bot, hψ.exists_ne_top⟩
  let γ : ℝ≥0 := Real.toNNReal L⁻¹
  have hdesc := TauCeti.compositeObj_proxGradStep_le hψ' hlsc hconv (toNNReal_inv_pos hL)
    hf_lip.apply_le_add_inner_add_div_norm_sq hx
  have hnonneg : 0 ≤ (γ : ℝ) * (1 - (γ : ℝ) * L / 2) * ‖TauCeti.gradMapping g ψ γ x‖ ^ 2 := by
    rw [Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le, inv_mul_cancel₀ hL.ne']; positivity
  exact hdesc.trans (sub_le_self _ hnonneg)

/-- Objective-gap bound via proximal-gradient mapping and `infDist` (`eq:pgbound`,
`[BecT09a]` Lemma 2.3). -/
theorem compositeObj_proxGradStep_sub_le_norm_gradMapping_mul_infDist
    {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) {xBar : H}
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ)) (x : H) :
    TauCeti.compositeObj f ψ (TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) x) -
        TauCeti.compositeObj f ψ xBar ≤
      ‖TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) x‖ *
          Metric.infDist x (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) -
        (1 / (2 * L)) * ‖TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) x‖ ^ 2 := by
  have hψ' : TauCeti.IsProper ψ := TauCeti.isProper_iff.mpr ⟨hψ.ne_bot, hψ.exists_ne_top⟩
  let γ : ℝ≥0 := Real.toNNReal L⁻¹
  have hγ_coe : (γ : ℝ) = L⁻¹ := Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le
  have hγ : 0 < γ := toNNReal_inv_pos hL
  let xPlus := TauCeti.proxGradStep g ψ γ x
  let G := TauCeti.gradMapping g ψ γ x
  have hx_eq : xPlus = x - L⁻¹ • G := by
    simpa only [xPlus, G, hγ_coe] using TauCeti.proxGradStep_eq_sub_smul_gradMapping g ψ hγ x
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨z, hz, hz_bd⟩ := exists_mem_mul_norm_sub_le_mul_infDist_add ⟨xBar, hxBar⟩ G x hδ
  have hz_top := psi_ne_top_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hz
  have h3 := TauCeti.two_mul_compositeObj_proxGradStep_sub_le hψ' hlsc hconv hγ
    hf_lip.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt u) v)
    (by rw [hγ_coe, inv_mul_cancel₀ hL.ne']) x hz_top
  rw [compositeObj_eq_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hz hxBar, hγ_coe] at h3
  have hnorm : ‖x - z‖ ^ 2 - ‖xPlus - z‖ ^ 2 = 2 * L⁻¹ * ⟪G, x - z⟫_ℝ - (L⁻¹) ^ 2 * ‖G‖ ^ 2 := by
    rw [show xPlus - z = (x - z) - L⁻¹ • G by rw [hx_eq]; abel, norm_sub_sq_real (x - z) (L⁻¹ • G),
      real_inner_smul_right, real_inner_comm (x - z) G, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hL).le, mul_pow]
    ring
  have hcs : 2 * L⁻¹ * ⟪G, x - z⟫_ℝ ≤ 2 * L⁻¹ * (‖G‖ * ‖x - z‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm G (x - z)) (by positivity)
  have hrhs : 2 * L⁻¹ * (‖G‖ * ‖x - z‖) - (L⁻¹) ^ 2 * ‖G‖ ^ 2 =
      (2 * L⁻¹) * (‖G‖ * ‖x - z‖ - (1 / (2 * L)) * ‖G‖ ^ 2) := by field_simp [hL.ne']
  have hpt : TauCeti.compositeObj f ψ xPlus - TauCeti.compositeObj f ψ xBar ≤
      ‖G‖ * ‖x - z‖ - (1 / (2 * L)) * ‖G‖ ^ 2 :=
    le_of_mul_le_mul_left (h3.trans (hnorm ▸ (by linarith [hrhs]))) (by positivity)
  exact hpt.trans ((sub_le_sub_right hz_bd ((1 / (2 * L)) * ‖G‖ ^ 2)).trans_eq (by ring))

/-- Smooth convex objective-gap bound (`eq:easy`). -/
theorem sub_le_norm_grad_mul_infDist {f : H → ℝ} {g : H → H} (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) {xBar : H}
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) 0)) (x : H) :
    f x - f xBar ≤ ‖g x‖ * Metric.infDist x (solSet g (TauCeti.subdifferential (innerₗ H) 0)) := by
  have hψ0 : VariationalAnalysis.IsProperPotential (0 : H → EReal) :=
    ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hconv0 : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
    simpa only [Pi.zero_apply, Set.mem_univ, ite_true, EReal.coe_zero] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_const (0 : ℝ) convex_univ)
  have hlsc0 : LowerSemicontinuous (0 : H → EReal) := continuous_const.lowerSemicontinuous
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨z, hz_mem, hz_bd⟩ := exists_mem_mul_norm_sub_le_mul_infDist_add ⟨xBar, hxBar⟩ (g x) x hδ
  have hfz : f z = f xBar := by
    simpa only [TauCeti.compositeObj_zero_right] using
      compositeObj_eq_of_mem_solSet hψ0 hconv0 hlsc0 hf_conv hf_deriv hz_mem hxBar
  have hconv_pt := hf_conv.add_inner_le_of_hasFDerivAt (hf_deriv x) z
  have hcs : ⟪g x, x - z⟫_ℝ ≤ ‖g x‖ * ‖x - z‖ := real_inner_le_norm (g x) (x - z)
  have hneg : ⟪g x, x - z⟫_ℝ = -⟪g x, z - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- A proximal-gradient step with step size `1 / L` does not increase distance to `solSet`
(`[LeeW19a]` (34), `L1449–1450`). -/
theorem infDist_proxGradStep_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (y : H) :
    Metric.infDist (TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y)
        (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) ≤
      Metric.infDist y (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) := by
  let S := solSet g (TauCeti.subdifferential (innerₗ H) ψ)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · simp [show solSet g (TauCeti.subdifferential (innerₗ H) ψ) = ∅ from hemp]
  have hψ' : TauCeti.IsProper ψ := TauCeti.isProper_iff.mpr ⟨hψ.ne_bot, hψ.exists_ne_top⟩
  let γ : ℝ≥0 := Real.toNNReal L⁻¹
  have hγ_coe : (γ : ℝ) = L⁻¹ := Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le
  have hγ : 0 < γ := toNNReal_inv_pos hL
  let yPlus := TauCeti.proxGradStep g ψ γ y
  have hyPlus_top : ψ yPlus ≠ ⊤ := TauCeti.apply_proxGradStep_ne_top g hψ' hlsc hconv hγ y
  refine (Metric.le_infDist hne).2 fun z hz ↦ ?_
  have hz_top := psi_ne_top_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hz
  have hnonneg := compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hz
    hyPlus_top
  have h3 := TauCeti.two_mul_compositeObj_proxGradStep_sub_le hψ' hlsc hconv hγ
    hf_lip.apply_le_add_inner_add_div_norm_sq
    (fun u v ↦ hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt u) v)
    (by rw [hγ_coe, inv_mul_cancel₀ hL.ne']) y hz_top
  have hsq : ‖yPlus - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    have hmul : 0 ≤ 2 * (γ : ℝ) * (TauCeti.compositeObj f ψ yPlus - TauCeti.compositeObj f ψ z) :=
      mul_nonneg (by positivity) hnonneg
    linarith
  exact (Metric.infDist_le_dist_of_mem hz).trans
    (by simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq)

end ProxGradDescentAndErrorBounds

section HolderGrowthFromEkeland

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Subdifferential upper bound on the objective gap (`eq:subdiff`). -/
theorem compositeObj_sub_le_of_mem_subdifferential {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {L κ ε q : ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g) {xBar : H}
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q) {x z : H}
    (hx_dist : Metric.infDist x (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) ≤ ε / (L + 2))
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f ψ) x) :
    TauCeti.compositeObj f ψ x - TauCeti.compositeObj f ψ xBar ≤ κ * ‖z‖ ^ (1 + q) := by
  let B := TauCeti.subdifferential (innerₗ H) ψ
  have hB : MonotoneOperator.IsMaximalMonotone B :=
    MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
  obtain ⟨hκ, -, hq, heb_bd⟩ := hasHolderErrorBound_iff.mp heb
  have hL2 : 0 < L + 2 := by linarith [hf_lip.nonneg]
  have hr_le : fbResNorm g B x ≤ ε :=
    ((fbResNorm_le_mul_infDist hB ⟨xBar, hxBar⟩ hf_lip.nonneg fun y _ ↦
      hf_lip.lipschitz x y).trans (mul_le_mul_of_nonneg_left hx_dist hL2.le)).trans_eq
      (mul_div_cancel₀ ε hL2.ne')
  have hd_le_z : Metric.infDist x (solSet g B) ≤ κ * ‖z‖ ^ q := (heb_bd x hr_le).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (fbResNorm_nonneg g B x)
      (fbResNorm_le_norm_of_mem_subdifferential_composite hψ hconv hlsc hf_conv
        hf_lip.hasFDerivAt hz) hq.le) hκ.le)
  have hx_top : ψ x ≠ ⊤ := fun htop ↦
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
      (TauCeti.erealCompositeObj_eq_top_iff.mpr htop)
  have hpow : ‖z‖ * ‖z‖ ^ q = ‖z‖ ^ (1 + q) := by
    rcases (norm_nonneg z).eq_or_lt with hz0 | hz_pos
    · rw [← hz0, Real.zero_rpow hq.ne', mul_zero, Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add hz_pos 1 q, Real.rpow_one]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨xHat, hxHat_mem, hxHat_dist⟩ :=
    exists_mem_mul_norm_sub_le_mul_infDist_add ⟨xBar, hxBar⟩ z x hδ
  have hxHat_top : ψ xHat ≠ ⊤ :=
    psi_ne_top_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxHat_mem
  have hsub_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz
    (TauCeti.erealCompositeObj_eq_top_iff.not.mpr hxHat_top)
  rw [innerₗ_apply_apply,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xHat) hxHat_top,
    EReal.toReal_coe, EReal.toReal_coe,
    compositeObj_eq_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxHat_mem hxBar]
    at hsub_le
  have hcs : ⟪x - xHat, z⟫_ℝ ≤ ‖x - xHat‖ * ‖z‖ := real_inner_le_norm (x - xHat) z
  have hneg : ⟪x - xHat, z⟫_ℝ = -⟪xHat - x, z⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  have hcomm : ‖x - xHat‖ * ‖z‖ = ‖z‖ * ‖x - xHat‖ := mul_comm _ _
  have hmul : ‖z‖ * ‖x - xHat‖ ≤ κ * ‖z‖ ^ (1 + q) + δ := calc
    ‖z‖ * ‖x - xHat‖ ≤ ‖z‖ * Metric.infDist x (solSet g B) + δ := hxHat_dist
    _ ≤ ‖z‖ * (κ * ‖z‖ ^ q) + δ := by
      linarith [mul_le_mul_of_nonneg_left hd_le_z (norm_nonneg z)]
    _ = κ * ‖z‖ ^ (1 + q) + δ := by rw [← hpow]; ring
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma lowerSemicontinuous_erealCompositeObj {f : H → ℝ} {ψ : H → EReal}
    (hψ_bot : ∀ z, ψ z ≠ ⊥) (hf_cont : Continuous f) (hlsc : LowerSemicontinuous ψ) :
    LowerSemicontinuous (TauCeti.erealCompositeObj f ψ) := by
  intro x₀ a ha
  rcases eq_or_ne a ⊤ with rfl | ha_top; · exact absurd ha not_top_lt
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · exact Eventually.of_forall fun z ↦ by
      change ⊥ < TauCeti.erealCompositeObj f ψ z
      rw [bot_lt_iff_ne_bot]; exact TauCeti.erealCompositeObj_ne_bot hψ_bot z
  lift a to ℝ using ⟨ha_top, ha_bot⟩
  obtain ⟨s, hs_lt, hs_psi⟩ : ∃ s : ℝ, a - f x₀ < s ∧ (s : EReal) < ψ x₀ := by
    rcases eq_or_ne (ψ x₀) ⊤ with ht | ht
    · exact ⟨a - f x₀ + 1, lt_add_one _, ht ▸ EReal.coe_lt_top _⟩
    · rw [gt_iff_lt, TauCeti.erealCompositeObj_def] at ha
      conv_rhs at ha => rw [← EReal.coe_toReal ht (hψ_bot x₀)]
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
      refine ⟨(a - f x₀ + (ψ x₀).toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← EReal.coe_toReal ht (hψ_bot x₀)]
      rw [EReal.coe_lt_coe_iff]; linarith
  let δ : ℝ := (s - (a - f x₀)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  filter_upwards [(hf_cont.tendsto x₀).eventually (lt_mem_nhds (sub_lt_self (f x₀) hδ)),
    hlsc x₀ (s : EReal) hs_psi] with z hfz hψz
  refine (EReal.coe_lt_coe_iff.2 (by dsimp only [δ]; linarith : a < f x₀ - δ + s)).trans_le ?_
  rw [EReal.coe_add, TauCeti.erealCompositeObj_def]
  exact add_le_add (EReal.coe_le_coe_iff.2 hfz.le) hψz.le

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma infDist_le_infDist_add_dist {s : Set H} (hs : s.Nonempty) (x y : H) :
    Metric.infDist x s ≤ dist x y + Metric.infDist y s := by
  rw [← sub_le_iff_le_add']
  refine (Metric.le_infDist hs).2 fun z hz ↦ sub_le_iff_le_add'.mpr ?_
  exact (Metric.infDist_le_dist_of_mem hz).trans (dist_triangle x y z)

omit [CompleteSpace H] in
private lemma convexOn_mul_norm_sub {γ : ℝ} (hγ : 0 ≤ γ) (y : H) :
    ConvexOn ℝ univ (fun z : H ↦ γ * ‖z - y‖) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hc : a • z₁ + b • z₂ - y = a • (z₁ - y) + b • (z₂ - y) := by
    calc a • z₁ + b • z₂ - y = a • z₁ + b • z₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (z₁ - y) + b • (z₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have ht : ‖a • (z₁ - y) + b • (z₂ - y)‖ ≤ a * ‖z₁ - y‖ + b * ‖z₂ - y‖ := by
    simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • (z₁ - y)) (b • (z₂ - y))
  linarith [mul_le_mul_of_nonneg_left (hc ▸ ht) hγ]

/-- Growth condition (`eq:sharp`, `[MorO15a]` Theorem 3.4) proved from Ekeland's variational
principle and Moreau–Rockafellar subdifferential calculus. -/
theorem compositeObj_growth_of_holderErrorBound {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {L κ ε q : ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g) {xBar : H}
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q) :
    let δ₁ : ℝ := (2 / 3 : ℝ) * (ε / (L + 2))
    let κ₂ : ℝ := (1 / 2 : ℝ) * (1 / (2 * κ)) ^ (1 / q)
    0 < δ₁ ∧ 0 < κ₂ ∧
      ∀ x : H, ψ x ≠ ⊤ →
        Metric.infDist x (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) ≤ δ₁ →
        κ₂ * Metric.infDist x (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) ^ ((1 + q) / q) ≤
          TauCeti.compositeObj f ψ x - TauCeti.compositeObj f ψ xBar := by
  let B := TauCeti.subdifferential (innerₗ H) ψ
  let S := solSet g B
  have hB : MonotoneOperator.IsMaximalMonotone B :=
    MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
  obtain ⟨hκ, hε, hq, heb_bd⟩ := hasHolderErrorBound_iff.mp heb
  have hL2 : 0 < L + 2 := by linarith [hf_lip.nonneg]
  let δ₁ : ℝ := (2 / 3 : ℝ) * (ε / (L + 2))
  let κ₂ : ℝ := (1 / 2 : ℝ) * (1 / (2 * κ)) ^ (1 / q)
  refine ⟨by positivity, mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _),
    fun x hx_top hx_dist ↦ ?_⟩
  let d : ℝ := Metric.infDist x S
  let Fstar : ℝ := TauCeti.compositeObj f ψ xBar
  let η : ℝ := TauCeti.compositeObj f ψ x - Fstar
  have hη_nn : 0 ≤ η :=
    compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxBar hx_top
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := S)) with hd0 | hd_pos
  · have hpow_ne : (1 + q) / q ≠ 0 := by positivity
    rw [show Metric.infDist x (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) = 0 from hd0.symm,
      Real.zero_rpow hpow_ne, mul_zero]; exact hη_nn
  have hη_pos : 0 < η := by
    refine lt_of_le_of_ne hη_nn fun h0 ↦ hd_pos.ne' (Metric.infDist_zero_of_mem ?_)
    have hFx_eq : TauCeti.compositeObj f ψ x = Fstar := by linarith
    rw [mem_solSet_subdifferential_iff_forall_erealCompositeObj_le hψ hconv hlsc hf_conv
      hf_lip.hasFDerivAt]
    intro z
    rcases eq_or_ne (ψ z) ⊤ with hz_top | hz_top
    · rw [TauCeti.erealCompositeObj_eq_top_iff.mpr hz_top]; exact le_top
    · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z) hz_top,
        EReal.coe_le_coe_iff, hFx_eq]
      linarith [compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv
        hf_lip.hasFDerivAt hxBar hz_top]
  have hlsc_F := lowerSemicontinuous_erealCompositeObj hψ.ne_bot hf_lip.continuous hlsc
  let C : Set H := {z : H | TauCeti.erealCompositeObj f ψ z ≤ TauCeti.erealCompositeObj f ψ x}
  have hC_closed : IsClosed C :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_F) (TauCeti.erealCompositeObj f ψ x)
  have hC_ne_top : ∀ z ∈ C, ψ z ≠ ⊤ := fun z hz htop ↦ by
    have hz_le : TauCeti.erealCompositeObj f ψ z ≤ TauCeti.erealCompositeObj f ψ x := hz
    rw [TauCeti.erealCompositeObj_eq_top_iff.mpr htop,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx_top, top_le_iff] at hz_le
    exact EReal.coe_ne_top _ hz_le
  let φ : H → ℝ := fun z ↦ TauCeti.compositeObj f ψ z - Fstar
  have hφ_lsc : LowerSemicontinuousOn φ C := fun z₀ hz₀ r hr ↦ by
    have hr_lt : ((r + Fstar : ℝ) : EReal) < TauCeti.erealCompositeObj f ψ z₀ := by
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z₀) (hC_ne_top z₀ hz₀),
        EReal.coe_lt_coe_iff]; dsimp only [φ] at hr; linarith
    filter_upwards [nhdsWithin_le_nhds (hlsc_F z₀ _ hr_lt), self_mem_nhdsWithin] with z hz hzC
    rw [gt_iff_lt, TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z) (hC_ne_top z hzC),
      EReal.coe_lt_coe_iff] at hz
    dsimp only [φ]; linarith
  have hφ_nn : ∀ z ∈ C, 0 ≤ φ z := fun z hz ↦
    compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxBar
      (hC_ne_top z hz)
  have hxC : x ∈ C := show TauCeti.erealCompositeObj f ψ x ≤ _ from le_rfl
  have hmin : φ x ≤ sInf (φ '' C) + η := by
    have hinf_nn : 0 ≤ sInf (φ '' C) :=
      le_csInf ⟨φ x, mem_image_of_mem φ hxC⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hφ_nn z hz)
    dsimp only [φ]; linarith
  obtain ⟨y, hyC, -, hy_dist, hy_strict⟩ := TauCeti.ekeland_on_isClosed hC_closed hφ_lsc
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hφ_nn z hz⟩ hη_pos (half_pos hd_pos) hxC hmin
  have hy_top : ψ y ≠ ⊤ := hC_ne_top y hyC
  let γ : ℝ := 2 * η / d
  have hγ_pos : 0 < γ := by positivity
  rw [show η / (d / 2) = γ by dsimp only [γ]; field_simp [hd_pos.ne']] at hy_strict
  let u : H → ℝ := fun z ↦ f z + γ * ‖z - y‖
  let G : H → EReal := fun z ↦ ψ z + (u z : EReal)
  have hz_add (z : H) : G z = TauCeti.erealCompositeObj f ψ z + ((γ * ‖z - y‖ : ℝ) : EReal) := by
    simp only [G, u, TauCeti.erealCompositeObj_def, EReal.coe_add]
    rw [← add_assoc, add_comm (ψ z) (f z : EReal)]
  have hG_min : ∀ z : H, G y ≤ G z := fun z ↦ by
    rw [hz_add y, sub_self, norm_zero, mul_zero, EReal.coe_zero, add_zero]
    by_cases hzy : z = y
    · rw [hzy, hz_add y, sub_self, norm_zero, mul_zero, EReal.coe_zero, add_zero]
    · by_cases hzC : z ∈ C
      · have hlt := hy_strict z hzC hzy
        dsimp only [φ] at hlt; rw [dist_eq_norm] at hlt
        have hz_eq : G z = ((TauCeti.compositeObj f ψ z + γ * ‖z - y‖ : ℝ) : EReal) := by
          rw [hz_add z, TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z)
            (hC_ne_top z hzC), EReal.coe_add]
        rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot y) hy_top, hz_eq,
          EReal.coe_le_coe_iff]; linarith
      · have hgt : TauCeti.erealCompositeObj f ψ x < TauCeti.erealCompositeObj f ψ z :=
          lt_of_not_ge hzC
        calc TauCeti.erealCompositeObj f ψ y ≤ TauCeti.erealCompositeObj f ψ x := hyC
          _ ≤ TauCeti.erealCompositeObj f ψ z := hgt.le
          _ = TauCeti.erealCompositeObj f ψ z + (0 : EReal) := (add_zero _).symm
          _ ≤ G z := hz_add z ▸ add_le_add le_rfl
              (EReal.coe_nonneg.2 (mul_nonneg hγ_pos.le (norm_nonneg _)))
  have hG_proper : TauCeti.IsProper G :=
    TauCeti.isProper_iff.mpr
      ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hψ.ne_bot z, EReal.coe_ne_bot _⟩,
        ⟨y, EReal.add_ne_top hy_top (EReal.coe_ne_top _)⟩⟩
  have hzero_G := (TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hG_proper y).mpr hG_min
  have hnorm_conv := convexOn_mul_norm_sub hγ_pos.le y
  have hu_conv : ConvexOn ℝ univ u := hf_conv.add hnorm_conv
  have hu_cont : Continuous u :=
    hf_lip.continuous.add (continuous_const.mul (continuous_id.sub continuous_const).norm)
  have hf_prop : VariationalAnalysis.IsProperPotential (fun z : H ↦ (f z : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hf_epi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hf_conv
  rw [show G = ψ + fun z ↦ (u z : EReal) from rfl,
    subdifferential_innerₗ_add_coe hψ hconv hu_conv hu_cont y,
    show (fun z : H ↦ (u z : EReal)) = (fun z ↦ (f z : EReal)) + fun z ↦ ((γ * ‖z - y‖ : ℝ) : EReal)
      from funext fun _ ↦ EReal.coe_add _ _,
    subdifferential_innerₗ_add_coe hf_prop hf_epi hnorm_conv
      (continuous_const.mul (continuous_id.sub continuous_const).norm) y,
    subdifferential_coe_eq_singleton hf_conv (hf_lip.hasFDerivAt y),
    VariationalAnalysis.subdifferential_innerₗ_mul_norm_sub_self hγ_pos.le y, Set.mem_add]
    at hzero_G
  obtain ⟨u₁, hu₁, _, ⟨a, ha, v, hv, rfl⟩, huv⟩ := hzero_G
  rw [Set.mem_singleton_iff] at ha; subst ha
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hr_y : fbResNorm g B y ≤ γ :=
    (fbResNorm_le_norm_of_mem_opAdd hB ⟨g y, rfl, u₁, hu₁, rfl⟩).trans
      (by have hvu : (g y + u₁) + v = 0 := by rw [add_comm (g y) u₁, add_assoc]; exact huv
          rw [eq_neg_of_add_eq_zero_left hvu, norm_neg]; exact hv)
  let dy : ℝ := Metric.infDist y S
  have hdy_lb : d / 2 ≤ dy := by
    have htri := infDist_le_infDist_add_dist ⟨xBar, hxBar⟩ x y
    rw [dist_comm x y] at htri; linarith
  have hdy_ub : dy ≤ (3 / 2 : ℝ) * d := by
    have htri := infDist_le_infDist_add_dist ⟨xBar, hxBar⟩ y x; linarith
  have hr_y_eps : fbResNorm g B y ≤ ε :=
    ((fbResNorm_le_mul_infDist hB ⟨xBar, hxBar⟩ hf_lip.nonneg fun z _ ↦
      hf_lip.lipschitz y z).trans (mul_le_mul_of_nonneg_left
      ((hdy_ub.trans (mul_le_mul_of_nonneg_left hx_dist (by norm_num))).trans_eq
        (by ring)) hL2.le)).trans_eq (mul_div_cancel₀ ε hL2.ne')
  have hd_ineq : d / 2 ≤ κ * (2 * η / d) ^ q :=
    hdy_lb.trans ((heb_bd y hr_y_eps).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (fbResNorm_nonneg g B y) hr_y hq.le) hκ.le))
  have hdq_pos : 0 < d ^ q := Real.rpow_pos_of_pos hd_pos q
  have hmul_dq : (1 / (2 * κ)) * d ^ (1 + q) ≤ (2 * η) ^ q := by
    rw [Real.div_rpow (by positivity) hd_pos.le] at hd_ineq
    have h1 : (d / 2) * d ^ q ≤ κ * (2 * η) ^ q :=
      (mul_le_mul_of_nonneg_right hd_ineq hdq_pos.le).trans_eq
        (by dsimp only [d] at hdq_pos ⊢; field_simp [hdq_pos.ne'])
    have hpow_d : d * d ^ q = d ^ (1 + q) := by rw [Real.rpow_add hd_pos 1 q, Real.rpow_one]
    have hdiv : (d / 2) * d ^ q / κ ≤ (2 * η) ^ q := (div_le_iff₀ hκ).mpr (by linarith)
    calc (1 / (2 * κ)) * d ^ (1 + q) = (d / 2) * d ^ q / κ := by rw [← hpow_d]; ring
      _ ≤ (2 * η) ^ q := hdiv
  have hrpow := Real.rpow_le_rpow (by positivity) hmul_dq (div_pos one_pos hq).le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd_pos.le,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 * η), mul_one_div_cancel hq.ne', Real.rpow_one,
    show (1 + q) * (1 / q) = (1 + q) / q by ring] at hrpow
  have hhalf := mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith [show κ₂ * d ^ ((1 + q) / q) = 1 / 2 * ((1 / (2 * κ)) ^ (1 / q) * d ^ ((1 + q) / q))
    by dsimp only [κ₂]; ring]

end HolderGrowthFromEkeland

section MonotoneAndSubproblemHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive semidefiniteness of the Fréchet derivative of a differentiable monotone operator
(`[XiaLWZ16a]` Lemma 3.5, `L215`). -/
theorem inner_fderiv_nonneg_of_isMonotone {A : H → H} {DA : H →L[ℝ] H} {x : H}
    (hderiv : HasFDerivAt A DA x) (hmono : ∀ y z : H, 0 ≤ ⟪A y - A z, y - z⟫_ℝ) :
    ∀ v : H, 0 ≤ ⟪v, DA v⟫_ℝ := fun v ↦ by
  rw [real_inner_comm]
  exact MonotoneEquation.inner_fderiv_nonneg_of_eventually_inner_sub_nonneg hderiv
    (Eventually.of_forall fun y ↦ hmono y x) v

/-- Positive semidefiniteness of the Fréchet derivative of a differentiable maximal monotone
operator (`[XiaLWZ16a]` Lemma 3.5, `L215`). -/
theorem inner_fderiv_nonneg_of_isMaximalMonotone {A : H → H} {DA : H →L[ℝ] H} {x : H}
    (hderiv : HasFDerivAt A DA x)
    (hmono : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun A)) :
    ∀ v : H, 0 ≤ ⟪v, DA v⟫_ℝ :=
  inner_fderiv_nonneg_of_isMonotone hderiv fun y z ↦ by
    rw [real_inner_comm]
    exact hmono.isSetMonotone (y := z) (u := A y) (v := A z) rfl rfl

/-- Subproblem quadratic decrease consequence (`eq:stop`, `L1153–1158`). -/
theorem inner_add_psi_sub_le_of_subprobQuad {g : H → H} {ψ : H → EReal} {Ht : H →L[ℝ] H}
    {xt xtilde : H} (hxtilde_bot : ψ xtilde ≠ ⊥) (hxt_bot : ψ xt ≠ ⊥) (hxt_top : ψ xt ≠ ⊤)
    (hq : erealSubprobQuad g ψ Ht xt xtilde ≤ erealSubprobQuad g ψ Ht xt xt) :
    ψ xtilde ≠ ⊤ ∧
      ⟪g xt, xtilde - xt⟫_ℝ + (ψ xtilde).toReal - (ψ xt).toReal ≤
        -(1 / 2 : ℝ) * ⟪Ht (xtilde - xt), xtilde - xt⟫_ℝ := by
  obtain ⟨hxtilde_top, hsub⟩ :=
    (erealSubprobQuad_le_self_iff hxtilde_bot hxt_bot hxt_top).mp hq
  rw [subprobQuad_def, subprobQuad_self] at hsub
  exact ⟨hxtilde_top, by linarith⟩

end MonotoneAndSubproblemHelpers

end Papers.arxiv_2602_10470
