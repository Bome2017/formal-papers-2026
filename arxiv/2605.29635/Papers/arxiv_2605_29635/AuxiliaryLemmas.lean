module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2605_29635.Algorithms
import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Common Auxiliary Lemmas and Potential Descent for MoSSP (`arXiv:2605.29635`)

This module formalizes Equation (18) (`Eq: The basic update of x`) and Appendix C.2–C.3 of Luxuan
Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop Stochastic Penalty Method for
Nonconvex Constrained DC-Regularized Optimization"* (`arXiv:2605.29635`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_29635.lipschitz_g_of_hasBoundedSmoothComponents`,
  `Papers.arxiv_2605_29635.primalInf_le_penalizedObj`,
  `Papers.arxiv_2605_29635.potentialVal_ge_potentialLowerBound`: uniform potential lower bound
  `𝓛* = F* - G² μ̄ / 2`.
- `Papers.arxiv_2605_29635.hasGradientAt_quadPenalty`,
  `Papers.arxiv_2605_29635.gradient_quadPenalty`,
  `Papers.arxiv_2605_29635.norm_grad_quadPenalty_sub_le`,
  `Papers.arxiv_2605_29635.hasLipschitzGrad_quadPenalty`: Lemma C.1 (`L_ρ`-smoothness of `Q_ρ`).
- `Papers.arxiv_2605_29635.apply_mosspStepX_ne_top`,
  `Papers.arxiv_2605_29635.mosspStepX_argmin_le`,
  `Papers.arxiv_2605_29635.mosspStepX_eq_of_argmin`,
  `Papers.arxiv_2605_29635.unifiedResidual_inKKTInclusionAt`,
  `Papers.arxiv_2605_29635.mosspPResidual_inKKTInclusionAt`,
  `Papers.arxiv_2605_29635.mosspRResidual_inKKTInclusionAt`: `dom h` invariance, Eq. (18) argmin
  characterization, and KKT subdifferential inclusion.
- `Papers.arxiv_2605_29635.potentialVal_descent_step`,
  `Papers.arxiv_2605_29635.norm_jointStep_sub_sq_le`,
  `Papers.arxiv_2605_29635.norm_jointStep_sub_sq_le_eight_mul`: Lemma C.2 (descent bounds).
- `Papers.arxiv_2605_29635.norm_unifiedResidual_sq_le`,
  `Papers.arxiv_2605_29635.max_norm_unifiedResidual_sq_le`,
  `Papers.arxiv_2605_29635.avg_expected_norm_constraintAdjoint_self_sq_le`,
  `Papers.arxiv_2605_29635.avg_expected_norm_c_sq_le`: Lemmas C.3–C.4.

## Source correspondence

- Equation `\label{Eq: The basic update of x}` (`sections/algorithm.tex:32-43`):
  `mosspStepX_argmin_le`, `mosspStepX_eq_of_argmin`.
- Section `\label{Sub: constructed potential function}`
  (`sections/appendices/complexity_analysis.tex:69-96`): `potentialVal_ge_potentialLowerBound`.
- Section `\label{Subsection: auxiliary lemmas}` and Lemmas
  `\label{Lemma: smoothness-penalty-function}`,
  `\label{Lemma: the error bound of infeasible stationarity and kkt conditions}`
  (`sections/appendices/complexity_analysis.tex:97-433`).

## Formalization notes

None (Lemma C.2 Eq. (28) and Lemma C.3 hold under strictly weaker parameter hypotheses as
formalized here; see `Papers/arxiv_2605_29635/README.md` under `## Formalization Notes` for
downstream statement notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open MeasureTheory ProbabilityTheory VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### Internal Variational and Moreau Helpers -/

private lemma realToEReal_eq {n : ℕ} (g : PrimalSpace n → ℝ) :
    realToEReal g = fun x ↦ (g x : EReal) :=
  funext (realToEReal_apply g)

private lemma mem_generalSubdiff_of_mem_subdifferential {n : ℕ}
    {φ : PrimalSpace n → EReal} {x v : PrimalSpace n}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (PrimalSpace n)) φ x) :
    v ∈ generalSubdiff φ x := by
  rw [mem_generalSubdiff_iff]
  apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  obtain ⟨hbot, htop, hle⟩ := (TauCeti.mem_subdifferential_iff _).mp hv
  refine ⟨hbot, htop, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
  have h1 : (((φ x).toReal + ⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) ≤
      (((φ x).toReal + ⟪v, y - x⟫ : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (sub_le_self _ (mul_nonneg hε.le (norm_nonneg _)))
  refine h1.trans ?_
  have h2 := hle y
  rw [innerₗ_apply_apply, real_inner_comm] at h2
  rwa [EReal.coe_add, EReal.coe_toReal htop hbot]

private lemma realToEReal_convex_epigraph {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : PrimalSpace n × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  calc
    g (a • x₁ + b • x₂) ≤ a * g x₁ + b * g x₂ := hg.2 trivial trivial ha hb hab
    _ ≤ a * r₁ + b * r₂ := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
        (mul_le_mul_of_nonneg_left hx₂ hb)

private lemma realToEReal_continuous {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    Continuous (fun x ↦ (g x : EReal)) := by
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ]
    exact hg.continuousOn isOpen_univ
  exact continuous_coe_real_ereal.comp hg_cont

private lemma realToEReal_lsc {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    LowerSemicontinuous (fun x ↦ (g x : EReal)) :=
  (realToEReal_continuous hg).lowerSemicontinuous

private lemma proxOp_mem_generalSubdiff_of_convex {n : ℕ}
    {φ : PrimalSpace n → EReal} (hprop : TauCeti.IsProper φ)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph φ)) (hlsc : LowerSemicontinuous φ)
    {μ : ℝ} (hμ : 0 < μ) (z : PrimalSpace n) :
    μ⁻¹ • (z - proxOp μ φ z) ∈ generalSubdiff φ (proxOp μ φ z) := by
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hprop hconv hlsc hτ z
  rw [Real.coe_toNNReal μ hμ.le, ← proxOp_def] at hmem
  exact mem_generalSubdiff_of_mem_subdifferential hmem

private lemma moreauEnv_le_apply_of_convex {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {μ : ℝ} (hμ : 0 < μ) (z : PrimalSpace n) :
    moreauEnv μ (realToEReal g) z ≤ g z := by
  rw [moreauEnv_def, realToEReal_eq]
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div
    (TauCeti.isProper_coe g) (realToEReal_convex_epigraph hg) (realToEReal_lsc hg)
    hτ z (z := z) (by simp)
  simpa using hle

private lemma moreauEnv_anti_mu_aux {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {μ_next μ_k : ℝ}
    (hμ_next : 0 < μ_next) (hμ : μ_next ≤ μ_k) (z : PrimalSpace n) :
    TauCeti.moreauEnvelope (fun x ↦ (g x : EReal)) μ_k.toNNReal z ≤
      TauCeti.moreauEnvelope (fun x ↦ (g x : EReal)) μ_next.toNNReal z := by
  have hμ_k : 0 < μ_k := lt_of_lt_of_le hμ_next hμ
  have hτ_next : 0 < μ_next.toNNReal := Real.toNNReal_pos.mpr hμ_next
  have hτ_k : 0 < μ_k.toNNReal := Real.toNNReal_pos.mpr hμ_k
  have hτ_le : μ_next.toNNReal ≤ μ_k.toNNReal := Real.toNNReal_mono hμ
  have hanti :
      TauCeti.moreauYosida (fun x ↦ (g x : EReal)) μ_k.toNNReal z ≤
        TauCeti.moreauYosida (fun x ↦ (g x : EReal)) μ_next.toNNReal z :=
    TauCeti.antitone_moreauYosida (fun x ↦ (g x : EReal)) z hτ_le
  rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida
    (TauCeti.isProper_coe g) (realToEReal_convex_epigraph hg) (realToEReal_lsc hg) hτ_k z,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida
    (TauCeti.isProper_coe g) (realToEReal_convex_epigraph hg) (realToEReal_lsc hg) hτ_next z]
    at hanti
  exact EReal.coe_le_coe_iff.mp hanti

/-! ### Lipschitzness of `g` and Uniform Potential Lower Bound (Eq. (26)–(27)) -/

/-- Monotonicity of the Moreau envelope of convex `g` in the smoothing parameter:
for `0 < μ_next ≤ μ_k`, `𝓜_{μ_k g}(z) ≤ 𝓜_{μ_next g}(z)`. -/
lemma moreauEnv_anti_mu {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {μ_next μ_k : ℝ}
    (hμ_next : 0 < μ_next) (hμ : μ_next ≤ μ_k) (z : PrimalSpace n) :
    moreauEnv μ_k (realToEReal g) z ≤ moreauEnv μ_next (realToEReal g) z := by
  rw [moreauEnv_def, moreauEnv_def, realToEReal_eq]
  exact moreauEnv_anti_mu_aux hg hμ_next hμ z

/-- Under `HasBoundedSmoothComponents`, the convex component `g` is `G`-Lipschitz on `ℝ^n`. -/
theorem lipschitz_g_of_hasBoundedSmoothComponents {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) :
    ∀ x y : PrimalSpace n, |g x - g y| ≤ G * ‖x - y‖ := by
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ]
    exact hAss.convex_g.continuousOn isOpen_univ
  have h_one_side : ∀ a b : PrimalSpace n, g a - g b ≤ G * ‖a - b‖ := by
    intro a b
    have hlip : VariationalAnalysis.IsLocallyLipschitzAt g a :=
      VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
        hAss.convex_g hg_cont.continuousAt
    obtain ⟨vg, hvg_cl⟩ := hlip.nonempty_clarkeGradSubdiff
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      hAss.convex_g hg_cont.continuousAt] at hvg_cl
    have hvg_sub : vg ∈ TauCeti.subdifferential (innerₗ (PrimalSpace n)) (realToEReal g) a := by
      rw [realToEReal_eq, TauCeti.mem_subdifferential_coe_iff]
      intro x'
      rw [innerₗ_apply_apply, real_inner_comm]
      exact hvg_cl x'
    have hvg_gen : vg ∈ generalSubdiff (realToEReal g) a :=
      mem_generalSubdiff_of_mem_subdifferential hvg_sub
    have hvg_norm : ‖vg‖ ≤ G := hAss.bound_subdiff_g a vg hvg_gen
    calc
      g a - g b ≤ ⟪vg, a - b⟫ := by
        have := hvg_cl b
        rw [show b - a = -(a - b) by abel, inner_neg_right] at this
        linarith
      _ ≤ ‖vg‖ * ‖a - b‖ := real_inner_le_norm vg (a - b)
      _ ≤ G * ‖a - b‖ := mul_le_mul_of_nonneg_right hvg_norm (norm_nonneg _)
  intro x y
  refine abs_sub_le_iff.mpr ⟨h_one_side x y, ?_⟩
  rw [norm_sub_rev]
  exact h_one_side y x

/-- For any `ρ ≥ 0` and `x ∈ dom h`, the primal infimum `F*` bounds the penalized objective from
below: `F* ≤ Q_ρ(x) + h(x) - g(x)`. -/
theorem primalInf_le_penalizedObj {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {ρ : ℝ} {x : PrimalSpace n}
    (hbdd : sInf (Set.range (primalObj f h g)) ≠ ⊥)
    (hρ : 0 ≤ ρ) (hx : h x ≠ ⊤) :
    primalInf f h g ≤ quadPenalty f c ρ x + (h x).toReal - g x := by
  have hx_bot : h x ≠ ⊥ := by
    intro hbot
    have hobj : primalObj f h g x = ⊥ := by
      simp [primalObj_apply, hbot]
    have hrange : ⊥ ∈ Set.range (primalObj f h g) := ⟨x, hobj⟩
    exact hbdd (le_antisymm (sInf_le hrange) bot_le)
  have hInf_le : sInf (Set.range (primalObj f h g)) ≤ primalObj f h g x :=
    sInf_le ⟨x, rfl⟩
  have hcoe : h x = ((h x).toReal : EReal) := (EReal.coe_toReal hx hx_bot).symm
  have hobj_eq : primalObj f h g x = ((f x + (h x).toReal - g x : ℝ) : EReal) := by
    conv_lhs => rw [primalObj_apply, hcoe, ← EReal.coe_add]
    congr 1
    ring
  have hobj_top : primalObj f h g x ≠ ⊤ := by
    rw [hobj_eq]
    exact EReal.coe_ne_top _
  have hInf_top : sInf (Set.range (primalObj f h g)) ≠ ⊤ := by
    intro htop
    rw [htop] at hInf_le
    exact hobj_top (top_le_iff.mp hInf_le)
  have h_le_real : primalInf f h g ≤ f x + (h x).toReal - g x := by
    rw [primalInf_def, ← EReal.coe_le_coe_iff, EReal.coe_toReal hInf_top hbdd, ← hobj_eq]
    exact hInf_le
  have hpen : f x ≤ quadPenalty f c ρ x := by
    rw [quadPenalty_apply]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hρ zero_le_two) (sq_nonneg _))
  linarith

/-- Uniform lower bound (Eq. (27)) on the potential function:
`𝓛* = F* - G² μ̄ / 2 ≤ 𝓛_{ρ, μ}(w)` whenever `0 ≤ ρ`, `0 < μ ≤ μ̄`, and `w.fst ∈ dom h`. -/
theorem potentialVal_ge_potentialLowerBound {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G ρ μ μBar : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμBar : μ ≤ μBar) {w : JointSpace n} (hw : h w.fst ≠ ⊤) :
    potentialLowerBound f h g G μBar ≤ potentialVal f c h g ρ μ w := by
  have hm_le : moreauEnv μ (realToEReal g) w.snd ≤ g w.snd :=
    moreauEnv_le_apply_of_convex hAss.convex_g hμ w.snd
  have hg_lip : g w.snd - g w.fst ≤ G * ‖w.fst - w.snd‖ := by
    have := lipschitz_g_of_hasBoundedSmoothComponents hAss w.snd w.fst
    rw [norm_sub_rev] at this
    exact (abs_sub_le_iff.mp this).1
  have hyoung : G * ‖w.fst - w.snd‖ ≤ ‖w.fst - w.snd‖ ^ 2 / (2 * μ) + G ^ 2 * μ / 2 := by
    have h2μ : 0 < 2 * μ := by linarith
    have hsq : 0 ≤ (‖w.fst - w.snd‖ - G * μ) ^ 2 := sq_nonneg _
    have hclear : (2 * μ) * (G * ‖w.fst - w.snd‖) ≤
        ‖w.fst - w.snd‖ ^ 2 + (2 * μ) * (G ^ 2 * μ / 2) := by
      nlinarith
    have hdiv : (2 * μ) * (‖w.fst - w.snd‖ ^ 2 / (2 * μ) + G ^ 2 * μ / 2) =
        ‖w.fst - w.snd‖ ^ 2 + (2 * μ) * (G ^ 2 * μ / 2) := by
      field_simp
    nlinarith
  have hprimal : primalInf f h g ≤ quadPenalty f c ρ w.fst + (h w.fst).toReal - g w.fst :=
    primalInf_le_penalizedObj hAss.primal_bddBelow hρ hw
  have hμ_bound : G ^ 2 * μ / 2 ≤ G ^ 2 * μBar / 2 := by
    gcongr
  rw [potentialLowerBound_def, potentialVal_def]
  linarith

/-! ### Smoothness of the Quadratic Penalty `Q_ρ` (Lemma C.1) -/

private lemma quadPenalty_eq {n m : ℕ} (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (ρ : ℝ) :
    quadPenalty f c ρ = fun x ↦ f x + ρ / 2 * ‖c x‖ ^ 2 :=
  funext (quadPenalty_apply f c ρ)

/-- Exact Fréchet/Hilbert gradient of `Q_ρ(x) = f(x) + (ρ / 2) ‖c(x)‖²` at `x`:
`∇Q_ρ(x) = ∇f(x) + ρ ∇c(x) c(x)`. -/
theorem hasGradientAt_quadPenalty {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c) (ρ : ℝ) (x : PrimalSpace n) :
    HasGradientAt (quadPenalty f c ρ) (∇ f x + ρ • constraintAdjoint c x (c x)) x := by
  rw [quadPenalty_eq]
  have hf' : HasFDerivAt f (innerSL ℝ (∇ f x)) x := (hf x).hasGradientAt
  have hc_norm : HasFDerivAt (fun y ↦ ρ / 2 * ‖c y‖ ^ 2)
      (innerSL ℝ (ρ • constraintAdjoint c x (c x))) x := by
    have hns := ((hasStrictFDerivAt_norm_sq (c x)).hasFDerivAt.comp x
      (hc x).hasFDerivAt).const_mul (ρ / 2)
    refine hns.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
      inner_constraintAdjoint_left]
    ring
  have hsum := hf'.add hc_norm
  have hlin : innerSL ℝ (∇ f x) + innerSL ℝ (ρ • constraintAdjoint c x (c x)) =
      innerSL ℝ (∇ f x + ρ • constraintAdjoint c x (c x)) := by
    ext v
    simp only [add_apply, innerSL_apply_apply, inner_add_left]
  rw [hlin] at hsum
  exact hsum

/-- Explicit formula `∇Q_ρ(x) = ∇f(x) + ρ ∇c(x) c(x)`. -/
theorem gradient_quadPenalty {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c) (ρ : ℝ) (x : PrimalSpace n) :
    ∇ (quadPenalty f c ρ) x = ∇ f x + ρ • constraintAdjoint c x (c x) :=
  (hasGradientAt_quadPenalty hf hc ρ x).gradient

/-- Differentiability of `Q_ρ` on `ℝ^n` when `f` and `c` are differentiable. -/
theorem differentiable_quadPenalty {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c) (ρ : ℝ) :
    Differentiable ℝ (quadPenalty f c ρ) :=
  fun x ↦ (hasGradientAt_quadPenalty hf hc ρ x).differentiableAt

/-- Under `HasBoundedSmoothComponents`, the constraint mapping `c` is `G`-Lipschitz on `ℝ^n`. -/
theorem norm_c_sub_le_of_hasBoundedSmoothComponents {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) :
    ∀ x y : PrimalSpace n, ‖c x - c y‖ ≤ G * ‖x - y‖ := by
  intro x y
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hAss.diff_c z) ?_
    (Set.mem_univ y) (Set.mem_univ x)
  intro z _
  rw [← norm_constraintAdjoint]
  exact hAss.bound_adj_c z

/-- Lipschitz gradient inequality for `Q_ρ` (Lemma C.1):
for `0 < ρ₀ ≤ ρ`, `‖∇Q_ρ(x) - ∇Q_ρ(y)‖ ≤ L_ρ ‖x - y‖` with `L_ρ = ρ (ρ₀⁻¹ L_f + G² + C L_c)`. -/
theorem norm_grad_quadPenalty_sub_le {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G ρ₀ ρ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) :
    ∀ x y : PrimalSpace n,
      ‖∇ (quadPenalty f c ρ) x - ∇ (quadPenalty f c ρ) y‖ ≤
        penaltySmoothConst ρ ρ₀ L_f G C L_c * ‖x - y‖ := by
  intro x y
  have hρ_nonneg : 0 ≤ ρ := (lt_of_lt_of_le hρ₀ hρ).le
  rw [gradient_quadPenalty hAss.diff_f hAss.diff_c ρ x,
    gradient_quadPenalty hAss.diff_f hAss.diff_c ρ y]
  have hdecomp : (∇ f x + ρ • constraintAdjoint c x (c x)) -
      (∇ f y + ρ • constraintAdjoint c y (c y)) =
      (∇ f x - ∇ f y) + ρ • (constraintAdjoint c x (c x - c y) +
        (constraintAdjoint c x - constraintAdjoint c y) (c y)) := by
    simp only [map_sub, sub_apply, smul_add, smul_sub]
    abel
  rw [hdecomp]
  have h1 : ‖∇ f x - ∇ f y‖ ≤ ρ * (ρ₀⁻¹ * L_f) * ‖x - y‖ := by
    have hLf := hAss.lip_grad_f x y
    have hfac : L_f ≤ ρ * (ρ₀⁻¹ * L_f) := by
      have : L_f = ρ₀ * (ρ₀⁻¹ * L_f) := by field_simp
      conv_lhs => rw [this]
      exact mul_le_mul_of_nonneg_right hρ (mul_nonneg (inv_nonneg.mpr hρ₀.le) hAss.nonneg_Lf)
    exact hLf.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))
  have h2 : ‖constraintAdjoint c x (c x - c y)‖ ≤ G ^ 2 * ‖x - y‖ := by
    calc
      ‖constraintAdjoint c x (c x - c y)‖
        ≤ ‖constraintAdjoint c x‖ * ‖c x - c y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ G * (G * ‖x - y‖) := mul_le_mul (hAss.bound_adj_c x)
          (norm_c_sub_le_of_hasBoundedSmoothComponents hAss x y) (norm_nonneg _) hAss.pos_G.le
      _ = G ^ 2 * ‖x - y‖ := by ring
  have h3 : ‖(constraintAdjoint c x - constraintAdjoint c y) (c y)‖ ≤ C * L_c * ‖x - y‖ := by
    calc
      ‖(constraintAdjoint c x - constraintAdjoint c y) (c y)‖
        ≤ ‖constraintAdjoint c x - constraintAdjoint c y‖ * ‖c y‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L_c * ‖x - y‖) * C := mul_le_mul (hAss.lip_adj_c x y) (hAss.bound_c y)
            (norm_nonneg _) (mul_nonneg hAss.nonneg_Lc (norm_nonneg _))
      _ = C * L_c * ‖x - y‖ := by ring
  calc
    ‖(∇ f x - ∇ f y) + ρ • (constraintAdjoint c x (c x - c y) +
        (constraintAdjoint c x - constraintAdjoint c y) (c y))‖
      ≤ ‖∇ f x - ∇ f y‖ + ‖ρ • (constraintAdjoint c x (c x - c y) +
          (constraintAdjoint c x - constraintAdjoint c y) (c y))‖ := norm_add_le _ _
    _ ≤ ‖∇ f x - ∇ f y‖ + ρ * (‖constraintAdjoint c x (c x - c y)‖ +
          ‖(constraintAdjoint c x - constraintAdjoint c y) (c y)‖) := by
        rw [norm_smul, Real.norm_of_nonneg hρ_nonneg]
        gcongr
        exact norm_add_le _ _
    _ ≤ ρ * (ρ₀⁻¹ * L_f) * ‖x - y‖ + ρ * (G ^ 2 * ‖x - y‖ + C * L_c * ‖x - y‖) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hρ_nonneg)
    _ = penaltySmoothConst ρ ρ₀ L_f G C L_c * ‖x - y‖ := by
        rw [penaltySmoothConst_def, tildeL_def]
        ring

/-- **Lemma C.1**: for `0 < ρ₀ ≤ ρ`, `Q_ρ` has
`L_ρ`-Lipschitz continuous gradient on `ℝ^n` in the sense of `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_quadPenalty {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G ρ₀ ρ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) :
    TauCeti.HasLipschitzGrad (penaltySmoothConst ρ ρ₀ L_f G C L_c)
      (quadPenalty f c ρ) (∇ (quadPenalty f c ρ)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  have hL_nonneg : 0 ≤ penaltySmoothConst ρ ρ₀ L_f G C L_c := by
    rw [penaltySmoothConst_def, tildeL_def]
    have hρ_nonneg : 0 ≤ ρ := (lt_of_lt_of_le hρ₀ hρ).le
    have h1 : 0 ≤ ρ₀⁻¹ * L_f := mul_nonneg (inv_nonneg.mpr hρ₀.le) hAss.nonneg_Lf
    have h2 : 0 ≤ G ^ 2 := sq_nonneg G
    have h3 : 0 ≤ C * L_c := mul_nonneg hAss.pos_C.le hAss.nonneg_Lc
    positivity
  refine ⟨hL_nonneg, fun x ↦ ?_, norm_grad_quadPenalty_sub_le hAss hρ₀ hρ⟩
  rw [gradient_quadPenalty hAss.diff_f hAss.diff_c ρ x]
  exact hasGradientAt_quadPenalty hAss.diff_f hAss.diff_c ρ x

/-! ### KKT Inclusion (`Eq: the definition of u for analysis`) and `dom h` Invariance -/

/-- Every proximal update `mosspStepX h μ z G_est` stays in `dom h` (`h xNext ≠ ⊤`). -/
theorem apply_mosspStepX_ne_top {n : ℕ} {h : PrimalSpace n → EReal}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph h))
    {μ : ℝ} (hμ : 0 < μ) (z G_est : PrimalSpace n) :
    h (mosspStepX h μ z G_est) ≠ ⊤ := by
  rw [mosspStepX_apply, proxOp_def]
  exact TauCeti.apply_proximalMap_ne_top hprop hconv hlsc (Real.toNNReal_pos.mpr hμ) _

/-- Every step `k + 1` of a `mosspJointStep` trajectory stays in `dom h`. -/
theorem apply_mosspJointStep_fst_ne_top {n : ℕ} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph h))
    {μ : ℝ} (hμ : 0 < μ) (β : ℝ) (w : JointSpace n) (G_est : PrimalSpace n) :
    h (mosspJointStep h g μ β w G_est).fst ≠ ⊤ := by
  rw [mosspJointStep_fst]
  exact apply_mosspStepX_ne_top hprop hlsc hconv hμ w.snd G_est

private lemma norm_sub_prox_shift_div {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (z x_k G_est y : PrimalSpace n) :
    ‖(z - μ • G_est) - y‖ ^ 2 / (2 * μ) =
      ⟪G_est, y - x_k⟫ + ‖y - z‖ ^ 2 / (2 * μ) +
        (⟪G_est, x_k - z⟫ + μ / 2 * ‖G_est‖ ^ 2) := by
  have hrew : (z - μ • G_est) - y = -(y - z) - μ • G_est := by abel
  rw [hrew, norm_sub_sq_real, norm_neg, inner_neg_left, inner_smul_right, norm_smul,
    Real.norm_of_nonneg hμ.le]
  have h1 : ⟪G_est, y - z⟫ = ⟪G_est, y - x_k⟫ + ⟪G_est, x_k - z⟫ := by
    rw [← inner_add_right]
    congr 1
    abel
  have h2 : ⟪y - z, G_est⟫ = ⟪G_est, y - z⟫ := real_inner_comm _ _
  rw [h2, h1]
  field_simp
  ring

private lemma mosspStepX_argmin_strong_le {n : ℕ} {h : PrimalSpace n → EReal}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph h))
    {μ : ℝ} (hμ : 0 < μ) (z x_k G_est x : PrimalSpace n) :
    ((⟪G_est, mosspStepX h μ z G_est - x_k⟫ : ℝ) : EReal) + h (mosspStepX h μ z G_est) +
        ((‖mosspStepX h μ z G_est - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) +
        ((‖x - mosspStepX h μ z G_est‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
      ((⟪G_est, x - x_k⟫ : ℝ) : EReal) + h x + ((‖x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by
  by_cases hx_top : h x = ⊤
  · simp [hx_top]
  · set x' := mosspStepX h μ z G_est
    have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
    have hx'_eq : x' = TauCeti.proximalMap h μ.toNNReal (z - μ • G_est) := by
      rw [show x' = mosspStepX h μ z G_est from rfl, mosspStepX_apply, proxOp_def]
    have hprox := TauCeti.apply_proximalMap_add_add_le_apply_add
      hprop hconv hlsc hτ (z - μ • G_est) x
    rw [← hx'_eq, Real.coe_toNNReal μ hμ.le] at hprox
    have hx'_top : h x' ≠ ⊤ := apply_mosspStepX_ne_top hprop hlsc hconv hμ z G_est
    have hx'_bot : h x' ≠ ⊥ := hprop.ne_bot x'
    have hx_bot : h x ≠ ⊥ := hprop.ne_bot x
    have hprox_real : (h x').toReal + ‖(z - μ • G_est) - x'‖ ^ 2 / (2 * μ) +
        ‖x - x'‖ ^ 2 / (2 * μ) ≤
        (h x).toReal + ‖(z - μ • G_est) - x‖ ^ 2 / (2 * μ) := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add,
        EReal.coe_toReal hx'_top hx'_bot, EReal.coe_toReal hx_top hx_bot]
      exact hprox
    rw [norm_sub_prox_shift_div hμ z x_k G_est x',
      norm_sub_prox_shift_div hμ z x_k G_est x] at hprox_real
    have hreal : ⟪G_est, x' - x_k⟫ + (h x').toReal + ‖x' - z‖ ^ 2 / (2 * μ) +
        ‖x - x'‖ ^ 2 / (2 * μ) ≤
        ⟪G_est, x - x_k⟫ + (h x).toReal + ‖x - z‖ ^ 2 / (2 * μ) := by
      linarith
    rw [← EReal.coe_le_coe_iff] at hreal
    simpa only [EReal.coe_add, EReal.coe_toReal hx'_top hx'_bot,
      EReal.coe_toReal hx_top hx_bot] using hreal

/-- **Equation (18)** (`\label{Eq: The basic update of x}`, `sections/algorithm.tex:32-43`):
`mosspStepX h μ z G_est` minimizes `x ↦ ⟨G_est, x - x_k⟩ + h(x) + ‖x - z‖² / (2μ)`. -/
theorem mosspStepX_argmin_le {n : ℕ} {h : PrimalSpace n → EReal}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph h))
    {μ : ℝ} (hμ : 0 < μ) (z x_k G_est x : PrimalSpace n) :
    ((⟪G_est, mosspStepX h μ z G_est - x_k⟫ : ℝ) : EReal) + h (mosspStepX h μ z G_est) +
        ((‖mosspStepX h μ z G_est - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
      ((⟪G_est, x - x_k⟫ : ℝ) : EReal) + h x + ((‖x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by
  have hstrong := mosspStepX_argmin_strong_le hprop hlsc hconv hμ z x_k G_est x
  have hnn : (0 : EReal) ≤ ((‖x - mosspStepX h μ z G_est‖ ^ 2 / (2 * μ) : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  have hle : ((⟪G_est, mosspStepX h μ z G_est - x_k⟫ : ℝ) : EReal) + h (mosspStepX h μ z G_est) +
      ((‖mosspStepX h μ z G_est - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
      ((⟪G_est, mosspStepX h μ z G_est - x_k⟫ : ℝ) : EReal) + h (mosspStepX h μ z G_est) +
        ((‖mosspStepX h μ z G_est - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) +
        ((‖x - mosspStepX h μ z G_est‖ ^ 2 / (2 * μ) : ℝ) : EReal) :=
    le_add_of_nonneg_right hnn
  exact hle.trans hstrong

/-- Uniqueness of the **Equation (18)** minimizer: any
minimizer of `x ↦ ⟨G_est, x - x_k⟩ + h(x) + ‖x - z‖² / (2μ)` equals `mosspStepX h μ z G_est`. -/
theorem mosspStepX_eq_of_argmin {n : ℕ} {h : PrimalSpace n → EReal}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph h))
    {μ : ℝ} (hμ : 0 < μ) (z x_k G_est y : PrimalSpace n)
    (hy : ∀ x : PrimalSpace n,
      ((⟪G_est, y - x_k⟫ : ℝ) : EReal) + h y + ((‖y - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
        ((⟪G_est, x - x_k⟫ : ℝ) : EReal) + h x + ((‖x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal)) :
    y = mosspStepX h μ z G_est := by
  set x' := mosspStepX h μ z G_est
  have hx'_top : h x' ≠ ⊤ := apply_mosspStepX_ne_top hprop hlsc hconv hμ z G_est
  have hx'_bot : h x' ≠ ⊥ := hprop.ne_bot x'
  have hstrong := mosspStepX_argmin_strong_le hprop hlsc hconv hμ z x_k G_est y
  have hcomb := hstrong.trans (hy x')
  rw [show mosspStepX h μ z G_est = x' from rfl, ← EReal.coe_toReal hx'_top hx'_bot] at hcomb
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hcomb
  have hdiv_le : ‖y - x'‖ ^ 2 / (2 * μ) ≤ 0 := by linarith
  have hsq_le : ‖y - x'‖ ^ 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hdiv_le (by positivity : (0 : ℝ) ≤ 2 * μ)
    rwa [div_mul_cancel₀ _ (by positivity), zero_mul] at this
  have hnorm : ‖y - x'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (y - x')]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Unified KKT subdifferential inclusion (`\eqref{Eq: the definition of u for analysis}`):
`uNext ∈ ∇f(xNext) + ∇c(xNext)(ρ c(xNext)) + ∂h(xNext) - ∂g(prox_{μ g}(z))`. -/
theorem unifiedResidual_inKKTInclusionAt {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv_h : Convex ℝ (VariationalAnalysis.epigraph h)) (hconv_g : ConvexOn ℝ Set.univ g)
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c)
    {ρ μ : ℝ} (hμ : 0 < μ) (z G_est : PrimalSpace n) :
    InKKTInclusionAt f c h g (mosspStepX h μ z G_est) (proxOp μ (realToEReal g) z)
      (mosspUnifiedResidual f c g ρ μ z (mosspStepX h μ z G_est) G_est)
      (ρ • c (mosspStepX h μ z G_est)) := by
  let xNext := mosspStepX h μ z G_est
  let y_k := proxOp μ (realToEReal g) z
  let vh := μ⁻¹ • (z - xNext) - G_est
  let vg := μ⁻¹ • (z - y_k)
  have hvh_mem : vh ∈ generalSubdiff h xNext := by
    have hmem := proxOp_mem_generalSubdiff_of_convex hprop hconv_h hlsc hμ (z - μ • G_est)
    have hx_eq : proxOp μ h (z - μ • G_est) = xNext := (mosspStepX_apply h μ z G_est).symm
    have hvh_eq : μ⁻¹ • (z - μ • G_est - xNext) = vh := by
      rw [show z - μ • G_est - xNext = (z - xNext) - μ • G_est by abel,
        smul_sub, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
    rw [hx_eq, hvh_eq] at hmem
    exact hmem
  have hvg_mem : vg ∈ generalSubdiff (realToEReal g) y_k := by
    have hmem : μ⁻¹ • (z - proxOp μ (fun w ↦ (g w : EReal)) z) ∈
        generalSubdiff (fun w ↦ (g w : EReal)) (proxOp μ (fun w ↦ (g w : EReal)) z) :=
      proxOp_mem_generalSubdiff_of_convex (TauCeti.isProper_coe g)
        (realToEReal_convex_epigraph hconv_g) (realToEReal_lsc hconv_g) hμ z
    rwa [← realToEReal_eq g] at hmem
  rw [inKKTInclusionAt_def]
  refine ⟨vh, hvh_mem, vg, hvg_mem, ?_⟩
  rw [mosspUnifiedResidual_def, gradient_quadPenalty hf hc ρ, map_smul]
  dsimp only [xNext, y_k, vh, vg]
  simp only [smul_sub]
  abel

/-- KKT inclusion for the **MoSSP-P** residual `mosspPResidual` at every step `k`. -/
theorem mosspPResidual_inKKTInclusionAt {n m : ℕ} {Ω Ξ : Type*}
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv_h : Convex ℝ (VariationalAnalysis.epigraph h)) (hconv_g : ConvexOn ℝ Set.univ g)
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ k, 0 < μ k) (β : ℝ) (w₀ : JointSpace n)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    InKKTInclusionAt f c h g
      (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst
      (proxOp (μ k) (realToEReal g) (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd)
      (mosspPResidual f tf c h g ρ μ α β w₀ ξ k ω)
      (ρ k • c (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst) := by
  rw [mosspPResidual_def, mosspPIter_succ, mosspJointStep_fst]
  exact unifiedResidual_inKKTInclusionAt hprop hlsc hconv_h hconv_g hf hc (hμ k) _ _

/-- KKT inclusion for the **MoSSP-R** residual `mosspRResidual` at every step `k`. -/
theorem mosspRResidual_inKKTInclusionAt {n m b₀ : ℕ} {Ω Ξ : Type*}
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv_h : Convex ℝ (VariationalAnalysis.epigraph h)) (hconv_g : ConvexOn ℝ Set.univ g)
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ k, 0 < μ k) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    InKKTInclusionAt f c h g
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst
      (proxOp (μ k) (realToEReal g) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd)
      (mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ k ω)
      (ρ k • c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst) := by
  rw [mosspRResidual_def, mosspRIter_succ, mosspJointStep_fst]
  exact unifiedResidual_inKKTInclusionAt hprop hlsc hconv_h hconv_g hf hc (hμ k) _ _

/-! ### Lemma C.2: Approximate Sufficient Descent (Eq. (28)–(29)) -/

private lemma potentialVal_rho_mu_diff {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ_k ρ_next μ_k μ_next : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hρ_mono : ρ_k ≤ ρ_next) (hμ_next : 0 < μ_next) (hμ_anti : μ_next ≤ μ_k)
    (wNext : JointSpace n) :
    potentialVal f c h g ρ_next μ_next wNext - potentialVal f c h g ρ_k μ_k wNext ≤
      (ρ_next - ρ_k) / 2 * C ^ 2 + smoothingDrift μ_k μ_next C wNext := by
  rw [potentialVal_def, potentialVal_def, quadPenalty_apply, quadPenalty_apply]
  have hm : moreauEnv μ_k (realToEReal g) wNext.snd ≤
      moreauEnv μ_next (realToEReal g) wNext.snd :=
    moreauEnv_anti_mu hAss.convex_g hμ_next hμ_anti wNext.snd
  have hc_sq : ‖c wNext.fst‖ ^ 2 ≤ C ^ 2 := by
    have := hAss.bound_c wNext.fst
    nlinarith [norm_nonneg (c wNext.fst)]
  have hρ_term : (ρ_next - ρ_k) / 2 * ‖c wNext.fst‖ ^ 2 ≤ (ρ_next - ρ_k) / 2 * C ^ 2 :=
    mul_le_mul_of_nonneg_left hc_sq (div_nonneg (sub_nonneg.mpr hρ_mono) zero_le_two)
  have hμ_k : 0 < μ_k := lt_of_lt_of_le hμ_next hμ_anti
  have hinv_diff : ‖wNext.fst - wNext.snd‖ ^ 2 / (2 * μ_next) -
      ‖wNext.fst - wNext.snd‖ ^ 2 / (2 * μ_k) ≤
      smoothingDrift μ_k μ_next C wNext := by
    rw [smoothingDrift_def]
    have hcoeff : (2 * μ_next)⁻¹ - (2 * μ_k)⁻¹ ≤ |μ_k - μ_next| / (2 * μ_next ^ 2) := by
      have habs : |μ_k - μ_next| = μ_k - μ_next := abs_of_nonneg (sub_nonneg.mpr hμ_anti)
      rw [habs]
      have hsub : (2 * μ_next)⁻¹ - (2 * μ_k)⁻¹ = (μ_k - μ_next) / (2 * μ_k * μ_next) := by
        field_simp
      rw [hsub]
      refine div_le_div_of_nonneg_left (sub_nonneg.mpr hμ_anti) (by positivity) ?_
      have hsq : 2 * μ_next ^ 2 = 2 * μ_next * μ_next := by ring
      nlinarith
    have h1 : ‖wNext.fst - wNext.snd‖ ^ 2 / (2 * μ_next) -
        ‖wNext.fst - wNext.snd‖ ^ 2 / (2 * μ_k) =
        ((2 * μ_next)⁻¹ - (2 * μ_k)⁻¹) * ‖wNext.fst - wNext.snd‖ ^ 2 := by
      ring
    have h2 : ((2 * μ_next)⁻¹ - (2 * μ_k)⁻¹) * ‖wNext.fst - wNext.snd‖ ^ 2 ≤
        |μ_k - μ_next| / (2 * μ_next ^ 2) * ‖wNext.fst - wNext.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have h3 : |μ_k - μ_next| / (2 * μ_next ^ 2) * ‖wNext.fst - wNext.snd‖ ^ 2 ≤
        |μ_k - μ_next| / (2 * μ_next ^ 2) * (C ^ 2 + ‖wNext.fst - wNext.snd‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg C)) (by positivity)
    exact (h1.le.trans h2).trans h3
  linarith

private lemma potentialVal_z_step_diff {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {ρ_k μ_k β : ℝ} (hconv_g : ConvexOn ℝ Set.univ g) (hμ_k : 0 < μ_k) (hβ₀ : 0 < β)
    (w_k : JointSpace n) (G_est : PrimalSpace n) :
    let wNext := mosspJointStep h g μ_k β w_k G_est
    potentialVal f c h g ρ_k μ_k wNext -
        potentialVal f c h g ρ_k μ_k (mkJoint wNext.fst w_k.snd) ≤
      -(μ_k⁻¹ * (β⁻¹ - 1 / 2)) * ‖wNext.snd - w_k.snd‖ ^ 2 := by
  intro wNext
  have hτ : 0 < μ_k.toNNReal := Real.toNNReal_pos.mpr hμ_k
  have hm_conv : ConvexOn ℝ Set.univ (moreauEnv μ_k (realToEReal g)) := by
    rw [show moreauEnv μ_k (realToEReal g) =
        TauCeti.moreauEnvelope (fun x ↦ (g x : EReal)) μ_k.toNNReal from
      funext fun z ↦ by rw [moreauEnv_def, realToEReal_eq]]
    exact TauCeti.convexOn_moreauEnvelope (TauCeti.isProper_coe g)
      (realToEReal_convex_epigraph hconv_g) (realToEReal_lsc hconv_g) hτ
  let y_k := proxOp μ_k (realToEReal g) w_k.snd
  have hm_grad : HasFDerivAt (moreauEnv μ_k (realToEReal g))
      (innerSL ℝ (μ_k⁻¹ • (w_k.snd - y_k))) w_k.snd := by
    have hg := (TauCeti.hasGradientAt_moreauEnvelope (TauCeti.isProper_coe g)
      (realToEReal_convex_epigraph hconv_g) (realToEReal_lsc hconv_g) hτ w_k.snd).hasFDerivAt
    rw [Real.coe_toNNReal μ_k hμ_k.le] at hg
    rw [show moreauEnv μ_k (realToEReal g) =
        TauCeti.moreauEnvelope (fun x ↦ (g x : EReal)) μ_k.toNNReal from
      funext fun z ↦ by rw [moreauEnv_def, realToEReal_eq]]
    refine hg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [y_k, proxOp_def, realToEReal_eq, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
  have hm_le := hm_conv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ μ_k⁻¹ • (w_k.snd - y_k))
    hm_grad wNext.snd
  have hz_opt : y_k - wNext.fst = β⁻¹ • (w_k.snd - wNext.snd) := by
    have hz : wNext.snd = w_k.snd - β • (y_k - wNext.fst) := by
      dsimp [wNext, y_k]
      rw [mosspJointStep_snd, mosspJointStep_fst, mosspStepZ_apply]
    have hsmul : β • (y_k - wNext.fst) = w_k.snd - wNext.snd := by
      rw [hz]; abel
    rw [← hsmul, smul_smul, inv_mul_cancel₀ hβ₀.ne', one_smul]
  have hnorm_id : ‖wNext.fst - wNext.snd‖ ^ 2 - ‖wNext.fst - w_k.snd‖ ^ 2 =
      2 * ⟪w_k.snd - wNext.snd, wNext.fst - wNext.snd⟫ - ‖wNext.snd - w_k.snd‖ ^ 2 := by
    have hsq : ‖wNext.fst - w_k.snd‖ ^ 2 =
        ‖wNext.fst - wNext.snd‖ ^ 2 - 2 * ⟪wNext.fst - wNext.snd, w_k.snd - wNext.snd⟫ +
          ‖w_k.snd - wNext.snd‖ ^ 2 := by
      rw [show wNext.fst - w_k.snd = (wNext.fst - wNext.snd) - (w_k.snd - wNext.snd) by abel,
        norm_sub_sq_real]
    rw [hsq, real_inner_comm (wNext.fst - wNext.snd), norm_sub_rev wNext.snd w_k.snd]
    ring
  have hcombo : (‖wNext.fst - wNext.snd‖ ^ 2 - ‖wNext.fst - w_k.snd‖ ^ 2) / (2 * μ_k) -
      μ_k⁻¹ * ⟪w_k.snd - y_k, wNext.snd - w_k.snd⟫ =
      -(μ_k⁻¹ * (β⁻¹ - 1 / 2)) * ‖wNext.snd - w_k.snd‖ ^ 2 := by
    rw [hnorm_id]
    have hmul : ⟪w_k.snd - y_k, wNext.snd - w_k.snd⟫ =
        -⟪w_k.snd - wNext.snd, w_k.snd - y_k⟫ := by
      rw [show wNext.snd - w_k.snd = -(w_k.snd - wNext.snd) by abel, inner_neg_right,
        real_inner_comm]
    rw [hmul]
    have hsplit : (2 * ⟪w_k.snd - wNext.snd, wNext.fst - wNext.snd⟫ - ‖wNext.snd - w_k.snd‖ ^ 2) /
        (2 * μ_k) - μ_k⁻¹ * (-⟪w_k.snd - wNext.snd, w_k.snd - y_k⟫) =
        μ_k⁻¹ * ⟪w_k.snd - wNext.snd, (wNext.fst - wNext.snd) + (w_k.snd - y_k)⟫ -
          (2 * μ_k)⁻¹ * ‖wNext.snd - w_k.snd‖ ^ 2 := by
      rw [inner_add_right]
      field_simp
      ring
    rw [hsplit]
    have hvec : (wNext.fst - wNext.snd) + (w_k.snd - y_k) =
        (1 - β⁻¹) • (w_k.snd - wNext.snd) := by
      have : (wNext.fst - wNext.snd) + (w_k.snd - y_k) =
          (w_k.snd - wNext.snd) - (y_k - wNext.fst) := by abel
      rw [this, hz_opt, sub_smul, one_smul]
    rw [hvec, inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_rev w_k.snd wNext.snd]
    field_simp
    ring
  rw [potentialVal_def, potentialVal_def, mkJoint_fst, mkJoint_snd]
  have hm_sub : moreauEnv μ_k (realToEReal g) w_k.snd -
      moreauEnv μ_k (realToEReal g) wNext.snd ≤
      -μ_k⁻¹ * ⟪w_k.snd - y_k, wNext.snd - w_k.snd⟫ := by
    rw [real_inner_smul_left] at hm_le
    linarith
  have heq_goal : quadPenalty f c ρ_k wNext.fst + (h wNext.fst).toReal +
        ‖wNext.fst - wNext.snd‖ ^ 2 / (2 * μ_k) - moreauEnv μ_k (realToEReal g) wNext.snd -
        (quadPenalty f c ρ_k wNext.fst + (h wNext.fst).toReal +
          ‖wNext.fst - w_k.snd‖ ^ 2 / (2 * μ_k) - moreauEnv μ_k (realToEReal g) w_k.snd) =
      (‖wNext.fst - wNext.snd‖ ^ 2 - ‖wNext.fst - w_k.snd‖ ^ 2) / (2 * μ_k) +
        (moreauEnv μ_k (realToEReal g) w_k.snd - moreauEnv μ_k (realToEReal g) wNext.snd) := by
    ring
  linarith

private lemma potentialVal_x_step_diff {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ ρ_k μ_k β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {w_k : JointSpace n} (hw : h w_k.fst ≠ ⊤)
    (hρ₀ : 0 < ρ₀) (hρk : ρ₀ ≤ ρ_k) (hμ_k : 0 < μ_k) (G_est : PrimalSpace n) :
    let wNext := mosspJointStep h g μ_k β w_k G_est
    let e_k := G_est - ∇ (quadPenalty f c ρ_k) w_k.fst
    let L_k := penaltySmoothConst ρ_k ρ₀ L_f G C L_c
    potentialVal f c h g ρ_k μ_k (mkJoint wNext.fst w_k.snd) -
        potentialVal f c h g ρ_k μ_k w_k ≤
      -(((2 * μ_k)⁻¹ - L_k) / 2) * ‖wNext.fst - w_k.fst‖ ^ 2 + μ_k * ‖e_k‖ ^ 2 := by
  intro wNext e_k L_k
  have hτ : 0 < μ_k.toNNReal := Real.toNNReal_pos.mpr hμ_k
  let x' := wNext.fst
  let z := w_k.snd
  let x := w_k.fst
  have hx'_eq : x' = TauCeti.proximalMap h μ_k.toNNReal (z - μ_k • G_est) := by
    dsimp [x', wNext]
    rw [mosspJointStep_fst, mosspStepX_apply, proxOp_def]
  have hprox_ineq := TauCeti.apply_proximalMap_add_add_le_apply_add
    hAss.proper_h hAss.convex_h hAss.lsc_h hτ (z - μ_k • G_est) x
  rw [← hx'_eq, Real.coe_toNNReal μ_k hμ_k.le] at hprox_ineq
  have hx'_top : h x' ≠ ⊤ :=
    apply_mosspJointStep_fst_ne_top hAss.proper_h hAss.lsc_h hAss.convex_h hμ_k β w_k G_est
  have hx_top : h x ≠ ⊤ := hw
  have hx'_bot : h x' ≠ ⊥ := hAss.proper_h.ne_bot x'
  have hx_bot : h x ≠ ⊥ := hAss.proper_h.ne_bot x
  have hprox_real : (h x').toReal + ‖(z - μ_k • G_est) - x'‖ ^ 2 / (2 * μ_k) +
      ‖x - x'‖ ^ 2 / (2 * μ_k) ≤
      (h x).toReal + ‖(z - μ_k • G_est) - x‖ ^ 2 / (2 * μ_k) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add,
      EReal.coe_toReal hx'_top hx'_bot, EReal.coe_toReal hx_top hx_bot]
    exact hprox_ineq
  have hnorm_expand : (‖(z - μ_k • G_est) - x'‖ ^ 2 - ‖(z - μ_k • G_est) - x‖ ^ 2) / (2 * μ_k) =
      (‖x' - z‖ ^ 2 - ‖x - z‖ ^ 2) / (2 * μ_k) + ⟪G_est, x' - x⟫ := by
    have ha : (z - μ_k • G_est) - x' = -(x' - z) - μ_k • G_est := by abel
    have hb : (z - μ_k • G_est) - x = -(x - z) - μ_k • G_est := by abel
    rw [ha, hb, norm_sub_sq_real, norm_sub_sq_real, norm_neg, norm_neg, inner_neg_left,
      inner_neg_left, inner_smul_right, inner_smul_right]
    have hin : ⟪x' - z, G_est⟫ - ⟪x - z, G_est⟫ = ⟪G_est, x' - x⟫ := by
      rw [← inner_sub_left, real_inner_comm]
      congr 1
      abel
    have hin' := congr_arg (fun t ↦ 2 * μ_k * t) hin
    field_simp
    linarith
  have hh_ineq : (h x').toReal + ‖x' - z‖ ^ 2 / (2 * μ_k) -
      ((h x).toReal + ‖x - z‖ ^ 2 / (2 * μ_k)) ≤
      -⟪G_est, x' - x⟫ - ‖x' - x‖ ^ 2 / (2 * μ_k) := by
    rw [norm_sub_rev x x'] at hprox_real
    rw [sub_div, sub_div] at hnorm_expand
    linarith
  have hQ_smooth := (hasLipschitzGrad_quadPenalty hAss hρ₀ hρk).apply_le_add_inner_add_div_norm_sq
    x x'
  have hyoung : ⟪-e_k, x' - x⟫ ≤ (4 * μ_k)⁻¹ * ‖x' - x‖ ^ 2 + μ_k * ‖e_k‖ ^ 2 := by
    have hcs : ⟪-e_k, x' - x⟫ ≤ ‖e_k‖ * ‖x' - x‖ := by
      simpa [norm_neg] using real_inner_le_norm (-e_k) (x' - x)
    have hsq : 0 ≤ (‖x' - x‖ - 2 * μ_k * ‖e_k‖) ^ 2 := sq_nonneg _
    have hmul : (4 * μ_k) * (‖e_k‖ * ‖x' - x‖) ≤
        ‖x' - x‖ ^ 2 + (4 * μ_k) * (μ_k * ‖e_k‖ ^ 2) := by
      nlinarith
    have hdiv : (4 * μ_k) * ((4 * μ_k)⁻¹ * ‖x' - x‖ ^ 2 + μ_k * ‖e_k‖ ^ 2) =
        ‖x' - x‖ ^ 2 + (4 * μ_k) * (μ_k * ‖e_k‖ ^ 2) := by
      field_simp
    nlinarith
  have he_inner : ⟪∇ (quadPenalty f c ρ_k) x, x' - x⟫ - ⟪G_est, x' - x⟫ = ⟪-e_k, x' - x⟫ := by
    rw [← inner_sub_left]
    congr 1
    dsimp [e_k, x]
    abel
  have hcoeff : L_k / 2 * ‖x' - x‖ ^ 2 - ‖x' - x‖ ^ 2 / (2 * μ_k) + (4 * μ_k)⁻¹ * ‖x' - x‖ ^ 2 =
      -(((2 * μ_k)⁻¹ - L_k) / 2) * ‖x' - x‖ ^ 2 := by
    field_simp
    ring
  rw [potentialVal_def, potentialVal_def, mkJoint_fst, mkJoint_snd]
  dsimp [x', z, x, L_k] at hh_ineq hQ_smooth he_inner hcoeff ⊢
  linarith

/-- **Lemma C.2** (`\label{Lemma: approximate-sufficient-descent}`, Eq. (28)):
one-step potential descent inequality for `wNext = mosspJointStep h g μ_k β w_k G_est`. -/
theorem potentialVal_descent_step {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ ρ_k ρ_next μ_k μ_next β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {w_k : JointSpace n} (hw : h w_k.fst ≠ ⊤)
    (hρ₀ : 0 < ρ₀) (hρk : ρ₀ ≤ ρ_k) (hρ_mono : ρ_k ≤ ρ_next)
    (hμ_next : 0 < μ_next) (hμ_anti : μ_next ≤ μ_k)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (G_est : PrimalSpace n) :
    potentialVal f c h g ρ_next μ_next (mosspJointStep h g μ_k β w_k G_est) ≤
      potentialVal f c h g ρ_k μ_k w_k -
        (((2 * μ_k)⁻¹ - penaltySmoothConst ρ_k ρ₀ L_f G C L_c) / 2) *
          ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2 +
        (ρ_next - ρ_k) / 2 * C ^ 2 +
        smoothingDrift μ_k μ_next C (mosspJointStep h g μ_k β w_k G_est) +
        μ_k * ‖G_est - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2 := by
  have hμ_k : 0 < μ_k := lt_of_lt_of_le hμ_next hμ_anti
  set wNext := mosspJointStep h g μ_k β w_k G_est
  set L_k := penaltySmoothConst ρ_k ρ₀ L_f G C L_c
  have h1 := potentialVal_rho_mu_diff (f := f) (c := c) (h := h) hAss hρ_mono hμ_next hμ_anti wNext
  have h2 := potentialVal_z_step_diff (f := f) (c := c) (h := h)
    hAss.convex_g hμ_k hβ₀ w_k G_est (ρ_k := ρ_k)
  have h3 := potentialVal_x_step_diff hAss hw hρ₀ hρk hμ_k (β := β) G_est
  dsimp only at h2 h3
  have hL_nonneg : 0 ≤ L_k :=
    (hasLipschitzGrad_quadPenalty hAss hρ₀ hρk).nonneg
  have hβ_cmp : ((2 * μ_k)⁻¹ - L_k) / 2 ≤ μ_k⁻¹ * (β⁻¹ - 1 / 2) := by
    have hinv_β : (1 : ℝ) ≤ β⁻¹ := by rw [← one_div, le_div_iff₀ hβ₀, one_mul]; exact hβ₁
    have hmid : (2 * μ_k)⁻¹ - L_k ≤ μ_k⁻¹ * (2 * β⁻¹ - 1) := by
      have : (2 * μ_k)⁻¹ ≤ μ_k⁻¹ * (2 * β⁻¹ - 1) := by
        have hpos : 0 < μ_k⁻¹ := inv_pos.mpr hμ_k
        nlinarith [show (2 * μ_k)⁻¹ = μ_k⁻¹ * (1 / 2) by field_simp]
      linarith
    linarith
  have h2' : potentialVal f c h g ρ_k μ_k wNext -
      potentialVal f c h g ρ_k μ_k (mkJoint wNext.fst w_k.snd) ≤
      -(((2 * μ_k)⁻¹ - L_k) / 2) * ‖wNext.snd - w_k.snd‖ ^ 2 := by
    refine h2.trans ?_
    nlinarith [sq_nonneg ‖wNext.snd - w_k.snd‖]
  have hnorm := norm_sub_joint_sq wNext w_k
  have hmul : (((2 * μ_k)⁻¹ - L_k) / 2) * ‖wNext - w_k‖ ^ 2 =
      (((2 * μ_k)⁻¹ - L_k) / 2) * ‖wNext.fst - w_k.fst‖ ^ 2 +
        (((2 * μ_k)⁻¹ - L_k) / 2) * ‖wNext.snd - w_k.snd‖ ^ 2 := by
    rw [hnorm, mul_add]
  linarith

/-- **Lemma C.2** (`\label{Lemma: approximate-sufficient-descent}`, Eq. (29)):
rearranged step-size squared norm bound in terms of potential drop, penalty/smoothing drift, and
gradient estimation error. -/
theorem norm_jointStep_sub_sq_le {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ ρ_k ρ_next μ_k μ_next β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {w_k : JointSpace n} (hw : h w_k.fst ≠ ⊤)
    (hρ₀ : 0 < ρ₀) (hρk : ρ₀ ≤ ρ_k) (hρ_mono : ρ_k ≤ ρ_next)
    (hμ_next : 0 < μ_next) (hμ_anti : μ_next ≤ μ_k)
    (hμL : μ_k * penaltySmoothConst ρ_k ρ₀ L_f G C L_c ≤ 1 / 4)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (G_est : PrimalSpace n) :
    ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2 ≤
      4 * μ_k / (1 - 2 * μ_k * penaltySmoothConst ρ_k ρ₀ L_f G C L_c) *
        (potentialVal f c h g ρ_k μ_k w_k -
          potentialVal f c h g ρ_next μ_next (mosspJointStep h g μ_k β w_k G_est) +
          smoothingDrift μ_k μ_next C (mosspJointStep h g μ_k β w_k G_est) +
          (ρ_next - ρ_k) / 2 * C ^ 2 +
          μ_k * ‖G_est - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2) := by
  have hμ_k : 0 < μ_k := lt_of_lt_of_le hμ_next hμ_anti
  set L_k := penaltySmoothConst ρ_k ρ₀ L_f G C L_c
  have hden : 0 < 1 - 2 * μ_k * L_k := by linarith
  have hdesc := potentialVal_descent_step hAss hw hρ₀ hρk hρ_mono hμ_next hμ_anti hβ₀ hβ₁ G_est
  have hcoeff : ((2 * μ_k)⁻¹ - L_k) / 2 = (1 - 2 * μ_k * L_k) / (4 * μ_k) := by
    field_simp
    ring
  rw [hcoeff] at hdesc
  have hmul : (1 - 2 * μ_k * L_k) / (4 * μ_k) *
      ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2 ≤
      potentialVal f c h g ρ_k μ_k w_k -
        potentialVal f c h g ρ_next μ_next (mosspJointStep h g μ_k β w_k G_est) +
        smoothingDrift μ_k μ_next C (mosspJointStep h g μ_k β w_k G_est) +
        (ρ_next - ρ_k) / 2 * C ^ 2 +
        μ_k * ‖G_est - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2 := by
    linarith
  have hpos : 0 < (1 - 2 * μ_k * L_k) / (4 * μ_k) := by positivity
  have hcancel : 4 * μ_k / (1 - 2 * μ_k * L_k) * ((1 - 2 * μ_k * L_k) / (4 * μ_k)) = 1 := by
    have hden_ne : 1 - 2 * μ_k * L_k ≠ 0 := hden.ne'
    have hμ_ne : μ_k ≠ 0 := hμ_k.ne'
    field_simp
    rw [mul_comm μ_k 2, div_self hden_ne]
  calc
    ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2
      = (4 * μ_k / (1 - 2 * μ_k * L_k)) *
          ((1 - 2 * μ_k * L_k) / (4 * μ_k) *
            ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2) := by
          rw [← mul_assoc, hcancel, one_mul]
    _ ≤ 4 * μ_k / (1 - 2 * μ_k * L_k) * _ :=
          mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Simplified Eq. (29) using `1 - 2 μ_k L_{ρ_k} ≥ 1 / 2`:
`‖w^{k+1} - w^k‖² ≤ 8 μ_k (...)`. -/
theorem norm_jointStep_sub_sq_le_eight_mul {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ ρ_k ρ_next μ_k μ_next β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {w_k : JointSpace n} (hw : h w_k.fst ≠ ⊤)
    (hρ₀ : 0 < ρ₀) (hρk : ρ₀ ≤ ρ_k) (hρ_mono : ρ_k ≤ ρ_next)
    (hμ_next : 0 < μ_next) (hμ_anti : μ_next ≤ μ_k)
    (hμL : μ_k * penaltySmoothConst ρ_k ρ₀ L_f G C L_c ≤ 1 / 4)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (G_est : PrimalSpace n) :
    ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2 ≤
      8 * μ_k *
        (potentialVal f c h g ρ_k μ_k w_k -
          potentialVal f c h g ρ_next μ_next (mosspJointStep h g μ_k β w_k G_est) +
          smoothingDrift μ_k μ_next C (mosspJointStep h g μ_k β w_k G_est) +
          (ρ_next - ρ_k) / 2 * C ^ 2 +
          μ_k * ‖G_est - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2) := by
  have hμ_k : 0 < μ_k := lt_of_lt_of_le hμ_next hμ_anti
  set L_k := penaltySmoothConst ρ_k ρ₀ L_f G C L_c
  have hden : 1 / 2 ≤ 1 - 2 * μ_k * L_k := by linarith
  have hbound := norm_jointStep_sub_sq_le hAss hw hρ₀ hρk hρ_mono hμ_next hμ_anti hμL hβ₀ hβ₁ G_est
  have hrhs_nonneg : 0 ≤ potentialVal f c h g ρ_k μ_k w_k -
      potentialVal f c h g ρ_next μ_next (mosspJointStep h g μ_k β w_k G_est) +
      smoothingDrift μ_k μ_next C (mosspJointStep h g μ_k β w_k G_est) +
      (ρ_next - ρ_k) / 2 * C ^ 2 +
      μ_k * ‖G_est - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2 := by
    have hcoeff_pos : 0 < 4 * μ_k / (1 - 2 * μ_k * L_k) := by positivity
    nlinarith [sq_nonneg ‖mosspJointStep h g μ_k β w_k G_est - w_k‖]
  have hcoeff_le : 4 * μ_k / (1 - 2 * μ_k * L_k) ≤ 8 * μ_k := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hden (by linarith : 0 ≤ 8 * μ_k)]
  exact hbound.trans (mul_le_mul_of_nonneg_right hcoeff_le hrhs_nonneg)

/-! ### Lemma C.3: One-Step Criticality Measure Bound (Eq. (30)–(31)) -/

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b d : E) :
    ‖a + b + d‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + d‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : ‖a + b + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖d‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a + b + d), norm_nonneg a, norm_nonneg b, norm_nonneg d])
      h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖a‖ - ‖d‖)]

/-- **Lemma C.3** (`\label{Lemma: criticality-stationarity-measure}`, Eq. (30)):
pointwise bound on `‖u^{k+1}‖²` in terms of `‖e^k‖²` and `‖w^{k+1} - w^k‖²`. -/
theorem norm_unifiedResidual_sq_le {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ ρ_k μ_k β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hρ₀ : 0 < ρ₀) (hρk : ρ₀ ≤ ρ_k) (hβ : β ≠ 0)
    (w_k : JointSpace n) (G_est : PrimalSpace n) :
    ‖mosspUnifiedResidual f c g ρ_k μ_k w_k.snd (mosspJointStep h g μ_k β w_k G_est).fst
        G_est‖ ^ 2 ≤
      3 * ‖G_est - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2 +
        3 * (penaltySmoothConst ρ_k ρ₀ L_f G C L_c ^ 2 + (μ_k * β)⁻¹ ^ 2) *
          ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2 := by
  set wNext := mosspJointStep h g μ_k β w_k G_est
  set e_k := G_est - ∇ (quadPenalty f c ρ_k) w_k.fst
  set L_k := penaltySmoothConst ρ_k ρ₀ L_f G C L_c
  have hz_opt : proxOp μ_k (realToEReal g) w_k.snd - wNext.fst = β⁻¹ • (w_k.snd - wNext.snd) := by
    have hz : wNext.snd = w_k.snd - β • (proxOp μ_k (realToEReal g) w_k.snd - wNext.fst) := by
      dsimp [wNext]
      rw [mosspJointStep_snd, mosspJointStep_fst, mosspStepZ_apply]
    have hsmul : β • (proxOp μ_k (realToEReal g) w_k.snd - wNext.fst) = w_k.snd - wNext.snd := by
      rw [hz]; abel
    rw [← hsmul, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have hu_eq : mosspUnifiedResidual f c g ρ_k μ_k w_k.snd wNext.fst G_est =
      -e_k + (∇ (quadPenalty f c ρ_k) wNext.fst - ∇ (quadPenalty f c ρ_k) w_k.fst) +
        (μ_k * β)⁻¹ • (w_k.snd - wNext.snd) := by
    rw [mosspUnifiedResidual_def, hz_opt, smul_smul]
    have hinv : μ_k⁻¹ * β⁻¹ = (μ_k * β)⁻¹ := by rw [mul_inv_rev, mul_comm]
    rw [hinv]
    dsimp [e_k]
    abel
  rw [hu_eq]
  have h3 := norm_add_three_sq_le (-e_k)
    (∇ (quadPenalty f c ρ_k) wNext.fst - ∇ (quadPenalty f c ρ_k) w_k.fst)
    ((μ_k * β)⁻¹ • (w_k.snd - wNext.snd))
  have hgrad : ‖∇ (quadPenalty f c ρ_k) wNext.fst - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2 ≤
      L_k ^ 2 * ‖wNext.fst - w_k.fst‖ ^ 2 := by
    have hlip := norm_grad_quadPenalty_sub_le hAss hρ₀ hρk wNext.fst w_k.fst
    have hdiff_nn :
        0 ≤ ‖∇ (quadPenalty f c ρ_k) wNext.fst - ∇ (quadPenalty f c ρ_k) w_k.fst‖ :=
      norm_nonneg _
    have hL_nn : 0 ≤ L_k := (hasLipschitzGrad_quadPenalty hAss hρ₀ hρk).nonneg
    have hsq := sq_le_sq' (by linarith [mul_nonneg hL_nn (norm_nonneg (wNext.fst - w_k.fst))]) hlip
    simpa [mul_pow] using hsq
  have hz_sq : ‖(μ_k * β)⁻¹ • (w_k.snd - wNext.snd)‖ ^ 2 =
      (μ_k * β)⁻¹ ^ 2 * ‖wNext.snd - w_k.snd‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
  have hnorm_w := norm_sub_joint_sq wNext w_k
  rw [norm_neg] at h3
  rw [hnorm_w]
  nlinarith [sq_nonneg L_k, sq_nonneg (μ_k * β)⁻¹]

/-- **Lemma C.3** (`\label{Lemma: criticality-stationarity-measure}`, Eq. (31)):
pointwise bound on `max ‖u^{k+1}‖² ‖x^{k+1} - prox_{μ_k g}(z^k)‖²`. -/
theorem max_norm_unifiedResidual_sq_le {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ ρ_k μ_k β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hρ₀ : 0 < ρ₀) (hρk : ρ₀ ≤ ρ_k) (hβ : β ≠ 0)
    (w_k : JointSpace n) (G_est : PrimalSpace n) :
    max (‖mosspUnifiedResidual f c g ρ_k μ_k w_k.snd
          (mosspJointStep h g μ_k β w_k G_est).fst G_est‖ ^ 2)
        (‖(mosspJointStep h g μ_k β w_k G_est).fst -
          proxOp μ_k (realToEReal g) w_k.snd‖ ^ 2) ≤
      3 * ‖G_est - ∇ (quadPenalty f c ρ_k) w_k.fst‖ ^ 2 +
        (3 * (penaltySmoothConst ρ_k ρ₀ L_f G C L_c ^ 2 + (μ_k * β)⁻¹ ^ 2) + β⁻¹ ^ 2) *
          ‖mosspJointStep h g μ_k β w_k G_est - w_k‖ ^ 2 := by
  set wNext := mosspJointStep h g μ_k β w_k G_est
  have hu := norm_unifiedResidual_sq_le (μ_k := μ_k) hAss hρ₀ hρk hβ w_k G_est
  have hz_opt : wNext.fst - proxOp μ_k (realToEReal g) w_k.snd =
      β⁻¹ • (wNext.snd - w_k.snd) := by
    have hz : wNext.snd = w_k.snd - β • (proxOp μ_k (realToEReal g) w_k.snd - wNext.fst) := by
      dsimp [wNext]
      rw [mosspJointStep_snd, mosspJointStep_fst, mosspStepZ_apply]
    have hsmul : β • (wNext.fst - proxOp μ_k (realToEReal g) w_k.snd) = wNext.snd - w_k.snd := by
      rw [hz, smul_sub, smul_sub]
      abel
    rw [← hsmul, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have hprox_sq : ‖wNext.fst - proxOp μ_k (realToEReal g) w_k.snd‖ ^ 2 ≤
      β⁻¹ ^ 2 * ‖wNext - w_k‖ ^ 2 := by
    rw [hz_opt, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_joint_sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have hmax_le : max (‖mosspUnifiedResidual f c g ρ_k μ_k w_k.snd wNext.fst G_est‖ ^ 2)
        (‖wNext.fst - proxOp μ_k (realToEReal g) w_k.snd‖ ^ 2) ≤
      ‖mosspUnifiedResidual f c g ρ_k μ_k w_k.snd wNext.fst G_est‖ ^ 2 +
        ‖wNext.fst - proxOp μ_k (realToEReal g) w_k.snd‖ ^ 2 :=
    max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
  linarith

/-! ### Lemma C.4: Infeasible Stationarity and Constraint Violation Bounds (Eq. (32)–(33)) -/

/-- Pointwise infeasible-stationarity bound at a KKT inclusion triple `(xNext, y, uNext)` with
multiplier `ρ c(xNext)` (`ρ > 0`): `‖∇c(xNext) c(xNext)‖² ≤ 2 ‖uNext‖² / ρ² + 18 G² / ρ²`. -/
theorem norm_constraintAdjoint_self_sq_le {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hρ : 0 < ρ) {xNext y uNext : PrimalSpace n}
    (hKKT : InKKTInclusionAt f c h g xNext y uNext (ρ • c xNext)) :
    ‖constraintAdjoint c xNext (c xNext)‖ ^ 2 ≤
      2 * ‖uNext‖ ^ 2 / ρ ^ 2 + 18 * G ^ 2 / ρ ^ 2 := by
  rw [inKKTInclusionAt_def] at hKKT
  rcases hKKT with ⟨vh, hvh, vg, hvg, hu⟩
  have hadj_eq : ρ • constraintAdjoint c xNext (c xNext) =
      uNext - ∇ f xNext - vh + vg := by
    rw [map_smul] at hu
    rw [hu]
    abel
  have hnorm_smul : ‖constraintAdjoint c xNext (c xNext)‖ =
      ρ⁻¹ * ‖ρ • constraintAdjoint c xNext (c xNext)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, inv_mul_cancel_left₀ hρ.ne']
  have hnorm_le : ‖constraintAdjoint c xNext (c xNext)‖ ≤ ρ⁻¹ * (‖uNext‖ + 3 * G) := by
    rw [hnorm_smul, hadj_eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ.le)
    have h1 := (norm_add_le (uNext - ∇ f xNext - vh) vg).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    have h2 : ‖∇ f xNext‖ ≤ G := hAss.bound_grad_f xNext
    have h3 : ‖vh‖ ≤ G := hAss.bound_subdiff_h xNext vh hvh
    have h4 : ‖vg‖ ≤ G := hAss.bound_subdiff_g y vg hvg
    linarith
  have hsq := sq_le_sq'
    (by linarith [norm_nonneg (constraintAdjoint c xNext (c xNext)), inv_nonneg.mpr hρ.le,
      norm_nonneg uNext, hAss.pos_G]) hnorm_le
  have htwo : (ρ⁻¹ * (‖uNext‖ + 3 * G)) ^ 2 ≤ 2 * ‖uNext‖ ^ 2 / ρ ^ 2 + 18 * G ^ 2 / ρ ^ 2 := by
    have hnonneg : 0 ≤ (‖uNext‖ - 3 * G) ^ 2 := sq_nonneg _
    have hmul : (‖uNext‖ + 3 * G) ^ 2 ≤ 2 * ‖uNext‖ ^ 2 + 18 * G ^ 2 := by nlinarith
    have hdiv : (ρ⁻¹ * (‖uNext‖ + 3 * G)) ^ 2 = (‖uNext‖ + 3 * G) ^ 2 / ρ ^ 2 := by
      field_simp
    rw [hdiv, ← add_div]
    exact div_le_div_of_nonneg_right hmul (sq_nonneg ρ)
  exact hsq.trans htwo

/-- **Lemma C.4** (`\label{Lemma: the error bound of infeasible stationarity and kkt conditions}`,
Eq. (32)), deterministic finite-average form. -/
theorem avg_norm_constraintAdjoint_self_sq_le {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ : ℕ → ℝ} {xSeq ySeq uSeq : ℕ → PrimalSpace n} {K : ℕ} (hK : 0 < K)
    (hρ : ∀ k < K, 0 < ρ k)
    (hKKT : ∀ k < K, InKKTInclusionAt f c h g (xSeq (k + 1)) (ySeq k) (uSeq k)
      (ρ k • c (xSeq (k + 1)))) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ‖constraintAdjoint c (xSeq (k + 1)) (c (xSeq (k + 1)))‖ ^ 2 ≤
      2 / (minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K, ‖uSeq k‖ ^ 2 +
        18 * G ^ 2 / minPenalty ρ K ^ 2 := by
  have hρ_min_pos : 0 < minPenalty ρ K := by
    simp only [minPenalty_def, hK, ↓reduceDIte]
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf'
      (Finset.nonempty_range_iff.mpr hK.ne') ρ
    rw [hk₀_eq]
    exact hρ k₀ (Finset.mem_range.mp hk₀)
  have hsum : ∑ k ∈ Finset.range K, ‖constraintAdjoint c (xSeq (k + 1)) (c (xSeq (k + 1)))‖ ^ 2 ≤
      ∑ k ∈ Finset.range K, (2 * ‖uSeq k‖ ^ 2 / minPenalty ρ K ^ 2 +
        18 * G ^ 2 / minPenalty ρ K ^ 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hpt := norm_constraintAdjoint_self_sq_le hAss (hρ k hk_lt) (hKKT k hk_lt)
    have hρ_le : minPenalty ρ K ^ 2 ≤ ρ k ^ 2 := by
      have hm := minPenalty_le_of_lt (ρ := ρ) hk_lt
      nlinarith [hρ_min_pos]
    have hdiv1 : 2 * ‖uSeq k‖ ^ 2 / ρ k ^ 2 ≤ 2 * ‖uSeq k‖ ^ 2 / minPenalty ρ K ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hρ_min_pos) hρ_le
    have hdiv2 : 18 * G ^ 2 / ρ k ^ 2 ≤ 18 * G ^ 2 / minPenalty ρ K ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hρ_min_pos) hρ_le
    exact hpt.trans (add_le_add hdiv1 hdiv2)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hrhs : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (2 * ‖uSeq k‖ ^ 2 / minPenalty ρ K ^ 2 +
      18 * G ^ 2 / minPenalty ρ K ^ 2) =
      2 / (minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K, ‖uSeq k‖ ^ 2 +
        18 * G ^ 2 / minPenalty ρ K ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
      ← Finset.mul_sum]
    field_simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)).trans_eq hrhs

/-- **Lemma C.4** (`\label{Lemma: the error bound of infeasible stationarity and kkt conditions}`,
Eq. (33)), deterministic finite-average feasibility bound under `IsNonsingularDetSeq`. -/
theorem avg_norm_c_sq_le {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G δ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ : ℕ → ℝ} {xSeq ySeq uSeq : ℕ → PrimalSpace n} {K : ℕ} (hK : 0 < K)
    (hρ : ∀ k < K, 0 < ρ k)
    (hns : IsNonsingularDetSeq c xSeq δ)
    (hKKT : ∀ k < K, InKKTInclusionAt f c h g (xSeq (k + 1)) (ySeq k) (uSeq k)
      (ρ k • c (xSeq (k + 1)))) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ‖c (xSeq (k + 1))‖ ^ 2 ≤
      2 / (minPenalty ρ K ^ 2 * δ ^ 2 * K) * ∑ k ∈ Finset.range K, ‖uSeq k‖ ^ 2 +
        18 * G ^ 2 / (δ ^ 2 * minPenalty ρ K ^ 2) := by
  obtain ⟨hδ, hns_k_all⟩ := (isNonsingularDetSeq_def c xSeq δ).mp hns
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum_c : ∑ k ∈ Finset.range K, ‖c (xSeq (k + 1))‖ ^ 2 ≤
      δ⁻¹ ^ 2 *
        ∑ k ∈ Finset.range K, ‖constraintAdjoint c (xSeq (k + 1)) (c (xSeq (k + 1)))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hns_k := hns_k_all (k + 1)
    have hadj_nn : 0 ≤ ‖constraintAdjoint c (xSeq (k + 1)) (c (xSeq (k + 1)))‖ := norm_nonneg _
    have hc_nn : 0 ≤ δ * ‖c (xSeq (k + 1))‖ := mul_nonneg hδ.le (norm_nonneg _)
    have hsq := sq_le_sq' (by linarith) hns_k
    rw [mul_pow] at hsq
    have hle : ‖c (xSeq (k + 1))‖ ^ 2 ≤
        δ⁻¹ ^ 2 * ‖constraintAdjoint c (xSeq (k + 1)) (c (xSeq (k + 1)))‖ ^ 2 := by
      have hdiv : ‖c (xSeq (k + 1))‖ ^ 2 = δ⁻¹ ^ 2 * (δ ^ 2 * ‖c (xSeq (k + 1))‖ ^ 2) := by
        field_simp
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    exact hle
  have hadj := avg_norm_constraintAdjoint_self_sq_le hAss hK hρ hKKT
  calc
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ‖c (xSeq (k + 1))‖ ^ 2
      ≤ δ⁻¹ ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          ‖constraintAdjoint c (xSeq (k + 1)) (c (xSeq (k + 1)))‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_c (inv_nonneg.mpr hK_pos.le)
        rwa [mul_left_comm] at hmul
    _ ≤ δ⁻¹ ^ 2 * (2 / (minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K, ‖uSeq k‖ ^ 2 +
          18 * G ^ 2 / minPenalty ρ K ^ 2) :=
        mul_le_mul_of_nonneg_left hadj (sq_nonneg _)
    _ = 2 / (minPenalty ρ K ^ 2 * δ ^ 2 * K) * ∑ k ∈ Finset.range K, ‖uSeq k‖ ^ 2 +
          18 * G ^ 2 / (δ ^ 2 * minPenalty ρ K ^ 2) := by
        field_simp

/-- **Lemma C.4**, Bochner expectation form for infeasible stationarity. -/
theorem avg_expected_norm_constraintAdjoint_self_sq_le {n m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ : ℕ → ℝ} {xSeq ySeq uSeq : ℕ → Ω → PrimalSpace n} {K : ℕ} (hK : 0 < K)
    (hρ : ∀ k < K, 0 < ρ k)
    (hIntAdj : ∀ k < K,
      Integrable (fun ω ↦ ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖uSeq k ω‖ ^ 2) P)
    (hKKT : ∀ k < K, ∀ᵐ ω ∂P, InKKTInclusionAt f c h g (xSeq (k + 1) ω) (ySeq k ω) (uSeq k ω)
      (ρ k • c (xSeq (k + 1) ω))) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2 ∂P ≤
      2 / (minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K, ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P +
        18 * G ^ 2 / minPenalty ρ K ^ 2 := by
  have hρ_min_pos : 0 < minPenalty ρ K := by
    simp only [minPenalty_def, hK, ↓reduceDIte]
    obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf'
      (Finset.nonempty_range_iff.mpr hK.ne') ρ
    rw [hk₀_eq]
    exact hρ k₀ (Finset.mem_range.mp hk₀)
  have hstep : ∀ k ∈ Finset.range K,
      ∫ ω, ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2 ∂P ≤
        2 / minPenalty ρ K ^ 2 * ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P + 18 * G ^ 2 / minPenalty ρ K ^ 2 := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hρ_le : minPenalty ρ K ^ 2 ≤ ρ k ^ 2 := by
      have hm := minPenalty_le_of_lt (ρ := ρ) hk_lt
      nlinarith [hρ_min_pos]
    have hae : ∀ᵐ ω ∂P,
        ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2 ≤
          2 / minPenalty ρ K ^ 2 * ‖uSeq k ω‖ ^ 2 + 18 * G ^ 2 / minPenalty ρ K ^ 2 := by
      filter_upwards [hKKT k hk_lt] with ω hω
      have hpt := norm_constraintAdjoint_self_sq_le hAss (hρ k hk_lt) hω
      have hdiv1 : 2 * ‖uSeq k ω‖ ^ 2 / ρ k ^ 2 ≤ 2 / minPenalty ρ K ^ 2 * ‖uSeq k ω‖ ^ 2 := by
        rw [div_eq_mul_inv, mul_comm (2 : ℝ) _, mul_assoc]
        calc
          ‖uSeq k ω‖ ^ 2 * (2 * (ρ k ^ 2)⁻¹) = 2 * ‖uSeq k ω‖ ^ 2 / ρ k ^ 2 := by ring
          _ ≤ 2 * ‖uSeq k ω‖ ^ 2 / minPenalty ρ K ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hρ_min_pos) hρ_le
          _ = 2 / minPenalty ρ K ^ 2 * ‖uSeq k ω‖ ^ 2 := by ring
      have hdiv2 : 18 * G ^ 2 / ρ k ^ 2 ≤ 18 * G ^ 2 / minPenalty ρ K ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hρ_min_pos) hρ_le
      exact hpt.trans (add_le_add hdiv1 hdiv2)
    have hrhs_int : Integrable
        (fun ω ↦ 2 / minPenalty ρ K ^ 2 * ‖uSeq k ω‖ ^ 2 + 18 * G ^ 2 / minPenalty ρ K ^ 2) P :=
      ((hIntU k hk_lt).const_mul _).add (integrable_const _)
    have hint := integral_mono_ae (hIntAdj k hk_lt) hrhs_int hae
    rw [integral_add ((hIntU k hk_lt).const_mul _) (integrable_const _),
      integral_const_mul, integral_const] at hint
    simpa using hint
  have hsum := Finset.sum_le_sum hstep
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hrhs : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      (2 / minPenalty ρ K ^ 2 * ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P + 18 * G ^ 2 / minPenalty ρ K ^ 2) =
      2 / (minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K, ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P +
        18 * G ^ 2 / minPenalty ρ K ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)).trans_eq hrhs

/-- **Lemma C.4**, Bochner expectation form for constraint violation under
`IsNonsingularAlongIterates`. -/
theorem avg_expected_norm_c_sq_le {n m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G δ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ : ℕ → ℝ} {xSeq ySeq uSeq : ℕ → Ω → PrimalSpace n} {K : ℕ} (hK : 0 < K)
    (hρ : ∀ k < K, 0 < ρ k)
    (hns : IsNonsingularAlongIterates P c xSeq δ)
    (hIntC : ∀ k < K, Integrable (fun ω ↦ ‖c (xSeq (k + 1) ω)‖ ^ 2) P)
    (hIntAdj : ∀ k < K,
      Integrable (fun ω ↦ ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖uSeq k ω‖ ^ 2) P)
    (hKKT : ∀ k < K, ∀ᵐ ω ∂P, InKKTInclusionAt f c h g (xSeq (k + 1) ω) (ySeq k ω) (uSeq k ω)
      (ρ k • c (xSeq (k + 1) ω))) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖c (xSeq (k + 1) ω)‖ ^ 2 ∂P ≤
      2 / (minPenalty ρ K ^ 2 * δ ^ 2 * K) * ∑ k ∈ Finset.range K, ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P +
        18 * G ^ 2 / (δ ^ 2 * minPenalty ρ K ^ 2) := by
  obtain ⟨hδ, hns_k_all⟩ := (isNonsingularAlongIterates_def P c xSeq δ).mp hns
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hstep_c : ∀ k ∈ Finset.range K,
      ∫ ω, ‖c (xSeq (k + 1) ω)‖ ^ 2 ∂P ≤
        δ⁻¹ ^ 2 * ∫ ω, ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2 ∂P := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hae : ∀ᵐ ω ∂P, ‖c (xSeq (k + 1) ω)‖ ^ 2 ≤
        δ⁻¹ ^ 2 * ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2 := by
      filter_upwards [hns_k_all (k + 1)] with ω hω
      have hadj_nn : 0 ≤ ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ :=
        norm_nonneg _
      have hc_nn : 0 ≤ δ * ‖c (xSeq (k + 1) ω)‖ := mul_nonneg hδ.le (norm_nonneg _)
      have hsq := sq_le_sq' (by linarith) hω
      rw [mul_pow] at hsq
      have hdiv : ‖c (xSeq (k + 1) ω)‖ ^ 2 = δ⁻¹ ^ 2 * (δ ^ 2 * ‖c (xSeq (k + 1) ω)‖ ^ 2) := by
        field_simp
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hint := integral_mono_ae (hIntC k hk_lt) ((hIntAdj k hk_lt).const_mul _) hae
    rwa [integral_const_mul] at hint
  have hsum_c : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖c (xSeq (k + 1) ω)‖ ^ 2 ∂P ≤
      δ⁻¹ ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2 ∂P) := by
    have hsum := Finset.sum_le_sum hstep_c
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)
    rwa [mul_left_comm] at hmul
  have hadj := avg_expected_norm_constraintAdjoint_self_sq_le P hAss hK hρ hIntAdj hIntU hKKT
  calc
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖c (xSeq (k + 1) ω)‖ ^ 2 ∂P
      ≤ δ⁻¹ ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          ∫ ω, ‖constraintAdjoint c (xSeq (k + 1) ω) (c (xSeq (k + 1) ω))‖ ^ 2 ∂P) := hsum_c
    _ ≤ δ⁻¹ ^ 2 * (2 / (minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K, ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P +
          18 * G ^ 2 / minPenalty ρ K ^ 2) :=
        mul_le_mul_of_nonneg_left hadj (sq_nonneg _)
    _ = 2 / (minPenalty ρ K ^ 2 * δ ^ 2 * K) * ∑ k ∈ Finset.range K, ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P +
          18 * G ^ 2 / (δ ^ 2 * minPenalty ρ K ^ 2) := by
        field_simp

end Papers.arxiv_2605_29635

end
