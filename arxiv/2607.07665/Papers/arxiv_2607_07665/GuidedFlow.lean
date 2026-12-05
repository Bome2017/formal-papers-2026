module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, "Guidance Breaks the Fitted
   Operator: A Terminal-Fitted Repair for Classifier-Free Guidance", arXiv:2607.07665 (v1),
   https://arxiv.org/abs/2607.07665v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2607_07665.GaussianModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Guided Flow Layer Classification, Exact Contraction Factor, and Reverse-Ordering Boundary

Formalizes the continuous-time variance-exploding guided flow analysis on the commuting
class--marginal Gaussian model for Shiheng Zhang, *Guidance Breaks the Fitted Operator: A
Terminal-Fitted Repair for Classifier-Free Guidance* (`arXiv:2607.07665v1`), including the
quantitative exit from positive-semidefinite denoiser residuals, the three-regime spectral layer
classification under guidance, existence and uniqueness of the exact one-step contraction factor of
the guided flow ODE, its discriminative crossover specialization, and the reverse-ordering
instability boundary.

## Main declarations

* `Papers.arxiv_2607_07665.guidedExponent_shared_normal`,
  `tendsto_guidedExponent_shared_normal`, `tendsto_residualFactor_zero`,
  `tendsto_guidedExponent_tangential`: shared-normal cancellation ($\mu_w \equiv 1$) and tangential
  coordinate freezing ($\mu_w \to 0$).
* `Papers.arxiv_2607_07665.guidedExponent_discriminative`,
  `one_lt_guidedExponent_discriminative`,
  `no_psd_denoiser_reproduces_discriminative_guided_field`,
  `tendsto_guidedExponent_discriminative_zero`, `tendsto_guidedExponent_discriminative_atTop`,
  `antitoneOn_guidedExponent_discriminative`, `strictAntiOn_guidedExponent_discriminative`,
  `guidedExponent_discriminative_midpoint`: discriminative crossover formula, strict exceedance of
  the unit residual-exponent cap, terminal and large-noise limits, monotonicity as noise decreases,
  and midpoint $\sigma = \sqrt{b}$.
* `Papers.arxiv_2607_07665.IsCommutingClassMarginalPair.layer_classification`: simultaneous
  spectral layer classification across shared normal, tangential, and discriminative normal
  coordinates.
* `Papers.arxiv_2607_07665.exactGuidedFactor_pos`, `exactGuidedFactor_self`,
  `exactGuidedFactor_mul`, `hasDerivAt_exactGuidedFactor_mul`,
  `hasDerivAt_log_exactGuidedFactor_exp`, `exact_guided_flow_coord_eq`,
  `inner_exact_guided_flow_gaussianDenoiser`, `exactGuidedFactor_discriminative`,
  `tendsto_exactGuidedFactor_discriminative`, `exactGuidedFactor_discriminative_le_one`: algebraic
  semigroup structure, logarithmic derivative identity, scalar and Euclidean ODE uniqueness, and
  discriminative specialization of the exact guided flow factor.
* `Papers.arxiv_2607_07665.tendsto_guidedExponent_reverse_singular`,
  `tendsto_exactGuidedFactor_reverse_singular_atTop`, `guidedExponent_reverse_finite_window`:
  terminal expansion in the reversed singular case $b = 0 < a$ and finite-noise expansion windows
  under $0 < b < a$.

## Source correspondence

* `guided_sections_2_3.tex:96-104`: `one_lt_guidedExponent_discriminative`,
  `no_psd_denoiser_reproduces_discriminative_guided_field` (quantitative exit from the unguided
  denoiser class via $\mu_w > 1$ against $J_D \succeq 0$).
* `guided_sections_2_3.tex:138-172` (`eq:mu`, `prop:glayers`, `eq:crossover`) &
  `sections/99_appendix.tex:6-8`: `guidedExponent_shared_normal`,
  `tendsto_guidedExponent_shared_normal`, `tendsto_residualFactor_zero`,
  `tendsto_residualFactor_nhdsWithin_zero`, `tendsto_guidedExponent_tangential_nhds`,
  `tendsto_guidedExponent_tangential`, `guidedExponent_discriminative`,
  `guidedExponent_discriminative_eq_share`, `tendsto_guidedExponent_discriminative_zero`,
  `tendsto_guidedExponent_discriminative_atTop`, `antitoneOn_guidedExponent_discriminative`,
  `strictAntiOn_guidedExponent_discriminative`, `guidedExponent_discriminative_midpoint`,
  `guidedExponent_discriminative_midpoint_eq_avg`,
  `IsCommutingClassMarginalPair.layer_classification`.
* `guided_sections_2_3.tex:184-210` (`lem:gfactor`, `eq:exact-factor`, `eq:exact-disc`) &
  `sections/99_appendix.tex:10-12`: `exactGuidedFactor_pos`, `exactGuidedFactor_self`,
  `exactGuidedFactor_mul`, `hasDerivAt_exactGuidedFactor_mul`,
  `hasDerivAt_log_exactGuidedFactor_exp`, `hasDerivAt_log_exactGuidedFactor_neg_exp`,
  `exact_guided_flow_coord_eq`, `inner_exact_guided_flow_gaussianDenoiser`,
  `exactGuidedFactor_discriminative`, `exactGuidedFactor_discriminative_ratio`,
  `tendsto_exactGuidedFactor_discriminative`, `exactGuidedFactor_discriminative_le_one`.
* `guided_sections_2_3.tex:579-603` (`rem:reverse`) & `sections/99_appendix.tex:50-56`
  (`app:reverse`): `guidedExponent_reverse_singular`,
  `tendsto_guidedExponent_reverse_singular`,
  `tendsto_exactGuidedFactor_reverse_singular_atTop`, `residualFactor_strictAnti_var`,
  `guidedExponent_reverse_finite_window`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07665

open scoped InnerProductSpace Topology

/-! ### Spectral layer classification under guidance and exit from true denoiser residuals -/

section LayerClassification

/-- Along a shared normal coordinate ($a = b = 0$), the guidance weight cancels identically and the
guided exponent equals $1$ at every nonzero noise scale $\sigma \ne 0$. -/
theorem guidedExponent_shared_normal (w : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    guidedExponent 0 0 w σ = 1 := by
  rw [guidedExponent_eq, residualFactor_zero_var hσ]
  ring

/-- Along a shared normal coordinate ($a = b = 0$), the guided exponent tends to $1$ as
$\sigma \to 0^+$. -/
theorem tendsto_guidedExponent_shared_normal (w : ℝ) :
    Filter.Tendsto (guidedExponent 0 0 w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (guidedExponent_shared_normal w (Set.mem_Ioi.mp hσ).ne').symm

/-- For any positive variance $c > 0$, the normalized residual factor $\sigma^2 / (c + \sigma^2)$
converges to $0$ as $\sigma \to 0$. -/
theorem tendsto_residualFactor_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (residualFactor c) (nhds 0) (nhds 0) := by
  have hcont : ContinuousAt (fun σ : ℝ ↦ σ ^ 2 / (c + σ ^ 2)) 0 := by
    refine ContinuousAt.div (continuous_pow 2).continuousAt
      (continuousAt_const.add (continuous_pow 2).continuousAt) ?_
    linarith
  have hval : (0 : ℝ) ^ 2 / (c + (0 : ℝ) ^ 2) = 0 := by simp
  simpa only [← residualFactor_eq, hval] using hcont.tendsto

/-- Right-hand terminal limit $\lim_{\sigma \to 0^+} A(\sigma) = 0$ for any positive variance
$c > 0$. -/
theorem tendsto_residualFactor_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (residualFactor c) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (tendsto_residualFactor_zero hc).mono_left nhdsWithin_le_nhds

/-- Along a tangential coordinate with $0 < a$ and $0 < b$, the guided exponent converges to $0$ in
the two-sided neighborhood filter as $\sigma \to 0$. -/
theorem tendsto_guidedExponent_tangential_nhds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    Filter.Tendsto (guidedExponent a b w) (nhds 0) (nhds 0) := by
  have hfun : guidedExponent a b w =
      fun σ ↦ (1 + w) * residualFactor a σ - w * residualFactor b σ :=
    funext (guidedExponent_eq a b w)
  rw [hfun]
  simpa using ((tendsto_const_nhds (x := 1 + w)).mul (tendsto_residualFactor_zero ha)).sub
    ((tendsto_const_nhds (x := w)).mul (tendsto_residualFactor_zero hb))

/-- Along a tangential coordinate with $0 < a$ and $0 < b$ (in particular when $0 < a \le b$), the
guided exponent converges to $0$ as $\sigma \to 0^+$, so the coordinate freezes. -/
theorem tendsto_guidedExponent_tangential {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    Filter.Tendsto (guidedExponent a b w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (tendsto_guidedExponent_tangential_nhds ha hb w).mono_left nhdsWithin_le_nhds

/-- Along a coordinate with $a = 0 \le b$, the guided exponent at any nonzero noise scale
$\sigma \ne 0$ equals $1 + w b / (b + \sigma^2)$. -/
theorem guidedExponent_discriminative {b : ℝ} (hb : 0 ≤ b) (w : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    guidedExponent 0 b w σ = 1 + w * (b / (b + σ ^ 2)) := by
  have hden : b + σ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hb (sq_pos_of_ne_zero hσ)).ne'
  rw [guidedExponent_eq_add_sub, residualFactor_zero_var hσ, one_sub_residualFactor hden]

/-- Along a coordinate with $a = 0 \le b$, the guided exponent at $\sigma \ne 0$ equals $1 + w$
times the discriminative variance share $q(\sigma) = b / (b + \sigma^2)$. -/
theorem guidedExponent_discriminative_eq_share {b : ℝ} (hb : 0 ≤ b) (w : ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    guidedExponent 0 b w σ = 1 + w * discriminativeShare b σ := by
  rw [guidedExponent_discriminative hb w hσ, discriminativeShare_eq]

/-- On a discriminative normal coordinate ($a = 0 < b$) with positive guidance weight $w > 0$, the
guided exponent strictly exceeds $1$ at every nonzero noise scale $\sigma \ne 0$. -/
theorem one_lt_guidedExponent_discriminative {b w σ : ℝ} (hb : 0 < b) (hw : 0 < w)
    (hσ : σ ≠ 0) :
    1 < guidedExponent 0 b w σ := by
  rw [guidedExponent_discriminative hb.le w hσ]
  have hpos : 0 < w * (b / (b + σ ^ 2)) :=
    mul_pos hw (div_pos hb (add_pos hb (sq_pos_of_ne_zero hσ)))
  linarith

/-- Quantitative exit from the unguided posterior-mean denoiser class: on any nonzero vector
$v \ne 0$ in a real inner product space, no linear operator $J_D$ with nonnegative quadratic form
($\langle u, J_D u\rangle \ge 0$ for all $u$) can realize the discriminative guided exponent
$\mu_w(\sigma) > 1$ as an eigenvalue of $I - J_D$. -/
theorem no_psd_denoiser_reproduces_discriminative_guided_field
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (JD : E →ₗ[ℝ] E) (hpsd : ∀ u : E, 0 ≤ ⟪u, JD u⟫_ℝ) {v : E} (hv : v ≠ 0)
    {b w σ : ℝ} (hb : 0 < b) (hw : 0 < w) (hσ : σ ≠ 0) :
    ((1 : E →ₗ[ℝ] E) - JD) v ≠ guidedExponent 0 b w σ • v := by
  intro heq
  exact not_le_of_gt (one_lt_guidedExponent_discriminative hb hw hσ)
    (residual_eigenvalue_le_one_of_psd_jacobian JD hpsd hv heq)

/-- On a discriminative normal coordinate ($a = 0 < b$), the guided exponent tends to the anomalous
terminal value $1 + w$ as $\sigma \to 0^+$. -/
theorem tendsto_guidedExponent_discriminative_zero {b : ℝ} (hb : 0 < b) (w : ℝ) :
    Filter.Tendsto (guidedExponent 0 b w) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + w)) := by
  have hcont : ContinuousAt (fun σ : ℝ ↦ 1 + w * (b / (b + σ ^ 2))) 0 := by
    refine continuousAt_const.add (continuousAt_const.mul ?_)
    refine continuousAt_const.div (continuousAt_const.add (continuous_pow 2).continuousAt) ?_
    linarith
  have hval : 1 + w * (b / (b + (0 : ℝ) ^ 2)) = 1 + w := by
    rw [sq, mul_zero, add_zero, div_self hb.ne', mul_one]
  have htend : Filter.Tendsto (fun σ : ℝ ↦ 1 + w * (b / (b + σ ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + w)) := by
    simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (guidedExponent_discriminative hb.le w (Set.mem_Ioi.mp hσ).ne').symm

/-- Above the class-separation scale ($\sigma \to +\infty$), the discriminative guided exponent
relaxes back to the unguided exponent $1$. -/
theorem tendsto_guidedExponent_discriminative_atTop (b w : ℝ) :
    Filter.Tendsto (guidedExponent 0 b w) Filter.atTop (nhds 1) := by
  have hsq : Filter.Tendsto (fun σ : ℝ ↦ σ ^ 2) Filter.atTop Filter.atTop := by
    simpa only [sq, id_eq] using Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
  have hden : Filter.Tendsto (fun σ : ℝ ↦ b + σ ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop b hsq
  have hquot : Filter.Tendsto (fun σ : ℝ ↦ b / (b + σ ^ 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hrhs : Filter.Tendsto (fun σ : ℝ ↦ 1 + w * (b / (b + σ ^ 2))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hquot)
  refine hrhs.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 1 (|b| + 1))] with σ hσ
  have hσ1 : 1 < σ := lt_of_le_of_lt (le_max_left _ _) hσ
  have hbσ : |b| + 1 < σ := lt_of_le_of_lt (le_max_right _ _) hσ
  have hσ_ne : σ ≠ 0 := by linarith
  have hσ_le_sq : σ ≤ σ ^ 2 := by nlinarith
  have hden_ne : b + σ ^ 2 ≠ 0 := by
    have hneg : -|b| ≤ b := neg_abs_le b
    linarith
  rw [guidedExponent_eq_add_sub, residualFactor_zero_var hσ_ne, one_sub_residualFactor hden_ne]

/-- For $0 < b$ and $0 \le w$, the discriminative guided exponent $\mu_w(\sigma)$ is nonincreasing
in $\sigma$ on $(0, \infty)$ (equivalently, nondecreasing as $\sigma$ decreases toward $0$). -/
theorem antitoneOn_guidedExponent_discriminative {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    AntitoneOn (guidedExponent 0 b w) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hle
  have h1 : 0 < σ₁ := Set.mem_Ioi.mp hσ₁
  have h2 : 0 < σ₂ := Set.mem_Ioi.mp hσ₂
  rw [guidedExponent_discriminative hb.le w h1.ne',
    guidedExponent_discriminative hb.le w h2.ne']
  have hsq : σ₁ ^ 2 ≤ σ₂ ^ 2 := sq_le_sq' (by linarith) hle
  have hdiv : b / (b + σ₂ ^ 2) ≤ b / (b + σ₁ ^ 2) :=
    div_le_div_of_nonneg_left hb.le (add_pos hb (sq_pos_of_pos h1)) (by linarith)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hdiv hw) 1

/-- For $0 < b$ and $0 < w$, the discriminative guided exponent $\mu_w(\sigma)$ is strictly
decreasing in $\sigma$ on $(0, \infty)$ (strictly increasing as $\sigma$ decreases toward $0$). -/
theorem strictAntiOn_guidedExponent_discriminative {b w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    StrictAntiOn (guidedExponent 0 b w) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have h1 : 0 < σ₁ := Set.mem_Ioi.mp hσ₁
  have h2 : 0 < σ₂ := Set.mem_Ioi.mp hσ₂
  rw [guidedExponent_discriminative hb.le w h1.ne',
    guidedExponent_discriminative hb.le w h2.ne']
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 := sq_lt_sq' (by linarith) hlt
  have hdiv : b / (b + σ₂ ^ 2) < b / (b + σ₁ ^ 2) :=
    div_lt_div_of_pos_left hb (add_pos hb (sq_pos_of_pos h1)) (by linarith)
  linarith [mul_lt_mul_of_pos_left hdiv hw]

/-- At the class-separation crossover scale $\sigma = \sqrt{b}$ ($b > 0$, so $\sigma^2 = b$), the
discriminative guided exponent attains its midpoint value $1 + w / 2$. -/
theorem guidedExponent_discriminative_midpoint {b : ℝ} (hb : 0 < b) (w : ℝ) :
    guidedExponent 0 b w (Real.sqrt b) = 1 + w / 2 := by
  have hsqrt : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  rw [guidedExponent_discriminative hb.le w hsqrt, Real.sq_sqrt hb.le]
  have h2b : b / (b + b) = 1 / 2 := by
    field_simp [hb.ne']
    ring
  rw [h2b]
  ring

/-- Midpoint identity $\mu_w(\sqrt{b}) = (1 + (1 + w)) / 2$ expressing the crossover value at
$\sigma^2 = b$ as the arithmetic mean of the large-noise exponent $1$ and terminal exponent
$1 + w$. -/
theorem guidedExponent_discriminative_midpoint_eq_avg {b : ℝ} (hb : 0 < b) (w : ℝ) :
    guidedExponent 0 b w (Real.sqrt b) = (1 + (1 + w)) / 2 := by
  rw [guidedExponent_discriminative_midpoint hb w]
  ring

/-- Spectral layer classification under guidance on a commuting class--marginal Gaussian pair:
there exists a shared orthonormal eigenbasis of $(C_{\mathrm c}, C_{\mathrm u})$ with eigenvalues
$0 \le a_i \le b_i$ partitioning the coordinates into (i) shared normal directions ($a_i = b_i = 0$)
with $\mu_w \equiv 1$, (ii) tangential directions ($0 < a_i \le b_i$) freezing with $\mu_w \to 0$,
and (iii) discriminative normal directions ($a_i = 0 < b_i$) stiffening monotonically to $1 + w$. -/
theorem IsCommutingClassMarginalPair.layer_classification
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Cc Cu : Matrix ι ι ℝ}
    (h : IsCommutingClassMarginalPair Cc Cu) (w : ℝ) :
    ∃ (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ),
      (∀ i, Cc.toEuclideanLin (e i) = a i • e i) ∧
      (∀ i, Cu.toEuclideanLin (e i) = b i • e i) ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ b i) ∧
      (∀ i, a i = 0 ∧ b i = 0 → ∀ σ > 0, guidedExponent (a i) (b i) w σ = 1) ∧
      (∀ i, 0 < a i →
        Filter.Tendsto (guidedExponent (a i) (b i) w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∀ i, a i = 0 ∧ 0 < b i →
        (∀ σ > 0, guidedExponent (a i) (b i) w σ = 1 + w * (b i / (b i + σ ^ 2))) ∧
        Filter.Tendsto (guidedExponent (a i) (b i) w)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + w))) := by
  obtain ⟨e, a, b, hec, heu, hab⟩ := h.exists_shared_eigenbasis
  refine ⟨e, a, b, hec, heu, hab, ?_, ?_, ?_⟩
  · intro i ⟨ha0, hb0⟩ σ hσ
    rw [ha0, hb0]
    exact guidedExponent_shared_normal w hσ.ne'
  · intro i hai
    exact tendsto_guidedExponent_tangential hai (lt_of_lt_of_le hai (hab i).2) w
  · intro i ⟨ha0, hbi⟩
    rw [ha0]
    exact ⟨fun σ hσ ↦ guidedExponent_discriminative hbi.le w hσ.ne',
      tendsto_guidedExponent_discriminative_zero hbi w⟩

end LayerClassification

/-! ### Exact guided flow contraction factor and ODE uniqueness -/

section ExactGuidedFactor

private noncomputable def guidedPotential (a b w σ : ℝ) : ℝ :=
  (a + σ ^ 2) ^ ((1 + w) / 2) * (b + σ ^ 2) ^ (-w / 2)

private theorem guidedPotential_pos {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ)
    (w : ℝ) :
    0 < guidedPotential a b w σ :=
  mul_pos (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos ha (sq_pos_of_pos hσ)) _)
    (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos hb (sq_pos_of_pos hσ)) _)

private theorem exactGuidedFactor_eq_guidedPotential_div {a b σn σn1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσn : 0 < σn) (hσn1 : 0 < σn1) (w : ℝ) :
    exactGuidedFactor a b w σn σn1 =
      guidedPotential a b w σn1 / guidedPotential a b w σn := by
  have ha1 : 0 < a + σn1 ^ 2 := add_pos_of_nonneg_of_pos ha (sq_pos_of_pos hσn1)
  have ha0 : 0 < a + σn ^ 2 := add_pos_of_nonneg_of_pos ha (sq_pos_of_pos hσn)
  have hb1 : 0 < b + σn1 ^ 2 := add_pos_of_nonneg_of_pos hb (sq_pos_of_pos hσn1)
  have hb0 : 0 < b + σn ^ 2 := add_pos_of_nonneg_of_pos hb (sq_pos_of_pos hσn)
  rw [exactGuidedFactor_eq, guidedPotential, guidedPotential,
    Real.div_rpow ha1.le ha0.le, Real.div_rpow hb0.le hb1.le]
  have hneg : ∀ x : ℝ, 0 ≤ x → x ^ (-w / 2) = (x ^ (w / 2))⁻¹ := by
    intro x hx
    rw [neg_div, Real.rpow_neg hx]
  rw [hneg (b + σn1 ^ 2) hb1.le, hneg (b + σn ^ 2) hb0.le]
  have hp1 : (b + σn1 ^ 2) ^ (w / 2) ≠ 0 := (Real.rpow_pos_of_pos hb1 _).ne'
  have hp0 : (b + σn ^ 2) ^ (w / 2) ≠ 0 := (Real.rpow_pos_of_pos hb0 _).ne'
  have hqa0 : (a + σn ^ 2) ^ ((1 + w) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
  field_simp [hp1, hp0, hqa0]

/-- For nonnegative variances $a, b \ge 0$ and positive noise scales $\sigma_n, \sigma_{n+1} > 0$,
the exact guided contraction factor $\Phi_w$ is strictly positive. -/
theorem exactGuidedFactor_pos {a b σn σn1 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσn : 0 < σn) (hσn1 : 0 < σn1) (w : ℝ) :
    0 < exactGuidedFactor a b w σn σn1 := by
  rw [exactGuidedFactor_eq_guidedPotential_div ha hb hσn hσn1 w]
  exact div_pos (guidedPotential_pos ha hb hσn1 w) (guidedPotential_pos ha hb hσn w)

/-- Over a zero-length noise step ($\sigma_{n+1} = \sigma_n > 0$), the exact guided contraction
factor equals $1$. -/
theorem exactGuidedFactor_self {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (w : ℝ) :
    exactGuidedFactor a b w σ σ = 1 := by
  rw [exactGuidedFactor_eq_guidedPotential_div ha hb hσ hσ w]
  exact div_self (guidedPotential_pos ha hb hσ w).ne'

/-- Two-step propagator composition (semigroup property) of the exact guided contraction factor:
$\Phi_w(\sigma_1 \to \sigma_2) \Phi_w(\sigma_0 \to \sigma_1) = \Phi_w(\sigma_0 \to \sigma_2)$. -/
theorem exactGuidedFactor_mul {a b σ0 σ1 σ2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ0 : 0 < σ0) (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (w : ℝ) :
    exactGuidedFactor a b w σ1 σ2 * exactGuidedFactor a b w σ0 σ1 =
      exactGuidedFactor a b w σ0 σ2 := by
  rw [exactGuidedFactor_eq_guidedPotential_div ha hb hσ1 hσ2 w,
    exactGuidedFactor_eq_guidedPotential_div ha hb hσ0 hσ1 w,
    exactGuidedFactor_eq_guidedPotential_div ha hb hσ0 hσ2 w]
  exact div_mul_div_cancel₀ (guidedPotential_pos ha hb hσ1 w).ne'

private theorem hasDerivAt_add_sq_rpow {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (p : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c + s ^ 2) ^ p)
      ((2 * p * residualFactor c σ / σ) * (c + σ ^ 2) ^ p) σ := by
  have hcσ : 0 < c + σ ^ 2 := add_pos_of_nonneg_of_pos hc (sq_pos_of_pos hσ)
  have hquad : HasDerivAt (fun s : ℝ ↦ c + s ^ 2) (2 * σ) σ := by
    simpa using (hasDerivAt_pow 2 σ).const_add c
  refine (hquad.rpow_const (p := p) (Or.inl hcσ.ne')).congr_deriv ?_
  rw [residualFactor_eq, Real.rpow_sub hcσ, Real.rpow_one]
  field_simp [hσ.ne', hcσ.ne']

private theorem hasDerivAt_guidedPotential {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ : 0 < σ) (w : ℝ) :
    HasDerivAt (guidedPotential a b w)
      ((guidedExponent a b w σ / σ) * guidedPotential a b w σ) σ := by
  have ha_deriv := hasDerivAt_add_sq_rpow ha hσ ((1 + w) / 2)
  have hb_deriv := hasDerivAt_add_sq_rpow hb hσ (-w / 2)
  have hmul : HasDerivAt (guidedPotential a b w)
      ((2 * ((1 + w) / 2) * residualFactor a σ / σ) * (a + σ ^ 2) ^ ((1 + w) / 2) *
          (b + σ ^ 2) ^ (-w / 2) +
        (a + σ ^ 2) ^ ((1 + w) / 2) *
          ((2 * (-w / 2) * residualFactor b σ / σ) * (b + σ ^ 2) ^ (-w / 2))) σ :=
    ha_deriv.mul hb_deriv
  refine hmul.congr_deriv ?_
  dsimp only [guidedPotential]
  rw [guidedExponent_eq]
  field_simp [hσ.ne']
  ring

/-- Exact scalar trajectory derivative: $s \mapsto \Phi_w(\sigma_n \to s)\,\xi_n$ solves the
coordinate guided flow ODE $\mathrm d\xi / \mathrm d\sigma = (\mu_w(\sigma)/\sigma)\,\xi$ on
$(0, \infty)$. -/
theorem hasDerivAt_exactGuidedFactor_mul {a b σn σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσn : 0 < σn) (hσ : 0 < σ) (w ξn : ℝ) :
    HasDerivAt (fun s ↦ exactGuidedFactor a b w σn s * ξn)
      ((guidedExponent a b w σ / σ) * (exactGuidedFactor a b w σn σ * ξn)) σ := by
  have hpot := ((hasDerivAt_guidedPotential ha hb hσ w).div_const
    (guidedPotential a b w σn)).mul_const ξn
  have heq : (fun s ↦ exactGuidedFactor a b w σn s * ξn) =ᶠ[nhds σ]
      (fun s ↦ guidedPotential a b w s / guidedPotential a b w σn * ξn) := by
    filter_upwards [Ioi_mem_nhds hσ] with s hs
    rw [exactGuidedFactor_eq_guidedPotential_div ha hb hσn (Set.mem_Ioi.mp hs) w]
  refine (hpot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [exactGuidedFactor_eq_guidedPotential_div ha hb hσn hσ w]
  ring

/-- Logarithmic-derivative form $\mathrm d(\log \xi)/\mathrm d(\log \sigma) = \mu_w(\sigma)$ of the
exact guided coordinate trajectory at $u = \log \sigma$ ($\sigma > 0$, $\xi_n > 0$). -/
theorem hasDerivAt_log_exactGuidedFactor_exp {a b σn σ ξn : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσn : 0 < σn) (hσ : 0 < σ) (hξn : 0 < ξn) (w : ℝ) :
    HasDerivAt (fun u ↦ Real.log (exactGuidedFactor a b w σn (Real.exp u) * ξn))
      (guidedExponent a b w σ) (Real.log σ) := by
  let u₀ := Real.log σ
  have hexp : Real.exp u₀ = σ := Real.exp_log hσ
  have hinner : HasDerivAt (fun u ↦ exactGuidedFactor a b w σn (Real.exp u) * ξn)
      (((guidedExponent a b w σ / σ) * (exactGuidedFactor a b w σn σ * ξn)) * σ) u₀ := by
    have h1 := hasDerivAt_exactGuidedFactor_mul ha hb hσn (Real.exp_pos u₀) w ξn
    have h2 : HasDerivAt (fun u ↦ exactGuidedFactor a b w σn (Real.exp u) * ξn)
        (((guidedExponent a b w (Real.exp u₀) / Real.exp u₀) *
          (exactGuidedFactor a b w σn (Real.exp u₀) * ξn)) * Real.exp u₀) u₀ :=
      h1.comp u₀ (Real.hasDerivAt_exp u₀)
    rwa [hexp] at h2
  have hfac_pos : 0 < exactGuidedFactor a b w σn σ := exactGuidedFactor_pos ha hb hσn hσ w
  have hpos : 0 < exactGuidedFactor a b w σn (Real.exp u₀) * ξn := by
    rw [hexp]
    exact mul_pos hfac_pos hξn
  have hlog := hinner.log hpos.ne'
  refine hlog.congr_deriv ?_
  rw [hexp]
  field_simp [hσ.ne', hfac_pos.ne', hξn.ne']

/-- Logarithmic-derivative form in the negative log-noise variable $\lambda = -\log \sigma$:
$\mathrm d(\log \xi)/\mathrm d\lambda = -\mu_w(\sigma)$ at $\lambda = -\log \sigma$. -/
theorem hasDerivAt_log_exactGuidedFactor_neg_exp {a b σn σ ξn : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσn : 0 < σn) (hσ : 0 < σ) (hξn : 0 < ξn) (w : ℝ) :
    HasDerivAt (fun lam ↦ Real.log (exactGuidedFactor a b w σn (Real.exp (-lam)) * ξn))
      (-guidedExponent a b w σ) (-Real.log σ) := by
  have hneg : HasDerivAt (fun lam : ℝ ↦ -lam) (-1) (-Real.log σ) :=
    (hasDerivAt_id (-Real.log σ)).neg
  have hbase : HasDerivAt (fun u ↦ Real.log (exactGuidedFactor a b w σn (Real.exp u) * ξn))
      (guidedExponent a b w σ) (- -Real.log σ) := by
    simpa only [neg_neg] using hasDerivAt_log_exactGuidedFactor_exp ha hb hσn hσ hξn w
  have hcomp : HasDerivAt
      (fun lam ↦ Real.log (exactGuidedFactor a b w σn (Real.exp (-lam)) * ξn))
      (guidedExponent a b w σ * (-1)) (-Real.log σ) :=
    hbase.comp (-Real.log σ) hneg
  exact hcomp.congr_deriv (by ring)

/-- Uniqueness of the scalar guided flow ODE on $[\sigma_{n+1}, \sigma_n]$: any function
$\xi : \mathbb{R} \to \mathbb{R}$ satisfying
$\mathrm d\xi / \mathrm d\sigma = (\mu_w(\sigma)/\sigma)\,\xi(\sigma)$ within
$[\sigma_{n+1}, \sigma_n]$ ($0 < \sigma_{n+1} \le \sigma_n$) satisfies
$\xi(\sigma_{n+1}) = \Phi_w(\sigma_n \to \sigma_{n+1})\,\xi(\sigma_n)$. -/
theorem exact_guided_flow_coord_eq {a b σn1 σn : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσn1 : 0 < σn1) (hσ : σn1 ≤ σn) (w : ℝ) {ξ : ℝ → ℝ}
    (hξ : ∀ σ ∈ Set.Icc σn1 σn,
      HasDerivWithinAt ξ ((guidedExponent a b w σ / σ) * ξ σ) (Set.Icc σn1 σn) σ) :
    ξ σn1 = exactGuidedFactor a b w σn σn1 * ξ σn := by
  rcases eq_or_lt_of_le hσ with rfl | hlt
  · rw [exactGuidedFactor_self ha hb hσn1 w, one_mul]
  · let ψ := guidedPotential a b w
    have hquot_deriv : ∀ σ ∈ Set.Icc σn1 σn,
        HasDerivWithinAt (fun s ↦ ξ s / ψ s) 0 (Set.Icc σn1 σn) σ := by
      intro σ hσ_mem
      have hσ_pos : 0 < σ := lt_of_lt_of_le hσn1 hσ_mem.1
      have hψ_pos : 0 < ψ σ := guidedPotential_pos ha hb hσ_pos w
      have hψ_within : HasDerivWithinAt ψ ((guidedExponent a b w σ / σ) * ψ σ)
          (Set.Icc σn1 σn) σ :=
        (hasDerivAt_guidedPotential ha hb hσ_pos w).hasDerivWithinAt
      have hdiv := (hξ σ hσ_mem).div hψ_within hψ_pos.ne'
      refine hdiv.congr_deriv ?_
      ring
    have hcont : ContinuousOn (fun s ↦ ξ s / ψ s) (Set.Icc σn1 σn) :=
      fun σ hσ_mem ↦ (hquot_deriv σ hσ_mem).continuousWithinAt
    have hderiv_oo : ∀ σ ∈ Set.Ioo σn1 σn, HasDerivAt (fun s ↦ ξ s / ψ s) 0 σ :=
      fun σ hσ_oo ↦ (hquot_deriv σ (Set.Ioo_subset_Icc_self hσ_oo)).hasDerivAt
        (Icc_mem_nhds hσ_oo.1 hσ_oo.2)
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ξ s / ψ s) (fun _ ↦ 0)
      hlt hcont hderiv_oo
    have hsub_ne : σn - σn1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff_zero : ξ σn / ψ σn - ξ σn1 / ψ σn1 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right hsub_ne
    have hratio_eq : ξ σn1 / ψ σn1 = ξ σn / ψ σn := (sub_eq_zero.mp hdiff_zero).symm
    have hψ1_ne : ψ σn1 ≠ 0 := (guidedPotential_pos ha hb hσn1 w).ne'
    have hσn_pos : 0 < σn := lt_trans hσn1 hlt
    rw [exactGuidedFactor_eq_guidedPotential_div ha hb hσn_pos hσn1 w]
    calc
      ξ σn1 = (ξ σn1 / ψ σn1) * ψ σn1 := (div_mul_cancel₀ _ hψ1_ne).symm
      _ = (ξ σn / ψ σn) * ψ σn1 := by rw [hratio_eq]
      _ = ψ σn1 / ψ σn * ξ σn := by ring

/-- Multi-dimensional exact guided flow propagation along a shared orthonormal eigenbasis of the
commuting Gaussian model: every solution $X$ in `EuclideanSpace ℝ ι` of
$\mathrm dX/\mathrm d\sigma = \eta_w(X(\sigma), \sigma)$ on $[\sigma_{n+1}, \sigma_n]$ satisfies
$\langle e_i, X(\sigma_{n+1})\rangle = \Phi_w(a_i, b_i, w, \sigma_n, \sigma_{n+1})\,
\langle e_i, X(\sigma_n)\rangle$ in every coordinate $i$. -/
theorem inner_exact_guided_flow_gaussianDenoiser
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Cc Cu : Matrix ι ι ℝ}
    (hCc : Cc.PosSemidef) (hCu : Cu.PosSemidef)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ)
    (hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i)
    (heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {σn1 σn : ℝ} (hσn1 : 0 < σn1) (hσ : σn1 ≤ σn) (w : ℝ)
    {X : ℝ → EuclideanSpace ℝ ι}
    (hX : ∀ σ ∈ Set.Icc σn1 σn,
      HasDerivWithinAt X
        (guidedVelocity w σ (X σ) (gaussianDenoiser Cc σ (X σ))
          (gaussianDenoiser Cu σ (X σ)))
        (Set.Icc σn1 σn) σ)
    (i : ι) :
    ⟪e i, X σn1⟫_ℝ = exactGuidedFactor (a i) (b i) w σn σn1 * ⟪e i, X σn⟫_ℝ := by
  refine exact_guided_flow_coord_eq (ha i) (hb i) hσn1 hσ w (ξ := fun σ ↦ ⟪e i, X σ⟫_ℝ) ?_
  intro σ hσ_mem
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσn1 hσ_mem.1
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ e i) 0 (Set.Icc σn1 σn) σ :=
    hasDerivWithinAt_const σ (Set.Icc σn1 σn) (e i)
  have hinner := HasDerivWithinAt.inner (𝕜 := ℝ) hconst (hX σ hσ_mem)
  refine hinner.congr_deriv ?_
  rw [inner_zero_left, add_zero,
    inner_guidedVelocity_gaussianDenoiser hCc hCu hσ_pos.ne' e a b hec heu ha hb w (X σ) i]
  ring

/-- Discriminative coordinate ($a = 0$) specialization of the exact guided factor for noise ratio
$r > 0$ ($\sigma_{n+1} = r \sigma_n$):
$\Phi_w(0, b, w, \sigma_n, r\sigma_n) =
r^{1+w} ((b + \sigma_n^2)/(b + (r\sigma_n)^2))^{w/2}$. -/
theorem exactGuidedFactor_discriminative (b : ℝ) {σn r : ℝ} (hσn : 0 < σn)
    (hr : 0 < r) (w : ℝ) :
    exactGuidedFactor 0 b w σn (r * σn) =
      r ^ (1 + w) * ((b + σn ^ 2) / (b + (r * σn) ^ 2)) ^ (w / 2) := by
  rw [exactGuidedFactor_eq]
  congr 1
  have hratio : (0 + (r * σn) ^ 2) / (0 + σn ^ 2) = r ^ (2 : ℝ) := by
    rw [zero_add, zero_add, mul_pow, mul_div_cancel_right₀ _ (sq_pos_of_pos hσn).ne',
      ← Real.rpow_natCast r 2, Nat.cast_ofNat]
  rw [hratio, ← Real.rpow_mul hr.le]
  congr 1
  ring

/-- Discriminative coordinate ($a = 0$) specialization of the exact guided factor in terms of
consecutive positive noise scales $\sigma_n, \sigma_{n+1} > 0$:
$\Phi_w(0, b, w, \sigma_n, \sigma_{n+1}) =
(\sigma_{n+1}/\sigma_n)^{1+w} ((b + \sigma_n^2)/(b + \sigma_{n+1}^2))^{w/2}$. -/
theorem exactGuidedFactor_discriminative_ratio (b : ℝ) {σn σn1 : ℝ} (hσn : 0 < σn)
    (hσn1 : 0 < σn1) (w : ℝ) :
    exactGuidedFactor 0 b w σn σn1 =
      (σn1 / σn) ^ (1 + w) * ((b + σn ^ 2) / (b + σn1 ^ 2)) ^ (w / 2) := by
  have hmul_eq : (σn1 / σn) * σn = σn1 := div_mul_cancel₀ σn1 hσn.ne'
  rw [← hmul_eq, exactGuidedFactor_discriminative b hσn (div_pos hσn1 hσn) w, hmul_eq]

/-- Terminal pure-layer asymptotics of the discriminative exact guided factor: for $b > 0$ and
fixed noise ratio $r > 0$, $\Phi_w(0, b, w, \sigma_n, r\sigma_n) \to r^{1+w}$ as
$\sigma_n \to 0^+$. -/
theorem tendsto_exactGuidedFactor_discriminative {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (w : ℝ) :
    Filter.Tendsto (fun σn ↦ exactGuidedFactor 0 b w σn (r * σn))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r ^ (1 + w))) := by
  have hbase_cont : ContinuousAt (fun σn : ℝ ↦ (b + σn ^ 2) / (b + (r * σn) ^ 2)) 0 := by
    refine (continuousAt_const.add (continuous_pow 2).continuousAt).div
      (continuousAt_const.add
        ((continuous_const.mul continuous_id).pow 2).continuousAt) ?_
    simp [hb.ne']
  have hbase_val : (b + (0 : ℝ) ^ 2) / (b + (r * 0) ^ 2) = 1 := by
    simp [hb.ne']
  have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ (w / 2)) 1 :=
    Real.continuousAt_rpow_const 1 (w / 2) (Or.inl one_ne_zero)
  have hfactor : Filter.Tendsto
      (fun σn : ℝ ↦ r ^ (1 + w) * ((b + σn ^ 2) / (b + (r * σn) ^ 2)) ^ (w / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r ^ (1 + w))) := by
    have h1 : Filter.Tendsto (fun σn : ℝ ↦ (b + σn ^ 2) / (b + (r * σn) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [hbase_val] using hbase_cont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun σn ↦ ((b + σn ^ 2) / (b + (r * σn) ^ 2)) ^ (w / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [Function.comp_def] using hrpow_cont.tendsto.comp h1
    simpa using tendsto_const_nhds.mul h2
  refine hfactor.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σn hσn
  exact (exactGuidedFactor_discriminative b (Set.mem_Ioi.mp hσn) hr w).symm

/-- Contraction bound on a discriminative coordinate ($a = 0$): for $b \ge 0$, $w \ge 0$, and
$0 < \sigma_{n+1} \le \sigma_n$, the exact guided factor satisfies $\Phi_w \le 1$. -/
theorem exactGuidedFactor_discriminative_le_one {b w σn σn1 : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hσn1 : 0 < σn1) (hσ : σn1 ≤ σn) :
    exactGuidedFactor 0 b w σn σn1 ≤ 1 := by
  have hσn : 0 < σn := lt_of_lt_of_le hσn1 hσ
  have hr_pos : 0 < σn1 / σn := div_pos hσn1 hσn
  have hr_le : σn1 / σn ≤ 1 := (div_le_one hσn).mpr hσ
  rw [exactGuidedFactor_discriminative_ratio b hσn hσn1 w]
  have hr_split : (σn1 / σn) ^ (1 + w) =
      (σn1 / σn) * ((σn1 ^ 2 / σn ^ 2) ^ (w / 2)) := by
    have hsq : σn1 ^ 2 / σn ^ 2 = (σn1 / σn) ^ (2 : ℝ) := by
      rw [← div_pow, ← Real.rpow_natCast (σn1 / σn) 2, Nat.cast_ofNat]
    rw [hsq, ← Real.rpow_mul hr_pos.le]
    have hexp : 2 * (w / 2) = w := by ring
    rw [hexp, Real.rpow_add hr_pos 1 w, Real.rpow_one]
  rw [hr_split, mul_assoc, ← Real.mul_rpow (div_nonneg (sq_nonneg σn1) (sq_nonneg σn))
    (div_nonneg (add_nonneg hb (sq_nonneg σn)) (add_nonneg hb (sq_nonneg σn1)))]
  have hbase_le : (σn1 ^ 2 / σn ^ 2) * ((b + σn ^ 2) / (b + σn1 ^ 2)) ≤ 1 := by
    rw [div_mul_div_comm]
    have hden_pos : 0 < σn ^ 2 * (b + σn1 ^ 2) :=
      mul_pos (sq_pos_of_pos hσn) (add_pos_of_nonneg_of_pos hb (sq_pos_of_pos hσn1))
    rw [div_le_one hden_pos]
    have hsq_le : σn1 ^ 2 ≤ σn ^ 2 := sq_le_sq' (by linarith) hσ
    nlinarith
  have hbase_nonneg : 0 ≤ (σn1 ^ 2 / σn ^ 2) * ((b + σn ^ 2) / (b + σn1 ^ 2)) :=
    mul_nonneg (div_nonneg (sq_nonneg σn1) (sq_nonneg σn))
      (div_nonneg (add_nonneg hb (sq_nonneg σn)) (add_nonneg hb (sq_nonneg σn1)))
  have hrpow_le :
      ((σn1 ^ 2 / σn ^ 2) * ((b + σn ^ 2) / (b + σn1 ^ 2))) ^ (w / 2) ≤ 1 :=
    Real.rpow_le_one hbase_nonneg hbase_le (by linarith)
  have hrpow_nonneg :
      0 ≤ ((σn1 ^ 2 / σn ^ 2) * ((b + σn ^ 2) / (b + σn1 ^ 2))) ^ (w / 2) :=
    Real.rpow_nonneg hbase_nonneg (w / 2)
  nlinarith

end ExactGuidedFactor

/-! ### Reverse variance ordering and continuous target instability -/

section ReverseOrdering

/-- Along a reversed singular coordinate ($b = 0$) at $\sigma \ne 0$, the guided exponent simplifies
to $(1 + w) A(\sigma) - w$. -/
theorem guidedExponent_reverse_singular (a w : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    guidedExponent a 0 w σ = (1 + w) * residualFactor a σ - w := by
  rw [guidedExponent_eq, residualFactor_zero_var hσ, mul_one]

/-- Along a reversed singular coordinate ($b = 0 < a$), the guided exponent tends to $-w$ as
$\sigma \to 0^+$ (strictly negative for every $w > 0$). -/
theorem tendsto_guidedExponent_reverse_singular {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Filter.Tendsto (guidedExponent a 0 w) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-w)) := by
  have hrhs : Filter.Tendsto (fun σ ↦ (1 + w) * residualFactor a σ - w)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-w)) := by
    have h0 : (1 + w) * (0 : ℝ) - w = -w := by ring
    rw [← h0]
    exact (tendsto_const_nhds.mul (tendsto_residualFactor_nhdsWithin_zero ha)).sub
      tendsto_const_nhds
  refine hrhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (guidedExponent_reverse_singular a w (Set.mem_Ioi.mp hσ).ne').symm

/-- Terminal expansion of the continuous guided flow in the reversed singular regime ($b = 0 < a$,
$w > 0$): for any initial noise scale $\sigma_0 > 0$, the exact guided factor
$\Phi_w(a, 0, w, \sigma_0, \sigma)$ diverges to $+\infty$ as $\sigma \to 0^+$. -/
theorem tendsto_exactGuidedFactor_reverse_singular_atTop {a w σ0 : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hσ0 : 0 < σ0) :
    Filter.Tendsto (fun σ ↦ exactGuidedFactor a 0 w σ0 σ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  let C : ℝ := (a / (a + σ0 ^ 2)) ^ ((1 + w) / 2) * (σ0 ^ 2) ^ (w / 2)
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos (div_pos ha (add_pos ha (sq_pos_of_pos hσ0))) _)
      (Real.rpow_pos_of_pos (sq_pos_of_pos hσ0) _)
  have hleft_cont : ContinuousAt
      (fun σ : ℝ ↦ ((a + σ ^ 2) / (a + σ0 ^ 2)) ^ ((1 + w) / 2) * (σ0 ^ 2) ^ (w / 2)) 0 := by
    have hbase : ContinuousAt (fun σ : ℝ ↦ (a + σ ^ 2) / (a + σ0 ^ 2)) 0 :=
      (continuousAt_const.add (continuous_pow 2).continuousAt).div continuousAt_const
        (add_pos ha (sq_pos_of_pos hσ0)).ne'
    have hbase_ne : (a + (0 : ℝ) ^ 2) / (a + σ0 ^ 2) ≠ 0 := by
      simp [ha.ne', (add_pos ha (sq_pos_of_pos hσ0)).ne']
    exact (hbase.rpow_const (Or.inl hbase_ne)).mul continuousAt_const
  have hleft : Filter.Tendsto
      (fun σ : ℝ ↦ ((a + σ ^ 2) / (a + σ0 ^ 2)) ^ ((1 + w) / 2) * (σ0 ^ 2) ^ (w / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
    have hval : ((a + (0 : ℝ) ^ 2) / (a + σ0 ^ 2)) ^ ((1 + w) / 2) * (σ0 ^ 2) ^ (w / 2) = C := by
      simp [C]
    simpa only [hval] using hleft_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hright : Filter.Tendsto (fun σ : ℝ ↦ σ ^ (-w))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hw)
  refine (Filter.Tendsto.pos_mul_atTop hC_pos hleft hright).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ_pos : 0 < σ := Set.mem_Ioi.mp hσ
  rw [exactGuidedFactor_eq, zero_add, zero_add,
    Real.div_rpow (sq_nonneg σ0) (sq_nonneg σ) (w / 2)]
  have hpow : (σ ^ 2) ^ (w / 2) = σ ^ w := by
    rw [← Real.rpow_natCast σ 2, Nat.cast_ofNat, ← Real.rpow_mul hσ_pos.le]
    congr 1
    ring
  rw [hpow, Real.rpow_neg hσ_pos.le w, div_eq_mul_inv]
  ring

/-- Strict variance antitonicity of the normalized residual factor at nonzero noise $\sigma \ne 0$:
$0 \le b < a$ implies $A(\sigma) < B(\sigma)$. -/
theorem residualFactor_strictAnti_var {a b σ : ℝ} (hb : 0 ≤ b) (hba : b < a) (hσ : σ ≠ 0) :
    residualFactor a σ < residualFactor b σ := by
  rw [residualFactor_eq, residualFactor_eq]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact div_lt_div_of_pos_left hσ2 (by linarith) (by linarith)

/-- Reverse ordering with positive variances ($0 < b < a$): at every nonzero noise scale
$\sigma \ne 0$ one has $A(\sigma) < B(\sigma)$, so sufficiently large guidance weights
$w > A(\sigma) / (B(\sigma) - A(\sigma))$ create finite-noise expansion ($\mu_w(\sigma) < 0$),
whereas in the terminal limit $\sigma \to 0^+$ the coordinate still freezes ($\mu_w \to 0$). -/
theorem guidedExponent_reverse_finite_window {a b w σ : ℝ} (hb : 0 < b) (hba : b < a)
    (hσ : σ ≠ 0) :
    residualFactor a σ < residualFactor b σ ∧
      (residualFactor a σ / (residualFactor b σ - residualFactor a σ) < w →
        guidedExponent a b w σ < 0) ∧
      Filter.Tendsto (guidedExponent a b w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlt : residualFactor a σ < residualFactor b σ :=
    residualFactor_strictAnti_var hb.le hba hσ
  refine ⟨hlt, ?_, tendsto_guidedExponent_tangential (lt_trans hb hba) hb w⟩
  intro hw_gt
  have hdiff_pos : 0 < residualFactor b σ - residualFactor a σ := sub_pos.mpr hlt
  have hmul_gt : residualFactor a σ < w * (residualFactor b σ - residualFactor a σ) :=
    (div_lt_iff₀ hdiff_pos).mp hw_gt
  rw [guidedExponent_eq_add_sub]
  linarith

end ReverseOrdering

end Papers.arxiv_2607_07665
