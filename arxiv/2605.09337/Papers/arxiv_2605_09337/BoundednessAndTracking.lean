module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2605_09337.DriftProcess

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Floor

/-!
# Staleness Domination, Robbins–Siegmund Convergence, and One-Step Tracking Recursion

This module formalizes Assumption 5, Appendix A Theorem A.1, and Appendix B.3 Proposition B.5 of
`arXiv:2605.09337v1` under standard Lean axioms:

1. **$L^2$-dominated staleness (`IsL2DominatedStaleness`)**: Assumption 5, square-integrability
   of the dominating random delay $\tau$, and floor-based conversion from real-valued dominating
   variables.
2. **Robbins–Siegmund convergence theorem (`robbins_siegmund_ae_converges_and_summable`)**:
   Appendix A Theorem A.1 instantiated from
   `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto`.
3. **Tracking error and one-step conditional mean-square recursion (`trackingError`,
   `trackingDelaySum`, `trackingCoeffA`, `trackingCoeffB`, `trackingNoiseTermC`,
   `trackingDelayTermD`, `condExp_norm_sq_trackingError_succ_master`,
   `condExp_norm_sq_trackingError_succ_le`)**: delayed iterate movement bound and Proposition B.5
   (including the $K_{4,\lambda} \lambda_n^2$ Taylor-bias variance term).

## Main declarations

* `Papers.arxiv_2605_09337.IsL2DominatedStaleness`,
  `Papers.arxiv_2605_09337.IsL2DominatedStaleness.integrable_sq`,
  `Papers.arxiv_2605_09337.IsL2DominatedStaleness.of_real_dom`.
* `Papers.arxiv_2605_09337.robbins_siegmund_ae_converges_and_summable`.
* `Papers.arxiv_2605_09337.trackingError`,
  `Papers.arxiv_2605_09337.trackingDelaySum`,
  `Papers.arxiv_2605_09337.trackingCoeffA`,
  `Papers.arxiv_2605_09337.trackingCoeffB`,
  `Papers.arxiv_2605_09337.trackingNoiseTermC`,
  `Papers.arxiv_2605_09337.trackingDelayTermD`.
* `Papers.arxiv_2605_09337.IsTwoTimescaleDriftProcess.norm_sq_x_delayed_sub_le`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_trackingError_succ_master`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_trackingError_succ_le`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Assumption 5 (`\label{ass:delay}`, lines 631–636): `IsL2DominatedStaleness`.
  * Theorem A.1 (`\label{Robbins Siegmund}`, lines 2899–2924):
    `robbins_siegmund_ae_converges_and_summable`.
  * Proposition B.5 (`\label{prop:enbound}`, lines 3667–3962):
    `condExp_norm_sq_trackingError_succ_master`, `condExp_norm_sq_trackingError_succ_le`.

## Formalization Notes

* Proposition B.5 (`\label{prop:enbound}`, line 3697) inherits the explicit
  $+2 K_{4,\lambda} \beta_n^2 \lambda_n^2$ term from the repaired zeroth-order conditional second
  moment bound in `DriftProcess.lean`.
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

/-! ### 1. Assumption 5: $L^2$-Dominated Staleness -/

/-- Assumption 5 (`\label{ass:delay}`, lines 631–636): there exists a nonnegative integer-valued
measurable random variable $\tau$ with $\mathbb{E}[\tau^2] < \infty$ such that
$\tau_n^{(w)} \le \tau$ almost surely for every $w \in \mathrm{Fin}\,N$ and $n \ge 1$. -/
def IsL2DominatedStaleness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (τ_w : ℕ → Ω → Fin N → ℕ) (τ : Ω → ℕ) : Prop :=
  Measurable τ ∧ MemLp (fun ω ↦ (τ ω : ℝ)) 2 μ ∧
    ∀ w : Fin N, ∀ n ≥ 1, ∀ᵐ ω ∂μ, τ_w n ω w ≤ τ ω

/-- Definitional expansion of `IsL2DominatedStaleness`. -/
theorem isL2DominatedStaleness_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (τ_w : ℕ → Ω → Fin N → ℕ) (τ : Ω → ℕ) :
    IsL2DominatedStaleness μ τ_w τ =
      (Measurable τ ∧ MemLp (fun ω ↦ (τ ω : ℝ)) 2 μ ∧
        ∀ w : Fin N, ∀ n ≥ 1, ∀ᵐ ω ∂μ, τ_w n ω w ≤ τ ω) := by rfl

/-- Characterization of `IsL2DominatedStaleness`. -/
@[simp, grind =]
theorem isL2DominatedStaleness_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} :
    IsL2DominatedStaleness μ τ_w τ ↔
      Measurable τ ∧ MemLp (fun ω ↦ (τ ω : ℝ)) 2 μ ∧
        ∀ w : Fin N, ∀ n ≥ 1, ∀ᵐ ω ∂μ, τ_w n ω w ≤ τ ω := by rfl

namespace IsL2DominatedStaleness

/-- Under `IsL2DominatedStaleness`, the squared dominating delay $\tau^2$ is $\mu$-integrable. -/
theorem integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (h : IsL2DominatedStaleness μ τ_w τ) :
    Integrable (fun ω ↦ (τ ω : ℝ) ^ 2) μ :=
  h.2.1.integrable_sq

/-- If $\tau_0^{(w)} = 0$, then `IsL2DominatedStaleness` extends the a.s. domination
$\tau_n^{(w)} \le \tau$ to all $n \ge 0$. -/
theorem ae_le_of_zero_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} (h : IsL2DominatedStaleness μ τ_w τ)
    (h0 : ∀ ω w, τ_w 0 ω w ≤ 0) (w : Fin N) (n : ℕ) :
    ∀ᵐ ω ∂μ, τ_w n ω w ≤ τ ω := by
  rcases n with _ | k
  · exact ae_of_all _ fun ω ↦ (h0 ω w).trans (Nat.zero_le _)
  · exact h.2.2 w (k + 1) (Nat.succ_pos k)

/-- Bridge from any real-valued $L^2$ dominating random variable $\tau_{\mathrm{real}} \ge 0$ to
the integer-valued dominating variable $\tau(\omega) = \lfloor \max(0, \tau_{\mathrm{real}}(\omega))
\rfloor_+$. -/
theorem of_real_dom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ_real : Ω → ℝ}
    (hmeas : Measurable τ_real) (hL2 : MemLp τ_real 2 μ) (hnonneg : 0 ≤ᵐ[μ] τ_real)
    (hdom : ∀ w : Fin N, ∀ n ≥ 1, ∀ᵐ ω ∂μ, (τ_w n ω w : ℝ) ≤ τ_real ω) :
    IsL2DominatedStaleness μ τ_w (fun ω ↦ ⌊max 0 (τ_real ω)⌋₊) := by
  have hmeas_floor : Measurable (fun ω ↦ ⌊max 0 (τ_real ω)⌋₊) :=
    (measurable_const.max hmeas).nat_floor
  refine ⟨hmeas_floor, ?_, fun w n hn ↦ ?_⟩
  · have hmeas_cast : AEStronglyMeasurable (fun ω ↦ (⌊max 0 (τ_real ω)⌋₊ : ℝ)) μ :=
      ((measurable_from_top.comp hmeas_floor).aestronglyMeasurable)
    refine hL2.mono' hmeas_cast ?_
    filter_upwards [hnonneg] with ω hω
    have hmax : max 0 (τ_real ω) = τ_real ω := max_eq_right hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), hmax]
    exact Nat.floor_le hω
  · filter_upwards [hdom w n hn] with ω hω
    exact Nat.le_floor (hω.trans (le_max_right 0 (τ_real ω)))

end IsL2DominatedStaleness

/-! ### 2. Appendix A, Theorem A.1: Robbins–Siegmund Convergence -/

/-- **Theorem A.1** (`\label{Robbins Siegmund}`, lines 2899–2924): for nonnegative adapted
processes $X, Y, Z$ with $X_n \in L^1(\mu)$ and a nonnegative summable deterministic sequence
$(a_n)$ satisfying $\mathbb{E}[X_{n+1} \mid \mathcal{F}_n] \le (1 + a_n) X_n - Y_n + Z_n$ a.s.
and $\sum_n Z_n < \infty$ a.s., the sequence $(X_n)$ converges a.s. to a finite nonnegative limit
and $\sum_n Y_n < \infty$ a.s. -/
theorem robbins_siegmund_ae_converges_and_summable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X Y Z : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hY_adp : StronglyAdapted ℱ Y)
    (hZ_adp : StronglyAdapted ℱ Z)
    (hX_int : ∀ n, Integrable (X n) μ)
    (hX_nonneg : ∀ n, 0 ≤ᵐ[μ] X n) (hY_nonneg : ∀ n, 0 ≤ᵐ[μ] Y n)
    (hZ_nonneg : ∀ n, 0 ≤ᵐ[μ] Z n)
    (ha_nonneg : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hZ_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦ Z n ω))
    (hrec : ∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n) * X n ω - Y n ω + Z n ω) :
    (∀ᵐ ω ∂μ, ∃ x_lim ≥ 0, Tendsto (fun n ↦ X n ω) atTop (𝓝 x_lim)) ∧
      (∀ᵐ ω ∂μ, Summable (fun n ↦ Y n ω)) := by
  have hasm : IsAlmostSupermartingale X (fun n _ ↦ a n) Y Z ℱ μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hX_adp, fun _ ↦ stronglyMeasurable_const, hY_adp, hZ_adp, hX_int, hX_nonneg,
        fun n ↦ ae_of_all _ fun _ ↦ ha_nonneg n, hY_nonneg, hZ_nonneg, hrec⟩
  have hres := hasm.ae_summable_and_exists_tendsto (ae_of_all _ fun _ ↦ ha_sum) hZ_sum
  exact ⟨hres.2, hres.1⟩

/-! ### 3. Tracking Error and Auxiliary Coefficients (Proposition B.5) -/

/-- Fast-timescale gradient tracking error $e_n^{(w)} := y_n^{(w)} - (A^{(w)})^\top \nabla f(x_n)$
for worker $w$ (`\label{prop:enbound}`, line 3671). -/
noncomputable def trackingError {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  y w - dictTranspose A w (gradf x)

/-- Definitional expansion of `trackingError`. -/
theorem trackingError_def {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) :
    trackingError A gradf x y w = y w - dictTranspose A w (gradf x) := by rfl

/-- Coordinatewise formula for `trackingError`. -/
@[simp, grind =]
theorem trackingError_apply {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N) (j : Fin m) :
    trackingError A gradf x y w j = y w j - inner ℝ (A w j) (gradf x) := by rfl

/-- Cumulative squared-delay step-size sum
$\tau_{\mathrm{val}} \sum_{k = n - \tau_{\mathrm{val}}}^{n - 1} \alpha_k^2$
appearing in Proposition B.5 and Lemma B.7. -/
def trackingDelaySum (α : ℕ → ℝ) (n τ_val : ℕ) : ℝ :=
  (τ_val : ℝ) * ∑ k ∈ Finset.Ico (n - τ_val) n, α k ^ 2

/-- Definitional expansion of `trackingDelaySum`. -/
theorem trackingDelaySum_def (α : ℕ → ℝ) (n τ_val : ℕ) :
    trackingDelaySum α n τ_val = (τ_val : ℝ) * ∑ k ∈ Finset.Ico (n - τ_val) n, α k ^ 2 := by rfl

/-- `trackingDelaySum` is nonnegative. -/
theorem trackingDelaySum_nonneg (α : ℕ → ℝ) (n τ_val : ℕ) :
    0 ≤ trackingDelaySum α n τ_val :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `trackingDelaySum` vanishes at step $n = 0$. -/
@[simp, grind =]
theorem trackingDelaySum_zero_left (α : ℕ → ℝ) (τ_val : ℕ) :
    trackingDelaySum α 0 τ_val = 0 := by
  simp [trackingDelaySum_def]

/-- `trackingDelaySum` vanishes when the delay is zero. -/
@[simp, grind =]
theorem trackingDelaySum_zero_right (α : ℕ → ℝ) (n : ℕ) :
    trackingDelaySum α n 0 = 0 := by
  simp [trackingDelaySum_def]

/-- Contraction coefficient $A_n = 2 \beta_n - c_2 \beta_n - 4 K_2 \beta_n^2 - \beta_n^2$
from Proposition B.5 (`\label{prop:enbound}`, line 3686). -/
def trackingCoeffA (c2 K2 β_n : ℝ) : ℝ :=
  2 * β_n - c2 * β_n - 4 * K2 * β_n ^ 2 - β_n ^ 2

/-- Definitional expansion of `trackingCoeffA`. -/
theorem trackingCoeffA_def :
    trackingCoeffA = fun c2 K2 β_n ↦ 2 * β_n - c2 * β_n - 4 * K2 * β_n ^ 2 - β_n ^ 2 := by rfl

/-- Evaluation formula for `trackingCoeffA`. -/
@[simp, grind =]
theorem trackingCoeffA_apply (c2 K2 β_n : ℝ) :
    trackingCoeffA c2 K2 β_n = 2 * β_n - c2 * β_n - 4 * K2 * β_n ^ 2 - β_n ^ 2 := by rfl

/-- Linear drift perturbation coefficient $B_n = 2 \bar{A} L K_5 \alpha_n$
from Proposition B.5 (`\label{prop:enbound}`, line 3690). -/
def trackingCoeffB (A_bar L K5 α_n : ℝ) : ℝ :=
  2 * A_bar * L * K5 * α_n

/-- Definitional expansion of `trackingCoeffB`. -/
theorem trackingCoeffB_def :
    trackingCoeffB = fun A_bar L K5 α_n ↦ 2 * A_bar * L * K5 * α_n := by rfl

/-- Evaluation formula for `trackingCoeffB`. -/
@[simp, grind =]
theorem trackingCoeffB_apply (A_bar L K5 α_n : ℝ) :
    trackingCoeffB A_bar L K5 α_n = 2 * A_bar * L * K5 * α_n := by rfl

/-- Deterministic noise-and-bias forcing term $C_n$ from Proposition B.5
(`\label{prop:enbound}`, lines 3693–3698), including the explicit
$2 K_{4,\lambda} \beta_n^2 \lambda_n^2$ Taylor-bias variance term. -/
noncomputable def trackingNoiseTermC (c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 : ℝ) : ℝ :=
  2 * K3 * β_n ^ 2 / lam_n ^ 2 + (β_n / c2) * K1 ^ 2 * lam_n ^ 2 +
    2 * α_n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 + 2 * K4 * β_n ^ 2 +
    2 * K4_lam * β_n ^ 2 * lam_n ^ 2

/-- Definitional expansion of `trackingNoiseTermC`. -/
theorem trackingNoiseTermC_def :
    trackingNoiseTermC = fun c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 ↦
      2 * K3 * β_n ^ 2 / lam_n ^ 2 + (β_n / c2) * K1 ^ 2 * lam_n ^ 2 +
        2 * α_n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 + 2 * K4 * β_n ^ 2 +
        2 * K4_lam * β_n ^ 2 * lam_n ^ 2 := by rfl

/-- Evaluation formula for `trackingNoiseTermC`. -/
@[simp, grind =]
theorem trackingNoiseTermC_apply (c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 : ℝ) :
    trackingNoiseTermC c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 =
      2 * K3 * β_n ^ 2 / lam_n ^ 2 + (β_n / c2) * K1 ^ 2 * lam_n ^ 2 +
        2 * α_n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 + 2 * K4 * β_n ^ 2 +
        2 * K4_lam * β_n ^ 2 * lam_n ^ 2 := by rfl

/-- Delay perturbation term $D_n$ from Proposition B.5 (`\label{prop:enbound}`, lines 3701–3705). -/
def trackingDelayTermD (K2 L A_bar K5 : ℝ) (α : ℕ → ℝ) (β_n : ℝ) (n τ_val : ℕ) : ℝ :=
  (4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * β_n ^ 2 + L ^ 2 * A_bar ^ 2 * K5 ^ 2) *
    trackingDelaySum α n τ_val

/-- Definitional expansion of `trackingDelayTermD`. -/
theorem trackingDelayTermD_def :
    trackingDelayTermD = fun K2 L A_bar K5 α β_n n τ_val ↦
      (4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * β_n ^ 2 + L ^ 2 * A_bar ^ 2 * K5 ^ 2) *
        trackingDelaySum α n τ_val := by rfl

/-- Evaluation formula for `trackingDelayTermD`. -/
@[simp, grind =]
theorem trackingDelayTermD_apply (K2 L A_bar K5 : ℝ) (α : ℕ → ℝ) (β_n : ℝ) (n τ_val : ℕ) :
    trackingDelayTermD K2 L A_bar K5 α β_n n τ_val =
      (4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * β_n ^ 2 + L ^ 2 * A_bar ^ 2 * K5 ^ 2) *
        trackingDelaySum α n τ_val := by rfl

/-- Nonnegativity of `trackingDelayTermD` when `0 ≤ K2`. -/
theorem trackingDelayTermD_nonneg {K2 : ℝ} (hK2 : 0 ≤ K2) (L A_bar K5 : ℝ)
    (α : ℕ → ℝ) (β_n : ℝ) (n τ_val : ℕ) :
    0 ≤ trackingDelayTermD K2 L A_bar K5 α β_n n τ_val := by
  rw [trackingDelayTermD_apply]
  exact mul_nonneg (by positivity) (trackingDelaySum_nonneg α n τ_val)

/-! ### 4. Delayed Iterate Movement Bound and Proposition B.5 -/

namespace IsTwoTimescaleDriftProcess

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
  {A : WorkerDictionary d N m} {A_adv : Finset (Fin N)}
  {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {α β lam : ℕ → ℝ}
  {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
  {τ_w : ℕ → Ω → Fin N → ℕ}
  {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
  {K1 K2 K3 K4 K4_lam K5 : ℝ}

/-- Strong adaptedness of the tracking error $e_n^{(w)} = y_n^{(w)} - (A^{(w)})^\top \nabla f(x_n)$
to $\mathcal{F}_n$. -/
theorem adapted_trackingError
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L) (w : Fin N) :
    StronglyAdapted ℱ (fun n ω ↦ trackingError A gradf (x n ω) (y n ω) w) := fun n ↦ by
  have heq : (fun ω ↦ trackingError A gradf (x n ω) (y n ω) w) =
      fun ω ↦ y n ω w - dictTranspose A w (gradf (x n ω)) :=
    funext fun ω ↦ trackingError_def A gradf (x n ω) (y n ω) w
  dsimp only
  rw [heq]
  exact (hp.adapted_y w n).sub
    ((continuous_dictTranspose A w).comp_stronglyMeasurable (hp.stronglyMeasurable_gradf_x hf n))

/-- Square-integrability `MemLp` of the tracking error $e_n^{(w)}$ for honest workers
$w \in \mathcal{A}^c$. -/
theorem memLp_trackingError [IsFiniteMeasure μ]
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ trackingError A gradf (x n ω) (y n ω) w) 2 μ := by
  have heq : (fun ω ↦ trackingError A gradf (x n ω) (y n ω) w) =
      fun ω ↦ y n ω w - dictTransposeCLM A w (gradf (x n ω)) :=
    funext fun ω ↦ by rw [trackingError_def, dictTransposeCLM_apply]
  rw [heq]
  exact (hp.memLp_y hw hy₀ n).sub ((dictTransposeCLM A w).comp_memLp' (hp.memLp_gradf_x hf hx₀ n))

/-- Telescoping identity for slow-timescale iterate increments over `[a, b]`. -/
private theorem x_sub_eq_sum_Ico
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    {a b : ℕ} (hab : a ≤ b) (ω : Ω) :
    x b ω - x a ω = ∑ k ∈ Finset.Ico a b, α k • g_tilde k ω := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hak : a ≤ k := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hak, ← ih hak, hp.step_x k ω]
      abel

/-- Delayed iterate movement bound (lines 3656 and 3853–3868): when $\alpha_k \ge 0$ for all $k$,
$\|x_{n - \tau_n^{(w)}} - x_n\|^2 \le K_5^2 \, \tau_n^{(w)}
\sum_{k = n - \tau_n^{(w)}}^{n - 1} \alpha_k^2$. -/
theorem norm_sq_x_delayed_sub_le
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hα : ∀ k, 0 ≤ α k) (n : ℕ) (ω : Ω) (w : Fin N) :
    ‖x (n - τ_w n ω w) ω - x n ω‖ ^ 2 ≤ K5 ^ 2 * trackingDelaySum α n (τ_w n ω w) := by
  have hle : n - τ_w n ω w ≤ n := Nat.sub_le n (τ_w n ω w)
  have hnorm : ‖x (n - τ_w n ω w) ω - x n ω‖ ≤
      K5 * ∑ k ∈ Finset.Ico (n - τ_w n ω w) n, α k := by
    rw [norm_sub_rev, hp.x_sub_eq_sum_Ico hle ω, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hα k), mul_comm]
    exact mul_le_mul_of_nonneg_right (hp.norm_g_tilde_le k ω) (hα k)
  have hcs : (∑ k ∈ Finset.Ico (n - τ_w n ω w) n, α k) ^ 2 ≤
      ((Finset.Ico (n - τ_w n ω w) n).card : ℝ) *
        ∑ k ∈ Finset.Ico (n - τ_w n ω w) n, α k ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (n - τ_w n ω w) n) (fun _ ↦ (1 : ℝ)) α
  have hcard : (Finset.Ico (n - τ_w n ω w) n).card = τ_w n ω w := by
    rw [Nat.card_Ico, Nat.sub_sub_self (hp.τ_le n ω w)]
  rw [hcard] at hcs
  have hsq : ‖x (n - τ_w n ω w) ω - x n ω‖ ^ 2 ≤
      (K5 * ∑ k ∈ Finset.Ico (n - τ_w n ω w) n, α k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc ‖x (n - τ_w n ω w) ω - x n ω‖ ^ 2
      ≤ K5 ^ 2 * (∑ k ∈ Finset.Ico (n - τ_w n ω w) n, α k) ^ 2 := by
        simpa only [mul_pow] using hsq
    _ ≤ K5 ^ 2 * ((τ_w n ω w : ℝ) * ∑ k ∈ Finset.Ico (n - τ_w n ω w) n, α k ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg K5)
    _ = K5 ^ 2 * trackingDelaySum α n (τ_w n ω w) := by rw [trackingDelaySum_def]

end IsTwoTimescaleDriftProcess

/-- Pull-out identity for conditional expectation of an inner product on `EuclideanSpace ℝ (Fin k)`
when the left factor is `ℱ n`-strongly measurable and both factors lie in $L^2(\mu)$. -/
private theorem condExp_inner_of_stronglyMeasurable_left {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {k : ℕ} {n : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin k)}
    (hu_meas : StronglyMeasurable[ℱ n] u) (hu_L2 : MemLp u 2 μ) (hv_L2 : MemLp v 2 μ) :
    μ[fun ω ↦ inner ℝ (u ω) (v ω) | ℱ n] =ᵐ[μ] fun ω ↦ inner ℝ (u ω) (μ[v | ℱ n] ω) := by
  have hv_int : Integrable v μ := hv_L2.integrable one_le_two
  have hcoord_u_meas : ∀ j : Fin k, StronglyMeasurable[ℱ n] (fun ω ↦ u ω j) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
      hu_meas
  have hcoord_u_L2 : ∀ j : Fin k, MemLp (fun ω ↦ u ω j) 2 μ := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp_memLp' hu_L2
  have hcoord_v_L2 : ∀ j : Fin k, MemLp (fun ω ↦ v ω j) 2 μ := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp_memLp' hv_L2
  have hcoord_mul_int : ∀ j : Fin k, Integrable (fun ω ↦ u ω j * v ω j) μ := fun j ↦
    (hcoord_u_L2 j).integrable_mul (hcoord_v_L2 j)
  have hcoord_ce : ∀ j : Fin k,
      μ[fun ω ↦ u ω j * v ω j | ℱ n] =ᵐ[μ] fun ω ↦ u ω j * (μ[v | ℱ n] ω) j := fun j ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hcoord_u_meas j) (hcoord_mul_int j)
      ((hcoord_v_L2 j).integrable one_le_two)
    have hproj := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp_condExp_comm
      (m := ℱ n) hv_int
    filter_upwards [hpull, hproj] with ω hp hpr
    change μ[(fun ω' ↦ u ω' j) * (fun ω' ↦ v ω' j) | ℱ n] ω = _
    rw [hp, Pi.mul_apply]
    have hpr' : (μ[v | ℱ n] ω) j = μ[fun ω' ↦ v ω' j | ℱ n] ω := hpr
    rw [hpr']
  have hinner_eq : (fun ω ↦ inner ℝ (u ω) (v ω)) =
      ∑ j : Fin k, fun ω ↦ u ω j * v ω j := by
    ext ω; simp [PiLp.inner_apply, Finset.sum_apply, mul_comm]
  rw [hinner_eq]
  have hsum := condExp_finsetSum (s := Finset.univ) (f := fun j ω ↦ u ω j * v ω j)
    (fun j _ ↦ hcoord_mul_int j) (ℱ n)
  have hall : (∑ j : Fin k, μ[fun ω ↦ u ω j * v ω j | ℱ n]) =ᵐ[μ]
      ∑ j : Fin k, fun ω ↦ u ω j * (μ[v | ℱ n] ω) j :=
    eventuallyEq_sum fun j _ ↦ hcoord_ce j
  filter_upwards [hsum, hall] with ω hs ha
  rw [hs, ha]
  simp [PiLp.inner_apply, Finset.sum_apply, mul_comm]

/-- Master conditional one-step tracking-error inequality prior to applying Young's inequality on
the bias inner product `2 * β n * ⟪e_n, B_n⟫` (shared by Proposition B.5 and Theorem B.6). -/
theorem condExp_norm_sq_trackingError_succ_master {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hα : ∀ k, 0 ≤ α k) {n : ℕ} (hβ : 0 ≤ β n) :
    μ[fun ω ↦ ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        (1 - 2 * β n + 4 * K2 * β n ^ 2 + β n ^ 2) *
          ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
        2 * β n * inner ℝ (trackingError A gradf (x n ω) (y n ω) w) (B_bias n ω w) +
        trackingCoeffB A_bar L K5 (α n) * ‖trackingError A gradf (x n ω) (y n ω) w‖ +
        (2 * K3 * β n ^ 2 / lam n ^ 2 + 2 * α n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 +
          2 * K4 * β n ^ 2 + 2 * K4_lam * β n ^ 2 * lam n ^ 2) +
        trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w) := by
  let e : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ trackingError A gradf (x n ω) (y n ω) w
  let e1 : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w
  have he_meas : StronglyMeasurable[ℱ n] e := hp.adapted_trackingError hf w n
  have he_L2 : MemLp e 2 μ := hp.memLp_trackingError hf hx₀ hw hy₀ n
  have he1_L2 : MemLp e1 2 μ := hp.memLp_trackingError hf hx₀ hw hy₀ (n + 1)
  have hh_L2 : MemLp (fun ω ↦ h_tilde n ω w) 2 μ := hp.memLp_h_tilde n w hw
  have hpt : ∀ ω, ‖e1 ω‖ ^ 2 ≤
      (‖e ω‖ ^ 2 + trackingCoeffB A_bar L K5 (α n) * ‖e ω‖ +
        2 * α n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2) +
      (2 * β n) * inner ℝ (e ω) (h_tilde n ω w) +
      (2 * β n ^ 2) * ‖h_tilde n ω w‖ ^ 2 := by
    intro ω
    let u := e ω + β n • h_tilde n ω w
    let Δ := dictTranspose A w (gradf (x n ω)) - dictTranspose A w (gradf (x (n + 1) ω))
    have he1_eq : e1 ω = u + Δ := by
      dsimp only [e1, u, Δ, e]
      rw [trackingError_def, trackingError_def, hp.step_y n ω w]
      abel
    have hΔ_norm : ‖Δ‖ ≤ A_bar * L * K5 * α n := by
      have h1 : Δ = dictTranspose A w (gradf (x n ω) - gradf (x (n + 1) ω)) :=
        (dictTranspose_sub A w _ _).symm
      rw [h1]
      calc ‖dictTranspose A w (gradf (x n ω) - gradf (x (n + 1) ω))‖
          ≤ A_bar * ‖gradf (x n ω) - gradf (x (n + 1) ω)‖ := hA.norm_dictTranspose_le w _
        _ ≤ A_bar * (L * ‖x n ω - x (n + 1) ω‖) :=
            mul_le_mul_of_nonneg_left (hf.lipschitz_grad _ _) hA.pos.le
        _ = A_bar * L * ‖α n • g_tilde n ω‖ := by
            rw [hp.step_x n ω, sub_add_cancel_left, norm_neg]; ring
        _ ≤ A_bar * L * (α n * K5) := by
            rw [norm_smul, Real.norm_of_nonneg (hα n)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hp.norm_g_tilde_le n ω) (hα n))
              (mul_nonneg hA.pos.le hf.L_pos.le)
        _ = A_bar * L * K5 * α n := by ring
    have hΔ_sq : ‖Δ‖ ^ 2 ≤ α n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 := by
      calc ‖Δ‖ ^ 2 ≤ (A_bar * L * K5 * α n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2
        _ = α n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 := by ring
    have hu_sq : ‖u‖ ^ 2 = ‖e ω‖ ^ 2 + 2 * β n * inner ℝ (e ω) (h_tilde n ω w) +
        β n ^ 2 * ‖h_tilde n ω w‖ ^ 2 := by
      dsimp only [u]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hβ, mul_pow]
      ring
    have hcross1 : inner ℝ (e ω) Δ ≤ A_bar * L * K5 * α n * ‖e ω‖ := by
      calc inner ℝ (e ω) Δ ≤ ‖e ω‖ * ‖Δ‖ := real_inner_le_norm _ _
        _ ≤ ‖e ω‖ * (A_bar * L * K5 * α n) := mul_le_mul_of_nonneg_left hΔ_norm (norm_nonneg _)
        _ = A_bar * L * K5 * α n * ‖e ω‖ := by ring
    have hcross2 : 2 * inner ℝ (β n • h_tilde n ω w) Δ ≤
        β n ^ 2 * ‖h_tilde n ω w‖ ^ 2 + ‖Δ‖ ^ 2 := by
      have h0 : 0 ≤ ‖β n • h_tilde n ω w - Δ‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ, mul_pow] at h0
      linarith
    have hcross : 2 * inner ℝ u Δ ≤
        trackingCoeffB A_bar L K5 (α n) * ‖e ω‖ + β n ^ 2 * ‖h_tilde n ω w‖ ^ 2 + ‖Δ‖ ^ 2 := by
      dsimp only [u]
      rw [inner_add_left, trackingCoeffB_apply]
      linarith
    rw [he1_eq, norm_add_sq_real]
    linarith
  let F_det : Ω → ℝ := fun ω ↦ ‖e ω‖ ^ 2 + trackingCoeffB A_bar L K5 (α n) * ‖e ω‖ +
    2 * α n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2
  have hF_meas : StronglyMeasurable[ℱ n] F_det :=
    ((he_meas.norm.pow 2).add (he_meas.norm.const_mul _)).add stronglyMeasurable_const
  have hF_int : Integrable F_det μ :=
    ((he_L2.norm.integrable_sq).add
      ((he_L2.integrable one_le_two).norm.const_mul _)).add (integrable_const _)
  have hinner_int : Integrable (fun ω ↦ inner ℝ (e ω) (h_tilde n ω w)) μ := by
    have heq : (fun ω ↦ inner ℝ (e ω) (h_tilde n ω w)) =
        fun ω ↦ ∑ j : Fin m, e ω j * h_tilde n ω w j := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    rw [heq]
    exact integrable_finsetSum _ fun j _ ↦
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp' he_L2).integrable_mul
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp_memLp' hh_L2)
  have hh_sq_int : Integrable (fun ω ↦ ‖h_tilde n ω w‖ ^ 2) μ := hh_L2.norm.integrable_sq
  have he1_sq_int : Integrable (fun ω ↦ ‖e1 ω‖ ^ 2) μ := he1_L2.norm.integrable_sq
  have hrhs_int : Integrable (F_det + (2 * β n) • (fun ω ↦ inner ℝ (e ω) (h_tilde n ω w)) +
      (2 * β n ^ 2) • (fun ω ↦ ‖h_tilde n ω w‖ ^ 2)) μ :=
    (hF_int.add (hinner_int.smul (2 * β n))).add (hh_sq_int.smul (2 * β n ^ 2))
  have hmono : μ[fun ω ↦ ‖e1 ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      μ[F_det + (2 * β n) • (fun ω ↦ inner ℝ (e ω) (h_tilde n ω w)) +
        (2 * β n ^ 2) • (fun ω ↦ ‖h_tilde n ω w‖ ^ 2) | ℱ n] :=
    condExp_mono he1_sq_int hrhs_int (ae_of_all _ fun ω ↦ hpt ω)
  have hF_ce : μ[F_det | ℱ n] = F_det := condExp_of_stronglyMeasurable (ℱ.le n) hF_meas hF_int
  have hce_inner := condExp_inner_of_stronglyMeasurable_left he_meas he_L2 hh_L2
  filter_upwards [hmono,
    condExp_add (hF_int.add (hinner_int.smul (2 * β n))) (hh_sq_int.smul (2 * β n ^ 2)) (ℱ n),
    condExp_add hF_int (hinner_int.smul (2 * β n)) (ℱ n),
    condExp_smul (μ := μ) (2 * β n) (fun ω ↦ inner ℝ (e ω) (h_tilde n ω w)) (ℱ n),
    condExp_smul (μ := μ) (2 * β n ^ 2) (fun ω ↦ ‖h_tilde n ω w‖ ^ 2) (ℱ n),
    hce_inner, hp.condExp_h_tilde n w hw, hp.condExp_norm_sq_h_tilde_le n w hw] with
      ω hle hadd1 hadd2 hsmul1 hsmul2 hcin hh_ce hh_sq
  have hce_expand :
      μ[F_det + (2 * β n) • (fun ω' ↦ inner ℝ (e ω') (h_tilde n ω' w)) +
          (2 * β n ^ 2) • (fun ω' ↦ ‖h_tilde n ω' w‖ ^ 2) | ℱ n] ω =
        F_det ω + (2 * β n) * inner ℝ (e ω)
          (dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w + B_bias n ω w) +
        (2 * β n ^ 2) * μ[fun ω' ↦ ‖h_tilde n ω' w‖ ^ 2 | ℱ n] ω := by
    rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hF_ce, hsmul1, Pi.smul_apply, smul_eq_mul,
      hsmul2, Pi.smul_apply, smul_eq_mul, hcin, hh_ce]
  let d_del := dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - dictTranspose A w (gradf (x n ω))
  have hd_sq : ‖d_del‖ ^ 2 ≤ L ^ 2 * A_bar ^ 2 * K5 ^ 2 * trackingDelaySum α n (τ_w n ω w) := by
    have hd_eq : d_del = dictTranspose A w (gradf (x (n - τ_w n ω w) ω) - gradf (x n ω)) :=
      (dictTranspose_sub A w _ _).symm
    have hd_norm : ‖d_del‖ ≤ A_bar * L * ‖x (n - τ_w n ω w) ω - x n ω‖ := by
      rw [hd_eq]
      calc ‖dictTranspose A w (gradf (x (n - τ_w n ω w) ω) - gradf (x n ω))‖
          ≤ A_bar * ‖gradf (x (n - τ_w n ω w) ω) - gradf (x n ω)‖ :=
            hA.norm_dictTranspose_le w _
        _ ≤ A_bar * (L * ‖x (n - τ_w n ω w) ω - x n ω‖) :=
            mul_le_mul_of_nonneg_left (hf.lipschitz_grad _ _) hA.pos.le
        _ = A_bar * L * ‖x (n - τ_w n ω w) ω - x n ω‖ := by ring
    calc ‖d_del‖ ^ 2 ≤ (A_bar * L * ‖x (n - τ_w n ω w) ω - x n ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd_norm 2
      _ = L ^ 2 * A_bar ^ 2 * ‖x (n - τ_w n ω w) ω - x n ω‖ ^ 2 := by ring
      _ ≤ L ^ 2 * A_bar ^ 2 * (K5 ^ 2 * trackingDelaySum α n (τ_w n ω w)) :=
          mul_le_mul_of_nonneg_left (hp.norm_sq_x_delayed_sub_le hα n ω w) (by positivity)
      _ = L ^ 2 * A_bar ^ 2 * K5 ^ 2 * trackingDelaySum α n (τ_w n ω w) := by ring
  have hdrift_split : dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w =
      d_del - e ω := by
    dsimp only [d_del, e]; rw [trackingError_def]; abel
  have hterm_e : 2 * β n * inner ℝ (e ω)
      (dictTranspose A w (gradf (x (n - τ_w n ω w) ω)) - y n ω w + B_bias n ω w) ≤
      -2 * β n * ‖e ω‖ ^ 2 + β n ^ 2 * ‖e ω‖ ^ 2 +
        L ^ 2 * A_bar ^ 2 * K5 ^ 2 * trackingDelaySum α n (τ_w n ω w) +
        2 * β n * inner ℝ (e ω) (B_bias n ω w) := by
    rw [hdrift_split, inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
    have hyoung : 2 * β n * inner ℝ (e ω) d_del ≤ β n ^ 2 * ‖e ω‖ ^ 2 + ‖d_del‖ ^ 2 := by
      have h0 : 0 ≤ ‖β n • e ω - d_del‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ, mul_pow,
        real_inner_smul_left] at h0
      linarith
    linarith
  have hterm_d : 2 * β n ^ 2 * μ[fun ω' ↦ ‖h_tilde n ω' w‖ ^ 2 | ℱ n] ω ≤
      4 * K2 * β n ^ 2 * ‖e ω‖ ^ 2 +
      4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * β n ^ 2 * trackingDelaySum α n (τ_w n ω w) +
      2 * K3 * β n ^ 2 / lam n ^ 2 + 2 * K4 * β n ^ 2 + 2 * K4_lam * β n ^ 2 * lam n ^ 2 := by
    have h1 : 2 * β n ^ 2 * μ[fun ω' ↦ ‖h_tilde n ω' w‖ ^ 2 | ℱ n] ω ≤
        2 * β n ^ 2 * (K2 * ‖d_del - e ω‖ ^ 2 + K3 / lam n ^ 2 + K4 + K4_lam * lam n ^ 2) := by
      rw [← hdrift_split]
      exact mul_le_mul_of_nonneg_left hh_sq (by positivity)
    have h2 : ‖d_del - e ω‖ ^ 2 ≤ 2 * ‖d_del‖ ^ 2 + 2 * ‖e ω‖ ^ 2 := by
      have h0 : 0 ≤ ‖d_del + e ω‖ ^ 2 := sq_nonneg _
      linarith [norm_add_sq_real d_del (e ω), norm_sub_sq_real d_del (e ω)]
    have hK2 := hp.K2_nonneg
    have h3 : 2 * β n ^ 2 * (K2 * ‖d_del - e ω‖ ^ 2) ≤
        4 * K2 * β n ^ 2 * ‖e ω‖ ^ 2 +
          4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * β n ^ 2 * trackingDelaySum α n (τ_w n ω w) := by
      have h2' : K2 * ‖d_del - e ω‖ ^ 2 ≤
          2 * K2 * (L ^ 2 * A_bar ^ 2 * K5 ^ 2 * trackingDelaySum α n (τ_w n ω w)) +
            2 * K2 * ‖e ω‖ ^ 2 := by
        nlinarith [hd_sq, h2]
      nlinarith [sq_nonneg (β n)]
    have h4 : 2 * β n ^ 2 * (K2 * ‖d_del - e ω‖ ^ 2 + K3 / lam n ^ 2 + K4 + K4_lam * lam n ^ 2) =
        2 * β n ^ 2 * (K2 * ‖d_del - e ω‖ ^ 2) + 2 * K3 * β n ^ 2 / lam n ^ 2 +
          2 * K4 * β n ^ 2 + 2 * K4_lam * β n ^ 2 * lam n ^ 2 := by ring
    linarith
  rw [trackingDelayTermD_apply]
  dsimp only [F_det] at hce_expand
  linarith

/-- **Proposition B.5** (`\label{prop:enbound}`, lines 3667–3962): one-step conditional mean-square
tracking-error inequality for any honest worker $w \in \mathcal{A}^c$ and Young parameter
$c_2 > 0$. -/
theorem condExp_norm_sq_trackingError_succ_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hα : ∀ k, 0 ≤ α k) {n : ℕ} (hβ : 0 ≤ β n) {c2 : ℝ} (hc2 : 0 < c2) :
    μ[fun ω ↦ ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        (1 - trackingCoeffA c2 K2 (β n)) * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
        trackingCoeffB A_bar L K5 (α n) * ‖trackingError A gradf (x n ω) (y n ω) w‖ +
        trackingNoiseTermC c2 K1 K3 K4 K4_lam (α n) (β n) (lam n) L A_bar K5 +
        trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w) := by
  filter_upwards [condExp_norm_sq_trackingError_succ_master hf hA hp hx₀ hw hy₀ hα hβ] with ω hω
  have hB_sq : ‖B_bias n ω w‖ ^ 2 ≤ K1 ^ 2 * lam n ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hp.norm_B_bias_le n w hw ω) 2
    simpa only [mul_pow] using h1
  have hyoung : 2 * inner ℝ (trackingError A gradf (x n ω) (y n ω) w) (B_bias n ω w) ≤
      c2 * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 + (1 / c2) * (K1 ^ 2 * lam n ^ 2) := by
    have hcs := real_inner_le_norm (trackingError A gradf (x n ω) (y n ω) w) (B_bias n ω w)
    have hsq : 0 ≤ (c2 * ‖trackingError A gradf (x n ω) (y n ω) w‖ - ‖B_bias n ω w‖) ^ 2 :=
      sq_nonneg _
    have hmul : 2 * c2 * (‖trackingError A gradf (x n ω) (y n ω) w‖ * ‖B_bias n ω w‖) ≤
        c2 ^ 2 * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 + ‖B_bias n ω w‖ ^ 2 := by
      nlinarith
    have hdiv : 2 * (‖trackingError A gradf (x n ω) (y n ω) w‖ * ‖B_bias n ω w‖) ≤
        c2 * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 + (1 / c2) * ‖B_bias n ω w‖ ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hc2]
      have hrew : (c2 * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
          (1 / c2) * ‖B_bias n ω w‖ ^ 2) * c2 =
          c2 ^ 2 * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 + ‖B_bias n ω w‖ ^ 2 := by
        field_simp
      linarith
    have hdiv2 : (1 / c2) * ‖B_bias n ω w‖ ^ 2 ≤ (1 / c2) * (K1 ^ 2 * lam n ^ 2) :=
      mul_le_mul_of_nonneg_left hB_sq (by positivity)
    linarith
  have hβ_young : 2 * β n * inner ℝ (trackingError A gradf (x n ω) (y n ω) w) (B_bias n ω w) ≤
      c2 * β n * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
        (β n / c2) * K1 ^ 2 * lam n ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hyoung hβ
    have heq : β n * (c2 * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
        (1 / c2) * (K1 ^ 2 * lam n ^ 2)) =
        c2 * β n * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
          (β n / c2) * K1 ^ 2 * lam n ^ 2 := by ring
    linarith
  rw [trackingCoeffA_apply, trackingNoiseTermC_apply]
  linarith

end Papers.arxiv_2605_09337
