module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_00552.Norms

/-!
# Function-Space Norms, LQO System Dynamics, Kernels, and Bivariate Transfer Functions

This module formalizes the time- and frequency-domain function norms, state trajectories, kernels,
univariate/bivariate outputs, and bivariate transfer functions of linear time-invariant
quadratic-output (LQO) systems from Section 1 (`Hil26.tex:36-96`) and Section 2
(`Hil26.tex:97-128`) of Birgit Hillebrecht, *"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for
quadratic output systems"* (`arXiv:2607.00552v2`).

## Main declarations

* `Papers.arxiv_2607_00552.timeL2NormSq`, `Papers.arxiv_2607_00552.timeL2Norm`,
  `Papers.arxiv_2607_00552.timeL4NormPow4`, `Papers.arxiv_2607_00552.timeL4Norm`,
  `Papers.arxiv_2607_00552.timeLinfNorm`, `Papers.arxiv_2607_00552.MemTimeL2`,
  `Papers.arxiv_2607_00552.MemTimeLinf`, `Papers.arxiv_2607_00552.freqL2NormSq`,
  `Papers.arxiv_2607_00552.freqL2Norm`, `Papers.arxiv_2607_00552.freqL1Norm`,
  `Papers.arxiv_2607_00552.freqLFNormSq`, `Papers.arxiv_2607_00552.freqLFNorm`,
  `Papers.arxiv_2607_00552.antiDiagLFNormSq`, `Papers.arxiv_2607_00552.antiDiagLFNorm`:
  time-domain $L_2, L_4, L_\infty([0, \infty))$ and frequency-domain $L_1, L_2, L_F(i\mathbb{R})$
  function norms (`def.tex:350-370`, `Hil26.tex:121`).
* `Papers.arxiv_2607_00552.causalState`, `Papers.arxiv_2607_00552.quadKernel`,
  `Papers.arxiv_2607_00552.quadStateOutput`, `Papers.arxiv_2607_00552.bivarQuadStateOutput`,
  `Papers.arxiv_2607_00552.bilinOutput`, `Papers.arxiv_2607_00552.thruOutput`,
  `Papers.arxiv_2607_00552.bilinThruOutput`, `Papers.arxiv_2607_00552.linOutput`,
  `Papers.arxiv_2607_00552.lqoFullOutput`:
  state trajectory $x(t)$, kernel $h(\tau_1, \tau_2)$, univariate and bivariate outputs $y(t)$ and
  $\widetilde{y}(t_1, t_2)$ (`\eqref{eq:base_ext}`, `\eqref{eq::boundsups}`, `\eqref{eq:kernel}`,
  `\eqref{eq:outunivar}`, `\eqref{eq:outbivar}`, `\eqref{eq:base}`).
* `Papers.arxiv_2607_00552.timeLinfNorm_quadStateOutput_le_sSup_bivarQuadStateOutput`:
  supremum comparison
  $\sup_{t \ge 0} \|y(t)\|_2 \le \sup_{t_1, t_2 \ge 0} \|\widetilde{y}(t_1, t_2)\|_2$
  (`\eqref{eq::boundsups}`, `Hil26.tex:62-64`).
* `Papers.arxiv_2607_00552.resolventMat`, `Papers.arxiv_2607_00552.stateTransferMat`,
  `Papers.arxiv_2607_00552.bivarTransferFull`, `Papers.arxiv_2607_00552.bivarTransferQuad`,
  `Papers.arxiv_2607_00552.bivarFreqOutputQuad`,
  `Papers.arxiv_2607_00552.bivarTransferFull_row_eq_vec`,
  `Papers.arxiv_2607_00552.bivarTransferQuad_row_eq_vec`: bivariate transfer functions
  $\widetilde{G}(s_1, s_2)$ and row vectorization identities (`\eqref{eq:tf_bivar}`,
  `\eqref{eq:fullvectf}`, `\eqref{eq:tf_only_M}`, `\eqref{eq:out_bivar}`).
-/

public section

open MeasureTheory Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2607_00552

/-! ### 1. Time-Domain and Frequency-Domain Function Norms -/

/-- Squared time-domain $L_2([0, \infty), \mathbb{R}^d)$ norm
$\|f\|_{L_2([0, \infty), \mathbb{R}^d)}^2 = \int_0^\infty \|f(t)\|_2^2\,\mathrm{d}t$
(`def.tex:359`). -/
noncomputable def timeL2NormSq {d : Type*} [Fintype d] (f : ℝ → d → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), vecNormSq (f t)

/-- Definitional expansion of `timeL2NormSq`. -/
theorem timeL2NormSq_def {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeL2NormSq f = ∫ t in Set.Ici (0 : ℝ), vecNormSq (f t) := by rfl

/-- Time-domain $L_2([0, \infty), \mathbb{R}^d)$ norm
$\|f\|_{L_2([0, \infty), \mathbb{R}^d)} = \sqrt{\int_0^\infty \|f(t)\|_2^2\,\mathrm{d}t}$
(`def.tex:359`). -/
noncomputable def timeL2Norm {d : Type*} [Fintype d] (f : ℝ → d → ℝ) : ℝ :=
  Real.sqrt (timeL2NormSq f)

/-- Definitional expansion of `timeL2Norm`. -/
theorem timeL2Norm_def {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeL2Norm f = Real.sqrt (timeL2NormSq f) := by rfl

/-- Nonnegativity of `timeL2NormSq`. -/
@[simp]
theorem timeL2NormSq_nonneg {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    0 ≤ timeL2NormSq f :=
  integral_nonneg fun _ ↦ vecNormSq_nonneg _

/-- Nonnegativity of `timeL2Norm`. -/
@[simp]
theorem timeL2Norm_nonneg {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    0 ≤ timeL2Norm f :=
  Real.sqrt_nonneg _

/-- Squaring `timeL2Norm f` recovers `timeL2NormSq f`. -/
@[simp]
theorem sq_timeL2Norm {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeL2Norm f ^ 2 = timeL2NormSq f :=
  Real.sq_sqrt (timeL2NormSq_nonneg f)

/-- Fourth power of `timeL2Norm f` equals `(timeL2NormSq f) ^ 2`. -/
theorem pow_four_timeL2Norm {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeL2Norm f ^ 4 = timeL2NormSq f ^ 2 := by
  calc timeL2Norm f ^ 4
      = (timeL2Norm f ^ 2) ^ 2 := by ring
    _ = timeL2NormSq f ^ 2 := by rw [sq_timeL2Norm]

/-- Time-domain $L_4([0, \infty), \mathbb{R}^d)$ norm to the fourth power
$\|f\|_{L_4([0, \infty), \mathbb{R}^d)}^4 = \int_0^\infty \|f(t)\|_2^4\,\mathrm{d}t$
(`def.tex:360`, `Hil26.tex:388-398`). -/
noncomputable def timeL4NormPow4 {d : Type*} [Fintype d] (f : ℝ → d → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), vecNormSq (f t) ^ 2

/-- Definitional expansion of `timeL4NormPow4`. -/
theorem timeL4NormPow4_def {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeL4NormPow4 f = ∫ t in Set.Ici (0 : ℝ), vecNormSq (f t) ^ 2 := by rfl

/-- Time-domain $L_4([0, \infty), \mathbb{R}^d)$ norm
$\|f\|_{L_4([0, \infty), \mathbb{R}^d)} = (\int_0^\infty \|f(t)\|_2^4\,\mathrm{d}t)^{1/4}$
(`def.tex:360`, `Hil26.tex:388-398`). -/
noncomputable def timeL4Norm {d : Type*} [Fintype d] (f : ℝ → d → ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (timeL4NormPow4 f))

/-- Definitional expansion of `timeL4Norm`. -/
theorem timeL4Norm_def {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeL4Norm f = Real.sqrt (Real.sqrt (timeL4NormPow4 f)) := by rfl

/-- Nonnegativity of `timeL4NormPow4`. -/
@[simp]
theorem timeL4NormPow4_nonneg {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    0 ≤ timeL4NormPow4 f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `timeL4Norm`. -/
@[simp]
theorem timeL4Norm_nonneg {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    0 ≤ timeL4Norm f :=
  Real.sqrt_nonneg _

/-- Squaring `timeL4Norm f` gives $\sqrt{\int_0^\infty \|f(t)\|_2^4\,\mathrm{d}t}$
(`Hil26.tex:388-398`). -/
theorem sq_timeL4Norm {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeL4Norm f ^ 2 = Real.sqrt (timeL4NormPow4 f) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

/-- Time-domain $L_\infty([0, \infty), \mathbb{R}^d)$ supremum norm
$\|f\|_{L_\infty([0, \infty), \mathbb{R}^d)} = \sup_{t \ge 0} \|f(t)\|_2$
(`def.tex:363`, `Hil26.tex:59, 63, 398-401, 411, 419`). -/
noncomputable def timeLinfNorm {d : Type*} [Fintype d] (f : ℝ → d → ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ vecNorm (f t)) '' Set.Ici 0)

/-- Definitional expansion of `timeLinfNorm`. -/
theorem timeLinfNorm_def {d : Type*} [Fintype d] (f : ℝ → d → ℝ) :
    timeLinfNorm f = sSup ((fun t : ℝ ↦ vecNorm (f t)) '' Set.Ici 0) := by rfl

/-- Predicate stating that `f : ℝ → d → ℝ` is a causal square-integrable signal on $[0, \infty)$
(`Hil26.tex:47`). -/
def MemTimeL2 {d : Type*} [Fintype d] (f : ℝ → d → ℝ) : Prop :=
  (∀ t < 0, f t = 0) ∧ AEStronglyMeasurable f volume ∧
    IntegrableOn (fun t : ℝ ↦ vecNormSq (f t)) (Set.Ici 0) volume

/-- Characterization of `MemTimeL2`. -/
theorem memTimeL2_iff {d : Type*} [Fintype d] {f : ℝ → d → ℝ} :
    MemTimeL2 f ↔ (∀ t < 0, f t = 0) ∧ AEStronglyMeasurable f volume ∧
      IntegrableOn (fun t : ℝ ↦ vecNormSq (f t)) (Set.Ici 0) volume := by rfl

/-- Causality projection of `MemTimeL2`. -/
theorem MemTimeL2.causal {d : Type*} [Fintype d] {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    ∀ t < 0, f t = 0 :=
  hf.1

/-- Measurability projection of `MemTimeL2`. -/
theorem MemTimeL2.aestronglyMeasurable {d : Type*} [Fintype d] {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    AEStronglyMeasurable f volume :=
  hf.2.1

/-- Square-integrability projection of `MemTimeL2`. -/
theorem MemTimeL2.integrableOn {d : Type*} [Fintype d] {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    IntegrableOn (fun t : ℝ ↦ vecNormSq (f t)) (Set.Ici 0) volume :=
  hf.2.2

/-- Predicate stating that `f : ℝ → d → ℝ` is bounded on $[0, \infty)$ (`Hil26.tex:401`). -/
def MemTimeLinf {d : Type*} [Fintype d] (f : ℝ → d → ℝ) : Prop :=
  BddAbove ((fun t : ℝ ↦ vecNorm (f t)) '' Set.Ici 0)

/-- Characterization of `MemTimeLinf`. -/
theorem memTimeLinf_iff {d : Type*} [Fintype d] {f : ℝ → d → ℝ} :
    MemTimeLinf f ↔ BddAbove ((fun t : ℝ ↦ vecNorm (f t)) '' Set.Ici 0) := by rfl

/-- Nonnegativity of `timeLinfNorm` for bounded signals. -/
theorem MemTimeLinf.timeLinfNorm_nonneg {d : Type*} [Fintype d] {f : ℝ → d → ℝ}
    (hf : MemTimeLinf f) :
    0 ≤ timeLinfNorm f := by
  have h0 : vecNorm (f 0) ≤ timeLinfNorm f :=
    le_csSup hf ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩
  exact (vecNorm_nonneg (f 0)).trans h0

/-- Pointwise bound $\|f(t)\|_2 \le \|f\|_{L_\infty([0, \infty))}$ for $t \ge 0$. -/
theorem MemTimeLinf.vecNorm_le_timeLinfNorm {d : Type*} [Fintype d] {f : ℝ → d → ℝ}
    (hf : MemTimeLinf f) {t : ℝ} (ht : 0 ≤ t) :
    vecNorm (f t) ≤ timeLinfNorm f :=
  le_csSup hf ⟨t, ht, rfl⟩

/-- Squared frequency-domain $L_2(i\mathbb{R}, \mathbb{C}^d)$ norm
$\|F\|_{L_2(i\mathbb{R}, \mathbb{C}^d)}^2 =
\int_{-\infty}^\infty \|F(i\omega)\|_2^2\,\mathrm{d}\omega$ (`def.tex:353`). -/
noncomputable def freqL2NormSq {d : Type*} [Fintype d] (F : ℂ → d → ℂ) : ℝ :=
  ∫ ω : ℝ, vecNormSq (F (Complex.I * (ω : ℂ)))

/-- Definitional expansion of `freqL2NormSq`. -/
theorem freqL2NormSq_def {d : Type*} [Fintype d] (F : ℂ → d → ℂ) :
    freqL2NormSq F = ∫ ω : ℝ, vecNormSq (F (Complex.I * (ω : ℂ))) := by rfl

/-- Frequency-domain $L_2(i\mathbb{R}, \mathbb{C}^d)$ norm (`def.tex:353`). -/
noncomputable def freqL2Norm {d : Type*} [Fintype d] (F : ℂ → d → ℂ) : ℝ :=
  Real.sqrt (freqL2NormSq F)

/-- Definitional expansion of `freqL2Norm`. -/
theorem freqL2Norm_def {d : Type*} [Fintype d] (F : ℂ → d → ℂ) :
    freqL2Norm F = Real.sqrt (freqL2NormSq F) := by rfl

/-- Nonnegativity of `freqL2NormSq`. -/
@[simp]
theorem freqL2NormSq_nonneg {d : Type*} [Fintype d] (F : ℂ → d → ℂ) :
    0 ≤ freqL2NormSq F :=
  integral_nonneg fun _ ↦ vecNormSq_nonneg _

/-- Nonnegativity of `freqL2Norm`. -/
@[simp]
theorem freqL2Norm_nonneg {d : Type*} [Fintype d] (F : ℂ → d → ℂ) :
    0 ≤ freqL2Norm F :=
  Real.sqrt_nonneg _

/-- Squaring `freqL2Norm F` recovers `freqL2NormSq F`. -/
@[simp]
theorem sq_freqL2Norm {d : Type*} [Fintype d] (F : ℂ → d → ℂ) :
    freqL2Norm F ^ 2 = freqL2NormSq F :=
  Real.sq_sqrt (freqL2NormSq_nonneg F)

/-- Frequency-domain $L_1(i\mathbb{R}, \mathbb{C})$ norm
$\|F\|_{L_1(i\mathbb{R}, \mathbb{C})} = \int_{-\infty}^\infty |F(i\omega)|\,\mathrm{d}\omega$
(`def.tex:358`, `Hil26.tex:162, 173, 183`). -/
noncomputable def freqL1Norm (F : ℂ → ℂ) : ℝ :=
  ∫ ω : ℝ, ‖F (Complex.I * (ω : ℂ))‖

/-- Definitional expansion of `freqL1Norm`. -/
theorem freqL1Norm_def (F : ℂ → ℂ) :
    freqL1Norm F = ∫ ω : ℝ, ‖F (Complex.I * (ω : ℂ))‖ := by rfl

/-- Nonnegativity of `freqL1Norm`. -/
@[simp]
theorem freqL1Norm_nonneg (F : ℂ → ℂ) :
    0 ≤ freqL1Norm F :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Squared frequency-domain Frobenius norm $\|G\|_{L_F(i\mathbb{R}, \mathbb{C}^{p \times q})}^2 =
\int_{-\infty}^\infty \|G(i\omega)\|_F^2\,\mathrm{d}\omega$ (`def.tex:21, 354`,
`Hil26.tex:335, 430`). -/
noncomputable def freqLFNormSq {p q : Type*} [Fintype p] [Fintype q]
    (G : ℂ → Matrix p q ℂ) : ℝ :=
  ∫ ω : ℝ, frobNormSq (G (Complex.I * (ω : ℂ)))

/-- Definitional expansion of `freqLFNormSq`. -/
theorem freqLFNormSq_def {p q : Type*} [Fintype p] [Fintype q] (G : ℂ → Matrix p q ℂ) :
    freqLFNormSq G = ∫ ω : ℝ, frobNormSq (G (Complex.I * (ω : ℂ))) := by rfl

/-- Frequency-domain Frobenius norm $\|G\|_{L_F(i\mathbb{R}, \mathbb{C}^{p \times q})}$
(`def.tex:21, 354`). -/
noncomputable def freqLFNorm {p q : Type*} [Fintype p] [Fintype q]
    (G : ℂ → Matrix p q ℂ) : ℝ :=
  Real.sqrt (freqLFNormSq G)

/-- Definitional expansion of `freqLFNorm`. -/
theorem freqLFNorm_def {p q : Type*} [Fintype p] [Fintype q] (G : ℂ → Matrix p q ℂ) :
    freqLFNorm G = Real.sqrt (freqLFNormSq G) := by rfl

/-- Nonnegativity of `freqLFNormSq`. -/
@[simp]
theorem freqLFNormSq_nonneg {p q : Type*} [Fintype p] [Fintype q] (G : ℂ → Matrix p q ℂ) :
    0 ≤ freqLFNormSq G :=
  integral_nonneg fun _ ↦ frobNormSq_nonneg _

/-- Nonnegativity of `freqLFNorm`. -/
@[simp]
theorem freqLFNorm_nonneg {p q : Type*} [Fintype p] [Fintype q] (G : ℂ → Matrix p q ℂ) :
    0 ≤ freqLFNorm G :=
  Real.sqrt_nonneg _

/-- Squaring `freqLFNorm G` recovers `freqLFNormSq G`. -/
@[simp]
theorem sq_freqLFNorm {p q : Type*} [Fintype p] [Fintype q] (G : ℂ → Matrix p q ℂ) :
    freqLFNorm G ^ 2 = freqLFNormSq G :=
  Real.sq_sqrt (freqLFNormSq_nonneg G)

/-- Squared anti-diagonal frequency-domain Frobenius norm (`Hil26.tex:121, 234`):
$$\|\widetilde{G}(\cdot, -\cdot)\|_{L_F(i\mathbb{R}, \mathbb{C}^{p \times q})}^2 =
  \int_{-\infty}^\infty \|\widetilde{G}(i\omega, -i\omega)\|_F^2\,\mathrm{d}\omega.$$ -/
noncomputable def antiDiagLFNormSq {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) : ℝ :=
  freqLFNormSq (fun s ↦ Gtilde s (-s))

/-- Definitional expansion of `antiDiagLFNormSq`. -/
theorem antiDiagLFNormSq_def {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) :
    antiDiagLFNormSq Gtilde =
      ∫ ω : ℝ, frobNormSq (Gtilde (Complex.I * (ω : ℂ)) (-(Complex.I * (ω : ℂ)))) := by rfl

/-- Anti-diagonal frequency-domain Frobenius norm
$\|\widetilde{G}(\cdot, -\cdot)\|_{L_F(i\mathbb{R}, \mathbb{C}^{p \times q})}$
(`Hil26.tex:121, 234`). -/
noncomputable def antiDiagLFNorm {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) : ℝ :=
  Real.sqrt (antiDiagLFNormSq Gtilde)

/-- Definitional expansion of `antiDiagLFNorm`. -/
theorem antiDiagLFNorm_def {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) :
    antiDiagLFNorm Gtilde = Real.sqrt (antiDiagLFNormSq Gtilde) := by rfl

/-- Nonnegativity of `antiDiagLFNormSq`. -/
@[simp]
theorem antiDiagLFNormSq_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) :
    0 ≤ antiDiagLFNormSq Gtilde :=
  freqLFNormSq_nonneg _

/-- Nonnegativity of `antiDiagLFNorm`. -/
@[simp]
theorem antiDiagLFNorm_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) :
    0 ≤ antiDiagLFNorm Gtilde :=
  Real.sqrt_nonneg _

/-- Squaring `antiDiagLFNorm Gtilde` recovers `antiDiagLFNormSq Gtilde`. -/
@[simp]
theorem sq_antiDiagLFNorm {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) :
    antiDiagLFNorm Gtilde ^ 2 = antiDiagLFNormSq Gtilde :=
  Real.sq_sqrt (antiDiagLFNormSq_nonneg Gtilde)

/-! ### 2. LQO Systems, Causal State Trajectory, Kernels, Outputs, and Transfer Functions -/

/-- Causal state trajectory $x(t) = \int_0^t \mathrm{e}^{A\tau} B u(t - \tau)\,\mathrm{d}\tau$ for
$t \ge 0$ (and $x(t) = 0$ for $t < 0$) of the LTI state equation $\dot{x}(t) = A x(t) + B u(t)$
with initial condition $x(0) = 0$ (`Hil26.tex:42-43, 47, 67, 72`). -/
noncomputable def causalState {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  if 0 ≤ t then ∫ τ in (0 : ℝ)..t, (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ) else 0

/-- Definitional expansion of `causalState`. -/
theorem causalState_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    causalState A B u t =
      if 0 ≤ t then ∫ τ in (0 : ℝ)..t, (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ) else 0 := by
  rfl

/-- Initial condition $x(0) = 0$ (`Hil26.tex:43`). -/
@[simp]
theorem causalState_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) :
    causalState A B u 0 = 0 := by
  simp [causalState_def]

/-- `causalState` vanishes for $t < 0$. -/
theorem causalState_of_neg {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) {t : ℝ} (ht : t < 0) :
    causalState A B u t = 0 := by
  have hnot : ¬ (0 ≤ t) := not_le.mpr ht
  simp [causalState_def, hnot]

/-- `causalState` formula for $t \ge 0$. -/
theorem causalState_of_nonneg {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    causalState A B u t = ∫ τ in (0 : ℝ)..t, (NormedSpace.exp (τ • A) * B) *ᵥ u (t - τ) := by
  simp [causalState_def, ht]

/-- Linear part of the LQO output $y_{\mathrm{lin}}(t) = C x(t) + D u(t)$
(`Hil26.tex:44, 443`). -/
noncomputable def linOutput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  C *ᵥ causalState A B u t + D *ᵥ u t

/-- Definitional expansion of `linOutput`. -/
theorem linOutput_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    linOutput A B C D u t = C *ᵥ causalState A B u t + D *ᵥ u t := by rfl

/-- Purely state-quadratic output $y_{\mathcal{M}}(t) = \mathcal{M}(x(t) \otimes x(t))$ of the LQO
system $\Sigma_{\mathcal{M}}$ (`\eqref{eq:base}`, `Hil26.tex:44, 103`). -/
noncomputable def quadStateOutput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  Mvec *ᵥ vecKronecker (causalState A B u t) (causalState A B u t)

/-- Definitional expansion of `quadStateOutput`. -/
theorem quadStateOutput_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    quadStateOutput A B Mvec u t =
      Mvec *ᵥ vecKronecker (causalState A B u t) (causalState A B u t) := by rfl

/-- Bivariate state-quadratic output $\widetilde{y}(t_1, t_2) = \mathcal{M}(x(t_1) \otimes x(t_2))$
(`\eqref{eq:outbivar}`, `Hil26.tex:63-65, 73`). -/
noncomputable def bivarQuadStateOutput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (u : ℝ → m → ℝ) (t₁ t₂ : ℝ) : p → ℝ :=
  Mvec *ᵥ vecKronecker (causalState A B u t₁) (causalState A B u t₂)

/-- Definitional expansion of `bivarQuadStateOutput`. -/
theorem bivarQuadStateOutput_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (u : ℝ → m → ℝ) (t₁ t₂ : ℝ) :
    bivarQuadStateOutput A B Mvec u t₁ t₂ =
      Mvec *ᵥ vecKronecker (causalState A B u t₁) (causalState A B u t₂) := by rfl

/-- Along the diagonal $t_1 = t_2 = t$, the bivariate output recovers the univariate output:
$\widetilde{y}(t, t) = y(t)$ (`Hil26.tex:65`). -/
@[simp]
theorem bivarQuadStateOutput_diag {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    bivarQuadStateOutput A B Mvec u t t = quadStateOutput A B Mvec u t := by rfl

/-- **Supremum comparison (`\eqref{eq::boundsups}`, `Hil26.tex:62-64`)**:
$$\sup_{t \ge 0} \|y(t)\|_2 \le \sup_{t_1, t_2 \ge 0} \|\widetilde{y}(t_1, t_2)\|_2.$$ -/
theorem timeLinfNorm_quadStateOutput_le_sSup_bivarQuadStateOutput
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) (u : ℝ → m → ℝ)
    (hbdd : BddAbove {r : ℝ | ∃ t₁ ≥ 0, ∃ t₂ ≥ 0,
      r = vecNorm (bivarQuadStateOutput A B Mvec u t₁ t₂)}) :
    timeLinfNorm (quadStateOutput A B Mvec u) ≤
      sSup {r : ℝ | ∃ t₁ ≥ 0, ∃ t₂ ≥ 0,
        r = vecNorm (bivarQuadStateOutput A B Mvec u t₁ t₂)} := by
  rw [timeLinfNorm_def]
  refine csSup_le ⟨vecNorm (quadStateOutput A B Mvec u 0), 0, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro r ⟨t, ht, rfl⟩
  exact le_csSup hbdd ⟨t, ht, t, ht, by simp⟩

/-- Quadratic state kernel $h_{\mathcal{M}}(\tau_1, \tau_2) =
\mathcal{M}[\mathrm{e}^{A\tau_1} B \otimes \mathrm{e}^{A\tau_2} B]$ (`\eqref{eq:kernel}`,
`Hil26.tex:67`). -/
noncomputable def quadKernel {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (τ₁ τ₂ : ℝ) : Matrix p (m × m) ℝ :=
  Mvec * ((NormedSpace.exp (τ₁ • A) * B) ⊗ₖ (NormedSpace.exp (τ₂ • A) * B))

/-- Definitional expansion of `quadKernel`. -/
theorem quadKernel_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) (τ₁ τ₂ : ℝ) :
    quadKernel A B Mvec τ₁ τ₂ =
      Mvec * ((NormedSpace.exp (τ₁ • A) * B) ⊗ₖ (NormedSpace.exp (τ₂ • A) * B)) := by rfl

/-- Bilinear output $y_{\mathcal{R}}(t)$ of the LQO system $\Sigma_{\mathcal{R}}$
(`\eqref{eq:onlyR}`, `Hil26.tex:44, 327, 341-348`). -/
noncomputable def bilinOutput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  Rvec *ᵥ vecKronecker (causalState A B u t) (u t)

/-- Definitional expansion of `bilinOutput`. -/
theorem bilinOutput_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    bilinOutput A B Rvec u t = Rvec *ᵥ vecKronecker (causalState A B u t) (u t) := by rfl

/-- Quadratic throughput output $y_{\mathcal{P}}(t) = \mathcal{P}(u(t) \otimes u(t))$ of the LQO
system $\Sigma_{\mathcal{P}}$ (`\eqref{eq:onlyP}`, `Hil26.tex:44, 380`). -/
def thruOutput {m p : Type*} [Fintype m]
    (Pvec : Matrix p (m × m) ℝ) (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  Pvec *ᵥ vecKronecker (u t) (u t)

/-- Definitional expansion of `thruOutput`. -/
theorem thruOutput_def {m p : Type*} [Fintype m]
    (Pvec : Matrix p (m × m) ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    thruOutput Pvec u t = Pvec *ᵥ vecKronecker (u t) (u t) := by rfl

/-- Combined bilinear and quadratic throughput output $y_{\mathcal{R}, \mathcal{P}}(t)$ of the
system $\Sigma_{\mathcal{R}, \mathcal{P}}$ (`\eqref{eq:PR}`, `Hil26.tex:402-406`). -/
noncomputable def bilinThruOutput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ)
    (Pvec : Matrix p (m × m) ℝ) (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  bilinOutput A B Rvec u t + thruOutput Pvec u t

/-- Definitional expansion of `bilinThruOutput`. -/
theorem bilinThruOutput_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ)
    (Pvec : Matrix p (m × m) ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    bilinThruOutput A B Rvec Pvec u t = bilinOutput A B Rvec u t + thruOutput Pvec u t := by rfl

/-- Full LQO output $y(t) = C x(t) + D u(t) + \mathcal{M}(x(t) \otimes x(t)) +
\mathcal{R}(x(t) \otimes u(t)) + \mathcal{P}(u(t) \otimes u(t))$ (`\eqref{eq:base_ext}`,
`Hil26.tex:44`). -/
noncomputable def lqoFullOutput {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (Rvec : Matrix p (n × m) ℝ) (Pvec : Matrix p (m × m) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) : p → ℝ :=
  linOutput A B C D u t + quadStateOutput A B Mvec u t +
    bilinOutput A B Rvec u t + thruOutput Pvec u t

/-- Definitional expansion of `lqoFullOutput`. -/
theorem lqoFullOutput_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (Rvec : Matrix p (n × m) ℝ) (Pvec : Matrix p (m × m) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) :
    lqoFullOutput A B C D Mvec Rvec Pvec u t =
      linOutput A B C D u t + quadStateOutput A B Mvec u t +
        bilinOutput A B Rvec u t + thruOutput Pvec u t := by rfl

/-- Componentwise quadratic form representation of `quadStateOutput`:
$y_{\mathcal{M}, i}(t) = x(t)^T M_i x(t)$ where $M_i = \mathrm{vtf}(\mathcal{M}_i)$. -/
theorem quadStateOutput_apply_eq_dotProduct {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) (i : p) :
    quadStateOutput A B Mvec u t i =
      causalState A B u t ⬝ᵥ (vtf (Mvec i) *ᵥ causalState A B u t) :=
  dotProduct_vecKronecker_eq_dotProduct_vtf_mulVec (Mvec i)
    (causalState A B u t) (causalState A B u t)

/-- Componentwise bilinear form representation of `bilinOutput` (`\eqref{eq:tobeadapted}`,
`Hil26.tex:347`): $y_{\mathcal{R}, i}(t) = u(t)^T R_i x(t)$ where
$R_i = \mathrm{vtf}(\mathcal{R}_i) \in \mathbb{R}^{m \times n}$. -/
theorem bilinOutput_apply_eq_dotProduct {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Rvec : Matrix p (n × m) ℝ)
    (u : ℝ → m → ℝ) (t : ℝ) (i : p) :
    bilinOutput A B Rvec u t i =
      u t ⬝ᵥ (vtf (Rvec i) *ᵥ causalState A B u t) :=
  dotProduct_vecKronecker_eq_dotProduct_vtf_mulVec (Rvec i) (causalState A B u t) (u t)

/-- Componentwise quadratic form representation of `thruOutput`:
$y_{\mathcal{P}, i}(t) = u(t)^T P_i u(t)$ where $P_i = \mathrm{vtf}(\mathcal{P}_i)$. -/
theorem thruOutput_apply_eq_dotProduct {m p : Type*} [Fintype m]
    (Pvec : Matrix p (m × m) ℝ) (u : ℝ → m → ℝ) (t : ℝ) (i : p) :
    thruOutput Pvec u t i =
      u t ⬝ᵥ (vtf (Pvec i) *ᵥ u t) :=
  dotProduct_vecKronecker_eq_dotProduct_vtf_mulVec (Pvec i) (u t) (u t)

/-- Complex resolvent matrix $(s I - A)^{-1} \in \mathbb{C}^{n \times n}$ of a real state matrix
$A \in \mathbb{R}^{n \times n}$ (`Hil26.tex:78, 110`). -/
noncomputable def resolventMat {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : ℂ) : Matrix n n ℂ :=
  (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹

/-- Definitional expansion of `resolventMat`. -/
theorem resolventMat_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : ℂ) :
    resolventMat A s = (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ := by rfl

/-- Complex input-to-state transfer matrix $(s I - A)^{-1} B \in \mathbb{C}^{n \times m}$
(`Hil26.tex:78, 110, 152`). -/
noncomputable def stateTransferMat {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℂ) : Matrix n m ℂ :=
  resolventMat A s * B.map Complex.ofReal

/-- Definitional expansion of `stateTransferMat`. -/
theorem stateTransferMat_def {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℂ) :
    stateTransferMat A B s = resolventMat A s * B.map Complex.ofReal := by rfl

/-- Full bivariate transfer function $\widetilde{G}(s_1, s_2) \in \mathbb{C}^{p \times m^2}$ of an
LQO system (`\eqref{eq:tf_bivar}`, `Hil26.tex:78`):
$$\widetilde{G}(s_1, s_2) = \mathcal{M}\left[(s_1 I - A)^{-1} B \otimes (s_2 I - A)^{-1} B\right]
  + \mathcal{R}\left[(s_1 I - A)^{-1} B \otimes I\right] + \mathcal{P}.$$ -/
noncomputable def bivarTransferFull {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (Rvec : Matrix p (n × m) ℝ) (Pvec : Matrix p (m × m) ℝ)
    (s₁ s₂ : ℂ) : Matrix p (m × m) ℂ :=
  Mvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ stateTransferMat A B s₂) +
    Rvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ (1 : Matrix m m ℂ)) +
    Pvec.map Complex.ofReal

/-- Definitional expansion of `bivarTransferFull`. -/
theorem bivarTransferFull_def {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (Rvec : Matrix p (n × m) ℝ) (Pvec : Matrix p (m × m) ℝ) (s₁ s₂ : ℂ) :
    bivarTransferFull A B Mvec Rvec Pvec s₁ s₂ =
      Mvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ stateTransferMat A B s₂) +
        Rvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ (1 : Matrix m m ℂ)) +
        Pvec.map Complex.ofReal := by rfl

/-- State-quadratic bivariate transfer function
$\widetilde{G}(s_1, s_2) = \mathcal{M}[(s_1 I - A)^{-1} B \otimes (s_2 I - A)^{-1} B]
\in \mathbb{C}^{p \times m^2}$ (`\eqref{eq:tf_only_M}`, `Hil26.tex:110`). -/
noncomputable def bivarTransferQuad {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (s₁ s₂ : ℂ) : Matrix p (m × m) ℂ :=
  Mvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ stateTransferMat A B s₂)

/-- Definitional expansion of `bivarTransferQuad`. -/
theorem bivarTransferQuad_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) (s₁ s₂ : ℂ) :
    bivarTransferQuad A B Mvec s₁ s₂ =
      Mvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ stateTransferMat A B s₂) := by rfl

/-- State-quadratic bivariate frequency-domain output
$\widetilde{Y}(s_1, s_2) = \widetilde{G}(s_1, s_2)[U(s_1) \otimes U(s_2)] \in \mathbb{C}^p$
(`\eqref{eq:out_bivar}`, `Hil26.tex:111`). -/
noncomputable def bivarFreqOutputQuad {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (U : ℂ → m → ℂ) (s₁ s₂ : ℂ) : p → ℂ :=
  bivarTransferQuad A B Mvec s₁ s₂ *ᵥ vecKronecker (U s₁) (U s₂)

/-- Definitional expansion of `bivarFreqOutputQuad`. -/
theorem bivarFreqOutputQuad_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (U : ℂ → m → ℂ) (s₁ s₂ : ℂ) :
    bivarFreqOutputQuad A B Mvec U s₁ s₂ =
      bivarTransferQuad A B Mvec s₁ s₂ *ᵥ vecKronecker (U s₁) (U s₂) := by rfl

/-- **Row vectorization identity for the state-quadratic bivariate transfer function**
(`\eqref{eq:fullvectf}`, `Hil26.tex:82, 125`):
$$\widetilde{G}_i(s_1, s_2) =
  \mathrm{vec}\left(B^T (s_2 I - A^T)^{-1} M_i (s_1 I - A)^{-1} B\right)^T$$
where $M_i = \mathrm{vtf}(\mathcal{M}_i)$. -/
theorem bivarTransferQuad_row_eq_vec {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (s₁ s₂ : ℂ) (i : p) :
    bivarTransferQuad A B Mvec s₁ s₂ i =
      ((stateTransferMat A B s₂)ᵀ * (vtf (Mvec i)).map Complex.ofReal *
        stateTransferMat A B s₁).vec := by
  have hrow : bivarTransferQuad A B Mvec s₁ s₂ i =
      ((vtf (Mvec i)).map Complex.ofReal).vec ᵥ*
        (stateTransferMat A B s₁ ⊗ₖ stateTransferMat A B s₂) := by
    ext jk
    simp [bivarTransferQuad_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vec,
      vtf_apply]
  rw [hrow, Matrix.vec_vecMul_kronecker]

/-- **Row vectorization identity for the full bivariate transfer function**
(`\eqref{eq:fullvectf}`, `Hil26.tex:82`):
$$\widetilde{G}_i(s_1, s_2) =
  \mathrm{vec}\left(B^T (s_2 I - A^T)^{-1} M_i (s_1 I - A)^{-1} B +
    R_i (s_1 I - A)^{-1} B + P_i\right)^T.$$ -/
theorem bivarTransferFull_row_eq_vec {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (Rvec : Matrix p (n × m) ℝ) (Pvec : Matrix p (m × m) ℝ) (s₁ s₂ : ℂ) (i : p) :
    bivarTransferFull A B Mvec Rvec Pvec s₁ s₂ i =
      ((stateTransferMat A B s₂)ᵀ * (vtf (Mvec i)).map Complex.ofReal *
          stateTransferMat A B s₁ +
        (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s₁ +
        (vtf (Pvec i)).map Complex.ofReal).vec := by
  have hM := bivarTransferQuad_row_eq_vec A B Mvec s₁ s₂ i
  have hR : (Rvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ (1 : Matrix m m ℂ))) i =
      ((vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s₁).vec := by
    have hrow : (Rvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ (1 : Matrix m m ℂ))) i =
        ((vtf (Rvec i)).map Complex.ofReal).vec ᵥ*
          (stateTransferMat A B s₁ ⊗ₖ (1 : Matrix m m ℂ)) := by
      ext jk
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vec, vtf_apply]
    rw [hrow, Matrix.vec_vecMul_kronecker, Matrix.transpose_one, Matrix.one_mul]
  have hP : (Pvec.map Complex.ofReal) i = ((vtf (Pvec i)).map Complex.ofReal).vec := by
    ext jk
    simp [Matrix.vec, vtf_apply]
  change (bivarTransferQuad A B Mvec s₁ s₂ i +
      (Rvec.map Complex.ofReal * (stateTransferMat A B s₁ ⊗ₖ (1 : Matrix m m ℂ))) i +
      (Pvec.map Complex.ofReal) i) = _
  rw [hM, hR, hP, ← Matrix.vec_add, ← Matrix.vec_add]

end Papers.arxiv_2607_00552
