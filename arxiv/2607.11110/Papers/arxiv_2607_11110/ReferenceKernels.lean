module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aruzhan Tleubek, Salah A Faroughi, "Neural
   Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with Constrained
   Kolmogorov--Arnold Networks", arXiv:2607.11110 (v1), https://arxiv.org/abs/2607.11110v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2607_11110.CompositionRules

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Benchmark Memory and Nonlocal Interaction Kernels

Formalizes the three analytical reference kernels from Aruzhan Tleubek and Salah A. Faroughi,
*"Neural Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with
Constrained Kolmogorov--Arnold Networks"*, `arXiv:2607.11110v1`, under standard Lean axioms.

## Main declarations

- `expMemoryKernel`, `expMemoryKernel_one_rate`, `expMemoryKernel_zero`, `expMemoryKernel_pos`,
  `strictAnti_expMemoryKernel`, `antitoneOn_expMemoryKernel`, `convexOn_expMemoryKernel`,
  `convexOn_expMemoryKernel_Ici`, `deriv_expMemoryKernel`, `deriv_expMemoryKernel_neg`,
  `deriv2_expMemoryKernel`, `deriv2_expMemoryKernel_pos`.
- `kwwKernel`, `kwwKernel_zero`, `kwwKernel_one`, `kwwKernel_pos`, `strictAntiOn_kwwKernel`,
  `antitoneOn_kwwKernel`, `convexOn_kwwKernel`, `deriv_kwwKernel`, `deriv_kwwKernel_neg`,
  `deriv2_kwwKernel`, `deriv2_kwwKernel_pos`, `kwwRelaxationTimeOfBase`,
  `kwwRelaxationTimeOfBase_pos`, `rpow_eq_kwwKernel_of_base`.
- `anisoSpatialLagKernel`, `anisoSpatialDispKernel`, `anisoSpatialDispKernel_eq_abs_div`,
  `anisoSpatialDispKernel_neg_left`, `anisoSpatialDispKernel_neg_right`,
  `anisoSpatialLagKernel_pos`, `strictAntiOn_anisoSpatialLagKernel_coord0`,
  `antitoneOn_anisoSpatialLagKernel_coord0`, `convexOn_anisoSpatialLagKernel_coord0`,
  `strictAntiOn_anisoSpatialLagKernel_coord1`, `antitoneOn_anisoSpatialLagKernel_coord1`,
  `convexOn_anisoSpatialLagKernel_coord1`, `anisoSpatialLagKernel_update_shape`,
  `anisoSpatialLagKernel_benchmark_shape`, `anisoCouplingResidual`,
  `log_anisoSpatialLagKernel_decomp`, `anisoCouplingResidual_eq_log_sub`.

## Source correspondence

- `main_arxiv_v1.tex:516-521` (`\label{eq:exp_kernel}`, $r = 1$) and `main_arxiv_v1.tex:650`.
- `main_arxiv_v1.tex:715-726` and `\label{tab:p2_kww_params}`
  (`main_arxiv_v1.tex:786`, $\tau_0 = (-\ln a)^{-1/\beta}$).
- `main_arxiv_v1.tex:848-890`, `main_arxiv_v1.tex:918`, and
  `main_arxiv_v1.tex:1071-1075` (log-space residual decomposition).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11110

private theorem convexOn_exp_neg_of_concaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {g : E → ℝ} (hg : ConcaveOn ℝ s g) :
    ConvexOn ℝ s (fun x ↦ Real.exp (-g x)) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconc : a * g x + b * g y ≤ g (a • x + b • y) := by
    simpa only [smul_eq_mul] using hg.2 hx hy ha hb hab
  calc
    Real.exp (-g (a • x + b • y))
      ≤ Real.exp (a * (-g x) + b * (-g y)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ a * Real.exp (-g x) + b * Real.exp (-g y) := by
      simpa only [smul_eq_mul] using
        convexOn_exp.2 (Set.mem_univ (-g x)) (Set.mem_univ (-g y)) ha hb hab

private theorem concaveOn_div_rpow {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ici 0) (fun τ : ℝ ↦ (τ / τ₀) ^ β) := by
  let L : ℝ →ᵃ[ℝ] ℝ := τ₀⁻¹ • LinearMap.id.toAffineMap
  have hsub : Set.Ici (0 : ℝ) ⊆ L ⁻¹' Set.Ici 0 := fun τ hτ ↦
    mul_nonneg (inv_nonneg.mpr hτ₀.le) hτ
  have heq : ((fun u : ℝ ↦ u ^ β) ∘ L) = fun τ : ℝ ↦ (τ / τ₀) ^ β := by
    ext τ; simp [L, div_eq_inv_mul]
  rw [← heq]
  exact ((Real.concaveOn_rpow hβ.1 hβ.2).comp_affineMap L).subset hsub (convex_Ici 0)

/-! ### Exponential Relaxation Kernel -/

/-- Classical exponential relaxation memory kernel $K(\tau) = \exp(-r \tau)$. -/
noncomputable def expMemoryKernel (r τ : ℝ) : ℝ := Real.exp (-r * τ)
/-- Unapplied definitional equation for `expMemoryKernel`. -/
theorem expMemoryKernel_def (r : ℝ) : expMemoryKernel r = fun τ ↦ Real.exp (-r * τ) := by rfl
@[simp, grind =]
theorem expMemoryKernel_apply (r τ : ℝ) : expMemoryKernel r τ = Real.exp (-r * τ) := by rfl

/-- At unit decay rate $r = 1$, `expMemoryKernel` reduces to $\tau \mapsto \exp(-\tau)$. -/
theorem expMemoryKernel_one_rate (τ : ℝ) : expMemoryKernel 1 τ = Real.exp (-τ) := by simp

/-- At zero lag $\tau = 0$, the exponential memory kernel evaluates to $1$. -/
theorem expMemoryKernel_zero (r : ℝ) : expMemoryKernel r 0 = 1 := by simp

/-- The exponential memory kernel is strictly positive for all rates and lags. -/
theorem expMemoryKernel_pos (r τ : ℝ) : 0 < expMemoryKernel r τ := by
  rw [expMemoryKernel_apply]; exact Real.exp_pos (-r * τ)

/-- For $r > 0$, `expMemoryKernel r` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_expMemoryKernel {r : ℝ} (hr : 0 < r) : StrictAnti (expMemoryKernel r) := by
  intro x y hxy; rw [expMemoryKernel_apply, expMemoryKernel_apply]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hr))

/-- For $r > 0$, `expMemoryKernel r` is antitone on $[0, \infty)$. -/
theorem antitoneOn_expMemoryKernel {r : ℝ} (hr : 0 < r) :
    AntitoneOn (expMemoryKernel r) (Set.Ici 0) := by
  exact (strictAnti_expMemoryKernel hr).antitone.antitoneOn (Set.Ici 0)

/-- The exponential memory kernel is convex on all of $\mathbb{R}$. -/
theorem convexOn_expMemoryKernel (r : ℝ) : ConvexOn ℝ Set.univ (expMemoryKernel r) := by
  let L : ℝ →ᵃ[ℝ] ℝ := (-r) • LinearMap.id.toAffineMap
  have heq : (Real.exp ∘ L) = expMemoryKernel r := by ext τ; simp [L, smul_eq_mul]
  simpa [heq] using convexOn_exp.comp_affineMap L

/-- The exponential memory kernel is convex on $[0, \infty)$. -/
theorem convexOn_expMemoryKernel_Ici (r : ℝ) : ConvexOn ℝ (Set.Ici 0) (expMemoryKernel r) := by
  exact (convexOn_expMemoryKernel r).subset (Set.subset_univ _) (convex_Ici 0)

private theorem hasDerivAt_expMemoryKernel (r τ : ℝ) :
    HasDerivAt (expMemoryKernel r) (-r * expMemoryKernel r τ) τ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -r * x) (-r) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-r)
  have hexp : HasDerivAt (expMemoryKernel r) (Real.exp (-r * τ) * (-r)) τ := by
    rw [expMemoryKernel_def]; exact hlin.exp
  convert hexp using 1; rw [expMemoryKernel_apply]; ring

/-- First derivative of `expMemoryKernel r` at any $\tau \in \mathbb{R}$. -/
theorem deriv_expMemoryKernel (r τ : ℝ) :
    deriv (expMemoryKernel r) τ = -r * expMemoryKernel r τ := by
  exact (hasDerivAt_expMemoryKernel r τ).deriv

/-- For $r > 0$, the first derivative of `expMemoryKernel r` is strictly negative. -/
theorem deriv_expMemoryKernel_neg {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    deriv (expMemoryKernel r) τ < 0 := by
  rw [deriv_expMemoryKernel]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (expMemoryKernel_pos r τ)

/-- Second derivative of `expMemoryKernel r` at any $\tau \in \mathbb{R}$. -/
theorem deriv2_expMemoryKernel (r τ : ℝ) :
    deriv (deriv (expMemoryKernel r)) τ = r ^ 2 * expMemoryKernel r τ := by
  have heq : deriv (expMemoryKernel r) = fun x ↦ -r * expMemoryKernel r x :=
    funext (deriv_expMemoryKernel r)
  rw [heq, ((hasDerivAt_expMemoryKernel r τ).const_mul (-r)).deriv]; ring

/-- For $r > 0$, the second derivative of `expMemoryKernel r` is strictly positive. -/
theorem deriv2_expMemoryKernel_pos {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    0 < deriv (deriv (expMemoryKernel r)) τ := by
  rw [deriv2_expMemoryKernel]; exact mul_pos (pow_pos hr 2) (expMemoryKernel_pos r τ)

/-! ### Kohlrausch--Williams--Watts Stretched-Exponential Kernel -/

/-- Kohlrausch--Williams--Watts (KWW) kernel $K(\tau) = \exp(-(\tau / \tau_0)^\beta)$. -/
noncomputable def kwwKernel (τ₀ β τ : ℝ) : ℝ := Real.exp (-((τ / τ₀) ^ β))
/-- Unapplied definitional equation for `kwwKernel`. -/
theorem kwwKernel_def (τ₀ β : ℝ) : kwwKernel τ₀ β = fun τ ↦ Real.exp (-((τ / τ₀) ^ β)) := by
  rfl
@[simp, grind =]
theorem kwwKernel_apply (τ₀ β τ : ℝ) : kwwKernel τ₀ β τ = Real.exp (-((τ / τ₀) ^ β)) := by rfl

/-- At zero lag $\tau = 0$, the KWW kernel evaluates to $1$ whenever $\beta > 0$. -/
theorem kwwKernel_zero (τ₀ : ℝ) {β : ℝ} (hβ : 0 < β) : kwwKernel τ₀ β 0 = 1 := by
  simp [Real.zero_rpow hβ.ne']

/-- At $\beta = 1$, `kwwKernel` recovers the Maxwell kernel with rate $1 / \tau_0$. -/
theorem kwwKernel_one (τ₀ τ : ℝ) : kwwKernel τ₀ 1 τ = expMemoryKernel (1 / τ₀) τ := by
  rw [kwwKernel_apply, expMemoryKernel_apply, Real.rpow_one]; congr 1; ring

/-- The KWW stretched-exponential kernel is strictly positive everywhere. -/
theorem kwwKernel_pos (τ₀ β τ : ℝ) : 0 < kwwKernel τ₀ β τ := by
  rw [kwwKernel_apply]; exact Real.exp_pos _

/-- For $\tau_0, \beta > 0$, `kwwKernel τ₀ β` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_kwwKernel {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ : 0 < β) :
    StrictAntiOn (kwwKernel τ₀ β) (Set.Ici 0) := by
  intro x hx y _ hxy; rw [kwwKernel_apply, kwwKernel_apply]
  exact Real.exp_lt_exp.mpr
    (neg_lt_neg (Real.rpow_lt_rpow (div_nonneg hx hτ₀.le) (div_lt_div_of_pos_right hxy hτ₀) hβ))

/-- For $\tau_0, \beta > 0$, `kwwKernel τ₀ β` is antitone on $[0, \infty)$. -/
theorem antitoneOn_kwwKernel {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ : 0 < β) :
    AntitoneOn (kwwKernel τ₀ β) (Set.Ici 0) := by
  exact (strictAntiOn_kwwKernel hτ₀ hβ).antitoneOn

/-- For $\tau_0 > 0$ and $\beta \in (0, 1]$, `kwwKernel τ₀ β` is convex on $[0, \infty)$. -/
theorem convexOn_kwwKernel {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Ici 0) (kwwKernel τ₀ β) := by
  exact convexOn_exp_neg_of_concaveOn (concaveOn_div_rpow hτ₀ ⟨hβ.1.le, hβ.2⟩)

private theorem hasDerivAt_div_rpow {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (p : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ ↦ (x / τ₀) ^ p) (p / τ₀ * (τ / τ₀) ^ (p - 1)) τ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / τ₀) (1 / τ₀) τ := by
    simpa [one_div] using (hasDerivAt_id τ).div_const τ₀
  convert hlin.rpow_const (p := p) (Or.inl (div_pos hτ hτ₀).ne') using 1; ring

private theorem hasDerivAt_kwwKernel {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (kwwKernel τ₀ β)
      (-(β / τ₀ * (τ / τ₀) ^ (β - 1)) * kwwKernel τ₀ β τ) τ := by
  have hexp : HasDerivAt (kwwKernel τ₀ β)
      (Real.exp (-((τ / τ₀) ^ β)) * (-(β / τ₀ * (τ / τ₀) ^ (β - 1)))) τ := by
    rw [kwwKernel_def]; exact (hasDerivAt_div_rpow hτ₀ β hτ).neg.exp
  convert hexp using 1; rw [kwwKernel_apply]; ring

/-- Interior first derivative of `kwwKernel` on $(0, \infty)$. -/
theorem deriv_kwwKernel {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (kwwKernel τ₀ β) τ = -(β / τ₀ * (τ / τ₀) ^ (β - 1)) * kwwKernel τ₀ β τ := by
  exact (hasDerivAt_kwwKernel hτ₀ β hτ).deriv

/-- For $\tau_0 > 0$, $\beta > 0$, and $\tau > 0$, `deriv (kwwKernel τ₀ β) τ < 0`. -/
theorem deriv_kwwKernel_neg {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ : 0 < β) {τ : ℝ} (hτ : 0 < τ) :
    deriv (kwwKernel τ₀ β) τ < 0 := by
  rw [deriv_kwwKernel hτ₀ β hτ]
  have hpos : 0 < β / τ₀ * (τ / τ₀) ^ (β - 1) :=
    mul_pos (div_pos hβ hτ₀) (Real.rpow_pos_of_pos (div_pos hτ hτ₀) (β - 1))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (kwwKernel_pos τ₀ β τ)

/-- Interior second derivative of `kwwKernel` on $(0, \infty)$. -/
theorem deriv2_kwwKernel {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    deriv (deriv (kwwKernel τ₀ β)) τ =
      ((β / τ₀ * (τ / τ₀) ^ (β - 1)) ^ 2 -
        β * (β - 1) / τ₀ ^ 2 * (τ / τ₀) ^ (β - 2)) * kwwKernel τ₀ β τ := by
  have hd_g' : HasDerivAt (fun x : ℝ ↦ -(β / τ₀ * (x / τ₀) ^ (β - 1)))
      (-(β / τ₀ * ((β - 1) / τ₀ * (τ / τ₀) ^ (β - 1 - 1)))) τ :=
    ((hasDerivAt_div_rpow hτ₀ (β - 1) hτ).const_mul (β / τ₀)).neg
  have hd_prod := hd_g'.mul (hasDerivAt_kwwKernel hτ₀ β hτ)
  have hev : deriv (kwwKernel τ₀ β) =ᶠ[nhds τ]
      fun x : ℝ ↦ -(β / τ₀ * (x / τ₀) ^ (β - 1)) * kwwKernel τ₀ β x := by
    filter_upwards [Ioi_mem_nhds hτ] with x hx; exact deriv_kwwKernel hτ₀ β hx
  have hexp : β - 1 - 1 = β - 2 := by ring
  rw [(hd_prod.congr_of_eventuallyEq hev).deriv, hexp]
  have hne : τ₀ ≠ 0 := hτ₀.ne'
  field_simp [hne]; ring

/-- For $\tau_0 > 0$, $\beta \in (0, 1]$, and $\tau > 0$, the second derivative of
`kwwKernel τ₀ β` is strictly positive. -/
theorem deriv2_kwwKernel_pos {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {τ : ℝ} (hτ : 0 < τ) : 0 < deriv (deriv (kwwKernel τ₀ β)) τ := by
  rw [deriv2_kwwKernel hτ₀ β hτ]
  have hu : 0 < τ / τ₀ := div_pos hτ hτ₀
  have hsq : 0 < (β / τ₀ * (τ / τ₀) ^ (β - 1)) ^ 2 :=
    pow_pos (mul_pos (div_pos hβ.1 hτ₀) (Real.rpow_pos_of_pos hu (β - 1))) 2
  have hcoef : β * (β - 1) / τ₀ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hβ.1.le (sub_nonpos.mpr hβ.2)) (sq_nonneg τ₀)
  have hsecond := mul_nonpos_of_nonpos_of_nonneg hcoef (Real.rpow_nonneg hu.le (β - 2))
  exact mul_pos (sub_pos.mpr (lt_of_le_of_lt hsecond hsq)) (kwwKernel_pos τ₀ β τ)

/-- Characteristic KWW relaxation time $\tau_0 = (-\ln a)^{-1/\beta}$ for $a \in (0, 1)$. -/
noncomputable def kwwRelaxationTimeOfBase (a β : ℝ) : ℝ := (-Real.log a) ^ (-(1 / β))
/-- Unapplied definitional equation for `kwwRelaxationTimeOfBase`. -/
theorem kwwRelaxationTimeOfBase_def (a : ℝ) :
    kwwRelaxationTimeOfBase a = fun β ↦ (-Real.log a) ^ (-(1 / β)) := by rfl
@[simp, grind =]
theorem kwwRelaxationTimeOfBase_apply (a β : ℝ) :
    kwwRelaxationTimeOfBase a β = (-Real.log a) ^ (-(1 / β)) := by rfl

/-- For any $a \in (0, 1)$ and $\beta \in \mathbb{R}$, `kwwRelaxationTimeOfBase a β > 0`. -/
theorem kwwRelaxationTimeOfBase_pos {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) :
    0 < kwwRelaxationTimeOfBase a β := by
  rw [kwwRelaxationTimeOfBase_apply]
  exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg ha.1 ha.2)) (-(1 / β))

/-- Symbolic-regression stretched-exponential identity: for $a \in (0, 1)$, $\beta > 0$, and
$\tau \ge 0$, $a^{\tau^\beta}$ equals `kwwKernel (kwwRelaxationTimeOfBase a β) β τ`. -/
theorem rpow_eq_kwwKernel_of_base {a β τ : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hτ : 0 ≤ τ) :
    a ^ (τ ^ β) = kwwKernel (kwwRelaxationTimeOfBase a β) β τ := by
  have hL : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha.1 ha.2)
  have hτ₀ : 0 < kwwRelaxationTimeOfBase a β := kwwRelaxationTimeOfBase_pos ha β
  have hpow : (kwwRelaxationTimeOfBase a β) ^ β = (-Real.log a)⁻¹ := by
    rw [kwwRelaxationTimeOfBase_apply, ← Real.rpow_mul hL.le]
    have hexp : -(1 / β) * β = -1 := by field_simp [hβ.ne']
    rw [hexp, Real.rpow_neg_one]
  rw [Real.rpow_def_of_pos ha.1, kwwKernel_apply, Real.div_rpow hτ hτ₀.le, hpow, div_inv_eq_mul]
  congr 1; ring

/-! ### Two-Dimensional Anisotropic Coupled Spatial Interaction Kernel -/

/-- Two-dimensional anisotropic coupled spatial interaction kernel in lag coordinates. -/
noncomputable def anisoSpatialLagKernel (τx τy βx βy γx γy δ : ℝ) (τ : Fin 2 → ℝ) : ℝ :=
  Real.exp (-((τ 0 / τx) ^ βx) - ((τ 1 / τy) ^ βy) -
    δ * (τ 0 / τx) ^ γx * (τ 1 / τy) ^ γy)
/-- Unapplied definitional equation for `anisoSpatialLagKernel`. -/
theorem anisoSpatialLagKernel_def (τx τy βx βy γx γy δ : ℝ) :
    anisoSpatialLagKernel τx τy βx βy γx γy δ =
      fun τ ↦ Real.exp (-((τ 0 / τx) ^ βx) - ((τ 1 / τy) ^ βy) -
        δ * (τ 0 / τx) ^ γx * (τ 1 / τy) ^ γy) := by rfl
@[simp, grind =]
theorem anisoSpatialLagKernel_apply (τx τy βx βy γx γy δ : ℝ) (τ : Fin 2 → ℝ) :
    anisoSpatialLagKernel τx τy βx βy γx γy δ τ =
      Real.exp (-((τ 0 / τx) ^ βx) - ((τ 1 / τy) ^ βy) -
        δ * (τ 0 / τx) ^ γx * (τ 1 / τy) ^ γy) := by rfl

/-- Two-dimensional anisotropic spatial kernel in signed displacements $(dx, dy)$. -/
noncomputable def anisoSpatialDispKernel (τx τy βx βy γx γy δ dx dy : ℝ) : ℝ :=
  anisoSpatialLagKernel τx τy βx βy γx γy δ ![|dx|, |dy|]
/-- Unapplied definitional equation for `anisoSpatialDispKernel`. -/
theorem anisoSpatialDispKernel_def (τx τy βx βy γx γy δ : ℝ) :
    anisoSpatialDispKernel τx τy βx βy γx γy δ =
      fun dx dy ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ ![|dx|, |dy|] := by rfl
@[simp, grind =]
theorem anisoSpatialDispKernel_apply (τx τy βx βy γx γy δ dx dy : ℝ) :
    anisoSpatialDispKernel τx τy βx βy γx γy δ dx dy =
      anisoSpatialLagKernel τx τy βx βy γx γy δ ![|dx|, |dy|] := by rfl

/-- For $\tau_x, \tau_y > 0$, `anisoSpatialDispKernel` equals the scaled-displacement form. -/
theorem anisoSpatialDispKernel_eq_abs_div {τx τy : ℝ} (hτx : 0 < τx) (hτy : 0 < τy)
    (βx βy γx γy δ dx dy : ℝ) :
    anisoSpatialDispKernel τx τy βx βy γx γy δ dx dy =
      Real.exp (-|dx / τx| ^ βx - |dy / τy| ^ βy -
        δ * |dx / τx| ^ γx * |dy / τy| ^ γy) := by
  simp [abs_div, abs_of_pos hτx, abs_of_pos hτy]

/-- Coordinate evenness of `anisoSpatialDispKernel` in $dx$. -/
theorem anisoSpatialDispKernel_neg_left (τx τy βx βy γx γy δ dx dy : ℝ) :
    anisoSpatialDispKernel τx τy βx βy γx γy δ (-dx) dy =
      anisoSpatialDispKernel τx τy βx βy γx γy δ dx dy := by simp [abs_neg]

/-- Coordinate evenness of `anisoSpatialDispKernel` in $dy$. -/
theorem anisoSpatialDispKernel_neg_right (τx τy βx βy γx γy δ dx dy : ℝ) :
    anisoSpatialDispKernel τx τy βx βy γx γy δ dx (-dy) =
      anisoSpatialDispKernel τx τy βx βy γx γy δ dx dy := by simp [abs_neg]

/-- The anisotropic coupled spatial lag kernel is strictly positive everywhere. -/
theorem anisoSpatialLagKernel_pos (τx τy βx βy γx γy δ : ℝ) (τ : Fin 2 → ℝ) :
    0 < anisoSpatialLagKernel τx τy βx βy γx γy δ τ := by
  rw [anisoSpatialLagKernel_apply]; exact Real.exp_pos _

/-- Along coordinate $0$ ($\tau_2 \ge 0$), `anisoSpatialLagKernel` is strictly decreasing. -/
theorem strictAntiOn_anisoSpatialLagKernel_coord0 {τx τy βx γx δ τ₂ : ℝ}
    (hτx : 0 < τx) (hτy : 0 < τy) (hβx : 0 < βx) (hγx : 0 < γx)
    (hδ : 0 ≤ δ) (hτ₂ : 0 ≤ τ₂) (βy γy : ℝ) :
    StrictAntiOn (fun s ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ ![s, τ₂]) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ _ hs
  simp only [anisoSpatialLagKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs₁_div : 0 ≤ s₁ / τx := div_nonneg hs₁ hτx.le
  have hdiv_lt : s₁ / τx < s₂ / τx := div_lt_div_of_pos_right hs hτx
  have hmain : (s₁ / τx) ^ βx < (s₂ / τx) ^ βx := Real.rpow_lt_rpow hs₁_div hdiv_lt hβx
  have hcoup : δ * (s₁ / τx) ^ γx * (τ₂ / τy) ^ γy ≤
      δ * (s₂ / τx) ^ γx * (τ₂ / τy) ^ γy := by
    have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₁_div hdiv_lt.le hγx.le)
      (mul_nonneg hδ (Real.rpow_nonneg (div_nonneg hτ₂ hτy.le) γy))
    linarith
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Along coordinate $0$ ($\tau_2 \ge 0$), `anisoSpatialLagKernel` is antitone. -/
theorem antitoneOn_anisoSpatialLagKernel_coord0 {τx τy βx γx δ τ₂ : ℝ}
    (hτx : 0 < τx) (hτy : 0 < τy) (hβx : 0 < βx) (hγx : 0 < γx)
    (hδ : 0 ≤ δ) (hτ₂ : 0 ≤ τ₂) (βy γy : ℝ) :
    AntitoneOn (fun s ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ ![s, τ₂]) (Set.Ici 0) := by
  exact (strictAntiOn_anisoSpatialLagKernel_coord0 hτx hτy hβx hγx hδ hτ₂ βy γy).antitoneOn

/-- Along coordinate $0$ ($\tau_2 \ge 0$), `anisoSpatialLagKernel` is convex. -/
theorem convexOn_anisoSpatialLagKernel_coord0 {τx τy βx γx δ τ₂ : ℝ}
    (hτx : 0 < τx) (hτy : 0 < τy) (hβx : βx ∈ Set.Ioc (0 : ℝ) 1)
    (hγx : γx ∈ Set.Ioc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hτ₂ : 0 ≤ τ₂) (βy γy : ℝ) :
    ConvexOn ℝ (Set.Ici 0)
      (fun s ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ ![s, τ₂]) := by
  have hc : 0 ≤ δ * (τ₂ / τy) ^ γy :=
    mul_nonneg hδ (Real.rpow_nonneg (div_nonneg hτ₂ hτy.le) γy)
  have hg₁ := concaveOn_div_rpow hτx ⟨hβx.1.le, hβx.2⟩
  have hg₂ := concaveOn_const (𝕜 := ℝ) ((τ₂ / τy) ^ βy) (convex_Ici (0 : ℝ))
  have hg₃ := (concaveOn_div_rpow hτx ⟨hγx.1.le, hγx.2⟩).smul hc
  have hsum : ConcaveOn ℝ (Set.Ici 0)
      (fun s : ℝ ↦ (s / τx) ^ βx + (τ₂ / τy) ^ βy +
        (δ * (τ₂ / τy) ^ γy) * (s / τx) ^ γx) := by
    simpa [Pi.add_def, smul_eq_mul, add_assoc] using (hg₁.add hg₂).add hg₃
  refine (convexOn_exp_neg_of_concaveOn hsum).congr fun s _ ↦ ?_
  simp only [anisoSpatialLagKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1; ring

/-- Along coordinate $1$ ($\tau_1 \ge 0$), `anisoSpatialLagKernel` is strictly decreasing. -/
theorem strictAntiOn_anisoSpatialLagKernel_coord1 {τx τy βy γy δ τ₁ : ℝ}
    (hτx : 0 < τx) (hτy : 0 < τy) (hβy : 0 < βy) (hγy : 0 < γy)
    (hδ : 0 ≤ δ) (hτ₁ : 0 ≤ τ₁) (βx γx : ℝ) :
    StrictAntiOn (fun s ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ ![τ₁, s]) (Set.Ici 0) := by
  have hsym := strictAntiOn_anisoSpatialLagKernel_coord0 hτy hτx hβy hγy hδ hτ₁ βx γx
  have heq : ∀ s : ℝ, anisoSpatialLagKernel τx τy βx βy γx γy δ ![τ₁, s] =
      anisoSpatialLagKernel τy τx βy βx γy γx δ ![s, τ₁] := fun s ↦ by
    simp only [anisoSpatialLagKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  intro s₁ hs₁ s₂ hs₂ hs; simpa only [heq] using hsym hs₁ hs₂ hs

/-- Along coordinate $1$ ($\tau_1 \ge 0$), `anisoSpatialLagKernel` is antitone. -/
theorem antitoneOn_anisoSpatialLagKernel_coord1 {τx τy βy γy δ τ₁ : ℝ}
    (hτx : 0 < τx) (hτy : 0 < τy) (hβy : 0 < βy) (hγy : 0 < γy)
    (hδ : 0 ≤ δ) (hτ₁ : 0 ≤ τ₁) (βx γx : ℝ) :
    AntitoneOn (fun s ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ ![τ₁, s]) (Set.Ici 0) := by
  exact (strictAntiOn_anisoSpatialLagKernel_coord1 hτx hτy hβy hγy hδ hτ₁ βx γx).antitoneOn

/-- Along coordinate $1$ ($\tau_1 \ge 0$), `anisoSpatialLagKernel` is convex. -/
theorem convexOn_anisoSpatialLagKernel_coord1 {τx τy βy γy δ τ₁ : ℝ}
    (hτx : 0 < τx) (hτy : 0 < τy) (hβy : βy ∈ Set.Ioc (0 : ℝ) 1)
    (hγy : γy ∈ Set.Ioc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hτ₁ : 0 ≤ τ₁) (βx γx : ℝ) :
    ConvexOn ℝ (Set.Ici 0)
      (fun s ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ ![τ₁, s]) := by
  refine (convexOn_anisoSpatialLagKernel_coord0 hτy hτx hβy hγy hδ hτ₁ βx γx).congr fun s _ ↦ ?_
  simp only [anisoSpatialLagKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1; ring

private theorem update_fin2_zero (τ : Fin 2 → ℝ) (x : ℝ) :
    Function.update τ 0 x = ![x, τ 1] := by ext j; fin_cases j <;> simp
private theorem update_fin2_one (τ : Fin 2 → ℝ) (x : ℝ) :
    Function.update τ 1 x = ![τ 0, x] := by ext j; fin_cases j <;> simp

/-- On any nonnegative lag box `lagDomain τMin τMax`, every coordinate slice via
`Function.update τ i` is positive, strictly decreasing, antitone, and convex. -/
theorem anisoSpatialLagKernel_update_shape {τx τy βx βy γx γy δ : ℝ}
    (hτx : 0 < τx) (hτy : 0 < τy)
    (hβx : βx ∈ Set.Ioc (0 : ℝ) 1) (hβy : βy ∈ Set.Ioc (0 : ℝ) 1)
    (hγx : γx ∈ Set.Ioc (0 : ℝ) 1) (hγy : γy ∈ Set.Ioc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    {τMin τMax τ : Fin 2 → ℝ} (hMin : ∀ i, 0 ≤ τMin i)
    (hτ : τ ∈ lagDomain τMin τMax) (i : Fin 2) :
    (∀ x ∈ Set.Icc (τMin i) (τMax i),
      0 < anisoSpatialLagKernel τx τy βx βy γx γy δ (Function.update τ i x)) ∧
    StrictAntiOn (fun x ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ (Function.update τ i x))
      (Set.Icc (τMin i) (τMax i)) ∧
    AntitoneOn (fun x ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ (Function.update τ i x))
      (Set.Icc (τMin i) (τMax i)) ∧
    ConvexOn ℝ (Set.Icc (τMin i) (τMax i))
      (fun x ↦ anisoSpatialLagKernel τx τy βx βy γx γy δ (Function.update τ i x)) := by
  have hsub : Set.Icc (τMin i) (τMax i) ⊆ Set.Ici 0 := fun _ hx ↦ le_trans (hMin i) hx.1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hτ1 : 0 ≤ τ 1 := le_trans (hMin 1) ((mem_lagDomain_iff.mp hτ 1).1)
    simp_rw [update_fin2_zero]
    have hs :=
      (strictAntiOn_anisoSpatialLagKernel_coord0 hτx hτy hβx.1 hγx.1 hδ hτ1 βy γy).mono hsub
    exact ⟨fun _ _ ↦ anisoSpatialLagKernel_pos _ _ _ _ _ _ _ _, hs, hs.antitoneOn,
      (convexOn_anisoSpatialLagKernel_coord0 hτx hτy hβx hγx hδ hτ1 βy γy).subset hsub
        (convex_Icc (τMin 0) (τMax 0))⟩
  · have hτ0 : 0 ≤ τ 0 := le_trans (hMin 0) ((mem_lagDomain_iff.mp hτ 0).1)
    simp_rw [update_fin2_one]
    have hs :=
      (strictAntiOn_anisoSpatialLagKernel_coord1 hτx hτy hβy.1 hγy.1 hδ hτ0 βx γx).mono hsub
    exact ⟨fun _ _ ↦ anisoSpatialLagKernel_pos _ _ _ _ _ _ _ _, hs, hs.antitoneOn,
      (convexOn_anisoSpatialLagKernel_coord1 hτx hτy hβy hγy hδ hτ0 βx γx).subset hsub
        (convex_Icc (τMin 1) (τMax 1))⟩

/-- Concrete instantiation of `anisoSpatialLagKernel_update_shape` at the benchmark tuple
$(3, 1, 2/5, 4/5, 1/2, 1/2, 1/2)$ on any nonnegative lag box. -/
theorem anisoSpatialLagKernel_benchmark_shape {τMin τMax τ : Fin 2 → ℝ}
    (hMin : ∀ i, 0 ≤ τMin i) (hτ : τ ∈ lagDomain τMin τMax) (i : Fin 2) :
    (∀ x ∈ Set.Icc (τMin i) (τMax i),
      0 < anisoSpatialLagKernel 3 1 (2 / 5) (4 / 5) (1 / 2) (1 / 2) (1 / 2)
        (Function.update τ i x)) ∧
    StrictAntiOn (fun x ↦ anisoSpatialLagKernel 3 1 (2 / 5) (4 / 5) (1 / 2) (1 / 2) (1 / 2)
      (Function.update τ i x)) (Set.Icc (τMin i) (τMax i)) ∧
    AntitoneOn (fun x ↦ anisoSpatialLagKernel 3 1 (2 / 5) (4 / 5) (1 / 2) (1 / 2) (1 / 2)
      (Function.update τ i x)) (Set.Icc (τMin i) (τMax i)) ∧
    ConvexOn ℝ (Set.Icc (τMin i) (τMax i))
      (fun x ↦ anisoSpatialLagKernel 3 1 (2 / 5) (4 / 5) (1 / 2) (1 / 2) (1 / 2)
        (Function.update τ i x)) := by
  exact anisoSpatialLagKernel_update_shape (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) hMin hτ i

/-! ### Log-Space Marginal-Plus-Residual Decomposition -/

/-- Log-space anisotropic coupling residual term. -/
noncomputable def anisoCouplingResidual (τx τy γx γy δ : ℝ) (τ : Fin 2 → ℝ) : ℝ :=
  -δ * (τ 0 / τx) ^ γx * (τ 1 / τy) ^ γy
/-- Unapplied definitional equation for `anisoCouplingResidual`. -/
theorem anisoCouplingResidual_def (τx τy γx γy δ : ℝ) :
    anisoCouplingResidual τx τy γx γy δ =
      fun τ ↦ -δ * (τ 0 / τx) ^ γx * (τ 1 / τy) ^ γy := by rfl
@[simp, grind =]
theorem anisoCouplingResidual_apply (τx τy γx γy δ : ℝ) (τ : Fin 2 → ℝ) :
    anisoCouplingResidual τx τy γx γy δ τ = -δ * (τ 0 / τx) ^ γx * (τ 1 / τy) ^ γy := by rfl

/-- Log-space decomposition of `anisoSpatialLagKernel` into its two marginal axis-slice
logarithms plus `anisoCouplingResidual`. -/
theorem log_anisoSpatialLagKernel_decomp (τx τy : ℝ) {βx βy γx γy : ℝ}
    (hβx : 0 < βx) (hβy : 0 < βy) (hγx : 0 < γx) (hγy : 0 < γy)
    (δ : ℝ) (τ : Fin 2 → ℝ) :
    Real.log (anisoSpatialLagKernel τx τy βx βy γx γy δ τ) =
      Real.log (anisoSpatialLagKernel τx τy βx βy γx γy δ ![τ 0, 0]) +
        Real.log (anisoSpatialLagKernel τx τy βx βy γx γy δ ![0, τ 1]) +
        anisoCouplingResidual τx τy γx γy δ τ := by
  simp only [anisoSpatialLagKernel_apply, anisoCouplingResidual_apply, Real.log_exp,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_div,
    Real.zero_rpow hβx.ne', Real.zero_rpow hβy.ne',
    Real.zero_rpow hγx.ne', Real.zero_rpow hγy.ne']
  ring

/-- Expression of `anisoCouplingResidual` as the log-kernel minus its two marginal axis-slice
logarithms. -/
theorem anisoCouplingResidual_eq_log_sub (τx τy : ℝ) {βx βy γx γy : ℝ}
    (hβx : 0 < βx) (hβy : 0 < βy) (hγx : 0 < γx) (hγy : 0 < γy)
    (δ : ℝ) (τ : Fin 2 → ℝ) :
    anisoCouplingResidual τx τy γx γy δ τ =
      Real.log (anisoSpatialLagKernel τx τy βx βy γx γy δ τ) -
        Real.log (anisoSpatialLagKernel τx τy βx βy γx γy δ ![τ 0, 0]) -
        Real.log (anisoSpatialLagKernel τx τy βx βy γx γy δ ![0, τ 1]) := by
  rw [log_anisoSpatialLagKernel_decomp τx τy hβx hβy hγx hγy δ τ]; ring

end Papers.arxiv_2607_11110
