module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badr Oulgiht, "Deep Learning for Singular
   PDEs: A Weighted Neural Network Approach", arXiv:2609.19335v1,
   https://arxiv.org/abs/2609.19335v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Variational and Classical PDE Theory for Weakly Singular Semilinear Elliptic Equations

This module formalizes the analytical and variational foundations of the weakly singular
semilinear elliptic Dirichlet boundary-value problem
$$-\Delta u = \frac{1}{u^\alpha} \quad \text{in } \Omega, \qquad
  u = 0 \quad \text{on } \partial\Omega, \qquad
  u > 0 \quad \text{in } \Omega,$$
for bounded domains $\Omega \subset \mathbb{R}^d$ and singularity exponent $0 < \alpha < 1$,
corresponding to Sections 1 and 2 of Badr Oulgiht, *Deep Learning for Singular PDEs: A Weighted
Neural Network Approach* (`arXiv:2609.19335v1`).

## Main declarations

* `Papers.arxiv_2609_19335.singularSource`: the singular nonlinear source
  $s \mapsto (s^\alpha)^{-1}$, with positivity, strict antitonicity
  (`strictAntiOn_singularSource`), convexity (`convexOn_singularSource`), smoothness on
  $(0, \infty)$ (`contDiffOn_singularSource`), and blow-up as $s \to 0^+$
  (`tendsto_singularSource_nhdsGT_zero`).
* `Papers.arxiv_2609_19335.IsClassicalForcedSingularSol` and
  `Papers.arxiv_2609_19335.IsClassicalSingularDirichletSol`: classical positive
  $C^2(\Omega) \cap C(\overline{\Omega})$ solutions of the forced and unforced singular Dirichlet
  problems, together with boundary vanishing from above
  (`tendsto_nhdsGT_zero_of_isClassicalSingularDirichletSol`) and boundary source blow-up
  (`tendsto_singularSource_of_isClassicalSingularDirichletSol`).
* `le_on_closure_of_singular_sub_super`, `le_of_isClassicalForcedSingularSol_le`,
  `eqOn_closure_of_isClassicalForcedSingularSol`, and
  `eqOn_closure_of_isClassicalSingularDirichletSol`: maximum-principle comparison and uniqueness
  on $\overline{\Omega}$ for classical positive solutions.
* `singularEnergy` and `singularEnergy1D`: the variational energy functional
  $\mathcal{J}(u) = \frac{1}{2}\int_\Omega |\nabla u|^2\,dx -
  \frac{1}{1-\alpha}\int_\Omega u^{1-\alpha}\,dx$ and its one-dimensional specialization on
  $(0, 1)$.
* `hasDerivAt_singularEnergy`, `hasDerivAt_singularEnergy_eq_eulerLagrange`,
  `neg_laplacian_eq_singularSource_iff_deriv_singularEnergy`,
  `hasDerivAt_singularEnergy_of_contDiffOn`,
  `hasDerivAt_singularEnergy_eq_eulerLagrange_of_contDiffOn`, and
  `neg_laplacian_eq_singularSource_iff_deriv_singularEnergy_of_contDiffOn`: multidimensional
  Gâteaux first variation, Green's identity integration by parts, and exact Euler--Lagrange
  characterizations of $-\Delta u = u^{-\alpha}$ on $\Omega$ under both global regularity and
  interior $C(\overline{\Omega}) \cap C^2(\Omega)$ finite-energy regularity.
* `hasDerivAt_singularEnergy1D`, `hasDerivAt_singularEnergy1D_eq_eulerLagrange`,
  `neg_deriv_deriv_eq_singularSource_iff_deriv_singularEnergy1D`,
  `hasDerivAt_singularEnergy1D_of_contDiffOn`,
  `hasDerivAt_singularEnergy1D_eq_eulerLagrange_of_contDiffOn`, and
  `neg_deriv_deriv_eq_singularSource_iff_deriv_singularEnergy1D_of_contDiffOn`: one-dimensional
  Gâteaux first variation, integration by parts, and Euler--Lagrange characterizations on $(0, 1)$
  under both global regularity on $[0, 1]$ and interior $C([0, 1]) \cap C^2((0, 1))$
  finite-energy regularity allowing $u(0) = u(1) = 0$.
* `isClassicalForcedSingularSol_one_sub_norm_sq_unitBall_two` and
  `exists_forcedSol_and_strict_energy_variation_unitBall_two`: explicit two-dimensional unit-disk
  ($d = 2$, $B(0, 1)$, $\alpha = 1/2$) inhabitation witnesses.

## Source correspondence

* `main.tex` (`arXiv:2609.19335v1`, Sections 1--2, lines 80--388):
  * `\label{eq:intro}`, `\label{eq:intro_alpha}`, `\label{eq:model}`,
    `\label{eq:alpha_range_math}` — `IsClassicalForcedSingularSol`,
    `IsClassicalSingularDirichletSol`, `le_on_closure_of_singular_sub_super`,
    `eqOn_closure_of_isClassicalSingularDirichletSol`.
  * `\label{eq:singular_limit}`, `\label{fig:singular_behavior}` — `singularSource`,
    `strictAntiOn_singularSource`, `convexOn_singularSource`, `tendsto_singularSource_nhdsGT_zero`,
    `tendsto_nhdsGT_zero_of_isClassicalSingularDirichletSol`,
    `tendsto_singularSource_of_isClassicalSingularDirichletSol`.
  * `\label{eq:energy}`, `\label{eq:mathematical_residual}`,
    `\label{sec:mathematical_overview}` — `singularEnergy`, `singularEnergy1D`,
    `hasDerivAt_singularEnergy`, `hasDerivAt_singularEnergy_eq_eulerLagrange`,
    `neg_laplacian_eq_singularSource_iff_deriv_singularEnergy`,
    `hasDerivAt_singularEnergy_of_contDiffOn`,
    `hasDerivAt_singularEnergy_eq_eulerLagrange_of_contDiffOn`,
    `neg_laplacian_eq_singularSource_iff_deriv_singularEnergy_of_contDiffOn`,
    `hasDerivAt_singularEnergy1D_eq_eulerLagrange`, `hasDerivAt_singularEnergy1D_of_contDiffOn`,
    `hasDerivAt_singularEnergy1D_eq_eulerLagrange_of_contDiffOn`, and
    `neg_deriv_deriv_eq_singularSource_iff_deriv_singularEnergy1D_of_contDiffOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19335

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Singular nonlinear source term -/

/-- The singular nonlinear source $s \mapsto (s^\alpha)^{-1}$ in $-\Delta u = u^{-\alpha}$. -/
def singularSource (α s : ℝ) : ℝ :=
  (s ^ α)⁻¹

/-- Definitional unfolding of `singularSource`. -/
theorem singularSource_def (α s : ℝ) : singularSource α s = (s ^ α)⁻¹ := by
  rfl

/-- On $[0, \infty)$, `singularSource α s` equals the negative real power $s^{-\alpha}$. -/
theorem singularSource_eq_rpow_neg {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    singularSource α s = s ^ (-α) :=
  (Real.rpow_neg hs α).symm

/-- Evaluating `singularSource` at $s = 1$ yields $1$ for every exponent $\alpha$. -/
@[simp, grind =]
theorem singularSource_one (α : ℝ) : singularSource α 1 = 1 := by
  simp [singularSource]

/-- At exponent $\alpha = 0$, `singularSource 0 s` equals $1$ for every $s$. -/
@[simp, grind =]
theorem singularSource_zero_exp (s : ℝ) : singularSource 0 s = 1 := by
  simp [singularSource]

/-- The singular source is strictly positive on $(0, \infty)$ for every real exponent $\alpha$. -/
theorem singularSource_pos {s : ℝ} (hs : 0 < s) (α : ℝ) : 0 < singularSource α s :=
  inv_pos.mpr (Real.rpow_pos_of_pos hs α)

/-- The singular source is nonnegative on $[0, \infty)$ for every real exponent $\alpha$. -/
theorem singularSource_nonneg {s : ℝ} (hs : 0 ≤ s) (α : ℝ) : 0 ≤ singularSource α s :=
  inv_nonneg.mpr (Real.rpow_nonneg hs α)

/-- For $\alpha > 0$, the singular source $s \mapsto (s^\alpha)^{-1}$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_singularSource {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (singularSource α) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx α) (Real.rpow_lt_rpow hx.le hxy hα)

/-- Monotone upper bound on `singularSource α s` from a positive lower bound $0 < c \le s$ when
$\alpha > 0$. -/
theorem singularSource_le_of_ge {α c s : ℝ} (hα : 0 < α) (hc : 0 < c) (hcs : c ≤ s) :
    singularSource α s ≤ singularSource α c :=
  (strictAntiOn_singularSource hα).antitoneOn hc (hc.trans_le hcs) hcs

/-- Pointwise derivative of `singularSource α` on $(0, \infty)$:
$\frac{d}{ds}(s^{-\alpha}) = -\alpha s^{-\alpha - 1}$. -/
theorem hasDerivAt_singularSource {s : ℝ} (hs : 0 < s) (α : ℝ) :
    HasDerivAt (singularSource α) (-α * s ^ (-α - 1)) s := by
  have heq : singularSource α =ᶠ[𝓝 s] fun t : ℝ ↦ t ^ (-α) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact singularSource_eq_rpow_neg (le_of_lt ht) α
  exact (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hs.ne')).congr_of_eventuallyEq heq

/-- For $\alpha > 0$, the singular source $s \mapsto (s^\alpha)^{-1}$ is convex on $(0, \infty)$. -/
theorem convexOn_singularSource {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ioi 0) (singularSource α) := by
  have hdiff : DifferentiableOn ℝ (singularSource α) (Set.Ioi 0) :=
    fun s hs ↦ (hasDerivAt_singularSource hs α).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (singularSource α)) (interior (Set.Ioi (0 : ℝ))) := by
    rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    rw [(hasDerivAt_singularSource hx' α).deriv, (hasDerivAt_singularSource hy' α).deriv]
    have hpow : y ^ (-α - 1) ≤ x ^ (-α - 1) := by
      have hexp : -α - 1 = -(α + 1) := by ring
      rw [hexp, ← singularSource_eq_rpow_neg hy'.le (α + 1),
        ← singularSource_eq_rpow_neg hx'.le (α + 1)]
      exact singularSource_le_of_ge (by linarith) hx' hxy
    exact mul_le_mul_of_nonpos_left hpow (by linarith)
  exact hmono.convexOn_of_deriv (convex_Ioi 0) hdiff.continuousOn
    (by rwa [isOpen_Ioi.interior_eq])

/-- Smoothness of `singularSource α` at any strictly positive argument $s > 0$. -/
theorem contDiffAt_singularSource {s : ℝ} (hs : 0 < s) (α : ℝ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (singularSource α) s :=
  (Real.contDiffAt_rpow_const_of_ne hs.ne').inv (Real.rpow_pos_of_pos hs α).ne'

/-- Smoothness of `singularSource α` on the open half-line $(0, \infty)$. -/
theorem contDiffOn_singularSource (α : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (singularSource α) (Set.Ioi 0) :=
  fun _ hs ↦ (contDiffAt_singularSource hs α).contDiffWithinAt

/-- Singular blow-up limit $\lim_{s \to 0^+} (s^\alpha)^{-1} = +\infty$ for $\alpha > 0$. -/
theorem tendsto_singularSource_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (singularSource α) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine ((tendsto_rpow_atTop hα).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  simp [Function.comp_apply, singularSource, Real.inv_rpow hs0]

/-! ### 2. Classical singular elliptic Dirichlet problem and maximum-principle comparison -/

/-- Classical positive solution $u \in C(\overline{\Omega}) \cap C^2(\Omega)$ of the forced
singular elliptic Dirichlet problem $-\Delta u = u^{-\alpha} + f$ in $\Omega$ with $u = g$ on
$\partial\Omega$ and $u > 0$ in $\Omega$. -/
def IsClassicalForcedSingularSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ (∀ x ∈ Ω, 0 < u x) ∧
    (∀ x ∈ frontier Ω, u x = g x) ∧ ∀ x ∈ Ω, -Δ u x = singularSource α (u x) + f x

/-- Definitional unfolding of `IsClassicalForcedSingularSol`. -/
theorem isClassicalForcedSingularSol_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalForcedSingularSol Ω α f g u =
      (ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ (∀ x ∈ Ω, 0 < u x) ∧
        (∀ x ∈ frontier Ω, u x = g x) ∧ ∀ x ∈ Ω, -Δ u x = singularSource α (u x) + f x) := by
  rfl

/-- Logical characterization of `IsClassicalForcedSingularSol`. -/
@[simp, grind =]
theorem isClassicalForcedSingularSol_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {f g u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalForcedSingularSol Ω α f g u ↔
      ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ (∀ x ∈ Ω, 0 < u x) ∧
        (∀ x ∈ frontier Ω, u x = g x) ∧ ∀ x ∈ Ω, -Δ u x = singularSource α (u x) + f x := by
  rfl

/-- Classical positive solution $u \in C(\overline{\Omega}) \cap C^2(\Omega)$ of the homogeneous
singular elliptic Dirichlet problem $-\Delta u = u^{-\alpha}$ in $\Omega$, $u = 0$ on
$\partial\Omega$, and $u > 0$ in $\Omega$. -/
def IsClassicalSingularDirichletSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ (∀ x ∈ Ω, 0 < u x) ∧
    (∀ x ∈ frontier Ω, u x = 0) ∧ ∀ x ∈ Ω, -Δ u x = singularSource α (u x)

/-- Definitional unfolding of `IsClassicalSingularDirichletSol`. -/
theorem isClassicalSingularDirichletSol_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalSingularDirichletSol Ω α u =
      (ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ (∀ x ∈ Ω, 0 < u x) ∧
        (∀ x ∈ frontier Ω, u x = 0) ∧ ∀ x ∈ Ω, -Δ u x = singularSource α (u x)) := by
  rfl

/-- Logical characterization of `IsClassicalSingularDirichletSol`. -/
@[simp, grind =]
theorem isClassicalSingularDirichletSol_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalSingularDirichletSol Ω α u ↔
      ContinuousOn u (closure Ω) ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧ (∀ x ∈ Ω, 0 < u x) ∧
        (∀ x ∈ frontier Ω, u x = 0) ∧ ∀ x ∈ Ω, -Δ u x = singularSource α (u x) := by
  rfl

/-- The homogeneous singular Dirichlet problem is the zero-forcing, zero-boundary specialization
of `IsClassicalForcedSingularSol`. -/
theorem isClassicalSingularDirichletSol_iff_forced {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalSingularDirichletSol Ω α u ↔ IsClassicalForcedSingularSol Ω α 0 0 u := by
  simp

/-- Every classical solution $u$ of the homogeneous singular Dirichlet problem approaches $0$ from
above ($u(x) \to 0^+$) along $\Omega$ at every boundary point $x_0 \in \partial\Omega$. -/
theorem tendsto_nhdsGT_zero_of_isClassicalSingularDirichletSol {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalSingularDirichletSol Ω α u) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ frontier Ω) :
    Filter.Tendsto u (nhdsWithin x₀ Ω) (nhdsWithin 0 (Set.Ioi 0)) := by
  rcases hu with ⟨hu_cont, -, hu_pos, hu_bdry, -⟩
  have htend : Filter.Tendsto u (nhdsWithin x₀ Ω) (𝓝 0) := by
    simpa [ContinuousWithinAt, hu_bdry x₀ hx₀] using (hu_cont x₀ hx₀.1).mono subset_closure
  exact tendsto_nhdsWithin_iff.mpr ⟨htend, eventually_mem_nhdsWithin.mono fun x hx ↦ hu_pos x hx⟩

/-- For $\alpha > 0$, the nonlinear source $x \mapsto (u(x)^\alpha)^{-1}$ of any classical solution
$u$ of the homogeneous singular Dirichlet problem diverges to $+\infty$ as $x \in \Omega$
approaches any boundary point $x_0 \in \partial\Omega$. -/
theorem tendsto_singularSource_of_isClassicalSingularDirichletSol {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 < α) (hu : IsClassicalSingularDirichletSol Ω α u)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.Tendsto (fun x ↦ singularSource α (u x)) (nhdsWithin x₀ Ω) Filter.atTop :=
  (tendsto_singularSource_nhdsGT_zero hα).comp
    (tendsto_nhdsGT_zero_of_isClassicalSingularDirichletSol hu hx₀)

/-- **Subsolution and supersolution comparison principle for the singular elliptic operator.**
On a bounded open domain $\Omega \subset \mathbb{R}^d$ with $\alpha > 0$, if $u_1, u_2 \in
C(\overline{\Omega}) \cap C^2(\Omega)$ are strictly positive in $\Omega$, satisfy $u_1 \le u_2$ on
$\partial\Omega$, and satisfy $-\Delta u_1 - u_1^{-\alpha} \le -\Delta u_2 - u_2^{-\alpha}$ in
$\Omega$, then $u_1 \le u_2$ throughout $\overline{\Omega}$. -/
theorem le_on_closure_of_singular_sub_super {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : 0 < α)
    (hcont₁ : ContinuousOn u₁ (closure Ω)) (hcont₂ : ContinuousOn u₂ (closure Ω))
    (hcd₁ : ∀ x ∈ Ω, ContDiffAt ℝ 2 u₁ x) (hcd₂ : ∀ x ∈ Ω, ContDiffAt ℝ 2 u₂ x)
    (hpos₁ : ∀ x ∈ Ω, 0 < u₁ x) (hpos₂ : ∀ x ∈ Ω, 0 < u₂ x)
    (hbdry : ∀ x ∈ frontier Ω, u₁ x ≤ u₂ x)
    (hpde : ∀ x ∈ Ω, -Δ u₁ x - singularSource α (u₁ x) ≤ -Δ u₂ x - singularSource α (u₂ x)) :
    ∀ x ∈ closure Ω, u₁ x ≤ u₂ x := by
  intro x hx
  set w : EuclideanSpace ℝ (Fin d) → ℝ := u₁ - u₂
  obtain ⟨x₀, hxcl, hxmax⟩ :=
    hbdd.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ (hcont₁.sub hcont₂)
  have hw_nonpos : w x₀ ≤ 0 := by
    by_cases hx₀ : x₀ ∈ Ω
    · by_contra hpos
      rw [not_le] at hpos
      have hlt : u₂ x₀ < u₁ x₀ := by simpa [w, Pi.sub_apply, sub_pos] using hpos
      have hloc : IsLocalMax w x₀ :=
        hxmax.isLocalMax (Filter.mem_of_superset (hopen.mem_nhds hx₀) subset_closure)
      have hlap_le : Δ w x₀ ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax ((hcd₁ x₀ hx₀).sub (hcd₂ x₀ hx₀)) hloc
      have hlap_sub : Δ w x₀ = Δ u₁ x₀ - Δ u₂ x₀ := (hcd₁ x₀ hx₀).laplacian_sub (hcd₂ x₀ hx₀)
      have hsrc_lt : singularSource α (u₁ x₀) < singularSource α (u₂ x₀) :=
        strictAntiOn_singularSource hα (hpos₂ x₀ hx₀) (hpos₁ x₀ hx₀) hlt
      linarith [hpde x₀ hx₀]
    · have hxfr : x₀ ∈ frontier Ω := by rw [frontier, hopen.interior_eq]; exact ⟨hxcl, hx₀⟩
      simpa [w, Pi.sub_apply, sub_nonpos] using hbdry x₀ hxfr
  have hwx0 : u₁ x - u₂ x ≤ 0 := by simpa [w, Pi.sub_apply] using (hxmax hx).trans hw_nonpos
  linarith

/-- Order comparison on $\overline{\Omega}$ for classical positive solutions of the forced singular
Dirichlet problem under ordered forcing $f_1 \le f_2$ and ordered boundary data $g_1 \le g_2$. -/
theorem le_of_isClassicalForcedSingularSol_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {f₁ f₂ g₁ g₂ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : 0 < α)
    (hu₁ : IsClassicalForcedSingularSol Ω α f₁ g₁ u₁)
    (hu₂ : IsClassicalForcedSingularSol Ω α f₂ g₂ u₂)
    (hf : ∀ x ∈ Ω, f₁ x ≤ f₂ x) (hg : ∀ x ∈ frontier Ω, g₁ x ≤ g₂ x) :
    ∀ x ∈ closure Ω, u₁ x ≤ u₂ x := by
  rcases hu₁ with ⟨hcont₁, hcd₁, hpos₁, hbdry₁, hpde₁⟩
  rcases hu₂ with ⟨hcont₂, hcd₂, hpos₂, hbdry₂, hpde₂⟩
  refine le_on_closure_of_singular_sub_super hopen hbdd hα hcont₁ hcont₂ hcd₁ hcd₂
    hpos₁ hpos₂ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [hbdry₁ x hx, hbdry₂ x hx]; exact hg x hx
  · linarith [hpde₁ x hx, hpde₂ x hx, hf x hx]

/-- Uniqueness on $\overline{\Omega}$ for classical positive solutions of the forced singular
elliptic Dirichlet problem when $\alpha > 0$. -/
theorem eqOn_closure_of_isClassicalForcedSingularSol {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} {f g u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : 0 < α)
    (hu₁ : IsClassicalForcedSingularSol Ω α f g u₁)
    (hu₂ : IsClassicalForcedSingularSol Ω α f g u₂) :
    Set.EqOn u₁ u₂ (closure Ω) := fun x hx ↦
  le_antisymm
    (le_of_isClassicalForcedSingularSol_le hopen hbdd hα hu₁ hu₂
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x hx)
    (le_of_isClassicalForcedSingularSol_le hopen hbdd hα hu₂ hu₁
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x hx)

/-- Uniqueness on $\Omega$ for classical positive solutions of the forced singular elliptic
Dirichlet problem when $\alpha > 0$. -/
theorem eqOn_of_isClassicalForcedSingularSol {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} {f g u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : 0 < α)
    (hu₁ : IsClassicalForcedSingularSol Ω α f g u₁)
    (hu₂ : IsClassicalForcedSingularSol Ω α f g u₂) :
    Set.EqOn u₁ u₂ Ω :=
  (eqOn_closure_of_isClassicalForcedSingularSol hopen hbdd hα hu₁ hu₂).mono subset_closure

/-- Uniqueness on $\overline{\Omega}$ for classical positive solutions of the homogeneous singular
elliptic Dirichlet problem $-\Delta u = u^{-\alpha}$ in $\Omega$, $u = 0$ on $\partial\Omega$, for
$\alpha > 0$. -/
theorem eqOn_closure_of_isClassicalSingularDirichletSol {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : 0 < α)
    (hu₁ : IsClassicalSingularDirichletSol Ω α u₁)
    (hu₂ : IsClassicalSingularDirichletSol Ω α u₂) :
    Set.EqOn u₁ u₂ (closure Ω) :=
  eqOn_closure_of_isClassicalForcedSingularSol hopen hbdd hα
    (isClassicalSingularDirichletSol_iff_forced.mp hu₁)
    (isClassicalSingularDirichletSol_iff_forced.mp hu₂)

/-- Uniqueness on $\Omega$ for classical positive solutions of the homogeneous singular elliptic
Dirichlet problem when $\alpha > 0$. -/
theorem eqOn_of_isClassicalSingularDirichletSol {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : 0 < α)
    (hu₁ : IsClassicalSingularDirichletSol Ω α u₁)
    (hu₂ : IsClassicalSingularDirichletSol Ω α u₂) :
    Set.EqOn u₁ u₂ Ω :=
  (eqOn_closure_of_isClassicalSingularDirichletSol hopen hbdd hα hu₁ hu₂).mono subset_closure

/-! ### 3. Variational energy functional, Gâteaux first variation, and Euler--Lagrange equation -/

/-- The variational energy functional
$$\mathcal{J}(u) = \frac{1}{2}\int_\Omega \|\nabla u(x)\|^2\,dx -
  \frac{1}{1-\alpha}\int_\Omega u(x)^{1-\alpha}\,dx$$
associated with $-\Delta u = u^{-\alpha}$ on $\Omega \subset \mathbb{R}^d$. -/
def singularEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2) * (∫ x in Ω, ‖∇ u x‖ ^ 2) - (1 / (1 - α)) * (∫ x in Ω, u x ^ (1 - α))

/-- Definitional unfolding of `singularEnergy`. -/
theorem singularEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    singularEnergy Ω α u =
      (1 / 2) * (∫ x in Ω, ‖∇ u x‖ ^ 2) - (1 / (1 - α)) * (∫ x in Ω, u x ^ (1 - α)) := by
  rfl

/-- The one-dimensional variational energy functional on $(0, 1)$:
$$\mathcal{J}_{1\mathrm{D}}(u) = \frac{1}{2}\int_0^1 (u'(x))^2\,dx -
  \frac{1}{1-\alpha}\int_0^1 u(x)^{1-\alpha}\,dx.$$ -/
def singularEnergy1D (α : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ x in Set.Ioo (0 : ℝ) 1, (deriv u x) ^ 2) -
    (1 / (1 - α)) * (∫ x in Set.Ioo (0 : ℝ) 1, u x ^ (1 - α))

/-- Definitional unfolding of `singularEnergy1D`. -/
theorem singularEnergy1D_def (α : ℝ) (u : ℝ → ℝ) :
    singularEnergy1D α u =
      (1 / 2) * (∫ x in Set.Ioo (0 : ℝ) 1, (deriv u x) ^ 2) -
        (1 / (1 - α)) * (∫ x in Set.Ioo (0 : ℝ) 1, u x ^ (1 - α)) := by
  rfl

/-- Gradient linearity for perturbations $u + \varepsilon v$ of differentiable scalar functions. -/
private lemma gradient_add_const_mul {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdu : DifferentiableAt ℝ u x) (hdv : DifferentiableAt ℝ v x)
    (ε : ℝ) :
    ∇ (fun y ↦ u y + ε * v y) x = ∇ u x + ε • ∇ v x := by
  have hfderiv : fderiv ℝ (fun y ↦ u y + ε * v y) x = fderiv ℝ u x + ε • fderiv ℝ v x :=
    (hdu.hasFDerivAt.add (hdv.hasFDerivAt.const_mul ε)).fderiv
  simp [gradient, hfderiv]

/-- Continuity of the Euclidean gradient of a $C^1$ scalar function. -/
private lemma continuous_gradient_of_contDiff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) :
    Continuous (∇ u) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

/-- Gâteaux derivative at `ε = 0` of a half-quadratic set integral
`ε ↦ (1 / 2) * ∫ x in s, G ε x ∂μ` when `G ε =ᵐ A + (2 * ε) * B + ε ^ 2 * C` on `s`. -/
private lemma hasDerivAt_half_setIntegral_quadratic
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {s : Set E}
    {G : ℝ → E → ℝ} {A B C : E → ℝ}
    (hA : IntegrableOn A s μ) (hB : IntegrableOn B s μ) (hC : IntegrableOn C s μ)
    (hG : ∀ ε : ℝ, G ε =ᵐ[μ.restrict s] fun x ↦ (A x + (2 * ε) * B x) + ε ^ 2 * C x) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2) * ∫ x in s, G ε x ∂μ) (∫ x in s, B x ∂μ) 0 := by
  have hexp : (fun ε : ℝ ↦ (1 / 2) * ∫ x in s, G ε x ∂μ) =
      fun ε : ℝ ↦ (1 / 2) * (∫ x in s, A x ∂μ) + ε * (∫ x in s, B x ∂μ) +
        (1 / 2) * ε ^ 2 * (∫ x in s, C x ∂μ) := by
    ext ε
    rw [integral_congr_ae (hG ε),
      integral_add (f := fun x ↦ A x + (2 * ε) * B x) (g := fun x ↦ ε ^ 2 * C x)
        (Integrable.add hA (hB.const_mul (2 * ε))) (hC.const_mul (ε ^ 2)),
      integral_add (f := A) (g := fun x ↦ (2 * ε) * B x) hA (hB.const_mul (2 * ε)),
      integral_const_mul, integral_const_mul]
    ring
  rw [hexp]
  convert ((hasDerivAt_const (0 : ℝ) ((1 / 2) * ∫ x in s, A x ∂μ)).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x in s, B x ∂μ))).fun_add
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2)).mul_const (∫ x in s, C x ∂μ)) using 1
  ring

/-- Gâteaux derivative of the Dirichlet energy term
$\frac{1}{2}\int_\Omega \|\nabla(u + \varepsilon v)\|^2$ at $\varepsilon = 0$ on any bounded set
$\Omega$. -/
private lemma hasDerivAt_dirichlet_term {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : Bornology.IsBounded Ω) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2) * ∫ x in Ω, ‖∇ (fun y ↦ u y + ε * v y) x‖ ^ 2)
      (∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) 0 := by
  have hgu : Continuous (∇ u) := continuous_gradient_of_contDiff hu
  have hgv : Continuous (∇ v) := continuous_gradient_of_contDiff hv
  refine hasDerivAt_half_setIntegral_quadratic
    (((hgu.norm.pow 2).continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
      subset_closure)
    (((hgu.inner hgv).continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
      subset_closure)
    (((hgv.norm.pow 2).continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
      subset_closure)
    fun ε ↦ ae_of_all _ fun x ↦ ?_
  dsimp only [Pi.pow_apply]
  rw [gradient_add_const_mul (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x) ε,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Differentiation under the integral sign for `ε ↦ ∫ x in k, (u x + ε * v x) ^ (1 - α)` over a
compact set `k` inside an open set `U_reg` where `u` is `C^1` and positive on `k`. -/
private lemma hasDerivAt_rpow_setIntegral_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {U_reg k : Set E} (α : ℝ) {u v : E → ℝ}
    (hU_reg : IsOpen U_reg) (hk_compact : IsCompact k) (hk_reg : k ⊆ U_reg)
    (hu_cd : ∀ x ∈ U_reg, ContDiffAt ℝ 1 u x) (hupos : ∀ x ∈ k, 0 < u x) (hv : ContDiff ℝ 1 v) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x in k, (u x + ε * v x) ^ (1 - α))
      (∫ x in k, (1 - α) * (singularSource α (u x) * v x)) 0 := by
  have hu_cont_reg : ContinuousOn u U_reg :=
    fun x hx ↦ (hu_cd x hx).continuousAt.continuousWithinAt
  have hlin_cont : ContinuousOn (fun p : ℝ × E ↦ u p.2 + p.1 * v p.2) (Set.univ ×ˢ U_reg) :=
    (hu_cont_reg.comp continuousOn_snd mapsTo_snd_prod).add
      (continuousOn_fst.mul (hv.continuous.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)))
  set W : Set (ℝ × E) := (Set.univ ×ˢ U_reg) ∩ (fun p : ℝ × E ↦ u p.2 + p.1 * v p.2) ⁻¹' Set.Ioi 0
  have hW_open : IsOpen W := hlin_cont.isOpen_inter_preimage (isOpen_univ.prod hU_reg) isOpen_Ioi
  have h0k : ({0} : Set ℝ) ×ˢ k ⊆ W := by
    rintro ⟨ε, x⟩ ⟨hε, hxk⟩
    dsimp only at hε hxk
    rw [Set.mem_singleton_iff.mp hε]
    exact ⟨⟨trivial, hk_reg hxk⟩, by simpa using hupos x hxk⟩
  obtain ⟨U₀, V₀, hUopen, -, h0U₀, hkV₀, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hk_compact hW_open h0k
  let f : ℝ → E → ℝ := fun ε x ↦ (u x + ε * v x) ^ (1 - α)
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (U₀ ×ˢ k) := fun p hp ↦ by
    have hpW : 0 < u p.2 + p.1 * v p.2 := (hUV_sub ⟨hp.1, hkV₀ hp.2⟩).2
    have hlin : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ u q.2 + q.1 * v q.2) p :=
      ((hu_cd p.2 (hk_reg hp.2)).comp p contDiffAt_snd).add
        (contDiffAt_fst.mul (hv.contDiffAt.comp p contDiffAt_snd))
    exact ((Real.contDiffAt_rpow_const_of_ne hpW.ne').comp p hlin).contDiffWithinAt
  have hfd := (hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := f)
    (hUopen.mem_nhds (h0U₀ (Set.mem_singleton 0))) hk_compact hk_compact.measure_lt_top.ne
    Subset.rfl hf_cd).hasDerivAt
  have hint : IntegrableOn (fun x ↦ fderiv ℝ (fun ε : ℝ ↦ f ε x) 0) k :=
    (((hf_cd.fderiv_left hUopen (n := 0)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨h0U₀ (Set.mem_singleton 0), hx⟩).integrableOn_compact hk_compact
  have hfd' : HasDerivAt (fun ε : ℝ ↦ ∫ x in k, f ε x)
      (∫ x in k, fderiv ℝ (fun ε : ℝ ↦ f ε x) 0 1) 0 := by
    simpa [ContinuousLinearMap.integral_apply hint] using hfd
  have hcongr : (∫ x in k, fderiv ℝ (fun ε : ℝ ↦ f ε x) 0 1) =
      ∫ x in k, (1 - α) * (singularSource α (u x) * v x) := by
    refine setIntegral_congr_fun hk_compact.measurableSet fun x hxk ↦ ?_
    have hux : 0 < u x := hupos x hxk
    have hd_rpow : HasDerivAt (fun ε : ℝ ↦ f ε x)
        (v x * (1 - α) * (u x + 0 * v x) ^ ((1 - α) - 1)) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x) :
        HasDerivAt (fun ε : ℝ ↦ u x + ε * v x) (v x) 0).rpow_const
        (Or.inl (by simpa using hux.ne'))
    rw [hd_rpow.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_mul, add_zero,
      show (1 - α) - 1 = -α by ring, ← singularSource_eq_rpow_neg hux.le α]
    ring
  rwa [hcongr] at hfd'

/-- Gâteaux derivative of the nonlinear potential integral
`ε ↦ (1 / (1 - α)) * ∫ x in Ω, (u x + ε * v x) ^ (1 - α)` at `ε = 0` when `v` has compact support
inside a bounded set `Ω` and `u` is continuous on `closure Ω` and `C^1` on an open neighborhood
`U_reg` of `tsupport v`. -/
private lemma hasDerivAt_potential_term
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasureSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {Ω U_reg : Set E} {α : ℝ} {u v : E → ℝ}
    (hbdd : Bornology.IsBounded Ω) (hU_reg : IsOpen U_reg) (hα : α < 1)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ∀ x ∈ U_reg, ContDiffAt ℝ 1 u x)
    (hupos : ∀ x ∈ tsupport v, 0 < u x)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hvsupp : tsupport v ⊆ Ω) (hk_reg : tsupport v ⊆ U_reg) :
    HasDerivAt
      (fun ε : ℝ ↦ (1 / (1 - α)) * ∫ x in Ω, (u x + ε * v x) ^ (1 - α))
      (∫ x in Ω, singularSource α (u x) * v x) 0 := by
  set k : Set E := tsupport v
  let f : ℝ → E → ℝ := fun ε x ↦ (u x + ε * v x) ^ (1 - α)
  have hf_k_deriv := hasDerivAt_rpow_setIntegral_compact α hU_reg hvc hk_reg hu_cd hupos hv
  have hpot_eq : ∀ ε : ℝ, (∫ x in Ω, f ε x) =
      ((∫ x in Ω, u x ^ (1 - α)) - ∫ x in k, u x ^ (1 - α)) + ∫ x in k, f ε x := by
    intro ε
    have hfcont : ContinuousOn (f ε) (closure Ω) :=
      (hu_cont.add (continuousOn_const.mul hv.continuous.continuousOn)).rpow_const
        fun _ _ ↦ Or.inr (sub_nonneg.mpr hα.le)
    have hucont : ContinuousOn (fun x ↦ u x ^ (1 - α)) (closure Ω) :=
      hu_cont.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hα.le)
    have hdiff_eq : (∫ x in Ω, (f ε x - u x ^ (1 - α))) = ∫ x in k, (f ε x - u x ^ (1 - α)) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
            simp [f, image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (hvsupp h)],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxk ↦ by
            simp [f, image_eq_zero_of_notMem_tsupport hxk]]
    rw [integral_sub ((hfcont.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure)
        ((hucont.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure),
      integral_sub ((hfcont.mono (hvsupp.trans subset_closure)).integrableOn_compact hvc)
        ((hucont.mono (hvsupp.trans subset_closure)).integrableOn_compact hvc)] at hdiff_eq
    linarith
  have hsrc_eq : (∫ x in k, singularSource α (u x) * v x) =
      ∫ x in Ω, singularSource α (u x) * v x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxk ↦ by
          simp [image_eq_zero_of_notMem_tsupport hxk],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (hvsupp h)]]
  change HasDerivAt (fun ε : ℝ ↦ (1 / (1 - α)) * ∫ x in Ω, f ε x) _ 0
  simp_rw [hpot_eq]
  have hd := ((hasDerivAt_const (0 : ℝ)
    ((∫ x in Ω, u x ^ (1 - α)) - ∫ x in k, u x ^ (1 - α))).fun_add hf_k_deriv).const_mul
    (1 / (1 - α))
  have hval : (1 / (1 - α)) * (0 + ∫ x in k, (1 - α) * (singularSource α (u x) * v x)) =
      ∫ x in Ω, singularSource α (u x) * v x := by
    rw [zero_add, integral_const_mul, ← mul_assoc,
      one_div_mul_cancel (sub_ne_zero.mpr hα.ne'), one_mul, hsrc_eq]
  rwa [hval] at hd

/-- **Multidimensional Gâteaux first variation of the singular energy functional.**
For a bounded set $\Omega \subset \mathbb{R}^d$, $\alpha < 1$, $u \in C^1(\mathbb{R}^d)$
strictly positive on $\Omega$, and a compactly supported $C^1$ test variation $v$ with
$\mathrm{tsupport}(v) \subseteq \Omega$,
$$\left.\frac{d}{d\varepsilon}\mathcal{J}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_\Omega \langle \nabla u, \nabla v\rangle\,dx - \int_\Omega u^{-\alpha} v\,dx.$$ -/
theorem hasDerivAt_singularEnergy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : Bornology.IsBounded Ω) (hα : α < 1)
    (hu : ContDiff ℝ 1 u) (hupos : ∀ x ∈ Ω, 0 < u x)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (hvsupp : tsupport v ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy Ω α (fun x ↦ u x + ε * v x))
      ((∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) - ∫ x in Ω, singularSource α (u x) * v x) 0 :=
  (hasDerivAt_dirichlet_term hbdd hu hv).fun_sub
    (hasDerivAt_potential_term hbdd isOpen_univ hα hu.continuous.continuousOn
      (fun _ _ ↦ hu.contDiffAt) (fun x hx ↦ hupos x (hvsupp hx)) hv hvc hvsupp (subset_univ _))

/-- Integrability of a product `F * v` when `v` is continuous with compact support and `F` is
continuous on `tsupport v`. -/
private lemma integrable_mul_of_hasCompactSupport
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {F v : E → ℝ}
    (hF : ContinuousOn F (tsupport v)) (hv : Continuous v) (hvc : HasCompactSupport v) :
    Integrable (fun x ↦ F x * v x) μ := by
  rw [← integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right _ _).trans (subset_tsupport v))]
  exact (hF.mul hv.continuousOn).integrableOn_compact hvc

/-- Combine an integration-by-parts identity with the nonlinear source integral into a single
Euler--Lagrange residual integral on `s`. -/
private lemma sub_setIntegral_mul_eq_eulerLagrange
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {s : Set E} {A B v : E → ℝ} {L : ℝ}
    (hL : L = ∫ x in s, A x * v x ∂μ)
    (hA : IntegrableOn (fun x ↦ A x * v x) s μ) (hB : IntegrableOn (fun x ↦ B x * v x) s μ) :
    L - ∫ x in s, B x * v x ∂μ = ∫ x in s, (A x - B x) * v x ∂μ := by
  rw [hL, ← integral_sub hA hB]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- A compactly supported test function's pairing over a set containing its support equals its
pairing over the whole space. -/
private lemma setIntegral_mul_eq_integral_of_tsupport_subset
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E} {s : Set E} {F v : E → ℝ}
    (hvsupp : tsupport v ⊆ s) :
    (∫ x in s, F x * v x ∂μ) = ∫ x, F x * v x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hxs ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxs (hvsupp h)]

/-- **Euler--Lagrange integration by parts for the singular energy functional.**
When $u \in C^2(\mathbb{R}^d)$ is strictly positive on a bounded set $\Omega \subset \mathbb{R}^d$
and $\alpha < 1$, Green's identity rewrites the Gâteaux derivative of `singularEnergy` along any
compactly supported $C^1$ test variation $v$ ($\mathrm{tsupport}(v) \subseteq \Omega$) as
$$\left.\frac{d}{d\varepsilon}\mathcal{J}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_\Omega \bigl(-\Delta u(x) - u(x)^{-\alpha}\bigr)\,v(x)\,dx.$$ -/
theorem hasDerivAt_singularEnergy_eq_eulerLagrange {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : Bornology.IsBounded Ω) (hα : α < 1)
    (hu : ContDiff ℝ 2 u) (hupos : ∀ x ∈ Ω, 0 < u x)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (hvsupp : tsupport v ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy Ω α (fun x ↦ u x + ε * v x))
      (∫ x in Ω, (-Δ u x - singularSource α (u x)) * v x) 0 := by
  have hd := hasDerivAt_singularEnergy hbdd hα (hu.of_le (by norm_num)) hupos hv hvc hvsupp
  have hgreen_set : (∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) = ∫ x in Ω, (-Δ u x) * v x := by
    have h1 : (∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) = ∫ x, ⟪∇ u x, ∇ v x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        rw [(notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxΩ (hvsupp h)).gradient_eq]
        simp [gradient]
    rw [h1, setIntegral_mul_eq_integral_of_tsupport_subset hvsupp,
      TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian hu hv hvc, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hint_lap : IntegrableOn (fun x ↦ (-Δ u x) * v x) Ω :=
    (integrable_mul_of_hasCompactSupport hu.continuous_laplacian.neg.continuousOn
      hv.continuous hvc).integrableOn
  have hint_src : IntegrableOn (fun x ↦ singularSource α (u x) * v x) Ω :=
    (integrable_mul_of_hasCompactSupport
      ((contDiffOn_singularSource α (n := 0)).continuousOn.comp hu.continuous.continuousOn
        fun x hx ↦ hupos x (hvsupp hx)) hv.continuous hvc).integrableOn
  rwa [sub_setIntegral_mul_eq_eulerLagrange hgreen_set hint_lap hint_src] at hd

/-- Fundamental lemma of the calculus of variations on an open set `U` of a finite-dimensional real
normed space equipped with an additive Haar volume measure: a continuous function `R` on `U` whose
integral against every smooth compactly supported test function vanishes must vanish on `U`. -/
private lemma eq_zero_of_forall_smooth_test_setIntegral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {R : E → ℝ} (hR_cont : ContinuousOn R U)
    (hvanish : ∀ v : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ U →
      ∫ x in U, R x * v x = 0)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    R x₀ = 0 := by
  by_contra hRne
  set s : ℝ := if 0 < R x₀ then 1 else -1
  have hsR_pos : 0 < s * R x₀ := by
    dsimp only [s]
    split_ifs with hpos
    · linarith
    · rcases lt_or_gt_of_ne hRne with hneg | hpos'
      · linarith
      · exact absurd hpos' hpos
  have hsR_contAt : ContinuousAt (fun x ↦ s * R x) x₀ :=
    (continuousOn_const.mul hR_cont).continuousAt (hU.mem_nhds hx₀)
  have hV_nhds : U ∩ {x | s * R x₀ / 2 < s * R x} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀)
      (hsR_contAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hsR_pos)))
  obtain ⟨v, hv_sub, hvc, hvd, hv01, hvx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hV_nhds
  have hvsupp : tsupport v ⊆ U := hv_sub.trans inter_subset_left
  have hs_int_zero : ∫ x, (s * R x) * v x = 0 := by
    have hset : ∫ x in U, s * (R x * v x) = 0 := by
      rw [integral_const_mul, hvanish v hvd hvc hvsupp, mul_zero]
    have hall : ∫ x, s * (R x * v x) = 0 := by
      rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hvsupp h)]] at hset
    simpa only [mul_assoc] using hall
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦ (hv01 (mem_range_self x)).1
  have hvi : Integrable v := hvd.continuous.integrable_of_hasCompactSupport hvc
  have hv_int_pos : 0 < ∫ x, v x :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := x₀)
      hvd.continuous hvi hv_nonneg (by rw [hvx₀]; exact one_ne_zero)
  have hsR_int : Integrable (fun x ↦ (s * R x) * v x) :=
    integrable_mul_of_hasCompactSupport (continuousOn_const.mul (hR_cont.mono hvsupp))
      hvd.continuous hvc
  have hle : (s * R x₀ / 2) * (∫ x, v x) ≤ ∫ x, (s * R x) * v x := by
    rw [← integral_const_mul]
    refine integral_mono (hvi.const_mul _) hsR_int fun x ↦ ?_
    by_cases hxk : x ∈ tsupport v
    · exact mul_le_mul_of_nonneg_right (le_of_lt (hv_sub hxk).2) (hv_nonneg x)
    · simp [image_eq_zero_of_notMem_tsupport hxk]
  have hpos_lhs : 0 < (s * R x₀ / 2) * ∫ x, v x := mul_pos (half_pos hsR_pos) hv_int_pos
  linarith

/-- **Euler--Lagrange characterization of the singular elliptic equation.**
On a bounded open domain $\Omega \subset \mathbb{R}^d$ with $\alpha < 1$, a function
$u \in C^2(\mathbb{R}^d)$ strictly positive on $\Omega$ satisfies $-\Delta u = u^{-\alpha}$
pointwise on $\Omega$ if and only if the Gâteaux derivative of `singularEnergy` at $\varepsilon = 0$
vanishes along every smooth compactly supported test function $v$ with
$\mathrm{tsupport}(v) \subseteq \Omega$. -/
theorem neg_laplacian_eq_singularSource_iff_deriv_singularEnergy {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : α < 1)
    (hu : ContDiff ℝ 2 u) (hupos : ∀ x ∈ Ω, 0 < u x) :
    (∀ x ∈ Ω, -Δ u x = singularSource α (u x)) ↔
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ Ω →
        deriv (fun ε : ℝ ↦ singularEnergy Ω α (fun x ↦ u x + ε * v x)) 0 = 0 := by
  constructor
  · intro hpde v hv hvc hvsupp
    rw [(hasDerivAt_singularEnergy_eq_eulerLagrange hbdd hα hu hupos
      (hv.of_le (by simp)) hvc hvsupp).deriv]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hpde x hx]
  · intro hvar x₀ hx₀
    have hR_cont : ContinuousOn (fun x ↦ -Δ u x - singularSource α (u x)) Ω :=
      hu.continuous_laplacian.neg.continuousOn.sub
        ((contDiffOn_singularSource α (n := 0)).continuousOn.comp hu.continuous.continuousOn
          fun x hx ↦ hupos x hx)
    have hR0 := eq_zero_of_forall_smooth_test_setIntegral_eq_zero hopen hR_cont
      (fun v hv hvc hvsupp ↦
        ((hasDerivAt_singularEnergy_eq_eulerLagrange hbdd hα hu hupos
          (hv.of_le (by simp)) hvc hvsupp).deriv).symm.trans (hvar v hv hvc hvsupp)) hx₀
    linarith

/-- **Interior-regularity multidimensional Gâteaux first variation of `singularEnergy`.**
On a bounded open domain $\Omega \subset \mathbb{R}^d$ with $\alpha < 1$, if
$u \in C(\overline{\Omega}) \cap C^1(\Omega)$ is strictly positive in $\Omega$ with finite
Dirichlet energy $\int_\Omega \|\nabla u\|^2\,dx < \infty$, and $v \in C^1(\mathbb{R}^d)$ has
compact support $\mathrm{tsupport}(v) \subseteq \Omega$, then
$$\left.\frac{d}{d\varepsilon}\mathcal{J}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_\Omega \langle \nabla u, \nabla v\rangle\,dx - \int_\Omega u^{-\alpha} v\,dx.$$ -/
theorem hasDerivAt_singularEnergy_of_contDiffOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : α < 1)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 1 u x)
    (hu_grad : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω) (hupos : ∀ x ∈ Ω, 0 < u x)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (hvsupp : tsupport v ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy Ω α (fun x ↦ u x + ε * v x))
      ((∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) - ∫ x in Ω, singularSource α (u x) * v x) 0 := by
  have hu_cdo : ContDiffOn ℝ 1 u Ω := fun x hx ↦ (hu_cd x hx).contDiffWithinAt
  have hgu_on : ContinuousOn (∇ u) Ω :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      (hu_cdo.continuousOn_fderiv_of_isOpen hopen le_rfl)
  have hgv : Continuous (∇ v) := continuous_gradient_of_contDiff hv
  have hint_uv : IntegrableOn (fun x ↦ ⟪∇ u x, ∇ v x⟫_ℝ) Ω := by
    have hsupp : Function.support (fun x ↦ ⟪∇ u x, ∇ v x⟫_ℝ) ⊆ tsupport v := by
      intro x hx
      by_contra hxk
      apply hx
      dsimp only
      rw [(notMem_tsupport_iff_eventuallyEq.mp hxk).gradient_eq]
      simp [gradient]
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp
      (((hgu_on.mono hvsupp).inner hgv.continuousOn).integrableOn_compact hvc)).integrableOn
  have hdir : HasDerivAt
      (fun ε : ℝ ↦ (1 / 2) * ∫ x in Ω, ‖∇ (fun y ↦ u y + ε * v y) x‖ ^ 2)
      (∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) 0 := by
    refine hasDerivAt_half_setIntegral_quadratic hu_grad hint_uv
      (((hgv.norm.pow 2).continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
        subset_closure)
      fun ε ↦ (ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
    dsimp only [Pi.pow_apply]
    rw [gradient_add_const_mul ((hu_cd x hx).differentiableAt one_ne_zero)
        (hv.differentiable one_ne_zero x) ε,
      norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  exact hdir.fun_sub
    (hasDerivAt_potential_term hbdd hopen hα hu_cont hu_cd
      (fun x hx ↦ hupos x (hvsupp hx)) hv hvc hvsupp hvsupp)

/-- **Interior-regularity Euler--Lagrange integration by parts for `singularEnergy`.**
On a bounded open domain $\Omega \subset \mathbb{R}^d$ with $\alpha < 1$, if
$u \in C(\overline{\Omega}) \cap C^2(\Omega)$ is strictly positive in $\Omega$ with finite
Dirichlet energy $\int_\Omega \|\nabla u\|^2\,dx < \infty$, then along every smooth compactly
supported test function $v \in C_c^\infty(\Omega)$,
$$\left.\frac{d}{d\varepsilon}\mathcal{J}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_\Omega \bigl(-\Delta u(x) - u(x)^{-\alpha}\bigr)\,v(x)\,dx.$$ -/
theorem hasDerivAt_singularEnergy_eq_eulerLagrange_of_contDiffOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : α < 1)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hu_grad : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω) (hupos : ∀ x ∈ Ω, 0 < u x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v) (hvsupp : tsupport v ⊆ Ω) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy Ω α (fun x ↦ u x + ε * v x))
      (∫ x in Ω, (-Δ u x - singularSource α (u x)) * v x) 0 := by
  have hu_cd1 : ∀ x ∈ Ω, ContDiffAt ℝ 1 u x := fun x hx ↦ (hu_cd x hx).of_le (by norm_num)
  have hd := hasDerivAt_singularEnergy_of_contDiffOn hopen hbdd hα hu_cont hu_cd1 hu_grad hupos
    (hv.of_le (by simp)) hvc hvsupp
  have hu_cdo2 : ContDiffOn ℝ 2 u Ω := fun x hx ↦ (hu_cd x hx).contDiffWithinAt
  let Ω' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ω, hopen⟩
  let φ : TestFunction Ω' ℝ ⊤ := ⟨v, hv, hvc, hvsupp⟩
  have hgreen_set : (∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) = ∫ x in Ω, (-Δ u x) * v x := by
    have hwk := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω')
      (hu_cdo2.of_le (by norm_num))).integral_laplacian_smul_eq_neg_integral_inner φ
    have hlap := hu_cdo2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    have hcomm : (∫ x, ⟪∇ u x, ∇ v x⟫_ℝ) = ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ∇ u x⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
    have hneg_eq : -(∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • Δ u x) = ∫ x, (-Δ u x) * v x := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by change -(v _ * Δ u _) = _; ring)
    have hset1 : (∫ x in Ω, ⟪∇ u x, ∇ v x⟫_ℝ) = ∫ x, ⟪∇ u x, ∇ v x⟫_ℝ :=
      TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ (∇ u) hvsupp
    rw [hset1, setIntegral_mul_eq_integral_of_tsupport_subset hvsupp, hcomm, ← hneg_eq]
    linarith
  have hint_lap : IntegrableOn (fun x ↦ (-Δ u x) * v x) Ω :=
    (integrable_mul_of_hasCompactSupport
      ((hu_cdo2.continuousOn_laplacian hopen).neg.mono hvsupp) hv.continuous hvc).integrableOn
  have hint_src : IntegrableOn (fun x ↦ singularSource α (u x) * v x) Ω :=
    (integrable_mul_of_hasCompactSupport
      ((contDiffOn_singularSource α (n := 0)).continuousOn.comp
        (hu_cont.mono (hvsupp.trans subset_closure)) fun x hx ↦ hupos x (hvsupp hx))
      hv.continuous hvc).integrableOn
  rwa [sub_setIntegral_mul_eq_eulerLagrange hgreen_set hint_lap hint_src] at hd

/-- **Interior-regularity Euler--Lagrange characterization of $-\Delta u = u^{-\alpha}$.**
On a bounded open domain $\Omega \subset \mathbb{R}^d$ with $\alpha < 1$, a function
$u \in C(\overline{\Omega}) \cap C^2(\Omega)$ strictly positive in $\Omega$ with finite Dirichlet
energy $\int_\Omega \|\nabla u\|^2\,dx < \infty$ satisfies $-\Delta u = u^{-\alpha}$ pointwise in
$\Omega$ if and only if the Gâteaux derivative of `singularEnergy` at $\varepsilon = 0$ vanishes
along every smooth compactly supported test function $v \in C_c^\infty(\Omega)$. -/
theorem neg_laplacian_eq_singularSource_iff_deriv_singularEnergy_of_contDiffOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hα : α < 1)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hu_grad : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω) (hupos : ∀ x ∈ Ω, 0 < u x) :
    (∀ x ∈ Ω, -Δ u x = singularSource α (u x)) ↔
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ Ω →
        deriv (fun ε : ℝ ↦ singularEnergy Ω α (fun x ↦ u x + ε * v x)) 0 = 0 := by
  constructor
  · intro hpde v hv hvc hvsupp
    rw [(hasDerivAt_singularEnergy_eq_eulerLagrange_of_contDiffOn hopen hbdd hα hu_cont hu_cd
      hu_grad hupos hv hvc hvsupp).deriv]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hpde x hx]
  · intro hvar x₀ hx₀
    have hu_cdo2 : ContDiffOn ℝ 2 u Ω := fun x hx ↦ (hu_cd x hx).contDiffWithinAt
    have hR_cont : ContinuousOn (fun x ↦ -Δ u x - singularSource α (u x)) Ω :=
      (hu_cdo2.continuousOn_laplacian hopen).neg.sub
        ((contDiffOn_singularSource α (n := 0)).continuousOn.comp
          (hu_cont.mono subset_closure) fun x hx ↦ hupos x hx)
    have hR0 := eq_zero_of_forall_smooth_test_setIntegral_eq_zero hopen hR_cont
      (fun v hv hvc hvsupp ↦
        ((hasDerivAt_singularEnergy_eq_eulerLagrange_of_contDiffOn hopen hbdd hα hu_cont hu_cd
          hu_grad hupos hv hvc hvsupp).deriv).symm.trans (hvar v hv hvc hvsupp)) hx₀
    linarith

/-! ### 4. One-dimensional Gâteaux variation and integration by parts on `(0, 1)` -/

/-- Conversion between set integrals on `Ioo 0 1` and interval integrals on `0..1`. -/
private lemma setIntegral_Ioo_zero_one_eq_intervalIntegral (g : ℝ → ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, g x) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **One-dimensional Gâteaux first variation of `singularEnergy1D` on `(0, 1)`.**
For $\alpha < 1$, $u \in C^1(\mathbb{R})$ strictly positive on $[0, 1]$, and any
$v \in C^1(\mathbb{R})$,
$$\left.\frac{d}{d\varepsilon}\mathcal{J}_{1\mathrm{D}}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_0^1 u'(x) v'(x)\,dx - \int_0^1 u(x)^{-\alpha} v(x)\,dx.$$ -/
theorem hasDerivAt_singularEnergy1D {α : ℝ} {u v : ℝ → ℝ}
    (hα : α < 1) (hu : ContDiff ℝ 1 u) (hupos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x)
    (hv : ContDiff ℝ 1 v) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ u x + ε * v x))
      ((∫ x in Set.Ioo (0 : ℝ) 1, deriv u x * deriv v x) -
        ∫ x in Set.Ioo (0 : ℝ) 1, singularSource α (u x) * v x) 0 := by
  have hu' : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hv' : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hdir : HasDerivAt
      (fun ε : ℝ ↦ (1 / 2) * ∫ x in Set.Ioo (0 : ℝ) 1, (deriv (fun y ↦ u y + ε * v y) x) ^ 2)
      (∫ x in Set.Ioo (0 : ℝ) 1, deriv u x * deriv v x) 0 := by
    refine hasDerivAt_half_setIntegral_quadratic
      (((hu'.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self)
      (((hu'.mul hv').continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self)
      (((hv'.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self)
      fun ε ↦ ae_of_all _ fun x ↦ ?_
    have hd : deriv (fun y ↦ u y + ε * v y) x = deriv u x + ε * deriv v x :=
      ((hu.differentiable one_ne_zero x).hasDerivAt.add
        ((hv.differentiable one_ne_zero x).hasDerivAt.const_mul ε)).deriv
    dsimp only [Pi.pow_apply]
    rw [hd]
    ring
  have hpot : HasDerivAt
      (fun ε : ℝ ↦ (1 / (1 - α)) * ∫ x in Set.Ioo (0 : ℝ) 1, (u x + ε * v x) ^ (1 - α))
      (∫ x in Set.Ioo (0 : ℝ) 1, singularSource α (u x) * v x) 0 := by
    have hd := (hasDerivAt_rpow_setIntegral_compact α isOpen_univ isCompact_Icc (subset_univ _)
      (fun _ _ ↦ hu.contDiffAt) hupos hv).const_mul (1 / (1 - α))
    simp_rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] at hd
    rw [integral_const_mul, ← mul_assoc, one_div_mul_cancel (sub_ne_zero.mpr hα.ne'),
      one_mul] at hd
    exact hd
  exact hdir.fun_sub hpot

/-- **One-dimensional Euler--Lagrange integration by parts on `(0, 1)` under homogeneous Dirichlet
variations.**
For $\alpha < 1$, $u \in C^2(\mathbb{R})$ strictly positive on $[0, 1]$, and $v \in C^1(\mathbb{R})$
satisfying the homogeneous boundary conditions $v(0) = 0$ and $v(1) = 0$,
$$\left.\frac{d}{d\varepsilon}\mathcal{J}_{1\mathrm{D}}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_0^1 \bigl(-u''(x) - u(x)^{-\alpha}\bigr)\,v(x)\,dx.$$ -/
theorem hasDerivAt_singularEnergy1D_eq_eulerLagrange {α : ℝ} {u v : ℝ → ℝ}
    (hα : α < 1) (hu : ContDiff ℝ 2 u) (hupos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x)
    (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ u x + ε * v x))
      (∫ x in Set.Ioo (0 : ℝ) 1, (-deriv (deriv u) x - singularSource α (u x)) * v x) 0 := by
  have hu'1 : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hd := hasDerivAt_singularEnergy1D hα (hu.of_le (by norm_num)) hupos hv
  have hibp : (∫ x in Set.Ioo (0 : ℝ) 1, deriv u x * deriv v x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (-deriv (deriv u) x) * v x := by
    rw [setIntegral_Ioo_zero_one_eq_intervalIntegral, setIntegral_Ioo_zero_one_eq_intervalIntegral]
    have hi1 : IntervalIntegrable (fun x ↦ deriv (deriv u) x * v x) volume 0 1 :=
      ((hu'1.continuous_deriv le_rfl).mul hv.continuous).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x ↦ deriv u x * deriv v x) volume 0 1 :=
      (hu'1.continuous.mul (hv.continuous_deriv le_rfl)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hu'1.differentiable one_ne_zero x).hasDerivAt.mul
        (hv.differentiable one_ne_zero x).hasDerivAt)) (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, Pi.mul_apply, Pi.mul_apply, hv0, hv1, mul_zero,
      mul_zero, sub_self] at hftc
    have hneg : (∫ x in (0 : ℝ)..1, (-deriv (deriv u) x) * v x) =
        -∫ x in (0 : ℝ)..1, deriv (deriv u) x * v x := by
      simp [neg_mul]
    linarith
  have hint_lap : IntegrableOn (fun x ↦ (-deriv (deriv u) x) * v x) (Set.Ioo (0 : ℝ) 1) :=
    (((hu'1.continuous_deriv le_rfl).neg.mul hv.continuous).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_src : IntegrableOn (fun x ↦ singularSource α (u x) * v x) (Set.Ioo (0 : ℝ) 1) :=
    ((((contDiffOn_singularSource α (n := 0)).continuousOn.comp hu.continuous.continuousOn
      fun x hx ↦ hupos x hx).mul hv.continuous.continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  rwa [sub_setIntegral_mul_eq_eulerLagrange hibp hint_lap hint_src] at hd

/-- **One-dimensional Euler--Lagrange characterization on `(0, 1)`.**
For $\alpha < 1$ and $u \in C^2(\mathbb{R})$ strictly positive on $[0, 1]$, the differential
equation $-u''(x) = u(x)^{-\alpha}$ holds on $(0, 1)$ if and only if the Gâteaux derivative of
`singularEnergy1D` vanishes along every $v \in C^1(\mathbb{R})$ with $v(0) = v(1) = 0$. -/
theorem neg_deriv_deriv_eq_singularSource_iff_deriv_singularEnergy1D {α : ℝ} {u : ℝ → ℝ}
    (hα : α < 1) (hu : ContDiff ℝ 2 u) (hupos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x = singularSource α (u x)) ↔
      ∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v 1 = 0 →
        deriv (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ u x + ε * v x)) 0 = 0 := by
  constructor
  · intro hpde v hv hv0 hv1
    rw [(hasDerivAt_singularEnergy1D_eq_eulerLagrange hα hu hupos hv hv0 hv1).deriv]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [hpde x hx]
  · intro hvar x₀ hx₀
    have hu'1 : ContDiff ℝ 1 (deriv u) := hu.deriv'
    have hR_cont : ContinuousOn (fun x ↦ -deriv (deriv u) x - singularSource α (u x))
        (Set.Ioo 0 1) := by
      refine (hu'1.continuous_deriv le_rfl).neg.continuousOn.sub ?_
      exact (contDiffOn_singularSource α (n := 0)).continuousOn.comp hu.continuous.continuousOn
        fun x hx ↦ hupos x (Set.Ioo_subset_Icc_self hx)
    have hR0 := eq_zero_of_forall_smooth_test_setIntegral_eq_zero isOpen_Ioo hR_cont
      (fun v hv _ hvsupp ↦ by
        have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
        have hv0_eq : v 0 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h0 ↦ (hvsupp h0).1.ne rfl
        have hv1_eq : v 1 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h1 ↦ (hvsupp h1).2.ne rfl
        have hd := (hasDerivAt_singularEnergy1D_eq_eulerLagrange hα hu hupos hv1 hv0_eq
          hv1_eq).deriv
        exact hd.symm.trans (hvar v hv1 hv0_eq hv1_eq)) hx₀
    linarith

/-- **Interior-regularity one-dimensional Gâteaux first variation of `singularEnergy1D` on
`(0, 1)`.**
For $\alpha < 1$, if $u \in C([0, 1]) \cap C^1((0, 1))$ is strictly positive on $(0, 1)$ with
finite Dirichlet energy $\int_0^1 (u'(x))^2\,dx < \infty$, and $v \in C^1(\mathbb{R})$ has compact
support $\mathrm{tsupport}(v) \subseteq (0, 1)$, then
$$\left.\frac{d}{d\varepsilon}\mathcal{J}_{1\mathrm{D}}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_0^1 u'(x) v'(x)\,dx - \int_0^1 u(x)^{-\alpha} v(x)\,dx.$$ -/
theorem hasDerivAt_singularEnergy1D_of_contDiffOn {α : ℝ} {u v : ℝ → ℝ}
    (hα : α < 1) (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu_cd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 1 u x)
    (hu_deriv : IntegrableOn (fun x ↦ (deriv u x) ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hupos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < u x)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hvsupp : tsupport v ⊆ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ u x + ε * v x))
      ((∫ x in Set.Ioo (0 : ℝ) 1, deriv u x * deriv v x) -
        ∫ x in Set.Ioo (0 : ℝ) 1, singularSource α (u x) * v x) 0 := by
  set I : Set ℝ := Set.Ioo (0 : ℝ) 1
  have hu_cdo : ContDiffOn ℝ 1 u I := fun x hx ↦ (hu_cd x hx).contDiffWithinAt
  have hu'_cont : ContinuousOn (deriv u) I := hu_cdo.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hv' : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hint_uv : IntegrableOn (fun x ↦ deriv u x * deriv v x) I :=
    (integrable_mul_of_hasCompactSupport
      (hu'_cont.mono (tsupport_deriv_subset.trans hvsupp)) hv' hvc.deriv).integrableOn
  have hdir : HasDerivAt
      (fun ε : ℝ ↦ (1 / 2) * ∫ x in I, (deriv (fun y ↦ u y + ε * v y) x) ^ 2)
      (∫ x in I, deriv u x * deriv v x) 0 := by
    refine hasDerivAt_half_setIntegral_quadratic hu_deriv hint_uv
      (((hv'.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self)
      fun ε ↦ (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hd : deriv (fun y ↦ u y + ε * v y) x = deriv u x + ε * deriv v x :=
      (((hu_cd x hx).differentiableAt one_ne_zero).hasDerivAt.add
        ((hv.differentiable one_ne_zero x).hasDerivAt.const_mul ε)).deriv
    dsimp only [Pi.pow_apply]
    rw [hd]
    ring
  have hu_cont_cl : ContinuousOn u (closure I) := by rwa [closure_Ioo zero_ne_one]
  exact hdir.fun_sub
    (hasDerivAt_potential_term (Metric.isBounded_Ioo 0 1) isOpen_Ioo hα hu_cont_cl hu_cd
      (fun x hx ↦ hupos x (hvsupp hx)) hv hvc hvsupp hvsupp)

/-- **Interior-regularity one-dimensional Euler--Lagrange integration by parts on `(0, 1)`.**
For $\alpha < 1$, if $u \in C([0, 1]) \cap C^2((0, 1))$ is strictly positive on $(0, 1)$ with
finite Dirichlet energy $\int_0^1 (u'(x))^2\,dx < \infty$, and $v \in C^1(\mathbb{R})$ has compact
support $\mathrm{tsupport}(v) \subseteq (0, 1)$, then
$$\left.\frac{d}{d\varepsilon}\mathcal{J}_{1\mathrm{D}}(u + \varepsilon v)\right|_{\varepsilon = 0}
  = \int_0^1 \bigl(-u''(x) - u(x)^{-\alpha}\bigr)\,v(x)\,dx.$$ -/
theorem hasDerivAt_singularEnergy1D_eq_eulerLagrange_of_contDiffOn {α : ℝ} {u v : ℝ → ℝ}
    (hα : α < 1) (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu_cd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hu_deriv : IntegrableOn (fun x ↦ (deriv u x) ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hupos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < u x)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v)
    (hvsupp : tsupport v ⊆ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ u x + ε * v x))
      (∫ x in Set.Ioo (0 : ℝ) 1, (-deriv (deriv u) x - singularSource α (u x)) * v x) 0 := by
  set I : Set ℝ := Set.Ioo (0 : ℝ) 1
  have hd := hasDerivAt_singularEnergy1D_of_contDiffOn hα hu_cont
    (fun x hx ↦ (hu_cd x hx).of_le (by norm_num)) hu_deriv hupos hv hvc hvsupp
  have hu_cdo2 : ContDiffOn ℝ 2 u I := fun x hx ↦ (hu_cd x hx).contDiffWithinAt
  have hu'_cdo1 : ContDiffOn ℝ 1 (deriv u) I := hu_cdo2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hu''_cont : ContinuousOn (deriv (deriv u)) I :=
    hu'_cdo1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hv' : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hibp : (∫ x in I, deriv u x * deriv v x) = ∫ x in I, (-deriv (deriv u) x) * v x := by
    have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := deriv u) (u' := deriv (deriv u)) (v := v) (v' := deriv v)
      (fun x hx ↦ ((hu'_cdo1.differentiableOn one_ne_zero x (hvsupp hx)).differentiableAt
        (isOpen_Ioo.mem_nhds (hvsupp hx))).hasDerivAt)
      (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt)
      (integrable_mul_of_hasCompactSupport
        (hu'_cdo1.continuousOn.mono (tsupport_deriv_subset.trans hvsupp)) hv' hvc.deriv)
      (integrable_mul_of_hasCompactSupport (hu''_cont.mono hvsupp) hv.continuous hvc)
      (integrable_mul_of_hasCompactSupport (hu'_cdo1.continuousOn.mono hvsupp) hv.continuous hvc)
    rw [setIntegral_mul_eq_integral_of_tsupport_subset (tsupport_deriv_subset.trans hvsupp),
      setIntegral_mul_eq_integral_of_tsupport_subset hvsupp, hparts, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hint_lap : IntegrableOn (fun x ↦ (-deriv (deriv u) x) * v x) I :=
    (integrable_mul_of_hasCompactSupport (hu''_cont.neg.mono hvsupp) hv.continuous hvc).integrableOn
  have hint_src : IntegrableOn (fun x ↦ singularSource α (u x) * v x) I :=
    (integrable_mul_of_hasCompactSupport
      ((contDiffOn_singularSource α (n := 0)).continuousOn.comp
        (hu_cont.mono (hvsupp.trans Set.Ioo_subset_Icc_self)) fun x hx ↦ hupos x (hvsupp hx))
      hv.continuous hvc).integrableOn
  rwa [sub_setIntegral_mul_eq_eulerLagrange hibp hint_lap hint_src] at hd

/-- **Interior-regularity one-dimensional Euler--Lagrange characterization on `(0, 1)`.**
For $\alpha < 1$, a function $u \in C([0, 1]) \cap C^2((0, 1))$ strictly positive on $(0, 1)$ with
finite Dirichlet energy $\int_0^1 (u'(x))^2\,dx < \infty$ satisfies $-u''(x) = u(x)^{-\alpha}$
pointwise on $(0, 1)$ if and only if the Gâteaux derivative of `singularEnergy1D` at
$\varepsilon = 0$ vanishes along every smooth compactly supported test function
$v \in C_c^\infty((0, 1))$. -/
theorem neg_deriv_deriv_eq_singularSource_iff_deriv_singularEnergy1D_of_contDiffOn
    {α : ℝ} {u : ℝ → ℝ}
    (hα : α < 1) (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu_cd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hu_deriv : IntegrableOn (fun x ↦ (deriv u x) ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hupos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < u x) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x = singularSource α (u x)) ↔
      ∀ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v →
        tsupport v ⊆ Set.Ioo (0 : ℝ) 1 →
        deriv (fun ε : ℝ ↦ singularEnergy1D α (fun x ↦ u x + ε * v x)) 0 = 0 := by
  constructor
  · intro hpde v hv hvc hvsupp
    rw [(hasDerivAt_singularEnergy1D_eq_eulerLagrange_of_contDiffOn hα hu_cont hu_cd hu_deriv
      hupos (hv.of_le (by simp)) hvc hvsupp).deriv]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hpde x hx]
  · intro hvar x₀ hx₀
    have hu_cdo2 : ContDiffOn ℝ 2 u (Set.Ioo (0 : ℝ) 1) :=
      fun x hx ↦ (hu_cd x hx).contDiffWithinAt
    have hu''_cont : ContinuousOn (deriv (deriv u)) (Set.Ioo (0 : ℝ) 1) :=
      (hu_cdo2.deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen
        isOpen_Ioo le_rfl
    have hR_cont : ContinuousOn (fun x ↦ -deriv (deriv u) x - singularSource α (u x))
        (Set.Ioo (0 : ℝ) 1) :=
      hu''_cont.neg.sub
        ((contDiffOn_singularSource α (n := 0)).continuousOn.comp
          (hu_cont.mono Set.Ioo_subset_Icc_self) fun x hx ↦ hupos x hx)
    have hR0 := eq_zero_of_forall_smooth_test_setIntegral_eq_zero isOpen_Ioo hR_cont
      (fun v hv hvc hvsupp ↦
        ((hasDerivAt_singularEnergy1D_eq_eulerLagrange_of_contDiffOn hα hu_cont hu_cd hu_deriv
          hupos (hv.of_le (by simp)) hvc hvsupp).deriv).symm.trans (hvar v hv hvc hvsupp)) hx₀
    linarith

/-! ### 5. Two-dimensional unit-disk (`d = 2`, `B(0, 1)`, `α = 1 / 2`) sanity witnesses -/

/-- Explicit two-dimensional manufactured witness on the open unit disk
$B(0, 1) \subset \mathbb{R}^2$ at $\alpha = 1/2$: the smooth radial profile
$u(x) = 1 - \|x\|^2$ is strictly positive in $B(0, 1)$, vanishes on $\partial B(0, 1)$, and solves
`IsClassicalForcedSingularSol` with forcing $f(x) = 4 - (1 - \|x\|^2)^{-1/2}$ and homogeneous
Dirichlet data $g = 0$. -/
theorem isClassicalForcedSingularSol_one_sub_norm_sq_unitBall_two :
    IsClassicalForcedSingularSol
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2)
      (fun x ↦ 4 - singularSource (1 / 2) (1 - ‖x‖ ^ 2)) 0
      (fun x ↦ 1 - ‖x‖ ^ 2) := by
  have hu_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  refine ⟨hu_cd.continuous.continuousOn, fun x _ ↦ hu_cd.contDiffAt, ?_, ?_, ?_⟩
  · intro x hx
    have hnorm : ‖x‖ < 1 := by simpa using hx
    have hsq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr hnorm
    linarith
  · intro x hx
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at hx
    have hnorm : ‖x‖ = 1 := by simpa using hx
    simp [hnorm]
  · intro x _
    have hsub : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2) =
        (fun _ ↦ (1 : ℝ)) - fun y ↦ ‖y‖ ^ 2 := rfl
    rw [hsub, contDiffAt_const.laplacian_sub (contDiff_norm_sq ℝ).contDiffAt,
      InnerProductSpace.laplacian_const, Pi.zero_apply, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]
    norm_num

/-- Joint non-vacuity and non-degeneracy witness on the two-dimensional unit disk
$B(0, 1) \subset \mathbb{R}^2$ at $\alpha = 1/2$: there exist a forcing $f$, a classical smooth
solution $u$ of the forced homogeneous singular Dirichlet problem on $B(0, 1)$, and a smooth
compactly supported test variation $v$ ($\mathrm{tsupport}(v) \subseteq B(0, 1)$) along which the
Gâteaux first variation of `singularEnergy` at $\varepsilon = 0$ exists and is strictly positive. -/
theorem exists_forcedSol_and_strict_energy_variation_unitBall_two :
    ∃ f u v : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsClassicalForcedSingularSol (Metric.ball 0 1) (1 / 2) f 0 u ∧
      ContDiff ℝ 2 u ∧
      ContDiff ℝ (⊤ : ℕ∞) v ∧
      HasCompactSupport v ∧
      tsupport v ⊆ Metric.ball 0 1 ∧
      HasDerivAt
        (fun ε : ℝ ↦ singularEnergy (Metric.ball 0 1) (1 / 2) (fun x ↦ u x + ε * v x))
        (∫ x in Metric.ball 0 1, (-Δ u x - singularSource (1 / 2) (u x)) * v x) 0 ∧
      0 < deriv
        (fun ε : ℝ ↦ singularEnergy (Metric.ball 0 1) (1 / 2) (fun x ↦ u x + ε * v x)) 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 4 - singularSource (1 / 2) (u x)
  have hsol : IsClassicalForcedSingularSol Ω (1 / 2) f 0 u :=
    isClassicalForcedSingularSol_one_sub_norm_sq_unitBall_two
  have hu_cd : ContDiff ℝ 2 u := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hball_nhds : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∈ 𝓝 0 :=
    Metric.ball_mem_nhds 0 (by norm_num)
  obtain ⟨v, hv_sub, hvc, hvd, hv01, hv0_eq⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hball_nhds
  have hvsupp : tsupport v ⊆ Ω :=
    hv_sub.trans (Metric.ball_subset_ball (by norm_num))
  have hd : HasDerivAt
      (fun ε : ℝ ↦ singularEnergy Ω (1 / 2) (fun x ↦ u x + ε * v x))
      (∫ x in Ω, (-Δ u x - singularSource (1 / 2) (u x)) * v x) 0 :=
    hasDerivAt_singularEnergy_eq_eulerLagrange Metric.isBounded_ball (by norm_num) hu_cd
      hsol.2.2.1 (hvd.of_le (by simp)) hvc hvsupp
  refine ⟨f, u, v, hsol, hu_cd, hvd, hvc, hvsupp, hd, ?_⟩
  rw [hd.deriv]
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦ (hv01 (mem_range_self x)).1
  have hvi : Integrable v := hvd.continuous.integrable_of_hasCompactSupport hvc
  have hv_pos : 0 < ∫ x, v x :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      hvd.continuous hvi hv_nonneg (by rw [hv0_eq]; exact one_ne_zero)
  rw [setIntegral_mul_eq_integral_of_tsupport_subset hvsupp]
  have hfg_int : Integrable (fun x ↦ (-Δ u x - singularSource (1 / 2) (u x)) * v x) :=
    integrable_mul_of_hasCompactSupport
      (hu_cd.continuous_laplacian.neg.continuousOn.sub
        ((contDiffOn_singularSource (1 / 2) (n := 0)).continuousOn.comp
          hu_cd.continuous.continuousOn fun x hx ↦ hsol.2.2.1 x (hvsupp hx)))
      hvd.continuous hvc
  have hle : (∫ x, v x) ≤ ∫ x, (-Δ u x - singularSource (1 / 2) (u x)) * v x := by
    refine integral_mono hvi hfg_int fun x ↦ ?_
    by_cases hxk : x ∈ tsupport v
    · have hnorm : ‖x‖ < 1 / 2 := by simpa using hv_sub hxk
      have hux_ge : (1 / 4 : ℝ) ≤ u x := by
        dsimp [u]
        nlinarith [norm_nonneg x]
      have hsrc_le : singularSource (1 / 2) (u x) ≤ 2 := by
        have h1 := singularSource_le_of_ge (α := 1 / 2) (by norm_num) (by norm_num) hux_ge
        have h2 : singularSource (1 / 2) (1 / 4) = 2 := by
          rw [singularSource, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hpde_x : -Δ u x = singularSource (1 / 2) (u x) + f x := hsol.2.2.2.2 x (hvsupp hxk)
      have hcoef : 1 ≤ -Δ u x - singularSource (1 / 2) (u x) := by dsimp [f] at hpde_x; linarith
      exact le_mul_of_one_le_left (hv_nonneg x) hcoef
    · simp [image_eq_zero_of_notMem_tsupport hxk]
  exact lt_of_lt_of_le hv_pos hle

end Papers.arxiv_2609_19335

end

end
