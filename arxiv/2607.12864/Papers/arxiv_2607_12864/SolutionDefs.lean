module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Papers.arxiv_2607_12864.Defs
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Heat Semigroup, Solution Predicates, and Model Constants

Gaussian heat kernel and speed-$m$ Brownian semigroup $P_t$ on $\mathbb{R}$ and `ℓ¹(ℕ, ℝ)`,
weighted slab measure $\hat{\lambda}$, $\mathscr{C}^{1,2}$ regularity, distributional weak and mild
solution predicates (including the coordinatewise weak-solution equivalence), tracer mild solution
predicate, canonical speed-$m$ Wiener law $\mathbb{P}_x$, and equilibrium mutational profile /
spreading-speed constants (`arXiv:2607.12864`).

## Main declarations

* `gaussianKernel`, `gaussianKernel_eq_heatKernel`, `heatSemigroupReal`, `heatSemigroup`:
  speed-$m$ Gaussian heat kernel, bridge to `TauCeti.heatKernel`, and heat semigroup operators.
* `weightedSlabMeasure`: weighted space-time measure $\hat{\lambda}(dt\,dx) =
  \frac{\mathbf{1}_{t \in [0,T]}}{1 + |x|^2}\,\lambda(dt\,dx)$.
* `IsContDiffTimeOneSpaceTwo`, `IsParabolicTestFunction`, `IsWeakSolution`,
  `isWeakSolution_distributional_iff_coord`, `IsMildSolution`, `IsLocalMildSolution`,
  `IsTracerMildSolution`: parabolic regularity and weak/mild/tracer solution notions.
* `scaleShiftPath`, `brownianMeasure`, `brownianCoord`: canonical Wiener law $\mathbb{P}_x$ on
  `C(ℝ≥0, ℝ)` of Brownian motion run at speed $m$ started at $x$.
* `alphaSeq`, `birthMin`, `birthMax`, `criticalSpeed`, `netGrowthRate`, `netGrowthMin`,
  `netGrowthMax`, `netGrowthEquilibrium`, `netGrowthMinSub`: equilibrium profile $(\alpha_k)$,
  birth bounds $\mathfrak{Q}_{\min}, \mathfrak{Q}_{\max}$, spreading speed $c^*$, and Fisher–KPP
  auxiliaries $H_{\min}, H_{\max}, U_{\mathrm{eq}}, H_{\min,\delta}$.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_definition_alpha_k}`: `alphaSeq`.
  * `\label{Paper02_definition_max_min_birth_polynomial}`: `birthMin`, `birthMax`.
  * `\label{Paper02_weak_solution_distributional_sense}`,
    `\label{Paper02_coordinate_wise_integral}`, `\label{Paper02_coordinate_wise_weak_sol}`:
    `IsParabolicTestFunction`, `IsWeakSolution`, `isWeakSolution_distributional_iff_coord`.
  * `\label{Paper02_Gaussian_kernel}`, `\label{Paper02_semigroup_BM_action_ell_1_functions}`:
    `gaussianKernel`, `heatSemigroupReal`, `heatSemigroup`.
  * `\label{Paper02_definition_mild_solution}`, `\label{Paper02_remark_general_mild_sol}`:
    `IsMildSolution`, `IsLocalMildSolution`.
  * `\label{Paper02_measure_time_space_box_i}`, `\label{Paper02_functional_space_L1_l1}`:
    `weightedSlabMeasure`.
  * Definition 7.11 (tracer mild solution): `IsTracerMildSolution`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Gaussian Kernel, Heat Semigroup, and Weighted Slab Measure -/

/-- Speed-$m$ Gaussian heat kernel $p(t, x) = \frac{1}{\sqrt{2\pi m t}} e^{-x^2 / (2 m t)}$
(`\label{Paper02_Gaussian_kernel}`). -/
def gaussianKernel (m t x : ℝ) : ℝ :=
  (1 / √(2 * π * m * t)) * exp (-(x ^ 2) / (2 * m * t))

lemma gaussianKernel_def (m t x : ℝ) :
    gaussianKernel m t x = (1 / √(2 * π * m * t)) * exp (-(x ^ 2) / (2 * m * t)) := rfl

/-- Bridge from `gaussianKernel m t x` to `TauCeti.heatKernel (m * t / 2) x` on `ℝ`. -/
theorem gaussianKernel_eq_heatKernel {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    gaussianKernel m t x = TauCeti.heatKernel (m * t / 2) x := by
  rw [gaussianKernel_def, TauCeti.heatKernel_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hpos : 0 < 2 * π * m * t := by positivity
  rw [hfin, show (4 * π * (m * t / 2) : ℝ) = 2 * π * m * t by ring,
    show (-‖x‖ ^ 2 / (4 * (m * t / 2)) : ℝ) = -(x ^ 2) / (2 * m * t) by
      rw [Real.norm_eq_abs, sq_abs]; ring,
    show (-(1 : ℝ) / 2 : ℝ) = -((1 : ℝ) / 2) by ring,
    Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]

theorem gaussianKernel_pos {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    0 < gaussianKernel m t x := by
  rw [gaussianKernel_def]
  positivity

theorem gaussianKernel_nonneg (m t x : ℝ) :
    0 ≤ gaussianKernel m t x := by
  rw [gaussianKernel_def]
  positivity

/-- Action of the speed-$m$ Brownian semigroup $P_t$ on scalar functions
(`\label{Paper02_semigroup_BM_action_ell_1_functions}`). -/
def heatSemigroupReal (m t : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < t then ∫ y : ℝ, gaussianKernel m t (x - y) * g y else g x

lemma heatSemigroupReal_def (m t : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    heatSemigroupReal m t g x =
      if 0 < t then ∫ y : ℝ, gaussianKernel m t (x - y) * g y else g x := rfl

theorem heatSemigroupReal_of_pos {m t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) (x : ℝ) :
    heatSemigroupReal m t g x = ∫ y : ℝ, gaussianKernel m t (x - y) * g y :=
  ite_eq_left_iff.mpr (absurd ht)

theorem heatSemigroupReal_of_nonpos {m t : ℝ} (ht : t ≤ 0) (g : ℝ → ℝ) (x : ℝ) :
    heatSemigroupReal m t g x = g x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt

/-- Action of the speed-$m$ Brownian semigroup $P_t$ on `ℓ¹(ℕ, ℝ)`-valued functions
(`\label{Paper02_semigroup_BM_action_ell_1_functions}`). -/
def heatSemigroup (m t : ℝ) (v : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) : ℓ¹(ℕ, ℝ) :=
  if 0 < t then ∫ y : ℝ, gaussianKernel m t (x - y) • v y else v x

lemma heatSemigroup_def (m t : ℝ) (v : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) :
    heatSemigroup m t v x =
      if 0 < t then ∫ y : ℝ, gaussianKernel m t (x - y) • v y else v x := rfl

theorem heatSemigroup_of_pos {m t : ℝ} (ht : 0 < t) (v : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) :
    heatSemigroup m t v x = ∫ y : ℝ, gaussianKernel m t (x - y) • v y :=
  ite_eq_left_iff.mpr (absurd ht)

theorem heatSemigroup_of_nonpos {m t : ℝ} (ht : t ≤ 0) (v : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) :
    heatSemigroup m t v x = v x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt

@[simp]
lemma heatSemigroupReal_zero (m : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    heatSemigroupReal m 0 g x = g x := by
  simp [heatSemigroupReal]

@[simp]
lemma heatSemigroup_zero (m : ℝ) (v : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) :
    heatSemigroup m 0 v x = v x := by
  simp [heatSemigroup]

theorem heatSemigroup_apply_of_integrable {m t : ℝ} {v : ℝ → ℓ¹(ℕ, ℝ)} {x : ℝ}
    (hint : 0 < t → Integrable (fun y : ℝ ↦ gaussianKernel m t (x - y) • v y) volume) (k : ℕ) :
    heatSemigroup m t v x k = heatSemigroupReal m t (fun y ↦ v y k) x := by
  dsimp [heatSemigroup, heatSemigroupReal]
  split_ifs with ht
  · rw [integral_lp_one_apply (hint ht) k]
    rfl
  · rfl

/-- Weighted space-time measure $\hat{\lambda}(dt\,dx) = \frac{\mathbf{1}_{t \in [0,T]}}{1 + |x|^2}
\lambda(dt\,dx)$ (`\label{Paper02_measure_time_space_box_i}`). -/
def weightedSlabMeasure (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)).withDensity
    (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 / (1 + |p.2| ^ 2)))

lemma weightedSlabMeasure_def (T : ℝ) :
    weightedSlabMeasure T =
      (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)).withDensity
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 / (1 + |p.2| ^ 2))) := rfl

/-! ### 2. Parabolic Regularity and Weak / Mild / Tracer Solution Predicates -/

/-- Classical parabolic regularity $u \in \mathscr{C}^{1,2}((0, \infty) \times \mathbb{R};
\mathbb{R})$: continuous on $(0, \infty) \times \mathbb{R}$, continuously differentiable in time,
and twice continuously differentiable in space. -/
structure IsContDiffTimeOneSpaceTwo (u : ℝ → ℝ → ℝ) : Prop where
  /-- Joint continuity on $(0, \infty) \times \mathbb{R}$. -/
  continuousOn : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Differentiability in time at every $(t, x) \in (0, \infty) \times \mathbb{R}$. -/
  differentiableAt_time : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t
  /-- Joint continuity of $\partial_t u$ on $(0, \infty) \times \mathbb{R}$. -/
  continuousOn_deriv_time :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Spatial $C^2$ regularity at every $t > 0$. -/
  contDiff_space : ∀ t > 0, ContDiff ℝ 2 (u t)
  /-- Joint continuity of $\partial_x u$ on $(0, \infty) \times \mathbb{R}$. -/
  continuousOn_deriv_space :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Joint continuity of $\partial_{xx} u$ on $(0, \infty) \times \mathbb{R}$. -/
  continuousOn_deriv2_space :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Ioi (0 : ℝ) ×ˢ univ)

/-- Compactly supported smooth test function $\varphi \in \mathscr{C}^{1,2}_c([0, \infty) \times
\mathbb{R}; \mathbb{R})$ for distributional weak solutions
(`\label{Paper02_weak_solution_distributional_sense}`). -/
structure IsParabolicTestFunction (φ : ℝ → ℝ → ℝ) : Prop where
  /-- Joint continuity on $[0, \infty) \times \mathbb{R}$. -/
  continuousOn : ContinuousOn (Function.uncurry φ) (Ici (0 : ℝ) ×ˢ univ)
  /-- Compact support in $[0, \infty) \times \mathbb{R}$. -/
  hasCompactSupport : HasCompactSupport (fun p : Ici (0 : ℝ) × ℝ ↦ φ p.1.1 p.2)
  /-- Continuous differentiability in time on $[0, \infty) \times \mathbb{R}$. -/
  hasDerivWithinAt_time : ∀ t ≥ 0, ∀ x : ℝ,
    HasDerivWithinAt (fun s ↦ φ s x) (derivWithin (fun s ↦ φ s x) (Ici 0) t) (Ici 0) t
  /-- Joint continuity of $\partial_t \varphi$ on $[0, \infty) \times \mathbb{R}$. -/
  continuousOn_deriv_time :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ φ s p.2) (Ici 0) p.1) (Ici (0 : ℝ) ×ˢ univ)
  /-- Spatial $C^2$ regularity for every $t \ge 0$. -/
  contDiff_space : ∀ t ≥ 0, ContDiff ℝ 2 (φ t)
  /-- Joint continuity of $\partial_x \varphi$ on $[0, \infty) \times \mathbb{R}$. -/
  continuousOn_deriv_space :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) (Ici (0 : ℝ) ×ˢ univ)
  /-- Joint continuity of $\Delta \varphi = \partial_{xx} \varphi$ on $[0, \infty) \times
  \mathbb{R}$. -/
  continuousOn_deriv2_space :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) (Ici (0 : ℝ) ×ˢ univ)

/-- **Definition 5.1** (`\label{Paper02_weak_solution_distributional_sense}`): distributional weak
solution $u \in L_{1,\mathrm{loc}}([0, \infty) \times \mathbb{R}; \ell_1)$ to the PDE system. -/
structure IsWeakSolution (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (u : ℝ → ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Bochner measurability on $[0, \infty) \times \mathbb{R}$. -/
  stronglyMeasurable : StronglyMeasurable (Function.uncurry u)
  /-- Local integrability $u \in L_{1,\mathrm{loc}}([0, \infty) \times \mathbb{R}; \ell_1)$. -/
  locallyIntegrable :
    ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ici (0 : ℝ) ×ˢ univ →
      IntegrableOn (Function.uncurry u) K volume
  /-- Condition (i): $u(0, x) = f(x)$ for $\lambda$-a.e. $x \in \mathbb{R}$. -/
  init_ae : ∀ᵐ x ∂volume, u 0 x = f x
  /-- Condition (ii): $u(T, \cdot) \in L_{1,\mathrm{loc}}(\mathbb{R}; \ell_1)$ for all $T \ge 0$. -/
  slice_locallyIntegrable :
    ∀ T ≥ 0, ∀ K : Set ℝ, IsCompact K → IntegrableOn (u T) K volume
  /-- Condition (iii): $F(u) \in L_{1,\mathrm{loc}}([0, \infty) \times \mathbb{R}; \ell_1)$. -/
  reaction_locallyIntegrable :
    ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ici (0 : ℝ) ×ˢ univ →
      IntegrableOn (fun p : ℝ × ℝ ↦ reactionTerm s qPos qNeg μ (u p.1 p.2)) K volume
  /-- Condition (iv): Bochner distributional identity (`\label{Paper02_coordinate_wise_integral}`)
  for every $\varphi \in \mathscr{C}^{1,2}_c([0, \infty) \times \mathbb{R}; \mathbb{R})$ and
  $T > 0$. -/
  distributional_eq :
    ∀ φ : ℝ → ℝ → ℝ, IsParabolicTestFunction φ → ∀ T > 0,
      (∫ x : ℝ, φ T x • u T x) =
        (∫ x : ℝ, φ 0 x • u 0 x) +
          (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
            derivWithin (fun τ ↦ φ τ x) (Ici 0) t • u t x) +
          (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
            ((m / 2) * deriv (deriv (φ t)) x) • u t x) +
          (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
            φ t x • reactionTerm s qPos qNeg μ (u t x))

/-- Coordinatewise equivalence between Bochner distributional identity (5.1) and scalar
distributional identity (5.2) (`\label{Paper02_coordinate_wise_weak_sol}`). -/
theorem isWeakSolution_distributional_iff_coord {m : ℝ} {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} {φ : ℝ → ℝ → ℝ} {T : ℝ}
    (hiT : Integrable (fun x : ℝ ↦ φ T x • u T x) volume)
    (hi0 : Integrable (fun x : ℝ ↦ φ 0 x • u 0 x) volume)
    (hit : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ,
      derivWithin (fun τ ↦ φ τ x) (Ici 0) t • u t x) (Icc 0 T) volume)
    (hitx : ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 T)),
      Integrable (fun x : ℝ ↦ derivWithin (fun τ ↦ φ τ x) (Ici 0) t • u t x) volume)
    (hixx : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ,
      ((m / 2) * deriv (deriv (φ t)) x) • u t x) (Icc 0 T) volume)
    (hixxx : ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 T)),
      Integrable (fun x : ℝ ↦ ((m / 2) * deriv (deriv (φ t)) x) • u t x) volume)
    (hiF : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ,
      φ t x • reactionTerm s qPos qNeg μ (u t x)) (Icc 0 T) volume)
    (hiFx : ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 T)),
      Integrable (fun x : ℝ ↦ φ t x • reactionTerm s qPos qNeg μ (u t x)) volume) :
    ((∫ x : ℝ, φ T x • u T x) =
        (∫ x : ℝ, φ 0 x • u 0 x) +
          (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
            derivWithin (fun τ ↦ φ τ x) (Ici 0) t • u t x) +
          (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
            ((m / 2) * deriv (deriv (φ t)) x) • u t x) +
          (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
            φ t x • reactionTerm s qPos qNeg μ (u t x))) ↔
      ∀ k : ℕ,
        (∫ x : ℝ, φ T x * u T x k) =
          (∫ x : ℝ, φ 0 x * u 0 x k) +
            (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
              derivWithin (fun τ ↦ φ τ x) (Ici 0) t * u t x k) +
            (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
              ((m / 2) * deriv (deriv (φ t)) x) * u t x k) +
            (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
              φ t x * reactionTerm s qPos qNeg μ (u t x) k) := by
  rw [lp.ext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  have h1 : (∫ x : ℝ, φ T x • u T x) k = ∫ x : ℝ, φ T x * u T x k :=
    integral_lp_one_apply hiT k
  have h2 : (∫ x : ℝ, φ 0 x • u 0 x) k = ∫ x : ℝ, φ 0 x * u 0 x k :=
    integral_lp_one_apply hi0 k
  have h3 : (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
      derivWithin (fun τ ↦ φ τ x) (Ici 0) t • u t x) k =
      ∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
        derivWithin (fun τ ↦ φ τ x) (Ici 0) t * u t x k := by
    rw [integral_lp_one_apply hit k]
    exact integral_congr_ae (hitx.mono fun t ht ↦ integral_lp_one_apply ht k)
  have h4 : (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
      ((m / 2) * deriv (deriv (φ t)) x) • u t x) k =
      ∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
        ((m / 2) * deriv (deriv (φ t)) x) * u t x k := by
    rw [integral_lp_one_apply hixx k]
    exact integral_congr_ae (hixxx.mono fun t ht ↦ integral_lp_one_apply ht k)
  have h5 : (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
      φ t x • reactionTerm s qPos qNeg μ (u t x)) k =
      ∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
        φ t x * reactionTerm s qPos qNeg μ (u t x) k := by
    rw [integral_lp_one_apply hiF k]
    exact integral_congr_ae (hiFx.mono fun t ht ↦ integral_lp_one_apply ht k)
  simp only [lp.coeFn_add, Pi.add_apply, h1, h2, h3, h4, h5]

/-- **Definition 5.2** (`\label{Paper02_definition_mild_solution}`): global mild solution
$u : [0, \infty) \times \mathbb{R} \to \ell_1$ to the PDE system. -/
structure IsMildSolution (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (u : ℝ → ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Bochner measurability of $u$. -/
  stronglyMeasurable : StronglyMeasurable (Function.uncurry u)
  /-- Condition (i): for $\lambda$-a.e. $(T, x) \in [0, \infty) \times \mathbb{R}$,
  $(P_{T-t} \|F(u(t,\cdot))\|_{\ell_1})(x) < \infty$ for $\lambda$-a.e. $t \in [0, T]$. -/
  kernel_integrable_ae :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)),
      ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 p.1)),
        Integrable (fun y : ℝ ↦
          gaussianKernel m (p.1 - t) (p.2 - y) * ‖reactionTerm s qPos qNeg μ (u t y)‖) volume
  /-- Condition (ii): Duhamel variation-of-constants formula holds for $\lambda$-a.e.
  $(T, x) \in [0, \infty) \times \mathbb{R}$. -/
  duhamel_ae :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)),
      IntegrableOn (fun t : ℝ ↦
        heatSemigroup m (p.1 - t) (fun y ↦ reactionTerm s qPos qNeg μ (u t y)) p.2)
        (Icc 0 p.1) volume ∧
      u p.1 p.2 = heatSemigroup m p.1 f p.2 +
        ∫ t in Icc (0 : ℝ) p.1,
          heatSemigroup m (p.1 - t) (fun y ↦ reactionTerm s qPos qNeg μ (u t y)) p.2

/-- **Remark 5.3(b)** (`\label{Paper02_remark_general_mild_sol}`): local mild solution up to
horizon $T' > 0$. -/
structure IsLocalMildSolution (T' m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (u : ℝ → ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Bochner measurability of $u$ on $[0, T'] \times \mathbb{R}$. -/
  stronglyMeasurable : StronglyMeasurable (Function.uncurry u)
  /-- Condition (i) on $[0, T'] \times \mathbb{R}$. -/
  kernel_integrable_ae :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T' ×ˢ univ)),
      ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 p.1)),
        Integrable (fun y : ℝ ↦
          gaussianKernel m (p.1 - t) (p.2 - y) * ‖reactionTerm s qPos qNeg μ (u t y)‖) volume
  /-- Condition (ii) on $[0, T'] \times \mathbb{R}$. -/
  duhamel_ae :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T' ×ˢ univ)),
      IntegrableOn (fun t : ℝ ↦
        heatSemigroup m (p.1 - t) (fun y ↦ reactionTerm s qPos qNeg μ (u t y)) p.2)
        (Icc 0 p.1) volume ∧
      u p.1 p.2 = heatSemigroup m p.1 f p.2 +
        ∫ t in Icc (0 : ℝ) p.1,
          heatSemigroup m (p.1 - t) (fun y ↦ reactionTerm s qPos qNeg μ (u t y)) p.2

/-- Every global mild solution restricts to a local mild solution on $[0, T'] \times \mathbb{R}$. -/
theorem IsMildSolution.toLocal {m : ℝ} {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    {f : ℝ → ℓ¹(ℕ, ℝ)} {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hu : IsMildSolution m s qPos qNeg μ f u) (T' : ℝ) :
    IsLocalMildSolution T' m s qPos qNeg μ f u := by
  have hsub : Icc (0 : ℝ) T' ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    prod_mono Icc_subset_Ici_self Subset.rfl
  exact ⟨hu.stronglyMeasurable,
    ae_restrict_of_ae_restrict_of_subset hsub hu.kernel_integrable_ae,
    ae_restrict_of_ae_restrict_of_subset hsub hu.duhamel_ae⟩

/-- **Definition 7.11**: mild solution $u^* : [0, \infty) \times \mathbb{R} \to \ell_1^+$
to the tracer dynamics PDE system driven by total population $u$. -/
structure IsTracerMildSolution (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (fStar : ℝ → ℓ¹(ℕ, ℝ)) (u uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Bochner measurability of $u^*$. -/
  stronglyMeasurable : StronglyMeasurable (Function.uncurry uStar)
  /-- Non-negative values $u^*(t, x) \in \ell_1^+$. -/
  nonneg : ∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (uStar t x)
  /-- Condition (i): $(P_{T-t} \|F^*(u(t,\cdot), u^*(t,\cdot))\|_{\ell_1})(x) < \infty$ a.e. -/
  kernel_integrable_ae :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)),
      ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 p.1)),
        Integrable (fun y : ℝ ↦
          gaussianKernel m (p.1 - t) (p.2 - y) *
            ‖tracerReactionTerm s qPos qNeg μ (u t y) (uStar t y)‖) volume
  /-- Condition (ii): tracer Duhamel variation-of-constants formula holds a.e. -/
  duhamel_ae :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)),
      IntegrableOn (fun t : ℝ ↦
        heatSemigroup m (p.1 - t)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u t y) (uStar t y)) p.2)
        (Icc 0 p.1) volume ∧
      uStar p.1 p.2 = heatSemigroup m p.1 fStar p.2 +
        ∫ t in Icc (0 : ℝ) p.1,
          heatSemigroup m (p.1 - t)
            (fun y ↦ tracerReactionTerm s qPos qNeg μ (u t y) (uStar t y)) p.2

/-! ### 3. Speed-$m$ Brownian Motion Measure $\mathbb{P}_x$ on Continuous Paths -/

/-- Continuous map scaling a standard Wiener path by $\sqrt{m}$ and translating by $x$. -/
def scaleShiftPath (m x : ℝ) : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
  fun ω ↦ ⟨fun t ↦ x + √m * ω t, continuous_const.add (continuous_const.mul ω.continuous)⟩

@[simp, grind =]
lemma scaleShiftPath_apply (m x : ℝ) (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    scaleShiftPath m x ω t = x + √m * ω t := rfl

theorem measurable_scaleShiftPath (m x : ℝ) : Measurable (scaleShiftPath m x) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ by
    simp only [scaleShiftPath_apply]
    exact measurable_const.add (measurable_const.mul (ContinuousMap.measurable_eval t))

/-- Canonical probability law $\mathbb{P}_x$ on `C(ℝ≥0, ℝ)` of Brownian motion run at speed $m$
started from $x \in \mathbb{R}$. -/
def brownianMeasure (m x : ℝ) : Measure C(ℝ≥0, ℝ) :=
  canonicalWienerMeasure.map (scaleShiftPath m x)

lemma brownianMeasure_def (m x : ℝ) :
    brownianMeasure m x = canonicalWienerMeasure.map (scaleShiftPath m x) := rfl

instance instIsProbabilityMeasureBrownianMeasure (m x : ℝ) :
    IsProbabilityMeasure (brownianMeasure m x) :=
  ⟨by rw [brownianMeasure_def, Measure.map_apply (measurable_scaleShiftPath m x) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Coordinate evaluation $W(t)(\omega) = \omega(t_{\ge 0})$ on `C(ℝ≥0, ℝ)`. -/
def brownianCoord (t : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ω t.toNNReal

@[simp, grind =]
lemma brownianCoord_apply (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    brownianCoord t ω = ω t.toNNReal := rfl

/-! ### 4. Equilibrium Sequence, Birth Bounds, and Spreading-Speed Constants -/

/-- Equilibrium mutational profile sequence $\alpha_0 = 1$,
$\alpha_k = \prod_{i=1}^k \frac{\mu s_{i-1}}{(1 - \mu)(1 - s_i)}$
(`\label{Paper02_definition_alpha_k}`). -/
def alphaSeq (μ : ℝ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, (μ * s (i - 1)) / ((1 - μ) * (1 - s i))

lemma alphaSeq_def (μ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    alphaSeq μ s k = ∏ i ∈ Finset.Icc 1 k, (μ * s (i - 1)) / ((1 - μ) * (1 - s i)) := rfl

@[simp]
lemma alphaSeq_zero (μ : ℝ) (s : ℕ → ℝ) : alphaSeq μ s 0 = 1 := by
  simp [alphaSeq]

lemma alphaSeq_succ (μ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    alphaSeq μ s (k + 1) =
      alphaSeq μ s k * ((μ * s k) / ((1 - μ) * (1 - s (k + 1)))) := by
  rw [alphaSeq, alphaSeq]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  simp [mul_comm]

theorem IsMonostableReaction.alphaSeq_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hm : IsMonostableReaction s qPos qNeg μ) (k : ℕ) : 0 < alphaSeq μ s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [alphaSeq_succ]
    have h1 : 0 < μ := hm.mu_mem.1
    have h2 : 0 < 1 - μ := sub_pos.mpr hm.mu_mem.2
    have h3 : 0 < s k := hm.s_pos k
    have h4 : 0 < 1 - s (k + 1) := hm.one_sub_s_pos (Nat.succ_pos k)
    positivity

/-- Under $s_k \to 0$, $s_k < 1$ ($k \ge 1$), and $\mu \in (0, 1)$, the geometrically weighted
sequence $(\alpha_k r^k)_{k \in \mathbb{N}_0}$ belongs to $\ell_1$ for every $r \in \mathbb{R}$. -/
theorem memℓp_alphaSeq_mul_pow {s : ℕ → ℝ} (hs : IsFitnessSeq s) (hstrict : StrictAnti s)
    {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    Memℓp (fun k : ℕ ↦ alphaSeq μ s k * r ^ k) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hs1 : 0 < 1 - s 1 := sub_pos.mpr (hs.zero_eq ▸ hstrict Nat.zero_lt_one)
  let δ : ℝ := ((1 - μ) * (1 - s 1)) / (2 * μ * (|r| + 1))
  have hδ : 0 < δ := by have := hμ.1; positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hs.tendsto_zero δ hδ
  rw [← summable_nat_add_iff K]
  let C : ℝ := |alphaSeq μ s K * r ^ K|
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_two).mul_left C)
  induction j with
  | zero => simp [C]
  | succ j ih =>
    have hstep : |alphaSeq μ s (j + 1 + K) * r ^ (j + 1 + K)| ≤
        |alphaSeq μ s (j + K) * r ^ (j + K)| * (1 / 2) := by
      rw [show j + 1 + K = (j + K) + 1 by omega, alphaSeq_succ, pow_succ,
        show alphaSeq μ s (j + K) * (μ * s (j + K) / ((1 - μ) * (1 - s (j + K + 1)))) *
            (r ^ (j + K) * r) =
          (alphaSeq μ s (j + K) * r ^ (j + K)) *
            ((μ * s (j + K) * r) / ((1 - μ) * (1 - s (j + K + 1)))) by ring,
        abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsj : s (j + K) < δ := by
        have hd := hK (j + K) (Nat.le_add_left K j)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hs.nonneg _)] at hd
      have hden : (1 - μ) * (1 - s 1) ≤ (1 - μ) * (1 - s (j + K + 1)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hs.antitone (by omega)) 1) h1m.le
      have hden_pos : 0 < (1 - μ) * (1 - s (j + K + 1)) :=
        mul_pos h1m (sub_pos.mpr (hs.zero_eq ▸ hstrict (Nat.succ_pos _)))
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hμ.1, abs_of_nonneg (hs.nonneg _),
        abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have hnum : μ * s (j + K) * |r| ≤ μ * δ * (|r| + 1) := by
        calc μ * s (j + K) * |r|
            ≤ μ * δ * |r| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsj.le hμ.1.le) (abs_nonneg r)
          _ ≤ μ * δ * (|r| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hμ.1.le hδ.le)
      have hμ_ne : μ ≠ 0 := hμ.1.ne'
      have hr_ne : |r| + 1 ≠ 0 := by positivity
      have hδ_eq : μ * δ * (|r| + 1) = (1 - μ) * (1 - s 1) * (1 / 2) := by
        dsimp [δ]
        field_simp [hμ_ne, hr_ne]
      linarith
    calc |alphaSeq μ s (j + 1 + K) * r ^ (j + 1 + K)|
        ≤ |alphaSeq μ s (j + K) * r ^ (j + K)| * (1 / 2) := hstep
      _ ≤ (C * (1 / 2) ^ j) * (1 / 2) := by linarith
      _ = C * (1 / 2) ^ (j + 1) := by rw [pow_succ]; ring

/-- **Remark 2.3** (`main.tex` lines 322–331): any stationary equilibrium $u^{\mathrm{eq}} \in
\ell_1^+$ with $u^{\mathrm{eq}}_0 \ne 0$, $F(u^{\mathrm{eq}}) = 0$, $q_+(\|u^{\mathrm{eq}}\|) > 0$,
and $q_-(\|u^{\mathrm{eq}}\|) > 0$ satisfies $q_-(\|u^{\mathrm{eq}}\|) = (1 - \mu)
q_+(\|u^{\mathrm{eq}}\|)$ and $u^{\mathrm{eq}}_k = \alpha_k u^{\mathrm{eq}}_0$ for all
$k \in \mathbb{N}_0$. -/
theorem stationary_eq_alphaSeq_mul {s : ℕ → ℝ} (hs : IsFitnessSeq s) (hstrict : StrictAnti s)
    {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) {uEq : ℓ¹(ℕ, ℝ)}
    (hu0 : uEq 0 ≠ 0) (hF : reactionTerm s qPos qNeg μ uEq = 0)
    (hqp : 0 < qPos.eval ‖uEq‖) :
    qNeg.eval ‖uEq‖ = (1 - μ) * qPos.eval ‖uEq‖ ∧
      ∀ k : ℕ, uEq k = alphaSeq μ s k * uEq 0 := by
  have hcoord (k : ℕ) : reactionTermCoord s qPos qNeg μ uEq k = 0 := by
    have hk := congrArg (fun v : ℓ¹(ℕ, ℝ) ↦ v k) hF
    simpa [reactionTerm_apply hs] using hk
  have hq_eq : qNeg.eval ‖uEq‖ = (1 - μ) * qPos.eval ‖uEq‖ := by
    have h0 := hcoord 0
    simp only [reactionTermCoord_def, hs.zero_eq, one_mul, Nat.not_le.mpr Nat.zero_lt_one,
      ite_false, add_zero] at h0
    have hsub : (qPos.eval ‖uEq‖ * (1 - μ) - qNeg.eval ‖uEq‖) * uEq 0 = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · exact absurd h hu0
  refine ⟨hq_eq, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 := hcoord (k + 1)
    simp only [reactionTermCoord_def, Nat.le_add_left 1 k, ite_true, Nat.add_sub_cancel,
      hq_eq] at hk1
    have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
    have h1s : 0 < 1 - s (k + 1) := sub_pos.mpr (hs.zero_eq ▸ hstrict (Nat.succ_pos k))
    have hrel : qPos.eval ‖uEq‖ * ((1 - μ) * (1 - s (k + 1))) * uEq (k + 1) =
        qPos.eval ‖uEq‖ * (μ * s k) * (alphaSeq μ s k * uEq 0) := by
      rw [← ih]; linarith
    rw [alphaSeq_succ]
    apply mul_left_cancel₀ (mul_pos hqp (mul_pos h1m h1s)).ne'
    have hden : (1 - μ) * (1 - s (k + 1)) ≠ 0 := (mul_pos h1m h1s).ne'
    calc qPos.eval ‖uEq‖ * ((1 - μ) * (1 - s (k + 1))) * uEq (k + 1)
        = qPos.eval ‖uEq‖ * (μ * s k) * (alphaSeq μ s k * uEq 0) := hrel
      _ = qPos.eval ‖uEq‖ * ((1 - μ) * (1 - s (k + 1))) *
            (alphaSeq μ s k * (μ * s k / ((1 - μ) * (1 - s (k + 1)))) * uEq 0) := by
          field_simp [hden]

/-- Minimum birth rate $\mathfrak{Q}_{\min} = \min_{U \in [0, 1]} q_+(U)$
(`\label{Paper02_definition_max_min_birth_polynomial}`). -/
def birthMin (qPos : Polynomial ℝ) : ℝ :=
  sInf ((fun u : ℝ ↦ qPos.eval u) '' Icc 0 1)

lemma birthMin_def (qPos : Polynomial ℝ) :
    birthMin qPos = sInf ((fun u : ℝ ↦ qPos.eval u) '' Icc 0 1) := rfl

/-- Maximum birth rate $\mathfrak{Q}_{\max} = \max_{U \in [0, 1]} q_+(U)$
(`\label{Paper02_definition_max_min_birth_polynomial}`). -/
def birthMax (qPos : Polynomial ℝ) : ℝ :=
  sSup ((fun u : ℝ ↦ qPos.eval u) '' Icc 0 1)

lemma birthMax_def (qPos : Polynomial ℝ) :
    birthMax qPos = sSup ((fun u : ℝ ↦ qPos.eval u) '' Icc 0 1) := rfl

theorem birthMin_le_eval (qPos : Polynomial ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    birthMin qPos ≤ qPos.eval u :=
  csInf_le (isCompact_Icc.image qPos.continuous).bddBelow ⟨u, hu, rfl⟩

theorem eval_le_birthMax (qPos : Polynomial ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    qPos.eval u ≤ birthMax qPos :=
  le_csSup (isCompact_Icc.image qPos.continuous).bddAbove ⟨u, hu, rfl⟩

theorem birthMin_le_birthMax (qPos : Polynomial ℝ) : birthMin qPos ≤ birthMax qPos :=
  (birthMin_le_eval qPos ⟨le_rfl, zero_le_one⟩).trans (eval_le_birthMax qPos ⟨le_rfl, zero_le_one⟩)

theorem IsMonostableReaction.birthMin_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hm : IsMonostableReaction s qPos qNeg μ) : 0 < birthMin qPos := by
  have hne : ((fun u : ℝ ↦ qPos.eval u) '' Icc 0 1).Nonempty :=
    ⟨qPos.eval 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨u, hu, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ qPos.continuous.continuousOn
  have hle : qPos.eval u ≤ birthMin qPos :=
    le_csInf hne (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv)
  exact (hm.pos_on_Icc u hu).trans_le hle

theorem IsMonostableReaction.birthMax_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hm : IsMonostableReaction s qPos qNeg μ) : 0 < birthMax qPos :=
  hm.birthMin_pos.trans_le (birthMin_le_birthMax qPos)

/-- Fisher–KPP critical spreading speed
$c^* = \sqrt{2 m ((1 - \mu) q_+(0) - q_-(0))}$ (`\label{Paper02_spreading_speed_Fisher_KPP}`). -/
def criticalSpeed (m : ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ) : ℝ :=
  √(2 * m * ((1 - μ) * qPos.eval 0 - qNeg.eval 0))

lemma criticalSpeed_def (m : ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ) :
    criticalSpeed m qPos qNeg μ = √(2 * m * ((1 - μ) * qPos.eval 0 - qNeg.eval 0)) := rfl

/-- Wild-type net per-capita growth rate $(1 - \mu) q_+(U) - q_-(U)$. -/
def netGrowthRate (qPos qNeg : Polynomial ℝ) (μ u : ℝ) : ℝ :=
  (1 - μ) * qPos.eval u - qNeg.eval u

lemma netGrowthRate_def (qPos qNeg : Polynomial ℝ) (μ u : ℝ) :
    netGrowthRate qPos qNeg μ u = (1 - μ) * qPos.eval u - qNeg.eval u := rfl

@[simp, grind =]
lemma netGrowthRate_apply (qPos qNeg : Polynomial ℝ) (μ u : ℝ) :
    netGrowthRate qPos qNeg μ u = (1 - μ) * qPos.eval u - qNeg.eval u := rfl

/-- Minimum wild-type net growth rate $H_{\min} = \min_{U \in [0, 1]} ((1-\mu)q_+(U) - q_-(U))$
(`\label{Paper02_min_max_difference_polynomial}`). -/
def netGrowthMin (qPos qNeg : Polynomial ℝ) (μ : ℝ) : ℝ :=
  sInf (netGrowthRate qPos qNeg μ '' Icc 0 1)

lemma netGrowthMin_def (qPos qNeg : Polynomial ℝ) (μ : ℝ) :
    netGrowthMin qPos qNeg μ = sInf (netGrowthRate qPos qNeg μ '' Icc 0 1) := rfl

/-- Wild-type net growth rate at zero density $H_{\max} = (1 - \mu) q_+(0) - q_-(0)$
(`\label{Paper02_min_max_difference_polynomial}`). -/
def netGrowthMax (qPos qNeg : Polynomial ℝ) (μ : ℝ) : ℝ :=
  netGrowthRate qPos qNeg μ 0

lemma netGrowthMax_def (qPos qNeg : Polynomial ℝ) (μ : ℝ) :
    netGrowthMax qPos qNeg μ = netGrowthRate qPos qNeg μ 0 := rfl

/-- Smallest positive equilibrium $U_{\mathrm{eq}} = \min \{U \ge 0 : (1-\mu)q_+(U) - q_-(U) = 0\}$
(`\label{Paper02_equilibrium_value_general_PDE}`). -/
def netGrowthEquilibrium (qPos qNeg : Polynomial ℝ) (μ : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ netGrowthRate qPos qNeg μ u = 0}

lemma netGrowthEquilibrium_def (qPos qNeg : Polynomial ℝ) (μ : ℝ) :
    netGrowthEquilibrium qPos qNeg μ =
      sInf {u : ℝ | 0 ≤ u ∧ netGrowthRate qPos qNeg μ u = 0} := rfl

/-- Minimum wild-type net growth rate on $[0, U_{\mathrm{eq}} - \delta]$, denoted $H_{\min,\delta}$
(`\label{Paper02_level_set_positive_difference_birth_death_rates}`). -/
def netGrowthMinSub (qPos qNeg : Polynomial ℝ) (μ δ : ℝ) : ℝ :=
  sInf (netGrowthRate qPos qNeg μ '' Icc 0 (netGrowthEquilibrium qPos qNeg μ - δ))

lemma netGrowthMinSub_def (qPos qNeg : Polynomial ℝ) (μ δ : ℝ) :
    netGrowthMinSub qPos qNeg μ δ =
      sInf (netGrowthRate qPos qNeg μ '' Icc 0 (netGrowthEquilibrium qPos qNeg μ - δ)) := rfl

end Papers.arxiv_2607_12864
