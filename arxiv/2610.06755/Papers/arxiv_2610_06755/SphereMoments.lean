module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Strong Concavity Criterion, Sphere Coordinate Moments, and Simplex Geometry

This module formalizes the relative-interior and $\mu$-strong concavity definitions, the
directional second-derivative (Hessian) criterion for $\mu$-strong concavity, the fourth- and
sixth-order coordinate moments of the uniform sphere measure $\sigma_n$, and the basic geometry of
the probability simplex $\Delta_{n-1}$ from Section 4.2 of *The Grothendieck Game and Self-Testing
Continuous Groups* (`arXiv:2610.06755v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06755.IsInteriorPoint`, `Papers.arxiv_2610_06755.relint`:
  interior points and relative interior of subsets of $\mathbb{R}^n$.
* `Papers.arxiv_2610_06755.IsStronglyConcaveOn`,
  `Papers.arxiv_2610_06755.isStronglyConcaveOn_iff_concaveOn_add_norm_sq`:
  $\mu$-strong concavity on convex sets $C \subseteq \mathbb{R}^n$ and its characterization via
  concavity of $x \mapsto f(x) + \frac{\mu}{2}\|x\|_2^2$.
* `Papers.arxiv_2610_06755.dirSecondDeriv`,
  `Papers.arxiv_2610_06755.isStronglyConcaveOn_of_dirSecondDeriv_le`:
  the directional second-derivative / Hessian criterion for $\mu$-strong concavity on $C$ from
  estimates on $\mathrm{relint}(C)$.
* `Papers.arxiv_2610_06755.sphere_moment_pow_four`,
  `Papers.arxiv_2610_06755.sphere_moment_sq_mul_sq`,
  `Papers.arxiv_2610_06755.sphere_moment_pow_six`,
  `Papers.arxiv_2610_06755.sphere_moment_pow_four_mul_sq`,
  `Papers.arxiv_2610_06755.sphere_moment_sq_mul_sq_mul_sq`:
  fourth- and sixth-order coordinate moments of the uniform measure $\sigma_n$ on $S^{n-1}$.
* `Papers.arxiv_2610_06755.integral_sq_sum_mul_sq_uniformSphereMeasure`,
  `Papers.arxiv_2610_06755.integral_sq_sum_mul_sum_uniformSphereMeasure`,
  `Papers.arxiv_2610_06755.integral_sq_sum_mul_sum_uniformSphereMeasure_le`:
  fourth- and sixth-moment quadratic form identities and simplex upper bound on $S^{n-1}$.
* `Papers.arxiv_2610_06755.simplex`, `Papers.arxiv_2610_06755.simplexCenter`,
  `Papers.arxiv_2610_06755.relint_simplex`,
  `Papers.arxiv_2610_06755.sum_eq_zero_of_mem_span_sub_simplex`:
  the standard probability simplex $\Delta_{n-1}$, its uniform center $p_\star$, relative interior,
  and zero-sum tangent space.

## Source correspondence

* Definition 4.2 (`main.tex` lines 280–289): `IsInteriorPoint`, `relint`.
* Definition 4.3 (`main.tex` lines 292–298): `IsStronglyConcaveOn`.
* Lemma 4.4 (, `main.tex` lines 303–310):
  `isStronglyConcaveOn_of_dirSecondDeriv_le`.
* Lemma 4.5 (, `main.tex` lines 323–330):
  `sphere_moment_pow_four`, `sphere_moment_sq_mul_sq`, `sphere_moment_pow_six`,
  `sphere_moment_pow_four_mul_sq`, `sphere_moment_sq_mul_sq_mul_sq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2610_06755

/-! ### Interior, relative interior, and strong concavity -/

/-- An element $x \in C$ is an interior point of $C \subseteq \mathbb{R}^n$ if there exists
$\varepsilon > 0$ such that the open Euclidean ball $B_\varepsilon(x)$ is contained in $C$. -/
def IsInteriorPoint {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∧ ∃ ε > 0, Metric.ball x ε ⊆ C

/-- Definitional expansion of `IsInteriorPoint`. -/
theorem isInteriorPoint_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsInteriorPoint C x = (x ∈ C ∧ ∃ ε > 0, Metric.ball x ε ⊆ C) :=
  rfl

/-- Characterization of `IsInteriorPoint`. -/
@[simp, grind =]
theorem isInteriorPoint_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsInteriorPoint C x ↔ x ∈ C ∧ ∃ ε > 0, Metric.ball x ε ⊆ C :=
  Iff.rfl

/-- `IsInteriorPoint C x` coincides with membership in the topological interior `interior C`. -/
theorem isInteriorPoint_iff_mem_interior {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsInteriorPoint C x ↔ x ∈ interior C := by
  rw [IsInteriorPoint, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  exact ⟨fun h ↦ h.2, fun ⟨ε, hε, hsub⟩ ↦ ⟨hsub (Metric.mem_ball_self hε), ε, hε, hsub⟩⟩

/-- The relative interior of $C \subseteq \mathbb{R}^n$ consists of all $x \in C$ for which there
exists $\varepsilon > 0$ such that $B_\varepsilon(x) \cap \mathrm{aff}(C) \subseteq C$. -/
def relint {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | ∃ ε > 0, Metric.ball x ε ∩ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) ⊆ C}

/-- Definitional expansion of `relint`. -/
theorem relint_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    relint C =
      {x ∈ C | ∃ ε > 0,
        Metric.ball x ε ∩ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) ⊆ C} :=
  rfl

/-- Membership characterization for `relint`. -/
@[simp, grind =]
theorem mem_relint_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ relint C ↔
      x ∈ C ∧ ∃ ε > 0,
        Metric.ball x ε ∩ (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin n))) ⊆ C :=
  Iff.rfl

/-- The relative interior is contained in the set itself. -/
theorem relint_subset {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : relint C ⊆ C :=
  fun _ hx ↦ hx.1

/-- `relint C` agrees with Mathlib's `intrinsicInterior ℝ C`. -/
theorem relint_eq_intrinsicInterior {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    relint C = intrinsicInterior ℝ C := by
  ext x
  rw [mem_relint_iff, mem_intrinsicInterior]
  constructor
  · rintro ⟨hxC, ε, hε, hsub⟩
    refine ⟨⟨x, subset_affineSpan ℝ C hxC⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    exact hsub ⟨hy, y.2⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    rcases hy with ⟨ε, hε, hsub⟩
    refine ⟨hsub (Metric.mem_ball_self hε), ε, hε, fun z ⟨hz_ball, hz_aff⟩ ↦ ?_⟩
    exact hsub (show (⟨z, hz_aff⟩ : affineSpan ℝ C) ∈ Metric.ball y ε from hz_ball)

/-- A function $f \colon \mathbb{R}^n \to \mathbb{R}$ is $\mu$-strongly concave on a convex set
$C \subseteq \mathbb{R}^n$ if for all $x, y \in C$ and $t \in [0, 1]$,
$f((1 - t)x + t y) \ge (1 - t)f(x) + t f(y) + \frac{\mu}{2} t(1 - t)\|x - y\|_2^2$. -/
def IsStronglyConcaveOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Convex ℝ C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) * f x + t * f y + (μ / 2) * t * (1 - t) * ‖x - y‖ ^ 2 ≤
        f ((1 - t) • x + t • y)

/-- Definitional expansion of `IsStronglyConcaveOn`. -/
theorem isStronglyConcaveOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStronglyConcaveOn C μ f =
      (Convex ℝ C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          (1 - t) * f x + t * f y + (μ / 2) * t * (1 - t) * ‖x - y‖ ^ 2 ≤
            f ((1 - t) • x + t • y)) :=
  rfl

/-- Characterization of `IsStronglyConcaveOn`. -/
theorem isStronglyConcaveOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConcaveOn C μ f ↔
      Convex ℝ C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          (1 - t) * f x + t * f y + (μ / 2) * t * (1 - t) * ‖x - y‖ ^ 2 ≤
            f ((1 - t) • x + t • y) :=
  Iff.rfl

/-- Euclidean norm-squared identity for affine combinations $(1 - t)x + t y$. -/
theorem norm_combination_sq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  have h1 : ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) ^ 2 * ‖x‖ ^ 2 + 2 * (1 - t) * t * ⟪x, y⟫ + t ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  calc
    ‖(1 - t) • x + t • y‖ ^ 2 =
        (1 - t) ^ 2 * ‖x‖ ^ 2 + (1 - t) * t * (2 * ⟪x, y⟫) + t ^ 2 * ‖y‖ ^ 2 := by
      rw [h1]
      ring
    _ = (1 - t) ^ 2 * ‖x‖ ^ 2 +
        (1 - t) * t * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) + t ^ 2 * ‖y‖ ^ 2 := by
      have h2' : 2 * ⟪x, y⟫ = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by linarith
      rw [h2']
    _ = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by ring

/-- $f$ is $\mu$-strongly concave on $C$ if and only if $x \mapsto f(x) + \frac{\mu}{2}\|x\|_2^2$
is concave on $C$. -/
theorem isStronglyConcaveOn_iff_concaveOn_add_norm_sq {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConcaveOn C μ f ↔ ConcaveOn ℝ C (fun x ↦ f x + (μ / 2) * ‖x‖ ^ 2) := by
  constructor
  · rintro ⟨hC, hf⟩
    refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := by linarith
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hineq := hf hx hy hb_mem
    have hnorm := norm_combination_sq x y b
    subst ha_eq
    dsimp only [smul_eq_mul]
    rw [hnorm]
    linarith
  · rintro ⟨hC, hconc⟩
    refine ⟨hC, fun x hx y hy t ht ↦ ?_⟩
    have hineq := hconc hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hnorm := norm_combination_sq x y t
    dsimp only [smul_eq_mul] at hineq
    rw [hnorm] at hineq
    linarith

/-! ### Directional second-derivative criterion for strong concavity -/

/-- The directional second derivative $\mathrm{d}^2 f(x)[h, h]$ of $f$ at $x$ in direction $h$,
defined as the second derivative at $t = 0$ of $t \mapsto f(x + t h)$. -/
def dirSecondDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv^[2] (fun t : ℝ ↦ f (x + t • h)) 0

/-- Definitional expansion of `dirSecondDeriv`. -/
theorem dirSecondDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x h : EuclideanSpace ℝ (Fin n)) :
    dirSecondDeriv f x h = deriv^[2] (fun t : ℝ ↦ f (x + t • h)) 0 :=
  rfl

/-- Along a line $t \mapsto x + t h$, the 1D second derivative at $t$ equals
`dirSecondDeriv f (x + t • h) h`. -/
theorem dirSecondDeriv_shift {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x h : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    dirSecondDeriv f (x + t • h) h = deriv^[2] (fun u : ℝ ↦ f (x + u • h)) t := by
  let γ : ℝ → ℝ := fun u ↦ f (x + u • h)
  have hfun : (fun s : ℝ ↦ f ((x + t • h) + s • h)) = fun s : ℝ ↦ γ (s + t) := by
    ext s
    simp only [γ, add_assoc, ← add_smul, add_comm t s]
  have h1 : deriv (fun s : ℝ ↦ f ((x + t • h) + s • h)) = fun s : ℝ ↦ deriv γ (s + t) := by
    ext s
    rw [hfun, deriv_comp_add_const]
  simp only [dirSecondDeriv, Function.iterate_succ, Function.iterate_zero, Function.id_def,
    Function.comp_apply, h1, deriv_comp_add_const, zero_add, γ]

private theorem hasDerivAt_norm_sq_line {n : ℕ} (x h : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ‖x + u • h‖ ^ 2) (2 * ⟪x, h⟫ + 2 * ‖h‖ ^ 2 * t) t := by
  have heq : (fun u : ℝ ↦ ‖x + u • h‖ ^ 2) =
      fun u : ℝ ↦ ‖x‖ ^ 2 + 2 * ⟪x, h⟫ * u + ‖h‖ ^ 2 * u ^ 2 := by
    ext u
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [heq]
  have hd1 : HasDerivAt (fun u : ℝ ↦ ‖x‖ ^ 2 + 2 * ⟪x, h⟫ * u) (2 * ⟪x, h⟫) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * ⟪x, h⟫)).const_add (‖x‖ ^ 2)
  have hd2 : HasDerivAt (fun u : ℝ ↦ ‖h‖ ^ 2 * u ^ 2) (2 * ‖h‖ ^ 2 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (‖h‖ ^ 2)) using 1
    ring
  exact hd1.add hd2

/-- Hessian / directional second-derivative criterion for $\mu$-strong concavity on a
convex set $C \subseteq \mathbb{R}^n$: if $f$ is continuous on $C$, twice differentiable along lines
in $\mathrm{relint}(C)$ with direction $h \in \mathrm{span}(C - C)$, and satisfies
$\mathrm{d}^2 f(x)[h, h] \le -\mu \|h\|_2^2$ on $\mathrm{relint}(C)$, then $f$ is $\mu$-strongly
concave on $C$. -/
theorem isStronglyConcaveOn_of_dirSecondDeriv_le {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f C)
    (hf1 : ∀ x ∈ relint C, ∀ h ∈ Submodule.span ℝ (C - C),
      DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • h)) 0)
    (hf2 : ∀ x ∈ relint C, ∀ h ∈ Submodule.span ℝ (C - C),
      DifferentiableAt ℝ (deriv (fun t : ℝ ↦ f (x + t • h))) 0)
    (hd2 : ∀ x ∈ relint C, ∀ h ∈ Submodule.span ℝ (C - C),
      dirSecondDeriv f x h ≤ -μ * ‖h‖ ^ 2) :
    IsStronglyConcaveOn C μ f := by
  rw [isStronglyConcaveOn_iff_concaveOn_add_norm_sq]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x + (μ / 2) * ‖x‖ ^ 2
  have hg_cont : ContinuousOn g C :=
    hf_cont.add ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
  have hrel_seg : ∀ ⦃x⦄, x ∈ relint C → ∀ ⦃y⦄, y ∈ relint C →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → a * g x + b * g y ≤ g (a • x + b • y) := by
    intro x hx y hy a b ha hb hab
    let h : EuclideanSpace ℝ (Fin n) := y - x
    have hh : h ∈ Submodule.span ℝ (C - C) :=
      Submodule.subset_span ⟨y, relint_subset C hy, x, relint_subset C hx, rfl⟩
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ relint C := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hx
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [h] using hy
      have heq : x + t • h = (1 - t) • x + t • y := by
        simp only [h, smul_sub, sub_smul, one_smul]
        abel
      rw [heq, relint_eq_intrinsicInterior]
      have hx' : x ∈ intrinsicInterior ℝ C := by rwa [← relint_eq_intrinsicInterior]
      exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx'
        (subset_intrinsicClosure (relint_subset C hy))
        ⟨1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
    let γ : ℝ → ℝ := fun t ↦ f (x + t • h)
    let q : ℝ → ℝ := fun t ↦ (μ / 2) * ‖x + t • h‖ ^ 2
    let ψ : ℝ → ℝ := fun t ↦ γ t + q t
    have hγ_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t := by
      intro t ht
      have h0 := (hf1 (x + t • h) (hseg t ht) h hh).hasDerivAt
      have heq : (fun s : ℝ ↦ f ((x + t • h) + s • h)) = fun s : ℝ ↦ γ (s + t) := by
        ext s
        simp only [γ, add_assoc, ← add_smul, add_comm t s]
      rw [heq] at h0
      have h0' : HasDerivAt (fun s : ℝ ↦ γ (s + t)) (deriv (fun s : ℝ ↦ γ (s + t)) 0) (t - t) := by
        simpa [sub_self] using h0
      have hcomp := HasDerivAt.comp (h := fun u : ℝ ↦ u - t) t h0' ((hasDerivAt_id t).sub_const t)
      simpa [Function.comp_def] using hcomp.differentiableAt
    have hγ'_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv γ) t := by
      intro t ht
      have h0 := (hf2 (x + t • h) (hseg t ht) h hh).hasDerivAt
      have heq : deriv (fun s : ℝ ↦ f ((x + t • h) + s • h)) = fun s : ℝ ↦ deriv γ (s + t) := by
        ext s
        have hfun : (fun u : ℝ ↦ f ((x + t • h) + u • h)) = fun u : ℝ ↦ γ (u + t) := by
          ext u
          simp only [γ, add_assoc, ← add_smul, add_comm t u]
        rw [hfun, deriv_comp_add_const]
      rw [heq] at h0
      have h0' : HasDerivAt (fun s : ℝ ↦ deriv γ (s + t))
          (deriv (fun s : ℝ ↦ deriv γ (s + t)) 0) (t - t) := by
        simpa [sub_self] using h0
      have hcomp := HasDerivAt.comp (h := fun u : ℝ ↦ u - t) t h0' ((hasDerivAt_id t).sub_const t)
      simpa [Function.comp_def] using hcomp.differentiableAt
    have hq_deriv : ∀ t : ℝ, HasDerivAt q ((μ / 2) * (2 * ⟪x, h⟫ + 2 * ‖h‖ ^ 2 * t)) t :=
      fun t ↦ (hasDerivAt_norm_sq_line x h t).const_mul (μ / 2)
    have hq'_eq : deriv q = fun t : ℝ ↦ (μ / 2) * (2 * ⟪x, h⟫ + 2 * ‖h‖ ^ 2 * t) := by
      ext t
      exact (hq_deriv t).deriv
    have hq'_deriv : ∀ t : ℝ, HasDerivAt (deriv q) (μ * ‖h‖ ^ 2) t := by
      intro t
      rw [hq'_eq]
      have hd : HasDerivAt (fun u : ℝ ↦ 2 * ⟪x, h⟫ + 2 * ‖h‖ ^ 2 * u) (2 * ‖h‖ ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * ‖h‖ ^ 2)).const_add (2 * ⟪x, h⟫)
      convert hd.const_mul (μ / 2) using 1
      ring
    have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
      have hline : Continuous (fun t : ℝ ↦ x + t • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact hg_cont.comp hline.continuousOn (fun t ht ↦ relint_subset C (hseg t ht))
    have hψ_diff1 : DifferentiableOn ℝ ψ (interior (Set.Icc (0 : ℝ) 1)) := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      exact ((hγ_diff t ht').add (hq_deriv t).differentiableAt).differentiableWithinAt
    have hψ'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv ψ t = deriv γ t + deriv q t := by
      intro t ht
      exact deriv_add (hγ_diff t ht) (hq_deriv t).differentiableAt
    have hψ_diff2 : DifferentiableOn ℝ (deriv ψ) (interior (Set.Icc (0 : ℝ) 1)) := by
      intro t ht
      have ht_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
      have hev : deriv ψ =ᶠ[𝓝 t] fun u ↦ deriv γ u + deriv q u :=
        Filter.eventuallyEq_of_mem ht_nhds hψ'_eq
      have hd : DifferentiableAt ℝ (fun u ↦ deriv γ u + deriv q u) t :=
        (hγ'_diff t (interior_subset ht)).add (hq'_deriv t).differentiableAt
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    have hψ_d2 : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv^[2] ψ t ≤ 0 := by
      intro t ht
      have ht_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
      have hev : deriv ψ =ᶠ[𝓝 t] fun u ↦ deriv γ u + deriv q u :=
        Filter.eventuallyEq_of_mem ht_nhds hψ'_eq
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_def,
        Function.comp_apply]
      have hd2_add : deriv (fun u ↦ deriv γ u + deriv q u) t =
          deriv (deriv γ) t + μ * ‖h‖ ^ 2 := by
        rw [deriv_fun_add (hγ'_diff t (interior_subset ht)) (hq'_deriv t).differentiableAt,
          (hq'_deriv t).deriv]
      rw [hev.deriv_eq, hd2_add]
      have hshift := dirSecondDeriv_shift f x h t
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_def,
        Function.comp_apply] at hshift
      rw [← hshift]
      linarith [hd2 (x + t • h) (hseg t (interior_subset ht)) h hh]
    have hψ_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ψ :=
      concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hψ_cont hψ_diff1 hψ_diff2 hψ_d2
    have h01 := hψ_conc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      ha hb hab
    have hψ0 : ψ 0 = g x := by simp [ψ, γ, q, g]
    have hψ1 : ψ 1 = g y := by simp [ψ, γ, q, g, h]
    have hψb : ψ (a • (0 : ℝ) + b • (1 : ℝ)) = g (a • x + b • y) := by
      have ha_eq : a = 1 - b := by linarith
      have hpt : x + b • h = a • x + b • y := by
        rw [ha_eq]
        simp only [h, smul_sub, sub_smul, one_smul]
        abel
      simp [ψ, γ, q, g, hpt]
    rw [hψ0, hψ1, hψb] at h01
    simpa only [smul_eq_mul] using h01
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ : (relint C).Nonempty := by
    rw [relint_eq_intrinsicInterior]
    exact Set.Nonempty.intrinsicInterior hC ⟨x, hx⟩
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ_lt : ∀ k, δ k < 1 := fun k ↦ by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let xk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 - δ k) • x + δ k • x₀
  let yk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 - δ k) • y + δ k • x₀
  have hmem_rel : ∀ z ∈ C, ∀ k, (1 - δ k) • z + δ k • x₀ ∈ relint C := by
    intro z hz k
    rw [relint_eq_intrinsicInterior]
    rw [relint_eq_intrinsicInterior] at hx₀
    apply hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀
      (subset_intrinsicClosure hz)
    exact ⟨δ k, 1 - δ k, hδ_pos k, sub_pos.mpr (hδ_lt k), add_sub_cancel _ _, by abel⟩
  have hxk_C : ∀ k, xk k ∈ C := fun k ↦ relint_subset C (hmem_rel x hx k)
  have hyk_C : ∀ k, yk k ∈ C := fun k ↦ relint_subset C (hmem_rel y hy k)
  have hcomb_C : ∀ k, a • xk k + b • yk k ∈ C :=
    fun k ↦ hC (hxk_C k) (hyk_C k) ha hb hab
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun k ↦ ?_
    dsimp [Function.comp_def, δ]
    push_cast
    ring
  have hpt_tendsto : ∀ z : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ (1 - δ k) • z + δ k • x₀) atTop (𝓝 z) := by
    intro z
    have h1 : Tendsto (fun k ↦ (1 - δ k) • z + δ k • x₀) atTop
        (𝓝 ((1 - (0 : ℝ)) • z + (0 : ℝ) • x₀)) :=
      ((tendsto_const_nhds.sub hδ_tendsto).smul tendsto_const_nhds).add
        (hδ_tendsto.smul tendsto_const_nhds)
    simpa using h1
  have hxk_tendsto : Tendsto xk atTop (𝓝 x) := hpt_tendsto x
  have hyk_tendsto : Tendsto yk atTop (𝓝 y) := hpt_tendsto y
  have hcomb_tendsto : Tendsto (fun k ↦ a • xk k + b • yk k) atTop (𝓝 (a • x + b • y)) :=
    (hxk_tendsto.const_smul a).add (hyk_tendsto.const_smul b)
  have hgx : Tendsto (fun k ↦ g (xk k)) atTop (𝓝 (g x)) :=
    (hg_cont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hxk_tendsto (Eventually.of_forall hxk_C))
  have hgy : Tendsto (fun k ↦ g (yk k)) atTop (𝓝 (g y)) :=
    (hg_cont y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hyk_tendsto (Eventually.of_forall hyk_C))
  have hgcomb : Tendsto (fun k ↦ g (a • xk k + b • yk k)) atTop (𝓝 (g (a • x + b • y))) :=
    (hg_cont (a • x + b • y) (hC hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hcomb_tendsto (Eventually.of_forall hcomb_C))
  have hineq_k : ∀ k, a * g (xk k) + b * g (yk k) ≤ g (a • xk k + b • yk k) :=
    fun k ↦ hrel_seg (hmem_rel x hx k) (hmem_rel y hy k) ha hb hab
  exact le_of_tendsto_of_tendsto ((hgx.const_mul a).add (hgy.const_mul b)) hgcomb
    (Eventually.of_forall hineq_k)

/-! ### Coordinate moments of the uniform sphere measure -/

private theorem integral_prod_sq_pow_uniformSphereMeasure {n : ℕ}
    (k : Fin n → ℕ) :
    (∫ x, (∏ l : Fin n, ((x : EuclideanSpace ℝ (Fin n)) l ^ 2) ^ k l)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + ∑ l : Fin n, (k l : ℝ)) *
        ∏ l : Fin n, Real.Gamma (1 / 2 + (k l : ℝ)) / Real.Gamma (1 / 2) := by
  let S : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (fun l ↦ (u.val l) ^ 2)
  have hmap := TauCeti.Probability.map_sq_uniformSphereMeasure (ι := Fin n)
  have hint := TauCeti.Probability.integral_prod_pow_dirichletMeasure
    (a := fun _ : Fin n ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) k
  have hsum : (∑ _ : Fin n, (1 / 2 : ℝ)) = (n : ℝ) / 2 := by
    simp [div_eq_mul_inv]
  rw [hsum] at hint
  rw [← hint, ← hmap]
  have hInt : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ l : Fin n, y l ^ k l)
      (Measure.map S (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
    rw [hmap]
    exact TauCeti.Probability.integrable_prod_pow_dirichletMeasure _ k
  symm
  exact integral_map (by fun_prop) hInt.aestronglyMeasurable

private theorem gamma_div_gamma_add_two {s : ℝ} (hs : 0 < s) :
    Real.Gamma s / Real.Gamma (s + 2) = 1 / (s * (s + 1)) := by
  have hΓs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hs1 : s + 1 ≠ 0 := by linarith
  have h1 : Real.Gamma (s + 2) = (s + 1) * (s * Real.Gamma s) := by
    calc
      Real.Gamma (s + 2) = Real.Gamma ((s + 1) + 1) := by ring_nf
      _ = (s + 1) * Real.Gamma (s + 1) := Real.Gamma_add_one hs1
      _ = (s + 1) * (s * Real.Gamma s) := by rw [Real.Gamma_add_one hs.ne']
  rw [h1]
  field_simp

private theorem gamma_div_gamma_add_three {s : ℝ} (hs : 0 < s) :
    Real.Gamma s / Real.Gamma (s + 3) = 1 / (s * (s + 1) * (s + 2)) := by
  have hΓs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hs1 : s + 1 ≠ 0 := by linarith
  have hs2 : s + 2 ≠ 0 := by linarith
  have h1 : Real.Gamma (s + 3) = (s + 2) * ((s + 1) * (s * Real.Gamma s)) := by
    calc
      Real.Gamma (s + 3) = Real.Gamma ((s + 2) + 1) := by ring_nf
      _ = (s + 2) * Real.Gamma (s + 2) := Real.Gamma_add_one hs2
      _ = (s + 2) * Real.Gamma ((s + 1) + 1) := by ring_nf
      _ = (s + 2) * ((s + 1) * Real.Gamma (s + 1)) := by rw [Real.Gamma_add_one hs1]
      _ = (s + 2) * ((s + 1) * (s * Real.Gamma s)) := by rw [Real.Gamma_add_one hs.ne']
  rw [h1]
  field_simp

private theorem gamma_half_ratios :
    Real.Gamma (1 / 2 + (0 : ℝ)) / Real.Gamma (1 / 2) = 1 ∧
    Real.Gamma (1 / 2 + (1 : ℝ)) / Real.Gamma (1 / 2) = 1 / 2 ∧
    Real.Gamma (1 / 2 + (2 : ℝ)) / Real.Gamma (1 / 2) = 3 / 4 ∧
    Real.Gamma (1 / 2 + (3 : ℝ)) / Real.Gamma (1 / 2) = 15 / 8 := by
  have hΓ : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h1 : Real.Gamma (1 / 2 + (1 : ℝ)) = (1 / 2) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have h2 : Real.Gamma (1 / 2 + (2 : ℝ)) = (3 / 4) * Real.Gamma (1 / 2) := by
    calc
      Real.Gamma (1 / 2 + (2 : ℝ)) = Real.Gamma ((1 / 2 + 1) + 1) := by ring_nf
      _ = (1 / 2 + 1) * Real.Gamma (1 / 2 + 1) := Real.Gamma_add_one (by norm_num)
      _ = (3 / 4) * Real.Gamma (1 / 2) := by rw [h1]; ring
  have h3 : Real.Gamma (1 / 2 + (3 : ℝ)) = (15 / 8) * Real.Gamma (1 / 2) := by
    calc
      Real.Gamma (1 / 2 + (3 : ℝ)) = Real.Gamma ((1 / 2 + 2) + 1) := by ring_nf
      _ = (1 / 2 + 2) * Real.Gamma (1 / 2 + 2) := Real.Gamma_add_one (by norm_num)
      _ = (15 / 8) * Real.Gamma (1 / 2) := by rw [h2]; ring
  refine ⟨by rw [add_zero, div_self hΓ], ?_, ?_, ?_⟩
  · rw [h1, mul_div_cancel_right₀ _ hΓ]
  · rw [h2, mul_div_cancel_right₀ _ hΓ]
  · rw [h3, mul_div_cancel_right₀ _ hΓ]

/-- Fourth moment of a single coordinate under the uniform sphere measure $\sigma_n$:
$\mathbb{E}_{x \sim \sigma_n}[x_i^4] = \frac{3}{n(n+2)}$. -/
theorem sphere_moment_pow_four {n : ℕ} (i : Fin n) :
    (∫ x, (x : EuclideanSpace ℝ (Fin n)) i ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      3 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hn : (0 : ℝ) < (n : ℝ) / 2 := by
    have : 0 < n := i.pos
    positivity
  have h := integral_prod_sq_pow_uniformSphereMeasure (Pi.single i 2)
  have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∏ l : Fin n, ((x : EuclideanSpace ℝ (Fin n)) l ^ 2) ^ (Pi.single i 2 : Fin n → ℕ) l) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (x : EuclideanSpace ℝ (Fin n)) i ^ 4 := by
    ext x
    rw [Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same]
      ring
    · intro l _ hli
      simp [Pi.single_eq_of_ne hli]
    · simp
  have hsum : (∑ l : Fin n, ((Pi.single i 2 : Fin n → ℕ) l : ℝ)) = 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      simp [Pi.single_eq_of_ne hli]
    · simp
  have hprod : (∏ l : Fin n,
      Real.Gamma (1 / 2 + ((Pi.single i 2 : Fin n → ℕ) l : ℝ)) / Real.Gamma (1 / 2)) = 3 / 4 := by
    rw [Finset.prod_eq_single i]
    · simpa using gamma_half_ratios.2.2.1
    · intro l _ hli
      simpa [Pi.single_eq_of_ne hli] using gamma_half_ratios.1
    · simp
  rw [hfun, hsum, hprod, gamma_div_gamma_add_two hn] at h
  rw [h]
  field_simp
  ring

/-- Mixed fourth moment of two distinct coordinates under the uniform sphere measure $\sigma_n$:
$\mathbb{E}_{x \sim \sigma_n}[x_i^2 x_j^2] = \frac{1}{n(n+2)}$ for $i \ne j$. -/
theorem sphere_moment_sq_mul_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∫ x, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 * (x : EuclideanSpace ℝ (Fin n)) j ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hn : (0 : ℝ) < (n : ℝ) / 2 := by
    have : 0 < n := i.pos
    positivity
  let k : Fin n → ℕ := fun l ↦ if l = i then 1 else if l = j then 1 else 0
  have h := integral_prod_sq_pow_uniformSphereMeasure k
  have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∏ l : Fin n, ((x : EuclideanSpace ℝ (Fin n)) l ^ 2) ^ k l) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 * (x : EuclideanSpace ℝ (Fin n)) j ^ 2 := by
    ext x
    rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [k, hl.1, hl.2])]
    rw [Finset.prod_pair hij]
    simp [k, hij.symm]
  have hsum : (∑ l : Fin n, (k l : ℝ)) = 2 := by
    rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [k, hl.1, hl.2])]
    rw [Finset.sum_pair hij]
    simp [k, hij.symm]
    norm_num
  have hprod : (∏ l : Fin n, Real.Gamma (1 / 2 + (k l : ℝ)) / Real.Gamma (1 / 2)) = 1 / 4 := by
    rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simpa [k, hl.1, hl.2] using gamma_half_ratios.1)]
    rw [Finset.prod_pair hij]
    simp only [k, ↓reduceIte, hij.symm, Nat.cast_one]
    rw [gamma_half_ratios.2.1]
    norm_num
  rw [hfun, hsum, hprod, gamma_div_gamma_add_two hn] at h
  rw [h]
  field_simp
  ring

/-- Sixth moment of a single coordinate under the uniform sphere measure $\sigma_n$:
$\mathbb{E}_{x \sim \sigma_n}[x_i^6] = \frac{15}{n(n+2)(n+4)}$. -/
theorem sphere_moment_pow_six {n : ℕ} (i : Fin n) :
    (∫ x, (x : EuclideanSpace ℝ (Fin n)) i ^ 6
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      15 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hn : (0 : ℝ) < (n : ℝ) / 2 := by
    have : 0 < n := i.pos
    positivity
  have h := integral_prod_sq_pow_uniformSphereMeasure (Pi.single i 3)
  have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∏ l : Fin n, ((x : EuclideanSpace ℝ (Fin n)) l ^ 2) ^ (Pi.single i 3 : Fin n → ℕ) l) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (x : EuclideanSpace ℝ (Fin n)) i ^ 6 := by
    ext x
    rw [Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same]
      ring
    · intro l _ hli
      simp [Pi.single_eq_of_ne hli]
    · simp
  have hsum : (∑ l : Fin n, ((Pi.single i 3 : Fin n → ℕ) l : ℝ)) = 3 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      simp [Pi.single_eq_of_ne hli]
    · simp
  have hprod : (∏ l : Fin n,
      Real.Gamma (1 / 2 + ((Pi.single i 3 : Fin n → ℕ) l : ℝ)) / Real.Gamma (1 / 2)) = 15 / 8 := by
    rw [Finset.prod_eq_single i]
    · simpa using gamma_half_ratios.2.2.2
    · intro l _ hli
      simpa [Pi.single_eq_of_ne hli] using gamma_half_ratios.1
    · simp
  rw [hfun, hsum, hprod, gamma_div_gamma_add_three hn] at h
  rw [h]
  field_simp
  ring

/-- Mixed $(4, 2)$ coordinate moment under the uniform sphere measure $\sigma_n$:
$\mathbb{E}_{x \sim \sigma_n}[x_i^4 x_j^2] = \frac{3}{n(n+2)(n+4)}$ for $i \ne j$. -/
theorem sphere_moment_pow_four_mul_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∫ x, (x : EuclideanSpace ℝ (Fin n)) i ^ 4 * (x : EuclideanSpace ℝ (Fin n)) j ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      3 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hn : (0 : ℝ) < (n : ℝ) / 2 := by
    have : 0 < n := i.pos
    positivity
  let k : Fin n → ℕ := fun l ↦ if l = i then 2 else if l = j then 1 else 0
  have h := integral_prod_sq_pow_uniformSphereMeasure k
  have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∏ l : Fin n, ((x : EuclideanSpace ℝ (Fin n)) l ^ 2) ^ k l) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 4 * (x : EuclideanSpace ℝ (Fin n)) j ^ 2 := by
    ext x
    rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [k, hl.1, hl.2])]
    rw [Finset.prod_pair hij]
    simp only [k, ↓reduceIte, hij.symm, pow_one]
    ring
  have hsum : (∑ l : Fin n, (k l : ℝ)) = 3 := by
    rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [k, hl.1, hl.2])]
    rw [Finset.sum_pair hij]
    simp [k, hij.symm]
    norm_num
  have hprod : (∏ l : Fin n, Real.Gamma (1 / 2 + (k l : ℝ)) / Real.Gamma (1 / 2)) = 3 / 8 := by
    rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simpa [k, hl.1, hl.2] using gamma_half_ratios.1)]
    rw [Finset.prod_pair hij]
    simp only [k, ↓reduceIte, hij.symm, Nat.cast_ofNat, Nat.cast_one]
    rw [gamma_half_ratios.2.2.1, gamma_half_ratios.2.1]
    norm_num
  rw [hfun, hsum, hprod, gamma_div_gamma_add_three hn] at h
  rw [h]
  field_simp
  ring

/-- Mixed $(2, 2, 2)$ coordinate moment of three pairwise distinct coordinates under the uniform
sphere measure $\sigma_n$:
$\mathbb{E}_{x \sim \sigma_n}[x_i^2 x_j^2 x_k^2] = \frac{1}{n(n+2)(n+4)}$. -/
theorem sphere_moment_sq_mul_sq_mul_sq {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (∫ x, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) j ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) k ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      1 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hn : (0 : ℝ) < (n : ℝ) / 2 := by
    have : 0 < n := i.pos
    positivity
  let m : Fin n → ℕ := fun l ↦ if l = i then 1 else if l = j then 1 else if l = k then 1 else 0
  have h := integral_prod_sq_pow_uniformSphereMeasure m
  have hik : i ≠ k := hki.symm
  have hnot_jk : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
  have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∏ l : Fin n, ((x : EuclideanSpace ℝ (Fin n)) l ^ 2) ^ m l) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) j ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) k ^ 2 := by
    ext x
    rw [← Finset.prod_subset (s₁ := {i, j, k}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [m, hl.1, hl.2.1, hl.2.2])]
    rw [Finset.prod_insert hnot_jk, Finset.prod_pair hjk]
    simp only [m, ↓reduceIte, hij.symm, hki, hjk.symm, pow_one]
    ring
  have hsum : (∑ l : Fin n, (m l : ℝ)) = 3 := by
    rw [← Finset.sum_subset (s₁ := {i, j, k}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [m, hl.1, hl.2.1, hl.2.2])]
    rw [Finset.sum_insert hnot_jk, Finset.sum_pair hjk]
    simp [m, hij.symm, hki, hjk.symm]
    norm_num
  have hprod : (∏ l : Fin n, Real.Gamma (1 / 2 + (m l : ℝ)) / Real.Gamma (1 / 2)) = 1 / 8 := by
    rw [← Finset.prod_subset (s₁ := {i, j, k}) (Finset.subset_univ _)
      (fun l _ hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simpa [m, hl.1, hl.2.1, hl.2.2] using gamma_half_ratios.1)]
    rw [Finset.prod_insert hnot_jk, Finset.prod_pair hjk]
    simp only [m, ↓reduceIte, hij.symm, hki, hjk.symm, Nat.cast_one]
    rw [gamma_half_ratios.2.1]
    norm_num
  rw [hfun, hsum, hprod, gamma_div_gamma_add_three hn] at h
  rw [h]
  field_simp
  ring

/-- Every continuous real-valued function on the unit sphere is integrable with respect to the
uniform sphere measure. -/
theorem integrable_continuous_sphere {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g) :
    Integrable g (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private theorem sphere_moment_two_general {n : ℕ} (i j : Fin n) :
    (∫ x, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 * (x : EuclideanSpace ℝ (Fin n)) j ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      (1 + if i = j then (2 : ℝ) else 0) / ((n : ℝ) * ((n : ℝ) + 2)) := by
  by_cases hij : i = j
  · subst hij
    have h4 := sphere_moment_pow_four i
    have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (x : EuclideanSpace ℝ (Fin n)) i ^ 4 := by
      ext x
      ring
    rw [hfun, h4]
    norm_num
  · rw [sphere_moment_sq_mul_sq hij]
    simp [hij]

private theorem sphere_moment_three_general {n : ℕ} (i j k : Fin n) :
    (∫ x, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) j ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) k ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      (1 + (if i = j then (2 : ℝ) else 0) + (if i = k then (2 : ℝ) else 0) +
        (if j = k then (2 : ℝ) else 0) + (if i = k ∧ j = k then (8 : ℝ) else 0)) /
      ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hij; subst hik
    have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (x : EuclideanSpace ℝ (Fin n)) i ^ 6 := by
      ext x
      ring
    rw [hfun, sphere_moment_pow_six i]
    norm_num
  · exfalso; exact hjk (hij.symm.trans hik)
  · exfalso; exact hik (hij.trans hjk)
  · subst hij
    have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) k ^ 2) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (x : EuclideanSpace ℝ (Fin n)) i ^ 4 * (x : EuclideanSpace ℝ (Fin n)) k ^ 2 := by
      ext x
      ring
    rw [hfun, sphere_moment_pow_four_mul_sq hik]
    simp [hik]
    ring
  · exfalso; exact hij (hik.trans hjk.symm)
  · subst hik
    have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) j ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (x : EuclideanSpace ℝ (Fin n)) i ^ 4 * (x : EuclideanSpace ℝ (Fin n)) j ^ 2 := by
      ext x
      ring
    rw [hfun, sphere_moment_pow_four_mul_sq hij]
    simp [hij, hjk]
    ring
  · subst hjk
    have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) j ^ 2 *
        (x : EuclideanSpace ℝ (Fin n)) j ^ 2) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (x : EuclideanSpace ℝ (Fin n)) j ^ 4 * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 := by
      ext x
      ring
    rw [hfun, sphere_moment_pow_four_mul_sq (Ne.symm hij)]
    simp [hij]
    ring
  · rw [sphere_moment_sq_mul_sq_mul_sq hij hjk (Ne.symm hik)]
    simp [hij, hik, hjk]

/-- Quadratic moment identity on $S^{n-1}$ for a zero-sum direction vector $h$:
$\mathbb{E}_{x \sim \sigma_n}\bigl[\bigl(\sum_i h_i x_i^2\bigr)^2\bigr]
= \frac{2}{n(n+2)}\|h\|_2^2$. -/
theorem integral_sq_sum_mul_sq_uniformSphereMeasure {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n)) (hh : ∑ i : Fin n, h i = 0) :
    (∫ x, (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      2 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖h‖ ^ 2 := by
  have hexp : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑ i : Fin n, ∑ j : Fin n,
        (h i * h j) * ((x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
          (x : EuclideanSpace ℝ (Fin n)) j ^ 2) := by
    ext x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm : ∀ i j : Fin n,
      Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (h i * h j) * ((x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
          (x : EuclideanSpace ℝ (Fin n)) j ^ 2))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    fun i j ↦ integrable_continuous_sphere (by fun_prop)
  rw [hexp, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hterm _ j), integral_const_mul,
    sphere_moment_two_general]
  have hnorm : ∑ i : Fin n, h i ^ 2 = ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hdouble : (∑ i : Fin n, ∑ j : Fin n,
      (h i * h j) * ((1 + if i = j then (2 : ℝ) else 0) / ((n : ℝ) * ((n : ℝ) + 2)))) =
      (1 / ((n : ℝ) * ((n : ℝ) + 2))) * ((∑ i : Fin n, h i) * (∑ j : Fin n, h j)) +
      (2 / ((n : ℝ) * ((n : ℝ) + 2))) * (∑ i : Fin n, h i ^ 2) := by
    have hsplit : ∀ i j : Fin n,
        (h i * h j) * ((1 + if i = j then (2 : ℝ) else 0) / ((n : ℝ) * ((n : ℝ) + 2))) =
        (1 / ((n : ℝ) * ((n : ℝ) + 2))) * (h i * h j) +
        (2 / ((n : ℝ) * ((n : ℝ) + 2))) * (if i = j then h i ^ 2 else 0) := by
      intro i j
      split_ifs with hij
      · subst hij; ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    · rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
  rw [hdouble, hh, hnorm]
  ring

/-- Cubic moment identity on $S^{n-1}$ for $p \in \Delta_{n-1}$ (`∑ k, p k = 1`) and a zero-sum
direction vector $h$ (`∑ i, h i = 0`):
$\mathbb{E}_{x \sim \sigma_n}\bigl[\bigl(\sum_i h_i x_i^2\bigr)^2 \bigl(\sum_k p_k x_k^2\bigr)\bigr]
= \frac{2\|h\|_2^2 + 8 \sum_k p_k h_k^2}{n(n+2)(n+4)}$. -/
theorem integral_sq_sum_mul_sum_uniformSphereMeasure {n : ℕ}
    (p h : EuclideanSpace ℝ (Fin n)) (hp : ∑ k : Fin n, p k = 1) (hh : ∑ i : Fin n, h i = 0) :
    (∫ x, (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2 *
        (∑ k : Fin n, p k * (x : EuclideanSpace ℝ (Fin n)) k ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      (2 * ‖h‖ ^ 2 + 8 * ∑ k : Fin n, p k * h k ^ 2) /
        ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  let D : ℝ := (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)
  have hexp : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2 *
        (∑ k : Fin n, p k * (x : EuclideanSpace ℝ (Fin n)) k ^ 2)) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (p k * h i * h j) *
          ((x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
            (x : EuclideanSpace ℝ (Fin n)) j ^ 2 *
            (x : EuclideanSpace ℝ (Fin n)) k ^ 2) := by
    ext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm : ∀ k i j : Fin n,
      Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (p k * h i * h j) *
          ((x : EuclideanSpace ℝ (Fin n)) i ^ 2 *
            (x : EuclideanSpace ℝ (Fin n)) j ^ 2 *
            (x : EuclideanSpace ℝ (Fin n)) k ^ 2))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    fun k i j ↦ integrable_continuous_sphere (by fun_prop)
  rw [hexp, integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hterm k i j)]
  simp_rw [integral_finsetSum _ (fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hterm _ i j),
    integral_finsetSum _ (fun j _ ↦ hterm _ _ j),
    integral_const_mul, sphere_moment_three_general]
  have hnorm : ∑ i : Fin n, h i ^ 2 = ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hinner : ∀ k : Fin n,
      (∑ i : Fin n, ∑ j : Fin n,
        (p k * h i * h j) *
          ((1 + (if i = j then (2 : ℝ) else 0) + (if i = k then (2 : ℝ) else 0) +
            (if j = k then (2 : ℝ) else 0) + (if i = k ∧ j = k then (8 : ℝ) else 0)) / D)) =
      (2 * p k * ‖h‖ ^ 2 + 8 * (p k * h k ^ 2)) / D := by
    intro k
    have hsplit : ∀ i j : Fin n,
        (p k * h i * h j) *
          ((1 + (if i = j then (2 : ℝ) else 0) + (if i = k then (2 : ℝ) else 0) +
            (if j = k then (2 : ℝ) else 0) + (if i = k ∧ j = k then (8 : ℝ) else 0)) / D) =
        (p k / D) * (h i * h j) +
        (2 * p k / D) * (if i = j then h i ^ 2 else 0) +
        (2 * p k * h k / D) * ((if i = k then (1 : ℝ) else 0) * h j) +
        (2 * p k * h k / D) * (h i * (if j = k then (1 : ℝ) else 0)) +
        (8 * p k * h k ^ 2 / D) * ((if i = k then (1 : ℝ) else 0) *
          (if j = k then (1 : ℝ) else 0)) := by
      intro i j
      by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hij; subst hik; simp; ring
      · exfalso; exact hjk (hij.symm.trans hik)
      · exfalso; exact hik (hij.trans hjk)
      · subst hij; simp [hik]; ring
      · exfalso; exact hij (hik.trans hjk.symm)
      · subst hik; simp [hij, hjk]; ring
      · subst hjk; simp [hij]; ring
      · simp [hij, hik, hjk]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [hh, mul_zero, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_one, hnorm]
    ring
  change (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (p k * h i * h j) *
        ((1 + (if i = j then (2 : ℝ) else 0) + (if i = k then (2 : ℝ) else 0) +
          (if j = k then (2 : ℝ) else 0) + (if i = k ∧ j = k then (8 : ℝ) else 0)) / D)) =
    (2 * ‖h‖ ^ 2 + 8 * ∑ k : Fin n, p k * h k ^ 2) / D
  simp_rw [hinner, ← Finset.sum_div, Finset.sum_add_distrib]
  have hp_sum : (∑ k : Fin n, 2 * p k * ‖h‖ ^ 2) = 2 * ‖h‖ ^ 2 := by
    calc
      (∑ k : Fin n, 2 * p k * ‖h‖ ^ 2) = 2 * (∑ k : Fin n, p k) * ‖h‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = 2 * ‖h‖ ^ 2 := by rw [hp, mul_one]
  rw [hp_sum, ← Finset.mul_sum]

/-! ### Simplex geometry and sixth-moment simplex bound -/

/-- The standard probability simplex
$\Delta_{n-1} = \{p \in \mathbb{R}^n \colon (\forall i, p_i \ge 0) \wedge \sum_i p_i = 1\}$. -/
def simplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1}

/-- Definitional expansion of `simplex`. -/
theorem simplex_def (n : ℕ) :
    simplex n = {p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1} :=
  rfl

/-- Membership characterization for `simplex`. -/
@[simp, grind =]
theorem mem_simplex_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ simplex n ↔ (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 :=
  Iff.rfl

/-- The simplex $\Delta_{n-1}$ is convex. -/
theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- Each coordinate of $p \in \Delta_{n-1}$ is at most $1$. -/
theorem simplex_coord_le_one {n : ℕ} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ simplex n)
    (i : Fin n) : p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)

/-- Upper bound on the cubic sphere moment for $p \in \Delta_{n-1}$ and zero-sum $h$:
$\mathbb{E}_{x \sim \sigma_n}\bigl[\bigl(\sum_i h_i x_i^2\bigr)^2 \bigl(\sum_k p_k x_k^2\bigr)\bigr]
\le \frac{10}{n(n+2)(n+4)}\|h\|_2^2$. -/
theorem integral_sq_sum_mul_sum_uniformSphereMeasure_le {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ simplex n)
    (h : EuclideanSpace ℝ (Fin n)) (hh : ∑ i : Fin n, h i = 0) :
    (∫ x, (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2 *
        (∑ k : Fin n, p k * (x : EuclideanSpace ℝ (Fin n)) k ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ≤
      10 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) * ‖h‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have h0 := hp.2
    simp at h0
  rw [integral_sq_sum_mul_sum_uniformSphereMeasure p h hp.2 hh]
  have hsum_le : ∑ k : Fin n, p k * h k ^ 2 ≤ ‖h‖ ^ 2 := by
    calc
      ∑ k : Fin n, p k * h k ^ 2 ≤ ∑ k : Fin n, 1 * h k ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (simplex_coord_le_one hp k) (sq_nonneg _)
      _ = ‖h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
  have hD : 0 < (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4) := by positivity
  have hnum : 2 * ‖h‖ ^ 2 + 8 * ∑ k : Fin n, p k * h k ^ 2 ≤ 10 * ‖h‖ ^ 2 := by linarith
  calc
    (2 * ‖h‖ ^ 2 + 8 * ∑ k : Fin n, p k * h k ^ 2) /
        ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) ≤
      (10 * ‖h‖ ^ 2) / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) :=
      div_le_div_of_nonneg_right hnum hD.le
    _ = 10 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4)) * ‖h‖ ^ 2 := by ring

/-- The uniform center $p_\star = (1/n, \dots, 1/n)$ of the simplex $\Delta_{n-1}$. -/
def simplexCenter (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹)

/-- Definitional expansion of `simplexCenter`. -/
theorem simplexCenter_def (n : ℕ) :
    simplexCenter n = WithLp.toLp 2 (fun _ : Fin n ↦ (n : ℝ)⁻¹) :=
  rfl

/-- Coordinate evaluation of `simplexCenter`. -/
@[simp, grind =]
theorem simplexCenter_apply (n : ℕ) (i : Fin n) :
    simplexCenter n i = (n : ℝ)⁻¹ :=
  rfl

/-- For $n \ge 1$, the uniform center $p_\star$ belongs to $\Delta_{n-1}$. -/
theorem simplexCenter_mem_simplex {n : ℕ} (hn : 1 ≤ n) :
    simplexCenter n ∈ simplex n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun _ ↦ by simp, ?_⟩
  simp [hn']

/-- For $n \ge 1$, $\|p_\star\|_2^2 = 1/n$. -/
theorem norm_simplexCenter_sq {n : ℕ} (hn : 1 ≤ n) :
    ‖simplexCenter n‖ ^ 2 = (n : ℝ)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [simplexCenter_apply, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- For $n \ge 1$ and $p \in \Delta_{n-1}$, $\|p - p_\star\|_2^2 = \|p\|_2^2 - \|p_\star\|_2^2$. -/
theorem norm_sub_simplexCenter_sq {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ simplex n) :
    ‖p - simplexCenter n‖ ^ 2 = ‖p‖ ^ 2 - ‖simplexCenter n‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_simplexCenter_sq hn]
  have hinner : ⟪p, simplexCenter n⟫ = (n : ℝ)⁻¹ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, simplexCenter_apply, ← Finset.mul_sum, hp.2, mul_one]
  rw [hinner]
  ring

/-- The relative interior of $\Delta_{n-1}$ is
$\{p \in \Delta_{n-1} \colon \forall i, p_i > 0\}$. -/
theorem relint_simplex (n : ℕ) :
    relint (simplex n) = {p ∈ simplex n | ∀ i, 0 < p i} := by
  ext p
  simp only [mem_relint_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, ε, hε, hsub⟩
    refine ⟨hp, fun i ↦ ?_⟩
    by_contra! hpi
    have hpi0 : p i = 0 := le_antisymm hpi (hp.1 i)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, 0 < p j := by
      by_contra! hall
      have h0 : ∑ k : Fin n, p k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hp.1 k)
      linarith [hp.2]
    have hij : i ≠ j := by
      rintro rfl
      linarith
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hei : ei ∈ simplex n := by
      refine ⟨fun k ↦ by simp [ei, PiLp.single_apply, ite_nonneg], ?_⟩
      simp [ei, PiLp.single_apply]
    have hej : ej ∈ simplex n := by
      refine ⟨fun k ↦ by simp [ej, PiLp.single_apply, ite_nonneg], ?_⟩
      simp [ej, PiLp.single_apply]
    let q : EuclideanSpace ℝ (Fin n) := p + (δ / 2) • (ej - ei)
    have hq_ball : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub_eq : q - p = (δ / 2) • (ej - ei) := add_sub_cancel_left _ _
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      have hnorm_le : ‖ej - ei‖ ≤ 2 :=
        (norm_sub_le ej ei).trans (by simp [ei, ej]; norm_num)
      have hmul_le : (δ / 2) * ‖ej - ei‖ ≤ (δ / 2) * 2 :=
        mul_le_mul_of_nonneg_left hnorm_le (half_pos hδ).le
      have hδ_eq : δ = ε / 2 := rfl
      linarith
    have hq_aff : q ∈ affineSpan ℝ (simplex n) := by
      have hv : ej - ei ∈ (affineSpan ℝ (simplex n)).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (simplex n) hej)
          (subset_affineSpan ℝ (simplex n) hei)
      have hsmul : (δ / 2) • (ej - ei) ∈ (affineSpan ℝ (simplex n)).direction :=
        Submodule.smul_mem _ _ hv
      simpa [q, vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hsmul (subset_affineSpan ℝ (simplex n) hp)
    have hq_mem : q ∈ simplex n := hsub ⟨hq_ball, hq_aff⟩
    have hqi : q i = -(δ / 2) := by
      simp [q, ei, ej, hpi0, hij]
    linarith [hq_mem.1 i]
  · rintro ⟨hp, hpos⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have h0 := hp.2
      simp at h0
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i)
    have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hpos i
    refine ⟨hp, ε, hε, fun q ⟨hq_ball, hq_aff⟩ ↦ ?_⟩
    have haff_sum : ∀ z ∈ affineSpan ℝ (simplex n), ∑ i : Fin n, z i = 1 := by
      let L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
        { toFun := fun z ↦ ∑ i : Fin n, z i
          linear :=
            { toFun := fun z ↦ ∑ i : Fin n, z i
              map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
              map_smul' := fun c u ↦ by simp [Finset.mul_sum] }
          map_vadd' := fun p v ↦ by simp [Finset.sum_add_distrib] }
      have hsub_L : simplex n ⊆ (AffineSubspace.mk' p (LinearMap.ker L.linear) :
          Set (EuclideanSpace ℝ (Fin n))) := by
        intro z hz
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
        change (∑ i : Fin n, (z - p) i) = 0
        simp [Finset.sum_sub_distrib, hz.2, hp.2]
      intro z hz
      have hz' : z ∈ AffineSubspace.mk' p (LinearMap.ker L.linear) :=
        affineSpan_le.mpr hsub_L hz
      rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hz'
      change (∑ i : Fin n, (z - p) i) = 0 at hz'
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hp.2, sub_eq_zero] at hz'
      exact hz'
    refine ⟨fun i ↦ ?_, haff_sum q hq_aff⟩
    have hdist : ‖q - p‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
    have hcoord : |q i - p i| ≤ ‖q - p‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q - p) i
    have hε_le : ε ≤ p i := Finset.inf'_le _ (Finset.mem_univ i)
    linarith [(abs_le.mp (hcoord.trans hdist.le)).1]

/-- Every vector in $\mathrm{span}(\Delta_{n-1} - \Delta_{n-1})$ has coordinate sum zero. -/
theorem sum_eq_zero_of_mem_span_sub_simplex {n : ℕ} {h : EuclideanSpace ℝ (Fin n)}
    (hh : h ∈ Submodule.span ℝ (simplex n - simplex n)) :
    ∑ i : Fin n, h i = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {v | ∑ i : Fin n, v i = 0}
      add_mem' := fun {u v} hu hv ↦ by
        change ∑ i : Fin n, u i = 0 at hu
        change ∑ i : Fin n, v i = 0 at hv
        change ∑ i : Fin n, (u + v) i = 0
        simp [Finset.sum_add_distrib, hu, hv]
      zero_mem' := by simp
      smul_mem' := fun c {u} hu ↦ by
        change ∑ i : Fin n, u i = 0 at hu
        change ∑ i : Fin n, (c • u) i = 0
        simp [← Finset.mul_sum, hu] }
  have hle : Submodule.span ℝ (simplex n - simplex n) ≤ S := by
    rw [Submodule.span_le]
    rintro v ⟨a, ha, b, hb, rfl⟩
    change ∑ i : Fin n, (a - b) i = 0
    simp [Finset.sum_sub_distrib, ha.2, hb.2]
  exact hle hh

end Papers.arxiv_2610_06755
