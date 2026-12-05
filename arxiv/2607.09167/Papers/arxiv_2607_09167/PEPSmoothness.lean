module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiseok Chae, Donghwan Kim, "Understanding
   Schedule-Free Methods in Nonconvex Optimization: Rate Guarantees and Escaping Saddles",
   arXiv:2607.09167 (v1), https://arxiv.org/abs/2607.09167. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Papers.arxiv_2607_09167.Defs
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Performance Estimation Problem (PEP) Smooth Interpolation and Lower-Bound Reformulation

Formalization of Section 6 (`sec:why-xk`) and Appendix H (`sec:pep-experiments`, `pep.tex`) of
Chae and Kim (`arXiv:2607.09167v1`), proved in Lean under standard Lean axioms, covering:

* Drori and Shamir (2020), Theorem 7 (`pep.tex`, lines 6–12): necessary and sufficient
  interpolation conditions for $L$-smooth nonconvex functions on a real Hilbert space, with
  explicit realization via quadratic tilting and the Moreau–Yosida envelope attaining
  $\min_x f(x) = \min_i (f_i - \frac{1}{2L} \|g_i\|^2)$.
* Exactness of the PEP lower-bound constraint $f(x) - \frac{1}{2L} \|\nabla f(x)\|^2 \ge f^*$
  and $L = 1$ rescaling invariance (`pep.tex`, lines 14–27).
* Formalization of the two PEP problems (`\eqref{eqn:pep-xk}` for $\mathbf{x}_k$ and the
  analogous formulation for $\mathbf{y}_k$) and the $2 / ((1 - \beta) T)$ theoretical bound
  under unit initialization suboptimality (`pep.tex`, line 53).
* Compiling counterexamples (`erratum_unsquared_pep_not_necessary` and
  `erratum_unsquared_pep_not_sufficient`) to the un-squared norm term printed in `pep.tex`
  line 8 (`README.md#formalization-notes` Item 2).

## Main declarations

* `IsSmoothInterpTriplet`, `IsConvexTwoSmoothInterpTriplet`,
  `isSmoothInterpTriplet_iff_convexTwoSmooth`: Drori–Shamir $L$-smooth interpolation
  condition and its quadratic-tilt equivalence with convex $2L$-smooth interpolation.
* `isSmoothInterpTriplet_of_hasLipschitzGrad`: necessity of the interpolation condition for
  every $L$-smooth function on a real Hilbert space.
* `drori_shamir_smooth_interpolation`, `drori_shamir_smooth_interpolation_iff`: sufficiency and
  exact global minimum attainment $\min_x f(x) = \min_i (f_i - \frac{1}{2L} \|g_i\|^2)$.
* `pep_lower_bound_of_hasLipschitzGrad_isMinOn`, `pep_lower_bound_iff_on_interpolant`,
  `pep_scale_invariance`: PEP lower-bound constraint equivalence and $L = 1$ rescaling.
* `IsPepFeasibleX`, `IsPepFeasibleY`, `IsPepFeasibleX.toIsPepFeasibleY`,
  `sfgd_unit_subopt_bound_eq`: formalization of the PEP problems in `pep.tex`.
* `IsUnsquaredPepTriplet`, `erratum_unsquared_pep_not_necessary`,
  `erratum_unsquared_pep_not_sufficient`: counterexamples to the un-squared formula in
  `pep.tex` line 8.

## Source correspondence

From `pep.tex` and `main.tex`:
* `pep.tex` Theorem (lines 6–12, citing Drori & Shamir 2020, Theorem 7):
  `IsSmoothInterpTriplet`, `isSmoothInterpTriplet_of_hasLipschitzGrad`,
  `drori_shamir_smooth_interpolation`, `drori_shamir_smooth_interpolation_iff`.
* `pep.tex` lines 14–15, 26, and `\eqref{eqn:pep-xk}` (lines 17–38):
  `pep_lower_bound_of_hasLipschitzGrad_isMinOn`, `pep_lower_bound_iff_on_interpolant`,
  `pep_scale_invariance`, `IsPepFeasibleX`, `IsPepFeasibleY`, `IsPepFeasibleX.toIsPepFeasibleY`.
* `pep.tex` line 53 and `main.tex` `\Cref{sec:why-xk}`: `sfgd_unit_subopt_bound_eq`.
* `pep.tex` line 8 (source erratum): `IsUnsquaredPepTriplet`,
  `erratum_unsquared_pep_not_necessary`, `erratum_unsquared_pep_not_sufficient`.

## Formalization Notes

In `pep.tex` (Appendix H, line 8), the second norm term on the left-hand side of
the $L$-smooth interpolation inequality is printed without its exponent $2$. Without the square,
the inequality is neither necessary (`erratum_unsquared_pep_not_necessary`) nor sufficient
(`erratum_unsquared_pep_not_sufficient`) for $L$-smooth interpolability; restoring the exponent $2$
yields `IsSmoothInterpTriplet`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2607_09167

/-! ### Drori–Shamir $L$-smooth interpolation conditions -/

section InterpConditions

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Drori and Shamir (2020) pairwise interpolation condition for $L$-smoothness: for all $i, j$,
$$\frac{1}{2L} \|g_i - g_j\|^2 - \frac{L}{4} \left\|x_i - x_j - \frac{1}{L}(g_i - g_j)\right\|^2
  \le f_i - f_j - \langle g_j, x_i - x_j \rangle.$$ -/
def IsSmoothInterpTriplet (L : ℝ) (x g : ι → E) (fVal : ι → ℝ) : Prop :=
  ∀ i j : ι,
    (1 / (2 * L)) * ‖g i - g j‖ ^ 2 -
      (L / 4) * ‖x i - x j - (1 / L) • (g i - g j)‖ ^ 2 ≤
      fVal i - fVal j - ⟪g j, x i - x j⟫

/-- Definitional unfolding of `IsSmoothInterpTriplet`. -/
theorem isSmoothInterpTriplet_def (L : ℝ) (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothInterpTriplet L x g fVal =
      (∀ i j : ι,
        (1 / (2 * L)) * ‖g i - g j‖ ^ 2 -
          (L / 4) * ‖x i - x j - (1 / L) • (g i - g j)‖ ^ 2 ≤
          fVal i - fVal j - ⟪g j, x i - x j⟫) := rfl

/-- Characterization of `IsSmoothInterpTriplet`. -/
@[simp, grind =]
theorem isSmoothInterpTriplet_iff {L : ℝ} {x g : ι → E} {fVal : ι → ℝ} :
    IsSmoothInterpTriplet L x g fVal ↔
      ∀ i j : ι,
        (1 / (2 * L)) * ‖g i - g j‖ ^ 2 -
          (L / 4) * ‖x i - x j - (1 / L) • (g i - g j)‖ ^ 2 ≤
          fVal i - fVal j - ⟪g j, x i - x j⟫ := Iff.rfl

/-- Convex $2L$-smooth interpolation condition (Taylor, Hendrickx, and Glineur, 2017) on
quadratically tilted triplets $(x_i, p_i, q_i)$: for all $i, j$,
$$\frac{1}{4L} \|p_i - p_j\|^2 \le q_i - q_j - \langle p_j, x_i - x_j \rangle.$$ -/
def IsConvexTwoSmoothInterpTriplet (L : ℝ) (x p : ι → E) (q : ι → ℝ) : Prop :=
  ∀ i j : ι, (1 / (4 * L)) * ‖p i - p j‖ ^ 2 ≤ q i - q j - ⟪p j, x i - x j⟫

/-- Definitional unfolding of `IsConvexTwoSmoothInterpTriplet`. -/
theorem isConvexTwoSmoothInterpTriplet_def (L : ℝ) (x p : ι → E) (q : ι → ℝ) :
    IsConvexTwoSmoothInterpTriplet L x p q =
      (∀ i j : ι, (1 / (4 * L)) * ‖p i - p j‖ ^ 2 ≤ q i - q j - ⟪p j, x i - x j⟫) := rfl

/-- Characterization of `IsConvexTwoSmoothInterpTriplet`. -/
@[simp, grind =]
theorem isConvexTwoSmoothInterpTriplet_iff {L : ℝ} {x p : ι → E} {q : ι → ℝ} :
    IsConvexTwoSmoothInterpTriplet L x p q ↔
      ∀ i j : ι, (1 / (4 * L)) * ‖p i - p j‖ ^ 2 ≤ q i - q j - ⟪p j, x i - x j⟫ := Iff.rfl

/-- Pointwise algebraic identity relating the $L$-smooth interpolation gap to the quadratically
tilted convex $2L$-smooth interpolation gap under $q(x, f) = f + \frac{L}{2}\|x\|^2$ and
$p(x, g) = g + L x$. -/
theorem smooth_interp_gap_eq_convex_tilt_gap {L : ℝ} (hL : L ≠ 0) (x₁ x₂ g₁ g₂ : E)
    (f₁ f₂ : ℝ) :
    (f₁ - f₂ - ⟪g₂, x₁ - x₂⟫) -
        ((1 / (2 * L)) * ‖g₁ - g₂‖ ^ 2 -
          (L / 4) * ‖x₁ - x₂ - (1 / L) • (g₁ - g₂)‖ ^ 2) =
      ((f₁ + (L / 2) * ‖x₁‖ ^ 2) - (f₂ + (L / 2) * ‖x₂‖ ^ 2) -
          ⟪g₂ + L • x₂, x₁ - x₂⟫) -
        (1 / (4 * L)) * ‖(g₁ + L • x₁) - (g₂ + L • x₂)‖ ^ 2 := by
  have hx12 : ‖x₁ - x₂‖ ^ 2 = ‖x₁‖ ^ 2 - 2 * ⟪x₁, x₂⟫ + ‖x₂‖ ^ 2 :=
    norm_sub_sq_real x₁ x₂
  have h1 : ‖x₁ - x₂ - (1 / L) • (g₁ - g₂)‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 - 2 * (1 / L) * ⟪x₁ - x₂, g₁ - g₂⟫ + (1 / L) ^ 2 * ‖g₁ - g₂‖ ^ 2 := by
    rw [norm_sub_sq_real (x₁ - x₂) ((1 / L) • (g₁ - g₂)), real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hp_eq : (g₁ + L • x₁) - (g₂ + L • x₂) = (g₁ - g₂) + L • (x₁ - x₂) := by module
  have h2 : ‖(g₁ + L • x₁) - (g₂ + L • x₂)‖ ^ 2 =
      ‖g₁ - g₂‖ ^ 2 + 2 * L * ⟪g₁ - g₂, x₁ - x₂⟫ + L ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    rw [hp_eq, norm_add_sq_real (g₁ - g₂) (L • (x₁ - x₂)), real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hinner_p : ⟪g₂ + L • x₂, x₁ - x₂⟫ =
      ⟪g₂, x₁ - x₂⟫ + L * (⟪x₁, x₂⟫ - ‖x₂‖ ^ 2) := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm x₂ x₁]
    ring
  have hcomm : ⟪g₁ - g₂, x₁ - x₂⟫ = ⟪x₁ - x₂, g₁ - g₂⟫ := real_inner_comm _ _
  rw [h1, h2, hinner_p, hcomm, hx12]
  field_simp [hL]
  ring

/-- Equivalence between Drori–Shamir $L$-smooth interpolability and convex $2L$-smooth
interpolability of the quadratically tilted data
$(x_i, g_i + L x_i, f_i + \frac{L}{2}\|x_i\|^2)$. -/
theorem isSmoothInterpTriplet_iff_convexTwoSmooth {L : ℝ} (hL : L ≠ 0) (x g : ι → E)
    (fVal : ι → ℝ) :
    IsSmoothInterpTriplet L x g fVal ↔
      IsConvexTwoSmoothInterpTriplet L x (fun i ↦ g i + L • x i)
        (fun i ↦ fVal i + (L / 2) * ‖x i‖ ^ 2) := by
  refine forall₂_congr fun i j ↦ ?_
  have hid := smooth_interp_gap_eq_convex_tilt_gap hL (x i) (x j) (g i) (g j) (fVal i) (fVal j)
  constructor <;> intro h <;> linarith

end InterpConditions

/-! ### Necessity of the Drori–Shamir condition for $L$-smooth functions -/

section Necessity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma convexOn_add_half_norm_sq_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) :
    ConvexOn ℝ univ (fun x : E ↦ f x + (L / 2) * ‖x‖ ^ 2) := by
  let q : E → ℝ := fun x ↦ f x + (L / 2) * ‖x‖ ^ 2
  let p : E → E := fun x ↦ ∇ f x + L • x
  have hgrad_q : ∀ x : E, HasFDerivAt q (innerSL ℝ (p x)) x := fun x ↦ by
    have hq_norm : HasFDerivAt (fun y : E ↦ (L / 2) * ‖y‖ ^ 2) (innerSL ℝ (L • x)) x :=
      ((HasFDerivAt.norm_sq (hasFDerivAt_id x)).const_mul (L / 2)).congr_fderiv
        (by ext v; simp; ring)
    exact ((hf.hasFDerivAt x).add hq_norm).congr_fderiv (by ext v; simp [p])
  have hsupp : ∀ u v : E, q v + ⟪p v, u - v⟫ ≤ q u := fun u v ↦ by
    have hsand := (abs_le.1 (hf.abs_sub_sub_inner_le v u)).1
    have hnorm : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪v, u - v⟫ - ‖v‖ ^ 2 := by
      have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
      have h2 : ⟪v, u - v⟫ = ⟪u, v⟫ - ‖v‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      linarith
    have hpv : ⟪p v, u - v⟫ = ⟪∇ f v, u - v⟫ + L * ⟪v, u - v⟫ := by
      rw [inner_add_left, real_inner_smul_left]
    rw [hnorm] at hsand
    dsimp only [q]
    ring_nf at hsand ⊢
    linarith
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let w : E := a • u + b • v
  have hwu := hsupp u w
  have hwv := hsupp v w
  have hcomb : a * ⟪p w, u - w⟫ + b * ⟪p w, v - w⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hvec : a • (u - w) + b • (v - w) = 0 := by
      dsimp only [w]
      calc a • (u - (a • u + b • v)) + b • (v - (a • u + b • v))
          = (1 - (a + b)) • (a • u + b • v) := by module
        _ = 0 := by rw [hab, sub_self, zero_smul]
    rw [hvec, inner_zero_right]
  have hmul_u := mul_le_mul_of_nonneg_left hwu ha
  have hmul_v := mul_le_mul_of_nonneg_left hwv hb
  have hsum_ineq : (a + b) * (f w + (L / 2) * ‖w‖ ^ 2) +
      (a * ⟪p w, u - w⟫ + b * ⟪p w, v - w⟫) ≤
      a * (f u + (L / 2) * ‖u‖ ^ 2) + b * (f v + (L / 2) * ‖v‖ ^ 2) := by
    dsimp only [q] at hmul_u hmul_v
    linarith
  rw [hab, one_mul, hcomb, add_zero] at hsum_ineq
  simpa only [smul_eq_mul] using hsum_ineq

/-- Necessity direction of the Drori–Shamir $L$-smooth interpolation theorem: every $L$-smooth
function $f$ on a real Hilbert space ($L > 0$) satisfies `IsSmoothInterpTriplet L` at every family
of points $\{x_i\}_{i \in \iota}$ with $f_i = f(x_i)$ and $g_i = \nabla f(x_i)$. -/
theorem isSmoothInterpTriplet_of_hasLipschitzGrad {ι : Type*} {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (x : ι → E) :
    IsSmoothInterpTriplet L x (fun i ↦ ∇ f (x i)) (fun i ↦ f (x i)) := by
  rw [isSmoothInterpTriplet_iff_convexTwoSmooth hL.ne']
  let q : E → ℝ := fun z ↦ f z + (L / 2) * ‖z‖ ^ 2
  let p : E → E := fun z ↦ ∇ f z + L • z
  have hconv : ConvexOn ℝ univ q := convexOn_add_half_norm_sq_of_hasLipschitzGrad hf
  have hgrad_q : ∀ z : E, HasFDerivAt q (innerSL ℝ (p z)) z := fun z ↦ by
    have hq_norm : HasFDerivAt (fun y : E ↦ (L / 2) * ‖y‖ ^ 2) (innerSL ℝ (L • z)) z :=
      ((HasFDerivAt.norm_sq (hasFDerivAt_id z)).const_mul (L / 2)).congr_fderiv
        (by ext v; simp; ring)
    exact ((hf.hasFDerivAt z).add hq_norm).congr_fderiv (by ext v; simp [p])
  have hlip_p : ∀ u v : E, ‖p u - p v‖ ≤ (2 * L) * ‖u - v‖ := fun u v ↦ by
    have hp_sub : p u - p v = (∇ f u - ∇ f v) + L • (u - v) := by dsimp only [p]; module
    rw [hp_sub]
    calc ‖(∇ f u - ∇ f v) + L • (u - v)‖
        ≤ ‖∇ f u - ∇ f v‖ + ‖L • (u - v)‖ := norm_add_le _ _
      _ ≤ L * ‖u - v‖ + L * ‖u - v‖ :=
          add_le_add (hf.lipschitz u v) (by rw [norm_smul, Real.norm_of_nonneg hL.le])
      _ = (2 * L) * ‖u - v‖ := by ring
  have hsmooth_q : TauCeti.HasLipschitzGrad (2 * L) q p := ⟨by positivity, hgrad_q, hlip_p⟩
  intro i j
  let u := x i
  let v := x j
  let z := u - (1 / (2 * L)) • (p u - p v)
  have hlow := hconv.add_inner_le_of_hasFDerivAt (hgrad_q v) z
  have hupp := hsmooth_q.apply_le_add_inner_add_div_norm_sq u z
  have hzu : z - u = -(1 / (2 * L)) • (p u - p v) := by dsimp only [z]; module
  have hzv : z - v = (u - v) - (1 / (2 * L)) • (p u - p v) := by dsimp only [z]; module
  have hnorm_zu : ‖z - u‖ ^ 2 = (1 / (2 * L)) ^ 2 * ‖p u - p v‖ ^ 2 := by
    rw [hzu, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hin1 : ⟪p v, z - v⟫ =
      ⟪p v, u - v⟫ - (1 / (2 * L)) * ⟪p v, p u - p v⟫ := by
    rw [hzv, inner_sub_right, real_inner_smul_right]
  have hin2 : ⟪p u, z - u⟫ = -(1 / (2 * L)) * ⟪p u, p u - p v⟫ := by
    rw [hzu, neg_smul, inner_neg_right, real_inner_smul_right]; ring
  have hin_diff : ⟪p u, p u - p v⟫ - ⟪p v, p u - p v⟫ = ‖p u - p v‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  change (1 / (4 * L)) * ‖p u - p v‖ ^ 2 ≤ q u - q v - ⟪p v, u - v⟫
  have hcomb : q v + ⟪p v, z - v⟫ ≤ q u + ⟪p u, z - u⟫ + (2 * L) / 2 * ‖z - u‖ ^ 2 :=
    hlow.trans hupp
  rw [hin1, hin2, hnorm_zu] at hcomb
  have hlin : (1 / (2 * L)) * (⟪p u, p u - p v⟫ - ⟪p v, p u - p v⟫) -
      (2 * L) / 2 * ((1 / (2 * L)) ^ 2 * ‖p u - p v‖ ^ 2) ≤ q u - q v - ⟪p v, u - v⟫ := by
    linarith
  rw [hin_diff] at hlin
  have hcoef : (1 / (2 * L)) * ‖p u - p v‖ ^ 2 -
      (2 * L) / 2 * ((1 / (2 * L)) ^ 2 * ‖p u - p v‖ ^ 2) =
      (1 / (4 * L)) * ‖p u - p v‖ ^ 2 := by
    field_simp [hL.ne']; ring
  linarith

end Necessity

/-! ### Sufficiency of the Drori–Shamir condition via Moreau–Yosida regularization -/

section Sufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma continuous_finset_sup'_real {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (F : ι → E → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun y : E ↦ s.sup' hne (fun i ↦ F i y)) :=
  continuous_iff_continuousAt.2 fun _y ↦
    Filter.Tendsto.finset_sup'_nhds_apply hne fun i hi ↦ (hF i hi).continuousAt

omit [CompleteSpace E] in
private lemma convex_real_epigraph_finset_sup' {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (a : ι → E) (b : ι → ℝ) :
    Convex ℝ {q : E × ℝ | ((s.sup' hne (fun j ↦ ⟪a j, q.1⟫ - b j) : ℝ) : EReal) ≤ q.2} := by
  have heq : {q : E × ℝ | ((s.sup' hne (fun j ↦ ⟪a j, q.1⟫ - b j) : ℝ) : EReal) ≤ q.2} =
      ⋂ j ∈ s, {q : E × ℝ | ⟪a j, q.1⟫ - b j ≤ q.2} := by
    ext q
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Finset.sup'_le_iff, mem_iInter]
  rw [heq]
  refine convex_iInter fun j ↦ convex_iInter fun _ ↦ ?_
  intro u hu v hv c₁ c₂ hc₁ hc₂ hsum
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hu hv ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left hu hc₁
  have h2 := mul_le_mul_of_nonneg_left hv hc₂
  linear_combination h1 + h2 + b j * hsum

private lemma hasGradientAt_comp_const_smul {M : E → ℝ} {g : E → E} {c : ℝ} {x : E}
    (hM : HasGradientAt M (g (c • x)) (c • x)) :
    HasGradientAt (fun z : E ↦ M (c • z)) (c • g (c • x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hM ⊢
  have hlin : HasFDerivAt (fun z : E ↦ c • z) (c • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul c
  refine (hM.comp x hlin).congr_fderiv ?_
  ext v
  simp

/-- Sufficiency and exact global minimum attainment of the Drori–Shamir $L$-smooth interpolation
theorem: for $L > 0$, if $\{(x_i, g_i, f_i)\}_{i=0}^T \subset E \times E \times \mathbb{R}$
satisfies `IsSmoothInterpTriplet L x g fVal` on a real Hilbert space $E$, then there exists an
$L$-smooth function $f : E \to \mathbb{R}$ and a global minimizer $x^* \in E$ such that
$f(x_i) = f_i$ and $\nabla f(x_i) = g_i$ for all $i$, and
$$\min_{x \in E} f(x) = f(x^*)
  = \min_{i \in \{0, \dots, T\}} \left(f_i - \frac{1}{2L} \|g_i\|^2\right).$$ -/
theorem drori_shamir_smooth_interpolation {T : ℕ} {L : ℝ} (hL : 0 < L)
    (x g : Fin (T + 1) → E) (fVal : Fin (T + 1) → ℝ)
    (hcond : IsSmoothInterpTriplet L x g fVal) :
    ∃ (f : E → ℝ) (xStar : E),
      TauCeti.HasLipschitzGrad L f (∇ f) ∧
        (∀ i : Fin (T + 1), f (x i) = fVal i ∧ ∇ f (x i) = g i) ∧
        IsMinOn f univ xStar ∧
        f xStar = Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (T + 1) ↦ fVal i - (1 / (2 * L)) * ‖g i‖ ^ 2) := by
  have hconv_cond : IsConvexTwoSmoothInterpTriplet L x (fun i ↦ g i + L • x i)
      (fun i ↦ fVal i + (L / 2) * ‖x i‖ ^ 2) :=
    (isSmoothInterpTriplet_iff_convexTwoSmooth hL.ne' x g fVal).1 hcond
  let p : Fin (T + 1) → E := fun i ↦ g i + L • x i
  let q : Fin (T + 1) → ℝ := fun i ↦ fVal i + (L / 2) * ‖x i‖ ^ 2
  let a : Fin (T + 1) → E := fun i ↦ x i - (1 / (2 * L)) • p i
  let b : Fin (T + 1) → ℝ := fun i ↦ q i - (1 / (4 * L)) * ‖p i‖ ^ 2
  let s : E → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪a j, y⟫ - b j)
  let φ : E → EReal := fun y ↦ (s y : EReal)
  let τ : ℝ≥0 := ⟨2 * L, by positivity⟩
  have hτ : 0 < τ := by change (0 : ℝ) < 2 * L; positivity
  have hτ_val : (τ : ℝ) = 2 * L := rfl
  have hφ_prop : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hφ_conv : Convex ℝ {r : E × ℝ | φ r.1 ≤ r.2} :=
    convex_real_epigraph_finset_sup' Finset.univ Finset.univ_nonempty a b
  have hs_cont : Continuous s :=
    continuous_finset_sup'_real Finset.univ Finset.univ_nonempty
      (fun j y ↦ ⟪a j, y⟫ - b j) fun j _ ↦
      ((continuous_const.inner continuous_id).sub continuous_const)
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp hs_cont).lowerSemicontinuous
  let M : E → ℝ := fun z ↦ (TauCeti.moreauYosida φ τ z).toReal
  let prox : E → E := fun z ↦ VariationalAnalysis.proximalOp φ τ z
  let gradM : E → E := fun z ↦ (2 * L)⁻¹ • (z - prox z)
  let f : E → ℝ := fun z ↦ (L / 2) * ‖z‖ ^ 2 - M ((2 * L) • z)
  have hM_grad : ∀ z : E, HasGradientAt M (gradM z) z := fun z ↦ by
    simpa only [M, gradM, hτ_val] using
      VariationalAnalysis.hasGradientAt_toReal_moreauYosida hφ_prop hφ_conv hφ_lsc hτ z
  have hM_coco : IsCocoercive (2 * L) gradM := by
    have hc := VariationalAnalysis.isCocoercive_gradient_toReal_moreauYosida
      hφ_prop hφ_conv hφ_lsc hτ
    have hge : ∇ M = gradM := funext fun z ↦ (hM_grad z).gradient
    simpa only [M, hτ_val, hge] using hc
  have hf_grad : ∀ z : E, HasGradientAt f (L • z - (2 * L) • gradM ((2 * L) • z)) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y : E ↦ (L / 2) * ‖y‖ ^ 2) (innerSL ℝ (L • z)) z :=
      ((HasFDerivAt.norm_sq (hasFDerivAt_id z)).const_mul (L / 2)).congr_fderiv
        (by ext v; simp; ring)
    have h2 := hasGradientAt_iff_hasFDerivAt.1
      (hasGradientAt_comp_const_smul (hM_grad ((2 * L) • z)))
    refine (h1.sub h2).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hf_grad_eq : ∀ z : E, ∇ f z = L • z - (2 * L) • gradM ((2 * L) • z) := fun z ↦
    (hf_grad z).gradient
  have hf_smooth : TauCeti.HasLipschitzGrad L f (∇ f) := by
    refine ⟨hL.le, fun z ↦ ?_, fun u v ↦ ?_⟩
    · rw [hf_grad_eq z]; exact (hf_grad z).hasFDerivAt
    · let wu := (2 * L) • gradM ((2 * L) • u)
      let wv := (2 * L) • gradM ((2 * L) • v)
      have hcoco_uv := (isCocoercive_iff.1 hM_coco) ((2 * L) • u) ((2 * L) • v)
      have hwu_sub : wu - wv = (2 * L) • (gradM ((2 * L) • u) - gradM ((2 * L) • v)) := by
        dsimp only [wu, wv]; module
      have h2L_sub : (2 * L) • u - (2 * L) • v = (2 * L) • (u - v) := by module
      rw [h2L_sub, real_inner_smul_right] at hcoco_uv
      have hnorm_w : ‖wu - wv‖ ^ 2 =
          (2 * L) ^ 2 * ‖gradM ((2 * L) • u) - gradM ((2 * L) • v)‖ ^ 2 := by
        rw [hwu_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hin_w : ⟪wu - wv, u - v⟫ =
          (2 * L) * ⟪gradM ((2 * L) • u) - gradM ((2 * L) • v), u - v⟫ := by
        rw [hwu_sub, real_inner_smul_left]
      have hw_ineq : ‖wu - wv‖ ^ 2 ≤ 2 * L * ⟪wu - wv, u - v⟫ := by
        nlinarith [hL]
      have hdiff_eq : ∇ f u - ∇ f v = L • (u - v) - (wu - wv) := by
        rw [hf_grad_eq u, hf_grad_eq v]; dsimp only [wu, wv]; module
      have hsq_le : ‖∇ f u - ∇ f v‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 := by
        rw [hdiff_eq, norm_sub_sq_real (L • (u - v)) (wu - wv), real_inner_smul_left,
          norm_smul, Real.norm_of_nonneg hL.le, mul_pow, real_inner_comm (wu - wv) (u - v)]
        linarith
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  have hs_branch_eq : ∀ j : Fin (T + 1), ∀ y : E,
      ⟪a j, y⟫ - b j + (1 / (4 * L)) * ‖y‖ ^ 2 =
        ⟪x j, y⟫ - q j + (1 / (4 * L)) * ‖y - p j‖ ^ 2 := fun j y ↦ by
    have hnorm : ‖y - p j‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, p j⟫ + ‖p j‖ ^ 2 := norm_sub_sq_real y (p j)
    have haj : ⟪a j, y⟫ = ⟪x j, y⟫ - (1 / (2 * L)) * ⟪p j, y⟫ := by
      dsimp only [a]; rw [inner_sub_left, real_inner_smul_left]
    have hcomm : ⟪y, p j⟫ = ⟪p j, y⟫ := (real_inner_comm y (p j)).symm
    dsimp only [b]
    rw [haj, hnorm, hcomm]
    field_simp [hL.ne']; ring
  have hs_at_p : ∀ i : Fin (T + 1), s (p i) = ⟪x i, p i⟫ - q i - (1 / (4 * L)) * ‖p i‖ ^ 2 := by
    intro i
    have hle : s (p i) ≤ ⟪x i, p i⟫ - q i - (1 / (4 * L)) * ‖p i‖ ^ 2 := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hb := hs_branch_eq j (p i)
      have hconv_ji := hconv_cond j i
      dsimp only [p, q] at hconv_ji hb ⊢
      rw [norm_sub_rev (g j + L • x j) (g i + L • x i)] at hconv_ji
      have hin_sym : ⟪g i + L • x i, x j - x i⟫ =
          -(⟪x i, g i + L • x i⟫ - ⟪x j, g i + L • x i⟫) := by
        rw [inner_sub_right, real_inner_comm (g i + L • x i) (x i),
          real_inner_comm (g i + L • x i) (x j)]; ring
      linarith
    have hge : ⟪x i, p i⟫ - q i - (1 / (4 * L)) * ‖p i‖ ^ 2 ≤ s (p i) := by
      have hmem := Finset.le_sup' (fun j : Fin (T + 1) ↦ ⟪a j, p i⟫ - b j) (Finset.mem_univ i)
      have hb := hs_branch_eq i (p i)
      rw [sub_self, norm_zero] at hb
      linarith
    exact le_antisymm hle hge
  have hprox_at_x : ∀ i : Fin (T + 1), prox ((2 * L) • x i) = p i := fun i ↦ by
    dsimp only [prox]
    rw [eq_comm,
      VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ_prop hφ_conv hφ_lsc hτ]
    dsimp only [φ]
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, hτ_val, hs_at_p i]
    have hmem := Finset.le_sup' (fun j : Fin (T + 1) ↦ ⟪a j, z⟫ - b j) (Finset.mem_univ i)
    have hbz := hs_branch_eq i z
    have hsz : ⟪x i, z⟫ - q i + (1 / (4 * L)) * ‖z - p i‖ ^ 2 - (1 / (4 * L)) * ‖z‖ ^ 2 ≤ s z := by
      linarith
    have hnorm : ‖z - p i‖ ^ 2 - ‖z‖ ^ 2 + ‖p i‖ ^ 2 = -2 * ⟪p i, z - p i⟫ := by
      have h1 : ‖z - p i‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, p i⟫ + ‖p i‖ ^ 2 := norm_sub_sq_real z (p i)
      have h2 : ⟪p i, z - p i⟫ = ⟪z, p i⟫ - ‖p i‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      linarith
    have hin_step : ⟪z - p i, (2 * L)⁻¹ • ((2 * L) • x i - p i)⟫ =
        ⟪x i, z - p i⟫ - (1 / (2 * L)) * ⟪p i, z - p i⟫ := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_comm (z - p i) (x i), real_inner_comm (z - p i) (p i)]
      field_simp [hL.ne']
    have hxi_split : ⟪x i, z⟫ - ⟪x i, p i⟫ = ⟪x i, z - p i⟫ := by
      rw [inner_sub_right]
    rw [hin_step]
    have hdiff : (⟪x i, z⟫ - q i + (1 / (4 * L)) * ‖z - p i‖ ^ 2 - (1 / (4 * L)) * ‖z‖ ^ 2) -
        (⟪x i, p i⟫ - q i - (1 / (4 * L)) * ‖p i‖ ^ 2) =
        ⟪x i, z - p i⟫ - (1 / (2 * L)) * ⟪p i, z - p i⟫ := by
      have hpart : (1 / (4 * L)) * ‖z - p i‖ ^ 2 - (1 / (4 * L)) * ‖z‖ ^ 2 +
          (1 / (4 * L)) * ‖p i‖ ^ 2 =
          (1 / (4 * L)) * (‖z - p i‖ ^ 2 - ‖z‖ ^ 2 + ‖p i‖ ^ 2) := by ring
      rw [← hxi_split]
      linear_combination hpart + (1 / (4 * L)) * hnorm
    linarith
  have hinterp : ∀ i : Fin (T + 1), f (x i) = fVal i ∧ ∇ f (x i) = g i := fun i ↦ by
    constructor
    · have hM_xi := VariationalAnalysis.toReal_moreauYosida_eq hφ_prop hφ_conv hφ_lsc hτ
        ((2 * L) • x i)
      change M ((2 * L) • x i) = s (prox ((2 * L) • x i)) +
        ‖(2 * L) • x i - prox ((2 * L) • x i)‖ ^ 2 / (2 * (τ : ℝ)) at hM_xi
      rw [hprox_at_x i, hs_at_p i, hτ_val] at hM_xi
      have hnorm : ‖(2 * L) • x i - p i‖ ^ 2 =
          (2 * L) ^ 2 * ‖x i‖ ^ 2 - 2 * (2 * L) * ⟪x i, p i⟫ + ‖p i‖ ^ 2 := by
        rw [norm_sub_sq_real ((2 * L) • x i) (p i), norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, real_inner_smul_left]
        ring
      rw [hnorm] at hM_xi
      dsimp only [f, q] at hM_xi ⊢
      have h_alg : (L / 2) * ‖x i‖ ^ 2 -
          (⟪x i, p i⟫ - (fVal i + (L / 2) * ‖x i‖ ^ 2) - (1 / (4 * L)) * ‖p i‖ ^ 2 +
            ((2 * L) ^ 2 * ‖x i‖ ^ 2 - 2 * (2 * L) * ⟪x i, p i⟫ + ‖p i‖ ^ 2) /
              (2 * (2 * L))) = fVal i := by
        field_simp [hL.ne']; ring
      linarith
    · rw [hf_grad_eq (x i)]
      dsimp only [gradM]
      rw [hprox_at_x i, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      dsimp only [p]
      module
  let valFn : Fin (T + 1) → ℝ := fun i ↦ fVal i - (1 / (2 * L)) * ‖g i‖ ^ 2
  let minVal : ℝ := Finset.univ.inf' Finset.univ_nonempty valFn
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty valFn
  let xStar : E := x iStar - (1 / L) • g iStar
  have hlower_all : ∀ z : E, minVal ≤ f z := fun z ↦ by
    have hM_le_ereal :=
      TauCeti.moreauYosida_le φ τ (x := (2 * L) • z) (y := L • z) (edist_ne_top _ _)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ ((2 * L) • z) (L • z), dist_eq_norm]
      at hM_le_ereal
    have hM_le : M ((2 * L) • z) ≤ s (L • z) + ‖(2 * L) • z - L • z‖ ^ 2 / (2 * (τ : ℝ)) := by
      have hto := EReal.toReal_le_toReal hM_le_ereal
        (VariationalAnalysis.moreauYosida_ne_bot hφ_prop hφ_conv hφ_lsc hτ ((2 * L) • z))
        (EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _))
      simpa only [M, φ, ← EReal.coe_add, EReal.toReal_coe] using hto
    have hdist_Lz : ‖(2 * L) • z - L • z‖ ^ 2 = L ^ 2 * ‖z‖ ^ 2 := by
      have hsub : (2 * L) • z - L • z = L • z := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
    rw [hdist_Lz, hτ_val] at hM_le
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (T + 1) ↦ ⟪a j, L • z⟫ - b j)
    have hmin_le_j : minVal ≤ valFn j := Finset.inf'_le valFn (Finset.mem_univ j)
    have hquad_j : valFn j ≤ (L / 4) * ‖z‖ ^ 2 - (⟪a j, L • z⟫ - b j) := by
      have hid_j : ((L / 4) * ‖z‖ ^ 2 - (⟪a j, L • z⟫ - b j)) - valFn j =
          (L / 4) * ‖z - (x j - (1 / L) • g j)‖ ^ 2 := by
        have haj_Lz : ⟪a j, L • z⟫ = L * ⟪x j, z⟫ - (1 / 2) * (⟪g j, z⟫ + L * ⟪x j, z⟫) := by
          simp only [a, p, inner_sub_left, inner_add_left, real_inner_smul_left,
            real_inner_smul_right]
          field_simp [hL.ne']
        have hpj_sq : ‖p j‖ ^ 2 = ‖g j‖ ^ 2 + 2 * L * ⟪g j, x j⟫ + L ^ 2 * ‖x j‖ ^ 2 := by
          dsimp only [p]
          rw [norm_add_sq_real (g j) (L • x j), real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg hL.le, mul_pow]
          ring
        have hstep1 : ‖z - (x j - (1 / L) • g j)‖ ^ 2 =
            ‖z‖ ^ 2 - 2 * ⟪z, x j - (1 / L) • g j⟫ + ‖x j - (1 / L) • g j‖ ^ 2 :=
          norm_sub_sq_real z (x j - (1 / L) • g j)
        have hstep2 : ‖x j - (1 / L) • g j‖ ^ 2 =
            ‖x j‖ ^ 2 - 2 * (1 / L) * ⟪x j, g j⟫ + (1 / L) ^ 2 * ‖g j‖ ^ 2 := by
          rw [norm_sub_sq_real (x j) ((1 / L) • g j), real_inner_smul_right, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        have hstep3 : ⟪z, x j - (1 / L) • g j⟫ = ⟪x j, z⟫ - (1 / L) * ⟪g j, z⟫ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_comm z (x j),
            real_inner_comm z (g j)]
        have hcomm_gx : ⟪g j, x j⟫ = ⟪x j, g j⟫ := real_inner_comm _ _
        dsimp only [valFn, b, q]
        rw [haj_Lz, hpj_sq, hstep1, hstep2, hstep3, hcomm_gx]
        field_simp [hL.ne']; ring
      have hnonneg : 0 ≤ (L / 4) * ‖z - (x j - (1 / L) • g j)‖ ^ 2 := by positivity
      linarith
    have hs_eq : s (L • z) = ⟪a j, L • z⟫ - b j := hj
    dsimp only [f]
    rw [hs_eq] at hM_le
    have hdiv_L : L ^ 2 * ‖z‖ ^ 2 / (2 * (2 * L)) = (L / 4) * ‖z‖ ^ 2 := by
      field_simp [hL.ne']; ring
    linarith
  have hupper_xStar : f xStar ≤ minVal := by
    let pStar := prox ((2 * L) • xStar)
    have hM_xStar := VariationalAnalysis.toReal_moreauYosida_eq hφ_prop hφ_conv hφ_lsc hτ
      ((2 * L) • xStar)
    change M ((2 * L) • xStar) = s pStar +
      ‖(2 * L) • xStar - pStar‖ ^ 2 / (2 * (τ : ℝ)) at hM_xStar
    have hs_ge : ⟪a iStar, pStar⟫ - b iStar ≤ s pStar :=
      Finset.le_sup' (fun j : Fin (T + 1) ↦ ⟪a j, pStar⟫ - b j) (Finset.mem_univ iStar)
    have ha_eq : a iStar = (1 / 2 : ℝ) • xStar := by
      dsimp only [a, p, xStar]
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have h1 : (1 / (2 * L)) * L = 1 / 2 := by field_simp [hL.ne']
      have h2 : (1 / 2 : ℝ) * (1 / L) = 1 / (2 * L) := by ring
      rw [h1, h2]; module
    have hb_eq : b iStar - (L / 4) * ‖xStar‖ ^ 2 = valFn iStar := by
      have hp_sq : ‖p iStar‖ ^ 2 =
          ‖g iStar‖ ^ 2 + 2 * L * ⟪g iStar, x iStar⟫ + L ^ 2 * ‖x iStar‖ ^ 2 := by
        dsimp only [p]
        rw [norm_add_sq_real (g iStar) (L • x iStar), real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hL.le, mul_pow]
        ring
      have hxStar_sq : ‖xStar‖ ^ 2 =
          ‖x iStar‖ ^ 2 - 2 * (1 / L) * ⟪x iStar, g iStar⟫ + (1 / L) ^ 2 * ‖g iStar‖ ^ 2 := by
        dsimp only [xStar]
        rw [norm_sub_sq_real (x iStar) ((1 / L) • g iStar), real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by positivity), mul_pow]
        ring
      have hcomm : ⟪g iStar, x iStar⟫ = ⟪x iStar, g iStar⟫ := real_inner_comm _ _
      dsimp only [b, q, valFn]
      rw [hp_sq, hxStar_sq, hcomm]
      field_simp [hL.ne']; ring
    have hnorm_pStar : ‖(2 * L) • xStar - pStar‖ ^ 2 =
        (2 * L) ^ 2 * ‖xStar‖ ^ 2 - 2 * (2 * L) * ⟪xStar, pStar⟫ + ‖pStar‖ ^ 2 := by
      rw [norm_sub_sq_real ((2 * L) • xStar) pStar, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow, real_inner_smul_left]
      ring
    have hnorm_diff : ‖pStar - L • xStar‖ ^ 2 =
        ‖pStar‖ ^ 2 - 2 * L * ⟪pStar, xStar⟫ + L ^ 2 * ‖xStar‖ ^ 2 := by
      rw [norm_sub_sq_real pStar (L • xStar), real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hL.le, mul_pow]
      ring
    have ha_inner : ⟪a iStar, pStar⟫ = (1 / 2) * ⟪xStar, pStar⟫ := by
      rw [ha_eq, real_inner_smul_left]
    have hcomm_xp : ⟪pStar, xStar⟫ = ⟪xStar, pStar⟫ := real_inner_comm _ _
    have hM_bound : (1 / 2) * ⟪xStar, pStar⟫ - b iStar +
        ((2 * L) ^ 2 * ‖xStar‖ ^ 2 - 2 * (2 * L) * ⟪xStar, pStar⟫ + ‖pStar‖ ^ 2) /
          (2 * (2 * L)) ≤ M ((2 * L) • xStar) := by
      rw [hM_xStar, hτ_val, hnorm_pStar]
      linarith [hs_ge, ha_inner]
    have hf_le_quad : f xStar ≤ (b iStar - (L / 4) * ‖xStar‖ ^ 2) -
        (1 / (4 * L)) * ‖pStar - L • xStar‖ ^ 2 := by
      dsimp only [f]
      rw [hnorm_diff, hcomm_xp]
      have h_id : (L / 2) * ‖xStar‖ ^ 2 - ((1 / 2) * ⟪xStar, pStar⟫ - b iStar +
          ((2 * L) ^ 2 * ‖xStar‖ ^ 2 - 2 * (2 * L) * ⟪xStar, pStar⟫ + ‖pStar‖ ^ 2) /
            (2 * (2 * L))) =
          (b iStar - (L / 4) * ‖xStar‖ ^ 2) -
            (1 / (4 * L)) * (‖pStar‖ ^ 2 - 2 * L * ⟪xStar, pStar⟫ + L ^ 2 * ‖xStar‖ ^ 2) := by
        field_simp [hL.ne']; ring
      linarith
    have hnonneg : 0 ≤ (1 / (4 * L)) * ‖pStar - L • xStar‖ ^ 2 := by positivity
    rw [hb_eq, ← hiStar] at hf_le_quad
    linarith
  have hf_xStar : f xStar = minVal := le_antisymm hupper_xStar (hlower_all xStar)
  exact ⟨f, xStar, hf_smooth, hinterp, isMinOn_univ_iff.2 fun z ↦ hf_xStar ▸ hlower_all z, hf_xStar⟩

/-- Exact characterization of $L$-smooth interpolability: for $L > 0$, triplets
$\{(x_i, g_i, f_i)\}_{i=0}^T$ on a real Hilbert space admit an $L$-smooth interpolant $f$ if and
only if `IsSmoothInterpTriplet L x g fVal` holds. -/
theorem drori_shamir_smooth_interpolation_iff {T : ℕ} {L : ℝ} (hL : 0 < L)
    (x g : Fin (T + 1) → E) (fVal : Fin (T + 1) → ℝ) :
    (∃ f : E → ℝ, TauCeti.HasLipschitzGrad L f (∇ f) ∧
        ∀ i : Fin (T + 1), f (x i) = fVal i ∧ ∇ f (x i) = g i) ↔
      IsSmoothInterpTriplet L x g fVal := by
  refine ⟨?_, fun hcond ↦ ?_⟩
  · rintro ⟨f, hf, hinterp⟩ i j
    have hnec := isSmoothInterpTriplet_of_hasLipschitzGrad hL hf x i j
    dsimp only [IsSmoothInterpTriplet] at hnec
    rw [(hinterp i).1, (hinterp i).2, (hinterp j).1, (hinterp j).2] at hnec
    exact hnec
  · obtain ⟨f, _, hf, hinterp, _, _⟩ := drori_shamir_smooth_interpolation hL x g fVal hcond
    exact ⟨f, hf, hinterp⟩

end Sufficiency

/-! ### PEP lower-bound reformulation, rescaling, and feasible sets -/

section PepLowerBoundIff

variable {E : Type*} [NormedAddCommGroup E]

/-- Exactness of the PEP lower-bound constraint on a Drori–Shamir interpolant: if $f$ attains its
global minimum at $x^*$ with $f(x^*) = \min_i (f_i - \frac{1}{2L} \|g_i\|^2)$, then
$f(x^*) \ge f^*$ holds if and only if $f_i - \frac{1}{2L} \|g_i\|^2 \ge f^*$ for every
$i \in \{0, \dots, T\}$. -/
theorem pep_lower_bound_iff_on_interpolant {T : ℕ} {L fStar : ℝ}
    (g : Fin (T + 1) → E) (fVal : Fin (T + 1) → ℝ) {f : E → ℝ} {xStar : E}
    (hf_min : f xStar = Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (T + 1) ↦ fVal i - (1 / (2 * L)) * ‖g i‖ ^ 2)) :
    fStar ≤ f xStar ↔ ∀ i : Fin (T + 1), fStar ≤ fVal i - (1 / (2 * L)) * ‖g i‖ ^ 2 := by
  rw [hf_min, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

end PepLowerBoundIff

section PepFormulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Necessity of the strengthened PEP lower-bound constraint: for any $L$-smooth function $f$
($L > 0$) attaining a global minimum $f(x^*) \ge f^*$, every $x \in E$ satisfies
$$f(x) - \frac{1}{2L} \|\nabla f(x)\|^2 \ge f^*.$$ -/
theorem pep_lower_bound_of_hasLipschitzGrad_isMinOn {L fStar : ℝ} (hL : 0 < L)
    {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (∇ f)) {xStar : E}
    (hmin : IsMinOn f univ xStar) (hbound : fStar ≤ f xStar) (x : E) :
    fStar ≤ f x - (1 / (2 * L)) * ‖∇ f x‖ ^ 2 := by
  have hgrad := hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin x
  have hdiv : (1 / (2 * L)) * ‖∇ f x‖ ^ 2 ≤ f x - f xStar := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Unit-smoothness rescaling invariance: if $f$ is $L$-smooth with $L > 0$, then $L^{-1} f$ is
$1$-smooth. -/
theorem pep_scale_invariance {L : ℝ} (hL : 0 < L) {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) :
    TauCeti.HasLipschitzGrad 1 (fun x ↦ L⁻¹ * f x) (∇ (fun x ↦ L⁻¹ * f x)) := by
  have hfun : (fun x : E ↦ L⁻¹ * f x) = L⁻¹ • f := rfl
  have hgrad_eq : ∀ x : E, ∇ (fun z : E ↦ L⁻¹ * f z) x = L⁻¹ • ∇ f x := fun x ↦ by
    rw [hfun, TauCeti.gradient_const_smul, RCLike.conj_to_real]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hgrad_eq x]
    have hd := (hf.hasFDerivAt x).const_smul L⁻¹
    refine hd.congr_fderiv ?_
    ext v
    simp
  · rw [hgrad_eq x, hgrad_eq y, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
    calc L⁻¹ * ‖∇ f x - ∇ f y‖ ≤ L⁻¹ * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hf.lipschitz x y) (inv_nonneg.2 hL.le)
      _ = 1 * ‖x - y‖ := by field_simp [hL.ne']

/-- Feasible set of the Performance Estimation Problem for the evaluation iterates $\mathbf{x}_k$
under unit smoothness $L = 1$, learning rate $\gamma = 1$, no warmup ($c_{k+1} = \frac{1}{k+1}$),
and initial suboptimality $f(\mathbf{x}_0) - f^* \le 1$. -/
def IsPepFeasibleX (β fStar : ℝ) (T : ℕ) (f : E → ℝ) (x₀ : E) : Prop :=
  TauCeti.HasLipschitzGrad 1 f (∇ f) ∧
    f x₀ - fStar ≤ 1 ∧
    (∀ k : ℕ, k ≤ T →
      fStar ≤ f (sfgdX f x₀ β (fun _ ↦ 1) (defazioAvgRate (fun _ ↦ 1)) k) -
        (1 / 2) * ‖∇ f (sfgdX f x₀ β (fun _ ↦ 1) (defazioAvgRate (fun _ ↦ 1)) k)‖ ^ 2) ∧
    (∀ k : ℕ, k < T →
      fStar ≤ f (sfgdY f x₀ β (fun _ ↦ 1) (defazioAvgRate (fun _ ↦ 1)) k) -
        (1 / 2) * ‖∇ f (sfgdY f x₀ β (fun _ ↦ 1) (defazioAvgRate (fun _ ↦ 1)) k)‖ ^ 2)

/-- Feasible set of the Performance Estimation Problem for the gradient-location iterates
$\mathbf{y}_k$, omitting the lower-bound constraints at $\mathbf{x}_k$. -/
def IsPepFeasibleY (β fStar : ℝ) (T : ℕ) (f : E → ℝ) (x₀ : E) : Prop :=
  TauCeti.HasLipschitzGrad 1 f (∇ f) ∧
    f x₀ - fStar ≤ 1 ∧
    (∀ k : ℕ, k < T →
      fStar ≤ f (sfgdY f x₀ β (fun _ ↦ 1) (defazioAvgRate (fun _ ↦ 1)) k) -
        (1 / 2) * ‖∇ f (sfgdY f x₀ β (fun _ ↦ 1) (defazioAvgRate (fun _ ↦ 1)) k)‖ ^ 2)

/-- Every feasible instance of the evaluation-iterate PEP problem is also feasible for the
gradient-location PEP problem. -/
theorem IsPepFeasibleX.toIsPepFeasibleY {β fStar : ℝ} {T : ℕ} {f : E → ℝ} {x₀ : E}
    (h : IsPepFeasibleX β fStar T f x₀) : IsPepFeasibleY β fStar T f x₀ :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Simplification of the `SF-GD` theoretical upper bound when $L = 1$, $\gamma = 1$,
$\mathrm{T}_{\mathrm{w}} = 1$ ($\eta_{\mathrm{w}} = 0$), and $f(\mathbf{x}_0) - f^* \le 1$:
$$\frac{2 (f(\mathbf{x}_0) - f^*)}{\gamma (1 - \beta)(1 - \eta_{\mathrm{w}}) T}
  \le \frac{2}{(1 - \beta) T}.$$ -/
theorem sfgd_unit_subopt_bound_eq {β f₀ fStar : ℝ} {T : ℕ} (hβ : β < 1) (hT : 0 < T)
    (hsub : f₀ - fStar ≤ 1) :
    (2 * (f₀ - fStar)) / ((1 : ℝ) * (1 - β) * (1 - warmupRatio 1 T) * T) ≤
      2 / ((1 - β) * T) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ
  have hTr : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hden : 0 < (1 - β) * T := mul_pos h1β hTr
  have hEq : (1 : ℝ) * (1 - β) * (1 - warmupRatio 1 T) * T = (1 - β) * T := by
    calc
      (1 : ℝ) * (1 - β) * (1 - warmupRatio 1 T) * T
          = (1 - β) * ((1 - warmupRatio 1 T) * T) := by ring
      _ = (1 - β) * ((T : ℝ) - (1 : ℕ) + 1) := by rw [one_sub_warmupRatio_mul hT]
      _ = (1 - β) * T := by push_cast; ring
  rw [hEq]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

end PepFormulation

/-! ### Source erratum: counterexamples to the un-squared formula -/

section ErratumCounterexamples

/-- Pairwise inequality obtained when the second norm term
$\|\mathbf{x}_i - \mathbf{x}_j - \frac{1}{L}(\mathbf{g}_i - \mathbf{g}_j)\|$ is written without its
square exponent $2$. -/
def IsUnsquaredPepTriplet {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (x g : ι → E) (fVal : ι → ℝ) : Prop :=
  ∀ i j : ι,
    (1 / (2 * L)) * ‖g i - g j‖ ^ 2 -
      (L / 4) * ‖x i - x j - (1 / L) • (g i - g j)‖ ≤
      fVal i - fVal j - ⟪g j, x i - x j⟫

/-- Failure of necessity for the un-squared inequality: the $1$-smooth function
$f(x) = -\frac{1}{2} x^2$ on $\mathbb{R}$ fails `IsUnsquaredPepTriplet 1` at $x_0 = 0, x_1 = 2$
(where the inequality evaluates to $1 \le -2$). -/
theorem erratum_unsquared_pep_not_necessary :
    let f : ℝ → ℝ := fun x ↦ -(1 / 2) * x ^ 2
    let x : Fin 2 → ℝ := ![0, 2]
    TauCeti.HasLipschitzGrad 1 f (∇ f) ∧
      ¬ IsUnsquaredPepTriplet 1 x (fun i ↦ ∇ f (x i)) (fun i ↦ f (x i)) := by
  intro f x
  have hgrad : ∀ z : ℝ, HasGradientAt f (-z) z := fun z ↦ by
    have hq := TauCeti.hasGradientAt_mul_norm_sq_add (E := ℝ) (-1) 0 z
    have hfun : (fun y : ℝ ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = f := by
      ext y; simp only [f, Real.norm_eq_abs, sq_abs, add_zero]; ring
    rw [hfun, neg_one_smul] at hq
    exact hq
  have hgrad_eq : ∀ z : ℝ, ∇ f z = -z := fun z ↦ (hgrad z).gradient
  refine ⟨⟨zero_le_one, fun z ↦ ?_, fun u v ↦ ?_⟩, fun hcond ↦ ?_⟩
  · rw [hgrad_eq z]; exact (hgrad z).hasFDerivAt
  · rw [hgrad_eq u, hgrad_eq v, neg_sub_neg, norm_sub_rev, one_mul]
  · have h01 := hcond 0 1
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, hgrad_eq, f, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at h01
    norm_num at h01

/-- Failure of sufficiency for the un-squared inequality: the triplets $(x_0, g_0, f_0) = (0, 0, 0)$
and $(x_1, g_1, f_1) = (1/10, 1/5, 0)$ on $\mathbb{R}$ satisfy `IsUnsquaredPepTriplet 1`, yet no
$1$-smooth function $f : \mathbb{R} \to \mathbb{R}$ interpolates them. -/
theorem erratum_unsquared_pep_not_sufficient :
    let x : Fin 2 → ℝ := ![0, 1 / 10]
    let g : Fin 2 → ℝ := ![0, 1 / 5]
    let fVal : Fin 2 → ℝ := ![0, 0]
    IsUnsquaredPepTriplet 1 x g fVal ∧
      ¬ ∃ f : ℝ → ℝ, TauCeti.HasLipschitzGrad 1 f (∇ f) ∧
        ∀ i : Fin 2, f (x i) = fVal i ∧ ∇ f (x i) = g i := by
  intro x g fVal
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [x, g, fVal, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] <;>
      norm_num
  · rintro ⟨f, hf, hinterp⟩
    have h0 := hinterp 0
    have h1 := hinterp 1
    simp only [x, g, fVal, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hdesc := hf.apply_le_add_inner_add_div_norm_sq (1 / 10) 0
    rw [h0.1, h1.1, h1.2] at hdesc
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at hdesc
    norm_num at hdesc

end ErratumCounterexamples

end Papers.arxiv_2607_09167
