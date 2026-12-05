module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676,
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2602_12676.NeumannOperators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Second-Order Spatial Consistency of the Homogeneous-Neumann Finite-Difference Laplacian

In Lean with standard Lean axioms, this module proves sharp second-order $O(h^2)$ spatial Taylor
consistency bounds for `neumannFDLaplacian` against the continuum Laplacian `Laplacian.laplacian`
on the $d$-dimensional unit hypercube $[0, 1]^d$:
* $(M_4 / 12) h^2$ pointwise error for the centered 1D second difference on $C^4$ curves;
* $(d M_4 / 12) h^2$ interior cell error on every strictly interior grid cell;
* $(d M_4 / 12) h^2$ global uniform error across all grid cells (including boundary cells) for
  $C^4$ vector fields satisfying even reflection symmetry across the faces of $[0, 1]^d$, such as
  cosine-modulated Neumann profiles.

## Main declarations

* `Papers.arxiv_2602_12676.IsInteriorGridIdx`,
  `Papers.arxiv_2602_12676.isInteriorGridIdx_def`,
  `Papers.arxiv_2602_12676.isInteriorGridIdx_iff`: strictly interior cell-index predicate on
  `(Fin d → Fin N)`.
* `Papers.arxiv_2602_12676.SatisfiesHypercubeEvenReflection`,
  `Papers.arxiv_2602_12676.satisfiesHypercubeEvenReflection_def`,
  `Papers.arxiv_2602_12676.satisfiesHypercubeEvenReflection_iff`,
  `Papers.arxiv_2602_12676.satisfiesHypercubeEvenReflection_of_comp_cos_pi`: hypercube boundary
  even-reflection symmetry predicate and verification for $(\cos(\pi x_r))_{r < d}$-dependent
  profiles.
* `Papers.arxiv_2602_12676.norm_centralSecondDiff1D_sub_iteratedDeriv_two_le`: sharp
  $(M_4 / 12) h^2$ 1D centered second-difference consistency estimate for $C^4$ curves.
* `Papers.arxiv_2602_12676.norm_neumannFDLaplacian_sub_laplacian_le_of_interior`:
  interior $(d M_4 / 12) h^2$ consistency of `neumannFDLaplacian` against `Laplacian.laplacian`.
* `Papers.arxiv_2602_12676.norm_neumannFDLaplacian_sub_laplacian_le_of_evenReflection`:
  global uniform $(d M_4 / 12) h^2$ consistency across all cells (including boundary cells) under
  `SatisfiesHypercubeEvenReflection` when $N h = 1$.

## Source correspondence

* `arXiv:2602.12676v1` (`draft1_simulation_v1.tex`):
  * Section 4: second-order $O(h^2)$ spatial accuracy of the
    homogeneous-Neumann finite-difference Laplacian $\Delta_h$ on $[0, 1]^d$, and reflection
    symmetry of the cosine-modulated 1D and 3D Neumann benchmark profiles
    (`satisfiesHypercubeEvenReflection_of_comp_cos_pi`,
    `norm_neumannFDLaplacian_sub_laplacian_le_of_interior`,
    `norm_neumannFDLaplacian_sub_laplacian_le_of_evenReflection`).

## Formalization Notes

None.
-/

public section

open Set
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2602_12676

section SpatialConsistency

/-- Predicate asserting that a cell index `idx : Fin d → Fin N` lies strictly in the interior of
the grid along every coordinate direction (`0 < (idx r).1` and `(idx r).1 + 1 < N`). -/
def IsInteriorGridIdx {d N : ℕ} (idx : Fin d → Fin N) : Prop :=
  ∀ r : Fin d, 0 < (idx r).1 ∧ (idx r).1 + 1 < N

/-- Definitional unfolding of `IsInteriorGridIdx`. -/
theorem isInteriorGridIdx_def {d N : ℕ} (idx : Fin d → Fin N) :
    IsInteriorGridIdx idx = (∀ r : Fin d, 0 < (idx r).1 ∧ (idx r).1 + 1 < N) := by
  rfl

/-- Characterization of `IsInteriorGridIdx`. -/
@[simp, grind =]
theorem isInteriorGridIdx_iff {d N : ℕ} (idx : Fin d → Fin N) :
    IsInteriorGridIdx idx ↔ ∀ r : Fin d, 0 < (idx r).1 ∧ (idx r).1 + 1 < N := by
  exact Iff.rfl

/-- Even reflection symmetry of a continuum vector field
`m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)` across every boundary hyperplane
$x_r = 0$ and $x_r = 1$ of the unit hypercube $[0, 1]^d$. -/
def SatisfiesHypercubeEvenReflection {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (r : Fin d),
    m (WithLp.toLp 2 (Function.update x.ofLp r (-x.ofLp r))) = m x ∧
      m (WithLp.toLp 2 (Function.update x.ofLp r (2 - x.ofLp r))) = m x

/-- Definitional unfolding of `SatisfiesHypercubeEvenReflection`. -/
theorem satisfiesHypercubeEvenReflection_def {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesHypercubeEvenReflection m =
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : Fin d),
        m (WithLp.toLp 2 (Function.update x.ofLp r (-x.ofLp r))) = m x ∧
          m (WithLp.toLp 2 (Function.update x.ofLp r (2 - x.ofLp r))) = m x) := by
  rfl

/-- Characterization of `SatisfiesHypercubeEvenReflection`. -/
@[simp, grind =]
theorem satisfiesHypercubeEvenReflection_iff {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesHypercubeEvenReflection m ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : Fin d),
        m (WithLp.toLp 2 (Function.update x.ofLp r (-x.ofLp r))) = m x ∧
          m (WithLp.toLp 2 (Function.update x.ofLp r (2 - x.ofLp r))) = m x := by
  exact Iff.rfl

/-- Every vector field depending on $x \in \mathbb{R}^d$ through the cosine coordinates
$(\cos(\pi x_r))_{r < d}$ satisfies `SatisfiesHypercubeEvenReflection`, covering the smooth
homogeneous-Neumann cosine benchmarks on $[0, 1]^d$. -/
theorem satisfiesHypercubeEvenReflection_of_comp_cos_pi {d : ℕ}
    (F : (Fin d → ℝ) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesHypercubeEvenReflection
      (fun x : EuclideanSpace ℝ (Fin d) ↦ F fun r ↦ Real.cos (Real.pi * x.ofLp r)) := by
  intro x r
  constructor
  · apply congrArg F
    ext s
    by_cases hsr : s = r
    · subst hsr
      change Real.cos (Real.pi * (Function.update x.ofLp s (-x.ofLp s) s)) =
        Real.cos (Real.pi * x.ofLp s)
      rw [Function.update_self, mul_neg, Real.cos_neg]
    · change Real.cos (Real.pi * (Function.update x.ofLp r (-x.ofLp r) s)) =
        Real.cos (Real.pi * x.ofLp s)
      rw [Function.update_of_ne hsr]
  · apply congrArg F
    ext s
    by_cases hsr : s = r
    · subst hsr
      change Real.cos (Real.pi * (Function.update x.ofLp s (2 - x.ofLp s) s)) =
        Real.cos (Real.pi * x.ofLp s)
      rw [Function.update_self]
      have harg : Real.pi * (2 - x.ofLp s) = 2 * Real.pi - Real.pi * x.ofLp s := by ring
      rw [harg, Real.cos_two_pi_sub]
    · change Real.cos (Real.pi * (Function.update x.ofLp r (2 - x.ofLp r) s)) =
        Real.cos (Real.pi * x.ofLp s)
      rw [Function.update_of_ne hsr]

private lemma abs_le_of_hasDerivAt_le_pow {H H' : ℝ → ℝ} {C : ℝ} (k : ℕ)
    (hH0 : H 0 = 0) (hd : ∀ t, HasDerivAt H (H' t) t)
    (hbd : ∀ t, 0 ≤ t → |H' t| ≤ C * t ^ k) {r : ℝ} (hr : 0 ≤ r) :
    |H r| ≤ C / (k + 1 : ℝ) * r ^ (k + 1) := by
  let P : ℝ → ℝ := fun t ↦ C / (k + 1 : ℝ) * t ^ (k + 1)
  have hPd : ∀ t, HasDerivAt P (C * t ^ k) t := fun t ↦ by
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    refine ((hasDerivAt_pow (k + 1) t).const_mul (C / (k + 1 : ℝ))).congr_deriv ?_
    push_cast
    field_simp [hk1]
  have hP0 : P 0 = 0 := by simp [P]
  have hmono_sub : MonotoneOn (fun t ↦ P t - H t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ ((hPd t).sub (hd t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hPd t).sub (hd t)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hle := (abs_le.mp (hbd t ht.le)).2
    linarith
  have hmono_add : MonotoneOn (fun t ↦ P t + H t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ ((hPd t).add (hd t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hPd t).add (hd t)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hle := (abs_le.mp (hbd t ht.le)).1
    linarith
  have h1 := hmono_sub (le_rfl : (0 : ℝ) ≤ 0) hr hr
  have h2 := hmono_add (le_rfl : (0 : ℝ) ≤ 0) hr hr
  simp only [hP0, hH0, sub_zero, add_zero] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasDerivAt_shift_add {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (x r : ℝ) :
    HasDerivAt (fun t ↦ f (x + t)) (f' (x + r)) r := by
  refine ((hd (x + r)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).const_add x)).congr_deriv ?_
  simp

private lemma hasDerivAt_shift_sub {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (x r : ℝ) :
    HasDerivAt (fun t ↦ f (x - t)) (-f' (x - r)) r := by
  refine ((hd (x - r)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).const_sub x)).congr_deriv ?_
  simp

private lemma abs_centralSecondDiff1D_sub_le_scalar {g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ} {x h B : ℝ}
    (hh : 0 < h) (hd0 : ∀ t, HasDerivAt g₀ (g₁ t) t)
    (hd1 : ∀ t, HasDerivAt g₁ (g₂ t) t) (hd2 : ∀ t, HasDerivAt g₂ (g₃ t) t)
    (hd3 : ∀ t, HasDerivAt g₃ (g₄ t) t) (hb4 : ∀ t, |g₄ t| ≤ B) :
    |(h ^ 2)⁻¹ * (g₀ (x + h) - 2 * g₀ x + g₀ (x - h)) - g₂ x| ≤ (B / 12) * h ^ 2 := by
  let G₃ : ℝ → ℝ := fun r ↦ g₃ (x + r) - g₃ (x - r)
  let G₂ : ℝ → ℝ := fun r ↦ g₂ (x + r) + g₂ (x - r) - 2 * g₂ x
  let G₁ : ℝ → ℝ := fun r ↦ g₁ (x + r) - g₁ (x - r) - 2 * r * g₂ x
  let G₀ : ℝ → ℝ := fun r ↦ g₀ (x + r) - 2 * g₀ x + g₀ (x - r) - r ^ 2 * g₂ x
  have hG₃d : ∀ r, HasDerivAt G₃ (g₄ (x + r) + g₄ (x - r)) r := fun r ↦
    ((hasDerivAt_shift_add hd3 x r).sub (hasDerivAt_shift_sub hd3 x r)).congr_deriv (by ring)
  have hG₃b : ∀ r, 0 ≤ r → |G₃ r| ≤ 2 * B * r := fun r hr ↦ by
    have h := abs_le_of_hasDerivAt_le_pow (C := 2 * B) 0 (by simp [G₃]) hG₃d
      (fun t _ ↦ by
        calc |g₄ (x + t) + g₄ (x - t)|
            ≤ |g₄ (x + t)| + |g₄ (x - t)| := abs_add_le _ _
          _ ≤ B + B := add_le_add (hb4 _) (hb4 _)
          _ = 2 * B * t ^ 0 := by ring) hr
    exact h.trans_eq (by ring)
  have hG₂d : ∀ r, HasDerivAt G₂ (G₃ r) r := fun r ↦
    (((hasDerivAt_shift_add hd2 x r).add (hasDerivAt_shift_sub hd2 x r)).sub_const
      (2 * g₂ x)).congr_deriv (by dsimp [G₃]; ring)
  have hG₂b : ∀ r, 0 ≤ r → |G₂ r| ≤ B * r ^ 2 := fun r hr ↦ by
    have h := abs_le_of_hasDerivAt_le_pow (C := 2 * B) 1 (by simp [G₂]; ring) hG₂d
      (fun t ht ↦ by simpa only [pow_one] using hG₃b t ht) hr
    exact h.trans_eq (by ring)
  have hG₁d : ∀ r, HasDerivAt G₁ (G₂ r) r := fun r ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t * g₂ x) (2 * g₂ x) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (2 : ℝ)).mul_const (g₂ x)
    exact (((hasDerivAt_shift_add hd1 x r).sub (hasDerivAt_shift_sub hd1 x r)).sub
      hlin).congr_deriv (by dsimp [G₂]; ring)
  have hG₁b : ∀ r, 0 ≤ r → |G₁ r| ≤ (B / 3) * r ^ 3 := fun r hr ↦ by
    have h := abs_le_of_hasDerivAt_le_pow (C := B) 2 (by simp [G₁]) hG₁d hG₂b hr
    exact h.trans_eq (by ring)
  have hG₀d : ∀ r, HasDerivAt G₀ (G₁ r) r := fun r ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * g₂ x) (2 * r * g₂ x) r :=
      ((hasDerivAt_pow 2 r).mul_const (g₂ x)).congr_deriv (by ring)
    exact ((((hasDerivAt_shift_add hd0 x r).sub_const (2 * g₀ x)).add
      (hasDerivAt_shift_sub hd0 x r)).sub hsq).congr_deriv (by dsimp [G₁]; ring)
  have hG₀b : |G₀ h| ≤ (B / 12) * h ^ 4 := by
    have h := abs_le_of_hasDerivAt_le_pow (C := B / 3) 3 (by simp [G₀]; ring) hG₀d hG₁b hh.le
    exact h.trans_eq (by ring)
  have hrew : (h ^ 2)⁻¹ * (g₀ (x + h) - 2 * g₀ x + g₀ (x - h)) - g₂ x = (h ^ 2)⁻¹ * G₀ h := by
    dsimp [G₀]
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
    field_simp [hh2]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hh))]
  calc (h ^ 2)⁻¹ * |G₀ h|
      ≤ (h ^ 2)⁻¹ * ((B / 12) * h ^ 4) :=
        mul_le_mul_of_nonneg_left hG₀b (inv_nonneg.mpr (sq_nonneg h))
    _ = (B / 12) * h ^ 2 := by
        have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
        field_simp [hh2]

/-- Sharp second-order Taylor consistency of the centered one-dimensional second difference for a
$C^4$ curve `g : ℝ → EuclideanSpace ℝ (Fin 3)` with fourth derivative bounded by `M₄`:
$\|h^{-2}(g(x + h) - 2 g(x) + g(x - h)) - g''(x)\| \le (M_4 / 12) h^2$. -/
theorem norm_centralSecondDiff1D_sub_iteratedDeriv_two_le
    {g : ℝ → EuclideanSpace ℝ (Fin 3)} {h M₄ : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 4 g) (hM : 0 ≤ M₄)
    (hbd : ∀ t, ‖iteratedDeriv 4 g t‖ ≤ M₄) (x : ℝ) :
    ‖(h ^ 2)⁻¹ • (g (x + h) - (2 : ℝ) • g x + g (x - h)) - iteratedDeriv 2 g x‖ ≤
      (M₄ / 12) * h ^ 2 := by
  let err : EuclideanSpace ℝ (Fin 3) :=
    (h ^ 2)⁻¹ • (g (x + h) - (2 : ℝ) • g x + g (x - h)) - iteratedDeriv 2 g x
  change ‖err‖ ≤ (M₄ / 12) * h ^ 2
  by_cases herr : err = 0
  · rw [herr, norm_zero]
    positivity
  · have herr_pos : 0 < ‖err‖ := norm_pos_iff.mpr herr
    let w : EuclideanSpace ℝ (Fin 3) := ‖err‖⁻¹ • err
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr herr_pos),
        inv_mul_cancel₀ herr_pos.ne']
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ w
    have hstep : ∀ k : ℕ, k < 4 → ∀ t : ℝ,
        HasDerivAt (fun s ↦ L (iteratedDeriv k g s)) (L (iteratedDeriv (k + 1) g t)) t := by
      intro k hk t
      have hd : DifferentiableAt ℝ (iteratedDeriv k g) t :=
        (hg.differentiable_iteratedDeriv k (by exact_mod_cast hk)) t
      have h1 := hd.hasDerivAt
      rw [← iteratedDeriv_succ] at h1
      exact L.hasFDerivAt.comp_hasDerivAt t h1
    have hb4 : ∀ t : ℝ, |L (iteratedDeriv 4 g t)| ≤ M₄ := fun t ↦ by
      calc |⟪w, iteratedDeriv 4 g t⟫|
          ≤ ‖w‖ * ‖iteratedDeriv 4 g t‖ := abs_real_inner_le_norm w _
        _ = ‖iteratedDeriv 4 g t‖ := by rw [hw_norm, one_mul]
        _ ≤ M₄ := hbd t
    have hscal := abs_centralSecondDiff1D_sub_le_scalar (x := x) hh
      (hstep 0 (by omega)) (hstep 1 (by omega)) (hstep 2 (by omega)) (hstep 3 (by omega)) hb4
    simp only [iteratedDeriv_zero, L, innerSL_apply_apply] at hscal
    have hpair : ‖err‖ = (h ^ 2)⁻¹ * (⟪w, g (x + h)⟫ - 2 * ⟪w, g x⟫ + ⟪w, g (x - h)⟫) -
        ⟪w, iteratedDeriv 2 g x⟫ := by
      have hw_err : ⟪w, err⟫ = ‖err‖ := by
        dsimp [w]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [herr_pos.ne']
      rw [← hw_err]
      dsimp [err]
      rw [inner_sub_right, real_inner_smul_right, inner_add_right, inner_sub_right,
        real_inner_smul_right]
    exact (le_abs_self ‖err‖).trans (hpair ▸ hscal)

private lemma hasDerivAt_iteratedFDeriv_line_vec
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : E → F} {k : ℕ} (hm : ContDiff ℝ (k + 1 : ℕ) m) (x₀ v : E) (w : Fin k → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k m (x₀ + s • v) w)
      (iteratedFDeriv ℝ (k + 1) m (x₀ + t • v) (Fin.cons v w)) t := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k m) (x₀ + t • v) :=
    (hm.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)) _
  have heval : HasFDerivAt (fun y : E ↦ iteratedFDeriv ℝ k m y w)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F w).comp
        (fderiv ℝ (iteratedFDeriv ℝ k m) (x₀ + t • v))) (x₀ + t • v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F w).hasFDerivAt.comp
      (x₀ + t • v) hdiff.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x₀
  refine (heval.comp_hasDerivAt t hline).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [iteratedFDeriv_succ_apply_left]
  rfl

private lemma iteratedDeriv_line_eq_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : E → F} (x₀ v : E) :
    ∀ k : ℕ, ContDiff ℝ k m → ∀ t : ℝ,
      iteratedDeriv k (fun s : ℝ ↦ m (x₀ + s • v)) t =
        iteratedFDeriv ℝ k m (x₀ + t • v) (fun _ ↦ v)
  | 0, _, t => by simp
  | k + 1, hm, t => by
    have ih : iteratedDeriv k (fun s : ℝ ↦ m (x₀ + s • v)) =
        fun s ↦ iteratedFDeriv ℝ k m (x₀ + s • v) (fun _ ↦ v) :=
      funext (iteratedDeriv_line_eq_iteratedFDeriv x₀ v k (hm.of_le (by exact_mod_cast k.le_succ)))
    rw [iteratedDeriv_succ, ih]
    have hd := hasDerivAt_iteratedFDeriv_line_vec hm x₀ v (fun _ ↦ v) t
    have hcons : (Fin.cons v (fun _ : Fin k ↦ v)) = (fun _ : Fin (k + 1) ↦ v) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hcons] at hd
    exact hd.deriv

private lemma norm_coordLineSecondDiff_sub_iteratedFDeriv_le {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {h M₄ : ℝ} (hh : 0 < h)
    (hm : ContDiff ℝ 4 m) (hM : 0 ≤ M₄) (hbd : ∀ x, ‖iteratedFDeriv ℝ 4 m x‖ ≤ M₄)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single r 1
    ‖(h ^ 2)⁻¹ • (m (x₀ + h • e) - (2 : ℝ) • m x₀ + m (x₀ - h • e)) -
        iteratedFDeriv ℝ 2 m x₀ ![e, e]‖ ≤ (M₄ / 12) * h ^ 2 := by
  intro e
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ m (x₀ + s • e)
  have hg : ContDiff ℝ 4 g :=
    hm.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have he : ‖e‖ = 1 := by simp [e]
  have hbd_g : ∀ t : ℝ, ‖iteratedDeriv 4 g t‖ ≤ M₄ := fun t ↦ by
    rw [iteratedDeriv_line_eq_iteratedFDeriv x₀ e 4 hm t]
    have hop := (iteratedFDeriv ℝ 4 m (x₀ + t • e)).le_opNorm (fun _ : Fin 4 ↦ e)
    rw [Finset.prod_eq_one (fun _ _ ↦ he), mul_one] at hop
    exact hop.trans (hbd _)
  have h1d := norm_centralSecondDiff1D_sub_iteratedDeriv_two_le hh hg hM hbd_g 0
  have h2 : iteratedDeriv 2 g 0 = iteratedFDeriv ℝ 2 m x₀ ![e, e] := by
    rw [iteratedDeriv_line_eq_iteratedFDeriv x₀ e 2 (hm.of_le (by norm_num)) 0, zero_smul,
      add_zero]
    congr 1
    ext i; fin_cases i <;> rfl
  have hg_pos : g (0 + h) = m (x₀ + h • e) := by simp [g]
  have hg_zero : g 0 = m x₀ := by simp [g]
  have hg_neg : g (0 - h) = m (x₀ - h • e) := by simp [g, sub_eq_add_neg, neg_smul]
  rwa [hg_pos, hg_zero, hg_neg, h2] at h1d

private lemma cellCenterPoint_update_succ {d N : ℕ} (h : ℝ) (idx : Fin d → Fin N) (r : Fin d)
    (h1 : (idx r).1 + 1 < N) :
    cellCenterPoint d N h (Function.update idx r ⟨(idx r).1 + 1, h1⟩) =
      cellCenterPoint d N h idx + h • EuclideanSpace.single r 1 := by
  ext s
  by_cases hsr : s = r
  · subst hsr
    simp only [ofLp_cellCenterPoint_apply, Function.update_self, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    push_cast
    ring
  · simp [hsr]

private lemma cellCenterPoint_update_pred {d N : ℕ} (h : ℝ) (idx : Fin d → Fin N) (r : Fin d)
    (h0 : 0 < (idx r).1) :
    cellCenterPoint d N h (Function.update idx r ⟨(idx r).1 - 1, by omega⟩) =
      cellCenterPoint d N h idx - h • EuclideanSpace.single r 1 := by
  ext s
  by_cases hsr : s = r
  · subst hsr
    have hsub : (((idx s).1 - 1 : ℕ) : ℝ) = (idx s : ℝ) - 1 := by
      rw [Nat.cast_sub h0, Nat.cast_one]
    simp only [ofLp_cellCenterPoint_apply, Function.update_self, hsub, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    ring
  · simp [hsr]

private lemma norm_neumannFDLaplacian_sub_laplacian_le_of_stencil_eq {d N : ℕ} {h M₄ : ℝ}
    (hh : 0 < h) {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 4 m) (hM : 0 ≤ M₄) (hbd : ∀ x, ‖iteratedFDeriv ℝ 4 m x‖ ≤ M₄)
    (idx : Fin d → Fin N)
    (hstencil : ∀ r : Fin d,
      neumannCoordSecondDiff d N (sampleGrid d N h m) r idx =
        m (cellCenterPoint d N h idx + h • EuclideanSpace.single r 1) -
          (2 : ℝ) • m (cellCenterPoint d N h idx) +
          m (cellCenterPoint d N h idx - h • EuclideanSpace.single r 1)) :
    ‖neumannFDLaplacian d N h (sampleGrid d N h m) idx -
        Laplacian.laplacian m (cellCenterPoint d N h idx)‖ ≤
      (d : ℝ) * (M₄ / 12) * h ^ 2 := by
  let x₀ := cellCenterPoint d N h idx
  rw [neumannFDLaplacian_eq_sum_coordSecondDiff, Finset.smul_sum]
  have hlap : Laplacian.laplacian m x₀ =
      ∑ r : Fin d, iteratedFDeriv ℝ 2 m x₀
        ![EuclideanSpace.single r 1, EuclideanSpace.single r 1] := by
    have hb := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis m
      (EuclideanSpace.basisFun (Fin d) ℝ)) x₀
    simpa only [EuclideanSpace.basisFun_apply] using hb
  change ‖(∑ r : Fin d, (h ^ 2)⁻¹ • neumannCoordSecondDiff d N (sampleGrid d N h m) r idx) -
      Laplacian.laplacian m x₀‖ ≤ (d : ℝ) * (M₄ / 12) * h ^ 2
  rw [hlap, ← Finset.sum_sub_distrib]
  calc ‖∑ r : Fin d, ((h ^ 2)⁻¹ • neumannCoordSecondDiff d N (sampleGrid d N h m) r idx -
          iteratedFDeriv ℝ 2 m x₀ ![EuclideanSpace.single r 1, EuclideanSpace.single r 1])‖
      ≤ ∑ r : Fin d, ‖(h ^ 2)⁻¹ • neumannCoordSecondDiff d N (sampleGrid d N h m) r idx -
          iteratedFDeriv ℝ 2 m x₀ ![EuclideanSpace.single r 1, EuclideanSpace.single r 1]‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r : Fin d, (M₄ / 12) * h ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [hstencil r]
        exact norm_coordLineSecondDiff_sub_iteratedFDeriv_le hh hm hM hbd x₀ r
    _ = (d : ℝ) * (M₄ / 12) * h ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Interior second-order spatial consistency of `neumannFDLaplacian`**: at any interior cell
index `idx` (`IsInteriorGridIdx idx`), a $C^4$ field `m` with fourth Fréchet derivative bounded
by `M₄` satisfies
$\|(\Delta_h \Pi_h m)_{\mathrm{idx}} - (\Delta m)(x_{\mathrm{idx}})\| \le (d M_4 / 12) h^2$. -/
theorem norm_neumannFDLaplacian_sub_laplacian_le_of_interior {d N : ℕ} {h M₄ : ℝ} (hh : 0 < h)
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 4 m) (hM : 0 ≤ M₄) (hbd : ∀ x, ‖iteratedFDeriv ℝ 4 m x‖ ≤ M₄)
    {idx : Fin d → Fin N} (hInt : IsInteriorGridIdx idx) :
    ‖neumannFDLaplacian d N h (sampleGrid d N h m) idx -
        Laplacian.laplacian m (cellCenterPoint d N h idx)‖ ≤
      (d : ℝ) * (M₄ / 12) * h ^ 2 := by
  refine norm_neumannFDLaplacian_sub_laplacian_le_of_stencil_eq hh hm hM hbd idx fun r ↦ ?_
  obtain ⟨hr0, hr1⟩ := hInt r
  rw [neumannCoordSecondDiff_apply]
  simp only [hr1, hr0, ↓reduceDIte, sampleGrid_apply,
    cellCenterPoint_update_succ h idx r hr1, cellCenterPoint_update_pred h idx r hr0]

/-- **Global uniform second-order spatial consistency of `neumannFDLaplacian` under boundary-even
reflection**: when $h > 0$, $N h = 1$, and `m` satisfies `SatisfiesHypercubeEvenReflection m`,
the second-order error bound $(d M_4 / 12) h^2$ holds at **every** cell `idx : Fin d → Fin N`,
including all boundary cells. -/
theorem norm_neumannFDLaplacian_sub_laplacian_le_of_evenReflection {d N : ℕ} {h M₄ : ℝ}
    (hh : 0 < h) (hNh : (N : ℝ) * h = 1)
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    (hm : ContDiff ℝ 4 m) (hM : 0 ≤ M₄) (hbd : ∀ x, ‖iteratedFDeriv ℝ 4 m x‖ ≤ M₄)
    (hRefl : SatisfiesHypercubeEvenReflection m) (idx : Fin d → Fin N) :
    ‖neumannFDLaplacian d N h (sampleGrid d N h m) idx -
        Laplacian.laplacian m (cellCenterPoint d N h idx)‖ ≤
      (d : ℝ) * (M₄ / 12) * h ^ 2 := by
  refine norm_neumannFDLaplacian_sub_laplacian_le_of_stencil_eq hh hm hM hbd idx fun r ↦ ?_
  let x₀ := cellCenterPoint d N h idx
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single r 1
  have hright_val :
      m (cellCenterPoint d N h
        (if h1 : (idx r).1 + 1 < N then Function.update idx r ⟨(idx r).1 + 1, by omega⟩
         else idx)) = m (x₀ + h • e) := by
    split_ifs with h1
    · rw [cellCenterPoint_update_succ h idx r h1]
    · have hir : (idx r).1 + 1 = N := by
        have hlt := (idx r).isLt
        omega
      have hir_real : (idx r : ℝ) = (N : ℝ) - 1 := by
        have hcast : ((idx r).1 + 1 : ℝ) = (N : ℝ) := by exact_mod_cast hir
        linarith
      have hrefl_pt : x₀ + h • e =
          WithLp.toLp 2 (Function.update x₀.ofLp r (2 - x₀.ofLp r)) := by
        ext s
        by_cases hsr : s = r
        · subst hsr
          simp only [PiLp.add_apply, PiLp.smul_apply, Function.update_self,
            ofLp_cellCenterPoint_apply, hir_real, e, PiLp.single_apply, ↓reduceIte,
            smul_eq_mul, mul_one, x₀]
          linarith [hNh]
        · simp [e, hsr]
      rw [hrefl_pt]
      exact ((hRefl x₀ r).2).symm
  have hleft_val :
      m (cellCenterPoint d N h
        (if h0 : 0 < (idx r).1 then Function.update idx r ⟨(idx r).1 - 1, by omega⟩
         else idx)) = m (x₀ - h • e) := by
    split_ifs with h0
    · rw [cellCenterPoint_update_pred h idx r h0]
    · have hir0 : (idx r).1 = 0 := by omega
      have hrefl_pt : x₀ - h • e =
          WithLp.toLp 2 (Function.update x₀.ofLp r (-x₀.ofLp r)) := by
        ext s
        by_cases hsr : s = r
        · subst hsr
          simp only [PiLp.sub_apply, PiLp.smul_apply, Function.update_self,
            ofLp_cellCenterPoint_apply, hir0, Nat.cast_zero, e, PiLp.single_apply,
            ↓reduceIte, smul_eq_mul, mul_one, x₀]
          ring
        · simp [e, hsr]
      rw [hrefl_pt]
      exact ((hRefl x₀ r).1).symm
  rw [neumannCoordSecondDiff_apply, sampleGrid_apply, sampleGrid_apply, sampleGrid_apply,
    hright_val, hleft_val]

end SpatialConsistency

end Papers.arxiv_2602_12676
