module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2608_00482.SpiralFunction

import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact

/-!
# Continuous Polar Lift, One-Step Polar Dynamics, and Unit-Ball Trapping

Continuous accumulated polar coordinate lift `(r_k, θ_k)` for trajectories in `ℝ²`, the exact
one-step polar update formulas for all three AdaGrad variants with unit step size `η = 1`, and
unit-ball trapping with convergence `s_k = 1 - r_k → 0` toward the unit circle on smooth extensions
of the Mexican-hat variant, under standard Lean axioms.

## Main declarations

- **Continuous polar lift**: `polarRadius`, `directedAngleStep`, `directedAngleStep_mem_Ioc`,
  `polarRadialVec_add_directedAngleStep`, `directedAngleStep_eq_neg_arctan`, `polarAngleSeq`,
  `eq_polarRadius_smul_polarRadialVec`, `spiralDistSeq`, `spiralPhaseSeq`.
- **One-step AdaGrad polar dynamics**: `adaGrad_polar_dynamics_step`.
- **Unit-ball trapping & radial convergence**: `bddBelow_of_isLSmooth_eq_mexicanHatTilde`,
  `norm_gradient_eq_mexicanHatTilde_le`, `gradient_ne_zero_of_norm_mem_Ioo`, `spiralDeltaZero`,
  `trapping_spiralDistSeq_of_le`, `trapping_and_tendsto_spiralDistSeq`.

## Source correspondence

Anchored to `appendix.tex` (`arXiv:2608.00482v1`):
- Continuous polar lift (`\Delta_k \in (-\pi, \pi]`): `polarRadius`, `directedAngleStep`,
  `polarAngleSeq`, `spiralDistSeq`, `spiralPhaseSeq`.
- `\label{lemma:dynamics-adagrad-algos}`, `\label{eq:dynamics-s-beta}`:
  `adaGrad_polar_dynamics_step`.
- `\label{lemma:trapping-approaching}`: `trapping_spiralDistSeq_of_le`,
  `trapping_and_tendsto_spiralDistSeq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ComplexConjugate Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator
  RealInnerProductSpace Topology

namespace Papers.arxiv_2608_00482

/-! ### 1. Continuous Polar Coordinate Lift in `ℝ²` -/

/-- Polar radius `r = ‖x‖` of a point `x : EuclideanSpace ℝ (Fin 2)`. -/
def polarRadius (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖

/-- Unapplied definitional unfolding of `polarRadius`. -/
theorem polarRadius_def : polarRadius = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ := by rfl

/-- Evaluation of `polarRadius` as the Euclidean norm `‖x‖`. -/
@[simp, grind =]
theorem polarRadius_apply (x : EuclideanSpace ℝ (Fin 2)) : polarRadius x = ‖x‖ := by rfl

/-- Directed angle shift `Δ ∈ (-π, π]` from `u` to `v` in `ℝ²`, defined via the principal argument
of `(v₀ + i v₁) * conj (u₀ + i u₁)`. -/
def directedAngleStep (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
    starRingEnd ℂ ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I))

/-- Definitional unfolding of `directedAngleStep`. -/
theorem directedAngleStep_def (u v : EuclideanSpace ℝ (Fin 2)) :
    directedAngleStep u v =
      Complex.arg (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
        starRingEnd ℂ ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)) := by rfl

/-- The directed angle shift `directedAngleStep u v` lies in `(-π, π]`. -/
theorem directedAngleStep_mem_Ioc (u v : EuclideanSpace ℝ (Fin 2)) :
    directedAngleStep u v ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

private lemma norm_sq_euclidean_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

/-- Adding `directedAngleStep u v` to the polar angle `θ` of `u = r • polarRadialVec θ` (`0 < r`)
reconstructs any target vector `v` as `‖v‖ • polarRadialVec (θ + directedAngleStep u v)`. -/
theorem polarRadialVec_add_directedAngleStep {u : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ}
    (hr : 0 < r) (hu : u = r • polarRadialVec θ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ‖v‖ • polarRadialVec (θ + directedAngleStep u v) := by
  set z : ℂ := ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
    starRingEnd ℂ ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)
  have hφ : directedAngleStep u v = z.arg := rfl
  have hu0 : u 0 = r * Real.cos θ := by simp [hu]
  have hu1 : u 1 = r * Real.sin θ := by simp [hu]
  have hz_re : z.re = r * (v 0 * Real.cos θ + v 1 * Real.sin θ) := by
    simp only [z, hu0, hu1, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]; ring
  have hz_im : z.im = r * (v 1 * Real.cos θ - v 0 * Real.sin θ) := by
    simp only [z, hu0, hu1, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]; ring
  have hcs := Real.cos_sq_add_sin_sq θ
  have hnorm_z : ‖z‖ = r * ‖v‖ := by
    rw [← Real.sqrt_sq (mul_nonneg hr.le (norm_nonneg v)), Complex.norm_def, Complex.normSq_apply]
    congr 1
    rw [hz_re, hz_im, mul_pow, ← norm_sq_euclidean_fin2 v]
    calc r * (v 0 * Real.cos θ + v 1 * Real.sin θ) * (r * (v 0 * Real.cos θ + v 1 * Real.sin θ)) +
          r * (v 1 * Real.cos θ - v 0 * Real.sin θ) * (r * (v 1 * Real.cos θ - v 0 * Real.sin θ))
        = r ^ 2 * (v 0 ^ 2 + v 1 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by rw [hcs, mul_one]
  have hcos_φ : ‖v‖ * Real.cos z.arg = v 0 * Real.cos θ + v 1 * Real.sin θ := by
    have hc := Complex.norm_mul_cos_arg z
    rw [hnorm_z, hz_re, mul_assoc] at hc
    exact mul_left_cancel₀ hr.ne' hc
  have hsin_φ : ‖v‖ * Real.sin z.arg = v 1 * Real.cos θ - v 0 * Real.sin θ := by
    have hs := Complex.norm_mul_sin_arg z
    rw [hnorm_z, hz_im, mul_assoc] at hs
    exact mul_left_cancel₀ hr.ne' hs
  rw [hφ]; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
      polarRadialVec_zero_coord, Real.cos_add]
    calc v 0 = v 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
      _ = (v 0 * Real.cos θ + v 1 * Real.sin θ) * Real.cos θ -
            (v 1 * Real.cos θ - v 0 * Real.sin θ) * Real.sin θ := by ring
      _ = ‖v‖ * (Real.cos z.arg * Real.cos θ - Real.sin z.arg * Real.sin θ) := by
            rw [← hcos_φ, ← hsin_φ]; ring
      _ = ‖v‖ * (Real.cos θ * Real.cos z.arg - Real.sin θ * Real.sin z.arg) := by ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
      polarRadialVec_one_coord, Real.sin_add]
    calc v 1 = v 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
      _ = (v 0 * Real.cos θ + v 1 * Real.sin θ) * Real.sin θ +
            (v 1 * Real.cos θ - v 0 * Real.sin θ) * Real.cos θ := by ring
      _ = ‖v‖ * (Real.cos z.arg * Real.sin θ + Real.sin z.arg * Real.cos θ) := by
            rw [← hcos_φ, ← hsin_φ]; ring
      _ = ‖v‖ * (Real.sin θ * Real.cos z.arg + Real.cos θ * Real.sin z.arg) := by ring

/-- Every vector `x : EuclideanSpace ℝ (Fin 2)` admits a polar representation
`x = ‖x‖ • polarRadialVec θ`. -/
theorem exists_polarRadialVec (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ, x = ‖x‖ • polarRadialVec θ :=
  ⟨0 + directedAngleStep (polarRadialVec 0) x,
    polarRadialVec_add_directedAngleStep zero_lt_one (one_smul ℝ _).symm x⟩

/-- Explicit `arctan` formula for `directedAngleStep u v` when `u = r • polarRadialVec θ` (`0 < r`)
and `v = α • polarRadialVec θ - β • polarTangentVec θ` with `0 < α`. -/
theorem directedAngleStep_eq_neg_arctan {u v : EuclideanSpace ℝ (Fin 2)} {r θ α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hu : u = r • polarRadialVec θ)
    (hv : v = α • polarRadialVec θ - β • polarTangentVec θ) :
    directedAngleStep u v = -Real.arctan (β / α) ∧
      v = Real.sqrt (α ^ 2 + β ^ 2) • polarRadialVec (θ + directedAngleStep u v) := by
  set z : ℂ := ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
    starRingEnd ℂ ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)
  have hcs := Real.cos_sq_add_sin_sq θ
  have hz_re : z.re = r * α := by
    calc z.re = r * α * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          simp only [z, hu, hv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            polarRadialVec_zero_coord, polarRadialVec_one_coord, polarTangentVec_zero_coord,
            polarTangentVec_one_coord, Complex.mul_re, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.conj_re, Complex.conj_im]; ring
      _ = r * α := by rw [hcs, mul_one]
  have hz_im : z.im = -(r * β) := by
    calc z.im = -(r * β) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          simp only [z, hu, hv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            polarRadialVec_zero_coord, polarRadialVec_one_coord, polarTangentVec_zero_coord,
            polarTangentVec_one_coord, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.conj_re, Complex.conj_im]; ring
      _ = -(r * β) := by rw [hcs, mul_one]
  have hz_re_pos : 0 < z.re := by rw [hz_re]; positivity
  have harg_abs : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz_re_pos)
  have harg_eq : z.arg = -Real.arctan (β / α) := by
    have htan := Complex.tan_arg z
    rw [hz_im, hz_re, neg_div, mul_div_mul_left β α hr.ne'] at htan
    rw [← Real.arctan_tan (abs_lt.1 harg_abs).1 (abs_lt.1 harg_abs).2, htan, Real.arctan_neg]
  have hv_norm : ‖v‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
    rw [hv, sub_eq_add_neg, ← neg_smul, norm_polar_linComb, neg_sq]
  exact ⟨harg_eq, hv_norm ▸ polarRadialVec_add_directedAngleStep hr hu v⟩

/-- Accumulated continuous polar angle sequence `θ_k` along a trajectory `x : ℕ → ℝ²`, initialized
at `θ₀` and incremented by `directedAngleStep (x k) (x (k + 1))`. -/
def polarAngleSeq (x : ℕ → EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) : ℕ → ℝ
  | 0 => θ₀
  | k + 1 => polarAngleSeq x θ₀ k + directedAngleStep (x k) (x (k + 1))

/-- Initial value of `polarAngleSeq`. -/
@[simp, grind =]
theorem polarAngleSeq_zero (x : ℕ → EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    polarAngleSeq x θ₀ 0 = θ₀ := by rfl

/-- One-step recurrence of `polarAngleSeq`. -/
@[simp, grind =]
theorem polarAngleSeq_succ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : ℕ) :
    polarAngleSeq x θ₀ (k + 1) = polarAngleSeq x θ₀ k + directedAngleStep (x k) (x (k + 1)) := by
  rfl

/-- Polar reconstruction along a nonvanishing trajectory: if `x 0 = ‖x 0‖ • polarRadialVec θ₀`
and `x k ≠ 0` for all `k`, then `x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k)`
for every `k`. -/
theorem eq_polarRadius_smul_polarRadialVec {x : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : ℝ}
    (hx0 : x 0 = ‖x 0‖ • polarRadialVec θ₀) (hne : ∀ k, x k ≠ 0) (k : ℕ) :
    x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k) := by
  induction k with
  | zero => simpa using hx0
  | succ k ih =>
    simpa [polarAngleSeq_succ, polarRadius_apply] using
      polarRadialVec_add_directedAngleStep (norm_pos_iff.2 (hne k)) ih (x (k + 1))

/-- Signed radial distance `s_k = 1 - r_k = 1 - ‖x_k‖` to the unit circle. -/
def spiralDistSeq (x : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ := 1 - polarRadius (x k)

/-- Unapplied definitional unfolding of `spiralDistSeq`. -/
theorem spiralDistSeq_def :
    spiralDistSeq = fun (x : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) ↦ 1 - polarRadius (x k) := by
  rfl

/-- Evaluation of `spiralDistSeq` at step `k`. -/
@[simp, grind =]
theorem spiralDistSeq_apply (x : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    spiralDistSeq x k = 1 - polarRadius (x k) := by rfl

/-- Logarithmic spiral phase `β_k = θ_k + log s_k = θ_k + log (1 - r_k)`. -/
def spiralPhaseSeq (x : ℕ → EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : ℕ) : ℝ :=
  polarAngleSeq x θ₀ k + Real.log (spiralDistSeq x k)

/-- Unapplied definitional unfolding of `spiralPhaseSeq`. -/
theorem spiralPhaseSeq_def :
    spiralPhaseSeq = fun (x : ℕ → EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : ℕ) ↦
      polarAngleSeq x θ₀ k + Real.log (spiralDistSeq x k) := by rfl

/-- Evaluation of `spiralPhaseSeq` at step `k`. -/
@[simp, grind =]
theorem spiralPhaseSeq_apply (x : ℕ → EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : ℕ) :
    spiralPhaseSeq x θ₀ k = polarAngleSeq x θ₀ k + Real.log (spiralDistSeq x k) := by rfl

/-! ### 2. One-Step Polar Dynamics of AdaGrad (`η = 1`) -/

/-- Exact one-step polar update equations for `s_{k+1}`, `θ_{k+1}`, `β_{k+1}`, and `‖x_{k+1} - x_k‖`
along any unit-step (`η = 1`) AdaGrad trajectory when `ρ_r < r_k` and `s_k, s_{k+1} > 0`. -/
theorem adaGrad_polar_dynamics_step (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : ℕ)
    (hxk : adaGradIter variant f δ 1 x₀ k =
      polarRadius (adaGradIter variant f δ 1 x₀ k) •
        polarRadialVec (polarAngleSeq (adaGradIter variant f δ 1 x₀) θ₀ k))
    (hr_pos : 0 < polarRadius (adaGradIter variant f δ 1 x₀ k))
    (hs_pos : 0 < spiralDistSeq (adaGradIter variant f δ 1 x₀) k)
    (hs_succ_pos : 0 < spiralDistSeq (adaGradIter variant f δ 1 x₀) (k + 1))
    (hρ_lt : ⟪polarRadialVec (polarAngleSeq (adaGradIter variant f δ 1 x₀) θ₀ k),
        (adaGradPrecond variant f δ 1 x₀ k).toEuclideanLin
          (gradient f (adaGradIter variant f δ 1 x₀ k))⟫_ℝ <
      polarRadius (adaGradIter variant f δ 1 x₀ k)) :
    let x := adaGradIter variant f δ 1 x₀
    let θ := polarAngleSeq x θ₀
    let r_k := polarRadius (x k)
    let Γ_k := adaGradPrecond variant f δ 1 x₀ k
    let ρ_r := ⟪polarRadialVec (θ k), Γ_k.toEuclideanLin (gradient f (x k))⟫_ℝ
    let ρ_θ := ⟪polarTangentVec (θ k), Γ_k.toEuclideanLin (gradient f (x k))⟫_ℝ
    spiralDistSeq x (k + 1) = 1 - Real.sqrt ((r_k - ρ_r) ^ 2 + ρ_θ ^ 2) ∧
      θ (k + 1) = θ k - Real.arctan (ρ_θ / (r_k - ρ_r)) ∧
      spiralPhaseSeq x θ₀ (k + 1) =
        spiralPhaseSeq x θ₀ k - Real.arctan (ρ_θ / (r_k - ρ_r)) +
          Real.log (spiralDistSeq x (k + 1) / spiralDistSeq x k) ∧
      ‖x (k + 1) - x k‖ = Real.sqrt (ρ_r ^ 2 + ρ_θ ^ 2) := by
  intro x θ r_k Γ_k ρ_r ρ_θ
  set step := Γ_k.toEuclideanLin (gradient f (x k))
  have hstep_exp : step = ρ_r • polarRadialVec (θ k) + ρ_θ • polarTangentVec (θ k) :=
    eq_inner_polarRadialVec_add_polarTangentVec (θ k) step
  have hxk' : x k = r_k • polarRadialVec (θ k) := hxk
  have hx_succ : x (k + 1) = (r_k - ρ_r) • polarRadialVec (θ k) - ρ_θ • polarTangentVec (θ k) := by
    change adaGradIter variant f δ 1 x₀ (k + 1) = _
    rw [adaGradIter_succ, one_smul]
    change x k - step = _
    rw [hxk', hstep_exp]; ext i; simp; ring
  have hr_pos' : 0 < r_k := hr_pos
  have hρ_lt' : ρ_r < r_k := hρ_lt
  obtain ⟨hdir, _⟩ := directedAngleStep_eq_neg_arctan hr_pos' (sub_pos.2 hρ_lt') hxk' hx_succ
  have hr_succ : polarRadius (x (k + 1)) = Real.sqrt ((r_k - ρ_r) ^ 2 + ρ_θ ^ 2) := by
    rw [polarRadius_apply, hx_succ, sub_eq_add_neg, ← neg_smul, norm_polar_linComb, neg_sq]
  have hθ_succ : θ (k + 1) = θ k - Real.arctan (ρ_θ / (r_k - ρ_r)) := by
    dsimp only [θ]; rw [polarAngleSeq_succ, hdir]; ring
  have hβ_succ : spiralPhaseSeq x θ₀ (k + 1) =
      spiralPhaseSeq x θ₀ k - Real.arctan (ρ_θ / (r_k - ρ_r)) +
        Real.log (spiralDistSeq x (k + 1) / spiralDistSeq x k) := by
    simp only [spiralPhaseSeq_apply]
    rw [show polarAngleSeq x θ₀ (k + 1) = θ (k + 1) from rfl, hθ_succ,
      Real.log_div hs_succ_pos.ne' hs_pos.ne']
    ring
  have hdist : ‖x (k + 1) - x k‖ = Real.sqrt (ρ_r ^ 2 + ρ_θ ^ 2) := by
    have hdiff : x (k + 1) - x k = -step := by
      change adaGradIter variant f δ 1 x₀ (k + 1) - x k = -step
      rw [adaGradIter_succ, one_smul]; abel
    rw [hdiff, norm_neg, hstep_exp, norm_polar_linComb]
  exact ⟨by rw [spiralDistSeq_apply, hr_succ], hθ_succ, hβ_succ, hdist⟩

/-! ### 3. Boundedness Below, `O(s²)` Gradient Control, and Stationary-Point Absence -/

/-- Any `L`-smooth function agreeing with `mexicanHatTilde a b` outside `Metric.ball 0 (1 / 2)` is
bounded below on `ℝ²`. -/
theorem bddBelow_of_isLSmooth_eq_mexicanHatTilde {a b : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsLSmooth L f)
    (hext : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f x = mexicanHatTilde a b x) :
    BddBelow (Set.range f) := by
  have hcont : Continuous f := (isLSmooth_iff.1 hf).1.continuous
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).bddBelow_image
    hcont.continuousOn
  refine ⟨min m 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  · exact (min_le_left m 0).trans (hm (mem_image_of_mem f hx))
  · have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hxc : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
    rw [hext x hxc, mexicanHatTilde_eq_zero_of_one_le_norm hx1.le]
    exact min_le_right m 0

/-- Quantitative `O((1 - ‖x‖)²)` gradient norm bound on the annulus `1 / 2 < ‖x‖ < 1` for any
function agreeing with `mexicanHatTilde a b` outside `Metric.ball 0 (1 / 2)` (`3 ≤ b`,
`b - 1 < a`). -/
theorem norm_gradient_eq_mexicanHatTilde_le {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hext : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f y = mexicanHatTilde a b y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_lo : 1 / 2 < ‖x‖) (hx_hi : ‖x‖ < 1) :
    ‖gradient f x‖ ≤ ((a + 2 * b + 4 : ℕ) : ℝ) * (1 - ‖x‖) ^ 2 := by
  obtain ⟨θ, hx_pol⟩ := exists_polarRadialVec x
  set r := ‖x‖
  set s := 1 - r
  have hs0 : 0 < s := sub_pos.2 hx_hi
  have hs1 : s ≤ 1 := by linarith
  have hgrad_eq : gradient f x = gradient (mexicanHatTilde a b) (r • polarRadialVec θ) := by
    rw [gradient_eq_mexicanHatTilde_of_lt_norm hext hx_lo, ← hx_pol]
  rw [hgrad_eq, gradient_mexicanHatTilde_polar (by omega) (by linarith) hx_hi]
  set β := θ + Real.log s
  set gr := -((a + 1 : ℕ) : ℝ) * s ^ a - (b : ℝ) * s ^ (b - 1) * (1 - Real.cos β) -
    s ^ (b - 1) * Real.sin β
  set gθ := s ^ b * Real.sin β / r
  have hpa : s ^ a ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1 (by omega)
  have hpb1 : s ^ (b - 1) ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1 (by omega)
  have hpb : s ^ b ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1 (by omega)
  have hcos_le : |1 - Real.cos β| ≤ 2 := by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one β])]
    linarith [Real.neg_one_le_cos β]
  have hgr_abs : |gr| ≤ ((a + 1 : ℝ) + 2 * (b : ℝ) + 1) * s ^ 2 := by
    have h1 : |-((a + 1 : ℕ) : ℝ) * s ^ a| ≤ (a + 1 : ℝ) * s ^ 2 := by
      rw [abs_mul, abs_neg, Nat.abs_cast, abs_of_nonneg (pow_nonneg hs0.le a)]
      push_cast; exact mul_le_mul_of_nonneg_left hpa (by positivity)
    have h2 : |(b : ℝ) * s ^ (b - 1) * (1 - Real.cos β)| ≤ 2 * (b : ℝ) * s ^ 2 := by
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg hs0.le _)]
      calc (b : ℝ) * s ^ (b - 1) * |1 - Real.cos β|
          ≤ (b : ℝ) * s ^ 2 * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpb1 (Nat.cast_nonneg b)) hcos_le
              (abs_nonneg _) (by positivity)
        _ = 2 * (b : ℝ) * s ^ 2 := by ring
    have h3 : |s ^ (b - 1) * Real.sin β| ≤ s ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs0.le _)]
      exact (mul_le_of_le_one_right (pow_nonneg hs0.le _) (Real.abs_sin_le_one β)).trans hpb1
    have htri : |gr| ≤ |-((a + 1 : ℕ) : ℝ) * s ^ a| +
        |(b : ℝ) * s ^ (b - 1) * (1 - Real.cos β)| + |s ^ (b - 1) * Real.sin β| := by
      dsimp only [gr]
      exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    linarith
  have hgθ_abs : |gθ| ≤ 2 * s ^ 2 := by
    dsimp only [gθ]
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hs0.le b), abs_of_pos (by linarith : 0 < r)]
    have hnum : s ^ b * |Real.sin β| ≤ s ^ 2 :=
      (mul_le_of_le_one_right (pow_nonneg hs0.le b) (Real.abs_sin_le_one β)).trans hpb
    rw [div_le_iff₀ (by linarith : 0 < r)]
    nlinarith [sq_nonneg s]
  calc ‖gr • polarRadialVec θ + gθ • polarTangentVec θ‖
      ≤ ‖gr • polarRadialVec θ‖ + ‖gθ • polarTangentVec θ‖ := norm_add_le _ _
    _ = |gr| + |gθ| := by simp [norm_smul]
    _ ≤ ((a + 2 * b + 4 : ℕ) : ℝ) * s ^ 2 := by push_cast; linarith

/-- Absence of stationary points in the open annulus `1 / 2 < ‖x‖ < 1` for any function agreeing
with `mexicanHatTilde a b` outside `Metric.ball 0 (1 / 2)` (`1 ≤ b`). -/
theorem gradient_ne_zero_of_norm_mem_Ioo {a b : ℕ} (hb : 1 ≤ b)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hext : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f y = mexicanHatTilde a b y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_lo : 1 / 2 < ‖x‖) (hx_hi : ‖x‖ < 1) :
    gradient f x ≠ 0 := by
  intro hzero
  obtain ⟨θ, hx_pol⟩ := exists_polarRadialVec x
  set r := ‖x‖
  set s := 1 - r
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < s := sub_pos.2 hx_hi
  have hgrad := gradient_mexicanHatTilde_polar (a := a) hb hr_pos hx_hi (θ := θ)
  rw [← hx_pol, ← gradient_eq_mexicanHatTilde_of_lt_norm hext hx_lo, hzero] at hgrad
  set β := θ + Real.log s
  have htan : 0 = s ^ b * Real.sin β / r := by
    have h := congrArg (fun v ↦ ⟪polarTangentVec θ, v⟫_ℝ) hgrad
    simpa [inner_add_right, inner_smul_right, inner_polarTangentVec_self] using h
  have hsin : Real.sin β = 0 := by
    have hmul : s ^ b * Real.sin β = 0 := (div_eq_zero_iff.1 htan.symm).resolve_right hr_pos.ne'
    exact (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero b hs_pos.ne')
  have hrad : 0 = -((a + 1 : ℕ) : ℝ) * s ^ a - (b : ℝ) * s ^ (b - 1) * (1 - Real.cos β) := by
    have h := congrArg (fun v ↦ ⟪polarRadialVec θ, v⟫_ℝ) hgrad
    simp only [inner_zero_right, inner_add_right, inner_smul_right, inner_polarRadialVec_self,
      inner_polarRadialVec_polarTangentVec, mul_one, mul_zero, add_zero] at h
    rw [show 1 - r = s from rfl, show θ + Real.log s = β from rfl, hsin, mul_zero, sub_zero] at h
    exact h
  have hterm1 : 0 < ((a + 1 : ℕ) : ℝ) * s ^ a :=
    mul_pos (by exact_mod_cast Nat.succ_pos a) (pow_pos hs_pos a)
  have hterm2 : 0 ≤ (b : ℝ) * s ^ (b - 1) * (1 - Real.cos β) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg b) (pow_nonneg hs_pos.le _))
      (sub_nonneg.2 (Real.cos_le_one β))
  linarith

/-! ### 4. Unit-Ball Trapping and Radial Convergence (`s_k → 0`) -/

/-- Explicit preconditioner damping threshold `δ₀ = max L (4 * (a + 2 * b + 4))` ensuring unit-step
descent and contraction inside the outer annulus `3 / 4 < ‖x‖ < 1`. -/
def spiralDeltaZero (a b : ℕ) (L : ℝ) : ℝ := max L (4 * ((a + 2 * b + 4 : ℕ) : ℝ))

/-- Definitional unfolding of `spiralDeltaZero`. -/
theorem spiralDeltaZero_def (a b : ℕ) (L : ℝ) :
    spiralDeltaZero a b L = max L (4 * ((a + 2 * b + 4 : ℕ) : ℝ)) := by rfl

/-- `spiralDeltaZero a b L` is strictly positive (in fact `≥ 16`). -/
theorem spiralDeltaZero_pos (a b : ℕ) (L : ℝ) : 0 < spiralDeltaZero a b L := by
  have h16 : (16 : ℝ) ≤ 4 * ((a + 2 * b + 4 : ℕ) : ℝ) := by
    have : (4 : ℝ) ≤ ((a + 2 * b + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 4 (a + 2 * b)
    linarith
  exact lt_of_lt_of_le (by norm_num) (h16.trans (le_max_right _ _))

/-- `L ≤ spiralDeltaZero a b L`. -/
theorem le_spiralDeltaZero_left (a b : ℕ) (L : ℝ) : L ≤ spiralDeltaZero a b L := le_max_left _ _

/-- `4 * (a + 2 * b + 4) ≤ spiralDeltaZero a b L`. -/
theorem le_spiralDeltaZero_right (a b : ℕ) (L : ℝ) :
    4 * ((a + 2 * b + 4 : ℕ) : ℝ) ≤ spiralDeltaZero a b L := le_max_right _ _

/-- Explicit unit-ball trapping, step-norm bound `‖x_{k+1} - x_k‖ ≤ (1 / 16) * s_k`, polar
reconstruction, and radial convergence `s_k → 0` for all three AdaGrad variants when
`δ ≥ spiralDeltaZero a b L` and `s₀ ∈ (0, 1 / 4)`. -/
theorem trapping_spiralDistSeq_of_le {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsLSmooth L f)
    (hext : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f x = mexicanHatTilde a b x)
    (variant : AdaGradVariant) {δ s₀ : ℝ} (hδ : spiralDeltaZero a b L ≤ δ)
    (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let θ₀ := -Real.log s₀
    let x₀ := (1 - s₀) • polarRadialVec θ₀
    let x := adaGradIter variant f δ 1 x₀
    (∀ k, 0 < spiralDistSeq x k ∧ spiralDistSeq x k ≤ s₀) ∧
      (∀ k, ‖x (k + 1) - x k‖ ≤ (1 / 16) * spiralDistSeq x k) ∧
      (∀ k, x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k)) ∧
      Tendsto (spiralDistSeq x) atTop (𝓝 0) := by
  intro θ₀ x₀ x
  obtain ⟨hs0_pos, hs0_lt⟩ := hs₀
  have hLδ : L ≤ δ := (le_spiralDeltaZero_left a b L).trans hδ
  have hMδ : 4 * ((a + 2 * b + 4 : ℕ) : ℝ) ≤ δ := (le_spiralDeltaZero_right a b L).trans hδ
  have hδ_pos : 0 < δ := hL.trans_le hLδ
  have hstep_cond : (1 : ℝ) / δ ≤ 1 / L := one_div_le_one_div_of_le hL hLδ
  have hanti := antitone_adaGradIter_val_of_isLSmooth hf variant hL zero_lt_one hδ_pos hstep_cond x₀
  have hx0_norm : ‖x₀‖ = 1 - s₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_polarRadialVec, mul_one]
  have hfx0 : f x₀ = s₀ ^ (a + 1) := by
    have hx0_compl : x₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, hx0_norm]; linarith
    rw [hext x₀ hx0_compl]
    exact mexicanHatTilde_polar_neg_log hs0_pos (by linarith)
  have hstep_le_of_inv : ∀ k, 0 < spiralDistSeq x k → spiralDistSeq x k ≤ s₀ →
      ‖x (k + 1) - x k‖ ≤ (1 / 16) * spiralDistSeq x k := fun k hsk_pos hsk_le ↦ by
    set sk := spiralDistSeq x k
    have hrk_gt : 3 / 4 < ‖x k‖ := by
      have : sk = 1 - ‖x k‖ := rfl
      linarith
    have hrk_lt : ‖x k‖ < 1 := by
      have : sk = 1 - ‖x k‖ := rfl
      linarith
    have hgrad_le := norm_gradient_eq_mexicanHatTilde_le hb hab hext (by linarith) hrk_lt
    set Γk := adaGradPrecond variant f δ 1 x₀ k
    let Gk := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Γk
    have hop : ‖Gk‖ ≤ 1 / δ :=
      (Matrix.l2_opNorm_toEuclideanCLM Γk).trans_le
        (norm_adaGradPrecond_le variant f hδ_pos 1 x₀ k)
    have hdiff : x (k + 1) - x k = -(Gk (gradient f (x k))) := by
      change adaGradIter variant f δ 1 x₀ (k + 1) - x k = _
      rw [adaGradIter_succ, one_smul, Matrix.toEuclideanCLM_apply]; abel
    rw [hdiff, norm_neg]
    calc ‖Gk (gradient f (x k))‖
        ≤ ‖Gk‖ * ‖gradient f (x k)‖ := Gk.le_opNorm _
      _ ≤ (1 / δ) * (((a + 2 * b + 4 : ℕ) : ℝ) * sk ^ 2) :=
          mul_le_mul hop hgrad_le (norm_nonneg _) (by positivity)
      _ = (((a + 2 * b + 4 : ℕ) : ℝ) / δ) * sk * sk := by ring
      _ ≤ (1 / 4) * (1 / 4) * sk := by
          have hdiv : ((a + 2 * b + 4 : ℕ) : ℝ) / δ ≤ 1 / 4 := by
            rw [div_le_iff₀ hδ_pos]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hdiv (hsk_le.trans hs0_lt.le) hsk_pos.le (by positivity)) hsk_pos.le
      _ = (1 / 16) * sk := by ring
  have hx0_eq : x 0 = x₀ := adaGradIter_zero variant f δ 1 x₀
  have htrap : ∀ k, 0 < spiralDistSeq x k ∧ spiralDistSeq x k ≤ s₀ := by
    intro k; induction k with
    | zero =>
      have hs0_eq : spiralDistSeq x 0 = s₀ := by
        rw [spiralDistSeq_apply, polarRadius_apply, hx0_eq, hx0_norm, sub_sub_cancel]
      exact ⟨hs0_eq ▸ hs0_pos, hs0_eq.le⟩
    | succ k ih =>
      obtain ⟨hsk_pos, hsk_le⟩ := ih
      have hstep_k := hstep_le_of_inv k hsk_pos hsk_le
      have htri_up : ‖x (k + 1)‖ ≤ ‖x k‖ + ‖x (k + 1) - x k‖ := by
        simpa using norm_add_le (x k) (x (k + 1) - x k)
      have htri_dn : ‖x k‖ - ‖x (k + 1)‖ ≤ ‖x (k + 1) - x k‖ := by
        have h := norm_add_le (x (k + 1)) (x k - x (k + 1))
        rw [add_sub_cancel, norm_sub_rev] at h; linarith
      have hsk_def : spiralDistSeq x k = 1 - ‖x k‖ := rfl
      have hsk1_def : spiralDistSeq x (k + 1) = 1 - ‖x (k + 1)‖ := rfl
      have hsk1_pos : 0 < spiralDistSeq x (k + 1) := by linarith
      have hrk1_gt : 1 / 2 < ‖x (k + 1)‖ := by linarith
      have hrk1_lt : ‖x (k + 1)‖ < 1 := by linarith
      have hx1_compl : x (k + 1) ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right]; linarith
      have hpow_le : (spiralDistSeq x (k + 1)) ^ (a + 1) ≤ s₀ ^ (a + 1) := by
        calc (spiralDistSeq x (k + 1)) ^ (a + 1)
            ≤ mexicanHatTilde a b (x (k + 1)) :=
              le_mexicanHatTilde_of_norm_eq (r := ‖x (k + 1)‖) (by linarith) hrk1_lt rfl
          _ = f (x (k + 1)) := (hext _ hx1_compl).symm
          _ ≤ f (x 0) := hanti (Nat.zero_le _)
          _ = s₀ ^ (a + 1) := by rw [hx0_eq, hfx0]
      have hsk1_le : spiralDistSeq x (k + 1) ≤ s₀ :=
        (pow_le_pow_iff_left₀ hsk1_pos.le hs0_pos.le (Nat.succ_ne_zero a)).1 hpow_le
      exact ⟨hsk1_pos, hsk1_le⟩
  have hstep_all : ∀ k, ‖x (k + 1) - x k‖ ≤ (1 / 16) * spiralDistSeq x k := fun k ↦
    hstep_le_of_inv k (htrap k).1 (htrap k).2
  have hne : ∀ k, x k ≠ 0 := fun k ↦ norm_ne_zero_iff.1 (by
    have h := (htrap k).2
    have : spiralDistSeq x k = 1 - ‖x k‖ := rfl
    linarith)
  have hpol_all : ∀ k, x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k) :=
    eq_polarRadius_smul_polarRadialVec (by rw [hx0_eq, hx0_norm]) hne
  have htend_s : Tendsto (spiralDistSeq x) atTop (𝓝 0) := by
    have hbdd := bddBelow_of_isLSmooth_eq_mexicanHatTilde hf hext
    have hsum := summable_norm_gradient_sq_of_isLSmooth hf hbdd variant hL zero_lt_one hδ_pos
      hstep_cond x₀
    have hgrad_sq_zero := hsum.tendsto_atTop_zero
    have hgrad_zero : Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hgrad_sq_zero
      rw [Real.sqrt_zero] at h
      exact h.congr fun k ↦ Real.sqrt_sq (norm_nonneg (gradient f (x k)))
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall 0 1 ∩ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) ⁻¹' Set.Ici (1 - s₀)
    have hK_comp : IsCompact K :=
      (isCompact_closedBall 0 1).inter_right (isClosed_Ici.preimage continuous_norm)
    have hx_mem_K : ∀ k, x k ∈ K := fun k ↦ by
      obtain ⟨hp, hle⟩ := htrap k
      have hsk_eq : spiralDistSeq x k = 1 - ‖x k‖ := rfl
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith
      · simp only [mem_preimage, mem_Ici]; linarith
    by_contra hnot
    have hex_eps : ∃ ε > 0, ∃ᶠ k in atTop, ε ≤ spiralDistSeq x k := by
      rw [Metric.tendsto_nhds] at hnot; push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      refine ⟨ε, hε, hfreq.mono fun k hk ↦ ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_pos (htrap k).1] at hk
    obtain ⟨ε, hε, hfreq⟩ := hex_eps
    let F : Filter ℕ := atTop ⊓ 𝓟 {k | ε ≤ spiralDistSeq x k}
    have hF_ne : F.NeBot := Filter.frequently_iff_neBot.1 hfreq
    have hmap_K : Filter.map x F ≤ 𝓟 K :=
      Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall hx_mem_K))
    obtain ⟨z, hzK, hz_cl⟩ := hK_comp.exists_mapClusterPt (f := F) hmap_K
    have hz_atTop : MapClusterPt z atTop x := hz_cl.mono inf_le_left
    have hz_grad : gradient f z = 0 := by
      by_contra hgz_ne
      have hgz_pos : 0 < ‖gradient f z‖ := norm_pos_iff.2 hgz_ne
      have hnhds : {y | ‖gradient f z‖ / 2 < ‖gradient f y‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const (continuous_norm.comp hf.continuous_gradient)).mem_nhds
          (show ‖gradient f z‖ / 2 < ‖gradient f z‖ by linarith)
      have hfreq_g := (mapClusterPt_iff_frequently.1 hz_atTop) _ hnhds
      have hev_g : ∀ᶠ k in atTop, ‖gradient f (x k)‖ < ‖gradient f z‖ / 2 :=
        hgrad_zero.eventually (gt_mem_nhds (by linarith))
      obtain ⟨k, hk1, hk2⟩ := (hfreq_g.and_eventually hev_g).exists
      linarith [show ‖gradient f z‖ / 2 < ‖gradient f (x k)‖ from hk1]
    have hz_norm_lo : 1 / 2 < ‖z‖ := by
      have : 1 - s₀ ≤ ‖z‖ := hzK.2
      linarith
    have hz_norm_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzK.1
    have hz_norm_eq : ‖z‖ = 1 := by
      rcases hz_norm_le.lt_or_eq with hlt | heq
      · exact absurd hz_grad (gradient_ne_zero_of_norm_mem_Ioo (by omega) hext hz_norm_lo hlt)
      · exact heq
    have hopen_z : {y : EuclideanSpace ℝ (Fin 2) | 1 - ‖y‖ < ε} ∈ 𝓝 z :=
      (isOpen_lt (continuous_const.sub continuous_norm) continuous_const).mem_nhds
        (by simp [hz_norm_eq, hε])
    have hfreq_F := (mapClusterPt_iff_frequently.1 hz_cl) _ hopen_z
    have hev_F : ∀ᶠ k in F, ε ≤ 1 - ‖x k‖ :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    obtain ⟨k, hk_lt, hk_ge⟩ := (hfreq_F.and_eventually hev_F).exists
    linarith [show 1 - ‖x k‖ < ε from hk_lt]
  exact ⟨htrap, hstep_all, hpol_all, htend_s⟩

/-- For sufficiently large `δ ≥ δ₀` and sufficiently small initial radial distance
`s₀ ∈ (0, s_max)` along `θ₀ = -log s₀`, all three AdaGrad variants with `η = 1` remain trapped in
the open unit ball (`0 < s_k ≤ s₀`) and approach the unit circle (`s_k → 0`, `r_k → 1`). -/
theorem trapping_and_tendsto_spiralDistSeq {a b : ℕ} (hb : 3 ≤ b) (hab : b - 1 < a)
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : IsLSmooth L f)
    (hext : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ,
      f x = mexicanHatTilde a b x) :
    ∃ δ₀ > 0, ∃ s_max ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∀ (variant : AdaGradVariant) {δ : ℝ}, δ₀ ≤ δ → ∀ {s₀ : ℝ}, s₀ ∈ Set.Ioo 0 s_max →
        let θ₀ := -Real.log s₀
        let x₀ := (1 - s₀) • polarRadialVec θ₀
        let x := adaGradIter variant f δ 1 x₀
        (∀ k, 0 < spiralDistSeq x k ∧ spiralDistSeq x k ≤ s₀) ∧
          (∀ k, x k = polarRadius (x k) • polarRadialVec (polarAngleSeq x θ₀ k)) ∧
          Tendsto (spiralDistSeq x) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ polarRadius (x k)) atTop (𝓝 1) := by
  refine ⟨spiralDeltaZero a b L, spiralDeltaZero_pos a b L, 1 / 4, ⟨by norm_num, le_rfl⟩,
    fun variant {δ} hδ {s₀} hs₀ ↦ ?_⟩
  obtain ⟨htrap, _, hpol, htend_s⟩ :=
    trapping_spiralDistSeq_of_le hb hab hL hf hext variant hδ hs₀
  have htend_r : Tendsto (fun k ↦ polarRadius (adaGradIter variant f δ 1
      ((1 - s₀) • polarRadialVec (-Real.log s₀)) k)) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub htend_s
    simpa [spiralDistSeq_apply] using hsub
  exact ⟨htrap, hpol, htend_s, htend_r⟩

end Papers.arxiv_2608_00482
