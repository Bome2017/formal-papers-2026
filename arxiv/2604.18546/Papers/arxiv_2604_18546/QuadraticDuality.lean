module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "Wasserstein
   Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk",
   arXiv:2604.18546 (v2), https://arxiv.org/abs/2604.18546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18546.StrongDuality
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quadratic Worst-Case CVaR Strong Duality

Formalization of Theorem 2 (`\label{thm:cvar_quad_dual}`) and Appendix A.1 of Feras Al Taha and
Eilyan Bitar, *Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional
Value-at-Risk* (`arXiv:2604.18546v2`):

1. **Quadratic loss and Assumption 1 (`quadLoss`, `quadLoss_satisfiesAssumption1`)**: for any
   `Q ∈ ℝ^{d × d}` and `q ∈ ℝ^d`, the quadratic loss `ℓ(z) = zᵀ Q z + 2 qᵀ z` satisfies
   `|ℓ(z)| ≤ C (1 + ‖z‖^2)` and therefore satisfies Assumption 1 (`\label{ass:obj}`) on every
   type-2 Wasserstein ball `wasserstein2Ball P₀ r` (`r ≥ 0`).
2. **Pencil matrix and dual domain (`pencilMatrix`, `quadDualDomain`)**: `Q_γ := γ I - Q` and
   `Γ := {γ ≥ 0 | Q_γ ≻ 0}`, together with nonemptiness (`quadDualDomain_nonempty`) and convexity
   (`convex_quadDualDomain`) when `Q` is symmetric.
3. **Closed-form conjugate envelope (`dualConjugatePhi_eq_of_mem_quadDualDomain`)**: for `γ ∈ Γ`,
   completing the square around `v⋆ = Q_γ⁻¹ (γ z + q)` yields
   `ϕ(τ, γ, z) = ((γ z + q)ᵀ Q_γ⁻¹ (γ z + q) - γ ‖z‖^2 - τ)_+`.
4. **Quadratic worst-case CVaR strong duality (`cvar_quad_strong_duality`)**: for `r > 0`,
   `α ∈ (0, 1]`, symmetric `Q`, and `q ∈ ℝ^d`, the worst-case CVaR is finite
   (`bddAbove_worstCaseCVaR_quadLoss`, `bddBelow_quadDual_image`) and equals the optimal value
   `quadDualOptValue P₀ r α Q q` of the convex dual program over `γ ∈ Γ`
   (`convexOn_cvar_quadDualIntegrand`).

## Main declarations

- `Papers.«arxiv-2604.18546».quadLoss`, `Papers.«arxiv-2604.18546».quadLoss_satisfiesAssumption1`.
- `Papers.«arxiv-2604.18546».pencilMatrix`, `Papers.«arxiv-2604.18546».quadDualDomain`,
  `Papers.«arxiv-2604.18546».quadDualDomain_nonempty`,
  `Papers.«arxiv-2604.18546».convex_quadDualDomain`.
- `Papers.«arxiv-2604.18546».quadDualIntegrand`, `Papers.«arxiv-2604.18546».quadDualOptValue`,
  `Papers.«arxiv-2604.18546».convexOn_cvar_quadDualIntegrand`.
- `Papers.«arxiv-2604.18546».cvar_quad_strong_duality`.

## Source correspondence

Source files: `Reformulation.tex` (`\label{sec:strong_dual}`) and
`Appendix.tex`:

- Equations `\eqref{eq:cvar_quad}`-`\eqref{eq:cvar_quad_dual}` and Theorem 2
  (`\label{thm:cvar_quad_dual}`, `Reformulation.tex:24-36`): `quadLoss`, `pencilMatrix`,
  `quadDualDomain`, `quadDualIntegrand`, `quadDualOptValue`, `cvar_quad_strong_duality`.
- Appendix A.1 (`Appendix.tex:5-101`): `quadLoss_satisfiesAssumption1`,
  `dualConjugatePhi_eq_of_mem_quadDualDomain`, and the boundary reduction from `γ ≥ 0` to `Γ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2604_18546

/-! ### 1. Quadratic loss, pencil matrix `Q_γ = γ I - Q`, and dual feasible set `Γ` -/

section QuadraticDefinitions

/-- Quadratic loss function `ℓ(z) = zᵀ Q z + 2 qᵀ z` on `EuclideanSpace ℝ (Fin d)` appearing
in Theorem 2 (`\label{eq:cvar_quad}`). -/
def quadLoss {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) + 2 * (q.ofLp ⬝ᵥ z.ofLp)

/-- Definitional unfolding of `quadLoss`. -/
theorem quadLoss_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    quadLoss Q q z = z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) + 2 * (q.ofLp ⬝ᵥ z.ofLp) :=
  rfl

/-- Pointwise evaluation of `quadLoss`. -/
@[simp, grind =]
theorem quadLoss_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    quadLoss Q q z = z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) + 2 * (q.ofLp ⬝ᵥ z.ofLp) :=
  rfl

/-- `quadLoss Q q` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_quadLoss {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    Continuous (quadLoss Q q) := by
  unfold quadLoss
  refine Continuous.add ?_ (continuous_const.mul ?_)
  · simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    refine ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul ?_
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  · simp only [dotProduct]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact continuous_const.mul ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- `quadLoss Q q` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_quadLoss {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    Measurable (quadLoss Q q) :=
  (continuous_quadLoss Q q).measurable

private lemma abs_ofLp_le_norm {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |z.ofLp i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma abs_dotProduct_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    |z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)| ≤ (∑ i : Fin d, ∑ j : Fin d, |M i j|) * ‖z‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul]
  have hi : |z.ofLp i| ≤ ‖z‖ := abs_ofLp_le_norm z i
  have hj : |z.ofLp j| ≤ ‖z‖ := abs_ofLp_le_norm z j
  calc |z.ofLp i| * (|M i j| * |z.ofLp j|)
      = |M i j| * (|z.ofLp i| * |z.ofLp j|) := by ring
    _ ≤ |M i j| * (‖z‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = |M i j| * ‖z‖ ^ 2 := by ring

private lemma abs_dotProduct_vec_le {d : ℕ} (q z : EuclideanSpace ℝ (Fin d)) :
    |q.ofLp ⬝ᵥ z.ofLp| ≤ (∑ i : Fin d, |q.ofLp i|) * ‖z‖ := by
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_ofLp_le_norm z i) (abs_nonneg _)

/-- Quadratic growth bound `|quadLoss Q q z| ≤ C * (1 + ‖z‖ ^ 2)` for a positive constant `C`. -/
theorem exists_quadLoss_growth_bound {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : EuclideanSpace ℝ (Fin d), |quadLoss Q q z| ≤ C * (1 + ‖z‖ ^ 2) := by
  let C : ℝ := (∑ i : Fin d, ∑ j : Fin d, |Q i j|) + 2 * (∑ i : Fin d, |q.ofLp i|) + 1
  have hQ_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |Q i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hq_nn : 0 ≤ ∑ i : Fin d, |q.ofLp i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨C, by linarith, fun z ↦ ?_⟩
  have h1 := abs_dotProduct_mulVec_le Q z
  have h2 := abs_dotProduct_vec_le q z
  have hnorm : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  have habs : |quadLoss Q q z| ≤ |z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)| + 2 * |q.ofLp ⬝ᵥ z.ofLp| := by
    rw [quadLoss_apply]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [C]
  nlinarith [sq_nonneg ‖z‖]

/-- `quadLoss Q q` is Bochner-integrable against any `P ∈ ℳ(ℝ^d)`. -/
theorem integrable_quadLoss {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsFiniteSecondMomentProb P) :
    Integrable (quadLoss Q q) P := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨C, _, hC⟩ := exists_quadLoss_growth_bound Q q
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ C * (1 + ‖z‖ ^ 2)) P :=
    ((integrable_const 1).add hP.integrable_norm_sq).const_mul C
  exact hdom.mono' (measurable_quadLoss Q q).aestronglyMeasurable
    (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hC z))

/-- `quadLoss Q q` satisfies Assumption 1 (`\label{ass:obj}`) on `wasserstein2Ball P₀ r` for any
`P₀ ∈ ℳ(ℝ^d)` and `0 ≤ r`. -/
theorem quadLoss_satisfiesAssumption1 {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 ≤ r) (Q : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    SatisfiesAssumption1 P₀ r (quadLoss Q q) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  obtain ⟨C, hC_pos, hC⟩ := exists_quadLoss_growth_bound Q q
  refine ⟨(continuous_quadLoss Q q).upperSemicontinuous, ?_, ?_⟩
  · let B₀ : ℝ := C * (1 + 2 * r ^ 2 + 2 * ∫ z, ‖z‖ ^ 2 ∂P₀)
    have hB₀_nn : 0 ≤ B₀ := by
      have : 0 ≤ ∫ z, ‖z‖ ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    refine lt_of_le_of_lt (iSup₂_le fun P hP ↦ ?_) (ENNReal.ofReal_lt_top (r := B₀))
    have : IsProbabilityMeasure P := hP.1.1
    have hint_pos : Integrable (fun z ↦ max (quadLoss Q q z) 0) P :=
      (integrable_quadLoss Q q hP.1).sup (integrable_const 0)
    have hint_dom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ C * (1 + ‖z‖ ^ 2)) P :=
      ((integrable_const 1).add hP.1.integrable_norm_sq).const_mul C
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all P fun _ ↦ le_max_right _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := integral_mono hint_pos hint_dom fun z ↦
      (max_le (le_abs_self _) (abs_nonneg _)).trans (hC z)
    rw [integral_const_mul, integral_add (integrable_const 1) hP.1.integrable_norm_sq,
      integral_const, probReal_univ, smul_eq_mul, mul_one] at hm
    have hmom := integral_norm_sq_le_of_mem_wasserstein2Ball hP₀ hr hP
    dsimp only [B₀]
    nlinarith
  · intro P hP
    have : IsProbabilityMeasure P := hP.1.1
    have hint_neg : Integrable (fun z ↦ max (-quadLoss Q q z) 0) P :=
      (integrable_quadLoss Q q hP.1).neg.sup (integrable_const 0)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_neg (ae_of_all P fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top

/-- Pencil matrix `Q_γ := γ I - Q` appearing in Theorem 2 (`\label{thm:cvar_quad_dual}`). -/
def pencilMatrix {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  γ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q

/-- Definitional unfolding of `pencilMatrix`. -/
theorem pencilMatrix_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) :
    pencilMatrix Q γ = γ • (1 : Matrix (Fin d) (Fin d) ℝ) - Q :=
  rfl

/-- `pencilMatrix Q γ` is symmetric when `Q` is symmetric. -/
theorem pencilMatrix_isSymm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (γ : ℝ) :
    (pencilMatrix Q γ).IsSymm := by
  rw [pencilMatrix_def]
  exact (Matrix.isSymm_one.smul γ).sub hQ

/-- `pencilMatrix Q γ` is Hermitian when `Q` is symmetric. -/
theorem pencilMatrix_isHermitian {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (γ : ℝ) :
    (pencilMatrix Q γ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (pencilMatrix_isSymm hQ γ)

/-- Dual feasible domain `Γ := {γ ∈ ℝ_+ | Q_γ ≻ 0}` appearing in Theorem 2
(`\label{eq:cvar_quad_dual}`). -/
def quadDualDomain {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {γ : ℝ | 0 ≤ γ ∧ (pencilMatrix Q γ).PosDef}

/-- Definitional unfolding of `quadDualDomain`. -/
theorem quadDualDomain_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    quadDualDomain Q = {γ : ℝ | 0 ≤ γ ∧ (pencilMatrix Q γ).PosDef} :=
  rfl

/-- Membership characterization for `quadDualDomain`. -/
@[simp, grind =]
theorem mem_quadDualDomain_iff {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ} :
    γ ∈ quadDualDomain Q ↔ 0 ≤ γ ∧ (pencilMatrix Q γ).PosDef :=
  Iff.rfl

/-- `quadDualDomain Q` is nonempty for every symmetric matrix `Q` (witnessed by
`γ₀ = ∑_{i, j} |Q_{i j}| + 1`). -/
theorem quadDualDomain_nonempty {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    (quadDualDomain Q).Nonempty := by
  let S : ℝ := ∑ i : Fin d, ∑ j : Fin d, |Q i j|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨S + 1, by linarith, ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (pencilMatrix_isHermitian hQ (S + 1)) fun x hx ↦ ?_
  rw [star_trivial, pencilMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hx_ne : ∃ i₀ : Fin d, x i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hx_ne
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simp only [dotProduct]
    have hle : x i₀ ^ 2 ≤ ∑ i : Fin d, x i * x i := by
      simpa only [sq] using
        Finset.single_le_sum (f := fun i : Fin d ↦ x i * x i)
          (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) hle
  have hxx_nn : 0 ≤ x ⬝ᵥ x := hxx_pos.le
  have hquad_le : x ⬝ᵥ (Q *ᵥ x) ≤ S * (x ⬝ᵥ x) := by
    refine (le_abs_self _).trans ?_
    dsimp only [S]
    simp only [dotProduct, Matrix.mulVec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul (s := Finset.univ)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul (s := Finset.univ)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_mul]
    have hi : x i ^ 2 ≤ ∑ k : Fin d, x k * x k := by
      simpa only [sq] using
        Finset.single_le_sum (f := fun k : Fin d ↦ x k * x k)
          (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
    have hj : x j ^ 2 ≤ ∑ k : Fin d, x k * x k := by
      simpa only [sq] using
        Finset.single_le_sum (f := fun k : Fin d ↦ x k * x k)
          (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ j)
    have hprod_sq : (|x i| * |x j|) ^ 2 ≤ (∑ k : Fin d, x k * x k) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs, pow_two (∑ k : Fin d, x k * x k)]
      exact mul_le_mul hi hj (sq_nonneg _) hxx_nn
    have hprod : |x i| * |x j| ≤ ∑ k : Fin d, x k * x k := by
      nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
    calc |x i| * (|Q i j| * |x j|)
        = |Q i j| * (|x i| * |x j|) := by ring
      _ ≤ |Q i j| * (∑ k : Fin d, x k * x k) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  nlinarith

/-- `quadDualDomain Q` is convex for every symmetric matrix `Q`. -/
theorem convex_quadDualDomain {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} :
    Convex ℝ (quadDualDomain Q) := by
  intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
  simp only [smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hγ₁.1) (mul_nonneg hb hγ₂.1), ?_⟩
  have hpencil : pencilMatrix Q (a * γ₁ + b * γ₂) =
      a • pencilMatrix Q γ₁ + b • pencilMatrix Q γ₂ := by
    simp only [pencilMatrix_def, smul_sub, smul_smul]
    calc (a * γ₁ + b * γ₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - Q
        = (a * γ₁) • 1 + (b * γ₂) • 1 - (a + b) • Q := by rw [add_smul, hab, one_smul]
      _ = (a * γ₁) • 1 + (b * γ₂) • 1 - (a • Q + b • Q) := by rw [add_smul]
      _ = ((a * γ₁) • 1 - a • Q) + ((b * γ₂) • 1 - b • Q) := by abel
  rw [hpencil]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    exact Matrix.PosDef.posSemidef_add (hγ₁.2.posSemidef.smul le_rfl) (hγ₂.2.smul hb_pos)
  · exact (hγ₁.2.smul ha_pos).add_posSemidef (hγ₂.2.posSemidef.smul hb)

/-- Dual integrand `(γ z + q)ᵀ Q_γ⁻¹ (γ z + q) + γ (r^2 / α - ‖z‖^2)` appearing inside the
nominal CVaR in Theorem 2 (`\label{eq:cvar_quad_dual}`). -/
def quadDualIntegrand {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d))
    (r α γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (γ • z + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z + q).ofLp) +
    γ * (r ^ 2 / α - ‖z‖ ^ 2)

/-- Definitional unfolding of `quadDualIntegrand`. -/
theorem quadDualIntegrand_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (r α γ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    quadDualIntegrand Q q r α γ z =
      (γ • z + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z + q).ofLp) +
        γ * (r ^ 2 / α - ‖z‖ ^ 2) :=
  rfl

/-- `quadDualIntegrand Q q r α γ` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_quadDualIntegrand {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (r α γ : ℝ) :
    Continuous (quadDualIntegrand Q q r α γ) := by
  unfold quadDualIntegrand
  refine Continuous.add ?_ (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))
  have hlin : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (γ • z + q).ofLp :=
    (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  refine ((continuous_apply i).comp hlin).mul ?_
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact continuous_const.mul ((continuous_apply j).comp hlin)

/-- `quadDualIntegrand Q q r α γ` is Bochner-integrable against any `P ∈ ℳ(ℝ^d)`. -/
theorem integrable_quadDualIntegrand {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (r α γ : ℝ) {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsFiniteSecondMomentProb P) :
    Integrable (quadDualIntegrand Q q r α γ) P := by
  have : IsProbabilityMeasure P := hP.1
  let M : Matrix (Fin d) (Fin d) ℝ := (pencilMatrix Q γ)⁻¹
  let CM : ℝ := ∑ i : Fin d, ∑ j : Fin d, |M i j|
  have hCM_nn : 0 ≤ CM := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  let K : ℝ := CM * (2 * γ ^ 2 + 2 * ‖q‖ ^ 2) + |γ| * (|r ^ 2 / α| + 1)
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ K * (1 + ‖z‖ ^ 2)) P :=
    ((integrable_const 1).add hP.integrable_norm_sq).const_mul K
  refine hdom.mono' (continuous_quadDualIntegrand Q q r α γ).aestronglyMeasurable
    (ae_of_all P fun z ↦ ?_)
  rw [Real.norm_eq_abs, quadDualIntegrand_def]
  have h1 : |(γ • z + q).ofLp ⬝ᵥ (M *ᵥ (γ • z + q).ofLp)| ≤ CM * ‖γ • z + q‖ ^ 2 :=
    abs_dotProduct_mulVec_le M (γ • z + q)
  have hnorm_lin : ‖γ • z + q‖ ≤ |γ| * ‖z‖ + ‖q‖ := by
    calc ‖γ • z + q‖ ≤ ‖γ • z‖ + ‖q‖ := norm_add_le _ _
      _ = |γ| * ‖z‖ + ‖q‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hnorm_sq : ‖γ • z + q‖ ^ 2 ≤ 2 * (γ ^ 2 * ‖z‖ ^ 2 + ‖q‖ ^ 2) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm_lin 2
    nlinarith [sq_nonneg (|γ| * ‖z‖ - ‖q‖), sq_abs γ]
  have h1' : |(γ • z + q).ofLp ⬝ᵥ (M *ᵥ (γ • z + q).ofLp)| ≤
      CM * (2 * (γ ^ 2 * ‖z‖ ^ 2 + ‖q‖ ^ 2)) :=
    h1.trans (mul_le_mul_of_nonneg_left hnorm_sq hCM_nn)
  have h2 : |γ * (r ^ 2 / α - ‖z‖ ^ 2)| ≤ |γ| * (|r ^ 2 / α| + ‖z‖ ^ 2) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    calc |r ^ 2 / α - ‖z‖ ^ 2| ≤ |r ^ 2 / α| + |‖z‖ ^ 2| := abs_sub _ _
      _ = |r ^ 2 / α| + ‖z‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖z‖)]
  have habs : |(γ • z + q).ofLp ⬝ᵥ (M *ᵥ (γ • z + q).ofLp) + γ * (r ^ 2 / α - ‖z‖ ^ 2)| ≤
      |(γ • z + q).ofLp ⬝ᵥ (M *ᵥ (γ • z + q).ofLp)| + |γ * (r ^ 2 / α - ‖z‖ ^ 2)| :=
    abs_add_le _ _
  have hquad_le : 2 * (γ ^ 2 * ‖z‖ ^ 2 + ‖q‖ ^ 2) ≤ (2 * γ ^ 2 + 2 * ‖q‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg γ, sq_nonneg ‖z‖, sq_nonneg ‖q‖]
  have hCM_quad : CM * (2 * (γ ^ 2 * ‖z‖ ^ 2 + ‖q‖ ^ 2)) ≤
      CM * (2 * γ ^ 2 + 2 * ‖q‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hquad_le hCM_nn
  have h2' : |γ * (r ^ 2 / α - ‖z‖ ^ 2)| ≤ |γ| * (|r ^ 2 / α| + 1) * (1 + ‖z‖ ^ 2) := by
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg ‖z‖, abs_nonneg (r ^ 2 / α)]) (abs_nonneg γ)
  calc |(γ • z + q).ofLp ⬝ᵥ (M *ᵥ (γ • z + q).ofLp) + γ * (r ^ 2 / α - ‖z‖ ^ 2)|
      ≤ |(γ • z + q).ofLp ⬝ᵥ (M *ᵥ (γ • z + q).ofLp)| + |γ * (r ^ 2 / α - ‖z‖ ^ 2)| := habs
    _ ≤ CM * (2 * γ ^ 2 + 2 * ‖q‖ ^ 2) * (1 + ‖z‖ ^ 2) +
          |γ| * (|r ^ 2 / α| + 1) * (1 + ‖z‖ ^ 2) := add_le_add (h1'.trans hCM_quad) h2'
    _ = K * (1 + ‖z‖ ^ 2) := by dsimp only [K]; ring

/-- Optimal value of the dual convex program on the right-hand side of Theorem 2
(`\label{eq:cvar_quad_dual}`). -/
def quadDualOptValue {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r α : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun γ ↦ cvar P₀ α (quadDualIntegrand Q q r α γ)) '' quadDualDomain Q)

/-- Definitional unfolding of `quadDualOptValue`. -/
theorem quadDualOptValue_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r α : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    quadDualOptValue P₀ r α Q q =
      sInf ((fun γ ↦ cvar P₀ α (quadDualIntegrand Q q r α γ)) '' quadDualDomain Q) :=
  rfl

end QuadraticDefinitions

/-! ### 2. Exact Moreau envelope on `Γ` and characterization outside `Γ` -/

section EnvelopeAndBoundary

private lemma norm_sub_sq_dotProduct {d : ℕ} (v z : EuclideanSpace ℝ (Fin d)) :
    ‖v - z‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp - 2 * (z.ofLp ⬝ᵥ v.ofLp) + z.ofLp ⬝ᵥ z.ofLp := by
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin d), inner ℝ a b = a.ofLp ⬝ᵥ b.ofLp := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [← real_inner_self_eq_norm_sq, hinner, WithLp.ofLp_sub, dotProduct_sub, sub_dotProduct,
    sub_dotProduct, dotProduct_comm v.ofLp z.ofLp]
  ring

private lemma quadLoss_sub_quad_eq_pencil {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (τ γ : ℝ) (v z : EuclideanSpace ℝ (Fin d)) :
    quadLoss Q q v - τ - γ * ‖v - z‖ ^ 2 =
      -(v.ofLp ⬝ᵥ (pencilMatrix Q γ *ᵥ v.ofLp)) +
        2 * ((γ • z + q).ofLp ⬝ᵥ v.ofLp) - γ * ‖z‖ ^ 2 - τ := by
  have hnorm_z : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [quadLoss_apply, norm_sub_sq_dotProduct, hnorm_z, pencilMatrix_def, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private lemma complete_square_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (u v : Fin d → ℝ) :
    -(v ⬝ᵥ (M *ᵥ v)) + 2 * (u ⬝ᵥ v) =
      u ⬝ᵥ (M⁻¹ *ᵥ u) - (v - M⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ (v - M⁻¹ *ᵥ u)) := by
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hsymm : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  set w : Fin d → ℝ := M⁻¹ *ᵥ u
  have hMw : M *ᵥ w = u := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hwMv : w ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hMw]
  have huw : u ⬝ᵥ w = w ⬝ᵥ u := dotProduct_comm u w
  rw [Matrix.mulVec_sub, hMw, dotProduct_sub, sub_dotProduct, sub_dotProduct, hwMv,
    dotProduct_comm v u, huw]
  ring

/-- Closed-form expression for `dualConjugatePhi (quadLoss Q q) τ γ z` when `γ ∈ quadDualDomain Q`
(`\label{eq:phi_soln}`). -/
theorem dualConjugatePhi_eq_of_mem_quadDualDomain {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (q : EuclideanSpace ℝ (Fin d)) (τ : ℝ) {γ : ℝ} (hγ : γ ∈ quadDualDomain Q)
    (z : EuclideanSpace ℝ (Fin d)) :
    dualConjugatePhi (quadLoss Q q) τ γ z =
      ((max ((γ • z + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z + q).ofLp) -
        γ * ‖z‖ ^ 2 - τ) 0 : ℝ) : EReal) := by
  let M : Matrix (Fin d) (Fin d) ℝ := pencilMatrix Q γ
  let u : Fin d → ℝ := (γ • z + q).ofLp
  let rhs : ℝ := u ⬝ᵥ (M⁻¹ *ᵥ u) - γ * ‖z‖ ^ 2 - τ
  refine le_antisymm ?_ ?_
  · refine iSup_le fun v ↦ ?_
    rw [EReal.coe_le_coe_iff]
    rcases le_or_gt 0 (quadLoss Q q v - τ) with hv | hv
    · rw [max_eq_left hv]
      have hsq := complete_square_posDef hγ.2 u v.ofLp
      have hquad_nn : 0 ≤ (v.ofLp - M⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ (v.ofLp - M⁻¹ *ᵥ u)) := by
        simpa using hγ.2.posSemidef.dotProduct_mulVec_nonneg (v.ofLp - M⁻¹ *ᵥ u)
      have hle : quadLoss Q q v - τ - γ * ‖v - z‖ ^ 2 ≤ rhs := by
        rw [quadLoss_sub_quad_eq_pencil]
        change -(v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)) + 2 * (u ⬝ᵥ v.ofLp) - γ * ‖z‖ ^ 2 - τ ≤
          u ⬝ᵥ (M⁻¹ *ᵥ u) - γ * ‖z‖ ^ 2 - τ
        linarith
      exact hle.trans (le_max_left _ _)
    · rw [max_eq_right hv.le]
      have hnn : 0 ≤ γ * ‖v - z‖ ^ 2 := mul_nonneg hγ.1 (sq_nonneg _)
      exact (by linarith : 0 - γ * ‖v - z‖ ^ 2 ≤ 0).trans (le_max_right _ _)
  · rcases le_or_gt rhs 0 with hrhs | hrhs
    · rw [max_eq_right hrhs]
      exact dualConjugatePhi_nonneg (quadLoss Q q) τ γ z
    · rw [max_eq_left hrhs.le]
      let vStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M⁻¹ *ᵥ u)
      refine le_iSup_of_le vStar ?_
      rw [EReal.coe_le_coe_iff]
      have heq : quadLoss Q q vStar - τ - γ * ‖vStar - z‖ ^ 2 = rhs := by
        rw [quadLoss_sub_quad_eq_pencil]
        have hv : vStar.ofLp = M⁻¹ *ᵥ u := rfl
        change -(vStar.ofLp ⬝ᵥ (M *ᵥ vStar.ofLp)) + 2 * (u ⬝ᵥ vStar.ofLp) - γ * ‖z‖ ^ 2 - τ = rhs
        rw [complete_square_posDef hγ.2 u vStar.ofLp, hv, sub_self, Matrix.mulVec_zero,
          dotProduct_zero, sub_zero]
      have hv_pos : 0 ≤ quadLoss Q q vStar - τ := by
        have hnn : 0 ≤ γ * ‖vStar - z‖ ^ 2 := mul_nonneg hγ.1 (sq_nonneg _)
        linarith
      rw [max_eq_left hv_pos, heq]

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ x) :
    x = ⊤ := by
  induction x using EReal.rec with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r =>
      have h1 := EReal.coe_le_coe_iff.mp (h (r + 1))
      linarith
  | top => rfl

private lemma cvarDualObj_eq_top_of_not_posSemidef {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {α : ℝ}
    (hα0 : 0 < α) (r : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin d)) (τ γ : ℝ) (hnot : ¬ (pencilMatrix Q γ).PosSemidef) :
    cvarDualObj P₀ r α (quadLoss Q q) τ γ = ⊤ := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hphi_top : ∀ z : EuclideanSpace ℝ (Fin d),
      dualConjugatePhi (quadLoss Q q) τ γ z = ⊤ := by
    intro z
    refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hnot
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot (pencilMatrix_isHermitian hQ γ)
    rw [star_trivial] at hw
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    let a : ℝ := -(w ⬝ᵥ (pencilMatrix Q γ *ᵥ w))
    have ha : 0 < a := neg_pos.mpr hw
    let b : ℝ := 2 * ((Q *ᵥ z.ofLp) ⬝ᵥ w + q.ofLp ⬝ᵥ w)
    let c : ℝ := quadLoss Q q z - τ
    obtain ⟨N, hN⟩ := exists_nat_gt ((|b| + |c| + |M| + 1) / a)
    let t : ℝ := (N : ℝ)
    have ht_nn : 0 ≤ t := Nat.cast_nonneg N
    have ht_gt : (|b| + |c| + |M| + 1) / a < t := hN
    have hat_gt : |b| + |c| + |M| + 1 < t * a := (div_lt_iff₀ ha).mp ht_gt
    have ht_ge_one : 1 ≤ t := by
      have hpos : 0 < |b| + |c| + |M| + 1 := by
        linarith [abs_nonneg b, abs_nonneg c, abs_nonneg M]
      by_contra hlt
      push Not at hlt
      have hlt' : (N : ℝ) < (1 : ℕ) := by simpa [t] using hlt
      have hN0 : N = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt')
      have ht0 : t = 0 := by simp [t, hN0]
      rw [ht0, zero_mul] at hat_gt
      linarith
    have hquad_ge : M ≤ a * t ^ 2 + b * t + c := by
      have ht_le_sq : t ≤ t ^ 2 := by nlinarith
      have hb_le : -(|b| * t) ≤ b * t := by
        have := neg_abs_le (b * t)
        rwa [abs_mul, abs_of_nonneg ht_nn] at this
      have hc_le : -|c| ≤ c := neg_abs_le c
      have hat2 : (|b| + |c| + |M| + 1) * t ≤ a * t ^ 2 := by
        calc (|b| + |c| + |M| + 1) * t ≤ (t * a) * t := mul_le_mul_of_nonneg_right hat_gt.le ht_nn
          _ = a * t ^ 2 := by ring
      have hbt_le : |b| * t ≤ |b| * t ^ 2 := mul_le_mul_of_nonneg_left ht_le_sq (abs_nonneg b)
      have hc_t : |c| ≤ |c| * t ^ 2 := by
        calc |c| = |c| * 1 := (mul_one _).symm
          _ ≤ |c| * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c)
      have hM_t : |M| ≤ |M| * t ^ 2 := by
        calc |M| = |M| * 1 := (mul_one _).symm
          _ ≤ |M| * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg M)
      have hM_le : M ≤ |M| := le_abs_self M
      have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    let v : EuclideanSpace ℝ (Fin d) := z + t • u
    have hval : quadLoss Q q v - τ - γ * ‖v - z‖ ^ 2 = a * t ^ 2 + b * t + c := by
      have hv_sub : v - z = t • u := add_sub_cancel_left z (t • u)
      have hnorm_tu : ‖t • u‖ ^ 2 = t ^ 2 * (w ⬝ᵥ w) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hQ_symm : w ⬝ᵥ (Q *ᵥ z.ofLp) = (Q *ᵥ z.ofLp) ⬝ᵥ w := dotProduct_comm _ _
      have hzQu : z.ofLp ⬝ᵥ (Q *ᵥ w) = (Q *ᵥ z.ofLp) ⬝ᵥ w := by
        have hsymm : Qᵀ = Q := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.isHermitian_iff_isSymm.mpr hQ).eq
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
      rw [hv_sub, hnorm_tu, quadLoss_apply]
      dsimp only [v, u, a, b, c]
      simp only [quadLoss_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        pencilMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, smul_dotProduct, hzQu, hQ_symm]
      ring
    refine le_iSup_of_le v ?_
    rw [EReal.coe_le_coe_iff]
    exact hquad_ge.trans (hval ▸ sub_le_sub_right (le_max_left (quadLoss Q q v - τ) 0) _)
  rw [cvarDualObj_def]
  have hlint : ∫⁻ z, (dualConjugatePhi (quadLoss Q q) τ γ z).toENNReal ∂P₀ = ⊤ := by
    simp_rw [hphi_top, EReal.toENNReal_top]
    rw [lintegral_const, measure_univ, mul_one]
  rw [hlint, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
    EReal.coe_mul_top_of_pos (inv_pos.mpr hα0), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private lemma dualConjugatePhi_convex_gamma {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (z : EuclideanSpace ℝ (Fin d)) {γ₁ γ₂ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    dualConjugatePhi ℓ τ (θ * γ₁ + (1 - θ) * γ₂) z ≤
      ((θ : ℝ) : EReal) * dualConjugatePhi ℓ τ γ₁ z +
        ((1 - θ : ℝ) : EReal) * dualConjugatePhi ℓ τ γ₂ z := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine iSup_le fun v ↦ ?_
  have hpt : max (ℓ v - τ) 0 - (θ * γ₁ + (1 - θ) * γ₂) * ‖v - z‖ ^ 2 =
      θ * (max (ℓ v - τ) 0 - γ₁ * ‖v - z‖ ^ 2) +
        (1 - θ) * (max (ℓ v - τ) 0 - γ₂ * ‖v - z‖ ^ 2) := by ring
  rw [hpt, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  have hle₁ : ((max (ℓ v - τ) 0 - γ₁ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤
      dualConjugatePhi ℓ τ γ₁ z :=
    le_iSup (fun w ↦ ((max (ℓ w - τ) 0 - γ₁ * ‖w - z‖ ^ 2 : ℝ) : EReal)) v
  have hle₂ : ((max (ℓ v - τ) 0 - γ₂ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤
      dualConjugatePhi ℓ τ γ₂ z :=
    le_iSup (fun w ↦ ((max (ℓ w - τ) 0 - γ₂ * ‖w - z‖ ^ 2 : ℝ) : EReal)) v
  have hm₁ : ((θ : ℝ) : EReal) * ((max (ℓ v - τ) 0 - γ₁ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤
      ((θ : ℝ) : EReal) * dualConjugatePhi ℓ τ γ₁ z := by
    rw [← EReal.coe_mul]
    induction hφ₁ : dualConjugatePhi ℓ τ γ₁ z using EReal.rec with
    | bot =>
        rw [hφ₁] at hle₁
        exact absurd hle₁ (not_le_of_gt (EReal.bot_lt_coe _))
    | coe r =>
        rw [hφ₁] at hle₁
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hle₁) hθ0.le
    | top =>
        rw [EReal.coe_mul_top_of_pos hθ0]
        exact le_top
  have hm₂ : ((1 - θ : ℝ) : EReal) * ((max (ℓ v - τ) 0 - γ₂ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤
      ((1 - θ : ℝ) : EReal) * dualConjugatePhi ℓ τ γ₂ z := by
    rw [← EReal.coe_mul]
    induction hφ₂ : dualConjugatePhi ℓ τ γ₂ z using EReal.rec with
    | bot =>
        rw [hφ₂] at hle₂
        exact absurd hle₂ (not_le_of_gt (EReal.bot_lt_coe _))
    | coe r =>
        rw [hφ₂] at hle₂
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hle₂) h1θ.le
    | top =>
        rw [EReal.coe_mul_top_of_pos h1θ]
        exact le_top
  exact add_le_add hm₁ hm₂

private lemma toENNReal_coe_mul_of_nonneg {c : ℝ} (hc : 0 < c) {x : EReal} (hx : 0 ≤ x) :
    (((c : ℝ) : EReal) * x).toENNReal = ENNReal.ofReal c * x.toENNReal := by
  have hx_bot : x ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hx).ne'
  by_cases hx_top : x = ⊤
  · rw [hx_top, EReal.coe_mul_top_of_pos hc, EReal.toENNReal_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  · have hx_eq : x = ((x.toReal : ℝ) : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    rw [hx_eq, ← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ENNReal.ofReal_mul hc.le]

private lemma toENNReal_add_of_nonneg' {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b).toENNReal = a.toENNReal + b.toENNReal := by
  have ha_bot : a ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) ha).ne'
  have hb_bot : b ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hb).ne'
  by_cases ha_top : a = ⊤
  · rw [ha_top, EReal.top_add_of_ne_bot hb_bot]
    simp
  · by_cases hb_top : b = ⊤
    · rw [hb_top, EReal.add_top_of_ne_bot ha_bot]
      simp
    · have ha_eq : a = ((a.toReal : ℝ) : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
      have hb_eq : b = ((b.toReal : ℝ) : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
      rw [ha_eq, hb_eq, ← EReal.coe_add, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        EReal.real_coe_toENNReal,
        ENNReal.ofReal_add (EReal.toReal_nonneg ha) (EReal.toReal_nonneg hb)]

private lemma ereal_mul_nonneg {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : 0 ≤ x) :
    0 ≤ ((c : ℝ) : EReal) * x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · induction x using EReal.rec with
    | bot => exact absurd hx (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe r =>
        rw [← EReal.coe_mul, EReal.coe_nonneg]
        exact mul_nonneg hc (EReal.coe_nonneg.mp hx)
    | top =>
        rw [EReal.coe_mul_top_of_pos hc_pos]
        exact le_top

private lemma cvarDualObj_convex_gamma_of_finite {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} {r α : ℝ} (hα0 : 0 < α)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) {γ₁ γ₂ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hfin₁ : cvarDualObj P₀ r α ℓ τ γ₁ ≠ ⊤) (hfin₂ : cvarDualObj P₀ r α ℓ τ γ₂ ≠ ⊤) :
    cvarDualObj P₀ r α ℓ τ (θ * γ₁ + (1 - θ) * γ₂) ≤
      (((θ * (cvarDualObj P₀ r α ℓ τ γ₁).toReal +
        (1 - θ) * (cvarDualObj P₀ r α ℓ τ γ₂).toReal : ℝ) : EReal)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα0
  let I : ℝ → ℝ≥0∞ := fun γ ↦ ∫⁻ z, (dualConjugatePhi ℓ τ γ z).toENNReal ∂P₀
  have hI_ne_top : ∀ γ, cvarDualObj P₀ r α ℓ τ γ ≠ ⊤ → I γ ≠ ⊤ := by
    intro γ hfin htop
    apply hfin
    rw [cvarDualObj_def]
    dsimp only [I] at htop ⊢
    rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.coe_mul_top_of_pos hα_inv_pos, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hI₁ : I γ₁ ≠ ⊤ := hI_ne_top γ₁ hfin₁
  have hI₂ : I γ₂ ≠ ⊤ := hI_ne_top γ₂ hfin₂
  have hpt : ∀ z, (dualConjugatePhi ℓ τ (θ * γ₁ + (1 - θ) * γ₂) z).toENNReal ≤
      ENNReal.ofReal θ * (dualConjugatePhi ℓ τ γ₁ z).toENNReal +
        ENNReal.ofReal (1 - θ) * (dualConjugatePhi ℓ τ γ₂ z).toENNReal := by
    intro z
    have h1 := EReal.toENNReal_le_toENNReal
      (dualConjugatePhi_convex_gamma ℓ τ z (γ₁ := γ₁) (γ₂ := γ₂) hθ0 hθ1)
    have hnn₁ := ereal_mul_nonneg hθ0.le (dualConjugatePhi_nonneg ℓ τ γ₁ z)
    have hnn₂ := ereal_mul_nonneg h1θ.le (dualConjugatePhi_nonneg ℓ τ γ₂ z)
    rw [toENNReal_add_of_nonneg' hnn₁ hnn₂,
      toENNReal_coe_mul_of_nonneg hθ0 (dualConjugatePhi_nonneg ℓ τ γ₁ z),
      toENNReal_coe_mul_of_nonneg h1θ (dualConjugatePhi_nonneg ℓ τ γ₂ z)] at h1
    exact h1
  have hm₁ : Measurable fun z ↦ ENNReal.ofReal θ * (dualConjugatePhi ℓ τ γ₁ z).toENNReal :=
    (measurable_dualConjugatePhi ℓ τ γ₁).ereal_toENNReal.const_mul _
  have hm₂ : Measurable fun z ↦ ENNReal.ofReal (1 - θ) * (dualConjugatePhi ℓ τ γ₂ z).toENNReal :=
    (measurable_dualConjugatePhi ℓ τ γ₂).ereal_toENNReal.const_mul _
  have hlint : I (θ * γ₁ + (1 - θ) * γ₂) ≤
      ENNReal.ofReal θ * I γ₁ + ENNReal.ofReal (1 - θ) * I γ₂ := by
    calc I (θ * γ₁ + (1 - θ) * γ₂)
        ≤ ∫⁻ z, (ENNReal.ofReal θ * (dualConjugatePhi ℓ τ γ₁ z).toENNReal +
            ENNReal.ofReal (1 - θ) * (dualConjugatePhi ℓ τ γ₂ z).toENNReal) ∂P₀ :=
          lintegral_mono (μ := P₀) hpt
      _ = (∫⁻ z, ENNReal.ofReal θ * (dualConjugatePhi ℓ τ γ₁ z).toENNReal ∂P₀) +
            ∫⁻ z, ENNReal.ofReal (1 - θ) * (dualConjugatePhi ℓ τ γ₂ z).toENNReal ∂P₀ :=
          lintegral_add_left hm₁ _
      _ = ENNReal.ofReal θ * I γ₁ + ENNReal.ofReal (1 - θ) * I γ₂ := by
          rw [lintegral_const_mul _ (measurable_dualConjugatePhi ℓ τ γ₁).ereal_toENNReal,
            lintegral_const_mul _ (measurable_dualConjugatePhi ℓ τ γ₂).ereal_toENNReal]
  have hereal := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint
  have hI₁_eq : ((I γ₁ : ℝ≥0∞) : EReal) = ((I γ₁).toReal : EReal) :=
    (EReal.coe_ennreal_toReal hI₁).symm
  have hI₂_eq : ((I γ₂ : ℝ≥0∞) : EReal) = ((I γ₂).toReal : EReal) :=
    (EReal.coe_ennreal_toReal hI₂).symm
  have hθ_eq : ((ENNReal.ofReal θ : ℝ≥0∞) : EReal) = (θ : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hθ0.le]
  have h1θ_eq : ((ENNReal.ofReal (1 - θ) : ℝ≥0∞) : EReal) = ((1 - θ : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left h1θ.le]
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, hθ_eq, h1θ_eq,
    hI₁_eq, hI₂_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hereal
  have hI_comb : I (θ * γ₁ + (1 - θ) * γ₂) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₁,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₂⟩) hlint
  have hD_eq : ∀ γ, I γ ≠ ⊤ →
      cvarDualObj P₀ r α ℓ τ γ = ((τ + α⁻¹ * (γ * r ^ 2 + (I γ).toReal) : ℝ) : EReal) := by
    intro γ hI
    rw [cvarDualObj_def]
    dsimp only [I]
    rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
  have hD_real : ∀ γ, I γ ≠ ⊤ →
      (cvarDualObj P₀ r α ℓ τ γ).toReal = τ + α⁻¹ * (γ * r ^ 2 + (I γ).toReal) := by
    intro γ hI
    rw [hD_eq γ hI, EReal.toReal_coe]
  rw [hD_eq _ hI_comb, hD_real γ₁ hI₁, hD_real γ₂ hI₂, EReal.coe_le_coe_iff]
  have hI_comb_eq : ((I (θ * γ₁ + (1 - θ) * γ₂) : ℝ≥0∞) : EReal) =
      ((I (θ * γ₁ + (1 - θ) * γ₂)).toReal : EReal) :=
    (EReal.coe_ennreal_toReal hI_comb).symm
  rw [hI_comb_eq, EReal.coe_le_coe_iff] at hereal
  have hα_inv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hmul : α⁻¹ * ((θ * γ₁ + (1 - θ) * γ₂) * r ^ 2 + (I (θ * γ₁ + (1 - θ) * γ₂)).toReal) ≤
      α⁻¹ * ((θ * γ₁ + (1 - θ) * γ₂) * r ^ 2 + (θ * (I γ₁).toReal + (1 - θ) * (I γ₂).toReal)) :=
    mul_le_mul_of_nonneg_left (by linarith) hα_inv_nn
  linarith

private lemma cvarDualObj_eq_cvar_quadDualIntegrand {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {Q : Matrix (Fin d) (Fin d) ℝ}
    (q : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : γ ∈ quadDualDomain Q) :
    (⨅ τ : ℝ, cvarDualObj P₀ r α (quadLoss Q q) τ γ) =
      ((cvar P₀ α (quadDualIntegrand Q q r α γ) : ℝ) : EReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  let f : EuclideanSpace ℝ (Fin d) → ℝ := quadDualIntegrand Q q r α γ
  have hf_int : Integrable f P₀ := integrable_quadDualIntegrand Q q r α γ hP₀
  have hshift : ∀ τ_bar : ℝ,
      cvarDualObj P₀ r α (quadLoss Q q) (τ_bar - γ * r ^ 2 / α) γ =
        ((τ_bar + α⁻¹ * ∫ z, max (f z - τ_bar) 0 ∂P₀ : ℝ) : EReal) := by
    intro τ_bar
    have hphi : ∀ z, (dualConjugatePhi (quadLoss Q q) (τ_bar - γ * r ^ 2 / α) γ z).toENNReal =
        ENNReal.ofReal (max (f z - τ_bar) 0) := by
      intro z
      rw [dualConjugatePhi_eq_of_mem_quadDualDomain q (τ_bar - γ * r ^ 2 / α) hγ z,
        EReal.real_coe_toENNReal]
      congr 2
      dsimp only [f, quadDualIntegrand]
      ring
    have hint_pos : Integrable (fun z ↦ max (f z - τ_bar) 0) P₀ :=
      (hf_int.sub (integrable_const τ_bar)).sup (integrable_const 0)
    have hlint : ∫⁻ z, (dualConjugatePhi (quadLoss Q q) (τ_bar - γ * r ^ 2 / α) γ z).toENNReal ∂P₀ =
        ENNReal.ofReal (∫ z, max (f z - τ_bar) 0 ∂P₀) := by
      simp_rw [hphi]
      exact (ofReal_integral_eq_lintegral_ofReal hint_pos
        (ae_of_all P₀ fun _ ↦ le_max_right _ _)).symm
    have hint_nn : 0 ≤ ∫ z, max (f z - τ_bar) 0 ∂P₀ := integral_nonneg fun _ ↦ le_max_right _ _
    rw [cvarDualObj_def]
    rw [hlint, EReal.coe_ennreal_ofReal, max_eq_left hint_nn,
      ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    have hα_ne : α ≠ 0 := hα0.ne'
    field_simp
    ring
  let L : EReal := ⨅ τ : ℝ, cvarDualObj P₀ r α (quadLoss Q q) τ γ
  have hL_ge : ((cvar P₀ α f : ℝ) : EReal) ≤ L := by
    refine le_iInf fun τ ↦ ?_
    have hτ : τ = (τ + γ * r ^ 2 / α) - γ * r ^ 2 / α := by ring
    rw [hτ, hshift (τ + γ * r ^ 2 / α), EReal.coe_le_coe_iff]
    exact cvar_le_obj hf_int hα0 hα1 (τ + γ * r ^ 2 / α)
  have hL_le : L ≤ ((cvar P₀ α f : ℝ) : EReal) := by
    have hL_bot : L ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hL_ge).ne'
    have hL_top : L ≠ ⊤ := by
      have h0 : L ≤ cvarDualObj P₀ r α (quadLoss Q q) (0 - γ * r ^ 2 / α) γ :=
        iInf_le _ (0 - γ * r ^ 2 / α)
      rw [hshift 0] at h0
      exact (lt_of_le_of_lt h0 (EReal.coe_lt_top _)).ne
    have hL_eq : L = ((L.toReal : ℝ) : EReal) := (EReal.coe_toReal hL_top hL_bot).symm
    rw [hL_eq, EReal.coe_le_coe_iff, cvar_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨τ_bar, rfl⟩
    have hle : L ≤ cvarDualObj P₀ r α (quadLoss Q q) (τ_bar - γ * r ^ 2 / α) γ :=
      iInf_le _ (τ_bar - γ * r ^ 2 / α)
    rw [hL_eq, hshift τ_bar, EReal.coe_le_coe_iff] at hle
    exact hle
  exact le_antisymm hL_le hL_ge

end EnvelopeAndBoundary

/-! ### 3. Main Theorem: Quadratic Worst-Case CVaR Strong Duality (Theorem 2) -/

section MainTheorem

/-- Finiteness (upper bound) of the primal worst-case CVaR for quadratic losses over
`wasserstein2Ball P₀ r`. -/
theorem bddAbove_worstCaseCVaR_quadLoss {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun P ↦ cvar P α (quadLoss Q q)) '' wasserstein2Ball P₀ r) := by
  have hℓ := quadLoss_satisfiesAssumption1 hP₀ hr Q q
  obtain ⟨Mpos, hMpos⟩ := hℓ.bddAbove_integral_posPart
  refine ⟨α⁻¹ * Mpos, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := hP.1.1
  have h1 := cvar_le_obj (hℓ.integrable hP) hα0 hα1 0
  simp only [sub_zero, zero_add] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hMpos ⟨P, hP, rfl⟩) (inv_nonneg.mpr hα0.le))

/-- Finiteness (lower bound) of the dual objective values in Theorem 2
(`\label{eq:cvar_quad_dual}`). -/
theorem bddBelow_quadDual_image {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 ≤ r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    BddBelow ((fun γ ↦ cvar P₀ α (quadDualIntegrand Q q r α γ)) '' quadDualDomain Q) := by
  have hℓ := quadLoss_satisfiesAssumption1 hP₀ hr Q q
  refine ⟨worstCaseCVaR P₀ r α (quadLoss Q q), ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have hle : ((worstCaseCVaR P₀ r α (quadLoss Q q) : ℝ) : EReal) ≤
      ⨅ τ : ℝ, cvarDualObj P₀ r α (quadLoss Q q) τ γ :=
    le_iInf fun τ ↦ worstCaseCVaR_le_cvarDualObj hP₀ hr hα0 hα1 hℓ τ γ hγ.1
  rw [cvarDualObj_eq_cvar_quadDualIntegrand hP₀ hα0 hα1 q hγ, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Convexity of the dual objective `γ ↦ CVaR_{P₀}^α(...)` on `quadDualDomain Q` in Theorem 2
(`\label{eq:cvar_quad_dual}`). -/
theorem convexOn_cvar_quadDualIntegrand {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ (quadDualDomain Q) (fun γ ↦ cvar P₀ α (quadDualIntegrand Q q r α γ)) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  refine ⟨convex_quadDualDomain, fun γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab ↦ ?_⟩
  have hγ_ab : a * γ₁ + b * γ₂ ∈ quadDualDomain Q := convex_quadDualDomain hγ₁ hγ₂ ha hb hab
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun γ ↦ quadDualIntegrand Q q r α γ
  have hg_int : ∀ γ, Integrable (g γ) P₀ := fun γ ↦ integrable_quadDualIntegrand Q q r α γ hP₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hbdd₁ := bddBelow_cvar_range (hg_int γ₁) hα0 hα1
  have hbdd₂ := bddBelow_cvar_range (hg_int γ₂) hα0 hα1
  obtain ⟨_, ⟨τ₁, rfl⟩, hτ₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (cvar P₀ α (g γ₁)) (half_pos hε))
  obtain ⟨_, ⟨τ₂, rfl⟩, hτ₂⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (cvar P₀ α (g γ₂)) (half_pos hε))
  let τ : ℝ := a * τ₁ + b * τ₂
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      max (g (a * γ₁ + b * γ₂) z - τ) 0 ≤
        a * max (g γ₁ z - τ₁) 0 + b * max (g γ₂ z - τ₂) 0 := by
    intro z
    have h_at_v : ∀ v : EuclideanSpace ℝ (Fin d),
        max (quadLoss Q q v - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α)) 0 -
          (a * γ₁ + b * γ₂) * ‖v - z‖ ^ 2 ≤
        a * max (g γ₁ z - τ₁) 0 + b * max (g γ₂ z - τ₂) 0 := by
      intro v
      have hconv_max :
          max (quadLoss Q q v - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α)) 0 ≤
            a * max (quadLoss Q q v - (τ₁ - γ₁ * r ^ 2 / α)) 0 +
              b * max (quadLoss Q q v - (τ₂ - γ₂ * r ^ 2 / α)) 0 := by
        refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
          (mul_nonneg hb (le_max_right _ _)))
        have hlin : quadLoss Q q v - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α) =
            a * (quadLoss Q q v - (τ₁ - γ₁ * r ^ 2 / α)) +
              b * (quadLoss Q q v - (τ₂ - γ₂ * r ^ 2 / α)) := by
          calc quadLoss Q q v - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α)
              = (a + b) * quadLoss Q q v - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α) := by
                rw [hab, one_mul]
            _ = a * (quadLoss Q q v - (τ₁ - γ₁ * r ^ 2 / α)) +
                  b * (quadLoss Q q v - (τ₂ - γ₂ * r ^ 2 / α)) := by
                dsimp only [τ]; ring
        rw [hlin]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      have hv_bound : ∀ (γ' : ℝ) (hγ' : γ' ∈ quadDualDomain Q) (τ' : ℝ),
          max (quadLoss Q q v - (τ' - γ' * r ^ 2 / α)) 0 - γ' * ‖v - z‖ ^ 2 ≤
            max (g γ' z - τ') 0 := by
        intro γ' hγ' τ'
        have hphi := dualConjugatePhi_eq_of_mem_quadDualDomain q (τ' - γ' * r ^ 2 / α) hγ' z
        have hle := le_iSup (fun w ↦ ((max (quadLoss Q q w - (τ' - γ' * r ^ 2 / α)) 0 -
          γ' * ‖w - z‖ ^ 2 : ℝ) : EReal)) v
        change ((max (quadLoss Q q v - (τ' - γ' * r ^ 2 / α)) 0 -
          γ' * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤ dualConjugatePhi (quadLoss Q q)
            (τ' - γ' * r ^ 2 / α) γ' z at hle
        rw [hphi, EReal.coe_le_coe_iff] at hle
        refine hle.trans_eq ?_
        congr 1
        dsimp only [g, quadDualIntegrand]
        ring
      calc max (quadLoss Q q v - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α)) 0 -
            (a * γ₁ + b * γ₂) * ‖v - z‖ ^ 2
          ≤ (a * max (quadLoss Q q v - (τ₁ - γ₁ * r ^ 2 / α)) 0 +
              b * max (quadLoss Q q v - (τ₂ - γ₂ * r ^ 2 / α)) 0) -
              (a * γ₁ + b * γ₂) * ‖v - z‖ ^ 2 := sub_le_sub_right hconv_max _
        _ = a * (max (quadLoss Q q v - (τ₁ - γ₁ * r ^ 2 / α)) 0 - γ₁ * ‖v - z‖ ^ 2) +
              b * (max (quadLoss Q q v - (τ₂ - γ₂ * r ^ 2 / α)) 0 - γ₂ * ‖v - z‖ ^ 2) := by
            ring
        _ ≤ a * max (g γ₁ z - τ₁) 0 + b * max (g γ₂ z - τ₂) 0 :=
            add_le_add (mul_le_mul_of_nonneg_left (hv_bound γ₁ hγ₁ τ₁) ha)
              (mul_le_mul_of_nonneg_left (hv_bound γ₂ hγ₂ τ₂) hb)
    rcases le_or_gt (g (a * γ₁ + b * γ₂) z - τ) 0 with hle | hgt
    · rw [max_eq_right hle]
      have hz := h_at_v z
      have h0 : 0 ≤ max (quadLoss Q q z - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α)) 0 -
          (a * γ₁ + b * γ₂) * ‖z - z‖ ^ 2 := by
        simp
      exact h0.trans hz
    · rw [max_eq_left hgt.le]
      let M : Matrix (Fin d) (Fin d) ℝ := pencilMatrix Q (a * γ₁ + b * γ₂)
      let u : Fin d → ℝ := ((a * γ₁ + b * γ₂) • z + q).ofLp
      let vStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M⁻¹ *ᵥ u)
      have hvStar := h_at_v vStar
      have heq : quadLoss Q q vStar - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α) -
          (a * γ₁ + b * γ₂) * ‖vStar - z‖ ^ 2 = g (a * γ₁ + b * γ₂) z - τ := by
        rw [quadLoss_sub_quad_eq_pencil]
        have hv : vStar.ofLp = M⁻¹ *ᵥ u := rfl
        change -(vStar.ofLp ⬝ᵥ (M *ᵥ vStar.ofLp)) + 2 * (u ⬝ᵥ vStar.ofLp) -
            (a * γ₁ + b * γ₂) * ‖z‖ ^ 2 - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α) =
          g (a * γ₁ + b * γ₂) z - τ
        rw [complete_square_posDef hγ_ab.2 u vStar.ofLp, hv, sub_self, Matrix.mulVec_zero,
          dotProduct_zero, sub_zero]
        dsimp only [g, quadDualIntegrand, M, u]
        ring
      have hpos : 0 ≤ quadLoss Q q vStar - (τ - (a * γ₁ + b * γ₂) * r ^ 2 / α) := by
        have hnn : 0 ≤ (a * γ₁ + b * γ₂) * ‖vStar - z‖ ^ 2 := mul_nonneg hγ_ab.1 (sq_nonneg _)
        linarith
      rwa [max_eq_left hpos, heq] at hvStar
  have hint_ab : Integrable (fun z ↦ max (g (a * γ₁ + b * γ₂) z - τ) 0) P₀ :=
    ((hg_int (a * γ₁ + b * γ₂)).sub (integrable_const τ)).sup (integrable_const 0)
  have hint₁ : Integrable (fun z ↦ max (g γ₁ z - τ₁) 0) P₀ :=
    ((hg_int γ₁).sub (integrable_const τ₁)).sup (integrable_const 0)
  have hint₂ : Integrable (fun z ↦ max (g γ₂ z - τ₂) 0) P₀ :=
    ((hg_int γ₂).sub (integrable_const τ₂)).sup (integrable_const 0)
  have hlin_int : Integrable (fun z ↦ a * max (g γ₁ z - τ₁) 0 + b * max (g γ₂ z - τ₂) 0) P₀ :=
    (hint₁.const_mul a).add (hint₂.const_mul b)
  have hm := integral_mono hint_ab hlin_int hpt
  rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b), integral_const_mul,
    integral_const_mul] at hm
  simp only [smul_eq_mul]
  have hcvar_le := cvar_le_obj (hg_int (a * γ₁ + b * γ₂)) hα0 hα1 τ
  have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hα0.le)
  have hcomb : a * (τ₁ + α⁻¹ * ∫ z, max (g γ₁ z - τ₁) 0 ∂P₀) +
      b * (τ₂ + α⁻¹ * ∫ z, max (g γ₂ z - τ₂) 0 ∂P₀) ≤
      a * cvar P₀ α (g γ₁) + b * cvar P₀ α (g γ₂) + ε := by
    have h1 := mul_le_mul_of_nonneg_left hτ₁.le ha
    have h2 := mul_le_mul_of_nonneg_left hτ₂.le hb
    calc a * (τ₁ + α⁻¹ * ∫ z, max (g γ₁ z - τ₁) 0 ∂P₀) +
          b * (τ₂ + α⁻¹ * ∫ z, max (g γ₂ z - τ₂) 0 ∂P₀)
        ≤ a * (cvar P₀ α (g γ₁) + ε / 2) + b * (cvar P₀ α (g γ₂) + ε / 2) := add_le_add h1 h2
      _ = a * cvar P₀ α (g γ₁) + b * cvar P₀ α (g γ₂) + (a + b) * (ε / 2) := by ring
      _ = a * cvar P₀ α (g γ₁) + b * cvar P₀ α (g γ₂) + ε / 2 := by rw [hab, one_mul]
      _ ≤ a * cvar P₀ α (g γ₁) + b * cvar P₀ α (g γ₂) + ε := by linarith
  dsimp only [τ] at hcvar_le
  linarith

/-- **Theorem 2 (Quadratic Worst-Case CVaR Strong Duality, `\label{thm:cvar_quad_dual}`)**:
for `r > 0`, `α ∈ (0, 1]`, symmetric `Q ∈ ℝ^{d × d}`, and `q ∈ ℝ^d`, the worst-case CVaR of
`zᵀ Q z + 2 qᵀ z` over `wasserstein2Ball P₀ r` is finite and equals
`inf_{γ ∈ Γ} CVaR_{P₀}^α((γ z + q)ᵀ Q_γ⁻¹ (γ z + q) + γ (r^2 / α - ‖z‖^2))`. -/
theorem cvar_quad_strong_duality {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ} (hr : 0 < r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin d)) :
    worstCaseCVaR P₀ r α (quadLoss Q q) = quadDualOptValue P₀ r α Q q := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hℓ := quadLoss_satisfiesAssumption1 hP₀ hr.le Q q
  have hthm1 := cvar_strong_duality hP₀ hr hα0 hα1 hℓ
  have hswap : (⨅ (τ : ℝ) (γ : ℝ) (_ : 0 ≤ γ), cvarDualObj P₀ r α (quadLoss Q q) τ γ) =
      ⨅ (γ : ℝ) (_ : 0 ≤ γ), ⨅ τ : ℝ, cvarDualObj P₀ r α (quadLoss Q q) τ γ := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun τ ↦ ?_
      exact iInf_le_of_le τ (iInf_le_of_le γ (iInf_le_of_le hγ le_rfl))
    · refine le_iInf fun τ ↦ le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
      exact iInf_le_of_le γ (iInf_le_of_le hγ (iInf_le_of_le τ le_rfl))
  let B : EReal := ⨅ (γ : ℝ) (_ : γ ∈ quadDualDomain Q),
    ⨅ τ : ℝ, cvarDualObj P₀ r α (quadLoss Q q) τ γ
  obtain ⟨γ_bar, hγ_bar⟩ := quadDualDomain_nonempty hQ
  have hB_ge : ((worstCaseCVaR P₀ r α (quadLoss Q q) : ℝ) : EReal) ≤ B := by
    refine le_iInf fun γ' ↦ le_iInf fun hγ' ↦ le_iInf fun τ' ↦ ?_
    exact worstCaseCVaR_le_cvarDualObj hP₀ hr.le hα0 hα1 hℓ τ' γ' hγ'.1
  have hB_le_bar : B ≤ ((cvar P₀ α (quadDualIntegrand Q q r α γ_bar) : ℝ) : EReal) := by
    rw [← cvarDualObj_eq_cvar_quadDualIntegrand hP₀ hα0 hα1 q hγ_bar]
    exact iInf_le_of_le γ_bar (iInf_le_of_le hγ_bar le_rfl)
  have hB_bot : B ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hB_ge).ne'
  have hB_top : B ≠ ⊤ := (lt_of_le_of_lt hB_le_bar (EReal.coe_lt_top _)).ne
  have hB_eq : B = ((B.toReal : ℝ) : EReal) := (EReal.coe_toReal hB_top hB_bot).symm
  have hdomain_eq :
      (⨅ (γ : ℝ) (_ : 0 ≤ γ), ⨅ τ : ℝ, cvarDualObj P₀ r α (quadLoss Q q) τ γ) = B := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
      exact iInf_le_of_le γ (iInf_le_of_le hγ.1 le_rfl)
    · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
      by_cases hγ_dom : γ ∈ quadDualDomain Q
      · exact iInf_le_of_le γ (iInf_le_of_le hγ_dom le_rfl)
      · by_cases hpsd : (pencilMatrix Q γ).PosSemidef
        · refine le_iInf fun τ ↦ ?_
          by_cases htop : cvarDualObj P₀ r α (quadLoss Q q) τ γ = ⊤
          · rw [htop]; exact le_top
          · have hbar_fin : cvarDualObj P₀ r α (quadLoss Q q) τ γ_bar ≠ ⊤ := by
              have hphi : ∀ z, (dualConjugatePhi (quadLoss Q q) τ γ_bar z).toENNReal =
                  ENNReal.ofReal (max (quadDualIntegrand Q q r α γ_bar z -
                    (τ + γ_bar * r ^ 2 / α)) 0) := by
                intro z
                rw [dualConjugatePhi_eq_of_mem_quadDualDomain q τ hγ_bar z,
                  EReal.real_coe_toENNReal]
                congr 2
                dsimp only [quadDualIntegrand]
                ring
              have hint_pos : Integrable (fun z ↦ max (quadDualIntegrand Q q r α γ_bar z -
                  (τ + γ_bar * r ^ 2 / α)) 0) P₀ :=
                ((integrable_quadDualIntegrand Q q r α γ_bar hP₀).sub
                  (integrable_const _)).sup (integrable_const 0)
              have hlint : ∫⁻ z, (dualConjugatePhi (quadLoss Q q) τ γ_bar z).toENNReal ∂P₀ =
                  ENNReal.ofReal (∫ z, max (quadDualIntegrand Q q r α γ_bar z -
                    (τ + γ_bar * r ^ 2 / α)) 0 ∂P₀) := by
                simp_rw [hphi]
                exact (ofReal_integral_eq_lintegral_ofReal hint_pos
                  (ae_of_all P₀ fun _ ↦ le_max_right _ _)).symm
              have hint_nn : 0 ≤ ∫ z, max (quadDualIntegrand Q q r α γ_bar z -
                  (τ + γ_bar * r ^ 2 / α)) 0 ∂P₀ := integral_nonneg fun _ ↦ le_max_right _ _
              rw [cvarDualObj_def]
              rw [hlint, EReal.coe_ennreal_ofReal, max_eq_left hint_nn,
                ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
              exact EReal.coe_ne_top _
            have hγ_bot : cvarDualObj P₀ r α (quadLoss Q q) τ γ ≠ ⊥ :=
              (lt_of_lt_of_le (EReal.bot_lt_coe _)
                (worstCaseCVaR_le_cvarDualObj hP₀ hr.le hα0 hα1 hℓ τ γ hγ)).ne'
            let D_bar : ℝ := (cvarDualObj P₀ r α (quadLoss Q q) τ γ_bar).toReal
            let D_γ : ℝ := (cvarDualObj P₀ r α (quadLoss Q q) τ γ).toReal
            have hD_γ_eq : cvarDualObj P₀ r α (quadLoss Q q) τ γ = ((D_γ : ℝ) : EReal) :=
              (EReal.coe_toReal htop hγ_bot).symm
            have hseq : ∀ n : ℕ, B.toReal ≤
                ((n + 2 : ℕ) : ℝ)⁻¹ * D_bar + (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * D_γ := by
              intro n
              let θ : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
              have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
              have hθ0 : 0 < θ := inv_pos.mpr hn_pos
              have hθ1 : θ < 1 := by
                have hmul : θ * (n + 2 : ℕ) = 1 := inv_mul_cancel₀ hn_pos.ne'
                have h2 : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
                nlinarith
              let γ_n : ℝ := θ * γ_bar + (1 - θ) * γ
              have hγ_n_dom : γ_n ∈ quadDualDomain Q := by
                refine ⟨add_nonneg (mul_nonneg hθ0.le hγ_bar.1)
                  (mul_nonneg (sub_nonneg.mpr hθ1.le) hγ), ?_⟩
                have hpencil : pencilMatrix Q γ_n =
                    θ • pencilMatrix Q γ_bar + (1 - θ) • pencilMatrix Q γ := by
                  dsimp only [γ_n]
                  simp only [pencilMatrix_def, smul_sub, smul_smul]
                  calc (θ * γ_bar + (1 - θ) * γ) • (1 : Matrix (Fin d) (Fin d) ℝ) - Q
                      = (θ * γ_bar) • 1 + ((1 - θ) * γ) • 1 - (θ + (1 - θ)) • Q := by
                        rw [add_smul, add_sub_cancel, one_smul]
                    _ = (θ * γ_bar) • 1 + ((1 - θ) * γ) • 1 - (θ • Q + (1 - θ) • Q) := by
                        rw [add_smul]
                    _ = ((θ * γ_bar) • 1 - θ • Q) + (((1 - θ) * γ) • 1 - (1 - θ) • Q) := by
                        abel
                rw [hpencil]
                exact (hγ_bar.2.smul hθ0).add_posSemidef (hpsd.smul (a := 1 - θ)
                  (sub_nonneg.mpr hθ1.le))
              have hB_le : B ≤ cvarDualObj P₀ r α (quadLoss Q q) τ γ_n :=
                iInf_le_of_le γ_n (iInf_le_of_le hγ_n_dom (iInf_le _ τ))
              have hconv := cvarDualObj_convex_gamma_of_finite hα0 (quadLoss Q q) τ hθ0 hθ1
                hbar_fin htop
              have hcomb := hB_le.trans hconv
              rw [hB_eq, EReal.coe_le_coe_iff] at hcomb
              exact hcomb
            have htend_inv : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
            have htend : Tendsto
                (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ * D_bar + (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * D_γ)
                atTop (𝓝 D_γ) := by
              simpa using (htend_inv.mul_const D_bar).add
                (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).mul_const D_γ)
            rw [hB_eq, hD_γ_eq, EReal.coe_le_coe_iff]
            exact ge_of_tendsto' htend hseq
        · have htop : ∀ τ : ℝ, cvarDualObj P₀ r α (quadLoss Q q) τ γ = ⊤ :=
            fun τ ↦ cvarDualObj_eq_top_of_not_posSemidef hP₀ hα0 r hQ q τ γ hpsd
          simp_rw [htop]
          exact le_iInf fun _ ↦ le_top
  have hB_eq_dual : B = ((quadDualOptValue P₀ r α Q q : ℝ) : EReal) := by
    have hrewrite : B = ⨅ (γ : ℝ) (_ : γ ∈ quadDualDomain Q),
        ((cvar P₀ α (quadDualIntegrand Q q r α γ) : ℝ) : EReal) := by
      refine le_antisymm ?_ ?_
      · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
        rw [← cvarDualObj_eq_cvar_quadDualIntegrand hP₀ hα0 hα1 q hγ]
        exact iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)
      · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
        rw [cvarDualObj_eq_cvar_quadDualIntegrand hP₀ hα0 hα1 q hγ]
        exact iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)
    rw [hrewrite, quadDualOptValue_def]
    have hbdd := bddBelow_quadDual_image hP₀ hr.le hα0 hα1 Q q
    have hne : ((fun γ ↦ cvar P₀ α (quadDualIntegrand Q q r α γ)) '' quadDualDomain Q).Nonempty :=
      ⟨_, γ_bar, hγ_bar, rfl⟩
    refine le_antisymm ?_ ?_
    · set L := ⨅ (γ : ℝ) (_ : γ ∈ quadDualDomain Q),
        ((cvar P₀ α (quadDualIntegrand Q q r α γ) : ℝ) : EReal)
      have htop' : L ≠ ⊤ :=
        (lt_of_le_of_lt (iInf_le_of_le γ_bar (iInf_le_of_le hγ_bar le_rfl))
          (EReal.coe_lt_top _)).ne
      have hbot' : L ≠ ⊥ := by
        rw [← hrewrite]
        exact hB_bot
      have hL_eq : L = ((L.toReal : ℝ) : EReal) := (EReal.coe_toReal htop' hbot').symm
      rw [hL_eq, EReal.coe_le_coe_iff]
      refine le_csInf hne ?_
      rintro _ ⟨γ, hγ, rfl⟩
      have hle : L ≤ ((cvar P₀ α (quadDualIntegrand Q q r α γ) : ℝ) : EReal) :=
        iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)
      rw [hL_eq, EReal.coe_le_coe_iff] at hle
      exact hle
    · refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
      rw [EReal.coe_le_coe_iff]
      exact csInf_le hbdd ⟨γ, hγ, rfl⟩
  have hfinal : ((worstCaseCVaR P₀ r α (quadLoss Q q) : ℝ) : EReal) =
      ((quadDualOptValue P₀ r α Q q : ℝ) : EReal) := by
    rw [hthm1, hswap, hdomain_eq, hB_eq_dual]
  exact EReal.coe_eq_coe_iff.mp hfinal

end MainTheorem

end Papers.arxiv_2604_18546
