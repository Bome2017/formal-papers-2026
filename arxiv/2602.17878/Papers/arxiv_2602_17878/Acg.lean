module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.Defs
public import Papers.arxiv_2602_17878.FloraComplexity

/-!
# Accelerated Composite Gradient (ACG) Variant and FLOrA Analysis

Concrete Accelerated Composite Gradient (ACG) iterator, scalar weight identities, embedding into
the Fast Lower Oracle Approximation (FLOrA) framework, convergence rates, estimating-sequence
properties, relative-distance technical bounds, and domain-free gradient-mapping transfer on real
Hilbert spaces, proved under standard Lean axioms.

## Main declarations

- **Scalars**: `acgACum`, `acgTau`, `acgA`, `acgACum_eq_floraBCum`, `acgTau_eq_floraTau`,
  `acgA_eq_floraBStep`, `two_mul_L_mul_acgA_sq`, `acgTau_eq`, `acgACum_ge_max`.
- **Iterator and models**: `acgMix`, `acgState`, `acgY`, `acgX`, `acgTildeX`, `acgTildeY`, `acgU`,
  `acgGamma`, `acgThetaStep`, `acgTheta`, `acgS`, `acgTildeY_dom`, `acgY_dom`.
- **FLOrA embedding and convergence**: `acgGamma_strongConvex`, `acgGamma_le`,
  `acgTildeY_isMin_acgGamma`, `acg_alam_ineq`, `acgX_succ_eq`, `acgX_succ_eq_floraNextX`,
  `isFloraTrajectory_acg`, `acg_primal_gap_le`, `acg_gradMapping_norm_le`.
- **Estimating sequence and technical lemma**: `strongConvexOn_acgThetaStep`,
  `strongConvexOn_acgTheta_succ`, `acgX_isMin_agg_quad`, `acgThetaStep_le`, `acgTheta_succ_le`,
  `acg_induction_le`, `exists_isMinOn_acgTheta_succ`, `acgS_mem_subdifferential`,
  `acg_psi_sub_aggTheta_min_le`, `acg_psi_sub_aggTheta_at_x_le`, `acgS_norm_le`.
- **Gradient-mapping transfer and non-vacuity**:
  `norm_gradMapping_le_of_add_quad_proxGradStep_le`,
  `norm_gradMapping_le_div_two_mul_of_add_quad_le`, `exists_nontrivial_acg_witness`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Subsection 2.1:
  `acgACum`, `acgTau`, `acgA`, `acgState`, `acgY`, `acgX`, `acgTildeX`, `acgTildeY`, `acgGamma`,
  `acgThetaStep`, `acgTheta`, `acgS`, `acg_primal_gap_le`, `acg_gradMapping_norm_le`,
  `exists_isMinOn_acgTheta_succ`, `acgS_mem_subdifferential`, `acg_psi_sub_aggTheta_min_le`,
  `acgS_norm_le`.
- Appendix D.1:
  `two_mul_L_mul_acgA_sq`, `acgTau_eq`, `acgACum_ge_max`, `acgGamma_le`,
  `acgTildeY_isMin_acgGamma`, `acg_alam_ineq`, `acgX_succ_eq`, `acgX_succ_eq_floraNextX`,
  `isFloraTrajectory_acg`, `strongConvexOn_acgThetaStep`, `strongConvexOn_acgTheta_succ`,
  `acgX_isMin_agg_quad`, `acgThetaStep_le`, `acgTheta_succ_le`, `acg_induction_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. ACG scalar sequences -/

section AcgScalars

private def acgScalarPair (L μ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | j + 1 =>
    let p := acgScalarPair L μ j
    let a_j := (p.2 + Real.sqrt (p.2 ^ 2 + 8 * p.2 * p.1 * L)) / (4 * L)
    (p.1 + a_j, p.2 + μ * a_j)

/-- Cumulative acceleration weight `A_j` in ACG (`A_0 = 0`, `A_{j + 1} = A_j + a_j`). -/
def acgACum (L μ : ℝ) (j : ℕ) : ℝ := (acgScalarPair L μ j).1

/-- Strong-convexity multiplier `τ_j` in ACG (`τ_0 = 1`, `τ_{j + 1} = τ_j + μ * a_j`). -/
def acgTau (L μ : ℝ) (j : ℕ) : ℝ := (acgScalarPair L μ j).2

/-- Step weight `a_j = (τ_j + √(τ_j ^ 2 + 8 * τ_j * A_j * L)) / (4 * L)` in ACG. -/
def acgA (L μ : ℝ) (j : ℕ) : ℝ :=
  (acgTau L μ j + Real.sqrt ((acgTau L μ j) ^ 2 + 8 * acgTau L μ j * acgACum L μ j * L)) /
    (4 * L)

/-- Definitional formula for `acgA`. -/
theorem acgA_def (L μ : ℝ) (j : ℕ) :
    acgA L μ j =
      (acgTau L μ j + Real.sqrt ((acgTau L μ j) ^ 2 + 8 * acgTau L μ j * acgACum L μ j * L)) /
        (4 * L) := by rfl

@[simp, grind =]
theorem acgACum_zero (L μ : ℝ) : acgACum L μ 0 = 0 := by rfl

@[simp, grind =]
theorem acgTau_zero (L μ : ℝ) : acgTau L μ 0 = 1 := by rfl

@[simp, grind =]
theorem acgACum_succ (L μ : ℝ) (j : ℕ) :
    acgACum L μ (j + 1) = acgACum L μ j + acgA L μ j := by rfl

@[simp, grind =]
theorem acgTau_succ (L μ : ℝ) (j : ℕ) :
    acgTau L μ (j + 1) = acgTau L μ j + μ * acgA L μ j := by rfl

private lemma acgA_step_eq_floraBStep_formula {L A τ : ℝ} (hL : 0 < L) :
    (τ + Real.sqrt (τ ^ 2 + 8 * τ * A * L)) / (4 * L) =
      ((2 * L)⁻¹ * τ +
        Real.sqrt (((2 * L)⁻¹) ^ 2 * τ ^ 2 + 4 * (2 * L)⁻¹ * τ * A)) / 2 := by
  have hinv_nn : 0 ≤ (2 * L)⁻¹ := inv_nonneg.2 (by positivity)
  have hrad : ((2 * L)⁻¹) ^ 2 * τ ^ 2 + 4 * (2 * L)⁻¹ * τ * A =
      ((2 * L)⁻¹) ^ 2 * (τ ^ 2 + 8 * τ * A * L) := by field_simp [hL.ne']; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hinv_nn]
  field_simp [hL.ne']; ring

private lemma acgScalarPair_eq_flora {L : ℝ} (hL : 0 < L) (μ : ℝ) :
    ∀ j : ℕ, acgACum L μ j = floraBCum μ (2 * L)⁻¹ j ∧ acgTau L μ j = floraTau μ (2 * L)⁻¹ j
  | 0 => ⟨by simp, by simp⟩
  | j + 1 => by
    obtain ⟨hA, hτ⟩ := acgScalarPair_eq_flora hL μ j
    have ha : acgA L μ j = floraBStep μ (2 * L)⁻¹ j := by
      rw [acgA_def, floraBStep_def, hA, hτ]
      exact acgA_step_eq_floraBStep_formula hL
    exact ⟨by rw [acgACum_succ, floraBCum_succ, hA, ha],
      by rw [acgTau_succ, floraTau_succ, hτ, ha]; ring⟩

/-- Identification `acgACum L μ j = floraBCum μ (2 * L)⁻¹ j` when `0 < L`. -/
theorem acgACum_eq_floraBCum {L : ℝ} (hL : 0 < L) (μ : ℝ) (j : ℕ) :
    acgACum L μ j = floraBCum μ (2 * L)⁻¹ j :=
  (acgScalarPair_eq_flora hL μ j).1

/-- Identification `acgTau L μ j = floraTau μ (2 * L)⁻¹ j` when `0 < L`. -/
theorem acgTau_eq_floraTau {L : ℝ} (hL : 0 < L) (μ : ℝ) (j : ℕ) :
    acgTau L μ j = floraTau μ (2 * L)⁻¹ j :=
  (acgScalarPair_eq_flora hL μ j).2

/-- Identification `acgA L μ j = floraBStep μ (2 * L)⁻¹ j` when `0 < L`. -/
theorem acgA_eq_floraBStep {L : ℝ} (hL : 0 < L) (μ : ℝ) (j : ℕ) :
    acgA L μ j = floraBStep μ (2 * L)⁻¹ j := by
  rw [acgA_def, floraBStep_def, acgACum_eq_floraBCum hL, acgTau_eq_floraTau hL]
  exact acgA_step_eq_floraBStep_formula hL

/-- Nonnegativity `0 ≤ acgACum L μ j` when `0 < L` and `0 ≤ μ`. -/
theorem acgACum_nonneg {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (j : ℕ) : 0 ≤ acgACum L μ j := by
  rw [acgACum_eq_floraBCum hL]; exact floraBCum_nonneg hμ (by positivity) j

/-- Lower bound `1 ≤ acgTau L μ j` when `0 < L` and `0 ≤ μ`. -/
theorem acgTau_ge_one {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (j : ℕ) : 1 ≤ acgTau L μ j := by
  rw [acgTau_eq_floraTau hL]; exact floraTau_ge_one hμ (by positivity) j

/-- Strict positivity `0 < acgTau L μ j` when `0 < L` and `0 ≤ μ`. -/
theorem acgTau_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (j : ℕ) : 0 < acgTau L μ j :=
  lt_of_lt_of_le zero_lt_one (acgTau_ge_one hL hμ j)

/-- Strict positivity `0 < acgA L μ j` when `0 < L` and `0 ≤ μ`. -/
theorem acgA_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (j : ℕ) : 0 < acgA L μ j := by
  rw [acgA_eq_floraBStep hL]; exact floraBStep_pos hμ (by positivity) j

/-- Strict positivity `0 < acgACum L μ (j + 1)` when `0 < L` and `0 ≤ μ`. -/
theorem acgACum_succ_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (j : ℕ) :
    0 < acgACum L μ (j + 1) := by
  rw [acgACum_eq_floraBCum hL]; exact floraBCum_succ_pos hμ (by positivity) j

/-- Strict positivity `0 < acgACum L μ j` for `1 ≤ j` when `0 < L` and `0 ≤ μ`. -/
theorem acgACum_pos_of_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) {j : ℕ} (hj : 1 ≤ j) :
    0 < acgACum L μ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact acgACum_succ_pos hL hμ m

/-- Strict monotonicity of `j ↦ acgACum L μ j` when `0 < L` and `0 ≤ μ`. -/
theorem acgACum_strictMono {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) : StrictMono (acgACum L μ) := by
  have heq : acgACum L μ = floraBCum μ (2 * L)⁻¹ := funext (acgACum_eq_floraBCum hL μ)
  rw [heq]; exact floraBCum_strictMono hμ (by positivity)

/-- Monotonicity of `j ↦ acgACum L μ j` when `0 < L` and `0 ≤ μ`. -/
theorem acgACum_mono {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) : Monotone (acgACum L μ) :=
  (acgACum_strictMono hL hμ).monotone

/-- Quadratic identity `2 * L * a_j ^ 2 = A_{j + 1} * τ_j` (`\label{lem:101}`(a)). -/
theorem two_mul_L_mul_acgA_sq {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (j : ℕ) :
    2 * L * (acgA L μ j) ^ 2 = acgACum L μ (j + 1) * acgTau L μ j := by
  rw [acgA_eq_floraBStep hL, acgACum_eq_floraBCum hL, acgTau_eq_floraTau hL]
  have hsq := floraBStep_sq hμ (by positivity : (0 : ℝ) < (2 * L)⁻¹) j
  calc 2 * L * (floraBStep μ (2 * L)⁻¹ j) ^ 2
      = 2 * L * (floraTau μ (2 * L)⁻¹ j * (2 * L)⁻¹ * floraBCum μ (2 * L)⁻¹ (j + 1)) := by
          rw [hsq]
    _ = floraBCum μ (2 * L)⁻¹ (j + 1) * floraTau μ (2 * L)⁻¹ j := by field_simp [hL.ne']

/-- Affine identity `τ_j = 1 + μ * A_j` (`\label{lem:101}`(b)). -/
theorem acgTau_eq (L μ : ℝ) (j : ℕ) : acgTau L μ j = 1 + μ * acgACum L μ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [acgTau_succ, acgACum_succ, ih]; ring

/-- Combined quadratic and exponential lower bound on `A_{j + 1}` (`\label{lem:101}`(c)). -/
theorem acgACum_ge_max {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (j : ℕ) :
    (2 * L)⁻¹ *
        max (((j : ℝ) + 1) ^ 2 / 4) ((1 + Real.sqrt (μ / (2 * L)) / 2) ^ (2 * j)) ≤
      acgACum L μ (j + 1) := by
  rw [acgACum_eq_floraBCum hL]
  have hge := floraBCum_ge_max hμ (by positivity : (0 : ℝ) < (2 * L)⁻¹) j
  have hdiv : (2 * L)⁻¹ * μ = μ / (2 * L) := by ring
  rwa [hdiv] at hge

end AcgScalars

/-! ### 2. Concrete ACG iterator and surrogate models -/

section AcgDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex momentum combination `(A_j / A_{j + 1}) • y_j + (a_j / A_{j + 1}) • x_j` in Step 1 of
Algorithm `\ref{alg:ACG}`. -/
def acgMix (L μ : ℝ) (j : ℕ) (x_j y_j : H) : H :=
  (acgACum L μ j / acgACum L μ (j + 1)) • y_j + (acgA L μ j / acgACum L μ (j + 1)) • x_j

/-- Definitional formula for `acgMix`. -/
theorem acgMix_def (L μ : ℝ) (j : ℕ) (x_j y_j : H) :
    acgMix L μ j x_j y_j =
      (acgACum L μ j / acgACum L μ (j + 1)) • y_j +
        (acgA L μ j / acgACum L μ (j + 1)) • x_j := by rfl

/-- Identification `acgMix L μ j x_j y_j = floraTildeX μ (2 * L)⁻¹ j x_j y_j` when `0 < L`. -/
theorem acgMix_eq_floraTildeX {L : ℝ} (hL : 0 < L) (μ : ℝ) (j : ℕ) (x_j y_j : H) :
    acgMix L μ j x_j y_j = floraTildeX μ (2 * L)⁻¹ j x_j y_j := by
  rw [acgMix_def, floraTildeX_def, acgACum_eq_floraBCum hL, acgACum_eq_floraBCum hL,
    acgA_eq_floraBStep hL]

/-- Recursive state `(y_j, x_j)` generated by Algorithm `\ref{alg:ACG}` from initial point `x₀`. -/
def acgState (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | j + 1 =>
    let p := acgState g grad_g h L μ x₀ j
    let tx_j := acgMix L μ j p.2 p.1
    let ty_next := TauCeti.proxGradStep grad_g h (Real.toNNReal (2 * L + μ)⁻¹) tx_j
    let y_next :=
      if TauCeti.erealCompositeObj g h p.1 ≤ TauCeti.erealCompositeObj g h ty_next then p.1
      else ty_next
    let x_next :=
      (acgACum L μ (j + 1) * μ + 1)⁻¹ •
        (((2 * L + μ) * acgA L μ j) • ty_next -
          (2 * acgACum L μ j * acgA L μ j * L / acgACum L μ (j + 1)) • p.1)
    (y_next, x_next)

/-- Primal iterate `y_j` of Algorithm `\ref{alg:ACG}`. -/
def acgY (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) : H :=
  (acgState g grad_g h L μ x₀ j).1

/-- Auxiliary iterate `x_j` of Algorithm `\ref{alg:ACG}`. -/
def acgX (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) : H :=
  (acgState g grad_g h L μ x₀ j).2

/-- Momentum center `tx_j` of Algorithm `\ref{alg:ACG}`. -/
def acgTildeX (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) : H :=
  acgMix L μ j (acgX g grad_g h L μ x₀ j) (acgY g grad_g h L μ x₀ j)

/-- Proximal-gradient trial iterate `ty_j` of Algorithm `\ref{alg:ACG}`, with
`ty_0 = x₀`. -/
def acgTildeY (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | j + 1 =>
    TauCeti.proxGradStep grad_g h (Real.toNNReal (2 * L + μ)⁻¹)
      (acgTildeX g grad_g h L μ x₀ j)

/-- Lower-model subgradient `u_j = (2 * L) • (tx_{j - 1} - ty_j)` in the ACG-to-FLOrA
correspondence, with `u_0 = 0`. -/
def acgU (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) : ℕ → H
  | 0 => 0
  | j + 1 =>
    (2 * L) • (acgTildeX g grad_g h L μ x₀ j - acgTildeY g grad_g h L μ x₀ (j + 1))

/-- Proximal quadratic upper-linearization model `Γ_j(u)`. -/
def acgGamma (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) (u : H) : EReal :=
  let tx_j := acgTildeX g grad_g h L μ x₀ j
  ((g tx_j + ⟪grad_g tx_j, u - tx_j⟫ + (2 * L + μ) / 2 * ‖u - tx_j‖ ^ 2 : ℝ) : EReal) + h u

/-- Single-step quadratic lower model `θ_{j + 1}(u)`. -/
def acgThetaStep (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) (u : H) : ℝ :=
  (acgGamma g grad_g h L μ x₀ j (acgTildeY g grad_g h L μ x₀ (j + 1))).toReal -
    L * ‖acgTildeY g grad_g h L μ x₀ (j + 1) - acgTildeX g grad_g h L μ x₀ j‖ ^ 2 +
    ⟪acgU g grad_g h L μ x₀ (j + 1), u - acgTildeY g grad_g h L μ x₀ (j + 1)⟫ +
    μ / 2 * ‖u - acgTildeY g grad_g h L μ x₀ (j + 1)‖ ^ 2

/-- Aggregated estimating-sequence model `Θ_j` (`\label{def:Theta_acg}`, `Θ_0 ≡ 0`). -/
def acgTheta (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) : ℕ → H → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun u ↦
    (acgACum L μ j * acgTheta g grad_g h L μ x₀ j u +
      acgA L μ j * acgThetaStep g grad_g h L μ x₀ j u) / acgACum L μ (j + 1)

/-- Dual residual `s_j = A_j⁻¹ • (x₀ - x_j)`. -/
def acgS (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) : H :=
  (acgACum L μ j)⁻¹ • (x₀ - acgX g grad_g h L μ x₀ j)

@[simp, grind =]
theorem acgY_zero (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) :
    acgY g grad_g h L μ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem acgX_zero (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) :
    acgX g grad_g h L μ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem acgTildeY_zero (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) :
    acgTildeY g grad_g h L μ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem acgTildeY_succ (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgTildeY g grad_g h L μ x₀ (j + 1) =
      TauCeti.proxGradStep grad_g h (Real.toNNReal (2 * L + μ)⁻¹)
        (acgTildeX g grad_g h L μ x₀ j) := by rfl

/-- Definitional formula for `acgTildeX`. -/
theorem acgTildeX_def (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgTildeX g grad_g h L μ x₀ j =
      acgMix L μ j (acgX g grad_g h L μ x₀ j) (acgY g grad_g h L μ x₀ j) := by rfl

@[simp, grind =]
theorem acgY_succ (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgY g grad_g h L μ x₀ (j + 1) =
      if TauCeti.erealCompositeObj g h (acgY g grad_g h L μ x₀ j) ≤
          TauCeti.erealCompositeObj g h (acgTildeY g grad_g h L μ x₀ (j + 1)) then
        acgY g grad_g h L μ x₀ j
      else acgTildeY g grad_g h L μ x₀ (j + 1) := by rfl

@[simp, grind =]
theorem acgX_succ (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgX g grad_g h L μ x₀ (j + 1) =
      (acgACum L μ (j + 1) * μ + 1)⁻¹ •
        (((2 * L + μ) * acgA L μ j) • acgTildeY g grad_g h L μ x₀ (j + 1) -
          (2 * acgACum L μ j * acgA L μ j * L / acgACum L μ (j + 1)) •
            acgY g grad_g h L μ x₀ j) := by rfl

@[simp, grind =]
theorem acgU_zero (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) :
    acgU g grad_g h L μ x₀ 0 = 0 := by rfl

@[simp, grind =]
theorem acgU_succ (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgU g grad_g h L μ x₀ (j + 1) =
      (2 * L) • (acgTildeX g grad_g h L μ x₀ j - acgTildeY g grad_g h L μ x₀ (j + 1)) := by rfl

/-- Definitional formula for `acgGamma`. -/
theorem acgGamma_def (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgGamma g grad_g h L μ x₀ j = fun u ↦
      let tx_j := acgTildeX g grad_g h L μ x₀ j
      ((g tx_j + ⟪grad_g tx_j, u - tx_j⟫ + (2 * L + μ) / 2 * ‖u - tx_j‖ ^ 2 : ℝ) : EReal) +
        h u := by rfl

@[simp, grind =]
theorem acgGamma_apply (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) (u : H) :
    acgGamma g grad_g h L μ x₀ j u =
      ((g (acgTildeX g grad_g h L μ x₀ j) +
          ⟪grad_g (acgTildeX g grad_g h L μ x₀ j), u - acgTildeX g grad_g h L μ x₀ j⟫ +
          (2 * L + μ) / 2 * ‖u - acgTildeX g grad_g h L μ x₀ j‖ ^ 2 : ℝ) : EReal) +
        h u := by rfl

/-- Definitional formula for `acgThetaStep`. -/
theorem acgThetaStep_def (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) :
    acgThetaStep g grad_g h L μ x₀ j = fun u ↦
      (acgGamma g grad_g h L μ x₀ j (acgTildeY g grad_g h L μ x₀ (j + 1))).toReal -
        L * ‖acgTildeY g grad_g h L μ x₀ (j + 1) - acgTildeX g grad_g h L μ x₀ j‖ ^ 2 +
        ⟪acgU g grad_g h L μ x₀ (j + 1), u - acgTildeY g grad_g h L μ x₀ (j + 1)⟫ +
        μ / 2 * ‖u - acgTildeY g grad_g h L μ x₀ (j + 1)‖ ^ 2 := by rfl

@[simp, grind =]
theorem acgThetaStep_apply (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) (u : H) :
    acgThetaStep g grad_g h L μ x₀ j u =
      (acgGamma g grad_g h L μ x₀ j (acgTildeY g grad_g h L μ x₀ (j + 1))).toReal -
        L * ‖acgTildeY g grad_g h L μ x₀ (j + 1) - acgTildeX g grad_g h L μ x₀ j‖ ^ 2 +
        ⟪acgU g grad_g h L μ x₀ (j + 1), u - acgTildeY g grad_g h L μ x₀ (j + 1)⟫ +
        μ / 2 * ‖u - acgTildeY g grad_g h L μ x₀ (j + 1)‖ ^ 2 := by rfl

/-- Zero-step unfolding of `acgTheta`. -/
theorem acgTheta_zero (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) :
    acgTheta g grad_g h L μ x₀ 0 = fun _ ↦ 0 := by rfl

/-- Successor-step unfolding of `acgTheta`. -/
theorem acgTheta_succ (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgTheta g grad_g h L μ x₀ (j + 1) = fun u ↦
      (acgACum L μ j * acgTheta g grad_g h L μ x₀ j u +
        acgA L μ j * acgThetaStep g grad_g h L μ x₀ j u) / acgACum L μ (j + 1) := by rfl

@[simp, grind =]
theorem acgTheta_zero_apply (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (u : H) : acgTheta g grad_g h L μ x₀ 0 u = 0 := by rfl

@[simp, grind =]
theorem acgTheta_succ_apply (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) (u : H) :
    acgTheta g grad_g h L μ x₀ (j + 1) u =
      (acgACum L μ j * acgTheta g grad_g h L μ x₀ j u +
        acgA L μ j * acgThetaStep g grad_g h L μ x₀ j u) / acgACum L μ (j + 1) := by rfl

/-- Definitional formula for `acgS`. -/
theorem acgS_def (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H) (j : ℕ) :
    acgS g grad_g h L μ x₀ j = (acgACum L μ j)⁻¹ • (x₀ - acgX g grad_g h L μ x₀ j) := by rfl

/-- Identification of `acgTildeX` with `floraTildeX` at stepsize `(2 * L)⁻¹`. -/
theorem acgTildeX_eq_floraTildeX (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L : ℝ}
    (hL : 0 < L) (μ : ℝ) (x₀ : H) (j : ℕ) :
    acgTildeX g grad_g h L μ x₀ j =
      floraTildeX μ (2 * L)⁻¹ j (acgX g grad_g h L μ x₀ j) (acgY g grad_g h L μ x₀ j) :=
  acgMix_eq_floraTildeX hL μ j _ _

/-- Identification of `acgU ... (j + 1)` with `floraU (2 * L)⁻¹ ⊤`. -/
theorem acgU_succ_eq_floraU (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) :
    acgU g grad_g h L μ x₀ (j + 1) =
      floraU (2 * L)⁻¹ (⊤ : ℝ≥0∞) (acgTildeX g grad_g h L μ x₀ j)
        (acgTildeY g grad_g h L μ x₀ (j + 1)) := by
  rw [acgU_succ, floraU_top, inv_inv]

/-- Identification of `acgThetaStep` with `floraStepTheta` at `lam_F = (2 * L)⁻¹`, `A_k = ⊤`. -/
theorem acgThetaStep_eq_floraStepTheta (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L : ℝ}
    (hL : 0 < L) (μ : ℝ) (x₀ : H) (j : ℕ) (u : H) :
    acgThetaStep g grad_g h L μ x₀ j u =
      floraStepTheta μ (2 * L)⁻¹ (acgTildeX g grad_g h L μ x₀ j)
        (acgTildeY g grad_g h L μ x₀ (j + 1)) (acgGamma g grad_g h L μ x₀ j) ⊤ u := by
  rw [acgThetaStep_apply, floraStepTheta_apply, acgU_succ_eq_floraU]
  have hcoeff : (2 * (2 * L)⁻¹)⁻¹ = L := by field_simp [hL.ne']
  rw [hcoeff]

/-- Identification of `acgTheta` with `floraAggTheta` at `lam_F = (2 * L)⁻¹`, `δ0 = 0`, `α_F = 0`,
`A_k = ⊤`. -/
theorem acgTheta_eq_floraAggTheta (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L : ℝ}
    (hL : 0 < L) (μ : ℝ) (x₀ : H) (j : ℕ) (u : H) :
    acgTheta g grad_g h L μ x₀ j u =
      floraAggTheta μ (2 * L)⁻¹ 0 0 (acgTildeX g grad_g h L μ x₀)
        (acgTildeY g grad_g h L μ x₀) (acgGamma g grad_g h L μ x₀) (fun _ ↦ ⊤) j u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [acgTheta_succ_apply, floraAggTheta_succ_apply, zero_mul, add_zero,
      acgACum_eq_floraBCum hL, acgACum_eq_floraBCum hL, acgA_eq_floraBStep hL, ih,
      acgThetaStep_eq_floraStepTheta g grad_g h hL]

/-- Monotonicity of `acgY` relative to the trial iterate `acgTildeY`. -/
theorem acgY_succ_le_acgTildeY (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) :
    TauCeti.erealCompositeObj g h (acgY g grad_g h L μ x₀ (j + 1)) ≤
      TauCeti.erealCompositeObj g h (acgTildeY g grad_g h L μ x₀ (j + 1)) := by
  rw [acgY_succ]
  split_ifs with hle
  · exact hle
  · exact le_rfl

/-- Objective non-increase along `acgY`. -/
theorem acgY_succ_le_acgY (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ) (x₀ : H)
    (j : ℕ) :
    TauCeti.erealCompositeObj g h (acgY g grad_g h L μ x₀ (j + 1)) ≤
      TauCeti.erealCompositeObj g h (acgY g grad_g h L μ x₀ j) := by
  rw [acgY_succ]
  split_ifs with hle
  · exact le_rfl
  · exact le_of_not_ge hle

variable [CompleteSpace H]

/-- Every positive-index trial iterate `acgTildeY ... (j + 1)` lies in `dom h`. -/
theorem acgTildeY_succ_dom {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) :
    h (acgTildeY g grad_g h L μ x₀ (j + 1)) ≠ ⊤ := by
  have hη : (0 : ℝ≥0) < Real.toNNReal (2 * L + μ)⁻¹ :=
    Real.toNNReal_pos.2 (inv_pos.2 (by linarith))
  rw [acgTildeY_succ]
  exact TauCeti.apply_proxGradStep_ne_top grad_g hh.isProper hh.lowerSemicontinuous
    hh.convex_epigraph hη _

/-- Every trial iterate `acgTildeY ... j` lies in `dom h` when `x₀ ∈ dom h`. -/
theorem acgTildeY_dom {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ) (hx₀ : h x₀ ≠ ⊤) (j : ℕ) :
    h (acgTildeY g grad_g h L μ x₀ j) ≠ ⊤ := by
  rcases j with _ | j
  · simpa using hx₀
  · exact acgTildeY_succ_dom hh hL hμ x₀ j

/-- Every positive-index primal iterate `acgY ... (j + 1)` lies in `dom h`. -/
theorem acgY_succ_dom {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) :
    h (acgY g grad_g h L μ x₀ (j + 1)) ≠ ⊤ := by
  have hty : TauCeti.erealCompositeObj g h (acgTildeY g grad_g h L μ x₀ (j + 1)) ≠ ⊤ :=
    TauCeti.erealCompositeObj_eq_top_iff.not.2 (acgTildeY_succ_dom hh hL hμ x₀ j)
  exact TauCeti.erealCompositeObj_eq_top_iff.not.1
    (ne_top_of_le_ne_top hty (acgY_succ_le_acgTildeY g grad_g h L μ x₀ j))

/-- Every primal iterate `acgY ... j` lies in `dom h` when `x₀ ∈ dom h`. -/
theorem acgY_dom {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ) (hx₀ : h x₀ ≠ ⊤) (j : ℕ) :
    h (acgY g grad_g h L μ x₀ j) ≠ ⊤ := by
  rcases j with _ | j
  · simpa using hx₀
  · exact acgY_succ_dom hh hL hμ x₀ j

end AcgDefs

/-! ### 3. FLOrA embedding of ACG -/

section AcgFloraEmbedding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma strongConvexOn_linearized_quad (c₀ c : ℝ) (v x₀ : H) :
    StrongConvexOn univ c (fun u : H ↦ c₀ + ⟪v, u - x₀⟫ + c / 2 * ‖u - x₀‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  set k₀ : ℝ := c₀ - ⟪v, x₀⟫ + c / 2 * ‖x₀‖ ^ 2
  have heq :
      (fun u : H ↦ c₀ + ⟪v, u - x₀⟫ + c / 2 * ‖u - x₀‖ ^ 2 - c / 2 * ‖u‖ ^ 2) =
        fun u ↦ k₀ + (⟪v, u⟫ - c * ⟪u, x₀⟫) := by
    ext u; rw [inner_sub_right, norm_sub_sq_real u x₀]; dsimp only [k₀]; ring
  rw [heq]
  refine (ConvexOn.add_const ?_ k₀).congr fun x _ ↦ add_comm _ _
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left]
  linarith

private lemma hasFDerivAt_linearized_quad (c₀ c : ℝ) (v x₀ z : H) :
    HasFDerivAt (fun u : H ↦ c₀ + ⟪v, u - x₀⟫ + c / 2 * ‖u - x₀‖ ^ 2)
      (innerSL ℝ (v + c • (z - x₀))) z := by
  have hconst : HasFDerivAt (fun _ : H ↦ c₀) (0 : H →L[ℝ] ℝ) z := hasFDerivAt_const c₀ z
  have hlin : HasFDerivAt (fun u : H ↦ ⟪v, u - x₀⟫) (innerSL ℝ v) z := by
    refine ((innerSL ℝ v).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)).congr_fderiv ?_
    ext w; simp
  have hquad : HasFDerivAt (fun u : H ↦ c / 2 * ‖u - x₀‖ ^ 2) (innerSL ℝ (c • (z - x₀))) z := by
    have hsq := ((hasStrictFDerivAt_norm_sq (z - x₀)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x₀)).const_mul (c / 2)
    refine hsq.congr_fderiv ?_
    ext w
    simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, real_inner_smul_left]
    ring
  refine ((hconst.add hlin).add hquad).congr_fderiv ?_
  ext w; simp

/-- The ACG surrogate model `acgGamma ... j` is closed, proper, and `(μ + 2 * L)`-strongly convex
when `0 < L` and `0 ≤ μ`. -/
theorem acgGamma_strongConvex {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) :
    IsClosedProperStrongConvex (μ + 2 * L) (acgGamma g grad_g h L μ x₀ j) := by
  set tx_j := acgTildeX g grad_g h L μ x₀ j
  let q : H → ℝ := fun u ↦ g tx_j + ⟪grad_g tx_j, u - tx_j⟫ + (μ + 2 * L) / 2 * ‖u - tx_j‖ ^ 2
  have hq_sc : StrongConvexOn univ (μ + 2 * L) q :=
    strongConvexOn_linearized_quad (g tx_j) (μ + 2 * L) (grad_g tx_j) tx_j
  have hq_cont : Continuous q := by dsimp only [q]; fun_prop
  have hΓ_eq : acgGamma g grad_g h L μ x₀ j = TauCeti.erealCompositeObj q h := by
    ext u
    simp only [acgGamma_apply, TauCeti.erealCompositeObj_def, q, tx_j]
    congr 2; ring
  rw [hΓ_eq]
  exact IsClosedProperStrongConvex.erealCompositeObj (by linarith) hq_sc hq_cont hh

/-- Lower-model inequality `Γ_j(u) ≤ ψ(u) + L * ‖u - tx_j‖ ^ 2` (`\label{lem:acg_Gamma}`(a)). -/
theorem acgGamma_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (x₀ : H) (j : ℕ) (u : H) :
    acgGamma g grad_g h L μ x₀ j u ≤
      TauCeti.erealCompositeObj g h u +
        ((L * ‖u - acgTildeX g grad_g h L μ x₀ j‖ ^ 2 : ℝ) : EReal) := by
  set tx_j := acgTildeX g grad_g h L μ x₀ j
  have hsc := hg_sc.add_inner_add_half_le_of_hasFDerivAt (hg_lip.hasFDerivAt tx_j) u
  have hcoe : ((g tx_j + ⟪grad_g tx_j, u - tx_j⟫ + (2 * L + μ) / 2 * ‖u - tx_j‖ ^ 2 : ℝ) : EReal) ≤
      ((g u + L * ‖u - tx_j‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith)
  rw [acgGamma_apply, TauCeti.erealCompositeObj_def]
  calc ((g tx_j + ⟪grad_g tx_j, u - tx_j⟫ + (2 * L + μ) / 2 * ‖u - tx_j‖ ^ 2 : ℝ) : EReal) + h u
      ≤ ((g u + L * ‖u - tx_j‖ ^ 2 : ℝ) : EReal) + h u := add_le_add_left hcoe (h u)
    _ = ((g u : EReal) + h u) + ((L * ‖u - tx_j‖ ^ 2 : ℝ) : EReal) := by
          rw [EReal.coe_add, add_right_comm]

/-- Rewritten ACG auxiliary update (`\label{lem:acg_xj}`, `\eqref{eq:x-new}`). -/
theorem acgX_succ_eq (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) :
    acgX g grad_g h L μ x₀ (j + 1) =
      (acgTau L μ (j + 1))⁻¹ •
        (acgTau L μ j • acgX g grad_g h L μ x₀ j -
          acgA L μ j • acgU g grad_g h L μ x₀ (j + 1) +
          (μ * acgA L μ j) • acgTildeY g grad_g h L μ x₀ (j + 1)) := by
  have hA_ne : acgACum L μ (j + 1) ≠ 0 := (acgACum_succ_pos hL hμ j).ne'
  have hsq : 2 * L * (acgA L μ j) ^ 2 = acgACum L μ (j + 1) * acgTau L μ j :=
    two_mul_L_mul_acgA_sq hL hμ j
  have hcoeff_x : acgTau L μ j - acgA L μ j * (2 * L * (acgA L μ j / acgACum L μ (j + 1))) = 0 := by
    field_simp [hA_ne]; linarith
  have hcoeff_y : acgA L μ j * (2 * L * (acgACum L μ j / acgACum L μ (j + 1))) =
      2 * acgACum L μ j * acgA L μ j * L / acgACum L μ (j + 1) := by field_simp [hA_ne]
  have hcoeff_ty : acgA L μ j * (2 * L) + μ * acgA L μ j = (2 * L + μ) * acgA L μ j := by ring
  have hτ_eq : acgACum L μ (j + 1) * μ + 1 = acgTau L μ (j + 1) := by rw [acgTau_eq]; ring
  rw [acgX_succ, hτ_eq]
  congr 1
  rw [acgU_succ, acgTildeX_def, acgMix_def]
  set x_j := acgX g grad_g h L μ x₀ j
  set y_j := acgY g grad_g h L μ x₀ j
  set ty_next := acgTildeY g grad_g h L μ x₀ (j + 1)
  have hexpand :
      acgTau L μ j • x_j -
          acgA L μ j • ((2 * L) •
            ((acgACum L μ j / acgACum L μ (j + 1)) • y_j +
              (acgA L μ j / acgACum L μ (j + 1)) • x_j - ty_next)) +
          (μ * acgA L μ j) • ty_next =
        (acgTau L μ j - acgA L μ j * (2 * L * (acgA L μ j / acgACum L μ (j + 1)))) • x_j +
          (acgA L μ j * (2 * L) + μ * acgA L μ j) • ty_next -
          (acgA L μ j * (2 * L * (acgACum L μ j / acgACum L μ (j + 1)))) • y_j := by module
  rw [hexpand, hcoeff_x, zero_smul, zero_add, hcoeff_ty, hcoeff_y]

/-- Equivalence of the ACG auxiliary update with `floraNextX`. -/
theorem acgX_succ_eq_floraNextX (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) :
    acgX g grad_g h L μ x₀ (j + 1) =
      floraNextX μ (2 * L)⁻¹ j (acgX g grad_g h L μ x₀ j)
        (acgTildeY g grad_g h L μ x₀ (j + 1))
        (floraU (2 * L)⁻¹ (⊤ : ℝ≥0∞) (acgTildeX g grad_g h L μ x₀ j)
          (acgTildeY g grad_g h L μ x₀ (j + 1))) := by
  rw [acgX_succ_eq g grad_g h hL hμ, floraNextX_def, acgTau_eq_floraTau hL,
    acgTau_eq_floraTau hL, acgA_eq_floraBStep hL, acgU_succ_eq_floraU, mul_comm μ]
  congr 1; abel

variable [CompleteSpace H]

/-- Global optimality of `ty_{j + 1}` for the ACG surrogate `Γ_j` (`\label{lem:acg_Gamma}`(b)). -/
theorem acgTildeY_isMin_acgGamma {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) (u : H) :
    acgGamma g grad_g h L μ x₀ j (acgTildeY g grad_g h L μ x₀ (j + 1)) ≤
      acgGamma g grad_g h L μ x₀ j u := by
  set tx_j := acgTildeX g grad_g h L μ x₀ j
  set η : ℝ≥0 := Real.toNNReal (2 * L + μ)⁻¹
  have h2Lμ : 0 < 2 * L + μ := by linarith
  have hη : 0 < η := Real.toNNReal_pos.2 (inv_pos.2 h2Lμ)
  have hη_coe : (η : ℝ) = (2 * L + μ)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 h2Lμ.le)
  set ty_next := acgTildeY g grad_g h L μ x₀ (j + 1)
  have hsub : TauCeti.gradMapping grad_g h η tx_j - grad_g tx_j ∈
      TauCeti.subdifferential (innerₗ H) h ty_next := by
    simpa only [ty_next, acgTildeY_succ, tx_j, η] using
      TauCeti.gradMapping_sub_mem_subdifferential grad_g hh.isProper hh.lowerSemicontinuous
        hh.convex_epigraph hη tx_j
  let q : H → ℝ := fun v ↦ g tx_j + ⟪grad_g tx_j, v - tx_j⟫ + (2 * L + μ) / 2 * ‖v - tx_j‖ ^ 2
  let grad_q : H → H := fun v ↦ grad_g tx_j + (2 * L + μ) • (v - tx_j)
  have hq_conv : ConvexOn ℝ univ q :=
    (strongConvexOn_linearized_quad (g tx_j) (2 * L + μ) (grad_g tx_j) tx_j).convexOn
      (fun r ↦ by positivity)
  have hq_deriv : ∀ v, HasFDerivAt q (innerSL ℝ (grad_q v)) v := fun v ↦
    hasFDerivAt_linearized_quad (g tx_j) (2 * L + μ) (grad_g tx_j) tx_j v
  have hneg_eq : TauCeti.gradMapping grad_g h η tx_j - grad_g tx_j = -grad_q ty_next := by
    rw [TauCeti.gradMapping_of_pos grad_g h hη tx_j, hη_coe, inv_inv]
    change (2 * L + μ) • (tx_j - ty_next) - grad_g tx_j =
      -(grad_g tx_j + (2 * L + μ) • (ty_next - tx_j))
    module
  rw [hneg_eq] at hsub
  have hmin := (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
    hh.isProper hh.convex_epigraph hq_conv hq_deriv ty_next).1 hsub u
  simpa only [TauCeti.erealCompositeObj_def, acgGamma_apply, q, tx_j, ty_next] using hmin

/-- Relative inexactness inequality for the ACG surrogate model (`\label{lem:acg_ALAM_ineq}`,
`\eqref{ineq:psi}`). -/
theorem acg_alam_ineq {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g) (x₀ : H) (j : ℕ) :
    L⁻¹ * ((TauCeti.erealCompositeObj g h (acgTildeY g grad_g h L μ x₀ (j + 1))).toReal +
        L * ‖acgTildeY g grad_g h L μ x₀ (j + 1) - acgTildeX g grad_g h L μ x₀ j‖ ^ 2 -
        (acgGamma g grad_g h L μ x₀ j (acgTildeY g grad_g h L μ x₀ (j + 1))).toReal) ≤
      1 / 2 * ‖acgTildeY g grad_g h L μ x₀ (j + 1) - acgTildeX g grad_g h L μ x₀ j‖ ^ 2 := by
  set tx_j := acgTildeX g grad_g h L μ x₀ j
  set ty_next := acgTildeY g grad_g h L μ x₀ (j + 1)
  have hty_top : h ty_next ≠ ⊤ := acgTildeY_succ_dom hh hL hμ x₀ j
  have hty_bot : h ty_next ≠ ⊥ := hh.ne_bot ty_next
  have hψ_real : (TauCeti.erealCompositeObj g h ty_next).toReal =
      g ty_next + (h ty_next).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj hty_bot hty_top, EReal.toReal_coe,
      TauCeti.compositeObj_def]
  have hΓ_real : (acgGamma g grad_g h L μ x₀ j ty_next).toReal =
      g tx_j + ⟪grad_g tx_j, ty_next - tx_j⟫ + (2 * L + μ) / 2 * ‖ty_next - tx_j‖ ^ 2 +
        (h ty_next).toReal := by
    conv_lhs =>
      rw [acgGamma_apply, ← EReal.coe_toReal hty_top hty_bot, ← EReal.coe_add, EReal.toReal_coe]
  have hsmooth := hg_lip.apply_le_add_inner_add_div_norm_sq tx_j ty_next
  have hdiff : (TauCeti.erealCompositeObj g h ty_next).toReal + L * ‖ty_next - tx_j‖ ^ 2 -
      (acgGamma g grad_g h L μ x₀ j ty_next).toReal ≤ L / 2 * ‖ty_next - tx_j‖ ^ 2 := by
    rw [hψ_real, hΓ_real]; linarith
  calc L⁻¹ * ((TauCeti.erealCompositeObj g h ty_next).toReal + L * ‖ty_next - tx_j‖ ^ 2 -
          (acgGamma g grad_g h L μ x₀ j ty_next).toReal)
      ≤ L⁻¹ * (L / 2 * ‖ty_next - tx_j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 hL.le)
    _ = 1 / 2 * ‖ty_next - tx_j‖ ^ 2 := by field_simp [hL.ne']

/-- Every ACG trajectory on a `μ`-strongly convex, `(L + μ)`-smooth composite objective is an
instance of the FLOrA framework. -/
theorem isFloraTrajectory_acg {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) :
    IsFloraTrajectory (TauCeti.erealCompositeObj g h) μ (1 / 2) (2 * L)⁻¹ 0 0
      (acgX g grad_g h L μ x₀) (acgY g grad_g h L μ x₀)
      (acgTildeX g grad_g h L μ x₀) (acgTildeY g grad_g h L μ x₀)
      (acgTildeY g grad_g h L μ x₀) (acgGamma g grad_g h L μ x₀) (fun _ ↦ ⊤) := by
  rw [isFloraTrajectory_iff]
  refine ⟨IsClosedProperStrongConvex.erealCompositeObj hμ hg_sc hg_lip.continuous hh,
    by norm_num, by norm_num, by positivity, le_rfl, le_rfl, by positivity, ?_, rfl, ?_⟩
  · simpa [TauCeti.erealCompositeObj_eq_top_iff] using hx₀
  · intro j
    rw [isFloraStep_iff]
    have hcoeff_L : (2 * (2 * L)⁻¹)⁻¹ = L := by field_simp [hL.ne']
    have hcoeff_2L : 2 * (2 * L)⁻¹ = L⁻¹ := by field_simp [hL.ne']
    have hty_dom : h (acgTildeY g grad_g h L μ x₀ (j + 1)) ≠ ⊤ :=
      acgTildeY_succ_dom hh hL hμ x₀ j
    refine ⟨acgTildeX_eq_floraTildeX g grad_g h hL μ x₀ j, by simp,
      TauCeti.erealCompositeObj_eq_top_iff.not.2 hty_dom, ?_, ?_, ⟨?_, ?_⟩, ?_,
      acgY_succ_le_acgTildeY g grad_g h L μ x₀ j,
      acgX_succ_eq_floraNextX g grad_g h hL hμ x₀ j⟩
    · simpa only [inv_inv] using acgGamma_strongConvex hh hL hμ x₀ j
    · intro v; rw [hcoeff_L]; exact acgGamma_le hg_sc hg_lip x₀ j v
    · rw [acgGamma_apply]; exact EReal.add_ne_top (EReal.coe_ne_top _) hty_dom
    · intro v
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_div, zero_mul, EReal.coe_zero,
        add_zero]
      exact acgTildeY_isMin_acgGamma hh hL hμ x₀ j v
    · simp only [floraHatU_top, smul_zero, norm_zero, sq, zero_mul, mul_zero, zero_add, add_zero]
      rw [hcoeff_L, hcoeff_2L]
      simpa only [sq] using acg_alam_ineq hh hL hμ hg_lip x₀ j

end AcgFloraEmbedding

/-! ### 4. Convergence rates of ACG -/

section AcgConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Primal objective gap guarantee for ACG (`\label{lem:acg_convergence}`,
`\eqref{ineq:acg_primal_gap}`): for any optimal point `xStar` and every `j ≥ 1`,
`ψ(y_j) - ψ(xStar) ≤ ‖xStar - x₀‖ ^ 2 / (2 * A_j)`. -/
theorem acg_primal_gap_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ xStar : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤)
    (hxStar : ∀ w : H, TauCeti.erealCompositeObj g h xStar ≤ TauCeti.erealCompositeObj g h w)
    {j : ℕ} (hj : 1 ≤ j) :
    TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ j) - TauCeti.compositeObj g h xStar ≤
      ‖xStar - x₀‖ ^ 2 / (2 * acgACum L μ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hgap := flora_obj_gap_le (isFloraTrajectory_acg hh hL hμ hg_sc hg_lip hx₀) hxStar m
  have hy_top : h (acgY g grad_g h L μ x₀ (m + 1)) ≠ ⊤ := acgY_succ_dom hh hL hμ x₀ m
  have hxStar_top : h xStar ≠ ⊤ :=
    TauCeti.erealCompositeObj_eq_top_iff.not.1
      (ne_top_of_le_ne_top (TauCeti.erealCompositeObj_eq_top_iff.not.2 hx₀) (hxStar x₀))
  rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) hy_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) hxStar_top,
    EReal.toReal_coe, EReal.toReal_coe, acgX_zero, zero_mul, zero_div, add_zero,
    ← acgACum_eq_floraBCum hL, norm_sub_rev x₀ xStar] at hgap

/-- Gradient-mapping norm convergence guarantee for ACG (`\label{lem:acg_convergence}`,
`\eqref{ineq:acg_grad_mapping}`): for any optimal point `xStar` and every `j ≥ 1`,
`‖G_ψ^{(2L + μ)⁻¹}(tx_{j - 1})‖ ≤ (2 * L + μ) * ‖xStar - x₀‖ / √(L * A_j)`. -/
theorem acg_gradMapping_norm_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    {x₀ xStar : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤)
    (hxStar : ∀ w : H, TauCeti.erealCompositeObj g h xStar ≤ TauCeti.erealCompositeObj g h w)
    {j : ℕ} (hj : 1 ≤ j) :
    ‖TauCeti.gradMapping grad_g h (Real.toNNReal (2 * L + μ)⁻¹)
        (acgTildeX g grad_g h L μ x₀ (j - 1))‖ ≤
      (2 * L + μ) * ‖xStar - x₀‖ / Real.sqrt (L * acgACum L μ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_sub_one]
  set η : ℝ≥0 := Real.toNNReal (2 * L + μ)⁻¹
  have h2Lμ : 0 < 2 * L + μ := by linarith
  have hη : 0 < η := Real.toNNReal_pos.2 (inv_pos.2 h2Lμ)
  have hη_coe : (η : ℝ) = (2 * L + μ)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 h2Lμ.le)
  have hdisp := TauCeti.norm_proxGradStep_sub_eq grad_g h hη (acgTildeX g grad_g h L μ x₀ m)
  rw [hη_coe] at hdisp
  have hgrad_eq : ‖TauCeti.gradMapping grad_g h η (acgTildeX g grad_g h L μ x₀ m)‖ =
      (2 * L + μ) * ‖acgTildeY g grad_g h L μ x₀ (m + 1) - acgTildeX g grad_g h L μ x₀ m‖ := by
    rw [acgTildeY_succ, hdisp, ← mul_assoc, mul_inv_cancel₀ h2Lμ.ne', one_mul]
  have hstep := flora_step_norm_le (isFloraTrajectory_acg hh hL hμ hg_sc hg_lip hx₀)
    (by norm_num : (1 / 2 : ℝ) < 1) hxStar m
  rw [acgX_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero, ← acgACum_eq_floraBCum hL,
    norm_sub_rev x₀ xStar] at hstep
  have hA_pos : 0 < acgACum L μ (m + 1) := acgACum_succ_pos hL hμ m
  have hratio : Real.sqrt (2 * L)⁻¹ / Real.sqrt ((1 - 1 / 2) * acgACum L μ (m + 1)) =
      (Real.sqrt (L * acgACum L μ (m + 1)))⁻¹ := by
    rw [← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
    congr 1; field_simp [hL.ne', hA_pos.ne']; ring
  rw [hgrad_eq]
  calc (2 * L + μ) * ‖acgTildeY g grad_g h L μ x₀ (m + 1) - acgTildeX g grad_g h L μ x₀ m‖
      ≤ (2 * L + μ) * (Real.sqrt (2 * L)⁻¹ * ‖xStar - x₀‖ /
          Real.sqrt ((1 - 1 / 2) * acgACum L μ (m + 1))) :=
        mul_le_mul_of_nonneg_left hstep h2Lμ.le
    _ = (2 * L + μ) * ‖xStar - x₀‖ *
          (Real.sqrt (2 * L)⁻¹ / Real.sqrt ((1 - 1 / 2) * acgACum L μ (m + 1))) := by ring
    _ = (2 * L + μ) * ‖xStar - x₀‖ / Real.sqrt (L * acgACum L μ (m + 1)) := by
        rw [hratio, div_eq_mul_inv]

end AcgConvergence

/-! ### 5. Estimating sequence and relative-distance technical lemma -/

section AcgEstimatingSequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Each single-step ACG model `acgThetaStep ... j` is `μ`-strongly convex on `univ`
(`\label{lem:gamma}`(a)). -/
theorem strongConvexOn_acgThetaStep (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L : ℝ}
    (hL : 0 < L) (μ : ℝ) (x₀ : H) (j : ℕ) :
    StrongConvexOn univ μ (acgThetaStep g grad_g h L μ x₀ j) := by
  have heq : acgThetaStep g grad_g h L μ x₀ j =
      floraStepTheta μ (2 * L)⁻¹ (acgTildeX g grad_g h L μ x₀ j)
        (acgTildeY g grad_g h L μ x₀ (j + 1)) (acgGamma g grad_g h L μ x₀ j) ⊤ :=
    funext (acgThetaStep_eq_floraStepTheta g grad_g h hL μ x₀ j)
  rw [heq]; exact strongConvexOn_floraStepTheta μ (2 * L)⁻¹ _ _ _ _

/-- Each aggregated ACG model `acgTheta ... (j + 1)` is `μ`-strongly convex on `univ`
(`\label{lem:gamma}`(a)). -/
theorem strongConvexOn_acgTheta_succ (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) :
    StrongConvexOn univ μ (acgTheta g grad_g h L μ x₀ (j + 1)) := by
  have heq : acgTheta g grad_g h L μ x₀ (j + 1) =
      floraAggTheta μ (2 * L)⁻¹ 0 0 (acgTildeX g grad_g h L μ x₀)
        (acgTildeY g grad_g h L μ x₀) (acgGamma g grad_g h L μ x₀) (fun _ ↦ ⊤) (j + 1) :=
    funext (acgTheta_eq_floraAggTheta g grad_g h hL μ x₀ (j + 1))
  rw [heq]; exact strongConvexOn_floraAggTheta_succ hμ (by positivity) 0 0 _ _ _ _ j

/-- Continuity of the single-step quadratic model `acgThetaStep ... j`. -/
theorem continuous_acgThetaStep (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ)
    (x₀ : H) (j : ℕ) : Continuous (acgThetaStep g grad_g h L μ x₀ j) := by
  rw [acgThetaStep_def]; fun_prop

/-- Continuity of the aggregated quadratic model `acgTheta ... j`. -/
theorem continuous_acgTheta (g : H → ℝ) (grad_g : H → H) (h : H → EReal) (L μ : ℝ)
    (x₀ : H) (j : ℕ) : Continuous (acgTheta g grad_g h L μ x₀ j) := by
  induction j with
  | zero => rw [acgTheta_zero]; exact continuous_const
  | succ j ih =>
    rw [acgTheta_succ]
    have hstep := continuous_acgThetaStep g grad_g h L μ x₀ j
    fun_prop

/-- The aggregated model `acgTheta ... (j + 1)` (lifted to `EReal`) is closed, proper, and
`μ`-strongly convex when `0 < L` and `0 ≤ μ`. -/
theorem acgTheta_succ_isClosedProperStrongConvex (g : H → ℝ) (grad_g : H → H) (h : H → EReal)
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (x₀ : H) (j : ℕ) :
    IsClosedProperStrongConvex μ (fun u ↦ (acgTheta g grad_g h L μ x₀ (j + 1) u : EReal)) :=
  IsClosedProperStrongConvex.of_strongConvexOn_continuous hμ
    (strongConvexOn_acgTheta_succ g grad_g h hL hμ x₀ j)
    (continuous_acgTheta g grad_g h L μ x₀ (j + 1))

variable [CompleteSpace H]

/-- Exact quadratic expansion of `A_j * Θ_j(u) + ‖u - x₀‖ ^ 2 / 2` around `x_j`. -/
theorem acg_agg_quad_eq {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) (j : ℕ) (u : H) :
    acgACum L μ j * acgTheta g grad_g h L μ x₀ j u + ‖u - x₀‖ ^ 2 / 2 =
      acgACum L μ j * acgTheta g grad_g h L μ x₀ j (acgX g grad_g h L μ x₀ j) +
        ‖acgX g grad_g h L μ x₀ j - x₀‖ ^ 2 / 2 +
        acgTau L μ j / 2 * ‖u - acgX g grad_g h L μ x₀ j‖ ^ 2 := by
  have hquad := flora_agg_quad_eq (isFloraTrajectory_acg hh hL hμ hg_sc hg_lip hx₀) j u
  rwa [acgX_zero, ← acgACum_eq_floraBCum hL, ← acgTau_eq_floraTau hL,
    ← acgTheta_eq_floraAggTheta g grad_g h hL, ← acgTheta_eq_floraAggTheta g grad_g h hL] at hquad

/-- Global optimality of `x_j` for `u ↦ A_j * Θ_j(u) + ‖u - x₀‖ ^ 2 / 2`
(`\label{lem:gamma}`(b)). -/
theorem acgX_isMin_agg_quad {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) (j : ℕ) (u : H) :
    acgACum L μ j * acgTheta g grad_g h L μ x₀ j (acgX g grad_g h L μ x₀ j) +
        ‖acgX g grad_g h L μ x₀ j - x₀‖ ^ 2 / 2 ≤
      acgACum L μ j * acgTheta g grad_g h L μ x₀ j u + ‖u - x₀‖ ^ 2 / 2 := by
  have hτ : 0 ≤ acgTau L μ j := (acgTau_pos hL hμ j).le
  have hrem : 0 ≤ acgTau L μ j / 2 * ‖u - acgX g grad_g h L μ x₀ j‖ ^ 2 := by positivity
  linarith [acg_agg_quad_eq hh hL hμ hg_sc hg_lip hx₀ j u]

/-- Uniqueness of the minimizer `x_j` of `u ↦ A_j * Θ_j(u) + ‖u - x₀‖ ^ 2 / 2`
(`\label{lem:gamma}`(b)). -/
theorem acgX_unique_isMin_agg_quad {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) (j : ℕ) {u : H}
    (hle :
      acgACum L μ j * acgTheta g grad_g h L μ x₀ j u + ‖u - x₀‖ ^ 2 / 2 ≤
        acgACum L μ j * acgTheta g grad_g h L μ x₀ j (acgX g grad_g h L μ x₀ j) +
          ‖acgX g grad_g h L μ x₀ j - x₀‖ ^ 2 / 2) :
    u = acgX g grad_g h L μ x₀ j := by
  have hτ : 1 ≤ acgTau L μ j := acgTau_ge_one hL hμ j
  have hquad := acg_agg_quad_eq hh hL hμ hg_sc hg_lip hx₀ j u
  have hnorm_le : ‖u - acgX g grad_g h L μ x₀ j‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖u - acgX g grad_g h L μ x₀ j‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hnorm_le (sq_nonneg _))))

/-- Single-step lower-model inequality `θ_{j + 1}(u) ≤ ψ(u)` for `u ∈ dom h`
(`\label{lem:gamma}`(c)). -/
theorem acgThetaStep_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ u : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) (j : ℕ) (hu : h u ≠ ⊤) :
    acgThetaStep g grad_g h L μ x₀ j u ≤ TauCeti.compositeObj g h u := by
  have hstep := ((isFloraTrajectory_acg hh hL hμ hg_sc hg_lip hx₀).isFloraPrefix (j + 1)).step
    (Nat.lt_succ_self j)
  have hle := floraStepTheta_le_toReal_of_step hμ (by positivity : (0 : ℝ) < (2 * L)⁻¹) hstep
    (TauCeti.erealCompositeObj_eq_top_iff.not.2 hu)
  rwa [← acgThetaStep_eq_floraStepTheta g grad_g h hL,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu, EReal.toReal_coe] at hle

/-- Aggregated lower-model inequality `Θ_{j + 1}(u) ≤ ψ(u)` for `u ∈ dom h`
(`\label{lem:gamma}`(c)). -/
theorem acgTheta_succ_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ u : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) (j : ℕ) (hu : h u ≠ ⊤) :
    acgTheta g grad_g h L μ x₀ (j + 1) u ≤ TauCeti.compositeObj g h u := by
  have hle := floraAggTheta_succ_le (isFloraTrajectory_acg hh hL hμ hg_sc hg_lip hx₀) j
    (TauCeti.erealCompositeObj_eq_top_iff.not.2 hu)
  rwa [← acgTheta_eq_floraAggTheta g grad_g h hL, floraDelta_zero_delta, add_zero,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu, EReal.toReal_coe] at hle

/-- Estimating-sequence induction inequality `A_j * ψ(y_j) ≤ A_j * Θ_j(u) + ‖u - x₀‖ ^ 2 / 2`
(`\label{lem:gamma}`(d), `\eqref{ineq:induction}`). -/
theorem acg_induction_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) (j : ℕ) (u : H) :
    acgACum L μ j * TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ j) ≤
      acgACum L μ j * acgTheta g grad_g h L μ x₀ j u + ‖u - x₀‖ ^ 2 / 2 := by
  have hge := flora_agg_quad_ge (isFloraTrajectory_acg hh hL hμ hg_sc hg_lip hx₀) j u
  have hsum_nn :
      0 ≤ ∑ i ∈ Finset.range j,
        floraBCum μ (2 * L)⁻¹ (i + 1) * (1 - 1 / 2) / (2 * (2 * L)⁻¹) *
          ‖acgTildeY g grad_g h L μ x₀ (i + 1) - acgTildeX g grad_g h L μ x₀ i‖ ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hB : 0 ≤ floraBCum μ (2 * L)⁻¹ (i + 1) := floraBCum_nonneg hμ (by positivity) (i + 1)
    positivity
  have hy_top : h (acgY g grad_g h L μ x₀ j) ≠ ⊤ := acgY_dom hh hL hμ hx₀ j
  rw [acgX_zero, ← acgACum_eq_floraBCum hL, ← acgTheta_eq_floraAggTheta g grad_g h hL,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) hy_top, EReal.toReal_coe] at hge
  linarith

/-- Existence and uniqueness of the global minimizer `hatX` of `acgTheta ... (j + 1)` when
`0 < L` and `0 < μ`. -/
theorem exists_isMinOn_acgTheta_succ (g : H → ℝ) (grad_g : H → H) (h : H → EReal) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (x₀ : H) (j : ℕ) :
    ∃! hatX : H,
      ∀ u : H, acgTheta g grad_g h L μ x₀ (j + 1) hatX ≤ acgTheta g grad_g h L μ x₀ (j + 1) u := by
  obtain ⟨hatX, ⟨_, hmin⟩, huniq⟩ :=
    (acgTheta_succ_isClosedProperStrongConvex g grad_g h hL hμ.le x₀ j).existsUnique_isMin hμ
  exact ⟨hatX, fun u ↦ EReal.coe_le_coe_iff.1 (hmin u), fun y hy ↦
    huniq y ⟨EReal.coe_ne_top _, fun u ↦ EReal.coe_le_coe_iff.2 (hy u)⟩⟩

/-- Subgradient membership `s_j = A_j⁻¹ • (x₀ - x_j) ∈ ∂Θ_j(x_j)` for `j ≥ 1`. -/
theorem acgS_mem_subdifferential {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 ≤ μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) :
    acgS g grad_g h L μ x₀ j ∈
      TauCeti.subdifferential (innerₗ H) (fun u ↦ (acgTheta g grad_g h L μ x₀ j u : EReal))
        (acgX g grad_g h L μ x₀ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hA_pos : 0 < acgACum L μ (m + 1) := acgACum_succ_pos hL hμ m
  have hΘ_cpc : IsClosedProperConvex (fun u ↦ (acgTheta g grad_g h L μ x₀ (m + 1) u : EReal)) :=
    (acgTheta_succ_isClosedProperStrongConvex g grad_g h hL hμ x₀ m).isClosedProperConvex
  rw [acgS_def, ← isMinOn_add_quad_iff_mem_subdifferential hΘ_cpc (inv_nonneg.2 hA_pos.le) x₀]
  intro u
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hdiv := div_le_div_of_nonneg_right
    (acgX_isMin_agg_quad hh hL hμ hg_sc hg_lip hx₀ (m + 1) u) hA_pos.le
  have hA_ne : acgACum L μ (m + 1) ≠ 0 := hA_pos.ne'
  calc acgTheta g grad_g h L μ x₀ (m + 1) (acgX g grad_g h L μ x₀ (m + 1)) +
          (acgACum L μ (m + 1))⁻¹ / 2 * ‖acgX g grad_g h L μ x₀ (m + 1) - x₀‖ ^ 2
      = (acgACum L μ (m + 1) *
            acgTheta g grad_g h L μ x₀ (m + 1) (acgX g grad_g h L μ x₀ (m + 1)) +
          ‖acgX g grad_g h L μ x₀ (m + 1) - x₀‖ ^ 2 / 2) / acgACum L μ (m + 1) := by
        field_simp [hA_ne]
    _ ≤ (acgACum L μ (m + 1) * acgTheta g grad_g h L μ x₀ (m + 1) u +
          ‖u - x₀‖ ^ 2 / 2) / acgACum L μ (m + 1) := hdiv
    _ = acgTheta g grad_g h L μ x₀ (m + 1) u + (acgACum L μ (m + 1))⁻¹ / 2 * ‖u - x₀‖ ^ 2 := by
        field_simp [hA_ne]

/-- Relative-distance primal-model gap bound (`\label{lem:tech}`(a), `\eqref{ineq:mj_mu}`):
if `3 / μ ≤ A_j` (`j ≥ 1`) and `hatX` minimizes `Θ_j`, then
`ψ(y_j) - Θ_j(hatX) ≤ (μ / (μ * A_j - 2)) * ‖y_j - x₀‖ ^ 2`. -/
theorem acg_psi_sub_aggTheta_min_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    {x₀ hatX : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 < μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) (hA : 3 / μ ≤ acgACum L μ j)
    (hhatX : ∀ u : H, acgTheta g grad_g h L μ x₀ j hatX ≤ acgTheta g grad_g h L μ x₀ j u) :
    TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ j) -
        acgTheta g grad_g h L μ x₀ j hatX ≤
      μ / (μ * acgACum L μ j - 2) * ‖acgY g grad_g h L μ x₀ j - x₀‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  set A := acgACum L μ (m + 1)
  set y := acgY g grad_g h L μ x₀ (m + 1)
  set Θ := acgTheta g grad_g h L μ x₀ (m + 1)
  have hA_pos : 0 < A := acgACum_succ_pos hL hμ.le m
  have h3_le : 3 ≤ μ * A := by linarith [(div_le_iff₀ hμ).1 hA]
  have hdenom_pos : 0 < μ * A - 2 := by linarith
  have hind_div : TauCeti.compositeObj g h y ≤ Θ hatX + ‖hatX - x₀‖ ^ 2 / (2 * A) := by
    have hdiv := div_le_div_of_nonneg_right
      (acg_induction_le hh hL hμ.le hg_sc hg_lip hx₀ (m + 1) hatX) hA_pos.le
    calc TauCeti.compositeObj g h y
        = A * TauCeti.compositeObj g h y / A := (mul_div_cancel_left₀ _ hA_pos.ne').symm
      _ ≤ (A * Θ hatX + ‖hatX - x₀‖ ^ 2 / 2) / A := hdiv
      _ = Θ hatX + ‖hatX - x₀‖ ^ 2 / (2 * A) := by field_simp [hA_pos.ne']
  have hquad_y : μ / 2 * ‖y - hatX‖ ^ 2 ≤ Θ y - Θ hatX :=
    (strongConvexOn_acgTheta_succ g grad_g h hL hμ.le x₀ m).half_mul_norm_sub_sq_le_of_isMin
      (fun u _ ↦ hhatX u) y
  have hΘ_y_le : Θ y ≤ TauCeti.compositeObj g h y :=
    acgTheta_succ_le hh hL hμ.le hg_sc hg_lip hx₀ m (acgY_succ_dom hh hL hμ.le x₀ m)
  have hdiff_sq : μ * A * ‖y - hatX‖ ^ 2 ≤ ‖hatX - x₀‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : μ / 2 * ‖y - hatX‖ ^ 2 ≤ ‖hatX - x₀‖ ^ 2 / (2 * A))
      (by positivity : (0 : ℝ) ≤ 2 * A)
    calc μ * A * ‖y - hatX‖ ^ 2 = 2 * A * (μ / 2 * ‖y - hatX‖ ^ 2) := by ring
      _ ≤ 2 * A * (‖hatX - x₀‖ ^ 2 / (2 * A)) := hm
      _ = ‖hatX - x₀‖ ^ 2 := by field_simp [hA_pos.ne']
  have htri : ‖hatX - x₀‖ ≤ ‖y - hatX‖ + ‖y - x₀‖ := by
    calc ‖hatX - x₀‖ = ‖(hatX - y) + (y - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖hatX - y‖ + ‖y - x₀‖ := norm_add_le _ _
      _ = ‖y - hatX‖ + ‖y - x₀‖ := by rw [norm_sub_rev]
  have hsq_tri : ‖hatX - x₀‖ ^ 2 ≤ 2 * (‖y - hatX‖ ^ 2 + ‖y - x₀‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖y - hatX‖ - ‖y - x₀‖)]
  have hmul_tri : (μ * A - 2) * ‖hatX - x₀‖ ^ 2 ≤ 2 * (μ * A) * ‖y - x₀‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsq_tri (by positivity : (0 : ℝ) ≤ μ * A)
    nlinarith
  have hnorm_bound : ‖hatX - x₀‖ ^ 2 / (2 * A) ≤ μ / (μ * A - 2) * ‖y - x₀‖ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hmul_tri
      (by positivity : (0 : ℝ) ≤ 2 * A * (μ * A - 2))
    calc ‖hatX - x₀‖ ^ 2 / (2 * A)
        = (μ * A - 2) * ‖hatX - x₀‖ ^ 2 / ((μ * A - 2) * (2 * A)) :=
          (mul_div_mul_left _ _ hdenom_pos.ne').symm
      _ = (μ * A - 2) * ‖hatX - x₀‖ ^ 2 / (2 * A * (μ * A - 2)) := by ring
      _ ≤ 2 * (μ * A) * ‖y - x₀‖ ^ 2 / (2 * A * (μ * A - 2)) := hdiv
      _ = (2 * A) * (μ * ‖y - x₀‖ ^ 2) / ((2 * A) * (μ * A - 2)) := by ring
      _ = μ / (μ * A - 2) * ‖y - x₀‖ ^ 2 := by
          rw [mul_div_mul_left _ _ (by positivity : 2 * A ≠ 0)]; ring
  linarith

/-- Corollary of `acg_psi_sub_aggTheta_min_le` evaluated at `x_j`:
`ψ(y_j) - Θ_j(x_j) ≤ (μ / (μ * A_j - 2)) * ‖y_j - x₀‖ ^ 2`. -/
theorem acg_psi_sub_aggTheta_at_x_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ}
    {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 < μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) (hA : 3 / μ ≤ acgACum L μ j) :
    TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ j) -
        acgTheta g grad_g h L μ x₀ j (acgX g grad_g h L μ x₀ j) ≤
      μ / (μ * acgACum L μ j - 2) * ‖acgY g grad_g h L μ x₀ j - x₀‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨hatX, hmin, _⟩ := exists_isMinOn_acgTheta_succ g grad_g h hL hμ x₀ m
  linarith [acg_psi_sub_aggTheta_min_le hh hL hμ hg_sc hg_lip hx₀ hj hA hmin,
    hmin (acgX g grad_g h L μ x₀ (m + 1))]

/-- Relative-distance dual residual norm bound (`\label{lem:tech}`(b), `\eqref{ineq:sj}`):
if `3 / μ ≤ A_j` (`j ≥ 1`), then `‖s_j‖ ≤ (3 * ‖y_j - x₀‖) / (2 * A_j)`. -/
theorem acgS_norm_le {g : H → ℝ} {grad_g : H → H} {h : H → EReal} {L μ : ℝ} {x₀ : H}
    (hh : IsClosedProperConvex h) (hL : 0 < L) (hμ : 0 < μ)
    (hg_sc : StrongConvexOn univ μ g) (hg_lip : TauCeti.HasLipschitzGrad (L + μ) g grad_g)
    (hx₀ : h x₀ ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) (hA : 3 / μ ≤ acgACum L μ j) :
    ‖acgS g grad_g h L μ x₀ j‖ ≤
      3 * ‖acgY g grad_g h L μ x₀ j - x₀‖ / (2 * acgACum L μ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  set A := acgACum L μ (m + 1)
  set y := acgY g grad_g h L μ x₀ (m + 1)
  set x := acgX g grad_g h L μ x₀ (m + 1)
  set Θ := acgTheta g grad_g h L μ x₀ (m + 1)
  have hA_pos : 0 < A := acgACum_succ_pos hL hμ.le m
  have h3_le : 3 ≤ μ * A := by linarith [(div_le_iff₀ hμ).1 hA]
  have h4_le_τ : 4 ≤ acgTau L μ (m + 1) := by rw [acgTau_eq]; linarith
  have hind := acg_induction_le hh hL hμ.le hg_sc hg_lip hx₀ (m + 1) x
  have hquad := acg_agg_quad_eq hh hL hμ.le hg_sc hg_lip hx₀ (m + 1) y
  have hAΘ_le : A * Θ y ≤ A * TauCeti.compositeObj g h y :=
    mul_le_mul_of_nonneg_left
      (acgTheta_succ_le hh hL hμ.le hg_sc hg_lip hx₀ m (acgY_succ_dom hh hL hμ.le x₀ m))
      hA_pos.le
  have hτ_sq : acgTau L μ (m + 1) * ‖y - x‖ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by linarith
  have h2_norm : 2 * ‖y - x‖ ≤ ‖y - x₀‖ := by
    have hsqrt := Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg ‖y - x‖] : (2 * ‖y - x‖) ^ 2 ≤ ‖y - x₀‖ ^ 2)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hx0_sub : ‖x₀ - x‖ ≤ 3 / 2 * ‖y - x₀‖ := by
    have htri : ‖x₀ - x‖ ≤ ‖y - x‖ + ‖y - x₀‖ := by
      calc ‖x₀ - x‖ = ‖(y - x) - (y - x₀)‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖y - x₀‖ := norm_sub_le _ _
    linarith
  rw [acgS_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hA_pos.le)]
  calc A⁻¹ * ‖x₀ - x‖ ≤ A⁻¹ * (3 / 2 * ‖y - x₀‖) :=
        mul_le_mul_of_nonneg_left hx0_sub (inv_nonneg.2 hA_pos.le)
    _ = 3 * ‖y - x₀‖ / (2 * A) := by ring

end AcgEstimatingSequence

/-! ### 6. Gradient-mapping perturbation without `tx ∈ dom h` -/

section AcgGradMappingPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unregularized gradient-mapping bound from a quadratically regularized gradient mapping without
requiring `tx ∈ dom h`: using `ty = proxGradStep ∈ dom h` and the effective-domain diameter bound
`D`, `‖G^η_φ(tx)‖ ≤ (1 + γ * η) * δ + γ * D` whenever `‖G^η_{φ_γ}(tx)‖ ≤ δ`. -/
theorem norm_gradMapping_le_of_add_quad_proxGradStep_le {grad_f : H → H} {h : H → EReal}
    {η : ℝ≥0} {D γ δ : ℝ} {xBar tx : H}
    (hh : IsClosedProperConvex h) (hη : 0 < η) (hγ_nn : 0 ≤ γ)
    (hD : ∀ x y : H, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hxBar : h xBar ≠ ⊤)
    (hgrad : ‖TauCeti.gradMapping (fun z ↦ grad_f z + γ • (z - xBar)) h η tx‖ ≤ δ) :
    ‖TauCeti.gradMapping grad_f h η tx‖ ≤ (1 + γ * (η : ℝ)) * δ + γ * D := by
  let grad_ψ : H → H := fun z ↦ grad_f z + γ • (z - xBar)
  set ty := TauCeti.proxGradStep grad_ψ h η tx
  have hty_dom : h ty ≠ ⊤ :=
    TauCeti.apply_proxGradStep_ne_top grad_ψ hh.isProper hh.lowerSemicontinuous
      hh.convex_epigraph hη tx
  have hdisp : ‖tx - ty‖ = (η : ℝ) * ‖TauCeti.gradMapping grad_ψ h η tx‖ := by
    rw [norm_sub_rev]; exact TauCeti.norm_proxGradStep_sub_eq grad_ψ h hη tx
  have htx_dist : ‖tx - xBar‖ ≤ (η : ℝ) * δ + D := by
    calc ‖tx - xBar‖ = ‖(tx - ty) + (ty - xBar)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖tx - ty‖ + ‖ty - xBar‖ := norm_add_le _ _
      _ ≤ (η : ℝ) * δ + D := by
          rw [hdisp]
          exact add_le_add (mul_le_mul_of_nonneg_left hgrad η.coe_nonneg)
            (hD ty xBar hty_dom hxBar)
  have hpert := norm_gradMapping_add_quad_sub_le (grad_f := grad_f) hh hη γ xBar tx
  rw [abs_of_nonneg hγ_nn] at hpert
  have hnorm_sum : ‖TauCeti.gradMapping grad_f h η tx‖ ≤
      ‖TauCeti.gradMapping grad_ψ h η tx‖ +
        ‖TauCeti.gradMapping grad_f h η tx - TauCeti.gradMapping grad_ψ h η tx‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (TauCeti.gradMapping grad_ψ h η tx)
        (TauCeti.gradMapping grad_f h η tx - TauCeti.gradMapping grad_ψ h η tx)
  have hγ_dist : γ * ‖tx - xBar‖ ≤ γ * ((η : ℝ) * δ + D) :=
    mul_le_mul_of_nonneg_left htx_dist hγ_nn
  linarith

/-- Specialized unregularized gradient-mapping transfer without `tx ∈ dom h`: when `0 < D`,
`0 < η`, `0 ≤ γ`, `η * γ ≤ 1`, `γ ≤ ε / (4 * D ^ 2)`, and `‖G^η_{φ_γ}(tx)‖ ≤ ε / (8 * D)`, we
obtain `‖G^η_φ(tx)‖ ≤ ε / (2 * D)`. -/
theorem norm_gradMapping_le_div_two_mul_of_add_quad_le {grad_f : H → H} {h : H → EReal}
    {η : ℝ≥0} {D γ ε : ℝ} {xBar tx : H}
    (hh : IsClosedProperConvex h) (hη : 0 < η) (hD_pos : 0 < D) (hγ_nn : 0 ≤ γ)
    (hηγ : (η : ℝ) * γ ≤ 1) (hγ_le : γ ≤ ε / (4 * D ^ 2))
    (hD : ∀ x y : H, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (hxBar : h xBar ≠ ⊤)
    (hgrad : ‖TauCeti.gradMapping (fun z ↦ grad_f z + γ • (z - xBar)) h η tx‖ ≤ ε / (8 * D)) :
    ‖TauCeti.gradMapping grad_f h η tx‖ ≤ ε / (2 * D) := by
  have hbase := norm_gradMapping_le_of_add_quad_proxGradStep_le hh hη hγ_nn hD hxBar hgrad
  have hδ_nn : 0 ≤ ε / (8 * D) := le_trans (norm_nonneg _) hgrad
  have hγD : γ * D ≤ ε / (4 * D) := by
    calc γ * D ≤ ε / (4 * D ^ 2) * D := mul_le_mul_of_nonneg_right hγ_le hD_pos.le
      _ = ε / (4 * D) := by field_simp [hD_pos.ne']
  have hmul : (1 + γ * (η : ℝ)) * (ε / (8 * D)) ≤ 2 * (ε / (8 * D)) :=
    mul_le_mul_of_nonneg_right (by linarith) hδ_nn
  have harith : 2 * (ε / (8 * D)) + ε / (4 * D) = ε / (2 * D) := by ring
  linarith

end AcgGradMappingPerturbation

/-! ### 7. Non-vacuity witness -/

section AcgNonVacuity

/-- Concrete non-vacuity witness on `H = ℝ`: for `g(x) = x ^ 2 - x`, `grad_g(x) = 2 * x - 1`,
`h(x) = |x|` (nonsmooth at `0`), `L = 1`, `μ = 1`, initial point `x₀ = 2`, minimizer `xStar = 0`,
and iteration `j = 5`, all ACG standing hypotheses, the FLOrA trajectory property, convergence
rates, and relative-distance technical bounds hold jointly. -/
theorem exists_nontrivial_acg_witness :
    ∃ (g grad_g : ℝ → ℝ) (h : ℝ → EReal) (L μ x₀ xStar : ℝ) (j : ℕ),
      0 < L ∧ 0 < μ ∧ x₀ ≠ xStar ∧ 1 ≤ j ∧ 3 / μ ≤ acgACum L μ j ∧
      IsClosedProperConvex h ∧ StrongConvexOn univ μ g ∧
      TauCeti.HasLipschitzGrad (L + μ) g grad_g ∧ h x₀ ≠ ⊤ ∧
      (∀ w : ℝ, TauCeti.erealCompositeObj g h xStar ≤ TauCeti.erealCompositeObj g h w) ∧
      IsFloraTrajectory (TauCeti.erealCompositeObj g h) μ (1 / 2) (2 * L)⁻¹ 0 0
        (acgX g grad_g h L μ x₀) (acgY g grad_g h L μ x₀)
        (acgTildeX g grad_g h L μ x₀) (acgTildeY g grad_g h L μ x₀)
        (acgTildeY g grad_g h L μ x₀) (acgGamma g grad_g h L μ x₀) (fun _ ↦ ⊤) ∧
      TauCeti.compositeObj g h (acgY g grad_g h L μ x₀ j) - TauCeti.compositeObj g h xStar ≤
        ‖xStar - x₀‖ ^ 2 / (2 * acgACum L μ j) ∧
      ‖TauCeti.gradMapping grad_g h (Real.toNNReal (2 * L + μ)⁻¹)
          (acgTildeX g grad_g h L μ x₀ (j - 1))‖ ≤
        (2 * L + μ) * ‖xStar - x₀‖ / Real.sqrt (L * acgACum L μ j) ∧
      (∃! hatX : ℝ,
        ∀ u : ℝ, acgTheta g grad_g h L μ x₀ j hatX ≤ acgTheta g grad_g h L μ x₀ j u) ∧
      acgS g grad_g h L μ x₀ j ∈
        TauCeti.subdifferential (innerₗ ℝ) (fun u ↦ (acgTheta g grad_g h L μ x₀ j u : EReal))
          (acgX g grad_g h L μ x₀ j) ∧
      ‖acgS g grad_g h L μ x₀ j‖ ≤
        3 * ‖acgY g grad_g h L μ x₀ j - x₀‖ / (2 * acgACum L μ j) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 - x
  let grad_g : ℝ → ℝ := fun x ↦ 2 * x - 1
  let h : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  have hh : IsClosedProperConvex h := by
    have heq : h = fun x : ℝ ↦ ((‖x‖ : ℝ) : EReal) := by
      ext x; simp [h, Real.norm_eq_abs]
    rw [heq]
    exact isClosedProperConvex_coe (convexOn_norm convex_univ) continuous_norm
  have hg_eq : g = fun x : ℝ ↦ 0 + ⟪(-1 : ℝ), x - 0⟫ + (2 : ℝ) / 2 * ‖x - 0‖ ^ 2 := by
    ext x; simp [g, Real.norm_eq_abs, sq_abs]; ring
  have hg_sc : StrongConvexOn univ (1 : ℝ) g := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : ℝ ↦ g x - 1 / 2 * ‖x‖ ^ 2) =
        fun x : ℝ ↦ 0 + ⟪(-1 : ℝ), x - 0⟫ + (1 : ℝ) / 2 * ‖x - 0‖ ^ 2 := by
      ext x; simp [g, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact (strongConvexOn_linearized_quad 0 1 (-1 : ℝ) 0).convexOn (fun r ↦ by positivity)
  have hg_lip : TauCeti.HasLipschitzGrad ((1 : ℝ) + 1) g grad_g := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd := hasFDerivAt_linearized_quad 0 2 (-1 : ℝ) (0 : ℝ) x
      rw [← hg_eq] at hd
      refine hd.congr_fderiv ?_
      congr 1; simp [grad_g]; ring
    · simp only [grad_g, Real.norm_eq_abs]
      have hsub : (2 * x - 1) - (2 * y - 1) = 2 * (x - y) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hxStar : ∀ w : ℝ, TauCeti.erealCompositeObj g h 0 ≤ TauCeti.erealCompositeObj g h w := by
    intro w
    change (((0 : ℝ) ^ 2 - 0 : ℝ) : EReal) + ((|(0 : ℝ)| : ℝ) : EReal) ≤
      ((w ^ 2 - w : ℝ) : EReal) + ((|w| : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rcases le_or_gt 0 w with hw | hw
    · rw [abs_of_nonneg hw, abs_zero]; nlinarith
    · rw [abs_of_neg hw, abs_zero]; nlinarith
  have hA5 : 3 / (1 : ℝ) ≤ acgACum 1 1 5 := by
    have hge := acgACum_ge_max (L := 1) (μ := 1) one_pos zero_le_one 4
    have hq : (2 * (1 : ℝ))⁻¹ * ((((4 : ℕ) : ℝ) + 1) ^ 2 / 4) ≤ acgACum 1 1 5 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hge
    norm_num at hq ⊢; linarith
  have hx₀ : h 2 ≠ ⊤ := EReal.coe_ne_top _
  refine ⟨g, grad_g, h, 1, 1, 2, 0, 5, one_pos, one_pos, by norm_num, by omega, hA5,
    hh, hg_sc, hg_lip, hx₀, hxStar,
    isFloraTrajectory_acg hh one_pos zero_le_one hg_sc hg_lip hx₀,
    acg_primal_gap_le hh one_pos zero_le_one hg_sc hg_lip hx₀ hxStar (by omega),
    acg_gradMapping_norm_le hh one_pos zero_le_one hg_sc hg_lip hx₀ hxStar (by omega),
    exists_isMinOn_acgTheta_succ g grad_g h one_pos one_pos 2 4,
    acgS_mem_subdifferential hh one_pos zero_le_one hg_sc hg_lip hx₀ (by omega),
    acgS_norm_le hh one_pos one_pos hg_sc hg_lip hx₀ (by omega) hA5⟩

end AcgNonVacuity

end Papers.arxiv_2602_17878

end
