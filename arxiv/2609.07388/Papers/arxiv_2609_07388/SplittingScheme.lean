module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2609_07388.Defs

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# L-Stabilized Iterative Splitting Scheme and Linear Convergence

Discretization-agnostic complex Hilbert-space theory of the two-by-two block system and its
`L`-stabilized alternating iterative splitting scheme for `arXiv:2609.07388`, proved under standard
Lean axioms: complex Lax--Milgram invertibility, stabilization and difference identities, monolithic
well-posedness, canonical iterates, and linear convergence under dissipative and general coupling.

## Source correspondence

- **Appendix B** (`sec: useful identities`): Lemma 1 (`re_sesqInner_stabilization`), Lemma 2
  (`IsCoerciveOperator.norm_ge`, `norm_sub_le_of_step2_error`,
  `norm_curr_sub_next_le_of_step2_error`), Lemma 3 (`norm_sesqInner_le_mul`, `weighted_young_ineq`).
- **Section 4** (`sec: 4`): monolithic system (`IsBlockSolution`, `blockOperator`,
  `existsUnique_isBlockSolution`, `existsUnique_isBlockSolution_general`), Algorithm 1
  (`IsSplittingStep`, `splittingStep`, `splittingIterSeq`, `isSplittingStep_splittingIterSeq`,
  `eq_splittingIterSeq_of_isSplittingStep`), and Theorem 1 (`splittingLMin`, `effectiveAlpha11_pos`,
  `splittingContractionFactor`, `splitting_error_eq_one`, `splitting_error_eq_two`,
  `splitting_error_energy_eq`, `splitting_coupling_re_split`, `splitting_error_energy_ineq`,
  `splitting_step5_ineq`, `splitting_linear_convergence`, `tendsto_splittingIterSeq`,
  `splitting_step5_ineq_general`, `splitting_linear_convergence_general`,
  `tendsto_splittingIterSeq_general`).
-/

public section
noncomputable section
namespace Papers.arxiv_2609_07388

open Filter Metric Topology
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Coercive Operators, Lax--Milgram Invertibility & Useful Identities -/

section CoerciveAndIdentities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coercivity of a bounded `ℂ`-linear operator `A : H →L[ℂ] H` with constant `α > 0`. -/
def IsCoerciveOperator (A : H →L[ℂ] H) (α : ℝ) : Prop :=
  0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ (sesqInner (A x) x).re
theorem isCoerciveOperator_def (A : H →L[ℂ] H) (α : ℝ) :
    IsCoerciveOperator A α = (0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ (sesqInner (A x) x).re) := by rfl

section CoerciveAPI
variable {A : H →L[ℂ] H} {α : ℝ}
@[simp] theorem isCoerciveOperator_iff :
    IsCoerciveOperator A α ↔ 0 < α ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ (sesqInner (A x) x).re := by rfl
/-- Positivity of the coercivity constant `α > 0`. -/
theorem IsCoerciveOperator.pos (hA : IsCoerciveOperator A α) : 0 < α :=
  (isCoerciveOperator_iff.mp hA).1
/-- Quadratic lower bound `α ‖x‖² ≤ Re ⟨A x, x⟩` of a coercive operator. -/
theorem IsCoerciveOperator.re_ge (hA : IsCoerciveOperator A α) (x : H) :
    α * ‖x‖ ^ 2 ≤ (sesqInner (A x) x).re := (isCoerciveOperator_iff.mp hA).2 x
/-- Norm lower bound `α ‖x‖ ≤ ‖A x‖` deduced from coercivity and Cauchy--Schwarz. -/
theorem IsCoerciveOperator.norm_ge (hA : IsCoerciveOperator A α) (x : H) : α * ‖x‖ ≤ ‖A x‖ := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hx)
  calc (α * ‖x‖) * ‖x‖ = α * ‖x‖ ^ 2 := by ring
    _ ≤ ‖A x‖ * ‖x‖ := (hA.re_ge x).trans ((le_abs_self _).trans (abs_re_sesqInner_le (A x) x))
/-- Every coercive bounded `ℂ`-linear operator is injective. -/
theorem IsCoerciveOperator.injective (hA : IsCoerciveOperator A α) : Function.Injective A :=
  fun x y hxy ↦ sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
    (nonpos_of_mul_nonpos_right (by simpa [map_sub, hxy] using hA.norm_ge (x - y)) hA.pos)
    (norm_nonneg _)
/-- Trivial kernel of a coercive bounded `ℂ`-linear operator. -/
theorem IsCoerciveOperator.ker_eq_bot (hA : IsCoerciveOperator A α) :
    LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hA.injective
/-- Closedness of the range of a coercive operator on a complete complex Hilbert space. -/
theorem IsCoerciveOperator.isClosed_range [CompleteSpace H] (hA : IsCoerciveOperator A α) :
    IsClosed (LinearMap.range A.toLinearMap : Set H) :=
  (ContinuousLinearMap.antilipschitz_of_bound (K := α⁻¹.toNNReal) A fun x ↦ by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hA.pos.le), ← inv_mul_le_iff₀ (inv_pos.mpr hA.pos),
      inv_inv]
    exact hA.norm_ge x).isClosed_range A.uniformContinuous
/-- Surjectivity (`range A = ⊤`) of a coercive operator on a complete complex Hilbert space. -/
theorem IsCoerciveOperator.range_eq_top [CompleteSpace H] (hA : IsCoerciveOperator A α) :
    LinearMap.range A.toLinearMap = ⊤ := by
  have : CompleteSpace ↥(LinearMap.range A.toLinearMap) := hA.isClosed_range.completeSpace_coe
  rw [← (LinearMap.range A.toLinearMap).orthogonal_orthogonal, Submodule.eq_top_iff']; intro v w hw
  have hre : (sesqInner (A w) w).re = 0 := by
    rw [re_sesqInner_eq_re_inner, hw (A w) ⟨w, rfl⟩, Complex.zero_re]
  simp [norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (hre ▸ hA.re_ge w) hA.pos) (sq_nonneg _)))]
/-- Bijectivity of a coercive bounded `ℂ`-linear operator on a complete complex Hilbert space. -/
theorem IsCoerciveOperator.bijective [CompleteSpace H] (hA : IsCoerciveOperator A α) :
    Function.Bijective A := ⟨hA.injective, LinearMap.range_eq_top.mp hA.range_eq_top⟩
/-- Complex Lax--Milgram equivalence `H ≃L[ℂ] H` induced by a coercive operator. -/
def IsCoerciveOperator.continuousLinearEquiv [CompleteSpace H] (hA : IsCoerciveOperator A α) :
    H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective A hA.ker_eq_bot hA.range_eq_top
@[simp] theorem IsCoerciveOperator.continuousLinearEquiv_apply [CompleteSpace H]
    (hA : IsCoerciveOperator A α) (x : H) : hA.continuousLinearEquiv x = A x := by rfl
@[simp] theorem IsCoerciveOperator.apply_continuousLinearEquiv_symm [CompleteSpace H]
    (hA : IsCoerciveOperator A α) (y : H) : A (hA.continuousLinearEquiv.symm y) = y :=
  hA.continuousLinearEquiv.apply_symm_apply y
@[simp] theorem IsCoerciveOperator.continuousLinearEquiv_symm_apply [CompleteSpace H]
    (hA : IsCoerciveOperator A α) (x : H) : hA.continuousLinearEquiv.symm (A x) = x :=
  hA.continuousLinearEquiv.symm_apply_apply x
/-- Existence and uniqueness of solutions to `A x = y` for a coercive operator. -/
theorem IsCoerciveOperator.existsUnique_eq [CompleteSpace H] (hA : IsCoerciveOperator A α)
    (y : H) : ∃! x : H, A x = y :=
  ⟨hA.continuousLinearEquiv.symm y, hA.apply_continuousLinearEquiv_symm y, fun _ hx ↦ by
    rw [← hx, hA.continuousLinearEquiv_symm_apply]⟩
/-- Adding `L • id` (`0 ≤ L`) shifts the coercivity constant of `A` to `α + L`. -/
theorem isCoerciveOperator_add_smul_id {L : ℝ} (hA : IsCoerciveOperator A α) (hL : 0 ≤ L) :
    IsCoerciveOperator (A + (L : ℂ) • ContinuousLinearMap.id ℂ H) (α + L) := by
  rw [isCoerciveOperator_iff]; refine ⟨by linarith [hA.pos], fun x ↦ ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sesqInner_add_left,
    sesqInner_smul_left, sesqInner_self, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.add_re, Complex.ofReal_re]
  linarith [hA.re_ge x]
end CoerciveAPI

/-- Stabilization binomial identity: `Re ⟨L (x - y), x⟩ = (L / 2) (‖x‖² + ‖x - y‖² - ‖y‖²)`. -/
theorem re_sesqInner_stabilization (L : ℝ) (x y : H) :
    (sesqInner ((L : ℂ) • (x - y)) x).re = (L / 2) * (‖x‖ ^ 2 + ‖x - y‖ ^ 2 - ‖y‖ ^ 2) := by
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (sesqInner y x).re + ‖y‖ ^ 2 := by
    rw [← re_sesqInner_self (x - y)]; simp only [sesqInner_sub_left, sesqInner_sub_right,
      Complex.sub_re, re_sesqInner_self, re_sesqInner_comm x y]; ring
  rw [sesqInner_smul_left, sesqInner_sub_left, (by simp : ((L : ℂ) * (sesqInner x x -
    sesqInner y x)).re = L * ((sesqInner x x).re - (sesqInner y x).re)), re_sesqInner_self, hsub]
  ring
/-- Cauchy--Schwarz inequality for the sesquilinear inner product: `‖⟨x, y⟩‖ ≤ ‖x‖ ‖y‖`. -/
theorem norm_sesqInner_le_mul (x y : H) : ‖sesqInner x y‖ ≤ ‖x‖ * ‖y‖ := norm_sesqInner_le x y
end CoerciveAndIdentities

/-- Weighted Young inequality: `a b ≤ (τ / 2) a² + (1 / (2 τ)) b²` for real `a, b` and `τ > 0`. -/
theorem weighted_young_ineq (a b : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    a * b ≤ (τ / 2) * a ^ 2 + (1 / (2 * τ)) * b ^ 2 := by
  have hmul : 0 ≤ (((τ / 2) * a ^ 2 + (1 / (2 * τ)) * b ^ 2) - a * b) * (2 * τ) := by
    rw [show (((τ / 2) * a ^ 2 + (1 / (2 * τ)) * b ^ 2) - a * b) * (2 * τ) = (τ * a - b) ^ 2 by
      field_simp [hτ.ne']; ring]; exact sq_nonneg _
  linarith [nonneg_of_mul_nonneg_left hmul (by positivity)]
/-- Positivity of the effective coercivity margin `α₁₁ - η_c² / (4 α₂₂)` when `η_c² < 4 α₁₁ α₂₂`. -/
theorem effectiveAlpha11_pos {α₁₁ α₂₂ η_c : ℝ} (hα₂₂ : 0 < α₂₂) (hη : η_c ^ 2 < 4 * α₁₁ * α₂₂) :
    0 < α₁₁ - η_c ^ 2 / (4 * α₂₂) := by rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith

section DifferenceEstimate
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
  {A₂₁ : V₁ →L[ℂ] V₂} {A₂₂ : V₂ →L[ℂ] V₂} {α₂₂ : ℝ} {e₁_curr e₁_next : V₁} {e₂_curr e₂_next : V₂}
/-- Difference estimate `‖e₂_next - e₂_curr‖ ≤ (‖A₂₁‖ / α₂₂) ‖e₁_next - e₁_curr‖`. -/
theorem norm_sub_le_of_step2_error (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hcurr : A₂₂ e₂_curr + A₂₁ e₁_curr = 0) (hnext : A₂₂ e₂_next + A₂₁ e₁_next = 0) :
    ‖e₂_next - e₂_curr‖ ≤ (‖A₂₁‖ / α₂₂) * ‖e₁_next - e₁_curr‖ := by
  have hdiff : A₂₂ (e₂_next - e₂_curr) = -A₂₁ (e₁_next - e₁_curr) := eq_neg_of_add_eq_zero_left <|
    by simpa only [map_sub, sub_add_sub_comm] using sub_eq_zero.mpr (hnext.trans hcurr.symm)
  have hbound := (hA₂₂.norm_ge _).trans
    ((by rw [hdiff, norm_neg] : _ = ‖A₂₁ (e₁_next - e₁_curr)‖).trans_le (A₂₁.le_opNorm _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hA₂₂.pos]; linarith
/-- Symmetric difference estimate `‖e₂_curr - e₂_next‖ ≤ (‖A₂₁‖ / α₂₂) ‖e₁_next - e₁_curr‖`. -/
theorem norm_curr_sub_next_le_of_step2_error (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hcurr : A₂₂ e₂_curr + A₂₁ e₁_curr = 0) (hnext : A₂₂ e₂_next + A₂₁ e₁_next = 0) :
    ‖e₂_curr - e₂_next‖ ≤ (‖A₂₁‖ / α₂₂) * ‖e₁_next - e₁_curr‖ := by
  rw [norm_sub_rev]; exact norm_sub_le_of_step2_error hA₂₂ hcurr hnext
/-- Error bound `‖e₂‖ ≤ (‖A₂₁‖ / α₂₂) ‖e₁‖` for any pair satisfying `A₂₂ e₂ + A₂₁ e₁ = 0`. -/
theorem norm_error_two_le_of_step2 (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) {e₁ : V₁} {e₂ : V₂}
    (he : A₂₂ e₂ + A₂₁ e₁ = 0) : ‖e₂‖ ≤ (‖A₂₁‖ / α₂₂) * ‖e₁‖ := by
  simpa using norm_sub_le_of_step2_error hA₂₂ (e₁_curr := 0) (e₂_curr := 0) (by simp) he
end DifferenceEstimate

/-! ### 2. Monolithic Block System & `L`-Stabilized Iterative Splitting Scheme -/

section SplittingDefs
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
  (A₁₁ : V₁ →L[ℂ] V₁) (A₁₂ : V₂ →L[ℂ] V₁) (A₂₁ : V₁ →L[ℂ] V₂) (A₂₂ : V₂ →L[ℂ] V₂)
/-- Solution predicate for the monolithic block system `A₁₁ v + A₁₂ p = F ∧ A₂₂ p + A₂₁ v = S`. -/
def IsBlockSolution (F : V₁) (S : V₂) (v : V₁) (p : V₂) : Prop :=
  A₁₁ v + A₁₂ p = F ∧ A₂₂ p + A₂₁ v = S
theorem isBlockSolution_def (F : V₁) (S : V₂) (v : V₁) (p : V₂) :
    IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v p = (A₁₁ v + A₁₂ p = F ∧ A₂₂ p + A₂₁ v = S) := by rfl
/-- Bounded `ℂ`-linear monolithic block operator on `WithLp 2 (V₁ × V₂)`. -/
def blockOperator : WithLp 2 (V₁ × V₂) →L[ℂ] WithLp 2 (V₁ × V₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V₁ V₂).symm.toContinuousLinearMap ∘L
    ((A₁₁ ∘L WithLp.fstL 2 ℂ V₁ V₂ + A₁₂ ∘L WithLp.sndL 2 ℂ V₁ V₂).prod
      (A₂₂ ∘L WithLp.sndL 2 ℂ V₁ V₂ + A₂₁ ∘L WithLp.fstL 2 ℂ V₁ V₂))
@[simp] theorem blockOperator_toLp (v : V₁) (p : V₂) :
    blockOperator A₁₁ A₁₂ A₂₁ A₂₂ (WithLp.toLp 2 (v, p)) =
      WithLp.toLp 2 (A₁₁ v + A₁₂ p, A₂₂ p + A₂₁ v) := by rfl
/-- Single-step relation of the `L`-stabilized alternating iterative splitting scheme. -/
def IsSplittingStep (L : ℝ) (F : V₁) (S : V₂) (v_curr : V₁) (p_curr : V₂)
    (v_next : V₁) (p_next : V₂) : Prop :=
  A₁₁ v_next + A₁₂ p_curr + (L : ℂ) • (v_next - v_curr) = F ∧ A₂₂ p_next + A₂₁ v_next = S
theorem isSplittingStep_def (L : ℝ) (F : V₁) (S : V₂) (v_curr : V₁) (p_curr : V₂)
    (v_next : V₁) (p_next : V₂) :
    IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next =
      (A₁₁ v_next + A₁₂ p_curr + (L : ℂ) • (v_next - v_curr) = F ∧
        A₂₂ p_next + A₂₁ v_next = S) := by rfl
/-- Minimum stabilization threshold `L_min = 2 (‖A₁₂‖² ‖A₂₁‖²) / (α₁₁ α₂₂²)`. -/
def splittingLMin (α₁₁ α₂₂ : ℝ) : ℝ := 2 * (‖A₁₂‖ ^ 2 * ‖A₂₁‖ ^ 2) / (α₁₁ * α₂₂ ^ 2)
theorem splittingLMin_def (α₁₁ α₂₂ : ℝ) :
    splittingLMin A₁₂ A₂₁ α₁₁ α₂₂ = 2 * (‖A₁₂‖ ^ 2 * ‖A₂₁‖ ^ 2) / (α₁₁ * α₂₂ ^ 2) := by rfl
/-- Nonnegativity of `splittingLMin` when `0 ≤ α₁₁`. -/
theorem splittingLMin_nonneg {α₁₁ α₂₂ : ℝ} (hα₁₁ : 0 ≤ α₁₁) : 0 ≤ splittingLMin A₁₂ A₂₁ α₁₁ α₂₂ :=
  by rw [splittingLMin_def]; positivity
/-- Exact decomposition of the real part of the coupling term. -/
theorem splitting_coupling_re_split (e₁_next : V₁) (e₂_curr e₂_next : V₂) :
    (sesqInner (A₁₂ e₂_curr) e₁_next + sesqInner (A₂₁ e₁_next) e₂_next).re =
      (sesqInner (A₁₂ (e₂_curr - e₂_next)) e₁_next).re +
        (sesqInner (A₁₂ e₂_next) e₁_next + sesqInner (A₂₁ e₁_next) e₂_next).re := by
  rw [show A₁₂ e₂_curr = A₁₂ (e₂_curr - e₂_next) + A₁₂ e₂_next by rw [← map_add, sub_add_cancel],
    sesqInner_add_left, add_assoc, Complex.add_re]
end SplittingDefs

section Iterates
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₁] [CompleteSpace V₂]
  {A₁₁ : V₁ →L[ℂ] V₁} (A₁₂ : V₂ →L[ℂ] V₁) (A₂₁ : V₁ →L[ℂ] V₂) {A₂₂ : V₂ →L[ℂ] V₂}
  {α₁₁ α₂₂ L : ℝ} (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁) (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
  (hL : 0 ≤ L) (F : V₁) (S : V₂)
/-- Canonical single-step operator via the Lax--Milgram inverses of `A₁₁ + L • id` and `A₂₂`. -/
def splittingStep (vp : V₁ × V₂) : V₁ × V₂ :=
  let v_next := (isCoerciveOperator_add_smul_id hA₁₁ hL).continuousLinearEquiv.symm
    (F - A₁₂ vp.2 + (L : ℂ) • vp.1)
  (v_next, hA₂₂.continuousLinearEquiv.symm (S - A₂₁ v_next))
theorem splittingStep_def (vp : V₁ × V₂) :
    splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp =
      (let v_next := (isCoerciveOperator_add_smul_id hA₁₁ hL).continuousLinearEquiv.symm
        (F - A₁₂ vp.2 + (L : ℂ) • vp.1)
      (v_next, hA₂₂.continuousLinearEquiv.symm (S - A₂₁ v_next))) := by rfl
/-- `splittingStep` satisfies `IsSplittingStep`. -/
theorem isSplittingStep_splittingStep (vp : V₁ × V₂) :
    IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S vp.1 vp.2 (splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp).1
      (splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp).2 := by
  rw [isSplittingStep_def]; dsimp only [splittingStep]
  have hv := (isCoerciveOperator_add_smul_id hA₁₁ hL).apply_continuousLinearEquiv_symm
    (F - A₁₂ vp.2 + (L : ℂ) • vp.1)
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply] at hv
  refine ⟨?_, by rw [hA₂₂.apply_continuousLinearEquiv_symm, sub_add_cancel]⟩
  rw [smul_sub, show A₁₁ _ + A₁₂ vp.2 + ((L : ℂ) • _ - (L : ℂ) • vp.1) =
    (A₁₁ _ + (L : ℂ) • _) + A₁₂ vp.2 - (L : ℂ) • vp.1 by abel, hv]; abel
/-- Canonical sequence `ℕ → V₁ × V₂` generated by the `L`-stabilized splitting scheme from `vp₀`. -/
def splittingIterSeq (vp₀ : V₁ × V₂) : ℕ → V₁ × V₂
  | 0 => vp₀
  | k + 1 => splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S (splittingIterSeq vp₀ k)
@[simp] theorem splittingIterSeq_zero (vp₀ : V₁ × V₂) :
    splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ 0 = vp₀ := by rfl
@[simp] theorem splittingIterSeq_succ (vp₀ : V₁ × V₂) (k : ℕ) :
    splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ (k + 1) =
      splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S (splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ k) := by
  rfl
/-- Every consecutive pair of `splittingIterSeq` satisfies `IsSplittingStep`. -/
theorem isSplittingStep_splittingIterSeq (vp₀ : V₁ × V₂) (k : ℕ) :
    IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S (splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ k).1
      (splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ k).2
      (splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ (k + 1)).1
      (splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ (k + 1)).2 := by
  rw [splittingIterSeq_succ]; exact isSplittingStep_splittingStep A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S _
/-- From iterate `k + 1` onward, `splittingIterSeq` satisfies `A₂₂ p_{k+1} + A₂₁ v_{k+1} = S`. -/
theorem step2_splittingIterSeq_succ (vp₀ : V₁ × V₂) (k : ℕ) :
    A₂₂ (splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ (k + 1)).2 +
      A₂₁ (splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ (k + 1)).1 = S := by
  have h := isSplittingStep_splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ k
  rw [isSplittingStep_def] at h; exact h.2
end Iterates

/-- Linear contraction factor `ρ = √(L / (L + α₁₁))` of the `L`-stabilized splitting scheme. -/
def splittingContractionFactor (L α₁₁ : ℝ) : ℝ := Real.sqrt (L / (L + α₁₁))
theorem splittingContractionFactor_def (L α₁₁ : ℝ) :
    splittingContractionFactor L α₁₁ = Real.sqrt (L / (L + α₁₁)) := by rfl
/-- Nonnegativity of `splittingContractionFactor`. -/
theorem splittingContractionFactor_nonneg (L α₁₁ : ℝ) : 0 ≤ splittingContractionFactor L α₁₁ :=
  Real.sqrt_nonneg _
/-- Square identity for `splittingContractionFactor` when `0 ≤ L` and `0 < α₁₁`. -/
theorem splittingContractionFactor_sq {L α₁₁ : ℝ} (hL : 0 ≤ L) (hα₁₁ : 0 < α₁₁) :
    splittingContractionFactor L α₁₁ ^ 2 = L / (L + α₁₁) := by
  rw [splittingContractionFactor_def, Real.sq_sqrt (by positivity)]
/-- Strict contraction `splittingContractionFactor L α₁₁ < 1` for `0 ≤ L` and `0 < α₁₁`. -/
theorem splittingContractionFactor_lt_one {L α₁₁ : ℝ} (hL : 0 ≤ L) (hα₁₁ : 0 < α₁₁) :
    splittingContractionFactor L α₁₁ < 1 := by
  rw [splittingContractionFactor_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))

/-! ### 3. Monolithic Well-Posedness, Error Equations & Linear Convergence -/

section Convergence
variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
  {A₁₁ : V₁ →L[ℂ] V₁} {A₁₂ : V₂ →L[ℂ] V₁} {A₂₁ : V₁ →L[ℂ] V₂} {A₂₂ : V₂ →L[ℂ] V₂}
  {α₁₁ α₂₂ η_c L : ℝ} {F v_curr v_next v_star : V₁} {S p_curr p_next p_star : V₂}

@[simp] theorem isBlockSolution_iff {v : V₁} {p : V₂} :
    IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v p ↔ A₁₁ v + A₁₂ p = F ∧ A₂₂ p + A₂₁ v = S := by rfl
@[simp] theorem isSplittingStep_iff :
    IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next ↔
      A₁₁ v_next + A₁₂ p_curr + (L : ℂ) • (v_next - v_curr) = F ∧
        A₂₂ p_next + A₂₁ v_next = S := by rfl
/-- Fixed points of the `L`-stabilized splitting step coincide with monolithic block solutions. -/
theorem isSplittingStep_self_iff_isBlockSolution {v : V₁} {p : V₂} :
    IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v p v p ↔ IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v p := by
  simp
/-- Equivalence between `IsBlockSolution` and the operator equation for `blockOperator`. -/
theorem isBlockSolution_iff_blockOperator {v : V₁} {p : V₂} :
    IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v p ↔
      blockOperator A₁₁ A₁₂ A₂₁ A₂₂ (WithLp.toLp 2 (v, p)) = WithLp.toLp 2 (F, S) := by
  rw [isBlockSolution_iff]; refine ⟨fun ⟨h1, h2⟩ ↦ by rw [blockOperator_toLp, h1, h2], fun h ↦ ?_⟩
  have h' := congrArg WithLp.ofLp h; rw [blockOperator_toLp] at h'; exact Prod.mk.inj h'
private theorem re_sesqInner_blockOperator (u : WithLp 2 (V₁ × V₂)) :
    (sesqInner (blockOperator A₁₁ A₁₂ A₂₁ A₂₂ u) u).re = (sesqInner (A₁₁ u.fst) u.fst).re +
      (sesqInner (A₂₂ u.snd) u.snd).re +
      (sesqInner (A₁₂ u.snd) u.fst + sesqInner (A₂₁ u.fst) u.snd).re := by
  rcases u with ⟨v, q⟩; simp only [blockOperator_toLp, sesqInner_def, WithLp.prod_inner_apply,
    inner_add_right, Complex.add_re]; dsimp only [WithLp.fst, WithLp.snd]; ring
/-- Coercivity of `blockOperator` with constant `min α₁₁ α₂₂` under nonnegative coupling. -/
theorem isCoerciveOperator_blockOperator (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂), 0 ≤ (sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re) :
    IsCoerciveOperator (blockOperator A₁₁ A₁₂ A₂₁ A₂₂) (min α₁₁ α₂₂) := by
  rw [isCoerciveOperator_iff]; refine ⟨lt_min hA₁₁.pos hA₂₂.pos, fun u ↦ ?_⟩
  rw [re_sesqInner_blockOperator, WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [hA₁₁.re_ge u.fst, hA₂₂.re_ge u.snd, hCoup u.fst u.snd, min_le_left α₁₁ α₂₂,
    min_le_right α₁₁ α₂₂, sq_nonneg ‖u.fst‖, sq_nonneg ‖u.snd‖]
/-- Coercivity of `blockOperator` under coupling bound `η_c ‖v‖ ‖q‖` with `η_c² < 4 α₁₁ α₂₂`. -/
theorem isCoerciveOperator_blockOperator_general (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hη : η_c ^ 2 < 4 * α₁₁ * α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂),
      |(sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re| ≤ η_c * ‖v‖ * ‖q‖) :
    IsCoerciveOperator (blockOperator A₁₁ A₁₂ A₂₁ A₂₂)
      ((4 * α₁₁ * α₂₂ - η_c ^ 2) / (4 * (α₁₁ + α₂₂))) := by
  let ε := (4 * α₁₁ * α₂₂ - η_c ^ 2) / (4 * (α₁₁ + α₂₂))
  have hpos1 := hA₁₁.pos; have hpos2 := hA₂₂.pos
  have hε_eq : 4 * (α₁₁ + α₂₂) * ε = 4 * α₁₁ * α₂₂ - η_c ^ 2 := mul_div_cancel₀ _ (by positivity)
  have hα₁₁_sub : 0 < α₁₁ - ε :=
    pos_of_mul_pos_right (a := 4 * (α₁₁ + α₂₂)) (by nlinarith [sq_nonneg η_c]) (by positivity)
  rw [isCoerciveOperator_iff]; refine ⟨div_pos (by linarith) (by positivity), fun u ↦ ?_⟩
  rw [re_sesqInner_blockOperator, WithLp.prod_norm_sq_eq_of_L2]
  have hquad_mul : 0 ≤ 4 * (α₁₁ - ε) *
      ((α₁₁ - ε) * ‖u.fst‖ ^ 2 + (α₂₂ - ε) * ‖u.snd‖ ^ 2 - η_c * ‖u.fst‖ * ‖u.snd‖) := by
    rw [show 4 * (α₁₁ - ε) * ((α₁₁ - ε) * ‖u.fst‖ ^ 2 + (α₂₂ - ε) * ‖u.snd‖ ^ 2 -
      η_c * ‖u.fst‖ * ‖u.snd‖) = (2 * (α₁₁ - ε) * ‖u.fst‖ - η_c * ‖u.snd‖) ^ 2 +
        4 * ε ^ 2 * ‖u.snd‖ ^ 2 by nlinarith [hε_eq]]; positivity
  have hquad := nonneg_of_mul_nonneg_right hquad_mul (by positivity)
  dsimp only [ε] at hquad ⊢
  linarith [hA₁₁.re_ge u.fst, hA₂₂.re_ge u.snd, neg_le_of_abs_le (hCoup u.fst u.snd)]
/-- Uniqueness of the next iterate `(v_next, p_next)` of `IsSplittingStep`. -/
theorem IsSplittingStep.unique {v₁ v₂ : V₁} {p₁ p₂ : V₂}
    (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁) (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hL : 0 ≤ L)
    (h1 : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v₁ p₁)
    (h2 : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v₂ p₂) : v₁ = v₂ ∧ p₁ = p₂ := by
  rw [isSplittingStep_iff] at h1 h2
  have hv : v₁ = v₂ := (isCoerciveOperator_add_smul_id hA₁₁ hL).injective <| by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
    exact (by rw [← h1.1, smul_sub]; abel : _ = F - A₁₂ p_curr + (L : ℂ) • v_curr).trans
      (by rw [← h2.1, smul_sub]; abel : _ = F - A₁₂ p_curr + (L : ℂ) • v_curr).symm
  subst hv
  exact ⟨rfl, hA₂₂.injective ((eq_sub_of_add_eq h1.2).trans (eq_sub_of_add_eq h2.2).symm)⟩
/-- First error equation `A₁₁ e₁_next + A₁₂ e₂_curr + L (e₁_next - e₁_curr) = 0`. -/
theorem splitting_error_eq_one
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star) :
    A₁₁ (v_next - v_star) + A₁₂ (p_curr - p_star) +
      (L : ℂ) • ((v_next - v_star) - (v_curr - v_star)) = 0 := by
  rw [isSplittingStep_iff] at hstep; rw [isBlockSolution_iff] at hsol
  rw [sub_sub_sub_cancel_right, map_sub, map_sub,
    show A₁₁ v_next - A₁₁ v_star + (A₁₂ p_curr - A₁₂ p_star) + (L : ℂ) • (v_next - v_curr) =
      (A₁₁ v_next + A₁₂ p_curr + (L : ℂ) • (v_next - v_curr)) - (A₁₁ v_star + A₁₂ p_star) by abel,
    hstep.1, hsol.1, sub_self]
/-- Second error equation `A₂₂ e₂_next + A₂₁ e₁_next = 0`. -/
theorem splitting_error_eq_two
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star) :
    A₂₂ (p_next - p_star) + A₂₁ (v_next - v_star) = 0 := by
  rw [isSplittingStep_iff] at hstep; rw [isBlockSolution_iff] at hsol
  simpa only [map_sub, sub_add_sub_comm] using sub_eq_zero.mpr (hstep.2.trans hsol.2.symm)
/-- Coupled complex error energy identity obtained by testing with `e₁_next` and `e₂_next`. -/
theorem splitting_error_energy_eq
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star) :
    sesqInner (A₁₁ (v_next - v_star)) (v_next - v_star) +
      sesqInner (A₁₂ (p_curr - p_star)) (v_next - v_star) +
      sesqInner ((L : ℂ) • ((v_next - v_star) - (v_curr - v_star))) (v_next - v_star) +
      sesqInner (A₂₂ (p_next - p_star)) (p_next - p_star) +
      sesqInner (A₂₁ (v_next - v_star)) (p_next - p_star) = 0 := by
  have h1 := congrArg (fun x ↦ sesqInner x (v_next - v_star)) (splitting_error_eq_one hstep hsol)
  have h2 := congrArg (fun y ↦ sesqInner y (p_next - p_star)) (splitting_error_eq_two hstep hsol)
  simp only [sesqInner_add_left, sesqInner_zero_left] at h1 h2; linear_combination h1 + h2
/-- Coupled error energy inequality combining diagonal coercivity, stabilization, and coupling. -/
theorem splitting_error_energy_ineq (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star) :
    α₁₁ * ‖v_next - v_star‖ ^ 2 + α₂₂ * ‖p_next - p_star‖ ^ 2 +
      (L / 2) * (‖v_next - v_star‖ ^ 2 + ‖v_next - v_curr‖ ^ 2 - ‖v_curr - v_star‖ ^ 2) +
      (sesqInner (A₁₂ (p_curr - p_next)) (v_next - v_star)).re +
      (sesqInner (A₁₂ (p_next - p_star)) (v_next - v_star) +
        sesqInner (A₂₁ (v_next - v_star)) (p_next - p_star)).re ≤ 0 := by
  have heq := congrArg Complex.re (splitting_error_energy_eq hstep hsol)
  have hstab := re_sesqInner_stabilization L (v_next - v_star) (v_curr - v_star)
  have hsplit := splitting_coupling_re_split A₁₂ A₂₁ (v_next - v_star) (p_curr - p_star)
    (p_next - p_star)
  simp only [Complex.add_re, Complex.zero_re, sub_sub_sub_cancel_right] at heq hstab
  rw [Complex.add_re, sub_sub_sub_cancel_right] at hsplit
  linarith [hA₁₁.re_ge (v_next - v_star), hA₂₂.re_ge (p_next - p_star)]
private theorem abs_re_diff_coupling_young_le {τ : ℝ} (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hτ : 0 < τ) (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star)
    (hcurr : A₂₂ p_curr + A₂₁ v_curr = S) :
    |(sesqInner (A₁₂ (p_curr - p_next)) (v_next - v_star)).re| ≤ (τ / 2) * ‖v_next - v_star‖ ^ 2 +
      (splittingLMin A₁₂ A₂₁ τ α₂₂ / 4) * ‖v_next - v_curr‖ ^ 2 := by
  have herr_curr : A₂₂ (p_curr - p_star) + A₂₁ (v_curr - v_star) = 0 := by
    simpa only [map_sub, sub_add_sub_comm] using
      sub_eq_zero.mpr (hcurr.trans (isBlockSolution_iff.mp hsol).2.symm)
  have hdiff := norm_curr_sub_next_le_of_step2_error hA₂₂ herr_curr
    (splitting_error_eq_two hstep hsol)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hdiff
  have hcs : |(sesqInner (A₁₂ (p_curr - p_next)) (v_next - v_star)).re| ≤
      ‖v_next - v_star‖ * ((‖A₁₂‖ * (‖A₂₁‖ / α₂₂)) * ‖v_next - v_curr‖) :=
    (abs_re_sesqInner_le _ _).trans <| (mul_le_mul_of_nonneg_right (A₁₂.le_opNorm _)
      (norm_nonneg _)).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff
        (norm_nonneg A₁₂)) (norm_nonneg _)).trans_eq (by ring)
  refine hcs.trans ((weighted_young_ineq _ _ hτ).trans_eq ?_)
  rw [splittingLMin_def]; field_simp [hτ.ne', hA₂₂.pos.ne']; ring
omit [InnerProductSpace ℂ V₁] in
private theorem norm_sub_le_contraction_of_sq_bound {α : ℝ} {e_next e_curr : V₁}
    (hL : 0 ≤ L) (hα : 0 < α) (hle : (L + α) * ‖e_next‖ ^ 2 ≤ L * ‖e_curr‖ ^ 2) :
    ‖e_next‖ ≤ splittingContractionFactor L α * ‖e_curr‖ := by
  have hdiv : ‖e_next‖ ^ 2 ≤ (L / (L + α)) * ‖e_curr‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  refine le_of_sq_le_sq ?_ (mul_nonneg (splittingContractionFactor_nonneg L α) (norm_nonneg _))
  rw [mul_pow, splittingContractionFactor_sq hL hα]; exact hdiv
/-- Energy dissipation inequality after absorbing the lagged pressure difference term. -/
theorem splitting_step5_ineq (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂), 0 ≤ (sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re)
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star)
    (hcurr : A₂₂ p_curr + A₂₁ v_curr = S) :
    (L + α₁₁) * ‖v_next - v_star‖ ^ 2 +
      (L - splittingLMin A₁₂ A₂₁ α₁₁ α₂₂) * ‖v_next - v_curr‖ ^ 2 +
      2 * α₂₂ * ‖p_next - p_star‖ ^ 2 ≤ L * ‖v_curr - v_star‖ ^ 2 := by
  nlinarith [splitting_error_energy_ineq hA₁₁ hA₂₂ hstep hsol,
    hCoup (v_next - v_star) (p_next - p_star),
    neg_le_of_abs_le (abs_re_diff_coupling_young_le hA₂₂ hA₁₁.pos hstep hsol hcurr),
    sq_nonneg ‖v_next - v_curr‖, splittingLMin_nonneg A₁₂ A₂₁ (α₂₂ := α₂₂) hA₁₁.pos.le]
/-- One-step contraction under dissipative/skew-Hermitian coupling when `splittingLMin < L`. -/
theorem splitting_linear_convergence (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂), 0 ≤ (sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re)
    (hL : splittingLMin A₁₂ A₂₁ α₁₁ α₂₂ < L)
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star)
    (hcurr : A₂₂ p_curr + A₂₁ v_curr = S) :
    ‖v_next - v_star‖ ≤ splittingContractionFactor L α₁₁ * ‖v_curr - v_star‖ := by
  have hL0 : 0 ≤ L := (splittingLMin_nonneg A₁₂ A₂₁ hA₁₁.pos.le).trans hL.le
  exact norm_sub_le_contraction_of_sq_bound hL0 hA₁₁.pos (by
    nlinarith [splitting_step5_ineq hA₁₁ hA₂₂ hCoup hstep hsol hcurr, hA₂₂.pos,
      sq_nonneg ‖v_next - v_curr‖, sq_nonneg ‖p_next - p_star‖])
/-- Energy dissipation inequality under bounded coupling `η_c² < 4 α₁₁ α₂₂`. -/
theorem splitting_step5_ineq_general (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hη : η_c ^ 2 < 4 * α₁₁ * α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂),
      |(sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re| ≤ η_c * ‖v‖ * ‖q‖)
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star)
    (hcurr : A₂₂ p_curr + A₂₁ v_curr = S) :
    let α₁₁_eff := α₁₁ - η_c ^ 2 / (4 * α₂₂)
    (L + α₁₁_eff) * ‖v_next - v_star‖ ^ 2 +
      (L - splittingLMin A₁₂ A₂₁ α₁₁_eff α₂₂) * ‖v_next - v_curr‖ ^ 2 ≤
      L * ‖v_curr - v_star‖ ^ 2 := by
  intro α₁₁_eff; have hpos2 := hA₂₂.pos
  have hα_eff_pos : 0 < α₁₁_eff := effectiveAlpha11_pos hpos2 hη
  have hy := (weighted_young_ineq ‖p_next - p_star‖ (η_c * ‖v_next - v_star‖)
    (show 0 < 2 * α₂₂ by positivity)).trans_eq (by field_simp [hpos2.ne']; ring : _ =
      α₂₂ * ‖p_next - p_star‖ ^ 2 + (η_c ^ 2 / (4 * α₂₂)) * ‖v_next - v_star‖ ^ 2)
  have hneg := neg_le_of_abs_le (abs_re_diff_coupling_young_le hA₂₂ hα_eff_pos hstep hsol hcurr)
  have hLmin0 := splittingLMin_nonneg A₁₂ A₂₁ (α₂₂ := α₂₂) hα_eff_pos.le
  dsimp only [α₁₁_eff] at hneg hLmin0 ⊢
  nlinarith [splitting_error_energy_ineq hA₁₁ hA₂₂ hstep hsol,
    neg_le_of_abs_le (hCoup (v_next - v_star) (p_next - p_star)), sq_nonneg ‖v_next - v_curr‖]
/-- One-step linear contraction in the general bounded non-skew-adjoint complex mobility regime. -/
theorem splitting_linear_convergence_general (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hη : η_c ^ 2 < 4 * α₁₁ * α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂),
      |(sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re| ≤ η_c * ‖v‖ * ‖q‖)
    (hL : splittingLMin A₁₂ A₂₁ (α₁₁ - η_c ^ 2 / (4 * α₂₂)) α₂₂ < L)
    (hstep : IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S v_curr p_curr v_next p_next)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star)
    (hcurr : A₂₂ p_curr + A₂₁ v_curr = S) :
    ‖v_next - v_star‖ ≤
      splittingContractionFactor L (α₁₁ - η_c ^ 2 / (4 * α₂₂)) * ‖v_curr - v_star‖ := by
  have hα_eff_pos := effectiveAlpha11_pos hA₂₂.pos hη
  have hL0 : 0 ≤ L := (splittingLMin_nonneg A₁₂ A₂₁ hα_eff_pos.le).trans hL.le
  have h5 := splitting_step5_ineq_general hA₁₁ hA₂₂ hη hCoup hstep hsol hcurr
  dsimp only at h5; exact norm_sub_le_contraction_of_sq_bound hL0 hα_eff_pos
    (by nlinarith [sq_nonneg ‖v_next - v_curr‖])
section CompleteConvergence
variable [CompleteSpace V₁] [CompleteSpace V₂]
private theorem existsUnique_isBlockSolution_of_coercive {γ : ℝ}
    (hB : IsCoerciveOperator (blockOperator A₁₁ A₁₂ A₂₁ A₂₂) γ) (F : V₁) (S : V₂) :
    ∃! vp : V₁ × V₂, IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S vp.1 vp.2 := by
  obtain ⟨⟨v, q⟩, hu, huniq⟩ := hB.existsUnique_eq (WithLp.toLp 2 (F, S))
  exact ⟨(v, q), isBlockSolution_iff_blockOperator.mpr hu, fun ⟨v', q'⟩ hvp ↦
    congrArg WithLp.ofLp
      (huniq (WithLp.toLp 2 (v', q')) (isBlockSolution_iff_blockOperator.mp hvp))⟩
/-- Existence and uniqueness of the monolithic block solution under nonnegative coupling. -/
theorem existsUnique_isBlockSolution (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂), 0 ≤ (sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re)
    (F : V₁) (S : V₂) : ∃! vp : V₁ × V₂, IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S vp.1 vp.2 :=
  existsUnique_isBlockSolution_of_coercive (isCoerciveOperator_blockOperator hA₁₁ hA₂₂ hCoup) F S
/-- Existence and uniqueness of the monolithic block solution under `η_c² < 4 α₁₁ α₂₂`. -/
theorem existsUnique_isBlockSolution_general (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hη : η_c ^ 2 < 4 * α₁₁ * α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂),
      |(sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re| ≤ η_c * ‖v‖ * ‖q‖)
    (F : V₁) (S : V₂) : ∃! vp : V₁ × V₂, IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S vp.1 vp.2 :=
  existsUnique_isBlockSolution_of_coercive
    (isCoerciveOperator_blockOperator_general hA₁₁ hA₂₂ hη hCoup) F S
/-- Uniqueness of any sequence satisfying `IsSplittingStep` from initial pair `vp₀`. -/
theorem eq_splittingIterSeq_of_isSplittingStep (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hL : 0 ≤ L) {vp₀ : V₁ × V₂} {seq : ℕ → V₁ × V₂}
    (h0 : seq 0 = vp₀) (hstep : ∀ k : ℕ, IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S
      (seq k).1 (seq k).2 (seq (k + 1)).1 (seq (k + 1)).2) :
    ∀ k : ℕ, seq k = splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ k
  | 0 => h0
  | k + 1 => by
    have h1 := hstep k; rw [eq_splittingIterSeq_of_isSplittingStep hA₁₁ hA₂₂ hL h0 hstep k] at h1
    obtain ⟨hv, hp⟩ := IsSplittingStep.unique hA₁₁ hA₂₂ hL h1
      (isSplittingStep_splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL F S vp₀ k)
    exact Prod.ext hv hp
private theorem tendsto_of_geom_tail_bound {E : Type*} [NormedAddCommGroup E] {x : ℕ → E}
    {x_star : E} {ρ : ℝ} (C : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ k : ℕ, ‖x (k + 1) - x_star‖ ≤ C * ρ ^ k) : Tendsto x atTop (𝓝 x_star) :=
  (tendsto_add_atTop_iff_nat 1).mp <| tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound <| by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
private theorem tendsto_splittingIterSeq_of_contraction {ρ : ℝ}
    (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁) (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hL0 : 0 ≤ L)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star)
    (vp₀ : V₁ × V₂) (hstep_contr : ∀ {vc vn : V₁} {pc pn : V₂},
      IsSplittingStep A₁₁ A₁₂ A₂₁ A₂₂ L F S vc pc vn pn → A₂₂ pc + A₂₁ vc = S →
      ‖vn - v_star‖ ≤ ρ * ‖vc - v_star‖) :
    let seq := splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 F S vp₀
    (∀ k ≥ 1, ‖(seq (k + 1)).1 - v_star‖ ≤ ρ * ‖(seq k).1 - v_star‖) ∧
      (∀ k, ‖(seq (k + 1)).1 - v_star‖ ≤ ρ ^ k * ‖(seq 1).1 - v_star‖) ∧
      (∀ k, ‖(seq (k + 1)).2 - p_star‖ ≤ (‖A₂₁‖ / α₂₂) * ‖(seq (k + 1)).1 - v_star‖) ∧
      Tendsto (fun k ↦ (seq k).1) atTop (𝓝 v_star) ∧
      Tendsto (fun k ↦ (seq k).2) atTop (𝓝 p_star) := by
  intro seq
  have hstep1 : ∀ k ≥ 1, ‖(seq (k + 1)).1 - v_star‖ ≤ ρ * ‖(seq k).1 - v_star‖ := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hstep_contr (isSplittingStep_splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 F S vp₀ (m + 1))
      (step2_splittingIterSeq_succ A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 F S vp₀ m)
  have hgeom : ∀ k, ‖(seq (k + 1)).1 - v_star‖ ≤ ρ ^ k * ‖(seq 1).1 - v_star‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simpa only [pow_succ', mul_assoc] using
        (hstep1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).trans (mul_le_mul_of_nonneg_left ih hρ0)
  have hp_err : ∀ k, ‖(seq (k + 1)).2 - p_star‖ ≤ (‖A₂₁‖ / α₂₂) * ‖(seq (k + 1)).1 - v_star‖ :=
    fun k ↦ norm_error_two_le_of_step2 hA₂₂ (splitting_error_eq_two
      (isSplittingStep_splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 F S vp₀ k) hsol)
  refine ⟨hstep1, hgeom, hp_err, tendsto_of_geom_tail_bound ‖(seq 1).1 - v_star‖ hρ0 hρ1
    (fun k ↦ by rw [mul_comm]; exact hgeom k),
    tendsto_of_geom_tail_bound ((‖A₂₁‖ / α₂₂) * ‖(seq 1).1 - v_star‖) hρ0 hρ1 fun k ↦ ?_⟩
  exact ((hp_err k).trans (mul_le_mul_of_nonneg_left (hgeom k)
    (div_nonneg (norm_nonneg _) hA₂₂.pos.le))).trans_eq (by ring)
/-- Full linear convergence of `splittingIterSeq` under dissipative/skew-Hermitian coupling. -/
theorem tendsto_splittingIterSeq (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂), 0 ≤ (sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re)
    (hL : splittingLMin A₁₂ A₂₁ α₁₁ α₂₂ < L)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star) (vp₀ : V₁ × V₂) :
    let hL0 : 0 ≤ L := (splittingLMin_nonneg A₁₂ A₂₁ hA₁₁.pos.le).trans hL.le
    let seq := splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 F S vp₀
    let ρ := splittingContractionFactor L α₁₁
    (∀ k : ℕ, 1 ≤ k → ‖(seq (k + 1)).1 - v_star‖ ≤ ρ * ‖(seq k).1 - v_star‖) ∧
      (∀ k : ℕ, ‖(seq (k + 1)).1 - v_star‖ ≤ ρ ^ k * ‖(seq 1).1 - v_star‖) ∧
      (∀ k : ℕ, ‖(seq (k + 1)).2 - p_star‖ ≤ (‖A₂₁‖ / α₂₂) * ‖(seq (k + 1)).1 - v_star‖) ∧
      Tendsto (fun k ↦ (seq k).1) atTop (𝓝 v_star) ∧
      Tendsto (fun k ↦ (seq k).2) atTop (𝓝 p_star) :=
  let hL0 : 0 ≤ L := (splittingLMin_nonneg A₁₂ A₂₁ hA₁₁.pos.le).trans hL.le
  tendsto_splittingIterSeq_of_contraction hA₁₁ hA₂₂ hL0
    (splittingContractionFactor_nonneg L α₁₁) (splittingContractionFactor_lt_one hL0 hA₁₁.pos)
    hsol vp₀ fun hst hcur ↦ splitting_linear_convergence hA₁₁ hA₂₂ hCoup hL hst hsol hcur
/-- Full linear convergence of `splittingIterSeq` under bounded coupling `η_c² < 4 α₁₁ α₂₂`. -/
theorem tendsto_splittingIterSeq_general (hA₁₁ : IsCoerciveOperator A₁₁ α₁₁)
    (hA₂₂ : IsCoerciveOperator A₂₂ α₂₂) (hη : η_c ^ 2 < 4 * α₁₁ * α₂₂)
    (hCoup : ∀ (v : V₁) (q : V₂),
      |(sesqInner (A₁₂ q) v + sesqInner (A₂₁ v) q).re| ≤ η_c * ‖v‖ * ‖q‖)
    (hL : splittingLMin A₁₂ A₂₁ (α₁₁ - η_c ^ 2 / (4 * α₂₂)) α₂₂ < L)
    (hsol : IsBlockSolution A₁₁ A₁₂ A₂₁ A₂₂ F S v_star p_star) (vp₀ : V₁ × V₂) :
    let α₁₁_eff := α₁₁ - η_c ^ 2 / (4 * α₂₂)
    let hL0 : 0 ≤ L := (splittingLMin_nonneg A₁₂ A₂₁ (effectiveAlpha11_pos hA₂₂.pos hη).le).trans
      hL.le
    let seq := splittingIterSeq A₁₂ A₂₁ hA₁₁ hA₂₂ hL0 F S vp₀
    let ρ := splittingContractionFactor L α₁₁_eff
    (∀ k : ℕ, 1 ≤ k → ‖(seq (k + 1)).1 - v_star‖ ≤ ρ * ‖(seq k).1 - v_star‖) ∧
      (∀ k : ℕ, ‖(seq (k + 1)).1 - v_star‖ ≤ ρ ^ k * ‖(seq 1).1 - v_star‖) ∧
      (∀ k : ℕ, ‖(seq (k + 1)).2 - p_star‖ ≤ (‖A₂₁‖ / α₂₂) * ‖(seq (k + 1)).1 - v_star‖) ∧
      Tendsto (fun k ↦ (seq k).1) atTop (𝓝 v_star) ∧
      Tendsto (fun k ↦ (seq k).2) atTop (𝓝 p_star) := by
  have hα_eff_pos := effectiveAlpha11_pos hA₂₂.pos hη
  let hL0 : 0 ≤ L := (splittingLMin_nonneg A₁₂ A₂₁ hα_eff_pos.le).trans hL.le
  exact tendsto_splittingIterSeq_of_contraction hA₁₁ hA₂₂ hL0
    (splittingContractionFactor_nonneg L _) (splittingContractionFactor_lt_one hL0 hα_eff_pos)
    hsol vp₀ fun hst hcur ↦
      splitting_linear_convergence_general hA₁₁ hA₂₂ hη hCoup hL hst hsol hcur
end CompleteConvergence
end Convergence

end Papers.arxiv_2609_07388
end
