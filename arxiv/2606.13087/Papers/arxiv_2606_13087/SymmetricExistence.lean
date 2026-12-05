module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cavalagli, Alberto Bemporad, Mario
   Zanon, "Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted
   N-Player Linear Quadratic Games", arXiv:2606.13087 (v1), https://arxiv.org/abs/2606.13087.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13087.ProblemStatement
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Scalar Discounted LQ Games: Existence, Uniqueness, and Closed Form

This module formalizes the symmetric-game analysis, existence and uniqueness of the symmetric
feedback Nash equilibrium (FNE) for all $N \ge 1$, and the repaired Cardano and real trigonometric
Vieta closed-form formulas for $N \ge 2$:

1. **Symmetry and permutation invariance**: `DiscountedLQGame.IsSymmetric`,
   `DiscountedLQGame.IsUniformStageWeights`, permutation invariance of the closed-loop value
   function (`DiscountedLQGame.isPermInvariant_valueFun`), and the scalar reduction of constant
   equilibria (`DiscountedLQGame.isFNE_const_iff`).
2. **Symmetric equilibrium polynomial and root isolation**: `symmCubic`, the square-root
   equivalence `symmPreCubic_iff_symmCubic`, the lower-endpoint positivity identity
   `symmCubic_eval_lower_bound_pos`, and existence and uniqueness of the feasible root
   (`existsUnique_symmCubic_root_in_interval`).
3. **Existence and uniqueness for all $N \ge 1$**: `DiscountedLQGame.existsUnique_symm_isFNE`
   and `DiscountedLQGame.existsUnique_symm_isStableFNE`, covering both the single-player
   quadratic reduction ($N = 1$) and the multi-player cubic reduction ($N \ge 2$).
4. **Repaired Cardano and trigonometric Vieta closed form ($N \ge 2$)**: `symmCubicU`,
   `symmCubicP`, `symmCubicQ`, `symmCubic_depressed_eq`, `symmCubicP_pos_and_discr_neg`,
   `symmTrigGain`, `symmCardanoOmega`, `symmCardanoGain`, `symmCardanoGain_eq_ofReal_symmTrigGain`,
   and `DiscountedLQGame.isStableFNE_const_symmTrigGain`.
5. **Source erratum counterexample**: `paperPrintedSymmGain` and
   `paperPrintedSymmGain_counterexample`, showing that the printed closed-form expression in the
   source paper produces a non-real complex number at $(N, a, \gamma, \sigma) = (3, 2, 1, 1)$.

## Main declarations

- `DiscountedLQGame.IsSymmetric`, `DiscountedLQGame.IsUniformStageWeights`,
  `DiscountedLQGame.isPermInvariant_valueFun`, `DiscountedLQGame.isFNE_const_iff`: symmetry
  predicates, value-function permutation invariance, and symmetric FNE characterization.
- `symmCubic`, `symmCubic_neg_a`, `symmPreCubic_iff_symmCubic`,
  `symmCubic_eval_lower_bound_pos`, `existsUnique_symmCubic_root_in_interval`: symmetric cubic
  polynomial and root isolation in the feasible interval.
- `DiscountedLQGame.existsUnique_symm_isFNE`, `DiscountedLQGame.existsUnique_symm_isStableFNE`:
  existence and uniqueness of the symmetric FNE and symmetric stable FNE for all $N \ge 1$.
- `symmCubicU`, `symmCubicP`, `symmCubicQ`, `symmCubic_depressed_eq`,
  `symmCubicP_pos_and_discr_neg`, `symmTrigGain`, `symmCardanoOmega`, `symmCardanoGain`,
  `symmCardanoGain_eq_ofReal_symmTrigGain`, `DiscountedLQGame.isStableFNE_const_symmTrigGain`:
  repaired Cardano and real trigonometric Vieta closed-form solution for $N \ge 2$.
- `paperPrintedSymmGain`, `paperPrintedSymmGain_counterexample`: counterexample to the printed
  Cardano formula in Eq. (`\ref{eq:symm_FNE}`).

## Source correspondence

Anchored to Section 4 (`\label{sec:symmetric_setting}`, Theorem `\ref{thm:symm}`,
Eq. `\ref{eq:symm_FNE}`) and Appendix A (`\label{appendix:thm_symm}`,
Eqs. `\ref{eq:pre_cubic}`--`\ref{eq:dom_cubic_red}`) of
`LQ_N_player.tex` (`arXiv:2606.13087v1`).

## Formalization Notes

- **Printed closed-form symmetric FNE in Eq. (`\ref{eq:symm_FNE}`)**: The printed expressions for
  $p_N$, $q_N$, $U_N$, and $\Delta_N$ contain sign and denominator errors ($N^2 + N$ instead of
  $N(N - 1)$, $2Na + a$ instead of $(2N - 1)a$, negated numerator in $p_N$, and
  $\Delta_N = \sqrt{4p_N^3 + q_N^2}$ instead of $\sqrt{q_N^2 - 4p_N^3}$). At the valid
  symmetric game $(N, a, \gamma, \sigma) = (3, 2, 1, 1)$, the printed formula evaluates to a
  non-real complex number (`paperPrintedSymmGain_counterexample`). The repaired formulas
  `symmCubicU`, `symmCubicP`, `symmCubicQ`, `symmCardanoGain`, and `symmTrigGain` agree and
  yield the unique symmetric stable FNE (`symmCardanoGain_eq_ofReal_symmTrigGain`,
  `DiscountedLQGame.isStableFNE_const_symmTrigGain`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13087

/-! ### Symmetric game model and permutation invariance -/

namespace DiscountedLQGame

variable {N : ℕ}

/-- A discounted $N$-player LQ game is symmetric with state weight $\sigma_0$ if every player has
the same state quadratic cost weight $G.\sigma\ i = \sigma_0$. -/
def IsSymmetric (G : DiscountedLQGame N) (σ₀ : ℝ) : Prop :=
  ∀ i, G.σ i = σ₀

/-- Definitional identity for `DiscountedLQGame.IsSymmetric`. -/
theorem isSymmetric_def (G : DiscountedLQGame N) (σ₀ : ℝ) :
    G.IsSymmetric σ₀ = (∀ i, G.σ i = σ₀) :=
  rfl

/-- Logical characterization of `DiscountedLQGame.IsSymmetric`. -/
@[simp, grind =]
theorem isSymmetric_iff (G : DiscountedLQGame N) (σ₀ : ℝ) :
    G.IsSymmetric σ₀ ↔ ∀ i, G.σ i = σ₀ :=
  Iff.rfl

/-- A discounted $N$-player LQ game has uniform stage scaling weights $r_0$ if every player has
stage weight $G.r\ i = r_0$. -/
def IsUniformStageWeights (G : DiscountedLQGame N) (r₀ : ℝ) : Prop :=
  ∀ i, G.r i = r₀

/-- Definitional identity for `DiscountedLQGame.IsUniformStageWeights`. -/
theorem isUniformStageWeights_def (G : DiscountedLQGame N) (r₀ : ℝ) :
    G.IsUniformStageWeights r₀ = (∀ i, G.r i = r₀) :=
  rfl

/-- Logical characterization of `DiscountedLQGame.IsUniformStageWeights`. -/
@[simp, grind =]
theorem isUniformStageWeights_iff (G : DiscountedLQGame N) (r₀ : ℝ) :
    G.IsUniformStageWeights r₀ ↔ ∀ i, G.r i = r₀ :=
  Iff.rfl

private lemma σ₀_pos_of_isSymmetric {G : DiscountedLQGame N} {σ₀ : ℝ}
    (hN : 0 < N) (hσ : G.IsSymmetric σ₀) : 0 < σ₀ :=
  hσ ⟨0, hN⟩ ▸ G.σ_pos ⟨0, hN⟩

/-- When a discounted LQ game has uniform state weights $\sigma_0$ and uniform stage scaling
weights $r_0$, its closed-loop value function (in the order dual of $\mathbb{R}_{\ge 0}^\infty$)
is permutation-invariant across players. -/
theorem isPermInvariant_valueFun (G : DiscountedLQGame N) {σ₀ r₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (hr : G.IsUniformStageWeights r₀) (x₀ : ℝ) :
    GameTheory.IsPermInvariant (fun i k ↦ OrderDual.toDual (G.valueFun x₀ i k)) := by
  rw [GameTheory.isPermInvariant_iff]
  intro π i k
  congr 1
  have hsum : policySum (GameTheory.permuteProfile π k) = policySum k := by
    simp only [policySum_def, GameTheory.permuteProfile_apply]
    exact Equiv.sum_comp π k
  have hcl : G.closedLoopGain (GameTheory.permuteProfile π k) = G.closedLoopGain k := by
    rw [closedLoopGain_def, closedLoopGain_def, hsum]
  rw [valueFun_def, valueFun_def]
  refine tsum_congr fun t ↦ ?_
  rw [hcl, GameTheory.permuteProfile_apply, hr i, hr (π i), hσ i, hσ (π i)]

end DiscountedLQGame

/-! ### Symmetric equilibrium polynomial and root isolation -/

/-- Characteristic cubic polynomial
$\mathcal{C}(k) = N(N - 1)\gamma k^3 + (2N - 1)a\gamma k^2 + (-N\gamma\sigma_0 + a^2\gamma - 1)k
- a\gamma\sigma_0$ governing symmetric feedback Nash equilibria. -/
def symmCubic (N : ℕ) (a γ σ₀ k : ℝ) : ℝ :=
  (N : ℝ) * ((N : ℝ) - 1) * γ * k ^ 3 + (2 * (N : ℝ) - 1) * a * γ * k ^ 2 +
    (-(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1) * k - a * γ * σ₀

/-- Definitional identity for `symmCubic`. -/
theorem symmCubic_def (N : ℕ) (a γ σ₀ k : ℝ) :
    symmCubic N a γ σ₀ k =
      (N : ℝ) * ((N : ℝ) - 1) * γ * k ^ 3 + (2 * (N : ℝ) - 1) * a * γ * k ^ 2 +
        (-(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1) * k - a * γ * σ₀ :=
  rfl

/-- Odd sign symmetry of `symmCubic` under simultaneous negation of $a$ and $k$. -/
theorem symmCubic_neg_a (N : ℕ) (a γ σ₀ k : ℝ) :
    symmCubic N (-a) γ σ₀ (-k) = -symmCubic N a γ σ₀ k := by
  rw [symmCubic_def, symmCubic_def]
  ring

/-- Evaluation of `symmCubic` at $k = 0$. -/
@[simp]
theorem symmCubic_zero (N : ℕ) (a γ σ₀ : ℝ) :
    symmCubic N a γ σ₀ 0 = -a * γ * σ₀ := by
  rw [symmCubic_def]
  ring

private lemma otherPolicySum_const {N : ℕ} (hN : 0 < N) (ks : ℝ) (i : Fin N) :
    otherPolicySum (fun _ ↦ ks) i = ((N : ℝ) - 1) * ks := by
  rw [otherPolicySum_def, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]

private lemma closedLoopGain_const (N : ℕ) (G : DiscountedLQGame N) (ks : ℝ) :
    G.closedLoopGain (fun _ ↦ ks) = G.a + (N : ℝ) * ks := by
  rw [closedLoopGain_def, policySum_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma bestResponseFOC_const {N : ℕ} (hN : 0 < N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ks : ℝ) (i : Fin N) :
    G.bestResponseFOC i (fun _ ↦ ks) = -symmCubic N G.a G.γ σ₀ ks := by
  rw [bestResponseFOC_def, otherPolicySum_const hN ks i, hσ i, symmCubic_def]
  ring

namespace DiscountedLQGame

variable {N : ℕ}

/-- In a symmetric $N$-player discounted LQ game with $N > 0$, a constant profile
$k^\star = (k_s, \dots, k_s)$ is a feedback Nash equilibrium if and only if
$|a + N k_s| < 1 / \sqrt{\gamma}$ and the symmetric first-order optimality polynomial vanishes
at $k_s$. -/
theorem isFNE_const_iff (hN : 0 < N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ks : ℝ) :
    G.IsFNE (fun _ ↦ ks) ↔
      |G.a + (N : ℝ) * ks| < 1 / √G.γ ∧
        -G.γ * ks ^ 2 * (G.a + ((N : ℝ) - 1) * ks) +
            G.γ * σ₀ * (G.a + ((N : ℝ) - 1) * ks) -
          ks * (G.γ * (G.a + ((N : ℝ) - 1) * ks) ^ 2 - G.γ * σ₀ - 1) = 0 := by
  have hcl : G.closedLoopGain (fun _ ↦ ks) = G.a + (N : ℝ) * ks := closedLoopGain_const N G ks
  have hfoc : ∀ i : Fin N, G.bestResponseFOC i (fun _ ↦ ks) =
      -G.γ * ks ^ 2 * (G.a + ((N : ℝ) - 1) * ks) +
        G.γ * σ₀ * (G.a + ((N : ℝ) - 1) * ks) -
        ks * (G.γ * (G.a + ((N : ℝ) - 1) * ks) ^ 2 - G.γ * σ₀ - 1) := fun i ↦ by
    rw [bestResponseFOC_def, otherPolicySum_const hN ks i, hσ i]
  refine ⟨fun hfne ↦ ?_, fun ⟨hconv, hzero⟩ ↦ ?_⟩
  · have hconv' := abs_closedLoopGain_lt_inv_sqrt_of_isFNE hN G (fun _ ↦ ks) hfne
    have hzero' := (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt (fun _ ↦ ks) hconv').mp hfne
      ⟨0, hN⟩
    rw [hcl] at hconv'
    rw [hfoc ⟨0, hN⟩] at hzero'
    exact ⟨hconv', hzero'⟩
  · have hconv' : |G.closedLoopGain (fun _ ↦ ks)| < 1 / √G.γ := by rwa [hcl]
    exact (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt (fun _ ↦ ks) hconv').mpr fun i ↦ by
      rw [hfoc i, hzero]

private lemma isStableFNE_const_iff (hN : 0 < N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ks : ℝ) :
    G.IsStableFNE (fun _ ↦ ks) ↔
      |G.a + (N : ℝ) * ks| < 1 ∧ symmCubic N G.a G.γ σ₀ ks = 0 := by
  rw [isStableFNE_iff_forall_bestResponseFOC_and_abs_lt, closedLoopGain_const]
  refine ⟨fun ⟨hfoc, hstab⟩ ↦ ⟨hstab, ?_⟩, fun ⟨hstab, hcub⟩ ↦ ⟨fun i ↦ ?_, hstab⟩⟩
  · have h0 := hfoc ⟨0, hN⟩
    rw [bestResponseFOC_const hN G hσ ks ⟨0, hN⟩, neg_eq_zero] at h0
    exact h0
  · rw [bestResponseFOC_const hN G hσ ks i, hcub, neg_zero]

end DiscountedLQGame

private lemma symmPreCubic_sq_sub (N : ℕ) (a γ σ₀ k : ℝ) :
    (γ * (k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀)) ^ 2 -
        (γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) =
      4 * γ * k * symmCubic N a γ σ₀ k := by
  rw [symmCubic_def]
  ring

/-- Equivalence between the un-squared symmetric best-response radical equation and the cubic
equation `symmCubic N a γ σ₀ k = 0` subject to the nonnegativity domain constraint. -/
theorem symmPreCubic_iff_symmCubic {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ k : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ₀) (hk : k ≠ 0) :
    γ * (k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀) =
        √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) ↔
      symmCubic N a γ σ₀ k = 0 ∧ 0 ≤ k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀ := by
  have h2N : 2 ≤ N := hN
  set L : ℝ := k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀
  set R : ℝ := γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2
  have hR : 0 ≤ R := by positivity
  have hsq_id : (γ * L) ^ 2 - R = 4 * γ * k * symmCubic N a γ σ₀ k :=
    symmPreCubic_sq_sub N a γ σ₀ k
  have h4γk : 4 * γ * k ≠ 0 := by positivity
  refine ⟨fun hrad ↦ ?_, fun ⟨hcub, hL⟩ ↦ ?_⟩
  · have hγL_nn : 0 ≤ γ * L := hrad ▸ Real.sqrt_nonneg R
    have hsq : (γ * L) ^ 2 = R := by rw [hrad, Real.sq_sqrt hR]
    have hmul0 : 4 * γ * k * symmCubic N a γ σ₀ k = 0 := by linarith [hsq_id, hsq]
    exact ⟨(mul_eq_zero.mp hmul0).resolve_left h4γk, nonneg_of_mul_nonneg_right hγL_nn hγ⟩
  · have hγL_nn : 0 ≤ γ * L := mul_nonneg hγ.le hL
    have hsq : (γ * L) ^ 2 = R := by rw [hcub, mul_zero] at hsq_id; linarith
    rw [← hsq, Real.sqrt_sq hγL_nn]

/-- Exact sum-of-squares factorization and strict positivity of `symmCubic` at the lower
domain endpoint $k_{\mathrm{low}} = (-a - \Delta) / (2N - 1)$ when $a > 0$ and $N \ge 2$. -/
theorem symmCubic_eval_lower_bound_pos {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    let Δ : ℝ := √((2 * (N : ℝ) - 1) * σ₀ + a ^ 2)
    let k_low : ℝ := (-a - Δ) / (2 * (N : ℝ) - 1)
    symmCubic N a γ σ₀ k_low =
      (a + Δ) * ((2 * (N : ℝ) - 1) ^ 2 + γ * ((N : ℝ) * Δ - a * ((N : ℝ) - 1)) ^ 2) /
        (2 * (N : ℝ) - 1) ^ 3 ∧
      0 < symmCubic N a γ σ₀ k_low := by
  intro Δ k_low
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hM_pos : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hΔ_sq : Δ ^ 2 = (2 * (N : ℝ) - 1) * σ₀ + a ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (N : ℝ) - 1 := ⟨_, rfl⟩
  have hM_ne : M ≠ 0 := hM ▸ hM_pos.ne'
  have hM3_ne : M ^ 3 ≠ 0 := pow_ne_zero 3 hM_ne
  have hid : symmCubic N a γ σ₀ k_low =
      (a + Δ) * ((2 * (N : ℝ) - 1) ^ 2 + γ * ((N : ℝ) * Δ - a * ((N : ℝ) - 1)) ^ 2) /
        (2 * (N : ℝ) - 1) ^ 3 := by
    rw [symmCubic_def]
    dsimp only [k_low]
    rw [← hM, eq_div_iff hM3_ne]
    have hpoly : ((N : ℝ) * ((N : ℝ) - 1) * γ * ((-a - Δ) / M) ^ 3 +
        M * a * γ * ((-a - Δ) / M) ^ 2 +
        (-(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1) * ((-a - Δ) / M) - a * γ * σ₀) * M ^ 3 =
        (N : ℝ) * ((N : ℝ) - 1) * γ * (-a - Δ) ^ 3 + M * a * γ * (-a - Δ) ^ 2 * M +
          (-(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1) * (-a - Δ) * M ^ 2 - a * γ * σ₀ * M ^ 3 := by
      field_simp [hM_ne]
    rw [hpoly, hM]
    have hσ₀_eq : (2 * (N : ℝ) - 1) * σ₀ - (Δ ^ 2 - a ^ 2) = 0 := by linarith
    linear_combination (-a * γ * (2 * (N : ℝ) - 1) ^ 2 +
      (N : ℝ) * γ * (a + Δ) * (2 * (N : ℝ) - 1)) * hσ₀_eq
  refine ⟨hid, ?_⟩
  rw [hid]
  have hΔ_nn : 0 ≤ Δ := Real.sqrt_nonneg _
  positivity

private lemma quad_root_factorization {N : ℕ} (hN : 2 ≤ N) (a σ₀ k : ℝ)
    (hnn : 0 ≤ (2 * (N : ℝ) - 1) * σ₀ + a ^ 2) :
    let Δ := √((2 * (N : ℝ) - 1) * σ₀ + a ^ 2)
    k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀ =
      -(2 * (N : ℝ) - 1) * (k - (-a - Δ) / (2 * (N : ℝ) - 1)) *
        (k - (-a + Δ) / (2 * (N : ℝ) - 1)) := by
  intro Δ
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hΔ_sq : Δ ^ 2 = (2 * (N : ℝ) - 1) * σ₀ + a ^ 2 := Real.sq_sqrt hnn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (N : ℝ) - 1 := ⟨_, rfl⟩
  have hM_ne : M ≠ 0 := by linarith
  rw [← hM]
  field_simp [hM_ne]
  rw [hM]
  have hσ₀_eq : (2 * (N : ℝ) - 1) * σ₀ - (Δ ^ 2 - a ^ 2) = 0 := by linarith
  linear_combination hσ₀_eq

private lemma cubic_at_most_three_roots {c₃ c₂ c₁ c₀ x₁ x₂ x₃ x₄ : ℝ} (hc₃ : c₃ ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (h1 : c₃ * x₁ ^ 3 + c₂ * x₁ ^ 2 + c₁ * x₁ + c₀ = 0)
    (h2 : c₃ * x₂ ^ 3 + c₂ * x₂ ^ 2 + c₁ * x₂ + c₀ = 0)
    (h3 : c₃ * x₃ ^ 3 + c₂ * x₃ ^ 2 + c₁ * x₃ + c₀ = 0)
    (h4 : c₃ * x₄ ^ 3 + c₂ * x₄ ^ 2 + c₁ * x₄ + c₀ = 0) :
    x₄ = x₁ ∨ x₄ = x₂ ∨ x₄ = x₃ := by
  set A : ℝ := c₂ + c₃ * (x₁ + x₂ + x₃)
  set B : ℝ := c₁ - c₃ * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
  set C : ℝ := c₀ + c₃ * x₁ * x₂ * x₃
  have q1 : A * x₁ ^ 2 + B * x₁ + C = 0 := by linear_combination h1
  have q2 : A * x₂ ^ 2 + B * x₂ + C = 0 := by linear_combination h2
  have q3 : A * x₃ ^ 2 + B * x₃ + C = 0 := by linear_combination h3
  have hA_mul : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) * A = 0 := by
    linear_combination -(x₂ - x₃) * q1 - (x₃ - x₁) * q2 - (x₁ - x₂) * q3
  have hvand : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23))
      (sub_ne_zero.mpr h13.symm)
  have hA : A = 0 := (mul_eq_zero.mp hA_mul).resolve_left hvand
  have hB : B = 0 :=
    (mul_eq_zero.mp (by linear_combination q1 - q2 - (x₁ ^ 2 - x₂ ^ 2) * hA)).resolve_left
      (sub_ne_zero.mpr h12)
  have hC : C = 0 := by linear_combination q1 - x₁ ^ 2 * hA - x₁ * hB
  have hfac : c₃ * (x₄ - x₁) * (x₄ - x₂) * (x₄ - x₃) = 0 := by
    linear_combination h4 - x₄ ^ 2 * hA - x₄ * hB - hC
  rcases mul_eq_zero.mp hfac with h12' | h3'
  · rcases mul_eq_zero.mp h12' with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hc₃))
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))

private lemma symmCubic_tail_bound {N : ℕ} (hN : 2 ≤ N) (a γ σ₀ : ℝ) (hγ : 0 < γ) (b : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ |b| + 1 ≤ t ∧
      (|(2 * (N : ℝ) - 1) * a * γ| + |-(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1| + |-a * γ * σ₀| + 1) ≤
        ((N : ℝ) * ((N : ℝ) - 1) * γ) * t := by
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hc₃ : 0 < (N : ℝ) * ((N : ℝ) - 1) * γ :=
    mul_pos (mul_pos (by linarith) (by linarith)) hγ
  set B : ℝ := (|(2 * (N : ℝ) - 1) * a * γ| + |-(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1| +
    |-a * γ * σ₀| + 1) / ((N : ℝ) * ((N : ℝ) - 1) * γ)
  exact ⟨max (max 1 B) (|b| + 1), le_trans (le_max_left _ _) (le_max_left _ _),
    le_max_right _ _, (div_le_iff₀' hc₃).mp (le_trans (le_max_right _ _) (le_max_left _ _))⟩

private lemma symmCubic_exists_neg_root_below {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (hγ : 0 < γ) (b : ℝ) :
    ∃ r : ℝ, r < b ∧ symmCubic N a γ σ₀ r < 0 := by
  obtain ⟨t, ht1, htb, hct⟩ := symmCubic_tail_bound hN a γ σ₀ hγ b
  set c₃ : ℝ := (N : ℝ) * ((N : ℝ) - 1) * γ
  set c₂ : ℝ := (2 * (N : ℝ) - 1) * a * γ
  set c₁ : ℝ := -(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1
  set c₀ : ℝ := -a * γ * σ₀
  refine ⟨-t, by linarith [neg_le_abs b], ?_⟩
  have h2 : c₂ * t ^ 2 ≤ |c₂| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c₂) (sq_nonneg t)
  have h1 : -c₁ * t ≤ |c₁| * t := mul_le_mul_of_nonneg_right (neg_le_abs c₁) (by linarith)
  have h1' : |c₁| * t ≤ |c₁| * t ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ ht1 (by norm_num)) (abs_nonneg c₁)
  have h0' : c₀ ≤ |c₀| * t ^ 2 :=
    (le_abs_self c₀).trans (le_mul_of_one_le_right (abs_nonneg c₀) (one_le_pow₀ ht1))
  have hcub : symmCubic N a γ σ₀ (-t) = -c₃ * t ^ 3 + c₂ * t ^ 2 - c₁ * t + c₀ := by
    simp only [symmCubic_def, c₃, c₂, c₁, c₀]
    ring
  have ht2_pos : 0 < t ^ 2 := by positivity
  have hbound : -c₃ * t ^ 3 + (|c₂| + |c₁| + |c₀|) * t ^ 2 ≤ -t ^ 2 := by nlinarith
  linarith

private lemma symmCubic_exists_pos_root_above {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (hγ : 0 < γ) (b : ℝ) :
    ∃ r : ℝ, b < r ∧ 0 < symmCubic N a γ σ₀ r := by
  obtain ⟨t, ht1, htb, hct⟩ := symmCubic_tail_bound hN a γ σ₀ hγ b
  set c₃ : ℝ := (N : ℝ) * ((N : ℝ) - 1) * γ
  set c₂ : ℝ := (2 * (N : ℝ) - 1) * a * γ
  set c₁ : ℝ := -(N : ℝ) * γ * σ₀ + a ^ 2 * γ - 1
  set c₀ : ℝ := -a * γ * σ₀
  refine ⟨t, by linarith [le_abs_self b], ?_⟩
  have h2 : -|c₂| * t ^ 2 ≤ c₂ * t ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_abs_le c₂) (sq_nonneg t)
  have h1 : -|c₁| * t ≤ c₁ * t := mul_le_mul_of_nonneg_right (neg_abs_le c₁) (by linarith)
  have h1' : -|c₁| * t ^ 2 ≤ -|c₁| * t := by
    have hm : |c₁| * t ≤ |c₁| * t ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ ht1 (by norm_num)) (abs_nonneg c₁)
    linarith
  have h0' : -|c₀| * t ^ 2 ≤ c₀ := by
    have hm : |c₀| ≤ |c₀| * t ^ 2 :=
      le_mul_of_one_le_right (abs_nonneg c₀) (one_le_pow₀ ht1)
    linarith [neg_abs_le c₀]
  have hcub : symmCubic N a γ σ₀ t = c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ := by
    simp only [symmCubic_def, c₃, c₂, c₁, c₀]
    ring
  have ht2_pos : 0 < t ^ 2 := by positivity
  have hbound : t ^ 2 ≤ c₃ * t ^ 3 - (|c₂| + |c₁| + |c₀|) * t ^ 2 := by nlinarith
  linarith

private lemma symmCubic_three_roots_pos_a {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    let Δ : ℝ := √((2 * (N : ℝ) - 1) * σ₀ + a ^ 2)
    let k_low : ℝ := (-a - Δ) / (2 * (N : ℝ) - 1)
    ∃ r₁ r₂ r₃ : ℝ, r₁ < k_low ∧ k_low < r₂ ∧ r₂ < 0 ∧ 0 < r₃ ∧
      symmCubic N a γ σ₀ r₁ = 0 ∧ symmCubic N a γ σ₀ r₂ = 0 ∧ symmCubic N a γ σ₀ r₃ = 0 := by
  intro Δ k_low
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hM_pos : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hk_low_neg : k_low < 0 :=
    div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg ((2 * (N : ℝ) - 1) * σ₀ + a ^ 2)]) hM_pos
  have hk_low_pos := (symmCubic_eval_lower_bound_pos hN ha hγ hσ).2
  have h0_neg : symmCubic N a γ σ₀ 0 < 0 := by
    rw [symmCubic_zero]; have hpos : 0 < a * γ * σ₀ := mul_pos (mul_pos ha hγ) hσ; linarith
  have hcont : Continuous (fun k : ℝ ↦ symmCubic N a γ σ₀ k) := by
    simp only [symmCubic_def]; fun_prop
  obtain ⟨M₁, hM₁_lt, hM₁_neg⟩ := symmCubic_exists_neg_root_below hN hγ (a := a) (σ₀ := σ₀) k_low
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
    intermediate_value_Icc hM₁_lt.le hcont.continuousOn ⟨hM₁_neg.le, hk_low_pos.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ :=
    intermediate_value_Icc' hk_low_neg.le hcont.continuousOn ⟨h0_neg.le, hk_low_pos.le⟩
  obtain ⟨M₂, hM₂_gt, hM₂_pos⟩ := symmCubic_exists_pos_root_above hN hγ (a := a) (σ₀ := σ₀) 0
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ :=
    intermediate_value_Icc hM₂_gt.le hcont.continuousOn ⟨h0_neg.le, hM₂_pos.le⟩
  exact ⟨r₁, r₂, r₃,
    lt_of_le_of_ne hr₁_mem.2 (fun h ↦ by rw [h] at hr₁_eq; linarith),
    lt_of_le_of_ne hr₂_mem.1 (fun h ↦ by rw [← h] at hr₂_eq; linarith),
    lt_of_le_of_ne hr₂_mem.2 (fun h ↦ by rw [h] at hr₂_eq; linarith),
    lt_of_le_of_ne hr₃_mem.1 (fun h ↦ by rw [← h] at hr₃_eq; linarith),
    hr₁_eq, hr₂_eq, hr₃_eq⟩

private lemma existsUnique_symmCubic_root_pos_a {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    ∃! k : ℝ, symmCubic N a γ σ₀ k = 0 ∧ k * a < 0 ∧
      0 ≤ k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀ := by
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hM_pos : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hrad_nn : 0 ≤ (2 * (N : ℝ) - 1) * σ₀ + a ^ 2 := by positivity
  set Δ : ℝ := √((2 * (N : ℝ) - 1) * σ₀ + a ^ 2)
  set k_low : ℝ := (-a - Δ) / (2 * (N : ℝ) - 1)
  set k_high : ℝ := (-a + Δ) / (2 * (N : ℝ) - 1)
  have hk_high_pos : 0 < k_high := by
    have ha_lt_Δ : a < Δ := by
      rw [← Real.sqrt_sq ha.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)
    exact div_pos (by linarith) hM_pos
  obtain ⟨r₁, r₂, r₃, hr₁_lt, hk_low_lt_r₂, hr₂_lt_0, hr₃_pos, hr₁_eq, hr₂_eq, hr₃_eq⟩ :=
    symmCubic_three_roots_pos_a hN ha hγ hσ
  refine ⟨r₂, ⟨hr₂_eq, mul_neg_of_neg_of_pos hr₂_lt_0 ha, ?_⟩, fun k ⟨hk_eq, hka, hdom⟩ ↦ ?_⟩
  · rw [quad_root_factorization hN a σ₀ r₂ hrad_nn]
    have hpos : 0 < (2 * (N : ℝ) - 1) * (r₂ - k_low) * (k_high - r₂) :=
      mul_pos (mul_pos hM_pos (sub_pos.mpr hk_low_lt_r₂))
        (sub_pos.mpr (hr₂_lt_0.trans hk_high_pos))
    linarith
  · have hk_neg : k < 0 := by nlinarith
    rw [quad_root_factorization hN a σ₀ k hrad_nn] at hdom
    have hk_ge_low : k_low ≤ k := by
      by_contra! hlt
      have hpos : 0 < (2 * (N : ℝ) - 1) * (k_low - k) * (k_high - k) :=
        mul_pos (mul_pos hM_pos (sub_pos.mpr hlt)) (sub_pos.mpr (hk_neg.trans hk_high_pos))
      linarith
    have hc₃ : (N : ℝ) * ((N : ℝ) - 1) * γ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hγ.ne'
    simp only [symmCubic_def] at hk_eq hr₁_eq hr₂_eq hr₃_eq
    rcases cubic_at_most_three_roots hc₃ (by linarith) (by linarith) (by linarith)
      hr₁_eq hr₂_eq hr₃_eq hk_eq with rfl | rfl | rfl
    · linarith
    · rfl
    · linarith

/-- Existence and uniqueness of the symmetric equilibrium root of `symmCubic` in the feasible
domain interval for all $N \ge 2$, $a \ne 0$, $\gamma > 0$, and $\sigma_0 > 0$. -/
theorem existsUnique_symmCubic_root_in_interval {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    ∃! k : ℝ, symmCubic N a γ σ₀ k = 0 ∧ k * a < 0 ∧
      0 ≤ k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀ := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · obtain ⟨k₀, ⟨hk₀_eq, hk₀_mul, hk₀_dom⟩, hk₀_uniq⟩ :=
      existsUnique_symmCubic_root_pos_a hN (neg_pos.mpr ha_neg) hγ hσ
    refine ⟨-k₀, ⟨?_, ?_, ?_⟩, fun k ⟨hk_eq, hka, hdom⟩ ↦ ?_⟩
    · rw [← neg_neg a, symmCubic_neg_a, hk₀_eq, neg_zero]
    · linarith
    · convert hk₀_dom using 1
      ring
    · have hneg_eq : -k = k₀ := hk₀_uniq (-k) ⟨by rw [symmCubic_neg_a, hk_eq, neg_zero],
        by linarith, by convert hdom using 1; ring⟩
      linarith
  · exact existsUnique_symmCubic_root_pos_a hN ha_pos hγ hσ

/-! ### Existence and uniqueness of symmetric FNE and stable FNE (`N ≥ 1`) -/

private lemma one_player_quad_roots {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    let B : ℝ := γ * σ₀ + a ^ 2 * γ + 1
    let D : ℝ := B ^ 2 - 4 * a ^ 2 * γ
    let z₁ : ℝ := (B - √D) / (2 * a * γ)
    let z₂ : ℝ := (B + √D) / (2 * a * γ)
    0 < D ∧ z₁ * z₂ = 1 / γ ∧
      (∀ z : ℝ, a * γ * z ^ 2 - B * z + a = a * γ * (z - z₁) * (z - z₂)) ∧
      (∀ z : ℝ, a * γ * z ^ 2 - B * z + a = 0 ↔ z = z₁ ∨ z = z₂) ∧
      (∀ z : ℝ, a * γ * z ^ 2 - B * z + a = 0 → |z| ≠ 1 / √γ) := by
  intro B D z₁ z₂
  have hD_eq : D = (a ^ 2 * γ - 1) ^ 2 + 2 * γ * σ₀ * (a ^ 2 * γ + 1) + γ ^ 2 * σ₀ ^ 2 := by
    dsimp only [D, B]
    ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hD_sq : (√D) ^ 2 = D := Real.sq_sqrt hD_pos.le
  have h2aγ : 2 * a * γ ≠ 0 := by positivity
  have hprod : z₁ * z₂ = 1 / γ := by
    dsimp only [z₁, z₂]
    field_simp [h2aγ, hγ.ne']
    linear_combination -hD_sq
  have hfac : ∀ z : ℝ, a * γ * z ^ 2 - B * z + a = a * γ * (z - z₁) * (z - z₂) := by
    intro z
    dsimp only [z₁, z₂]
    field_simp [h2aγ]
    linear_combination hD_sq
  have hiff : ∀ z : ℝ, a * γ * z ^ 2 - B * z + a = 0 ↔ z = z₁ ∨ z = z₂ := fun z ↦ by
    rw [hfac z]
    simp [mul_ne_zero ha hγ.ne', sub_eq_zero]
  have hne : ∀ z : ℝ, a * γ * z ^ 2 - B * z + a = 0 → |z| ≠ 1 / √γ := by
    intro z hz habs
    have hγz : γ * z ^ 2 = 1 := by
      rw [← sq_abs z, habs, one_div, inv_pow, Real.sq_sqrt hγ.le, mul_inv_cancel₀ hγ.ne']
    have hz0 : z ≠ 0 := by rintro rfl; simp at hγz
    have hBz : B * z = 2 * a := by linear_combination -hz + a * hγz
    have hDz : D * z ^ 2 = 0 := by
      dsimp only [D]
      linear_combination (B * z + 2 * a) * hBz - 4 * a ^ 2 * hγz
    have hD0 : D = 0 := (mul_eq_zero.mp hDz).resolve_right (sq_pos_of_ne_zero hz0).ne'
    linarith
  exact ⟨hD_pos, hprod, hfac, hiff, hne⟩

private lemma existsUnique_symm_one_player (G : DiscountedLQGame 1) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    (∃! ks : ℝ, G.IsFNE (fun _ ↦ ks)) ∧
      ((1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀ → ∃! ks : ℝ, G.IsStableFNE (fun _ ↦ ks)) := by
  have hσ₀ : 0 < σ₀ := G.σ₀_pos_of_isSymmetric Nat.one_pos hσ
  set B : ℝ := G.γ * σ₀ + G.a ^ 2 * G.γ + 1
  set D : ℝ := B ^ 2 - 4 * G.a ^ 2 * G.γ
  set z₁ : ℝ := (B - √D) / (2 * G.a * G.γ)
  set z₂ : ℝ := (B + √D) / (2 * G.a * G.γ)
  obtain ⟨_, hprod, hfac, hiff, hne⟩ := one_player_quad_roots ha G.γ_pos hσ₀
  have hquad_eq : ∀ ks : ℝ,
      symmCubic 1 G.a G.γ σ₀ ks = G.a * G.γ * (G.a + ks) ^ 2 - B * (G.a + ks) + G.a := by
    intro ks; simp only [symmCubic_def, B]; norm_num; ring
  have hfne_iff : ∀ ks : ℝ, G.IsFNE (fun _ ↦ ks) ↔
      |G.a + ks| < 1 / √G.γ ∧ (G.a + ks = z₁ ∨ G.a + ks = z₂) := by
    intro ks
    rw [G.isFNE_const_iff Nat.one_pos hσ ks]
    have hfoc : -G.γ * ks ^ 2 * (G.a + ((1 : ℝ) - 1) * ks) +
        G.γ * σ₀ * (G.a + ((1 : ℝ) - 1) * ks) -
        ks * (G.γ * (G.a + ((1 : ℝ) - 1) * ks) ^ 2 - G.γ * σ₀ - 1) =
        -symmCubic 1 G.a G.γ σ₀ ks := by
      simp only [symmCubic_def]; norm_num; ring
    rw [Nat.cast_one, one_mul, hfoc, hquad_eq, neg_eq_zero]
    exact and_congr_right fun _ ↦ hiff (G.a + ks)
  have habs_prod : |z₁| * |z₂| = (1 / √G.γ) ^ 2 := by
    rw [← abs_mul, hprod, abs_of_pos (one_div_pos.mpr G.γ_pos), one_div_pow,
      Real.sq_sqrt G.γ_pos.le]
  have hz₁_ne : |z₁| ≠ 1 / √G.γ := hne z₁ ((hiff z₁).mpr (Or.inl rfl))
  have hz₂_ne : |z₂| ≠ 1 / √G.γ := hne z₂ ((hiff z₂).mpr (Or.inr rfl))
  have hex_z : ∃! z : ℝ, |z| < 1 / √G.γ ∧ (z = z₁ ∨ z = z₂) := by
    rcases lt_or_gt_of_ne hz₁_ne with hz₁_lt | hz₁_gt
    · refine ⟨z₁, ⟨hz₁_lt, Or.inl rfl⟩, fun z ⟨hz_lt, hmem⟩ ↦ ?_⟩
      rcases hmem with rfl | rfl <;> [rfl; exfalso]
      have hlt2 : |z₁| * |z₂| < (1 / √G.γ) ^ 2 := by
        rw [sq]; exact mul_lt_mul'' hz₁_lt hz_lt (abs_nonneg z₁) (abs_nonneg z₂)
      linarith
    · have hz₂_lt : |z₂| < 1 / √G.γ := by
        by_contra! hz₂_ge
        have hlt2 : (1 / √G.γ) ^ 2 < |z₁| * |z₂| := by
          rw [sq]
          exact mul_lt_mul'' hz₁_gt (lt_of_le_of_ne hz₂_ge hz₂_ne.symm)
            (by positivity) (by positivity)
        linarith
      refine ⟨z₂, ⟨hz₂_lt, Or.inr rfl⟩, fun z ⟨hz_lt, hmem⟩ ↦ ?_⟩
      rcases hmem with rfl | rfl <;> [exfalso; rfl]
      linarith
  obtain ⟨zStar, hzStar_prop, hzStar_uniq⟩ := hex_z
  have hfne_uniq : ∃! ks : ℝ, G.IsFNE (fun _ ↦ ks) := by
    refine ⟨zStar - G.a, (hfne_iff (zStar - G.a)).mpr (by simpa using hzStar_prop),
      fun ks hks ↦ ?_⟩
    have hz : G.a + ks = zStar := hzStar_uniq (G.a + ks) ((hfne_iff ks).mp hks)
    linarith
  refine ⟨hfne_uniq, fun hstab ↦ ?_⟩
  have h1 : 0 < G.γ * (σ₀ - (1 - G.γ) ^ 2 / (4 * G.γ ^ 2)) := mul_pos G.γ_pos (sub_pos.mpr hstab)
  have hP_neg1 : 0 < G.a * G.γ * (-1) ^ 2 - B * (-1) + G.a := by
    have hid : G.a * G.γ * (-1) ^ 2 - B * (-1) + G.a =
        G.γ * (σ₀ - (1 - G.γ) ^ 2 / (4 * G.γ ^ 2)) +
          G.γ * (G.a + (G.γ + 1) / (2 * G.γ)) ^ 2 := by
      dsimp only [B]; field_simp [G.γ_ne_zero]; ring
    have h2 : 0 ≤ G.γ * (G.a + (G.γ + 1) / (2 * G.γ)) ^ 2 := mul_nonneg G.γ_pos.le (sq_nonneg _)
    linarith
  have hP_pos1 : G.a * G.γ * (1) ^ 2 - B * (1) + G.a < 0 := by
    have hid : G.a * G.γ * (1) ^ 2 - B * (1) + G.a =
        -(G.γ * (σ₀ - (1 - G.γ) ^ 2 / (4 * G.γ ^ 2)) +
          G.γ * (G.a - (G.γ + 1) / (2 * G.γ)) ^ 2) := by
      dsimp only [B]; field_simp [G.γ_ne_zero]; ring
    have h2 : 0 ≤ G.γ * (G.a - (G.γ + 1) / (2 * G.γ)) ^ 2 := mul_nonneg G.γ_pos.le (sq_nonneg _)
    linarith
  have hprod_sq : (G.a * G.γ) ^ 2 * (1 - z₁ ^ 2) * (1 - z₂ ^ 2) < 0 := by
    have hmul := mul_neg_of_pos_of_neg hP_neg1 hP_pos1
    rw [hfac (-1), hfac 1] at hmul; linarith
  have haγ2 : 0 < (G.a * G.γ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha G.γ_ne_zero)
  have hsq_lt_one : z₁ ^ 2 < 1 ∨ z₂ ^ 2 < 1 := by
    by_contra! hge
    have hprod_nn : 0 ≤ (1 - z₁ ^ 2) * (1 - z₂ ^ 2) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge.1) (sub_nonpos.mpr hge.2)
    have hnonneg : 0 ≤ (G.a * G.γ) ^ 2 * (1 - z₁ ^ 2) * (1 - z₂ ^ 2) := by
      rw [mul_assoc]; exact mul_nonneg haγ2.le hprod_nn
    linarith
  have hstab_of : ∀ z : ℝ, (z = z₁ ∨ z = z₂) → z ^ 2 < 1 → G.IsStableFNE (fun _ ↦ z - G.a) := by
    intro z hz hsq
    have habs : |z| < 1 := by rwa [← one_pow 2, sq_lt_sq, abs_one] at hsq
    refine (G.isStableFNE_iff _).mpr
      ⟨(hfne_iff (z - G.a)).mpr ⟨by simpa using habs.trans_le G.one_le_inv_sqrt_γ, by simpa⟩, ?_⟩
    rw [closedLoopGain_const, Nat.cast_one, one_mul]
    simpa using habs
  obtain ⟨ks₀, hks₀⟩ : ∃ ks : ℝ, G.IsStableFNE (fun _ ↦ ks) := by
    rcases hsq_lt_one with hz₁_sq | hz₂_sq
    · exact ⟨z₁ - G.a, hstab_of z₁ (Or.inl rfl) hz₁_sq⟩
    · exact ⟨z₂ - G.a, hstab_of z₂ (Or.inr rfl) hz₂_sq⟩
  exact ⟨ks₀, hks₀, fun ks hks ↦
    hfne_uniq.unique ((G.isStableFNE_iff _).mp hks).1 ((G.isStableFNE_iff _).mp hks₀).1⟩

private lemma symmPreCubic_closedLoopGain_eq {N : ℕ} {a γ σ₀ k : ℝ}
    (hγ : 0 < γ) (hk : k ≠ 0)
    (hrad : γ * (k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀) =
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) :
    (a + (N : ℝ) * k) * (γ * (k ^ 2 + σ₀) + √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) =
      -2 * k := by
  set u : ℝ := γ * (k ^ 2 + σ₀)
  set s : ℝ := √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)
  have h2γk : 2 * γ * k ≠ 0 := by positivity
  have hus : 2 * γ * k * (a + (N : ℝ) * k) = u - s := by dsimp only [u]; linarith
  have hs_sq : s ^ 2 = u ^ 2 + 4 * γ * k ^ 2 := by
    dsimp only [s, u]; rw [Real.sq_sqrt (by positivity)]; ring
  have hmul : 2 * γ * k * ((a + (N : ℝ) * k) * (u + s)) = 2 * γ * k * (-2 * k) := by
    calc 2 * γ * k * ((a + (N : ℝ) * k) * (u + s))
        = (2 * γ * k * (a + (N : ℝ) * k)) * (u + s) := by ring
      _ = u ^ 2 - s ^ 2 := by rw [hus]; ring
      _ = 2 * γ * k * (-2 * k) := by rw [hs_sq]; ring
  exact mul_left_cancel₀ h2γk hmul

private lemma symmPreCubic_closedLoopGain_abs_eq {N : ℕ} {a γ σ₀ k : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ₀) (hk : k ≠ 0)
    (hrad : γ * (k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀) =
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) :
    0 < γ * (k ^ 2 + σ₀) + √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) ∧
      |a + (N : ℝ) * k| * (γ * (k ^ 2 + σ₀) + √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) =
        2 * |k| := by
  have hus_pos : 0 < γ * (k ^ 2 + σ₀) + √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) := by
    positivity
  have hmul := congrArg abs (symmPreCubic_closedLoopGain_eq hγ hk hrad)
  rw [abs_mul, abs_of_pos hus_pos, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hmul
  exact ⟨hus_pos, hmul⟩

private lemma abs_closedLoopGain_lt_inv_sqrt_of_symmPreCubic {N : ℕ} {a γ σ₀ k : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ₀) (hk : k ≠ 0)
    (hrad : γ * (k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀) =
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) :
    |a + (N : ℝ) * k| < 1 / √γ := by
  obtain ⟨hus_pos, hprod⟩ := symmPreCubic_closedLoopGain_abs_eq hγ hσ hk hrad
  have hnn : 0 ≤ 2 * √γ * |k| := by positivity
  have hs_gt : 2 * √γ * |k| < √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) := by
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsq : (2 * √γ * |k|) ^ 2 = 4 * γ * k ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, sq_abs]
      ring
    nlinarith [sq_pos_of_pos (show 0 < γ * (k ^ 2 + σ₀) by positivity)]
  have hlt_rhs : 2 * |k| <
      (1 / √γ) * (γ * (k ^ 2 + σ₀) + √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) := by
    have hsqrt_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
    have h2k : 2 * |k| = (1 / √γ) * (2 * √γ * |k|) := by field_simp [hsqrt_pos.ne']
    rw [h2k]
    exact mul_lt_mul_of_pos_left (by linarith [show 0 < γ * (k ^ 2 + σ₀) by positivity])
      (one_div_pos.mpr hsqrt_pos)
  rw [← hprod] at hlt_rhs
  exact lt_of_mul_lt_mul_right hlt_rhs hus_pos.le

private lemma abs_closedLoopGain_lt_one_of_symmPreCubic {N : ℕ} {a γ σ₀ k : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hstab : (1 - γ) ^ 2 / (4 * γ ^ 2) < σ₀) (hk : k ≠ 0)
    (hrad : γ * (k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀) =
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2)) :
    |a + (N : ℝ) * k| < 1 := by
  have hσ : 0 < σ₀ := lt_of_le_of_lt (by positivity) hstab
  obtain ⟨hus_pos, hprod⟩ := symmPreCubic_closedLoopGain_abs_eq hγ hσ hk hrad
  have hu_bound : 2 * |k| * (γ * √σ₀) ≤ γ * (k ^ 2 + σ₀) := by
    have hsq : 0 ≤ (|k| - √σ₀) ^ 2 := sq_nonneg _
    have ham : 2 * |k| * √σ₀ ≤ k ^ 2 + σ₀ := by nlinarith [sq_abs k, Real.sq_sqrt hσ.le]
    nlinarith
  have hs_bound : 2 * |k| * √(γ ^ 2 * σ₀ + γ) ≤
      √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) := by
    have hnn : 0 ≤ 2 * |k| * √(γ ^ 2 * σ₀ + γ) := by positivity
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (2 * |k| * √(γ ^ 2 * σ₀ + γ)) ^ 2 = 4 * k ^ 2 * (γ ^ 2 * σ₀ + γ) := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq]
    nlinarith [sq_nonneg (γ * (k ^ 2 - σ₀))]
  have h1 : (1 - γ) / 2 < γ * √σ₀ := by
    have hdiv : (1 - γ) / (2 * γ) < √σ₀ := by
      rw [← Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hγ1) (by positivity))]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      convert hstab using 1
      ring
    have hmul : (1 - γ) / 2 = γ * ((1 - γ) / (2 * γ)) := by field_simp [hγ.ne']
    rw [hmul]
    exact mul_lt_mul_of_pos_left hdiv hγ
  have h2 : (1 + γ) / 2 < √(γ ^ 2 * σ₀ + γ) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hγ2 : ((1 - γ) / 2) ^ 2 < γ ^ 2 * σ₀ := by
      have hmul := mul_lt_mul_of_pos_left hstab (sq_pos_of_pos hγ)
      have hlhs : γ ^ 2 * ((1 - γ) ^ 2 / (4 * γ ^ 2)) = ((1 - γ) / 2) ^ 2 := by
        field_simp [hγ.ne']
        ring
      linarith
    linarith
  have h2k_pos : 0 < 2 * |k| := by positivity
  have hus_gt : 2 * |k| < γ * (k ^ 2 + σ₀) + √(γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2) := by
    have hsum : 1 < γ * √σ₀ + √(γ ^ 2 * σ₀ + γ) := by linarith
    nlinarith
  nlinarith

private lemma symmPreCubic_of_symmCubic_of_abs_lt {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ k : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ : 0 < σ₀) (hcub : symmCubic N a γ σ₀ k = 0)
    (habs : |a + (N : ℝ) * k| < 1 / √γ) :
    k ≠ 0 ∧ k * a < 0 ∧ 0 ≤ k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀ := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [symmCubic_zero] at hcub
    exact ha ((mul_eq_zero.mp (by linarith : a * (γ * σ₀) = 0)).resolve_right
      (mul_pos hγ hσ).ne')
  set L : ℝ := k ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * k + σ₀
  set R : ℝ := γ ^ 2 * (k ^ 2 + σ₀) ^ 2 + 4 * γ * k ^ 2
  have hsq : (γ * L) ^ 2 = R := by
    have hid := symmPreCubic_sq_sub N a γ σ₀ k
    rw [hcub, mul_zero] at hid
    linarith
  have hγL_nn : 0 ≤ γ * L := by
    by_contra! hlt
    have hneg_sq : (-√R) ^ 2 = (γ * L) ^ 2 := by rw [neg_sq, Real.sq_sqrt (by positivity), hsq]
    have hγL_eq : γ * L = -√R := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hneg_sq with heq | heq <;> linarith [Real.sqrt_nonneg R]
    have hus : 2 * γ * k * (a + (N : ℝ) * k) = γ * (k ^ 2 + σ₀) + √R := by
      dsimp only [L] at hγL_eq
      linarith
    have hnn : 0 ≤ 2 * √γ * |k| := by positivity
    have hs_gt : 2 * √γ * |k| < √R := by
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have h2sq : (2 * √γ * |k|) ^ 2 = 4 * γ * k ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, sq_abs]
        ring
      nlinarith [sq_pos_of_pos (show 0 < γ * (k ^ 2 + σ₀) by positivity)]
    have h2γ_pos : 0 < 2 * γ := mul_pos two_pos hγ
    have hus_pos : 0 < γ * (k ^ 2 + σ₀) + √R := by positivity
    have habs_prod : 2 * γ * |k| * |a + (N : ℝ) * k| = γ * (k ^ 2 + σ₀) + √R := by
      have hmul := congrArg abs hus
      rw [abs_mul, abs_mul, abs_of_pos h2γ_pos, abs_of_pos hus_pos] at hmul
      exact hmul
    have h2γk_pos : 0 < 2 * γ * |k| := by positivity
    have hgt_inv : 1 / √γ < |a + (N : ℝ) * k| := by
      have hsqrt_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
      have h2k : 2 * √γ * |k| = (2 * γ * |k|) * (1 / √γ) := by
        field_simp [hsqrt_pos.ne']
        rw [Real.sq_sqrt hγ.le]
      rw [h2k] at hs_gt
      exact lt_of_mul_lt_mul_left
        (by linarith [show 0 < γ * (k ^ 2 + σ₀) by positivity] :
          (2 * γ * |k|) * (1 / √γ) < (2 * γ * |k|) * |a + (N : ℝ) * k|) h2γk_pos.le
    linarith
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right hγL_nn hγ
  have hrad : γ * L = √R := by rw [← hsq, Real.sqrt_sq hγL_nn]
  have hcl_eq := symmPreCubic_closedLoopGain_eq hγ hk hrad
  set D_pos : ℝ := γ * (k ^ 2 + σ₀) + √R
  have hD_pos : 0 < D_pos := by positivity
  have ha_eq : a = -((N : ℝ) + 2 / D_pos) * k := by field_simp [hD_pos.ne']; linarith
  have hka : k * a < 0 := by
    rw [ha_eq]
    have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    have hcoeff : 0 < (N : ℝ) + 2 / D_pos := by positivity
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    nlinarith
  exact ⟨hk, hka, hL⟩

private lemma existsUnique_symm_two_or_more {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    (∃! ks : ℝ, G.IsFNE (fun _ ↦ ks)) ∧
      ((1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀ → ∃! ks : ℝ, G.IsStableFNE (fun _ ↦ ks)) := by
  have hN_pos : 0 < N := by omega
  have hσ₀ : 0 < σ₀ := G.σ₀_pos_of_isSymmetric hN_pos hσ
  obtain ⟨kStar, ⟨hkStar_cub, hkStar_ka, hkStar_dom⟩, hkStar_uniq⟩ :=
    existsUnique_symmCubic_root_in_interval hN ha G.γ_pos hσ₀
  have hkStar_ne : kStar ≠ 0 := by rintro rfl; simp at hkStar_ka
  have hkStar_rad := (symmPreCubic_iff_symmCubic hN G.γ_pos hσ₀ hkStar_ne).mpr
    ⟨hkStar_cub, hkStar_dom⟩
  have hkStar_conv : |G.a + (N : ℝ) * kStar| < 1 / √G.γ :=
    abs_closedLoopGain_lt_inv_sqrt_of_symmPreCubic G.γ_pos hσ₀ hkStar_ne hkStar_rad
  have hkStar_fne : G.IsFNE (fun _ ↦ kStar) := by
    rw [G.isFNE_const_iff hN_pos hσ kStar]
    refine ⟨hkStar_conv, ?_⟩
    have hfoc := bestResponseFOC_const hN_pos G hσ kStar ⟨0, hN_pos⟩
    rw [bestResponseFOC_def, otherPolicySum_const hN_pos kStar ⟨0, hN_pos⟩,
      hσ ⟨0, hN_pos⟩] at hfoc
    linarith
  have hfne_uniq : ∃! ks : ℝ, G.IsFNE (fun _ ↦ ks) := by
    refine ⟨kStar, hkStar_fne, fun ks hks ↦ ?_⟩
    dsimp only at hks
    rw [G.isFNE_const_iff hN_pos hσ ks] at hks
    have hfoc := bestResponseFOC_const hN_pos G hσ ks ⟨0, hN_pos⟩
    rw [bestResponseFOC_def, otherPolicySum_const hN_pos ks ⟨0, hN_pos⟩, hσ ⟨0, hN_pos⟩] at hfoc
    have hcub : symmCubic N G.a G.γ σ₀ ks = 0 := by linarith [hks.2]
    obtain ⟨_, hka, hdom⟩ := symmPreCubic_of_symmCubic_of_abs_lt hN ha G.γ_pos hσ₀ hcub hks.1
    exact hkStar_uniq ks ⟨hcub, hka, hdom⟩
  refine ⟨hfne_uniq, fun hstab ↦ ?_⟩
  have hkStar_stab_abs : |G.a + (N : ℝ) * kStar| < 1 :=
    abs_closedLoopGain_lt_one_of_symmPreCubic G.γ_pos G.γ_le_one hstab hkStar_ne hkStar_rad
  have hkStar_stab : G.IsStableFNE (fun _ ↦ kStar) :=
    (G.isStableFNE_const_iff hN_pos hσ kStar).mpr ⟨hkStar_stab_abs, hkStar_cub⟩
  exact ⟨kStar, hkStar_stab, fun ks hks ↦
    hfne_uniq.unique ((G.isStableFNE_iff _).mp hks).1 hkStar_fne⟩

namespace DiscountedLQGame

variable {N : ℕ}

/-- Existence and uniqueness of the symmetric feedback Nash equilibrium for every symmetric
$N$-player discounted LQ game with $N \ge 1$ and $a \ne 0$. -/
theorem existsUnique_symm_isFNE (hN : 0 < N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    ∃! ks : ℝ, G.IsFNE (fun _ ↦ ks) := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hN1
  · exact (existsUnique_symm_one_player G hσ ha).1
  · exact (existsUnique_symm_two_or_more hN1 G hσ ha).1

/-- Existence and uniqueness of the symmetric stable feedback Nash equilibrium for every
symmetric $N$-player discounted LQ game with $N \ge 1$, $a \ne 0$, and
$\sigma_0 > (1 - \gamma)^2 / (4\gamma^2)$. -/
theorem existsUnique_symm_isStableFNE (hN : 0 < N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀) :
    ∃! ks : ℝ, G.IsStableFNE (fun _ ↦ ks) := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hN1
  · exact (existsUnique_symm_one_player G hσ ha).2 hstab
  · exact (existsUnique_symm_two_or_more hN1 G hσ ha).2 hstab

end DiscountedLQGame

/-! ### Repaired Cardano and real trigonometric Vieta closed form (`N ≥ 2`) -/

/-- Tschirnhaus shift parameter $U_N = (2N - 1)a / (N(N - 1))$ reducing `symmCubic` to depressed
cubic form. -/
def symmCubicU (N : ℕ) (a : ℝ) : ℝ :=
  (2 * (N : ℝ) - 1) * a / ((N : ℝ) * ((N : ℝ) - 1))

/-- Definitional identity for `symmCubicU`. -/
theorem symmCubicU_def (N : ℕ) (a : ℝ) :
    symmCubicU N a = (2 * (N : ℝ) - 1) * a / ((N : ℝ) * ((N : ℝ) - 1)) :=
  rfl

/-- Vanishing of `symmCubicU` at $a = 0$. -/
@[simp]
theorem symmCubicU_zero (N : ℕ) : symmCubicU N 0 = 0 := by
  rw [symmCubicU_def]
  ring

/-- Depressed-cubic parameter $p_N$ for the symmetric equilibrium cubic. -/
def symmCubicP (N : ℕ) (a γ σ₀ : ℝ) : ℝ :=
  -3 * (a ^ 2 * γ - (N : ℝ) * γ * σ₀ - 1) / ((N : ℝ) * ((N : ℝ) - 1) * γ) +
    ((2 * (N : ℝ) - 1) * a / ((N : ℝ) * ((N : ℝ) - 1))) ^ 2

/-- Definitional identity for `symmCubicP`. -/
theorem symmCubicP_def (N : ℕ) (a γ σ₀ : ℝ) :
    symmCubicP N a γ σ₀ =
      -3 * (a ^ 2 * γ - (N : ℝ) * γ * σ₀ - 1) / ((N : ℝ) * ((N : ℝ) - 1) * γ) +
        ((2 * (N : ℝ) - 1) * a / ((N : ℝ) * ((N : ℝ) - 1))) ^ 2 :=
  rfl

/-- Even symmetry of `symmCubicP` in $a$. -/
@[simp]
theorem symmCubicP_neg_a (N : ℕ) (a γ σ₀ : ℝ) :
    symmCubicP N (-a) γ σ₀ = symmCubicP N a γ σ₀ := by
  rw [symmCubicP_def, symmCubicP_def]
  ring

/-- Depressed-cubic constant parameter $q_N$ for the symmetric equilibrium cubic. -/
def symmCubicQ (N : ℕ) (a γ σ₀ : ℝ) : ℝ :=
  27 * a * σ₀ / ((N : ℝ) * ((N : ℝ) - 1)) +
    9 * (2 * (N : ℝ) - 1) * a * (a ^ 2 * γ - (N : ℝ) * γ * σ₀ - 1) /
      ((N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2 * γ) -
    2 * ((2 * (N : ℝ) - 1) * a / ((N : ℝ) * ((N : ℝ) - 1))) ^ 3

/-- Definitional identity for `symmCubicQ`. -/
theorem symmCubicQ_def (N : ℕ) (a γ σ₀ : ℝ) :
    symmCubicQ N a γ σ₀ =
      27 * a * σ₀ / ((N : ℝ) * ((N : ℝ) - 1)) +
        9 * (2 * (N : ℝ) - 1) * a * (a ^ 2 * γ - (N : ℝ) * γ * σ₀ - 1) /
          ((N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2 * γ) -
        2 * ((2 * (N : ℝ) - 1) * a / ((N : ℝ) * ((N : ℝ) - 1))) ^ 3 :=
  rfl

/-- Vanishing of `symmCubicQ` at $a = 0$. -/
@[simp]
theorem symmCubicQ_zero (N : ℕ) (γ σ₀ : ℝ) : symmCubicQ N 0 γ σ₀ = 0 := by
  rw [symmCubicQ_def]
  ring

private lemma symmCubicQ_neg_a (N : ℕ) (a γ σ₀ : ℝ) :
    symmCubicQ N (-a) γ σ₀ = -symmCubicQ N a γ σ₀ := by
  rw [symmCubicQ_def, symmCubicQ_def]
  ring

/-- Tschirnhaus reduction of `symmCubic` to the depressed cubic
$y^3 - 3 p_N y + q_N$ under $k = -(y + U_N) / 3$ for $N \ge 2$ and $\gamma \ne 0$. -/
theorem symmCubic_depressed_eq {N : ℕ} (hN : 2 ≤ N) (a γ σ₀ y : ℝ) (hγ : γ ≠ 0) :
    symmCubic N a γ σ₀ (-(y + symmCubicU N a) / 3) =
      -((N : ℝ) * ((N : ℝ) - 1) * γ / 27) *
        (y ^ 3 - 3 * symmCubicP N a γ σ₀ * y + symmCubicQ N a γ σ₀) := by
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [symmCubic_def, symmCubicU_def, symmCubicP_def, symmCubicQ_def]
  field_simp [hN0, hN1, hγ]
  ring

private lemma symmCubicP_pos {N : ℕ} (hN : 2 ≤ N) (a : ℝ) {γ σ₀ : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ₀) :
    0 < symmCubicP N a γ σ₀ := by
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hid : symmCubicP N a γ σ₀ =
      (3 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) * γ * σ₀ + 3 * (N : ℝ) * ((N : ℝ) - 1) +
        ((N : ℝ) * ((N : ℝ) - 1) + 1) * γ * a ^ 2) /
        ((N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2 * γ) := by
    rw [symmCubicP_def]
    field_simp [hN_pos.ne', hN1_pos.ne', hγ.ne']
    ring
  rw [hid]
  have h1 : 0 < 3 * (N : ℝ) * ((N : ℝ) - 1) := mul_pos (mul_pos (by norm_num) hN_pos) hN1_pos
  have h2 : 0 ≤ 3 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) * γ * σ₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hN1_pos.le)
      hγ.le) hσ.le
  have h3 : 0 ≤ ((N : ℝ) * ((N : ℝ) - 1) + 1) * γ * a ^ 2 :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hN_pos.le hN1_pos.le) zero_le_one) hγ.le)
      (sq_nonneg a)
  exact div_pos (by linarith) (mul_pos (mul_pos (sq_pos_of_pos hN_pos) (sq_pos_of_pos hN1_pos)) hγ)

private lemma depressed_cubic_discr_neg {P Q y₁ y₂ y₃ : ℝ} (hy12 : y₁ < y₂) (hy23 : y₂ < y₃)
    (h1 : y₁ ^ 3 - 3 * P * y₁ + Q = 0)
    (h2 : y₂ ^ 3 - 3 * P * y₂ + Q = 0)
    (h3 : y₃ ^ 3 - 3 * P * y₃ + Q = 0) :
    Q ^ 2 - 4 * P ^ 3 < 0 := by
  have hP_mul : (y₂ - y₁) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 - 3 * P) = 0 := by
    linear_combination h2 - h1
  have hsub_P : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 - 3 * P = 0 :=
    (mul_eq_zero.mp hP_mul).resolve_left (sub_ne_zero.mpr hy12.ne')
  have h3P : 3 * P - (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) = 0 := by linarith
  have hy3_mul : (y₃ - y₁) * (y₃ - y₂) * (y₃ + y₁ + y₂) = 0 := by
    linear_combination h3 - h1 - (y₃ - y₁) * hsub_P
  have hy3_eq : y₃ + y₁ + y₂ = 0 :=
    (mul_eq_zero.mp hy3_mul).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr (hy12.trans hy23).ne') (sub_ne_zero.mpr hy23.ne'))
  have hQ_eq : Q - y₁ * y₂ * (y₁ + y₂) = 0 := by linear_combination h1 + y₁ * h3P
  have hdiscr_id : 27 * (Q ^ 2 - 4 * P ^ 3) =
      -((y₁ - y₂) * (y₁ + 2 * y₂) * (2 * y₁ + y₂)) ^ 2 := by
    linear_combination (27 * Q + 27 * y₁ * y₂ * (y₁ + y₂)) * hQ_eq -
      (36 * P ^ 2 + 12 * P * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) +
        4 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) ^ 2) * h3P
  have hsq_pos : 0 < ((y₁ - y₂) * (y₁ + 2 * y₂) * (2 * y₁ + y₂)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hy12.ne) (by linarith))
      (by linarith))
  linarith

private lemma symmCubic_discr_neg_pos_a {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    symmCubicQ N a γ σ₀ ^ 2 - 4 * symmCubicP N a γ σ₀ ^ 3 < 0 := by
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  obtain ⟨r₁, r₂, r₃, hr₁_lt, hk_low_lt_r₂, hr₂_lt_0, hr₃_pos, hr₁_eq, hr₂_eq, hr₃_eq⟩ :=
    symmCubic_three_roots_pos_a hN ha hγ hσ
  set U : ℝ := symmCubicU N a
  set P : ℝ := symmCubicP N a γ σ₀
  set Q : ℝ := symmCubicQ N a γ σ₀
  have hpre : (N : ℝ) * ((N : ℝ) - 1) * γ / 27 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hγ.ne') (by norm_num)
  have hroot : ∀ r y : ℝ, symmCubic N a γ σ₀ r = 0 → y = -3 * r - U →
      y ^ 3 - 3 * P * y + Q = 0 := by
    intro r y hr hy
    have hk : -(y + U) / 3 = r := by rw [hy]; ring
    have h := symmCubic_depressed_eq hN a γ σ₀ y hγ.ne'
    rw [hk, hr] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr hpre)
  exact depressed_cubic_discr_neg (by linarith) (by linarith)
    (hroot r₃ (-3 * r₃ - U) hr₃_eq rfl)
    (hroot r₂ (-3 * r₂ - U) hr₂_eq rfl)
    (hroot r₁ (-3 * r₁ - U) hr₁_eq rfl)

/-- Positivity of $p_N$ and strict negativity of the depressed cubic discriminant
$q_N^2 - 4 p_N^3 < 0$ (casus irreducibilis) for all $N \ge 2$, $a \ne 0$, $\gamma > 0$,
and $\sigma_0 > 0$. -/
theorem symmCubicP_pos_and_discr_neg {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    0 < symmCubicP N a γ σ₀ ∧ symmCubicQ N a γ σ₀ ^ 2 - 4 * symmCubicP N a γ σ₀ ^ 3 < 0 := by
  refine ⟨symmCubicP_pos hN a hγ hσ, ?_⟩
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have h := symmCubic_discr_neg_pos_a hN (neg_pos.mpr ha_neg) hγ hσ
    rwa [symmCubicQ_neg_a, symmCubicP_neg_a, neg_sq] at h
  · exact symmCubic_discr_neg_pos_a hN ha_pos hγ hσ

/-- Real trigonometric Vieta closed-form expression for the symmetric equilibrium feedback gain
when $N \ge 2$. -/
def symmTrigGain (N : ℕ) (a γ σ₀ : ℝ) : ℝ :=
  -1 / 3 * (2 * √(symmCubicP N a γ σ₀) *
    Real.cos ((Real.arccos (-symmCubicQ N a γ σ₀ /
      (2 * √(symmCubicP N a γ σ₀ ^ 3))) - 2 * Real.pi) / 3) +
    symmCubicU N a)

/-- Definitional identity for `symmTrigGain`. -/
theorem symmTrigGain_def (N : ℕ) (a γ σ₀ : ℝ) :
    symmTrigGain N a γ σ₀ =
      -1 / 3 * (2 * √(symmCubicP N a γ σ₀) *
        Real.cos ((Real.arccos (-symmCubicQ N a γ σ₀ /
          (2 * √(symmCubicP N a γ σ₀ ^ 3))) - 2 * Real.pi) / 3) +
        symmCubicU N a) :=
  rfl

/-- Evaluation of `symmTrigGain` for zero players. -/
@[simp]
theorem symmTrigGain_zero_players (a γ σ₀ : ℝ) : symmTrigGain 0 a γ σ₀ = 0 := by
  simp [symmTrigGain_def, symmCubicP_def, symmCubicU_def]

/-- Primitive cube root of unity $\omega = -1/2 - (\sqrt{3}/2)i$ appearing in Cardano's root
selection. -/
def symmCardanoOmega : ℂ :=
  -1 / 2 - (√3 / 2 : ℝ) * Complex.I

/-- Definitional identity for `symmCardanoOmega`. -/
theorem symmCardanoOmega_def :
    symmCardanoOmega = -1 / 2 - (√3 / 2 : ℝ) * Complex.I :=
  rfl

/-- Real part of `symmCardanoOmega`. -/
@[simp]
theorem symmCardanoOmega_re : symmCardanoOmega.re = -1 / 2 := by
  simp [symmCardanoOmega_def]

/-- Imaginary part of `symmCardanoOmega`. -/
@[simp]
theorem symmCardanoOmega_im : symmCardanoOmega.im = -(√3 / 2) := by
  simp [symmCardanoOmega_def, sub_eq_add_neg]

/-- Repaired complex Cardano closed-form expression for the symmetric equilibrium feedback gain
when $N \ge 2$. -/
def symmCardanoGain (N : ℕ) (a γ σ₀ : ℝ) : ℂ :=
  let p := (symmCubicP N a γ σ₀ : ℂ);
  let q := (symmCubicQ N a γ σ₀ : ℂ);
  let u := (symmCubicU N a : ℂ);
  let disc := Complex.sqrt (q ^ 2 - 4 * p ^ 3);
  let s := ((-q + disc) / 2) ^ (1 / 3 : ℂ);
  -1 / 3 * (s * symmCardanoOmega + u + p / (s * symmCardanoOmega))

/-- Definitional identity for `symmCardanoGain`. -/
theorem symmCardanoGain_def (N : ℕ) (a γ σ₀ : ℝ) :
    symmCardanoGain N a γ σ₀ =
      (let p := (symmCubicP N a γ σ₀ : ℂ);
      let q := (symmCubicQ N a γ σ₀ : ℂ);
      let u := (symmCubicU N a : ℂ);
      let disc := Complex.sqrt (q ^ 2 - 4 * p ^ 3);
      let s := ((-q + disc) / 2) ^ (1 / 3 : ℂ);
      -1 / 3 * (s * symmCardanoOmega + u + p / (s * symmCardanoOmega))) :=
  rfl

/-- Evaluation of `symmCardanoGain` for zero players. -/
@[simp]
theorem symmCardanoGain_zero_players (a γ σ₀ : ℝ) : symmCardanoGain 0 a γ σ₀ = 0 := by
  simp [symmCardanoGain_def, symmCubicP_def, symmCubicQ_def, symmCubicU_def]

private lemma symmCardanoOmega_eq_exp :
    symmCardanoOmega = Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, symmCardanoOmega_def]
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

section ComplexOrderSec
open ComplexOrder

private lemma complex_sqrt_neg_of_pos {D : ℝ} (hD : 0 < D) :
    Complex.sqrt (-((D : ℝ) : ℂ)) = Complex.I * (√D : ℂ) := by
  have hnonneg : (0 : ℂ) ≤ ((D : ℝ) : ℂ) := Complex.zero_le_real.mpr hD.le
  rw [Complex.sqrt_neg_of_nonneg hnonneg, Complex.sqrt_of_nonneg hnonneg, Complex.ofReal_re]

end ComplexOrderSec

private lemma vieta_cos_bounds {P Q : ℝ} (hP : 0 < P) (hΔ : Q ^ 2 - 4 * P ^ 3 < 0) :
    let r := √P
    let c := -Q / (2 * r ^ 3)
    0 < r ∧ r ^ 2 = P ∧ √(P ^ 3) = r ^ 3 ∧ -1 < c ∧ c < 1 := by
  intro r c
  have hr : 0 < r := Real.sqrt_pos.mpr hP
  have hr2 : r ^ 2 = P := Real.sq_sqrt hP.le
  have hr3_eq : √(P ^ 3) = r ^ 3 := by
    rw [show P ^ 3 = (r ^ 3) ^ 2 by rw [← hr2]; ring, Real.sqrt_sq (pow_nonneg hr.le 3)]
  have hc2 : Q ^ 2 < (2 * r ^ 3) ^ 2 := by
    have hr6 : (2 * r ^ 3) ^ 2 = 4 * P ^ 3 := by rw [← hr2]; ring
    linarith
  have hden_pos : 0 < 2 * r ^ 3 := by positivity
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp ((sq_lt_sq.mp hc2).trans_eq (abs_of_pos hden_pos))
  exact ⟨hr, hr2, hr3_eq, (lt_div_iff₀ hden_pos).mpr (by linarith),
    (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Equivalence between the repaired complex Cardano closed form `symmCardanoGain` and the
real trigonometric Vieta closed form `symmTrigGain` in the casus irreducibilis regime ($N \ge 2$,
$a \ne 0$, $\gamma > 0$, $\sigma_0 > 0$). -/
theorem symmCardanoGain_eq_ofReal_symmTrigGain {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    symmCardanoGain N a γ σ₀ = (symmTrigGain N a γ σ₀ : ℂ) := by
  obtain ⟨hP, hΔ⟩ := symmCubicP_pos_and_discr_neg hN ha hγ hσ
  set P : ℝ := symmCubicP N a γ σ₀
  set Q : ℝ := symmCubicQ N a γ σ₀
  set U : ℝ := symmCubicU N a
  set D : ℝ := 4 * P ^ 3 - Q ^ 2
  have hD : 0 < D := by linarith
  obtain ⟨hr, hr2, hr3_eq, hneg_one_lt_c, hc_lt_one⟩ := vieta_cos_bounds hP hΔ
  set r : ℝ := √P
  set c : ℝ := -Q / (2 * r ^ 3)
  set θ : ℝ := Real.arccos c
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_lt_one
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hneg_one_lt_c
  have hcosθ : Real.cos θ = c := Real.cos_arccos hneg_one_lt_c.le hc_lt_one.le
  have hsinθ : Real.sin θ = √D / (2 * r ^ 3) := by
    rw [Real.sin_arccos]
    have h1mc : 1 - c ^ 2 = D / (2 * r ^ 3) ^ 2 := by
      dsimp only [c, D]
      have hr6 : (2 * r ^ 3) ^ 2 = 4 * P ^ 3 := by rw [← hr2]; ring
      field_simp [hr.ne']
      linarith
    rw [h1mc, Real.sqrt_div hD.le, Real.sqrt_sq (by positivity)]
  have hdisc : Complex.sqrt ((Q : ℂ) ^ 2 - 4 * (P : ℂ) ^ 3) = Complex.I * (√D : ℂ) := by
    rw [show (Q : ℂ) ^ 2 - 4 * (P : ℂ) ^ 3 = -((D : ℝ) : ℂ) by dsimp only [D]; push_cast; ring,
      complex_sqrt_neg_of_pos hD]
  set z₀ : ℂ := (r : ℂ) * Complex.exp (((θ / 3 : ℝ) : ℂ) * Complex.I)
  have hz₀_cube : z₀ ^ 3 = (-(Q : ℂ) + Complex.I * (√D : ℂ)) / 2 := by
    dsimp only [z₀]
    rw [mul_pow, ← Complex.exp_nat_mul,
      show (3 : ℕ) * (((θ / 3 : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcosθ, hsinθ]
    dsimp only [c]
    push_cast
    field_simp [hr.ne']
  have hz₀_arg : z₀.arg = θ / 3 := by
    dsimp only [z₀]
    rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs_eq : ((-(Q : ℂ) + Complex.sqrt ((Q : ℂ) ^ 2 - 4 * (P : ℂ) ^ 3)) / 2) ^ (1 / 3 : ℂ) =
      z₀ := by
    rw [hdisc, ← hz₀_cube, one_div]
    exact Complex.pow_cpow_ofNat_inv (x := z₀) (n := 3)
      (by rw [hz₀_arg]; linarith) (by rw [hz₀_arg]; linarith)
  set α : ℝ := (θ - 2 * Real.pi) / 3
  have homega_mul : z₀ * symmCardanoOmega = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    dsimp only [z₀]
    rw [symmCardanoOmega_eq_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp only [α]
    push_cast
    ring
  have hP_div : (P : ℂ) / (z₀ * symmCardanoOmega) =
      (r : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) := by
    rw [homega_mul, ← hr2, Complex.ofReal_pow, Complex.exp_neg]
    have hexp_ne : Complex.exp ((α : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hr_ne, hexp_ne]
  rw [symmCardanoGain_def]
  change -1 / 3 * ((((-(Q : ℂ) + Complex.sqrt ((Q : ℂ) ^ 2 - 4 * (P : ℂ) ^ 3)) / 2) ^
      (1 / 3 : ℂ)) * symmCardanoOmega + (U : ℂ) +
    (P : ℂ) / ((((-(Q : ℂ) + Complex.sqrt ((Q : ℂ) ^ 2 - 4 * (P : ℂ) ^ 3)) / 2) ^
      (1 / 3 : ℂ)) * symmCardanoOmega)) = _
  rw [hs_eq, hP_div, homega_mul]
  have hsum_cos : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) + (U : ℂ) +
      (r : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) =
      ((2 * r * Real.cos α + U : ℝ) : ℂ) := by
    have h2cos : Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I)) =
        2 * Complex.cos (α : ℂ) := by rw [Complex.two_cos, neg_mul]
    calc
      (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) + (U : ℂ) +
          (r : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))
        = (r : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I))) +
            (U : ℂ) := by ring
      _ = (r : ℂ) * (2 * Complex.cos (α : ℂ)) + (U : ℂ) := by rw [h2cos]
      _ = ((2 * r * Real.cos α + U : ℝ) : ℂ) := by
          rw [← Complex.ofReal_cos]; push_cast; ring
  rw [hsum_cos, symmTrigGain_def]
  dsimp only [α, θ, c, r, P, Q, U]
  rw [hr3_eq]
  push_cast
  ring

private lemma cos_three_mul_eq (x : ℝ) :
    4 * Real.cos x ^ 3 - 3 * Real.cos x = Real.cos (3 * x) := by
  rw [show 3 * x = 2 * x + x by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul,
    show 2 * Real.sin x * Real.cos x * Real.sin x = 2 * Real.sin x ^ 2 * Real.cos x by ring,
    Real.sin_sq]
  ring

private lemma middle_of_three_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha12 : a₁ < a₂) (ha23 : a₂ < a₃) (hb12 : b₁ < b₂) (hb23 : b₂ < b₃)
    (h1 : a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₃) (h2 : a₂ = b₁ ∨ a₂ = b₂ ∨ a₂ = b₃)
    (h3 : a₃ = b₁ ∨ a₃ = b₂ ∨ a₃ = b₃) : a₂ = b₂ := by
  rcases h2 with rfl | rfl | rfl
  · exfalso; rcases h1 with h1' | h1' | h1' <;> linarith
  · rfl
  · exfalso; rcases h3 with h3' | h3' | h3' <;> linarith

private lemma symmCubic_mid_root_dom_pos_a {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      symmCubic N a γ σ₀ r₁ = 0 ∧ symmCubic N a γ σ₀ r₂ = 0 ∧ symmCubic N a γ σ₀ r₃ = 0 ∧
      r₂ * a < 0 ∧ 0 ≤ r₂ ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * r₂ + σ₀ := by
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hM_pos : 0 < 2 * (N : ℝ) - 1 := by linarith
  obtain ⟨r₁, r₂, r₃, hr1, hr2, hr3, hr4, heq1, heq2, heq3⟩ :=
    symmCubic_three_roots_pos_a hN ha hγ hσ
  have hrad_nn : 0 ≤ (2 * (N : ℝ) - 1) * σ₀ + a ^ 2 := by positivity
  set Δ : ℝ := √((2 * (N : ℝ) - 1) * σ₀ + a ^ 2)
  have ha_lt_Δ : a < Δ := by
    rw [← Real.sqrt_sq ha.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)
  have hk_high_pos : 0 < (-a + Δ) / (2 * (N : ℝ) - 1) := div_pos (by linarith) hM_pos
  have hdom : 0 ≤ r₂ ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * r₂ + σ₀ := by
    rw [quad_root_factorization hN a σ₀ r₂ hrad_nn]
    have hpos : 0 < (2 * (N : ℝ) - 1) * (r₂ - (-a - Δ) / (2 * (N : ℝ) - 1)) *
        ((-a + Δ) / (2 * (N : ℝ) - 1) - r₂) :=
      mul_pos (mul_pos hM_pos (sub_pos.mpr hr2)) (sub_pos.mpr (hr3.trans hk_high_pos))
    linarith
  exact ⟨r₁, r₂, r₃, hr1.trans hr2, hr3.trans hr4, heq1, heq2, heq3,
    mul_neg_of_neg_of_pos hr3 ha, hdom⟩

private lemma symmCubic_three_roots_ne_zero {N : ℕ} (hN : 2 ≤ N) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ : 0 < σ₀) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      symmCubic N a γ σ₀ r₁ = 0 ∧ symmCubic N a γ σ₀ r₂ = 0 ∧ symmCubic N a γ σ₀ r₃ = 0 ∧
      r₂ * a < 0 ∧ 0 ≤ r₂ ^ 2 * (1 - 2 * (N : ℝ)) - 2 * a * r₂ + σ₀ := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · obtain ⟨s₁, s₂, s₃, hs12, hs23, heq1, heq2, heq3, hs2_ka, hs2_dom⟩ :=
      symmCubic_mid_root_dom_pos_a hN (neg_pos.mpr ha_neg) hγ hσ
    refine ⟨-s₃, -s₂, -s₁, by linarith, by linarith, ?_, ?_, ?_, by linarith, ?_⟩
    · rw [← neg_neg a, symmCubic_neg_a, heq3, neg_zero]
    · rw [← neg_neg a, symmCubic_neg_a, heq2, neg_zero]
    · rw [← neg_neg a, symmCubic_neg_a, heq1, neg_zero]
    · convert hs2_dom using 1; ring
  · exact symmCubic_mid_root_dom_pos_a hN ha_pos hγ hσ

namespace DiscountedLQGame

variable {N : ℕ}

/-- For every symmetric $N$-player discounted LQ game with $N \ge 2$, $a \ne 0$, and
$\sigma_0 > (1 - \gamma)^2 / (4\gamma^2)$, the real trigonometric Vieta closed form
`symmTrigGain N G.a G.γ σ₀` defines a symmetric stable feedback Nash equilibrium. -/
theorem isStableFNE_const_symmTrigGain (hN : 2 ≤ N) (G : DiscountedLQGame N) {σ₀ : ℝ}
    (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀) :
    G.IsStableFNE (fun _ ↦ symmTrigGain N G.a G.γ σ₀) := by
  have hN_pos : 0 < N := by omega
  have hσ₀ : 0 < σ₀ := G.σ₀_pos_of_isSymmetric hN_pos hσ
  obtain ⟨hP, hΔ⟩ := symmCubicP_pos_and_discr_neg hN ha G.γ_pos hσ₀
  set P : ℝ := symmCubicP N G.a G.γ σ₀
  set Q : ℝ := symmCubicQ N G.a G.γ σ₀
  set U : ℝ := symmCubicU N G.a
  obtain ⟨hr, hr2, hr3_eq, hneg_one_lt_c, hc_lt_one⟩ := vieta_cos_bounds hP hΔ
  set r : ℝ := √P
  set c : ℝ := -Q / (2 * r ^ 3)
  set θ : ℝ := Real.arccos c
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_lt_one
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hneg_one_lt_c
  have hcosθ : Real.cos θ = c := Real.cos_arccos hneg_one_lt_c.le hc_lt_one.le
  set α₁ : ℝ := (θ + 2 * Real.pi) / 3
  set α₂ : ℝ := (θ - 2 * Real.pi) / 3
  set α₃ : ℝ := θ / 3
  have hcos_α₂ : Real.cos α₂ = Real.cos ((2 * Real.pi - θ) / 3) := by
    rw [← Real.cos_neg]; congr 1; dsimp only [α₂]; ring
  have hmem1 : α₁ ∈ Set.Icc 0 Real.pi := by simp only [Set.mem_Icc, α₁]; constructor <;> linarith
  have hmem2 : (2 * Real.pi - θ) / 3 ∈ Set.Icc 0 Real.pi := by
    simp only [Set.mem_Icc]; constructor <;> linarith
  have hmem3 : α₃ ∈ Set.Icc 0 Real.pi := by simp only [Set.mem_Icc, α₃]; constructor <;> linarith
  have hcos_ord1 : Real.cos α₁ < Real.cos α₂ := by
    rw [hcos_α₂]; exact Real.strictAntiOn_cos hmem2 hmem1 (by dsimp only [α₁]; linarith)
  have hcos_ord2 : Real.cos α₂ < Real.cos α₃ := by
    rw [hcos_α₂]; exact Real.strictAntiOn_cos hmem3 hmem2 (by dsimp only [α₃]; linarith)
  set y₁ : ℝ := 2 * r * Real.cos α₁
  set y₂ : ℝ := 2 * r * Real.cos α₂
  set y₃ : ℝ := 2 * r * Real.cos α₃
  have hvieta : ∀ α : ℝ, Real.cos (3 * α) = c →
      (2 * r * Real.cos α) ^ 3 - 3 * P * (2 * r * Real.cos α) + Q = 0 := by
    intro α hcos3
    have hid : (2 * r * Real.cos α) ^ 3 - 3 * P * (2 * r * Real.cos α) + Q =
        2 * r ^ 3 * (4 * Real.cos α ^ 3 - 3 * Real.cos α) + Q := by rw [← hr2]; ring
    rw [hid, cos_three_mul_eq, hcos3]
    dsimp only [c]; field_simp [hr.ne']; ring
  have hy1_root : y₁ ^ 3 - 3 * P * y₁ + Q = 0 := hvieta α₁ (by
    rw [show 3 * α₁ = θ + 2 * Real.pi by dsimp only [α₁]; ring, Real.cos_add_two_pi, hcosθ])
  have hy2_root : y₂ ^ 3 - 3 * P * y₂ + Q = 0 := hvieta α₂ (by
    rw [show 3 * α₂ = θ - 2 * Real.pi by dsimp only [α₂]; ring, Real.cos_sub_two_pi, hcosθ])
  have hy3_root : y₃ ^ 3 - 3 * P * y₃ + Q = 0 := hvieta α₃ (by
    rw [show 3 * α₃ = θ by dsimp only [α₃]; ring, hcosθ])
  set k₁ : ℝ := -(y₃ + U) / 3
  set k₂ : ℝ := -(y₂ + U) / 3
  set k₃ : ℝ := -(y₁ + U) / 3
  have hk12 : k₁ < k₂ := by
    have hy23 : y₂ < y₃ := mul_lt_mul_of_pos_left hcos_ord2 (by positivity)
    dsimp only [k₁, k₂]; linarith
  have hk23 : k₂ < k₃ := by
    have hy12 : y₁ < y₂ := mul_lt_mul_of_pos_left hcos_ord1 (by positivity)
    dsimp only [k₂, k₃]; linarith
  have hk1_cub : symmCubic N G.a G.γ σ₀ k₁ = 0 := by
    rw [symmCubic_depressed_eq hN G.a G.γ σ₀ y₃ G.γ_ne_zero, hy3_root, mul_zero]
  have hk2_cub : symmCubic N G.a G.γ σ₀ k₂ = 0 := by
    rw [symmCubic_depressed_eq hN G.a G.γ σ₀ y₂ G.γ_ne_zero, hy2_root, mul_zero]
  have hk3_cub : symmCubic N G.a G.γ σ₀ k₃ = 0 := by
    rw [symmCubic_depressed_eq hN G.a G.γ σ₀ y₁ G.γ_ne_zero, hy1_root, mul_zero]
  obtain ⟨r₁, r₂, r₃, hr12, hr23, hr1_cub, hr2_cub, hr3_cub, hr2_ka, hr2_dom⟩ :=
    symmCubic_three_roots_ne_zero hN ha G.γ_pos hσ₀
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hc₃ : (N : ℝ) * ((N : ℝ) - 1) * G.γ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) G.γ_ne_zero
  simp only [symmCubic_def] at hk1_cub hk2_cub hk3_cub hr1_cub hr2_cub hr3_cub
  have hmem : ∀ k : ℝ, (N : ℝ) * ((N : ℝ) - 1) * G.γ * k ^ 3 +
      (2 * (N : ℝ) - 1) * G.a * G.γ * k ^ 2 +
      (-(N : ℝ) * G.γ * σ₀ + G.a ^ 2 * G.γ - 1) * k - G.a * G.γ * σ₀ = 0 →
      k = r₁ ∨ k = r₂ ∨ k = r₃ := fun k hk ↦
    cubic_at_most_three_roots hc₃ hr12.ne (hr12.trans hr23).ne hr23.ne
      hr1_cub hr2_cub hr3_cub hk
  have hk2_eq_r₂ : k₂ = r₂ :=
    middle_of_three_eq hk12 hk23 hr12 hr23 (hmem k₁ hk1_cub) (hmem k₂ hk2_cub) (hmem k₃ hk3_cub)
  have htrig_eq_k₂ : symmTrigGain N G.a G.γ σ₀ = k₂ := by
    rw [symmTrigGain_def]; dsimp only [k₂, y₂, α₂, θ, c, r, P, Q, U]; rw [hr3_eq]; ring
  rw [htrig_eq_k₂, hk2_eq_r₂]
  have hr₂_ne : r₂ ≠ 0 := by rintro rfl; simp at hr2_ka
  have hr₂_rad := (symmPreCubic_iff_symmCubic hN G.γ_pos hσ₀ hr₂_ne).mpr
    ⟨by simpa [symmCubic_def] using hr2_cub, hr2_dom⟩
  have hr₂_stab := abs_closedLoopGain_lt_one_of_symmPreCubic G.γ_pos G.γ_le_one hstab hr₂_ne hr₂_rad
  exact (G.isStableFNE_const_iff hN_pos hσ r₂).mpr
    ⟨hr₂_stab, by simpa [symmCubic_def] using hr2_cub⟩

end DiscountedLQGame

/-! ### Source erratum counterexample for the printed Cardano formula -/

/-- The printed complex Cardano expression for the symmetric feedback gain $k_\mathrm{s}$ in the
source preprint (`arXiv:2606.13087v1`), using $N^2 + N$ denominators and $2Na + a$ numerators. -/
def paperPrintedSymmGain (N : ℕ) (a γ σ₀ : ℝ) : ℂ :=
  let p_N : ℂ := -3 * ((N : ℂ) * γ * σ₀ + a ^ 2 * γ - 1) / ((N : ℂ) ^ 2 * γ + N * γ) +
    (2 * (N : ℂ) * a + a) ^ 2 / ((N : ℂ) ^ 2 + N) ^ 2;
  let q_N : ℂ := -27 * a * σ₀ / ((N : ℂ) ^ 2 + N) -
    9 * (2 * (N : ℂ) * a + a) * ((N : ℂ) * γ * σ₀ + a ^ 2 * γ - 1) /
      (((N : ℂ) ^ 2 + N) * ((N : ℂ) ^ 2 * γ + N * γ)) +
    2 * (2 * (N : ℂ) * a + a) ^ 3 / ((N : ℂ) ^ 2 + N) ^ 3;
  let Δ_N : ℂ := Complex.sqrt (4 * p_N ^ 3 + q_N ^ 2);
  let S_N : ℂ := ((-q_N + Δ_N) / 2) ^ (1 / 3 : ℂ);
  let U_N : ℂ := (2 * (N : ℂ) * a + a) / ((N : ℂ) ^ 2 + N);
  -1 / 3 * (S_N * symmCardanoOmega + U_N + p_N / (S_N * symmCardanoOmega))

/-- Definitional identity for `paperPrintedSymmGain`. -/
theorem paperPrintedSymmGain_def (N : ℕ) (a γ σ₀ : ℝ) :
    paperPrintedSymmGain N a γ σ₀ =
      (let p_N : ℂ := -3 * ((N : ℂ) * γ * σ₀ + a ^ 2 * γ - 1) / ((N : ℂ) ^ 2 * γ + N * γ) +
        (2 * (N : ℂ) * a + a) ^ 2 / ((N : ℂ) ^ 2 + N) ^ 2;
      let q_N : ℂ := -27 * a * σ₀ / ((N : ℂ) ^ 2 + N) -
        9 * (2 * (N : ℂ) * a + a) * ((N : ℂ) * γ * σ₀ + a ^ 2 * γ - 1) /
          (((N : ℂ) ^ 2 + N) * ((N : ℂ) ^ 2 * γ + N * γ)) +
        2 * (2 * (N : ℂ) * a + a) ^ 3 / ((N : ℂ) ^ 2 + N) ^ 3;
      let Δ_N : ℂ := Complex.sqrt (4 * p_N ^ 3 + q_N ^ 2);
      let S_N : ℂ := ((-q_N + Δ_N) / 2) ^ (1 / 3 : ℂ);
      let U_N : ℂ := (2 * (N : ℂ) * a + a) / ((N : ℂ) ^ 2 + N);
      -1 / 3 * (S_N * symmCardanoOmega + U_N + p_N / (S_N * symmCardanoOmega))) :=
  rfl

/-- Evaluation of `paperPrintedSymmGain` for zero players. -/
@[simp]
theorem paperPrintedSymmGain_zero_players (a γ σ₀ : ℝ) :
    paperPrintedSymmGain 0 a γ σ₀ = 0 := by
  simp [paperPrintedSymmGain_def]

section PrintedCounterexample
open ComplexOrder

/-- Counterexample showing that `paperPrintedSymmGain` evaluates to a non-real complex number at
the valid symmetric discounted LQ game $(N, a, \gamma, \sigma_0) = (3, 2, 1, 1)$. -/
theorem paperPrintedSymmGain_counterexample :
    (paperPrintedSymmGain 3 2 1 1).im ≠ 0 ∧
      ∀ k : ℝ, (k : ℂ) ≠ paperPrintedSymmGain 3 2 1 1 := by
  have hp : (-3 * (((3 : ℕ) : ℂ) * (1 : ℝ) * (1 : ℝ) + (2 : ℝ) ^ 2 * (1 : ℝ) - 1) /
      (((3 : ℕ) : ℂ) ^ 2 * (1 : ℝ) + (3 : ℕ) * (1 : ℝ)) +
      (2 * ((3 : ℕ) : ℂ) * (2 : ℝ) + (2 : ℝ)) ^ 2 / (((3 : ℕ) : ℂ) ^ 2 + (3 : ℕ)) ^ 2) =
      ((-5 / 36 : ℝ) : ℂ) := by push_cast; norm_num
  have hq : (-27 * (2 : ℝ) * (1 : ℝ) / (((3 : ℕ) : ℂ) ^ 2 + (3 : ℕ)) -
      9 * (2 * ((3 : ℕ) : ℂ) * (2 : ℝ) + (2 : ℝ)) *
        (((3 : ℕ) : ℂ) * (1 : ℝ) * (1 : ℝ) + (2 : ℝ) ^ 2 * (1 : ℝ) - 1) /
        ((((3 : ℕ) : ℂ) ^ 2 + (3 : ℕ)) * (((3 : ℕ) : ℂ) ^ 2 * (1 : ℝ) + (3 : ℕ) * (1 : ℝ))) +
      2 * (2 * ((3 : ℕ) : ℂ) * (2 : ℝ) + (2 : ℝ)) ^ 3 / (((3 : ℕ) : ℂ) ^ 2 + (3 : ℕ)) ^ 3) =
      ((-355 / 54 : ℝ) : ℂ) := by push_cast; norm_num
  have hu : (2 * ((3 : ℕ) : ℂ) * (2 : ℝ) + (2 : ℝ)) / (((3 : ℕ) : ℂ) ^ 2 + (3 : ℕ)) =
      ((7 / 6 : ℝ) : ℂ) := by push_cast; norm_num
  have hdisc_val : 4 * ((-5 / 36 : ℝ) : ℂ) ^ 3 + ((-355 / 54 : ℝ) : ℂ) ^ 2 =
      ((503975 / 11664 : ℝ) : ℂ) := by push_cast; norm_num
  have hdisc_sqrt : Complex.sqrt ((503975 / 11664 : ℝ) : ℂ) = (√(503975 / 11664) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num)), Complex.ofReal_re]
  set x : ℝ := (355 / 54 + √(503975 / 11664)) / 2
  have hx_pos : 0 < x := by positivity
  have hs_base : (-((-355 / 54 : ℝ) : ℂ) + (√(503975 / 11664) : ℂ)) / 2 = (x : ℂ) := by
    dsimp only [x]; push_cast; ring
  have hs_cpow : ((x : ℂ)) ^ (1 / 3 : ℂ) = ((x ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx_pos.le,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx_pos]
  set s : ℝ := x ^ (1 / 3 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hx_pos (1 / 3)
  have homega_inv : (1 : ℂ) / symmCardanoOmega = -1 / 2 + (√3 / 2 : ℝ) * Complex.I := by
    rw [symmCardanoOmega_def, div_eq_iff (by
      intro h0; have him := congrArg Complex.im h0; simp [sub_eq_add_neg] at him),
      Complex.ext_iff]
    constructor
    · simp [sub_eq_add_neg]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · simp [sub_eq_add_neg]; ring
  have him_val : (paperPrintedSymmGain 3 2 1 1).im = (√3 / 6) * (s + 5 / (36 * s)) := by
    rw [paperPrintedSymmGain_def]; dsimp only
    rw [hp, hq, hu, hdisc_val, hdisc_sqrt, hs_base, hs_cpow]
    have hterm : ((-5 / 36 : ℝ) : ℂ) / (((x ^ (1 / 3 : ℝ) : ℝ) : ℂ) * symmCardanoOmega) =
        ((-5 / (36 * s) : ℝ) : ℂ) * (1 / symmCardanoOmega) := by
      dsimp only [s]; push_cast; ring
    rw [hterm, homega_inv]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.mul_im, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re, Complex.add_im,
      Complex.ofReal_re, symmCardanoOmega_im, mul_neg, Complex.ofReal_im, symmCardanoOmega_re,
      zero_mul, add_zero, Complex.div_ofNat_im, Complex.im_ofNat, zero_div, Complex.neg_im,
      Complex.one_im, neg_zero, Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_add,
      Complex.add_re, Complex.mul_re, sub_self, sub_zero, Complex.re_ofNat]
    have h1 : (-5 / (36 * (s : ℂ))) = ((-5 / (36 * s) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him_ne : (paperPrintedSymmGain 3 2 1 1).im ≠ 0 := by rw [him_val]; positivity
  refine ⟨him_ne, fun k hk ↦ ?_⟩
  have him0 := congrArg Complex.im hk
  rw [Complex.ofReal_im] at him0
  exact him_ne him0.symm

end PrintedCounterexample

export DiscountedLQGame (IsSymmetric isSymmetric_def isSymmetric_iff
  IsUniformStageWeights isUniformStageWeights_def isUniformStageWeights_iff
  isPermInvariant_valueFun isFNE_const_iff existsUnique_symm_isFNE existsUnique_symm_isStableFNE
  isStableFNE_const_symmTrigGain)

end Papers.arxiv_2606_13087
