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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# General-Setting Feedback Nash Equilibrium Characterization

This module formalizes the general-setting geometric and parametric characterization of feedback
Nash equilibria (FNE) for scalar discounted $N$-player linear-quadratic games:

1. **Best-response root factorization**: `branchHMinus`, `branchHPlus`, and
   `bestResponseFOC_eq_factorization` expressing $f_i(k_i, k_{-i})$ in terms of
   $S_{-i} - h_i^-(k_i)$ and $S_{-i} - h_i^+(k_i)$.
2. **Closed-loop branch bounds and stability selection**: closed-loop branch identities
   (`add_branchHPlus_eq`, `add_branchHMinus_eq`, `add_branchHMinus_eq_neg_div`), instability of
   $h_i^+$ (`one_div_sqrt_lt_abs_add_branchHPlus`, `one_lt_abs_add_branchHPlus`), tight closed-loop
   gain bounds on $h_i^-$ (`abs_add_branchHMinus_le`, `add_branchHMinus_neg_sqrt`), square-root
   helpers (`sqrt_add_inv_sub_sqrt_pos`, `sqrt_add_inv_sub_sqrt_lt_one_iff`,
   `strictAntiOn_sqrt_add_inv_sub_sqrt`), equilibrium branch selection
   (`otherPolicySum_eq_branchHMinus_of_isFNE`, `otherPolicySum_eq_branchHMinus_of_isStableFNE`,
   `isStableFNE_of_otherPolicySum_eq_branchHMinus`), and `HasStabilizingWeights`
   (`isStableFNE_of_isFNE_of_hasStabilizingWeights`).
3. **Optimal aggregate system and hyperbolic parameterization**: `maxSigma`,
   `isFNE_iff_branchHMinus_system`, `hyperbolicDiscr`, `hyperbolicRoot`,
   `hyperbolicDiscr_nonneg_iff`, `hyperbolicRoot_mul`, `branchHMinus_add_eq_iff_hyperbolicRoot`,
   `canonAggregateMap`, `exists_canonAggregateMap_eq_of_isFNE`, and `isFNE_of_canonAggregateMap_eq`.
4. **Inline quadratic discrepancy witness**: `line189PrintedQuadratic_ne_zero_witness` exhibits a
   two-player stable FNE where the inline quadratic missing $\gamma$ on $(S^\star + a)^2$
   evaluates to $1/20 \ne 0$, whereas the corrected quadratic vanishes.

## Main declarations

- `branchHMinus`, `branchHMinus_def`, `branchHMinus_zero`, `branchHPlus`, `branchHPlus_def`,
  `branchHPlus_zero`, `bestResponseFOC_eq_factorization`, `add_branchHPlus_eq`,
  `add_branchHMinus_eq`, `add_branchHMinus_eq_neg_div`, `one_div_sqrt_lt_abs_add_branchHPlus`,
  `one_lt_abs_add_branchHPlus`, `abs_add_branchHMinus_le`, `add_branchHMinus_neg_sqrt`,
  `sqrt_add_inv_sub_sqrt_pos`, `sqrt_add_inv_sub_sqrt_lt_one_iff`,
  `strictAntiOn_sqrt_add_inv_sub_sqrt`.
- `otherPolicySum_eq_branchHMinus_of_isFNE`, `otherPolicySum_eq_branchHMinus_of_isStableFNE`,
  `isStableFNE_of_otherPolicySum_eq_branchHMinus`, `HasStabilizingWeights`,
  `hasStabilizingWeights_def`, `hasStabilizingWeights_iff`, `not_hasStabilizingWeights_zero`,
  `isStableFNE_of_isFNE_of_hasStabilizingWeights`, `maxSigma`, `maxSigma_def`, `maxSigma_one`,
  `le_maxSigma`, `exists_eq_maxSigma`, `maxSigma_pos`, `isFNE_iff_branchHMinus_system`.
- `hyperbolicDiscr`, `hyperbolicDiscr_def`, `hyperbolicDiscr_neg_a`, `hyperbolicRoot`,
  `hyperbolicRoot_def`, `hyperbolicRoot_neg_a`, `hyperbolicDiscr_nonneg_iff_or`,
  `hyperbolicDiscr_nonneg_of_abs_le`, `hyperbolicDiscr_nonneg_iff`, `hyperbolicRoot_mul`,
  `branchHMinus_add_eq_iff_hyperbolicRoot`, `canonAggregateMap`, `canonAggregateMap_def`,
  `canonAggregateMap_zero`, `canonAggregateMap_neg_a`, `exists_canonAggregateMap_eq_of_isFNE`,
  `isFNE_of_canonAggregateMap_eq`, `line189PrintedQuadratic_ne_zero_witness`.

## Source correspondence

Anchored to Section 3 of
`LQ_N_player.tex` (`arXiv:2606.13087v1`):

- Lemma (`\ref{lemma:factorization_sys}`), Eq. (`\ref{eq:roots}`): `branchHMinus`, `branchHPlus`,
  `bestResponseFOC_eq_factorization`.
- Proposition (`\ref{prop:ONLY_ONE_ROOT}`), Eqs. (`\ref{eq:nec_cond}`)--(`\ref{eq:suff_cond}`):
  `otherPolicySum_eq_branchHMinus_of_isFNE`, `otherPolicySum_eq_branchHMinus_of_isStableFNE`,
  `isStableFNE_of_otherPolicySum_eq_branchHMinus`, `HasStabilizingWeights`,
  `isStableFNE_of_isFNE_of_hasStabilizingWeights`.
- Proposition (`Optimal problem statement`), Eqs. (`\ref{eq:optimal_system_1}`)--
  (`\ref{eq:optimal_system_2}`): `maxSigma`, `isFNE_iff_branchHMinus_system`.
- Hyperbolic parameterization and Algorithm (`\ref{alg:code}`), Eqs. (`\ref{eq:FNE_charact}`)--
  (`\ref{eq:canon_S}`): `hyperbolicDiscr`, `hyperbolicRoot`, `hyperbolicDiscr_nonneg_iff`,
  `hyperbolicRoot_mul`, `branchHMinus_add_eq_iff_hyperbolicRoot`, `canonAggregateMap`,
  `exists_canonAggregateMap_eq_of_isFNE`, `isFNE_of_canonAggregateMap_eq`.

## Formalization Notes

- **Line 189 inline quadratic typo**: In the prose preceding Eq. (`\ref{eq:FNE_charact}`),
  squaring $h_i^-(k_i) + k_i = S^\star$ is printed as
  $\gamma k_i^2 (S^\star + a) + k_i (1 - (S^\star + a)^2) + \gamma \sigma_i (S^\star + a) = 0$,
  omitting the factor $\gamma$ in front of $(S^\star + a)^2$. Eq. (`\ref{eq:FNE_charact}`) uses
  the correct coefficient $1 - \gamma(S^\star + a)^2$. `line189PrintedQuadratic_ne_zero_witness`
  exhibits a two-player stable FNE where the printed expression equals $1/20 \ne 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13087

/-! ### Auxiliary square-root inequalities -/

section SqrtHelpers

private lemma sqrt_add_inv_sub_sqrt_mul_add {γ σ₀ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    (√(σ₀ + 1 / γ) - √σ₀) * (√(σ₀ + 1 / γ) + √σ₀) = 1 / γ := by
  have ha : (√(σ₀ + 1 / γ)) ^ 2 = σ₀ + 1 / γ := Real.sq_sqrt (by positivity)
  have hb : (√σ₀) ^ 2 = σ₀ := Real.sq_sqrt hσ₀.le
  linear_combination ha - hb

private lemma inv_sqrt_lt_sqrt_add_inv {γ σ₀ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    1 / √γ < √(σ₀ + 1 / γ) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [one_div_pow, Real.sq_sqrt hγ.le]
  exact lt_add_of_pos_left (1 / γ) hσ₀

private lemma sqrt_add_inv_sub_sqrt_lt_inv_sqrt {γ σ₀ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    √(σ₀ + 1 / γ) - √σ₀ < 1 / √γ := by
  have hsum_pos : 0 < √(σ₀ + 1 / γ) + √σ₀ := by positivity
  have hsqrt_γ : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hlt : 1 / √γ < √(σ₀ + 1 / γ) + √σ₀ := by
    linarith [inv_sqrt_lt_sqrt_add_inv hγ hσ₀, Real.sqrt_pos.mpr hσ₀]
  have hdiv := div_lt_div_of_pos_left (one_div_pos.mpr hγ) (one_div_pos.mpr hsqrt_γ) hlt
  have hL : √(σ₀ + 1 / γ) - √σ₀ = (1 / γ) / (√(σ₀ + 1 / γ) + √σ₀) := by
    rw [eq_div_iff hsum_pos.ne', sqrt_add_inv_sub_sqrt_mul_add hγ hσ₀]
  have hR : (1 / γ) / (1 / √γ) = 1 / √γ := by
    rw [div_eq_div_iff (one_div_ne_zero hsqrt_γ.ne') hsqrt_γ.ne', one_mul]
    calc
      1 / γ * √γ = 1 / (√γ * √γ) * √γ := by rw [Real.mul_self_sqrt hγ.le]
      _ = 1 / √γ := by field_simp
  rw [hR] at hdiv
  rwa [hL]

private lemma mul_sq_lt_one_of_abs_lt_inv_sqrt {γ x : ℝ} (hγ : 0 < γ) (hx : |x| < 1 / √γ) :
    γ * x ^ 2 < 1 := by
  have hsqrt : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hprod : 0 ≤ √γ * |x| := mul_nonneg hsqrt.le (abs_nonneg x)
  rw [show γ * x ^ 2 = (√γ * |x|) ^ 2 by rw [mul_pow, Real.sq_sqrt hγ.le, sq_abs]]
  have hlt1 : √γ * |x| < 1 := (lt_div_iff₀' hsqrt).mp hx
  nlinarith

/-- For $\gamma > 0$ and $\sigma_0 > 0$, $\sqrt{\sigma_0 + 1 / \gamma} - \sqrt{\sigma_0} > 0$. -/
theorem sqrt_add_inv_sub_sqrt_pos {γ σ₀ : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    0 < √(σ₀ + 1 / γ) - √σ₀ :=
  sub_pos.mpr (Real.sqrt_lt_sqrt hσ₀.le (lt_add_of_pos_right σ₀ (one_div_pos.mpr hγ)))

/-- For $\gamma \in (0, 1]$ and $\sigma_0 > 0$, $\sqrt{\sigma_0 + 1 / \gamma} - \sqrt{\sigma_0} < 1$
holds if and only if $(1 - \gamma)^2 / (4 \gamma^2) < \sigma_0$. -/
theorem sqrt_add_inv_sub_sqrt_lt_one_iff {γ σ₀ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hσ₀ : 0 < σ₀) :
    √(σ₀ + 1 / γ) - √σ₀ < 1 ↔ (1 - γ) ^ 2 / (4 * γ ^ 2) < σ₀ := by
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  have hs : (√σ₀) ^ 2 = σ₀ := Real.sq_sqrt hσ₀.le
  rw [show (1 + √σ₀) ^ 2 = 1 + 2 * √σ₀ + σ₀ by linear_combination hs]
  have hlin : σ₀ + 1 / γ < 1 + 2 * √σ₀ + σ₀ ↔ (1 - γ) / γ < 2 * √σ₀ := by
    have hdiff : (1 + 2 * √σ₀ + σ₀) - (σ₀ + 1 / γ) = 2 * √σ₀ - (1 - γ) / γ := by
      field_simp; ring
    constructor <;> intro h <;> linarith
  rw [hlin]
  have hnonneg : 0 ≤ (1 - γ) / γ := div_nonneg (sub_nonneg.mpr hγ1) hγ.le
  have h2nonneg : 0 ≤ 2 * √σ₀ := by positivity
  have hsq_iff : (1 - γ) / γ < 2 * √σ₀ ↔ ((1 - γ) / γ) ^ 2 < (2 * √σ₀) ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hnonneg, abs_of_nonneg h2nonneg]
  rw [hsq_iff, show ((1 - γ) / γ) ^ 2 = (1 - γ) ^ 2 / γ ^ 2 by ring,
    show (2 * √σ₀) ^ 2 = 4 * σ₀ by linear_combination 4 * hs,
    div_lt_iff₀ (sq_pos_of_pos hγ), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- For every $\gamma > 0$, $\sigma_0 \mapsto \sqrt{\sigma_0 + 1 / \gamma} - \sqrt{\sigma_0}$ is
strictly antitone on $(0, \infty)$. -/
theorem strictAntiOn_sqrt_add_inv_sub_sqrt {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (fun σ₀ : ℝ ↦ √(σ₀ + 1 / γ) - √σ₀) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hsum_lt : √(x + 1 / γ) + √x < √(y + 1 / γ) + √y := by
    have h1 : √(x + 1 / γ) < √(y + 1 / γ) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h2 : √x < √y := Real.sqrt_lt_sqrt hx0.le hxy
    linarith
  have hsum_x : 0 < √(x + 1 / γ) + √x := by positivity
  have hsum_y : 0 < √(y + 1 / γ) + √y := by positivity
  have hx_eq : √(x + 1 / γ) - √x = (1 / γ) / (√(x + 1 / γ) + √x) := by
    rw [eq_div_iff hsum_x.ne', sqrt_add_inv_sub_sqrt_mul_add hγ hx0]
  have hy_eq : √(y + 1 / γ) - √y = (1 / γ) / (√(y + 1 / γ) + √y) := by
    rw [eq_div_iff hsum_y.ne', sqrt_add_inv_sub_sqrt_mul_add hγ hy0]
  dsimp only
  rw [hx_eq, hy_eq]
  exact div_lt_div_of_pos_left (one_div_pos.mpr hγ) hsum_x hsum_lt

end SqrtHelpers

namespace DiscountedLQGame

variable {N : ℕ}

/-! ### Best-response root factorization and branch identities -/

/-- Lower best-response root branch $h_i^-(k_i)$ solving $f_i(k_i, k_{-i}) = 0$ for $S_{-i}$
when $k_i \ne 0$. -/
def branchHMinus (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) : ℝ :=
  (G.σ i - ki * (2 * G.a + ki)) / (2 * ki) -
    √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) / (2 * G.γ * ki)

/-- Definitional identity for `DiscountedLQGame.branchHMinus`. -/
theorem branchHMinus_def (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) :
    G.branchHMinus i ki = (G.σ i - ki * (2 * G.a + ki)) / (2 * ki) -
      √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) / (2 * G.γ * ki) := rfl

/-- At `ki = 0`, `DiscountedLQGame.branchHMinus` evaluates to `0` by totalized division. -/
@[simp]
lemma branchHMinus_zero (G : DiscountedLQGame N) (i : Fin N) :
    G.branchHMinus i 0 = 0 := by simp [branchHMinus_def]

/-- Upper best-response root branch $h_i^+(k_i)$ solving $f_i(k_i, k_{-i}) = 0$ for $S_{-i}$
when $k_i \ne 0$. -/
def branchHPlus (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) : ℝ :=
  (G.σ i - ki * (2 * G.a + ki)) / (2 * ki) +
    √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) / (2 * G.γ * ki)

/-- Definitional identity for `DiscountedLQGame.branchHPlus`. -/
theorem branchHPlus_def (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) :
    G.branchHPlus i ki = (G.σ i - ki * (2 * G.a + ki)) / (2 * ki) +
      √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) / (2 * G.γ * ki) := rfl

/-- At `ki = 0`, `DiscountedLQGame.branchHPlus` evaluates to `0` by totalized division. -/
@[simp]
lemma branchHPlus_zero (G : DiscountedLQGame N) (i : Fin N) :
    G.branchHPlus i 0 = 0 := by simp [branchHPlus_def]

private lemma branchDiscr_sq (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) :
    (√(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)) ^ 2 =
      G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2 := by
  have hγ := G.γ_pos.le
  exact Real.sq_sqrt (by positivity)

/-- Factorization of player `i`'s best-response first-order polynomial $f_i(k_i, k_{-i})$ in terms
of $S_{-i} - h_i^-(k_i)$ and $S_{-i} - h_i^+(k_i)$ for $k_i \ne 0$. -/
theorem bestResponseFOC_eq_factorization :
    ∀ (G : DiscountedLQGame N) (i : Fin N) (k : Fin N → ℝ), k i ≠ 0 →
      G.bestResponseFOC i k =
        -G.γ * k i * (otherPolicySum k i - G.branchHMinus i (k i)) *
          (otherPolicySum k i - G.branchHPlus i (k i)) := by
  intro G i k hki
  rw [bestResponseFOC_def, branchHMinus_def, branchHPlus_def]
  suffices ∀ R : ℝ, R ^ 2 = G.γ ^ 2 * (G.σ i + k i ^ 2) ^ 2 + 4 * G.γ * k i ^ 2 →
      -G.γ * k i ^ 2 * (G.a + otherPolicySum k i) + G.γ * G.σ i * (G.a + otherPolicySum k i) -
          k i * (G.γ * (G.a + otherPolicySum k i) ^ 2 - G.γ * G.σ i - 1) =
        -G.γ * k i *
          (otherPolicySum k i -
            ((G.σ i - k i * (2 * G.a + k i)) / (2 * k i) - R / (2 * G.γ * k i))) *
          (otherPolicySum k i -
            ((G.σ i - k i * (2 * G.a + k i)) / (2 * k i) + R / (2 * G.γ * k i))) from
    this _ (branchDiscr_sq G i (k i))
  intro R hsq
  have hγ : G.γ ≠ 0 := G.γ_ne_zero
  field_simp
  linear_combination -hsq

/-- Closed-loop gain identity along the upper branch $h_i^+(k_i)$ for $k_i \ne 0$. -/
theorem add_branchHPlus_eq (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) (hki : ki ≠ 0) :
    G.a + ki + G.branchHPlus i ki =
      (G.γ * (G.σ i + ki ^ 2) + √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)) /
        (2 * G.γ * ki) := by
  rw [branchHPlus_def]
  have hγ : G.γ ≠ 0 := G.γ_ne_zero
  field_simp; ring

/-- Closed-loop gain identity along the lower branch $h_i^-(k_i)$ for $k_i \ne 0$. -/
theorem add_branchHMinus_eq (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) (hki : ki ≠ 0) :
    G.a + ki + G.branchHMinus i ki =
      (G.γ * (G.σ i + ki ^ 2) - √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)) /
        (2 * G.γ * ki) := by
  rw [branchHMinus_def]
  have hγ : G.γ ≠ 0 := G.γ_ne_zero
  field_simp; ring

/-- Rationalized closed-loop gain identity along the lower branch $h_i^-(k_i)$ for $k_i \ne 0$. -/
theorem add_branchHMinus_eq_neg_div (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ)
    (hki : ki ≠ 0) :
    G.a + ki + G.branchHMinus i ki =
      -2 * ki /
        (G.γ * (G.σ i + ki ^ 2) + √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)) := by
  rw [G.add_branchHMinus_eq i ki hki]
  have hγ : 0 < G.γ := G.γ_pos
  have hσ : 0 < G.σ i := G.σ_pos i
  have hpos :
      0 < G.γ * (G.σ i + ki ^ 2) + √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) := by
    have h1 : 0 < G.γ * (G.σ i + ki ^ 2) := mul_pos hγ (by positivity)
    have h2 : 0 ≤ √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) := Real.sqrt_nonneg _
    linarith
  have h2_ne : 2 * G.γ * ki ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero G.γ_ne_zero) hki
  rw [div_eq_div_iff h2_ne hpos.ne']
  suffices ∀ R : ℝ, R ^ 2 = G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2 →
      (G.γ * (G.σ i + ki ^ 2) - R) * (G.γ * (G.σ i + ki ^ 2) + R) = -2 * ki * (2 * G.γ * ki) from
    this _ (branchDiscr_sq G i ki)
  intro R hsq
  linear_combination -hsq

/-- For every nonzero $k_i$, the closed-loop gain along the upper branch $h_i^+(k_i)$ strictly
exceeds $1 / \sqrt{\gamma}$ in absolute value. -/
theorem one_div_sqrt_lt_abs_add_branchHPlus (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ)
    (hki : ki ≠ 0) :
    1 / √G.γ < |G.a + ki + G.branchHPlus i ki| := by
  rw [G.add_branchHPlus_eq i ki hki]
  have hγ : 0 < G.γ := G.γ_pos
  have hσ : 0 < G.σ i := G.σ_pos i
  have habs_ki : 0 < |ki| := abs_pos.mpr hki
  have hU_pos : 0 < G.γ * (G.σ i + ki ^ 2) := mul_pos hγ (by positivity)
  have hR_nonneg : 0 ≤ √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) :=
    Real.sqrt_nonneg _
  have hnum_pos :
      0 < G.γ * (G.σ i + ki ^ 2) + √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) := by
    linarith
  have habs_eq :
      |(G.γ * (G.σ i + ki ^ 2) + √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)) /
          (2 * G.γ * ki)| =
        (G.γ * (G.σ i + ki ^ 2) + √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)) /
          (2 * G.γ * |ki|) := by
    rw [abs_div, abs_of_pos hnum_pos, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hγ]
  rw [habs_eq]
  have hsqrt_gt : 2 * √G.γ * |ki| < √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hsq1 : (2 * √G.γ * |ki|) ^ 2 = 4 * G.γ * ki ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, sq_abs]; ring
    have hpos_term : 0 < G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 := by positivity
    linarith
  have hden_pos : 0 < 2 * G.γ * |ki| := by positivity
  have h1_eq : 1 / √G.γ = (2 * √G.γ * |ki|) / (2 * G.γ * |ki|) := by
    rw [div_eq_div_iff G.sqrt_γ_ne_zero hden_pos.ne', one_mul]
    calc
      2 * G.γ * |ki| = 2 * (√G.γ * √G.γ) * |ki| := by rw [Real.mul_self_sqrt hγ.le]
      _ = 2 * √G.γ * |ki| * √G.γ := by ring
  rw [h1_eq]
  exact div_lt_div_of_pos_right (by linarith) hden_pos

/-- For every nonzero $k_i$, $|a + k_i + h_i^+(k_i)| > 1$, ruling out Schur stability on the
upper branch. -/
theorem one_lt_abs_add_branchHPlus (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) (hki : ki ≠ 0) :
    1 < |G.a + ki + G.branchHPlus i ki| :=
  G.one_le_inv_sqrt_γ.trans_lt (G.one_div_sqrt_lt_abs_add_branchHPlus i ki hki)

/-- Tight upper bound on the closed-loop gain along the lower branch $h_i^-(k_i)$: for all
$k_i \ne 0$, $|a + k_i + h_i^-(k_i)| \le \sqrt{\sigma_i + 1 / \gamma} - \sqrt{\sigma_i}$. -/
theorem abs_add_branchHMinus_le (G : DiscountedLQGame N) (i : Fin N) (ki : ℝ) (hki : ki ≠ 0) :
    |G.a + ki + G.branchHMinus i ki| ≤ √(G.σ i + 1 / G.γ) - √(G.σ i) := by
  rw [G.add_branchHMinus_eq_neg_div i ki hki]
  have hγ : 0 < G.γ := G.γ_pos
  have hγ_ne : G.γ ≠ 0 := G.γ_ne_zero
  have hσ : 0 < G.σ i := G.σ_pos i
  set D : ℝ :=
    G.γ * (G.σ i + ki ^ 2) + √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)
  have hD_pos : 0 < D := by
    have h1 : 0 < G.γ * (G.σ i + ki ^ 2) := mul_pos hγ (by positivity)
    have h2 : 0 ≤ √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) := Real.sqrt_nonneg _
    linarith
  rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  have hs : (√(G.σ i)) ^ 2 = G.σ i := Real.sq_sqrt hσ.le
  have hterm1 : 2 * G.γ * |ki| * √(G.σ i) ≤ G.γ * (G.σ i + ki ^ 2) := by
    have hsq_nonneg : 0 ≤ G.γ * (√(G.σ i) - |ki|) ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
    have hid :
        G.γ * (G.σ i + ki ^ 2) - 2 * G.γ * |ki| * √(G.σ i) = G.γ * (√(G.σ i) - |ki|) ^ 2 := by
      calc
        G.γ * (G.σ i + ki ^ 2) - 2 * G.γ * |ki| * √(G.σ i)
          = G.γ * ((√(G.σ i)) ^ 2 + |ki| ^ 2 - 2 * |ki| * √(G.σ i)) := by
              rw [hs, sq_abs]; ring
        _ = G.γ * (√(G.σ i) - |ki|) ^ 2 := by ring
    linarith
  have hterm2 :
      2 * G.γ * |ki| * √(G.σ i + 1 / G.γ) ≤
        √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hs2 : (√(G.σ i + 1 / G.γ)) ^ 2 = G.σ i + 1 / G.γ := Real.sq_sqrt (by positivity)
    have hsq1 :
        (2 * G.γ * |ki| * √(G.σ i + 1 / G.γ)) ^ 2 =
          4 * G.γ ^ 2 * G.σ i * ki ^ 2 + 4 * G.γ * ki ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, hs2]; field_simp; ring
    have hsq_nonneg : 0 ≤ G.γ ^ 2 * (G.σ i - ki ^ 2) ^ 2 := by positivity
    linarith
  have hsum : 2 * G.γ * |ki| * (√(G.σ i + 1 / G.γ) + √(G.σ i)) ≤ D := by dsimp [D]; linarith
  have hmul_R := mul_le_mul_of_nonneg_right hsum (sqrt_add_inv_sub_sqrt_pos hγ hσ).le
  have h2ki :
      2 * G.γ * |ki| * (√(G.σ i + 1 / G.γ) + √(G.σ i)) * (√(G.σ i + 1 / G.γ) - √(G.σ i)) =
        2 * |ki| := by
    rw [mul_assoc (2 * G.γ * |ki|), mul_comm (√(G.σ i + 1 / G.γ) + √(G.σ i)),
      sqrt_add_inv_sub_sqrt_mul_add hγ hσ]
    field_simp
  linarith

/-- Attainment of the closed-loop gain bound along the lower branch at $k_i = -\sqrt{\sigma_i}$. -/
theorem add_branchHMinus_neg_sqrt (G : DiscountedLQGame N) (i : Fin N) :
    G.a + (-√(G.σ i)) + G.branchHMinus i (-√(G.σ i)) = √(G.σ i + 1 / G.γ) - √(G.σ i) := by
  have hγ : 0 < G.γ := G.γ_pos
  have hγ_ne : G.γ ≠ 0 := G.γ_ne_zero
  have hσ : 0 < G.σ i := G.σ_pos i
  have hsqrt_σ : 0 < √(G.σ i) := Real.sqrt_pos.mpr hσ
  have hne : -√(G.σ i) ≠ 0 := neg_ne_zero.mpr hsqrt_σ.ne'
  rw [G.add_branchHMinus_eq_neg_div i (-√(G.σ i)) hne]
  have hs : (√(G.σ i)) ^ 2 = G.σ i := Real.sq_sqrt hσ.le
  have hsq_neg : (-√(G.σ i)) ^ 2 = G.σ i := by rw [neg_sq, hs]
  have hrad :
      √(G.γ ^ 2 * (G.σ i + (-√(G.σ i)) ^ 2) ^ 2 + 4 * G.γ * (-√(G.σ i)) ^ 2) =
        2 * G.γ * √(G.σ i) * √(G.σ i + 1 / G.γ) := by
    rw [hsq_neg]
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr ?_
    have hs2 : (√(G.σ i + 1 / G.γ)) ^ 2 = G.σ i + 1 / G.γ := Real.sq_sqrt (by positivity)
    calc
      (2 * G.γ * √(G.σ i) * √(G.σ i + 1 / G.γ)) * (2 * G.γ * √(G.σ i) * √(G.σ i + 1 / G.γ))
        = 4 * G.γ ^ 2 * (√(G.σ i)) ^ 2 * (√(G.σ i + 1 / G.γ)) ^ 2 := by ring
      _ = 4 * G.γ ^ 2 * G.σ i * (G.σ i + 1 / G.γ) := by rw [hs, hs2]
      _ = G.γ ^ 2 * (G.σ i + G.σ i) ^ 2 + 4 * G.γ * G.σ i := by field_simp; ring
  rw [hrad, hsq_neg]
  have hden :
      G.γ * (G.σ i + G.σ i) + 2 * G.γ * √(G.σ i) * √(G.σ i + 1 / G.γ) ≠ 0 := by positivity
  rw [div_eq_iff hden, eq_comm]
  have hprod := sqrt_add_inv_sub_sqrt_mul_add hγ hσ
  calc
    (√(G.σ i + 1 / G.γ) - √(G.σ i)) *
        (G.γ * (G.σ i + G.σ i) + 2 * G.γ * √(G.σ i) * √(G.σ i + 1 / G.γ))
      = 2 * G.γ * (√(G.σ i)) ^ 2 * (√(G.σ i + 1 / G.γ) - √(G.σ i)) +
          2 * G.γ * √(G.σ i) * (√(G.σ i + 1 / G.γ) - √(G.σ i)) * √(G.σ i + 1 / G.γ) := by
            rw [hs]; ring
    _ = 2 * G.γ * √(G.σ i) *
          ((√(G.σ i + 1 / G.γ) - √(G.σ i)) * (√(G.σ i + 1 / G.γ) + √(G.σ i))) := by ring
    _ = 2 * G.γ * √(G.σ i) * (1 / G.γ) := by rw [hprod]
    _ = -2 * -√(G.σ i) := by field_simp

/-! ### Branch selection and sufficient stability condition -/

/-- Every feedback Nash equilibrium with $N > 0$ and $a \ne 0$ satisfies
$S_{-i}^\star = h_i^-(k_i^\star)$ for every player `i`. -/
theorem otherPolicySum_eq_branchHMinus_of_isFNE (hN : 0 < N) (G : DiscountedLQGame N)
    (ha : G.a ≠ 0) (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar) :
    ∀ i, otherPolicySum kStar i = G.branchHMinus i (kStar i) := by
  intro i
  have hconv := abs_closedLoopGain_lt_inv_sqrt_of_isFNE hN G kStar hfne
  have hk := ne_zero_of_isFNE_of_a_ne_zero hN G ha kStar hfne i
  have hfoc := (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt kStar hconv).mp hfne i
  rw [G.bestResponseFOC_eq_factorization i kStar hk] at hfoc
  have hpre : -G.γ * kStar i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr G.γ_ne_zero) hk
  rcases mul_eq_zero.mp hfoc with h1 | hplus
  · rcases mul_eq_zero.mp h1 with hzero | hminus
    · exact absurd hzero hpre
    · exact sub_eq_zero.mp hminus
  · have hplus_eq : otherPolicySum kStar i = G.branchHPlus i (kStar i) := sub_eq_zero.mp hplus
    have hgt : 1 / √G.γ < |G.closedLoopGain kStar| := by
      rw [G.closedLoopGain_eq_add_otherPolicySum kStar i, hplus_eq]
      exact G.one_div_sqrt_lt_abs_add_branchHPlus i (kStar i) hk
    exact absurd (hconv.trans hgt) (lt_irrefl _)

/-- Every stable feedback Nash equilibrium with $N > 0$ and $a \ne 0$ satisfies
$S_{-i}^\star = h_i^-(k_i^\star)$ for every player `i`. -/
theorem otherPolicySum_eq_branchHMinus_of_isStableFNE (hN : 0 < N) (G : DiscountedLQGame N)
    (ha : G.a ≠ 0) (kStar : Fin N → ℝ) (hstab : G.IsStableFNE kStar) :
    ∀ i, otherPolicySum kStar i = G.branchHMinus i (kStar i) :=
  G.otherPolicySum_eq_branchHMinus_of_isFNE hN ha kStar hstab.1

private lemma abs_closedLoopGain_lt_one_of_branchHMinus (G : DiscountedLQGame N)
    (kStar : Fin N → ℝ) (i : Fin N) (hki : kStar i ≠ 0)
    (hbranch : otherPolicySum kStar i = G.branchHMinus i (kStar i))
    (hσ : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < G.σ i) :
    |G.closedLoopGain kStar| < 1 := by
  rw [G.closedLoopGain_eq_add_otherPolicySum kStar i, hbranch]
  exact (G.abs_add_branchHMinus_le i (kStar i) hki).trans_lt
    ((sqrt_add_inv_sub_sqrt_lt_one_iff G.γ_pos G.γ_le_one (G.σ_pos i)).mpr hσ)

/-- If a feedback Nash equilibrium `kStar` satisfies $S_{-i}^\star = h_i^-(k_i^\star)$ and
$\sigma_i > (1 - \gamma)^2 / (4 \gamma^2)$ for at least one player `i`, then `kStar` is a
stable FNE. -/
theorem isStableFNE_of_otherPolicySum_eq_branchHMinus (hN : 0 < N) (G : DiscountedLQGame N)
    (ha : G.a ≠ 0) (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar)
    (h : ∃ i, otherPolicySum kStar i = G.branchHMinus i (kStar i) ∧
      (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < G.σ i) :
    G.IsStableFNE kStar := by
  obtain ⟨i, hi_eq, hi_σ⟩ := h
  have hki := ne_zero_of_isFNE_of_a_ne_zero hN G ha kStar hfne i
  exact (isStableFNE_iff G kStar).mpr
    ⟨hfne, G.abs_closedLoopGain_lt_one_of_branchHMinus kStar i hki hi_eq hi_σ⟩

/-- Sufficient weight condition ensuring every feedback Nash equilibrium is Schur-stable: there
exists a player `i` with $\sigma_i > (1 - \gamma)^2 / (4 \gamma^2)$. -/
def HasStabilizingWeights (G : DiscountedLQGame N) : Prop :=
  ∃ i, (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < G.σ i

/-- Definitional identity for `DiscountedLQGame.HasStabilizingWeights`. -/
theorem hasStabilizingWeights_def (G : DiscountedLQGame N) :
    G.HasStabilizingWeights = (∃ i, (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < G.σ i) := rfl

/-- Logical characterization of `DiscountedLQGame.HasStabilizingWeights`. -/
@[simp, grind =]
theorem hasStabilizingWeights_iff (G : DiscountedLQGame N) :
    G.HasStabilizingWeights ↔ ∃ i, (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < G.σ i := Iff.rfl

/-- A zero-player game cannot satisfy `DiscountedLQGame.HasStabilizingWeights`. -/
lemma not_hasStabilizingWeights_zero (G : DiscountedLQGame 0) : ¬ G.HasStabilizingWeights := by
  rw [hasStabilizingWeights_iff]
  rintro ⟨i, _⟩
  exact Fin.elim0 i

/-- Under `DiscountedLQGame.HasStabilizingWeights` (with $N > 0$), every feedback Nash equilibrium
is automatically a stable FNE. -/
theorem isStableFNE_of_isFNE_of_hasStabilizingWeights (hN : 0 < N) (G : DiscountedLQGame N)
    (hstab_w : G.HasStabilizingWeights) (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar) :
    G.IsStableFNE kStar := by
  obtain ⟨i, hi_σ⟩ := (hasStabilizingWeights_iff G).mp hstab_w
  have hconv := abs_closedLoopGain_lt_inv_sqrt_of_isFNE hN G kStar hfne
  have hfoc := (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt kStar hconv).mp hfne i
  refine (isStableFNE_iff G kStar).mpr ⟨hfne, ?_⟩
  by_cases hki : kStar i = 0
  · rw [bestResponseFOC_def, hki] at hfoc
    have hmul : G.γ * G.σ i * (G.a + otherPolicySum kStar i) = 0 := by linear_combination hfoc
    have hother : G.a + otherPolicySum kStar i = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero G.γ_ne_zero (G.σ_ne_zero i))
    have hgain0 : G.closedLoopGain kStar = 0 := by
      rw [G.closedLoopGain_eq_add_otherPolicySum kStar i, hki, add_zero, hother]
    rw [hgain0, abs_zero]
    exact one_pos
  · rw [G.bestResponseFOC_eq_factorization i kStar hki] at hfoc
    have hpre : -G.γ * kStar i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr G.γ_ne_zero) hki
    rcases mul_eq_zero.mp hfoc with h1 | hplus
    · rcases mul_eq_zero.mp h1 with hzero | hminus
      · exact absurd hzero hpre
      · exact G.abs_closedLoopGain_lt_one_of_branchHMinus kStar i hki (sub_eq_zero.mp hminus) hi_σ
    · have hplus_eq : otherPolicySum kStar i = G.branchHPlus i (kStar i) := sub_eq_zero.mp hplus
      have hgt : 1 / √G.γ < |G.closedLoopGain kStar| := by
        rw [G.closedLoopGain_eq_add_otherPolicySum kStar i, hplus_eq]
        exact G.one_div_sqrt_lt_abs_add_branchHPlus i (kStar i) hki
      exact absurd (hconv.trans hgt) (lt_irrefl _)

/-! ### Optimal aggregate system characterization -/

/-- Maximum state cost weight $\bar{\sigma} = \max_{i \in \mathrm{Fin}\ N} \sigma_i$ for $N > 0$. -/
def maxSigma (G : DiscountedLQGame N) (hN : 0 < N) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ G.σ

/-- Definitional identity for `DiscountedLQGame.maxSigma`. -/
theorem maxSigma_def (G : DiscountedLQGame N) (hN : 0 < N) :
    G.maxSigma hN = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ G.σ := rfl

/-- For a single-player game, `DiscountedLQGame.maxSigma` equals `G.σ 0`. -/
@[simp]
lemma maxSigma_one (G : DiscountedLQGame 1) (hN : 0 < 1) : G.maxSigma hN = G.σ 0 := by
  simp [maxSigma_def, Finset.univ_unique]

/-- Every player's weight `G.σ i` is bounded above by `G.maxSigma hN`. -/
theorem le_maxSigma (G : DiscountedLQGame N) (hN : 0 < N) (i : Fin N) : G.σ i ≤ G.maxSigma hN :=
  Finset.le_sup' G.σ (Finset.mem_univ i)

/-- There exists a player `i` attaining `G.σ i = G.maxSigma hN`. -/
theorem exists_eq_maxSigma (G : DiscountedLQGame N) (hN : 0 < N) :
    ∃ i : Fin N, G.σ i = G.maxSigma hN := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ G.σ
  exact ⟨i, hi.symm⟩

/-- For $N > 0$, `G.maxSigma hN` is strictly positive. -/
theorem maxSigma_pos (G : DiscountedLQGame N) (hN : 0 < N) : 0 < G.maxSigma hN :=
  (G.σ_pos ⟨0, hN⟩).trans_le (G.le_maxSigma hN ⟨0, hN⟩)

/-- Reduced system characterization of feedback Nash equilibria under stabilizing weights:
for nonzero policies $k_i^\star \ne 0$, $k^\star$ is an FNE if and only if
$S^\star = h_i^-(k_i^\star) + k_i^\star$ for all $i$ and
$|S^\star + a| \le |\sqrt{\bar{\sigma} + 1/\gamma} - \sqrt{\bar{\sigma}}|$. -/
theorem isFNE_iff_branchHMinus_system :
    ∀ (hN : 0 < N) (G : DiscountedLQGame N),
      G.a ≠ 0 → G.HasStabilizingWeights →
      ∀ kStar : Fin N → ℝ, (∀ i, kStar i ≠ 0) →
        (G.IsFNE kStar ↔
          (∀ i, policySum kStar = G.branchHMinus i (kStar i) + kStar i) ∧
            |policySum kStar + G.a| ≤ |√(G.maxSigma hN + 1 / G.γ) - √(G.maxSigma hN)|) := by
  intro hN G ha hstab_w kStar hk
  have hmax_pos := G.maxSigma_pos hN
  rw [abs_of_pos (sqrt_add_inv_sub_sqrt_pos G.γ_pos hmax_pos)]
  refine ⟨fun hfne ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hsys, hbound⟩ ↦ ?_⟩
  · rw [policySum_eq_add_otherPolicySum kStar i,
      G.otherPolicySum_eq_branchHMinus_of_isFNE hN ha kStar hfne i, add_comm]
  · obtain ⟨i₀, hi₀⟩ := G.exists_eq_maxSigma hN
    have hother := G.otherPolicySum_eq_branchHMinus_of_isFNE hN ha kStar hfne i₀
    have hsum_eq :
        policySum kStar + G.a = G.a + kStar i₀ + G.branchHMinus i₀ (kStar i₀) := by
      rw [policySum_eq_add_otherPolicySum kStar i₀, hother]; ring
    rw [hsum_eq, ← hi₀]
    exact G.abs_add_branchHMinus_le i₀ (kStar i₀) (hk i₀)
  · obtain ⟨i₀, hi₀⟩ := (hasStabilizingWeights_iff G).mp hstab_w
    have hmax_stab := hi₀.trans_le (G.le_maxSigma hN i₀)
    have hlt_one := (sqrt_add_inv_sub_sqrt_lt_one_iff G.γ_pos G.γ_le_one hmax_pos).mpr hmax_stab
    have habs_lt_one : |G.closedLoopGain kStar| < 1 := by
      rw [closedLoopGain_def, add_comm]; exact hbound.trans_lt hlt_one
    have habs_conv := habs_lt_one.trans_le G.one_le_inv_sqrt_γ
    refine (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt kStar habs_conv).mpr fun i ↦ ?_
    have hother : otherPolicySum kStar i = G.branchHMinus i (kStar i) := by
      linarith [policySum_eq_add_otherPolicySum kStar i, hsys i]
    rw [G.bestResponseFOC_eq_factorization i kStar (hk i), hother, sub_self, mul_zero, zero_mul]

/-! ### Hyperbolic parameterization and canonical aggregate map -/

/-- Hyperbolic discriminant
$\Delta^{(i)}(S) = (\gamma (S + a)^2 - 1)^2 - 4 \gamma^2 \sigma_i (S + a)^2$
associated with player `i` and aggregate policy sum $S$. -/
def hyperbolicDiscr (G : DiscountedLQGame N) (i : Fin N) (S : ℝ) : ℝ :=
  (G.γ * (S + G.a) ^ 2 - 1) ^ 2 - 4 * G.γ ^ 2 * G.σ i * (S + G.a) ^ 2

/-- Definitional identity for `DiscountedLQGame.hyperbolicDiscr`. -/
theorem hyperbolicDiscr_def (G : DiscountedLQGame N) (i : Fin N) (S : ℝ) :
    G.hyperbolicDiscr i S =
      (G.γ * (S + G.a) ^ 2 - 1) ^ 2 - 4 * G.γ ^ 2 * G.σ i * (S + G.a) ^ 2 := rfl

/-- At $S = -a$ (zero closed-loop gain), `DiscountedLQGame.hyperbolicDiscr` equals `1`. -/
@[simp]
lemma hyperbolicDiscr_neg_a (G : DiscountedLQGame N) (i : Fin N) :
    G.hyperbolicDiscr i (-G.a) = 1 := by
  simp [hyperbolicDiscr_def]

/-- Hyperbolic root branch $k_{i,\pm}^\star(S)$ indexed by `b : Bool` (`true` for the `+` sign,
`false` for the `-` sign). -/
def hyperbolicRoot (G : DiscountedLQGame N) (i : Fin N) (b : Bool) (S : ℝ) : ℝ :=
  (G.γ * (S + G.a) ^ 2 - 1 + (if b then 1 else -1) * √(G.hyperbolicDiscr i S)) /
    (2 * G.γ * (S + G.a))

/-- Definitional identity for `DiscountedLQGame.hyperbolicRoot`. -/
theorem hyperbolicRoot_def (G : DiscountedLQGame N) (i : Fin N) (b : Bool) (S : ℝ) :
    G.hyperbolicRoot i b S =
      (G.γ * (S + G.a) ^ 2 - 1 + (if b then 1 else -1) * √(G.hyperbolicDiscr i S)) /
        (2 * G.γ * (S + G.a)) := rfl

/-- At $S = -a$, `DiscountedLQGame.hyperbolicRoot` evaluates to `0` by totalized division. -/
@[simp]
lemma hyperbolicRoot_neg_a (G : DiscountedLQGame N) (i : Fin N) (b : Bool) :
    G.hyperbolicRoot i b (-G.a) = 0 := by
  simp [hyperbolicRoot_def]

/-- Unconditional factorization characterization of `0 ≤ G.hyperbolicDiscr i S` into the lower
($h_i^-$) feasibility band $|S + a| \le \sqrt{\sigma_i + 1/\gamma} - \sqrt{\sigma_i}$ and the
upper ($h_i^+$) band $|S + a| \ge \sqrt{\sigma_i + 1/\gamma} + \sqrt{\sigma_i}$. -/
theorem hyperbolicDiscr_nonneg_iff_or (G : DiscountedLQGame N) (i : Fin N) (S : ℝ) :
    0 ≤ G.hyperbolicDiscr i S ↔
      |S + G.a| ≤ √(G.σ i + 1 / G.γ) - √(G.σ i) ∨
        √(G.σ i + 1 / G.γ) + √(G.σ i) ≤ |S + G.a| := by
  rw [hyperbolicDiscr_def]
  have hγ : 0 < G.γ := G.γ_pos
  have hσ : 0 < G.σ i := G.σ_pos i
  set u : ℝ := |S + G.a|
  set α : ℝ := √(G.σ i + 1 / G.γ) - √(G.σ i)
  set β : ℝ := √(G.σ i + 1 / G.γ) + √(G.σ i)
  have hα_pos := sqrt_add_inv_sub_sqrt_pos hγ hσ
  have hβ_pos : 0 < β := by positivity
  have hαβ : α < β := by have hs : 0 < √(G.σ i) := Real.sqrt_pos.mpr hσ; dsimp [α, β]; linarith
  have hprod : α * β = 1 / G.γ := sqrt_add_inv_sub_sqrt_mul_add hγ hσ
  have hsum_sq : α ^ 2 + β ^ 2 = 4 * G.σ i + 2 / G.γ := by
    have hs1 : (√(G.σ i + 1 / G.γ)) ^ 2 = G.σ i + 1 / G.γ := Real.sq_sqrt (by positivity)
    have hs2 : (√(G.σ i)) ^ 2 = G.σ i := Real.sq_sqrt hσ.le
    dsimp [α, β]; linear_combination 2 * hs1 + 2 * hs2
  have hfac :
      (G.γ * (S + G.a) ^ 2 - 1) ^ 2 - 4 * G.γ ^ 2 * G.σ i * (S + G.a) ^ 2 =
        (G.γ ^ 2 * (u + α) * (u + β)) * ((u - α) * (u - β)) := by
    have hγ_ne : G.γ ≠ 0 := G.γ_ne_zero
    rw [← sq_abs (S + G.a)]
    change (G.γ * u ^ 2 - 1) ^ 2 - 4 * G.γ ^ 2 * G.σ i * u ^ 2 = _
    rw [show (G.γ * u ^ 2 - 1) ^ 2 - 4 * G.γ ^ 2 * G.σ i * u ^ 2 =
        G.γ ^ 2 * (u ^ 4 - (4 * G.σ i + 2 / G.γ) * u ^ 2 + (1 / G.γ) ^ 2) by field_simp; ring,
      ← hsum_sq, ← hprod]
    ring
  rw [hfac]
  have hpre_pos : 0 < G.γ ^ 2 * (u + α) * (u + β) := by have hu0 : 0 ≤ u := abs_nonneg _; positivity
  rw [mul_nonneg_iff_of_pos_left hpre_pos]
  refine ⟨fun hmul ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hnot
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hnot.1) (sub_neg.mpr hnot.2)]
  · rcases hle with huα | hβu
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huα)
        (sub_nonpos.mpr (huα.trans hαβ.le))
    · exact mul_nonneg (sub_nonneg.mpr (hαβ.le.trans hβu)) (sub_nonneg.mpr hβu)

/-- Feasibility of $|S + a| \le \sqrt{\sigma_i + 1/\gamma} - \sqrt{\sigma_i}$ implies
nonnegativity of `G.hyperbolicDiscr i S`. -/
theorem hyperbolicDiscr_nonneg_of_abs_le (G : DiscountedLQGame N) (i : Fin N) (S : ℝ)
    (hS : |S + G.a| ≤ √(G.σ i + 1 / G.γ) - √(G.σ i)) : 0 ≤ G.hyperbolicDiscr i S :=
  (G.hyperbolicDiscr_nonneg_iff_or i S).mpr (Or.inl hS)

/-- Within the finite-cost closed-loop region $|S + a| \le 1 / \sqrt{\gamma}$, the hyperbolic
discriminant `G.hyperbolicDiscr i S` is nonnegative if and only if
$|S + a| \le \sqrt{\sigma_i + 1 / \gamma} - \sqrt{\sigma_i}$. -/
theorem hyperbolicDiscr_nonneg_iff (G : DiscountedLQGame N) (i : Fin N) (S : ℝ)
    (hS : |S + G.a| ≤ 1 / √G.γ) :
    0 ≤ G.hyperbolicDiscr i S ↔ |S + G.a| ≤ √(G.σ i + 1 / G.γ) - √(G.σ i) := by
  rw [G.hyperbolicDiscr_nonneg_iff_or i S]
  refine ⟨fun hor ↦ hor.resolve_right fun hge ↦ ?_, Or.inl⟩
  have h1 := inv_sqrt_lt_sqrt_add_inv G.γ_pos (G.σ_pos i)
  have h2 : 0 < √(G.σ i) := Real.sqrt_pos.mpr (G.σ_pos i)
  linarith

/-- Hyperbolic product identity: whenever $S + a \ne 0$ and $\Delta^{(i)}(S) \ge 0$, the product
of the two hyperbolic branches equals $\sigma_i$. -/
theorem hyperbolicRoot_mul (G : DiscountedLQGame N) (i : Fin N) (S : ℝ)
    (hSa : S + G.a ≠ 0) (hΔ : 0 ≤ G.hyperbolicDiscr i S) :
    G.hyperbolicRoot i false S * G.hyperbolicRoot i true S = G.σ i := by
  rw [hyperbolicRoot_def, hyperbolicRoot_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  suffices ∀ D : ℝ,
      D ^ 2 = (G.γ * (S + G.a) ^ 2 - 1) ^ 2 - 4 * G.γ ^ 2 * G.σ i * (S + G.a) ^ 2 →
      (G.γ * (S + G.a) ^ 2 - 1 + -1 * D) / (2 * G.γ * (S + G.a)) *
        ((G.γ * (S + G.a) ^ 2 - 1 + 1 * D) / (2 * G.γ * (S + G.a))) = G.σ i from
    this _ (by rw [Real.sq_sqrt hΔ, hyperbolicDiscr_def])
  intro D hsq
  have hγ : G.γ ≠ 0 := G.γ_ne_zero
  field_simp
  linear_combination -hsq

/-- Equivalence between the lower-branch aggregate equation $h_i^-(k_i) + k_i = S$ and membership
in the hyperbolic root pair $\{k_{i,-}^\star(S), k_{i,+}^\star(S)\}$ for feasible $S$ with
$S + a \ne 0$ and $k_i \ne 0$. -/
theorem branchHMinus_add_eq_iff_hyperbolicRoot (G : DiscountedLQGame N) (i : Fin N) (S ki : ℝ)
    (hS : |S + G.a| ≤ √(G.σ i + 1 / G.γ) - √(G.σ i)) (hSa : S + G.a ≠ 0) (hki : ki ≠ 0) :
    G.branchHMinus i ki + ki = S ↔
      ki = G.hyperbolicRoot i false S ∨ ki = G.hyperbolicRoot i true S := by
  have hγ : 0 < G.γ := G.γ_pos
  have hγ_ne : G.γ ≠ 0 := G.γ_ne_zero
  have hσ : 0 < G.σ i := G.σ_pos i
  set u : ℝ := S + G.a
  have hu : u = S + G.a := rfl
  have hu_ne : u ≠ 0 := hSa
  have hΔ := G.hyperbolicDiscr_nonneg_of_abs_le i S hS
  have hsqΔ : (√(G.hyperbolicDiscr i S)) ^ 2 = G.hyperbolicDiscr i S := Real.sq_sqrt hΔ
  set Q : ℝ := G.γ * u * ki ^ 2 + (1 - G.γ * u ^ 2) * ki + G.γ * G.σ i * u
  have hQ_iff :
      Q = 0 ↔ ki = G.hyperbolicRoot i false S ∨ ki = G.hyperbolicRoot i true S := by
    have h4 : (2 * G.γ * u * ki - (G.γ * u ^ 2 - 1)) ^ 2 - G.hyperbolicDiscr i S =
        4 * G.γ * u * Q := by rw [hyperbolicDiscr_def]; dsimp [Q, u]; ring
    have h2_ne : 2 * G.γ * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hγ_ne) hu_ne
    have h4_ne : 4 * G.γ * u ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hγ_ne) hu_ne
    calc
      Q = 0 ↔ 4 * G.γ * u * Q = 0 := (mul_eq_zero_iff_left h4_ne).symm
      _ ↔ (2 * G.γ * u * ki - (G.γ * u ^ 2 - 1)) ^ 2 = (√(G.hyperbolicDiscr i S)) ^ 2 := by
          rw [← h4, hsqΔ, sub_eq_zero]
      _ ↔ 2 * G.γ * u * ki - (G.γ * u ^ 2 - 1) = √(G.hyperbolicDiscr i S) ∨
            2 * G.γ * u * ki - (G.γ * u ^ 2 - 1) = -√(G.hyperbolicDiscr i S) :=
          sq_eq_sq_iff_eq_or_eq_neg
      _ ↔ ki = G.hyperbolicRoot i false S ∨ ki = G.hyperbolicRoot i true S := by
          rw [hyperbolicRoot_def, hyperbolicRoot_def]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [or_comm]
          refine or_congr ?_ ?_ <;>
            · rw [eq_div_iff h2_ne]; constructor <;> intro h <;> linear_combination h
  set L : ℝ := G.γ * (G.σ i + ki ^ 2) - 2 * G.γ * u * ki
  set R : ℝ := √(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hLR : L ^ 2 - R ^ 2 = -4 * G.γ * ki * Q := by
    have hsqR := branchDiscr_sq G i ki
    dsimp [L, R, Q, u]
    rw [show (G.γ * (G.σ i + ki ^ 2) - 2 * G.γ * (S + G.a) * ki) ^ 2 -
        (√(G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2)) ^ 2 =
      (G.γ * (G.σ i + ki ^ 2) - 2 * G.γ * (S + G.a) * ki) ^ 2 -
        (G.γ ^ 2 * (G.σ i + ki ^ 2) ^ 2 + 4 * G.γ * ki ^ 2) by rw [hsqR]]
    ring
  have hbranch_iff : G.branchHMinus i ki + ki = S ↔ L = R := by
    have h1 : G.branchHMinus i ki + ki = S ↔ G.a + ki + G.branchHMinus i ki = u := by
      rw [hu]; constructor <;> intro h <;> linear_combination h
    rw [h1, G.add_branchHMinus_eq i ki hki,
      div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hγ_ne) hki)]
    dsimp [L, R]; rw [hu]
    constructor <;> intro h <;> linear_combination h
  rw [hbranch_iff, ← hQ_iff]
  refine ⟨fun hL ↦ ?_, fun hQ ↦ ?_⟩
  · have hzero : -4 * G.γ * ki * Q = 0 := by rw [← hLR, hL, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hγ_ne) hki)
  · have hu_lt : |u| < 1 / √G.γ := hS.trans_lt (sqrt_add_inv_sub_sqrt_lt_inv_sqrt hγ hσ)
    have hgu2 : G.γ * u ^ 2 < 1 := mul_sq_lt_one_of_abs_lt_inv_sqrt hγ hu_lt
    have hsqrt_lt : √(G.hyperbolicDiscr i S) < 1 - G.γ * u ^ 2 := by
      rw [Real.sqrt_lt' (by linarith), hyperbolicDiscr_def]
      have hpos_term : 0 < 4 * G.γ ^ 2 * G.σ i * u ^ 2 := by positivity
      dsimp [u]; linarith
    have huki_neg : u * ki < 0 := by
      rcases hQ_iff.mp hQ with rfl | rfl <;> rw [hyperbolicRoot_def]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmul_eq :
            u * ((G.γ * (S + G.a) ^ 2 - 1 + -1 * √(G.hyperbolicDiscr i S)) /
                (2 * G.γ * (S + G.a))) =
              (G.γ * u ^ 2 - 1 - √(G.hyperbolicDiscr i S)) / (2 * G.γ) := by
          rw [← hu]; field_simp; ring
        rw [hmul_eq]
        exact div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg (G.hyperbolicDiscr i S)])
          (by positivity)
      · simp only [↓reduceIte]
        have hmul_eq :
            u * ((G.γ * (S + G.a) ^ 2 - 1 + 1 * √(G.hyperbolicDiscr i S)) /
                (2 * G.γ * (S + G.a))) =
              (G.γ * u ^ 2 - 1 + √(G.hyperbolicDiscr i S)) / (2 * G.γ) := by
          rw [← hu]; field_simp
        rw [hmul_eq]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hL_pos : 0 < L := by
      have h1 : 0 < G.γ * (G.σ i + ki ^ 2) := mul_pos hγ (by positivity)
      have h2 : 0 < -2 * G.γ * u * ki := by nlinarith
      dsimp [L]; linarith
    have hsq_eq : L ^ 2 = R ^ 2 := by rw [← sub_eq_zero, hLR, hQ, mul_zero]
    exact (sq_eq_sq₀ hL_pos.le hR_nonneg).mp hsq_eq

/-- Canonical aggregate map $S_\varepsilon(S) = \sum_{i=1}^N k_{i, \varepsilon(i)}^\star(S)$
parametrized by a sign assignment $\varepsilon : \mathrm{Fin}\ N \to \mathrm{Bool}$. -/
def canonAggregateMap (G : DiscountedLQGame N) (ε : Fin N → Bool) (S : ℝ) : ℝ :=
  ∑ i, G.hyperbolicRoot i (ε i) S

/-- Definitional identity for `DiscountedLQGame.canonAggregateMap`. -/
theorem canonAggregateMap_def (G : DiscountedLQGame N) (ε : Fin N → Bool) (S : ℝ) :
    G.canonAggregateMap ε S = ∑ i, G.hyperbolicRoot i (ε i) S := rfl

/-- For zero players, `DiscountedLQGame.canonAggregateMap` vanishes identically. -/
@[simp]
lemma canonAggregateMap_zero (G : DiscountedLQGame 0) (ε : Fin 0 → Bool) (S : ℝ) :
    G.canonAggregateMap ε S = 0 := by simp [canonAggregateMap_def]

/-- At $S = -a$, `DiscountedLQGame.canonAggregateMap` evaluates to `0`. -/
@[simp]
lemma canonAggregateMap_neg_a (G : DiscountedLQGame N) (ε : Fin N → Bool) :
    G.canonAggregateMap ε (-G.a) = 0 := by simp [canonAggregateMap_def]

/-- Completeness of the hyperbolic parameterization: for every FNE `kStar` (with $N > 0$ and
$a \ne 0$), there exists a branch assignment $\varepsilon : \mathrm{Fin}\ N \to \mathrm{Bool}$
such that $S^\star = \mathrm{policySum}\ k^\star$ is a fixed point of `G.canonAggregateMap ε`
and $k_i^\star = k_{i, \varepsilon(i)}^\star(S^\star)$ for all $i$. -/
theorem exists_canonAggregateMap_eq_of_isFNE (hN : 0 < N) (G : DiscountedLQGame N)
    (ha : G.a ≠ 0) (kStar : Fin N → ℝ) (hfne : G.IsFNE kStar) :
    ∃ ε : Fin N → Bool,
      G.canonAggregateMap ε (policySum kStar) = policySum kStar ∧
        ∀ i, kStar i = G.hyperbolicRoot i (ε i) (policySum kStar) := by
  classical
  set S : ℝ := policySum kStar
  have hSa : S + G.a ≠ 0 := by
    have hgain := closedLoopGain_ne_zero_of_isFNE_of_a_ne_zero hN G ha kStar hfne
    rw [closedLoopGain_def, add_comm] at hgain; exact hgain
  have hk := ne_zero_of_isFNE_of_a_ne_zero hN G ha kStar hfne
  have hbranch : ∀ i, G.branchHMinus i (kStar i) + kStar i = S := fun i ↦ by
    have hother := G.otherPolicySum_eq_branchHMinus_of_isFNE hN ha kStar hfne i
    dsimp [S]; rw [policySum_eq_add_otherPolicySum kStar i, hother, add_comm]
  have hS_le : ∀ i, |S + G.a| ≤ √(G.σ i + 1 / G.γ) - √(G.σ i) := fun i ↦ by
    have hle := G.abs_add_branchHMinus_le i (kStar i) (hk i)
    rwa [show G.a + kStar i + G.branchHMinus i (kStar i) = S + G.a by linarith [hbranch i]] at hle
  have hroots : ∀ i, kStar i = G.hyperbolicRoot i false S ∨ kStar i = G.hyperbolicRoot i true S :=
    fun i ↦ (G.branchHMinus_add_eq_iff_hyperbolicRoot i S (kStar i) (hS_le i) hSa (hk i)).mp
      (hbranch i)
  refine ⟨fun i ↦ if kStar i = G.hyperbolicRoot i true S then true else false, ?_, ?_⟩
  · rw [canonAggregateMap_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with htrue <;> [exact htrue.symm; exact ((hroots i).resolve_right htrue).symm]
  · intro i; dsimp only
    split_ifs with htrue <;> [exact htrue; exact (hroots i).resolve_right htrue]

/-- Soundness of the hyperbolic parameterization: for any branch assignment
$\varepsilon : \mathrm{Fin}\ N \to \mathrm{Bool}$ and any feasible fixed point $S$ satisfying
$|S + a| \le \sqrt{\bar{\sigma} + 1/\gamma} - \sqrt{\bar{\sigma}}$ and
`G.canonAggregateMap ε S = S`, the reconstructed profile
$k_i^\star = k_{i, \varepsilon(i)}^\star(S)$ is a feedback Nash equilibrium. -/
theorem isFNE_of_canonAggregateMap_eq :
    ∀ (hN : 0 < N) (G : DiscountedLQGame N), G.a ≠ 0 →
      ∀ (ε : Fin N → Bool) (S : ℝ),
        |S + G.a| ≤ √(G.maxSigma hN + 1 / G.γ) - √(G.maxSigma hN) →
        G.canonAggregateMap ε S = S →
        G.IsFNE (fun i ↦ G.hyperbolicRoot i (ε i) S) := by
  intro hN G ha ε S hS hmap
  set kStar : Fin N → ℝ := fun i ↦ G.hyperbolicRoot i (ε i) S
  have hsum : policySum kStar = S := by rw [policySum_def, ← canonAggregateMap_def]; exact hmap
  have hSa : S + G.a ≠ 0 := by
    intro h0
    have hS_eq : S = -G.a := eq_neg_of_add_eq_zero_left h0
    rw [hS_eq, canonAggregateMap_neg_a] at hmap
    exact ha (neg_eq_zero.mp hmap.symm)
  have hmax_pos := G.maxSigma_pos hN
  have hS_le : ∀ i, |S + G.a| ≤ √(G.σ i + 1 / G.γ) - √(G.σ i) := fun i ↦
    hS.trans ((strictAntiOn_sqrt_add_inv_sub_sqrt G.γ_pos).antitoneOn
      (G.σ_pos i) hmax_pos (G.le_maxSigma hN i))
  have hk : ∀ i, kStar i ≠ 0 := fun i ↦ by
    have hΔ := G.hyperbolicDiscr_nonneg_of_abs_le i S (hS_le i)
    have hprod_ne : G.hyperbolicRoot i false S * G.hyperbolicRoot i true S ≠ 0 := by
      rw [G.hyperbolicRoot_mul i S hSa hΔ]; exact G.σ_ne_zero i
    cases hε : ε i <;> dsimp [kStar] <;> rw [hε]
    · exact left_ne_zero_of_mul hprod_ne
    · exact right_ne_zero_of_mul hprod_ne
  have hbranch : ∀ i, G.branchHMinus i (kStar i) + kStar i = S := fun i ↦ by
    refine (G.branchHMinus_add_eq_iff_hyperbolicRoot i S (kStar i) (hS_le i) hSa (hk i)).mpr ?_
    cases hε : ε i <;> [exact Or.inl (by dsimp [kStar]; rw [hε]);
      exact Or.inr (by dsimp [kStar]; rw [hε])]
  have habs_conv : |G.closedLoopGain kStar| < 1 / √G.γ := by
    rw [closedLoopGain_def, hsum, add_comm]
    exact hS.trans_lt (sqrt_add_inv_sub_sqrt_lt_inv_sqrt G.γ_pos hmax_pos)
  refine (G.isFNE_iff_forall_bestResponseFOC_of_abs_lt kStar habs_conv).mpr fun i ↦ ?_
  have hother : otherPolicySum kStar i = G.branchHMinus i (kStar i) := by
    have h1 : S = kStar i + otherPolicySum kStar i := by
      rw [← hsum]; exact policySum_eq_add_otherPolicySum kStar i
    linarith [hbranch i]
  rw [G.bestResponseFOC_eq_factorization i kStar (hk i), hother, sub_self, mul_zero, zero_mul]

end DiscountedLQGame

export DiscountedLQGame (branchHMinus branchHMinus_def branchHMinus_zero branchHPlus
  branchHPlus_def branchHPlus_zero bestResponseFOC_eq_factorization add_branchHPlus_eq
  add_branchHMinus_eq add_branchHMinus_eq_neg_div one_div_sqrt_lt_abs_add_branchHPlus
  one_lt_abs_add_branchHPlus abs_add_branchHMinus_le add_branchHMinus_neg_sqrt
  otherPolicySum_eq_branchHMinus_of_isFNE otherPolicySum_eq_branchHMinus_of_isStableFNE
  isStableFNE_of_otherPolicySum_eq_branchHMinus HasStabilizingWeights hasStabilizingWeights_def
  hasStabilizingWeights_iff not_hasStabilizingWeights_zero
  isStableFNE_of_isFNE_of_hasStabilizingWeights maxSigma maxSigma_def maxSigma_one le_maxSigma
  exists_eq_maxSigma maxSigma_pos isFNE_iff_branchHMinus_system hyperbolicDiscr
  hyperbolicDiscr_def hyperbolicDiscr_neg_a hyperbolicRoot hyperbolicRoot_def
  hyperbolicRoot_neg_a hyperbolicDiscr_nonneg_iff_or hyperbolicDiscr_nonneg_of_abs_le
  hyperbolicDiscr_nonneg_iff hyperbolicRoot_mul branchHMinus_add_eq_iff_hyperbolicRoot
  canonAggregateMap canonAggregateMap_def canonAggregateMap_zero canonAggregateMap_neg_a
  exists_canonAggregateMap_eq_of_isFNE isFNE_of_canonAggregateMap_eq)

/-! ### Source discrepancy witness -/

section ErrataWitness

private def line189ErratumGame : DiscountedLQGame 2 where
  a := 5 / 2
  γ := 4 / 5
  γ_pos := by norm_num
  γ_le_one := by norm_num
  σ := fun _ ↦ 1
  σ_pos := fun _ ↦ by norm_num
  r := fun _ ↦ 1
  r_pos := fun _ ↦ by norm_num

/-- Explicit two-player stable FNE witness ($a = 5/2$, $\gamma = 4/5$, $\sigma_i = 1$,
$k^\star = (-1, -1)$) showing that the inline quadratic printed before the hyperbolic root formula
evaluates to $1/20 \ne 0$ due to the missing $\gamma$ factor on $(S^\star + a)^2$, whereas the
corrected quadratic with $\gamma(S^\star + a)^2$ vanishes identically. -/
theorem line189PrintedQuadratic_ne_zero_witness :
    ∃ (G : DiscountedLQGame 2) (kStar : Fin 2 → ℝ),
      G.IsStableFNE kStar ∧
        let S := policySum kStar
        ∀ i : Fin 2,
          G.γ * (kStar i) ^ 2 * (S + G.a) + kStar i * (1 - (S + G.a) ^ 2) +
            G.γ * G.σ i * (S + G.a) = 1 / 20 ∧
          G.γ * (kStar i) ^ 2 * (S + G.a) + kStar i * (1 - (S + G.a) ^ 2) +
            G.γ * G.σ i * (S + G.a) ≠ 0 ∧
          G.γ * (kStar i) ^ 2 * (S + G.a) + kStar i * (1 - G.γ * (S + G.a) ^ 2) +
            G.γ * G.σ i * (S + G.a) = 0 := by
  refine ⟨line189ErratumGame, fun _ ↦ -1, ?_, fun i ↦ ?_⟩
  · rw [isStableFNE_iff_forall_bestResponseFOC_and_abs_lt]
    have hgain : line189ErratumGame.closedLoopGain (fun _ ↦ -1) = 1 / 2 := by
      simp [closedLoopGain_def, policySum_def, line189ErratumGame]; norm_num
    refine ⟨fun i ↦ ?_, by rw [hgain]; norm_num⟩
    rw [bestResponseFOC_eq_closedLoopGain, hgain]
    simp [line189ErratumGame]; norm_num
  · have hS : policySum (fun _ : Fin 2 ↦ (-1 : ℝ)) = -2 := by simp [policySum_def]
    dsimp only [line189ErratumGame]
    rw [hS]
    refine ⟨by norm_num, by norm_num, by norm_num⟩

end ErrataWitness

end Papers.arxiv_2606_13087
