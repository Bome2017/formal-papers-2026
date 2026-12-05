module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Yinjun-Wang, Madeleine Udell,
   "Convex Modeling of Price Cross-Impact over Time", arXiv:2609.04712,
   https://arxiv.org/abs/2609.04712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2609_04712.ConvexityNoManipulation

/-!
# Index-Roll Portfolio Optimization Problem and Asymmetric Causal Counterexamples

Formalizes the mathematical optimization components of Section 4.1 (`\label{s-exp-roll}`,
Equations `\eqref{e-roll}` and `\eqref{e-pnl}`) and the Appendix A counterexamples showing that
the asymmetric causal matrix $G_{ts}\mathbf{\Lambda}_s$
preserves diagonals but fails to be positive semidefinite or convex and admits negative-cost
round trips when liquidity varies over time.

## Main declarations

* `spreadCost`, `spreadCost_nonneg`, `spreadCost_convex`: bid/ask transaction cost
  $\psi_t(\mathbf{u}_t) = \mathbf{a}^\top |\mathbf{u}_t|$ and its convexity.
* `logisticVolumeShare`, `logisticVolumeShare_pos`, `logisticVolumeShare_lt_w0`,
  `logisticVolumeShare_strictMono`: logistic nearby-contract volume migration schedule
  $w_t = w_0 / (1 + \exp((c - e_t)/s))$.
* `empiricalCVaR` and `empiricalCVaR_convex`: empirical $\mathrm{CVaR}_\alpha$ via the
  Rockafellar–Uryasev variational formula and its convexity in the portfolio position.
* `indexRollObjective`, `indexRollFeasible`, `indexRollObjective_concave`,
  `indexRollFeasible_convex`, and `indexRollNetPnL`: concavity and feasible-set convexity of
  the index-roll optimization problem `\eqref{e-roll}` and realized net PnL `\eqref{e-pnl}`.
* `asymmetricCausalTwo`, `asymmetricCausalTwo_diag`, `asymmetricCausalTwo_det`,
  `asymmetricCausalTwo_det_neg`, `asymmetricCausalTwo_not_posSemidef`,
  `asymmetricCausalTwo_not_convex`, and `asymmetricCausalThree_negative_roundTrip`:
  Appendix A counterexamples showing indefiniteness and negative-cost round trips for the
  asymmetric causal model $G_{ts}\mathbf{\Lambda}_s$.

## Source correspondence

* `Introduction.tex`, Section 4.1 (`\label{s-exp-roll}`,
  `\eqref{e-roll}`, `\eqref{e-pnl}`).
* `Appendix.tex`, Appendix A.

## Formalization Notes

* In `Introduction.tex:209` and `Appendix.tex:1-21`, the $n = 1, T = 2$ matrix $\mathbf{M}$
  exhibits indefiniteness ($\det \mathbf{M} < 0$ for $\gamma_2 < \rho^2 \gamma_1 / 4$), whereas
  for $T = 2$ with $\gamma_1, \gamma_2 > 0$ and $\rho \in (0, 1]$ any round trip $u_1 + u_2 = 0$
  still has cost $u_1^2(\gamma_1(1 - \rho) + \gamma_2) \ge 0$; negative-cost round trips occur
  for $T \ge 3$ (`asymmetricCausalThree_negative_roundTrip`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_04712

open Matrix BigOperators

section IndexRollModel

variable {T n : ℕ}

/-- Linear bid/ask spread transaction cost $\psi_t(\mathbf{u}_t) = \sum_i a_i |u_{t,i}|$
(`\eqref{e-roll}`). -/
@[expose]
def spreadCost (askHalfSpread : Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, askHalfSpread i * |u i|

lemma spreadCost_def (askHalfSpread : Fin n → ℝ) :
    spreadCost askHalfSpread = fun u => ∑ i : Fin n, askHalfSpread i * |u i| :=
  rfl

@[simp]
lemma spreadCost_apply (askHalfSpread : Fin n → ℝ) (u : Fin n → ℝ) :
    spreadCost askHalfSpread u = ∑ i : Fin n, askHalfSpread i * |u i| :=
  rfl

lemma spreadCost_nonneg {askHalfSpread : Fin n → ℝ} (ha : ∀ i, 0 ≤ askHalfSpread i)
    (u : Fin n → ℝ) :
    0 ≤ spreadCost askHalfSpread u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (abs_nonneg _)

/-- For nonnegative half-spreads $a_i \ge 0$, the bid/ask cost $\psi_t$ is convex on
$\mathbb{R}^n$. -/
theorem spreadCost_convex {askHalfSpread : Fin n → ℝ} (ha : ∀ i, 0 ≤ askHalfSpread i) :
    ConvexOn ℝ Set.univ (spreadCost askHalfSpread) := by
  refine ⟨convex_univ, fun u _ v _ c d hc hd hcd => ?_⟩
  simp only [spreadCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have habs : |c * u i + d * v i| ≤ c * |u i| + d * |v i| := by
    calc
      |c * u i + d * v i| ≤ |c * u i| + |d * v i| := abs_add_le _ _
      _ = |c| * |u i| + |d| * |v i| := by rw [abs_mul, abs_mul]
      _ = c * |u i| + d * |v i| := by rw [abs_of_nonneg hc, abs_of_nonneg hd]
  calc
    askHalfSpread i * |c * u i + d * v i| ≤
        askHalfSpread i * (c * |u i| + d * |v i|) :=
      mul_le_mul_of_nonneg_left habs (ha i)
    _ = c * (askHalfSpread i * |u i|) + d * (askHalfSpread i * |v i|) := by ring

/-- Logistic nearby-contract volume share $w(e) = \frac{w_0}{1 + \exp((c - e)/s)}$ as a function
of business days remaining $e$ until the nearby contract's last trading day. -/
@[expose]
noncomputable def logisticVolumeShare (w₀ c s e : ℝ) : ℝ :=
  w₀ / (1 + Real.exp ((c - e) / s))

lemma logisticVolumeShare_def :
    logisticVolumeShare = fun w₀ c s e => w₀ / (1 + Real.exp ((c - e) / s)) :=
  rfl

@[simp]
lemma logisticVolumeShare_apply (w₀ c s e : ℝ) :
    logisticVolumeShare w₀ c s e = w₀ / (1 + Real.exp ((c - e) / s)) :=
  rfl

lemma logisticVolumeShare_pos {w₀ c s e : ℝ} (hw₀ : 0 < w₀) :
    0 < logisticVolumeShare w₀ c s e := by
  rw [logisticVolumeShare_apply]
  exact div_pos hw₀ (by positivity)

lemma logisticVolumeShare_lt_w0 {w₀ c s e : ℝ} (hw₀ : 0 < w₀) :
    logisticVolumeShare w₀ c s e < w₀ := by
  rw [logisticVolumeShare_apply, div_lt_iff₀ (by positivity)]
  have hexp : 0 < Real.exp ((c - e) / s) := Real.exp_pos _
  nlinarith

/-- As business days remaining $e$ increases, the nearby contract's volume share $w(e)$ strictly
increases (equivalently, volume migrates from nearby to deferred as expiry approaches). -/
theorem logisticVolumeShare_strictMono {w₀ c s : ℝ} (hw₀ : 0 < w₀) (hs : 0 < s) :
    StrictMono (logisticVolumeShare w₀ c s) := by
  intro e₁ e₂ he
  rw [logisticVolumeShare_apply, logisticVolumeShare_apply]
  refine div_lt_div_of_pos_left hw₀ (by positivity) ?_
  have harg : (c - e₂) / s < (c - e₁) / s := div_lt_div_of_pos_right (by linarith) hs
  linarith [Real.exp_lt_exp.mpr harg]

/-- Scenario Conditional Value-at-Risk $\mathrm{CVaR}_\alpha(-\tilde{\mathbf{r}}^\top \mathbf{x})$
over $N$ historical return scenarios via the Rockafellar–Uryasev variational formula:
$$\mathrm{CVaR}_\alpha(-\tilde{\mathbf{r}}^\top \mathbf{x}) =
  \inf_{\eta \in \mathbb{R}} \left\{ \eta + \frac{1}{(1 - \alpha) N}
  \sum_{k=1}^N \max\big(-(\tilde{\mathbf{r}}^{(k)})^\top \mathbf{x} - \eta, 0\big) \right\}.$$ -/
@[expose]
noncomputable def empiricalCVaR {N : ℕ} (α : ℝ) (scenarios : Fin N → Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun η : ℝ =>
    η + ((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, max (-(scenarios k ⬝ᵥ x) - η) 0)

lemma empiricalCVaR_def {N : ℕ} (α : ℝ) (scenarios : Fin N → Fin n → ℝ) (x : Fin n → ℝ) :
    empiricalCVaR α scenarios x =
      sInf (Set.range fun η : ℝ =>
        η + ((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, max (-(scenarios k ⬝ᵥ x) - η) 0) :=
  rfl

private lemma cvar_obj_bddBelow {N : ℕ} [NeZero N] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (scenarios : Fin N → Fin n → ℝ) (x : Fin n → ℝ) :
    BddBelow (Set.range fun η : ℝ =>
      η + ((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, max (-(scenarios k ⬝ᵥ x) - η) 0) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcoeff : 0 < ((1 - α) * (N : ℝ))⁻¹ := by positivity
  refine ⟨-((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, |scenarios k ⬝ᵥ x|, ?_⟩
  rintro _ ⟨η, rfl⟩
  by_cases hη : 0 ≤ η
  · have hsum_nonneg : 0 ≤ ∑ k : Fin N, max (-(scenarios k ⬝ᵥ x) - η) 0 :=
      Finset.sum_nonneg fun k _ => le_max_right _ _
    have hneg_sum : -((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, |scenarios k ⬝ᵥ x| ≤ 0 := by
      have : 0 ≤ ((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, |scenarios k ⬝ᵥ x| :=
        mul_nonneg hcoeff.le (Finset.sum_nonneg fun k _ => abs_nonneg _)
      linarith
    have hterm : 0 ≤ ((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, max (-(scenarios k ⬝ᵥ x) - η) 0 :=
      mul_nonneg hcoeff.le hsum_nonneg
    linarith
  · push Not at hη
    have hsum_ge :
        -∑ k : Fin N, |scenarios k ⬝ᵥ x| - (N : ℝ) * η ≤
          ∑ k : Fin N, max (-(scenarios k ⬝ᵥ x) - η) 0 := by
      have h1 :
          (∑ k : Fin N, (-|scenarios k ⬝ᵥ x| - η)) =
            -∑ k : Fin N, |scenarios k ⬝ᵥ x| - (N : ℝ) * η := by
        simp [Finset.sum_sub_distrib, Finset.sum_neg_distrib, nsmul_eq_mul]
      rw [← h1]
      refine Finset.sum_le_sum fun k _ => ?_
      have habs : -|scenarios k ⬝ᵥ x| ≤ -(scenarios k ⬝ᵥ x) :=
        neg_le_neg (le_abs_self _)
      exact le_trans (by linarith) (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hcoeff.le
    have hcancel : ((1 - α) * (N : ℝ))⁻¹ * ((N : ℝ) * η) = (1 - α)⁻¹ * η := by
      field_simp [hN.ne', h1α.ne']
    have hη_term : 0 ≤ η - (1 - α)⁻¹ * η := by
      have : η - (1 - α)⁻¹ * η = (-η) * (α / (1 - α)) := by
        field_simp [h1α.ne']
        ring
      rw [this]
      exact mul_nonneg (by linarith) (div_nonneg hα0 h1α.le)
    linarith

/-- Scenario $\mathrm{CVaR}_\alpha(-\tilde{\mathbf{r}}^\top \mathbf{x})$ is convex in the
portfolio holdings vector $\mathbf{x} \in \mathbb{R}^n$ for any $\alpha \in [0, 1)$ and
$N \ge 1$. -/
theorem empiricalCVaR_convex {N : ℕ} [NeZero N] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (scenarios : Fin N → Fin n → ℝ) :
    ConvexOn ℝ Set.univ (empiricalCVaR α scenarios) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoeff : 0 < ((1 - α) * (N : ℝ))⁻¹ := by positivity
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd => ?_⟩
  let f (z : Fin n → ℝ) (η : ℝ) : ℝ :=
    η + ((1 - α) * (N : ℝ))⁻¹ * ∑ k : Fin N, max (-(scenarios k ⬝ᵥ z) - η) 0
  have hbdd := cvar_obj_bddBelow hα0 hα1 scenarios (c • x + d • y)
  have hne : (Set.range (f (c • x + d • y))).Nonempty := Set.range_nonempty _
  rw [empiricalCVaR_def, empiricalCVaR_def, empiricalCVaR_def]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨η₁, rfl⟩, hη₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (sInf (Set.range (f x))) hε2)
  obtain ⟨_, ⟨η₂, rfl⟩, hη₂⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (sInf (Set.range (f y))) hε2)
  have hle_inf : sInf (Set.range (f (c • x + d • y))) ≤ f (c • x + d • y) (c * η₁ + d * η₂) :=
    csInf_le hbdd ⟨c * η₁ + d * η₂, rfl⟩
  have hpt : f (c • x + d • y) (c * η₁ + d * η₂) ≤ c * f x η₁ + d * f y η₂ := by
    dsimp only [f]
    have hsum :
        (∑ k : Fin N, max (-(scenarios k ⬝ᵥ (c • x + d • y)) - (c * η₁ + d * η₂)) 0) ≤
          c * ∑ k : Fin N, max (-(scenarios k ⬝ᵥ x) - η₁) 0 +
            d * ∑ k : Fin N, max (-(scenarios k ⬝ᵥ y) - η₂) 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hdot :
          -(scenarios k ⬝ᵥ (c • x + d • y)) - (c * η₁ + d * η₂) =
            c * (-(scenarios k ⬝ᵥ x) - η₁) + d * (-(scenarios k ⬝ᵥ y) - η₂) := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      rw [hdot]
      refine max_le ?_ ?_
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hd)
      · exact add_nonneg
          (mul_nonneg hc (le_max_right _ _))
          (mul_nonneg hd (le_max_right _ _))
    have hmul := mul_le_mul_of_nonneg_left hsum hcoeff.le
    linarith
  have hcombo :
      c * f x η₁ + d * f y η₂ ≤
        c * (sInf (Set.range (f x)) + ε / 2) + d * (sInf (Set.range (f y)) + ε / 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left hη₁.le hc)
      (mul_le_mul_of_nonneg_left hη₂.le hd)
  have heps :
      c * (sInf (Set.range (f x)) + ε / 2) + d * (sInf (Set.range (f y)) + ε / 2) ≤
        c * sInf (Set.range (f x)) + d * sInf (Set.range (f y)) + ε := by
    calc
      c * (sInf (Set.range (f x)) + ε / 2) + d * (sInf (Set.range (f y)) + ε / 2) =
          c * sInf (Set.range (f x)) + d * sInf (Set.range (f y)) + (c + d) * (ε / 2) := by ring
      _ = c * sInf (Set.range (f x)) + d * sInf (Set.range (f y)) + 1 * (ε / 2) := by rw [hcd]
      _ ≤ c * sInf (Set.range (f x)) + d * sInf (Set.range (f y)) + ε := by linarith
  simp only [smul_eq_mul]
  linarith

/-- Objective function of the index-roll positioning problem (`\eqref{e-roll}`):
$$\sum_{t=1}^T \mathbf{r}_t^\top \mathbf{x}_t - \phi^{\mathrm{imp}}(\mathbf{u})
  - \sum_{t=1}^T \psi_t(\mathbf{u}_t).$$ -/
@[expose]
noncomputable def indexRollObjective (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (r : Fin T → Fin n → ℝ) (askHalfSpread : Fin n → ℝ)
    (u : Fin T → Fin n → ℝ) : ℝ :=
  (∑ t : Fin T, r t ⬝ᵥ holdings 0 u t.succ) -
    transientImpactCost τ β a Λ u -
    ∑ t : Fin T, spreadCost askHalfSpread (u t)

lemma indexRollObjective_def (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (r : Fin T → Fin n → ℝ) (askHalfSpread : Fin n → ℝ)
    (u : Fin T → Fin n → ℝ) :
    indexRollObjective τ β a Λ r askHalfSpread u =
      (∑ t : Fin T, r t ⬝ᵥ holdings 0 u t.succ) -
        transientImpactCost τ β a Λ u -
        ∑ t : Fin T, spreadCost askHalfSpread (u t) :=
  rfl

/-- Realized net profit and loss (`\eqref{e-pnl}`):
$$\mathrm{net} = \sum_{t=1}^T (\mathbf{r}_t^{\mathrm{realized}})^\top \mathbf{x}_t
  - \phi^{\mathrm{imp}}(\mathbf{u}) - \sum_{t=1}^T \mathbf{a}^\top |\mathbf{u}_t|.$$ -/
@[expose]
noncomputable def indexRollNetPnL (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (rRealized : Fin T → Fin n → ℝ) (askHalfSpread : Fin n → ℝ)
    (u : Fin T → Fin n → ℝ) : ℝ :=
  indexRollObjective τ β a Λ rRealized askHalfSpread u

lemma indexRollNetPnL_def (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (rRealized : Fin T → Fin n → ℝ) (askHalfSpread : Fin n → ℝ)
    (u : Fin T → Fin n → ℝ) :
    indexRollNetPnL τ β a Λ rRealized askHalfSpread u =
      (∑ t : Fin T, rRealized t ⬝ᵥ holdings 0 u t.succ) -
        transientImpactCost τ β a Λ u -
        ∑ t : Fin T, spreadCost askHalfSpread (u t) :=
  rfl

private lemma holdings_zero_linear (c d : ℝ) (u v : Fin T → Fin n → ℝ) (k : Fin (T + 1)) :
    holdings 0 (c • u + d • v) k = c • holdings 0 u k + d • holdings 0 v k := by
  refine Fin.inductionOn k ?_ ?_
  · simp
  · intro t ih
    simp only [holdings_succ, ih, Pi.add_apply, Pi.smul_apply]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The index-roll maximization objective (`\eqref{e-roll}`) is concave in the trade trajectory
$\mathbf{u}$ (equivalently, its negation is convex). -/
theorem indexRollObjective_concave {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef)
    (r : Fin T → Fin n → ℝ) {askHalfSpread : Fin n → ℝ}
    (hspread : ∀ i, 0 ≤ askHalfSpread i) :
    ConcaveOn ℝ Set.univ (indexRollObjective τ β a Λ r askHalfSpread) := by
  have himp := transientImpactCost_convex hτ hβ ha hΛ
  have hsp := spreadCost_convex hspread
  refine ⟨convex_univ, fun u _ v _ c d hc hd hcd => ?_⟩
  simp only [indexRollObjective_def, holdings_zero_linear, smul_eq_mul]
  have hlin :
      (∑ t : Fin T, r t ⬝ᵥ (c • holdings 0 u t.succ + d • holdings 0 v t.succ)) =
        c * (∑ t : Fin T, r t ⬝ᵥ holdings 0 u t.succ) +
          d * (∑ t : Fin T, r t ⬝ᵥ holdings 0 v t.succ) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  have himp_le :
      transientImpactCost τ β a Λ (c • u + d • v) ≤
        c * transientImpactCost τ β a Λ u + d * transientImpactCost τ β a Λ v :=
    himp.2 trivial trivial hc hd hcd
  have hsp_le :
      (∑ t : Fin T, spreadCost askHalfSpread ((c • u + d • v) t)) ≤
        c * (∑ t : Fin T, spreadCost askHalfSpread (u t)) +
          d * (∑ t : Fin T, spreadCost askHalfSpread (v t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    simpa [smul_eq_mul] using hsp.2 trivial trivial hc hd hcd
  linarith

/-- Feasible set of the index-roll positioning problem (`\eqref{e-roll}`):
round-trip terminal condition $\mathbf{x}_T = \mathbf{0}$, dollar-neutral spread constraint
$\mathbf{1}^\top \mathbf{x}_t = 0$, gross notional cap $\|\mathbf{x}_t\|_1 \le x^{\max}$, and daily
scenario risk cap $\mathrm{CVaR}_\alpha(-\tilde{\mathbf{r}}^\top \mathbf{x}_t) \le r^{\max}$. -/
@[expose]
def indexRollFeasible {N : ℕ} (α xMax rMax : ℝ) (scenarios : Fin N → Fin n → ℝ) :
    Set (Fin T → Fin n → ℝ) :=
  {u | IsRoundTrip u ∧
    (∀ t : Fin T, ∑ i : Fin n, holdings 0 u t.succ i = 0) ∧
    (∀ t : Fin T, ∑ i : Fin n, |holdings 0 u t.succ i| ≤ xMax) ∧
    (∀ t : Fin T, empiricalCVaR α scenarios (holdings 0 u t.succ) ≤ rMax)}

/-- The feasible set of the index-roll positioning problem (`\eqref{e-roll}`) is convex. -/
theorem indexRollFeasible_convex {N : ℕ} [NeZero N] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (xMax rMax : ℝ) (scenarios : Fin N → Fin n → ℝ) :
    Convex ℝ (indexRollFeasible (T := T) α xMax rMax scenarios) := by
  have hcvar := empiricalCVaR_convex hα0 hα1 scenarios
  rintro u ⟨hu_rt, hu_neut, hu_l1, hu_risk⟩ v ⟨hv_rt, hv_neut, hv_l1, hv_risk⟩ c d hc hd hcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Pi.zero_apply]
    have h1 : (∑ t : Fin T, u t i) = 0 := by simpa [Finset.sum_apply] using congrFun hu_rt i
    have h2 : (∑ t : Fin T, v t i) = 0 := by simpa [Finset.sum_apply] using congrFun hv_rt i
    rw [h1, h2]
    ring
  · intro t
    rw [holdings_zero_linear]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu_neut t, hv_neut t, mul_zero, add_zero]
  · intro t
    rw [holdings_zero_linear]
    calc
      (∑ i : Fin n, |(c • holdings 0 u t.succ + d • holdings 0 v t.succ) i|) ≤
          ∑ i : Fin n, (c * |holdings 0 u t.succ i| + d * |holdings 0 v t.succ i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          |c * holdings 0 u t.succ i + d * holdings 0 v t.succ i| ≤
              |c * holdings 0 u t.succ i| + |d * holdings 0 v t.succ i| := abs_add_le _ _
          _ = c * |holdings 0 u t.succ i| + d * |holdings 0 v t.succ i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      _ = c * (∑ i : Fin n, |holdings 0 u t.succ i|) +
            d * (∑ i : Fin n, |holdings 0 v t.succ i|) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ c * xMax + d * xMax :=
        add_le_add (mul_le_mul_of_nonneg_left (hu_l1 t) hc)
          (mul_le_mul_of_nonneg_left (hv_l1 t) hd)
      _ = (c + d) * xMax := by ring
      _ = xMax := by rw [hcd, one_mul]
  · intro t
    rw [holdings_zero_linear]
    have hcv := hcvar.2 (Set.mem_univ (holdings 0 u t.succ))
      (Set.mem_univ (holdings 0 v t.succ)) hc hd hcd
    simp only [smul_eq_mul] at hcv
    calc
      empiricalCVaR α scenarios (c • holdings 0 u t.succ + d • holdings 0 v t.succ) ≤
          c * empiricalCVaR α scenarios (holdings 0 u t.succ) +
            d * empiricalCVaR α scenarios (holdings 0 v t.succ) := hcv
      _ ≤ c * rMax + d * rMax :=
        add_le_add (mul_le_mul_of_nonneg_left (hu_risk t) hc)
          (mul_le_mul_of_nonneg_left (hv_risk t) hd)
      _ = (c + d) * rMax := by ring
      _ = rMax := by rw [hcd, one_mul]

end IndexRollModel

section AppendixCounterexamples

/-- Appendix A: $2 \times 2$ symmetrized causal impact matrix for
$n = 1, T = 2$,
$$\mathbf{M} = \begin{bmatrix} \gamma_1 & \frac{\rho \gamma_1}{2} \\
  \frac{\rho \gamma_1}{2} & \gamma_2 \end{bmatrix},$$
where trade at $s$ displaces prices in proportion to the liquidity $\gamma_s$
prevailing at $s$. -/
@[expose]
noncomputable def asymmetricCausalTwo (γ₁ γ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => γ₁
    | 0, 1 => ρ * γ₁ / 2
    | 1, 0 => ρ * γ₁ / 2
    | 1, 1 => γ₂

lemma asymmetricCausalTwo_def (γ₁ γ₂ ρ : ℝ) :
    asymmetricCausalTwo γ₁ γ₂ ρ =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => γ₁
        | 0, 1 => ρ * γ₁ / 2
        | 1, 0 => ρ * γ₁ / 2
        | 1, 1 => γ₂ :=
  rfl

@[simp]
lemma asymmetricCausalTwo_zero_zero (γ₁ γ₂ ρ : ℝ) :
    asymmetricCausalTwo γ₁ γ₂ ρ 0 0 = γ₁ :=
  rfl

@[simp]
lemma asymmetricCausalTwo_zero_one (γ₁ γ₂ ρ : ℝ) :
    asymmetricCausalTwo γ₁ γ₂ ρ 0 1 = ρ * γ₁ / 2 :=
  rfl

@[simp]
lemma asymmetricCausalTwo_one_zero (γ₁ γ₂ ρ : ℝ) :
    asymmetricCausalTwo γ₁ γ₂ ρ 1 0 = ρ * γ₁ / 2 :=
  rfl

@[simp]
lemma asymmetricCausalTwo_one_one (γ₁ γ₂ ρ : ℝ) :
    asymmetricCausalTwo γ₁ γ₂ ρ 1 1 = γ₂ :=
  rfl

/-- **Appendix A**: $\mathbf{M}$ preserves the single-period self-impact diagonals
$\gamma_1$ and $\gamma_2$. -/
theorem asymmetricCausalTwo_diag (γ₁ γ₂ ρ : ℝ) :
    asymmetricCausalTwo γ₁ γ₂ ρ 0 0 = γ₁ ∧ asymmetricCausalTwo γ₁ γ₂ ρ 1 1 = γ₂ :=
  ⟨rfl, rfl⟩

/-- **Appendix A**: determinant identity
$$\det \mathbf{M} = \gamma_1 \gamma_2 - \frac{\rho^2 \gamma_1^2}{4}.$$ -/
theorem asymmetricCausalTwo_det (γ₁ γ₂ ρ : ℝ) :
    (asymmetricCausalTwo γ₁ γ₂ ρ).det = γ₁ * γ₂ - ρ ^ 2 * γ₁ ^ 2 / 4 := by
  rw [Matrix.det_fin_two]
  simp only [asymmetricCausalTwo_zero_zero, asymmetricCausalTwo_zero_one,
    asymmetricCausalTwo_one_zero, asymmetricCausalTwo_one_one]
  ring

/-- **Appendix A**: whenever $\gamma_1 > 0$ and $\gamma_2 < \rho^2 \gamma_1 / 4$ (an illiquid
period followed by a sufficiently liquid period), $\det \mathbf{M} < 0$. -/
theorem asymmetricCausalTwo_det_neg {γ₁ γ₂ ρ : ℝ} (hγ₁ : 0 < γ₁)
    (hliq : γ₂ < ρ ^ 2 * γ₁ / 4) :
    (asymmetricCausalTwo γ₁ γ₂ ρ).det < 0 := by
  rw [asymmetricCausalTwo_det]
  have hmul := mul_lt_mul_of_pos_left hliq hγ₁
  have hsq : γ₁ * (ρ ^ 2 * γ₁ / 4) = ρ ^ 2 * γ₁ ^ 2 / 4 := by ring
  linarith

/-- **Appendix A**: whenever $\gamma_1 > 0$ and $\gamma_2 < \rho^2 \gamma_1 / 4$, the asymmetric
causal matrix $\mathbf{M}$ fails to be positive semidefinite, with explicit negative quadratic
cost on $\mathbf{u} = (-\rho/2, 1)$. -/
theorem asymmetricCausalTwo_not_posSemidef {γ₁ γ₂ ρ : ℝ} (hγ₁ : 0 < γ₁)
    (hliq : γ₂ < ρ ^ 2 * γ₁ / 4) :
    ¬ (asymmetricCausalTwo γ₁ γ₂ ρ).PosSemidef := by
  have _ := hγ₁
  intro hpsd
  let u : Fin 2 → ℝ := ![(-ρ / 2), 1]
  have hnonneg := hpsd.dotProduct_mulVec_nonneg u
  simp only [star_trivial] at hnonneg
  have hquad : u ⬝ᵥ (asymmetricCausalTwo γ₁ γ₂ ρ *ᵥ u) = γ₂ - ρ ^ 2 * γ₁ / 4 := by
    simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, asymmetricCausalTwo_zero_zero,
      asymmetricCausalTwo_zero_one, asymmetricCausalTwo_one_zero, asymmetricCausalTwo_one_one]
    ring
  linarith

/-- **Appendix A**: the quadratic cost $u \mapsto u^\top \mathbf{M} u$ fails to be convex
whenever $\gamma_1 > 0$ and $\gamma_2 < \rho^2 \gamma_1 / 4$. -/
theorem asymmetricCausalTwo_not_convex {γ₁ γ₂ ρ : ℝ} (hγ₁ : 0 < γ₁)
    (hliq : γ₂ < ρ ^ 2 * γ₁ / 4) :
    ¬ ConvexOn ℝ Set.univ (singlePeriodCost (asymmetricCausalTwo γ₁ γ₂ ρ)) := by
  have _ := hγ₁
  intro hconv
  let u : Fin 2 → ℝ := ![(-ρ / 2), 1]
  have hquad : singlePeriodCost (asymmetricCausalTwo γ₁ γ₂ ρ) u = γ₂ - ρ ^ 2 * γ₁ / 4 := by
    simp only [u, singlePeriodCost_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      asymmetricCausalTwo_zero_zero, asymmetricCausalTwo_zero_one,
      asymmetricCausalTwo_one_zero, asymmetricCausalTwo_one_one]
    ring
  have hmid := hconv.2 (Set.mem_univ u) (Set.mem_univ (-u))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by
    ext i
    simp [smul_eq_mul]
  have hcost_zero : singlePeriodCost (asymmetricCausalTwo γ₁ γ₂ ρ) 0 = 0 := by
    simp [singlePeriodCost_apply]
  have hcost_neg :
      singlePeriodCost (asymmetricCausalTwo γ₁ γ₂ ρ) (-u) =
        singlePeriodCost (asymmetricCausalTwo γ₁ γ₂ ρ) u := by
    simp [singlePeriodCost_apply, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  rw [hzero, hcost_zero, hcost_neg, hquad] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- **Section 3.2 & Appendix A**: explicit $3$-period single-contract round-trip counterexample
($u_0 + u_1 + u_2 = 0$, $\mathbf{u} = (1, -2, 1)$) showing that the asymmetric causal cost
$\sum_{t=0}^2 \sum_{s \le t} k(a_t - a_s) \gamma_s u_t u_s$ with time-varying liquidity
$\gamma = (1, 1/100, 1/100)$ and dates $a = (0, 1/5, 10)$ under the paper's kernel parameters
$(\tau, \beta) = (1, 1/2)$ has strictly negative cost (illegal price manipulation). -/
theorem asymmetricCausalThree_negative_roundTrip :
    let a : Fin 3 → ℝ := ![0, (1 / 5 : ℝ), 10]
    let γ : Fin 3 → ℝ := ![1, (1 / 100 : ℝ), (1 / 100 : ℝ)]
    let u : Fin 3 → Fin 1 → ℝ := ![![1], ![(-2 : ℝ)], ![1]]
    IsRoundTrip u ∧
      (∑ t : Fin 3, ∑ s ∈ Finset.univ.filter (fun s : Fin 3 => s ≤ t),
        powerLawKernel 1 (1 / 2) (a t - a s) * γ s * u t 0 * u s 0) < 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    simp [Fin.sum_univ_three]
    norm_num
  · have hfilter0 :
        Finset.univ.filter (fun s : Fin 3 => s ≤ (0 : Fin 3)) = {(0 : Fin 3)} := by
      decide
    have hfilter1 :
        Finset.univ.filter (fun s : Fin 3 => s ≤ (1 : Fin 3)) = {(0 : Fin 3), (1 : Fin 3)} := by
      decide
    have hfilter2 :
        Finset.univ.filter (fun s : Fin 3 => s ≤ (2 : Fin 3)) =
          {(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)} := by
      decide
    rw [Fin.sum_univ_three, hfilter0, hfilter1, hfilter2]
    simp only [Finset.sum_singleton, Finset.sum_insert (by decide : (0 : Fin 3) ∉ {(1 : Fin 3)}),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ {(1 : Fin 3), (2 : Fin 3)}),
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ {(2 : Fin 3)}),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      sub_self, powerLawKernel_zero]
    have hk1 : powerLawKernel 1 (1 / 2) ((1 / 5 : ℝ) - 0) = (Real.sqrt (6 / 5 : ℝ))⁻¹ := by
      rw [powerLawKernel_apply]
      norm_num [Real.rpow_neg, Real.sqrt_eq_rpow]
    have hk2 : powerLawKernel 1 (1 / 2) ((10 : ℝ) - 0) = (Real.sqrt (11 : ℝ))⁻¹ := by
      rw [powerLawKernel_apply]
      norm_num [Real.rpow_neg, Real.sqrt_eq_rpow]
    have hk3 : powerLawKernel 1 (1 / 2) ((10 : ℝ) - (1 / 5 : ℝ)) =
        (Real.sqrt (54 / 5 : ℝ))⁻¹ := by
      rw [powerLawKernel_apply]
      norm_num [Real.rpow_neg, Real.sqrt_eq_rpow]
    rw [hk1, hk2, hk3]
    have hsq1 : (6 / 5 : ℝ) < (11 / 10 : ℝ) ^ 2 := by norm_num
    have hsqrt1 : Real.sqrt (6 / 5 : ℝ) < 11 / 10 :=
      (Real.sqrt_lt' (by norm_num)).mpr hsq1
    have hinv1 : 10 / 11 < (Real.sqrt (6 / 5 : ℝ))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      linarith
    have hsq2 : (3 : ℝ) ^ 2 < 11 := by norm_num
    have hsqrt2 : (3 : ℝ) < Real.sqrt 11 := (Real.lt_sqrt (by norm_num)).mpr hsq2
    have hinv2 : (Real.sqrt 11)⁻¹ < 1 / 3 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    have hinv3_pos : 0 < (Real.sqrt (54 / 5 : ℝ))⁻¹ := by positivity
    linarith

end AppendixCounterexamples

end Papers.arxiv_2609_04712
