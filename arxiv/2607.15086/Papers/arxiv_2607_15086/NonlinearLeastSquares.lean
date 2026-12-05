module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Nonlinear Least Squares Existence and Stability Bounds

This module formalizes the nonlinear least squares existence and a priori norm-bound lemma from
Eddy de Leon and Caroline Lasser, *Residual-Based Time Discretization on Nonlinear Approximation
Manifolds: Analysis and Gaussian Applications* (`arXiv:2607.15086v1`), generalized to bounded
linear maps into arbitrary inner product spaces $H$ over $\mathbb{R}$ or $\mathbb{C}$ without
finite-dimensionality assumptions on $H$. All declarations in this module are proved
unconditionally under standard Lean axioms.

1. **Infinite-dimensional singular-value coercivity bridge**:
   - `Papers.arxiv_2607_15086.le_singularValue_last_iff`: identifies
     $\sigma_0 \le a_{p-1}(T)$ (via `ContinuousLinearMap.singularValue`) with uniform coercivity
     $\forall x,\, \sigma_0 \lVert x \rVert \le \lVert T x \rVert$ for bounded linear maps
     $T : \mathbb{k}^p \to_L H$ into an arbitrary inner product space $H$.
2. **Nonlinear least squares existence and norm bound**:
   - `Papers.arxiv_2607_15086.exists_isMinOn_nonlinearLeastSquares` and
     `Papers.arxiv_2607_15086.norm_le_of_isMinOn_nonlinearLeastSquares` (plus `_of_mul_lt`
     variants): existence of a global minimizer and the a priori norm bound
     $\lVert \theta \rVert \le 2 \lVert b(0) \rVert / (\sigma_0 - \lambda h)$ under the sharp
     strict step-size restriction $h < \sigma_0 / \lambda$.
3. **Boundary counterexamples at $h = \sigma_0 / \lambda$**:
   - `Papers.arxiv_2607_15086.exists_no_minimizer_nonlinearLeastSquares_at_boundary`,
     `Papers.arxiv_2607_15086.exists_no_minimizer_nonlinearLeastSquares_at_boundary_euclidean`,
     and `Papers.arxiv_2607_15086.exists_large_minimizer_nonlinearLeastSquares_at_boundary`:
     explicit counterexamples showing that at the equality endpoint $h = \sigma_0 / \lambda$,
     global minimizers can fail to exist or can have arbitrarily large norm.

## Main declarations

- `Papers.arxiv_2607_15086.le_singularValue_last_iff`
- `Papers.arxiv_2607_15086.exists_isMinOn_nonlinearLeastSquares`
- `Papers.arxiv_2607_15086.norm_le_of_isMinOn_nonlinearLeastSquares`
- `Papers.arxiv_2607_15086.exists_isMinOn_nonlinearLeastSquares_of_mul_lt`
- `Papers.arxiv_2607_15086.norm_le_of_isMinOn_nonlinearLeastSquares_of_mul_lt`
- `Papers.arxiv_2607_15086.exists_no_minimizer_nonlinearLeastSquares_at_boundary`
- `Papers.arxiv_2607_15086.exists_no_minimizer_nonlinearLeastSquares_at_boundary_euclidean`
- `Papers.arxiv_2607_15086.exists_large_minimizer_nonlinearLeastSquares_at_boundary`

## Source correspondence

- `main.tex` (`arXiv:2607.15086v1`):
  - Appendix B, Lemma B.1:
    `Papers.arxiv_2607_15086.le_singularValue_last_iff`,
    `Papers.arxiv_2607_15086.exists_isMinOn_nonlinearLeastSquares`,
    `Papers.arxiv_2607_15086.norm_le_of_isMinOn_nonlinearLeastSquares`,
    `Papers.arxiv_2607_15086.exists_isMinOn_nonlinearLeastSquares_of_mul_lt`,
    `Papers.arxiv_2607_15086.norm_le_of_isMinOn_nonlinearLeastSquares_of_mul_lt`,
    `Papers.arxiv_2607_15086.exists_no_minimizer_nonlinearLeastSquares_at_boundary`,
    `Papers.arxiv_2607_15086.exists_no_minimizer_nonlinearLeastSquares_at_boundary_euclidean`,
    `Papers.arxiv_2607_15086.exists_large_minimizer_nonlinearLeastSquares_at_boundary`.

## Formalization Notes

- In Appendix B, Lemma B.1 (`\label{lem:least}`, `arXiv:2607.15086v1`), the statement writes
  $h \le \sigma_0 / \lambda$, whereas the proof requires the strict inequality
  $h < \sigma_0 / \lambda$ for coercivity and positivity of the denominator
  $\sigma_0 - \lambda h$. At the boundary $h = \sigma_0 / \lambda$, minimizers need not exist
  (`exists_no_minimizer_nonlinearLeastSquares_at_boundary`,
  `exists_no_minimizer_nonlinearLeastSquares_at_boundary_euclidean`) and, when they exist, need
  not satisfy a norm bound (`exists_large_minimizer_nonlinearLeastSquares_at_boundary`). Here the
  existence and norm-bound results are stated under the sharp strict inequality
  $h < \sigma_0 / \lambda$.
-/

public section

open Set
open scoped NNReal Topology

namespace Papers.arxiv_2607_15086

/-! ### Singular-Value Coercivity Bridge -/

section SingularValueBridge

/-- **Coercivity bridge for the smallest singular value on `EuclideanSpace 𝕜 (Fin p)`**:
for `0 < p`, `0 ≤ σ₀`, and a bounded linear map `T : EuclideanSpace 𝕜 (Fin p) →L[𝕜] H` into an
arbitrary inner product space `H` over `ℝ` or `ℂ` (with no finite-dimensionality assumption on
`H`), `σ₀ ≤ T.singularValue (p - 1)` holds if and only if `T` is uniformly `σ₀`-coercive on
`EuclideanSpace 𝕜 (Fin p)`. -/
theorem le_singularValue_last_iff {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : ℕ} (hp : 0 < p) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    (T : EuclideanSpace 𝕜 (Fin p) →L[𝕜] H) :
    σ₀ ≤ (T.singularValue (p - 1) : ℝ) ↔ ∀ x, σ₀ * ‖x‖ ≤ ‖T x‖ := by
  constructor
  · intro hσ x
    rcases hσ₀.eq_or_lt with rfl | hσ₀_pos
    · simp
    have hsub_coer : ∀ t : ℝ, 0 ≤ t → t < σ₀ → ∀ y, t * ‖y‖ ≤ ‖T y‖ := by
      intro t ht htσ y
      have hlt : ∀ k < p, t < (T.singularValue k : ℝ) := by
        intro k hk
        have hkp : k ≤ p - 1 := Nat.le_pred_of_lt hk
        have hant : T.singularValue (p - 1) ≤ T.singularValue k := T.antitone_singularValue hkp
        exact lt_of_lt_of_le (lt_of_lt_of_le htσ hσ) (NNReal.coe_le_coe.mpr hant)
      obtain ⟨V, hV_rank, hV_coer⟩ :=
        (TauCeti.HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜)
          (E := EuclideanSpace 𝕜 (Fin p)) (F := H)).exists_rank_eq_coercive T ht hlt
      have hV_finrank : Module.finrank 𝕜 V = p := by
        have h := congrArg Cardinal.toNat hV_rank
        simpa [Module.finrank] using h
      have hV_top : V = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (hV_finrank.trans (finrank_euclideanSpace_fin (𝕜 := 𝕜)).symm)
      exact hV_coer y (hV_top ▸ Submodule.mem_top)
    by_contra! hlt
    have hx_pos : 0 < ‖x‖ := by
      by_contra! hx0
      have hx0' : ‖x‖ = 0 := le_antisymm hx0 (norm_nonneg _)
      rw [hx0', mul_zero] at hlt
      exact (norm_nonneg (T x)).not_gt hlt
    have hdiv : ‖T x‖ / ‖x‖ < σ₀ := (div_lt_iff₀ hx_pos).mpr hlt
    set t : ℝ := (‖T x‖ / ‖x‖ + σ₀) / 2
    have ht0 : 0 ≤ t := by
      have hq : 0 ≤ ‖T x‖ / ‖x‖ := div_nonneg (norm_nonneg _) hx_pos.le
      dsimp only [t]
      linarith
    have htσ : t < σ₀ := by dsimp only [t]; linarith
    have htx : t * ‖x‖ ≤ ‖T x‖ := hsub_coer t ht0 htσ x
    have hdiv_lt : ‖T x‖ / ‖x‖ < t := by dsimp only [t]; linarith
    have hstrict : ‖T x‖ < t * ‖x‖ := (div_lt_iff₀ hx_pos).mp hdiv_lt
    linarith
  · intro hx
    refine T.le_singularValue_of_lt_rank (V := ⊤) ?_ (fun y _ ↦ hx y)
    rw [rank_top, ← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.sub_lt hp Nat.one_pos

end SingularValueBridge

/-! ### Nonlinear Least Squares Existence and Norm Bounds -/

section NonlinearLeastSquares

private lemma nonlinearLeastSquares_lower_bound {𝕜 E H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {A : E → (E →L[𝕜] H)} {b : E → H} {lam : ℝ≥0} {σ₀ h : ℝ}
    (hb_lip : LipschitzWith lam b) (hh : 0 ≤ h) {η : E}
    (hA_coer : σ₀ * ‖η‖ ≤ ‖A (h • η) η‖) :
    (σ₀ - (lam : ℝ) * h) * ‖η‖ - ‖b 0‖ ≤ ‖A (h • η) η - b (h • η)‖ := by
  have hb_bound : ‖b (h • η)‖ ≤ ‖b 0‖ + (lam : ℝ) * h * ‖η‖ := by
    have hsub : ‖b (h • η) - b 0‖ ≤ (lam : ℝ) * h * ‖η‖ := by
      have hl := hb_lip.norm_sub_le (h • η) 0
      simpa [sub_zero, norm_smul, Real.norm_of_nonneg hh, mul_assoc] using hl
    calc ‖b (h • η)‖ = ‖(b (h • η) - b 0) + b 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖b (h • η) - b 0‖ + ‖b 0‖ := norm_add_le _ _
      _ ≤ ‖b 0‖ + (lam : ℝ) * h * ‖η‖ := by linarith
  have htri : ‖A (h • η) η‖ - ‖b (h • η)‖ ≤ ‖A (h • η) η - b (h • η)‖ :=
    norm_sub_norm_le (A (h • η) η) (b (h • η))
  nlinarith

private lemma exists_isMinOn_of_coercive {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : ℕ} {A : EuclideanSpace 𝕜 (Fin p) → (EuclideanSpace 𝕜 (Fin p) →L[𝕜] H)}
    {b : EuclideanSpace 𝕜 (Fin p) → H} {lam : ℝ≥0} {σ₀ h : ℝ}
    (hA_cont : Continuous A) (hb_lip : LipschitzWith lam b) (hh : 0 ≤ h)
    (h_pos : 0 < σ₀ - (lam : ℝ) * h)
    (hA_coer : ∀ η, σ₀ * ‖η‖ ≤ ‖A (h • η) η‖) :
    ∃ θ : EuclideanSpace 𝕜 (Fin p),
      IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ := by
  let G : EuclideanSpace 𝕜 (Fin p) → ℝ := fun η ↦ ‖A (h • η) η - b (h • η)‖
  have hG_cont : Continuous G := by
    have h1 : Continuous fun η : EuclideanSpace 𝕜 (Fin p) ↦ A (h • η) η :=
      (hA_cont.comp (continuous_const_smul h)).clm_apply continuous_id
    have h2 : Continuous fun η : EuclideanSpace 𝕜 (Fin p) ↦ b (h • η) :=
      hb_lip.continuous.comp (continuous_const_smul h)
    exact (h1.sub h2).norm
  let R : ℝ := 2 * ‖b 0‖ / (σ₀ - (lam : ℝ) * h)
  have hR : 0 ≤ R := div_nonneg (by positivity) h_pos.le
  let K : Set (EuclideanSpace 𝕜 (Fin p)) := Metric.closedBall 0 R
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR⟩
  have hK_compact : IsCompact K := isCompact_closedBall 0 R
  obtain ⟨θ, _, hθ_min⟩ := hK_compact.exists_isMinOn hK_ne hG_cont.continuousOn
  have hG0 : G 0 = ‖b 0‖ := by
    dsimp only [G]
    rw [smul_zero, map_zero, zero_sub, norm_neg]
  refine ⟨θ, fun η _ ↦ ?_⟩
  by_cases hη : η ∈ K
  · exact hθ_min hη
  · have hnorm_gt : R < ‖η‖ := by
      rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hη
    have hmul_gt : 2 * ‖b 0‖ < (σ₀ - (lam : ℝ) * h) * ‖η‖ := by
      have h1 := mul_lt_mul_of_pos_left hnorm_gt h_pos
      have h2 : (σ₀ - (lam : ℝ) * h) * R = 2 * ‖b 0‖ := by
        dsimp only [R]
        field_simp [h_pos.ne']
      linarith
    have hlow := nonlinearLeastSquares_lower_bound hb_lip hh (hA_coer η)
    have hθ0 : G θ ≤ G 0 := hθ_min (Metric.mem_closedBall_self hR)
    change G θ ≤ G η
    linarith

private lemma norm_le_of_isMinOn_of_coercive {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : ℕ} {A : EuclideanSpace 𝕜 (Fin p) → (EuclideanSpace 𝕜 (Fin p) →L[𝕜] H)}
    {b : EuclideanSpace 𝕜 (Fin p) → H} {lam : ℝ≥0} {σ₀ h : ℝ}
    (hb_lip : LipschitzWith lam b) (hh : 0 ≤ h) (h_pos : 0 < σ₀ - (lam : ℝ) * h)
    {θ : EuclideanSpace 𝕜 (Fin p)} (hθ_coer : σ₀ * ‖θ‖ ≤ ‖A (h • θ) θ‖)
    (hθ : IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ) :
    ‖θ‖ ≤ 2 * ‖b 0‖ / (σ₀ - (lam : ℝ) * h) := by
  have hG0 :
      ‖A (h • (0 : EuclideanSpace 𝕜 (Fin p))) 0 - b (h • (0 : EuclideanSpace 𝕜 (Fin p)))‖ =
        ‖b 0‖ := by
    rw [smul_zero, map_zero, zero_sub, norm_neg]
  have hmin : ‖A (h • θ) θ - b (h • θ)‖ ≤ ‖b 0‖ := hG0 ▸ hθ (Set.mem_univ 0)
  have hlow := nonlinearLeastSquares_lower_bound hb_lip hh hθ_coer
  have hmul_le : (σ₀ - (lam : ℝ) * h) * ‖θ‖ ≤ 2 * ‖b 0‖ := by linarith
  exact (le_div_iff₀' h_pos).mpr hmul_le

/-- **Existence of a nonlinear least squares minimizer** under the sharp strict step-size bound
`h < σ₀ / lam` (generalized to an arbitrary inner product space `H` over `ℝ` or `ℂ`). -/
theorem exists_isMinOn_nonlinearLeastSquares {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : ℕ} (hp : 0 < p)
    {A : EuclideanSpace 𝕜 (Fin p) → (EuclideanSpace 𝕜 (Fin p) →L[𝕜] H)}
    {b : EuclideanSpace 𝕜 (Fin p) → H}
    {lam : ℝ≥0} {σ₀ h : ℝ}
    (hA_cont : Continuous A)
    (hb_lip : LipschitzWith lam b) (hlam : 0 < lam) (hσ₀ : 0 < σ₀)
    (hA_sv : ∀ η, σ₀ ≤ ((A (h • η)).singularValue (p - 1) : ℝ))
    (hh : 0 < h) (hh_lt : h < σ₀ / (lam : ℝ)) :
    ∃ θ : EuclideanSpace 𝕜 (Fin p),
      IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ := by
  have hmul : (lam : ℝ) * h < σ₀ := by
    rw [mul_comm]
    exact (lt_div_iff₀ (NNReal.coe_pos.mpr hlam)).mp hh_lt
  refine exists_isMinOn_of_coercive hA_cont hb_lip hh.le (sub_pos.mpr hmul) fun η ↦ ?_
  exact (le_singularValue_last_iff hp hσ₀.le (A (h • η))).mp (hA_sv η) η

/-- **A priori norm bound for every nonlinear least squares minimizer** under the sharp strict
step-size bound `h < σ₀ / lam`: every global minimizer `θ` satisfies
`‖θ‖ ≤ 2 * ‖b 0‖ / (σ₀ - lam * h)`. -/
theorem norm_le_of_isMinOn_nonlinearLeastSquares {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : ℕ} (hp : 0 < p)
    {A : EuclideanSpace 𝕜 (Fin p) → (EuclideanSpace 𝕜 (Fin p) →L[𝕜] H)}
    {b : EuclideanSpace 𝕜 (Fin p) → H}
    {lam : ℝ≥0} {σ₀ h : ℝ}
    (hb_lip : LipschitzWith lam b) (hlam : 0 < lam) (hσ₀ : 0 < σ₀)
    (hA_sv : ∀ η, σ₀ ≤ ((A (h • η)).singularValue (p - 1) : ℝ))
    (hh : 0 < h) (hh_lt : h < σ₀ / (lam : ℝ))
    {θ : EuclideanSpace 𝕜 (Fin p)}
    (hθ : IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ) :
    ‖θ‖ ≤ 2 * ‖b 0‖ / (σ₀ - (lam : ℝ) * h) := by
  have hmul : (lam : ℝ) * h < σ₀ := by
    rw [mul_comm]
    exact (lt_div_iff₀ (NNReal.coe_pos.mpr hlam)).mp hh_lt
  exact norm_le_of_isMinOn_of_coercive hb_lip hh.le (sub_pos.mpr hmul)
    ((le_singularValue_last_iff hp hσ₀.le (A (h • θ))).mp (hA_sv θ) θ) hθ

/-- Multiplicative-condition variant of `exists_isMinOn_nonlinearLeastSquares` requiring only
`0 ≤ h` and `(lam : ℝ) * h < σ₀` (allowing `lam = 0` or `h = 0`). -/
theorem exists_isMinOn_nonlinearLeastSquares_of_mul_lt {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : ℕ} (hp : 0 < p)
    {A : EuclideanSpace 𝕜 (Fin p) → (EuclideanSpace 𝕜 (Fin p) →L[𝕜] H)}
    {b : EuclideanSpace 𝕜 (Fin p) → H}
    {lam : ℝ≥0} {σ₀ h : ℝ}
    (hA_cont : Continuous A) (hb_lip : LipschitzWith lam b)
    (hA_sv : ∀ η, σ₀ ≤ ((A (h • η)).singularValue (p - 1) : ℝ))
    (hh : 0 ≤ h) (hh_lt : (lam : ℝ) * h < σ₀) :
    ∃ θ : EuclideanSpace 𝕜 (Fin p),
      IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ := by
  have hσ₀ : 0 ≤ σ₀ := (mul_nonneg lam.2 hh).trans hh_lt.le
  refine exists_isMinOn_of_coercive hA_cont hb_lip hh (sub_pos.mpr hh_lt) fun η ↦ ?_
  exact (le_singularValue_last_iff hp hσ₀ (A (h • η))).mp (hA_sv η) η

/-- Multiplicative-condition variant of `norm_le_of_isMinOn_nonlinearLeastSquares` requiring only
`0 ≤ h` and `(lam : ℝ) * h < σ₀` (allowing `lam = 0` or `h = 0`). -/
theorem norm_le_of_isMinOn_nonlinearLeastSquares_of_mul_lt {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p : ℕ} (hp : 0 < p)
    {A : EuclideanSpace 𝕜 (Fin p) → (EuclideanSpace 𝕜 (Fin p) →L[𝕜] H)}
    {b : EuclideanSpace 𝕜 (Fin p) → H}
    {lam : ℝ≥0} {σ₀ h : ℝ}
    (hb_lip : LipschitzWith lam b)
    (hA_sv : ∀ η, σ₀ ≤ ((A (h • η)).singularValue (p - 1) : ℝ))
    (hh : 0 ≤ h) (hh_lt : (lam : ℝ) * h < σ₀)
    {θ : EuclideanSpace 𝕜 (Fin p)}
    (hθ : IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ) :
    ‖θ‖ ≤ 2 * ‖b 0‖ / (σ₀ - (lam : ℝ) * h) := by
  have hσ₀ : 0 ≤ σ₀ := (mul_nonneg lam.2 hh).trans hh_lt.le
  exact norm_le_of_isMinOn_of_coercive hb_lip hh (sub_pos.mpr hh_lt)
    ((le_singularValue_last_iff hp hσ₀ (A (h • θ))).mp (hA_sv θ) θ) hθ

end NonlinearLeastSquares

/-! ### Boundary Counterexamples -/

section BoundaryCounterexamples

private lemma sigmoid_sub_abs_le {x₁ x₂ : ℝ} :
    |(x₁ - (1 + Real.exp (-x₁))⁻¹) - (x₂ - (1 + Real.exp (-x₂))⁻¹)| ≤ |x₁ - x₂| := by
  suffices h : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      0 ≤ (y₂ - (1 + Real.exp (-y₂))⁻¹) - (y₁ - (1 + Real.exp (-y₁))⁻¹) ∧
        (y₂ - (1 + Real.exp (-y₂))⁻¹) - (y₁ - (1 + Real.exp (-y₁))⁻¹) ≤ y₂ - y₁ by
    rcases le_total x₁ x₂ with h12 | h21
    · obtain ⟨hlo, hhi⟩ := h x₁ x₂ h12
      rw [abs_sub_comm, abs_sub_comm x₁ x₂, abs_of_nonneg hlo,
        abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hhi
    · obtain ⟨hlo, hhi⟩ := h x₂ x₁ h21
      rw [abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hhi
  intro y₁ y₂ hy
  set u : ℝ := Real.exp (-y₁)
  set v : ℝ := Real.exp (-y₂)
  have hu : 0 < u := Real.exp_pos (-y₁)
  have hv : 0 < v := Real.exp_pos (-y₂)
  have hvu : v ≤ u := Real.exp_le_exp.mpr (neg_le_neg hy)
  have h1u : 0 < 1 + u := by positivity
  have h1v : 0 < 1 + v := by positivity
  have hdiff : (1 + v)⁻¹ - (1 + u)⁻¹ = (u - v) / ((1 + u) * (1 + v)) := by
    field_simp [h1u.ne', h1v.ne']
    ring
  have hnonneg : 0 ≤ (1 + v)⁻¹ - (1 + u)⁻¹ := by
    rw [hdiff]
    exact div_nonneg (sub_nonneg.mpr hvu) (mul_nonneg h1u.le h1v.le)
  have hden : u ≤ (1 + u) * (1 + v) := by nlinarith
  have hle_div : (u - v) / ((1 + u) * (1 + v)) ≤ (u - v) / u :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) hu hden
  have hexp_ratio : (u - v) / u = 1 - Real.exp (y₁ - y₂) := by
    dsimp only [u, v]
    rw [sub_div, div_self hu.ne', ← Real.exp_sub]
    congr 2
    ring
  have h1exp : 1 - Real.exp (y₁ - y₂) ≤ y₂ - y₁ := by
    linarith [Real.add_one_le_exp (y₁ - y₂)]
  have hsig_le : (1 + v)⁻¹ - (1 + u)⁻¹ ≤ y₂ - y₁ := by
    linarith [hdiff, hle_div, hexp_ratio, h1exp]
  constructor <;> linarith

private lemma lipschitzWith_complex_sigmoid_sub :
    LipschitzWith 1 (fun z : ℂ ↦ z - (((1 + Real.exp (-z.re))⁻¹ : ℝ) : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have hre : ((z₁ - (((1 + Real.exp (-z₁.re))⁻¹ : ℝ) : ℂ)) -
      (z₂ - (((1 + Real.exp (-z₂.re))⁻¹ : ℝ) : ℂ))).re =
      (z₁.re - (1 + Real.exp (-z₁.re))⁻¹) - (z₂.re - (1 + Real.exp (-z₂.re))⁻¹) := by
    simp only [Complex.sub_re, Complex.ofReal_re]
  have him : ((z₁ - (((1 + Real.exp (-z₁.re))⁻¹ : ℝ) : ℂ)) -
      (z₂ - (((1 + Real.exp (-z₂.re))⁻¹ : ℝ) : ℂ))).im = (z₁ - z₂).im := by
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [hre, him]
  have hsq : ((z₁.re - (1 + Real.exp (-z₁.re))⁻¹) -
      (z₂.re - (1 + Real.exp (-z₂.re))⁻¹)) ^ 2 ≤ (z₁ - z₂).re ^ 2 := by
    have h1 := sq_le_sq.mpr (sigmoid_sub_abs_le (x₁ := z₁.re) (x₂ := z₂.re))
    simpa [Complex.sub_re, sq] using h1
  nlinarith

/-- **Boundary counterexample (`p = 1`, `𝕜 = ℂ`, `H = ℂ`)**: at the boundary `h = σ₀ / lam = 1`
with `A _ := ContinuousLinearMap.id ℂ ℂ` and `b z := z - (((1 + Real.exp (-z.re))⁻¹ : ℝ) : ℂ)`,
all continuity, Lipschitz, and singular-value hypotheses hold with `h ≤ σ₀ / lam`, yet no global
minimizer exists. -/
theorem exists_no_minimizer_nonlinearLeastSquares_at_boundary :
    let A : ℂ → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let b : ℂ → ℂ := fun z ↦ z - (((1 + Real.exp (-z.re))⁻¹ : ℝ) : ℂ)
    let σ₀ : ℝ := 1
    let lam : ℝ≥0 := 1
    let h : ℝ := 1
    Continuous A ∧ LipschitzWith lam b ∧
      (∀ η, σ₀ ≤ ((A (h • η)).singularValue 0 : ℝ)) ∧
      h ≤ σ₀ / (lam : ℝ) ∧
      ¬ ∃ θ : ℂ, IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ := by
  dsimp only
  refine ⟨continuous_const, lipschitzWith_complex_sigmoid_sub, fun η ↦ ?_, by norm_num, ?_⟩
  · simp
  · rintro ⟨θ, hθ⟩
    have hmin := isMinOn_iff.mp hθ (θ - 1) (Set.mem_univ _)
    simp only [one_smul, ContinuousLinearMap.id_apply, sub_sub_cancel, Complex.norm_real,
      Real.norm_eq_abs] at hmin
    rw [abs_of_pos (inv_pos.mpr (by positivity)),
      abs_of_pos (inv_pos.mpr (by positivity))] at hmin
    have hexp : Real.exp (-θ.re) < Real.exp (-(θ - 1).re) := by
      rw [Real.exp_lt_exp, Complex.sub_re, Complex.one_re]
      linarith
    have hlt : (1 + Real.exp (-(θ - 1).re))⁻¹ < (1 + Real.exp (-θ.re))⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith)
    linarith

/-- **Euclidean-carrier boundary counterexample** (`EuclideanSpace ℂ (Fin 1)` to `ℂ`): at
`h = σ₀ / lam = 1` with `A _ := EuclideanSpace.proj 0` and
`b η := η 0 - (((1 + Real.exp (-(η 0).re))⁻¹ : ℝ) : ℂ)`, all continuity, Lipschitz, and
singular-value hypotheses hold with `h ≤ σ₀ / lam`, yet no global minimizer exists. -/
theorem exists_no_minimizer_nonlinearLeastSquares_at_boundary_euclidean :
    let A : EuclideanSpace ℂ (Fin 1) → (EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ) :=
      fun _ ↦ EuclideanSpace.proj (0 : Fin 1)
    let b : EuclideanSpace ℂ (Fin 1) → ℂ :=
      fun η ↦ η 0 - (((1 + Real.exp (-(η 0).re))⁻¹ : ℝ) : ℂ)
    let σ₀ : ℝ := 1
    let lam : ℝ≥0 := 1
    let h : ℝ := 1
    Continuous A ∧ LipschitzWith lam b ∧
      (∀ η, σ₀ ≤ ((A (h • η)).singularValue (1 - 1) : ℝ)) ∧
      h ≤ σ₀ / (lam : ℝ) ∧
      ¬ ∃ θ : EuclideanSpace ℂ (Fin 1),
        IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ := by
  dsimp only
  have hproj_norm :
      ∀ x : EuclideanSpace ℂ (Fin 1), ‖EuclideanSpace.proj (0 : Fin 1) x‖ = ‖x‖ := by
    intro x
    have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm
  have hlip : LipschitzWith 1 (fun η : EuclideanSpace ℂ (Fin 1) ↦
      η 0 - (((1 + Real.exp (-(η 0).re))⁻¹ : ℝ) : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := lipschitzWith_complex_sigmoid_sub.norm_sub_le (η₁ 0) (η₂ 0)
    have hdiff : ‖η₁ 0 - η₂ 0‖ = ‖η₁ - η₂‖ := by
      simpa using hproj_norm (η₁ - η₂)
    simpa [NNReal.coe_one, one_mul, hdiff] using h1
  refine ⟨continuous_const, hlip, fun η ↦ ?_, by norm_num, ?_⟩
  · rw [Nat.sub_self, le_singularValue_last_iff Nat.one_pos zero_le_one]
    intro x
    rw [one_mul, hproj_norm]
  · rintro ⟨θ, hθ⟩
    let δ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have hmin := isMinOn_iff.mp hθ (θ - δ) (Set.mem_univ _)
    simp only [one_smul, EuclideanSpace.proj, PiLp.proj_apply, sub_sub_cancel, Complex.norm_real,
      Real.norm_eq_abs] at hmin
    rw [abs_of_pos (inv_pos.mpr (by positivity)),
      abs_of_pos (inv_pos.mpr (by positivity))] at hmin
    have hδ0 : (θ - δ) 0 = θ 0 - 1 := rfl
    have hexp : Real.exp (-(θ 0).re) < Real.exp (-((θ - δ) 0).re) := by
      rw [hδ0, Real.exp_lt_exp, Complex.sub_re, Complex.one_re]
      linarith
    have hlt : (1 + Real.exp (-((θ - δ) 0).re))⁻¹ < (1 + Real.exp (-(θ 0).re))⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith)
    linarith

/-- **Boundary non-boundedness counterexample (`b z = z`)**: at `h = σ₀ / lam = 1` with
`A _ := ContinuousLinearMap.id ℂ ℂ` and `b z := z`, every `θ : ℂ` is a global minimizer, so
minimizers have arbitrarily large norm and no a priori norm bound holds. -/
theorem exists_large_minimizer_nonlinearLeastSquares_at_boundary :
    let A : ℂ → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let b : ℂ → ℂ := fun z ↦ z
    let σ₀ : ℝ := 1
    let lam : ℝ≥0 := 1
    let h : ℝ := 1
    Continuous A ∧ LipschitzWith lam b ∧
      (∀ η, σ₀ ≤ ((A (h • η)).singularValue 0 : ℝ)) ∧
      h ≤ σ₀ / (lam : ℝ) ∧
      ∀ R : ℝ, ∃ θ : ℂ,
        IsMinOn (fun η ↦ ‖A (h • η) η - b (h • η)‖) Set.univ θ ∧ R < ‖θ‖ := by
  dsimp only
  refine ⟨continuous_const, LipschitzWith.id, fun η ↦ ?_, by norm_num, fun R ↦ ?_⟩
  · simp
  · refine ⟨((max R 0 + 1 : ℝ) : ℂ), fun η _ ↦ ?_, ?_⟩
    · simp
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_max_left R 0]

end BoundaryCounterexamples

end Papers.arxiv_2607_15086
