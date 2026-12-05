module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, "On the Euler transform
   and the floor function", arXiv:2609.25190, https://arxiv.org/abs/2609.25190. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Euler Transforms Weighted by the Floor Function

This module formalizes Sections 1–2 of Robert Frontczak,
*On the Euler transform and the floor function* (`arXiv:2609.25190`), developing the floor-weighted
binomial sum `Papers.arxiv_2609_25190.floorEulerSum`, classical Euler transformations, finite
constant-sequence evaluations, the floor-weighted Euler transform theorem, its repaired limit
corollary and bridges, the zeta series application, and formal counterexamples for two errata,
proved under standard Lean axioms.

## Main declarations

- `floorEulerSum`, `floorEulerSum_def`, `floorEulerSum_zero`, `floorEulerSum_one`,
  `floorEulerSum_eq_floor_real`, `floorEulerSum_eq_floor_complex`.
- `eulerTransform_hasSum`, `eulerTransform_hasSum_of_differentiableOn`,
  `eulerTransform_one_one_hasSum`, `eulerTransform_subst_hasSum`,
  `tendsto_euler_series_rel`, `euler_series_rel_hasSum`.
- `four_mul_floorEulerSum_const`, `floorEulerSum_const`, `floorEulerSum_const_real`,
  `floorEulerSum_const_complex`, `floorEulerSum_inv_one`.
- `floorEulerSum_hasSum`, `floorEulerSum_hasSum_of_differentiableOn`,
  `floorEulerSum_hasSum_of_analyticAt`, `floorEulerSum_one_one_hasSum`, `floorEulerSum_real_hasSum`.
- `floorEulerSum_limit_hasSum`, `floorEulerSum_limit_odd_hasSum`, `floorEulerSum_limit_tsum`,
  `floorEulerSum_limit_real_hasSum`, `floorEulerSum_limit_real_tsum`,
  `floorEulerSum_limit_of_radius_gt_one`, `floorEulerSum_limit_of_summable_mul_nat`,
  `erratum_cor2_counterexample`.
- `polylog_one_eq_riemannZeta`, `summable_floor_div_pow`, `hasSum_floor_div_pow_eq_zeta`,
  `tsum_floor_div_pow_eq_zeta`, `hasSum_floor_div_cube`, `tsum_floor_div_cube`,
  `tsum_gap_diagonal_series`, `erratum_gap_remark_counterexample`.

## Source correspondence

- `arxiv-2609.25190` (`arXiv:2609.25190`, Sections 1–2, lines 76–260):
  - Eq `\eqref{Euler}` (L93), Eq (L98), `\eqref{Series_rel}` (L101), `\eqref{Euler_transform}`
    (L107): `eulerTransform_one_one_hasSum`, `eulerTransform_subst_hasSum`,
    `tendsto_euler_series_rel`, `euler_series_rel_hasSum`, `eulerTransform_hasSum`,
    `eulerTransform_hasSum_of_differentiableOn`.
  - Definition $S_n(\mu, \lambda, a_n)$ (L113): `floorEulerSum`.
  - Theorem 1 (`\label{main_thm_Euler}`, `\eqref{main_thm}`, L130–140), Eq (L154),
    `\eqref{Euler_sc}` (L168): `floorEulerSum_hasSum`, `floorEulerSum_hasSum_of_differentiableOn`,
    `floorEulerSum_hasSum_of_analyticAt`, `floorEulerSum_inv_one`, `floorEulerSum_one_one_hasSum`,
    `floorEulerSum_real_hasSum`.
  - Repaired Corollary 2 (`\label{Euler_rel}`, `\eqref{Euler2}`, L187–192):
    `floorEulerSum_limit_hasSum`, `floorEulerSum_limit_tsum`, `floorEulerSum_limit_real_hasSum`,
    `floorEulerSum_limit_real_tsum`, `floorEulerSum_limit_of_radius_gt_one`,
    `floorEulerSum_limit_of_summable_mul_nat`.
  - Polylog bridge (L217–218), `\eqref{gap}` (L223), $m = 3$ (L226), Remark 3 (L228–233):
    `polylog_one_eq_riemannZeta`, `hasSum_floor_div_pow_eq_zeta`, `tsum_floor_div_pow_eq_zeta`,
    `hasSum_floor_div_cube`, `tsum_floor_div_cube`, `tsum_gap_diagonal_series`.
  - Eq `\eqref{Ex1}` (L253) and Remark 4 (L258): `four_mul_floorEulerSum_const`,
    `floorEulerSum_const`.

## Formalization Notes

- **Corollary 2 (`\label{Euler_rel}`, L187–192)**: Existence of $f(1)$, $f(-1)$, $f'(1)$
  (even with holomorphicity at $0, \pm 1$ and partial-sum convergence of $\sum a_n$ and
  $\sum (-1)^n a_n$) is insufficient for $\sum_{k=1}^\infty \lfloor k/2 \rfloor a_k$ to converge;
  for $f(z) = -\log(1 + z^2)$ (`erratum_cor2_counterexample`), $\lfloor k/2 \rfloor a_k$ equals
  $(-1)^{k/2}$ at even $k \ge 2$ and diverges. The repaired statement requires `HasSum` of
  $\sum a_n$, $\sum (-1)^n a_n$, and $\sum n a_n$.
- **Remark 3 (L228–233)**: Reindexing $\sum_{n=1}^\infty \sum_{j=0}^\infty (n + 2j)^{-m}$
  by $k = n + 2j$ yields multiplicity $\lceil k/2 \rceil = \lfloor k/2 \rfloor + 1_{k \text{ odd}}$,
  so the second term carries a $+$ sign (`tsum_gap_diagonal_series`) rather than the $-$ sign in
  L232 (`erratum_gap_remark_counterexample` at $m = 3$).
-/

public section

namespace Papers.arxiv_2609_25190

open Filter Finset
open scoped Topology

/-! ### Section 1: Floor-Weighted Binomial Sums -/

/-- The floor-weighted binomial sum
`S_n(\mu, \lambda, a) = \sum_{k=0}^n \binom{n}{k} \lfloor k/2 \rfloor \mu^k \lambda^{n-k} a_k`
in a commutative ring `R`. -/
def floorEulerSum {R : Type*} [CommRing R] (n : ℕ) (μ l : R) (a : ℕ → R) : R :=
  ∑ k ∈ range (n + 1), (Nat.choose n k : R) * ((k / 2 : ℕ) : R) * μ ^ k * l ^ (n - k) * a k

/-- Definitional unfolding of `floorEulerSum`. -/
theorem floorEulerSum_def {R : Type*} [CommRing R] (n : ℕ) (μ l : R) (a : ℕ → R) :
    floorEulerSum n μ l a =
      ∑ k ∈ range (n + 1),
        (Nat.choose n k : R) * ((k / 2 : ℕ) : R) * μ ^ k * l ^ (n - k) * a k := by
  rfl

@[simp, grind =]
theorem floorEulerSum_zero {R : Type*} [CommRing R] (μ l : R) (a : ℕ → R) :
    floorEulerSum 0 μ l a = 0 := by
  simp [floorEulerSum_def]

@[simp, grind =]
theorem floorEulerSum_one {R : Type*} [CommRing R] (μ l : R) (a : ℕ → R) :
    floorEulerSum 1 μ l a = 0 := by
  simp [floorEulerSum_def, sum_range_succ]

private lemma int_floor_nat_div_two (k : ℕ) : ⌊(k : ℝ) / 2⌋ = ((k / 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right _ zero_lt_two]; push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, Int.floor_natCast]
  · rw [show (2 * m + 1) / 2 = m by omega]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Over `ℝ`, `floorEulerSum` coincides with the explicit `⌊(k : ℝ) / 2⌋` floor sum. -/
theorem floorEulerSum_eq_floor_real (n : ℕ) (μ l : ℝ) (a : ℕ → ℝ) :
    floorEulerSum n μ l a =
      ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℝ) * (⌊(k : ℝ) / 2⌋ : ℝ) * μ ^ k * l ^ (n - k) * a k := by
  rw [floorEulerSum_def]
  exact sum_congr rfl fun k _ ↦ by rw [int_floor_nat_div_two k, Int.cast_natCast]

/-- Over `ℂ`, `floorEulerSum` coincides with the explicit `⌊(k : ℝ) / 2⌋` floor sum. -/
theorem floorEulerSum_eq_floor_complex (n : ℕ) (μ l : ℂ) (a : ℕ → ℂ) :
    floorEulerSum n μ l a =
      ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℂ) * (⌊(k : ℝ) / 2⌋ : ℂ) * μ ^ k * l ^ (n - k) * a k := by
  rw [floorEulerSum_def]
  exact sum_congr rfl fun k _ ↦ by rw [int_floor_nat_div_two k, Int.cast_natCast]

private lemma four_mul_nat_div_two {R : Type*} [CommRing R] (k : ℕ) :
    4 * ((k / 2 : ℕ) : R) = 2 * (k : R) - (1 - (-1 : R) ^ k) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right _ zero_lt_two]
    simp only [Nat.cast_mul, Nat.cast_ofNat, pow_mul, neg_one_sq, one_pow, sub_self, sub_zero]
    ring
  · rw [show (2 * m + 1) / 2 = m by omega]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul, pow_one]
    ring

/-! ### Section 2: Standard Euler Transformations -/

private lemma norm_div_one_sub_lt {𝕜 : Type*} [RCLike 𝕜] {R : ℝ} {μ l z : 𝕜}
    (hz₁ : ‖l * z‖ < 1) (hz₂ : ‖μ * z‖ < R * (1 - ‖l * z‖)) :
    ‖μ * z / (1 - l * z)‖ < R := by
  have hlz : 0 < 1 - ‖l * z‖ := sub_pos.mpr hz₁
  have hlow : 1 - ‖l * z‖ ≤ ‖1 - l * z‖ := by
    simpa [norm_one] using norm_sub_norm_le (1 : 𝕜) (l * z)
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hlz hlow).trans_lt ((div_lt_iff₀ hlz).mpr hz₂)

private lemma norm_coeff_mul_pow_le_of_forall_hasSum {𝕜 : Type*} [RCLike 𝕜] {R r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < R) {f : 𝕜 → 𝕜} {a : ℕ → 𝕜}
    (hf : ∀ w : 𝕜, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖a k‖ * r ^ k ≤ C := by
  have hw : ‖(r : 𝕜)‖ < R := by simpa [RCLike.norm_ofReal, abs_of_nonneg hr0] using hr
  have htend : Tendsto (fun k : ℕ ↦ ‖a k * (r : 𝕜) ^ k‖) atTop (𝓝 0) := by
    simpa using (hf (r : 𝕜) hw).summable.tendsto_atTop_zero.norm
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  refine ⟨max 1 (∑ j ∈ range K, ‖a j * (r : 𝕜) ^ j‖), le_max_of_le_left zero_le_one, fun k ↦ ?_⟩
  rw [show ‖a k‖ * r ^ k = ‖a k * (r : 𝕜) ^ k‖ by
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hr0]]
  by_cases hk : k < K
  · exact (single_le_sum (fun j _ ↦ norm_nonneg (a j * (r : 𝕜) ^ j)) (mem_range.mpr hk)).trans
      (le_max_right _ _)
  · have hlt := hK k (not_lt.mp hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hlt.le.trans (le_max_left _ _)

private lemma negBinom_complex_hasSum (k : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun m : ℕ ↦ ((k + m).choose k : ℂ) * x ^ m) (1 / (1 - x) ^ (k + 1)) := by
  have hx_mem : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]; exact hx
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero k).hasSum hx_mem

private lemma negBinom_real_hasSum (k : ℕ) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun m : ℕ ↦ ((k + m).choose k : ℝ) * x ^ m) (1 / (1 - x) ^ (k + 1)) := by
  have hx_mem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]; exact hx
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((k + 1 : ℕ) : ℝ)).hasSum hx_mem
  have hch (m : ℕ) : Ring.choose (((k + 1 : ℕ) : ℝ) + m - 1) m = ((k + m).choose k : ℝ) := by
    rw [show ((k + 1 : ℕ) : ℝ) + (m : ℝ) - 1 = ((k + m : ℕ) : ℝ) by push_cast; ring,
      Ring.choose_natCast, add_comm k m, Nat.choose_symm_add, add_comm m k]
  rw [zero_add, Real.rpow_natCast] at hs
  refine hs.congr_fun fun m ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hch m, mul_comm]

private def antidiagSigmaEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1 - p.2.val)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv p := by
    rcases p with ⟨n, k⟩
    have hadd : k.val + (n - k.val) = n := by have := k.isLt; omega
    exact Sigma.ext hadd ((Fin.heq_ext_iff (by congr 1)).mpr rfl)
  right_inv q := by rcases q with ⟨k, m⟩; exact Prod.ext rfl (Nat.add_sub_cancel_left k m)

private lemma eulerTransform_hasSum_rclike {𝕜 : Type*} [RCLike 𝕜]
    (hneg : ∀ k : ℕ, ∀ x : 𝕜, ‖x‖ < 1 →
      HasSum (fun m : ℕ ↦ ((k + m).choose k : 𝕜) * x ^ m) (1 / (1 - x) ^ (k + 1)))
    {R : ℝ} (hR : 0 < R) {f : 𝕜 → 𝕜} {a : ℕ → 𝕜}
    (hf : ∀ w : 𝕜, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {μ l z : 𝕜} (hz₁ : ‖l * z‖ < 1) (hz₂ : ‖μ * z‖ < R * (1 - ‖l * z‖)) :
    HasSum
      (fun n ↦ z ^ n * ∑ k ∈ range (n + 1), (Nat.choose n k : 𝕜) * μ ^ k * l ^ (n - k) * a k)
      ((1 - l * z)⁻¹ * f (μ * z / (1 - l * z))) := by
  have hlz : 0 < 1 - ‖l * z‖ := sub_pos.mpr hz₁
  let r₀ : ℝ := ‖μ * z‖ / (1 - ‖l * z‖)
  obtain ⟨r₁, hr₁_eq⟩ : ∃ r₁ : ℝ, r₁ = (r₀ + R) / 2 := ⟨_, rfl⟩
  have hr₀_lt : r₀ < R := (div_lt_iff₀ hlz).mpr hz₂
  have hr₁_pos : 0 < r₁ := by
    rw [hr₁_eq]; exact half_pos (add_pos_of_nonneg_of_pos (div_nonneg (norm_nonneg _) hlz.le) hR)
  have hr₀_lt_r₁ : r₀ < r₁ := by rw [hr₁_eq]; linarith
  have hr₁_lt_R : r₁ < R := by rw [hr₁_eq]; linarith
  obtain ⟨C, _, hC⟩ := norm_coeff_mul_pow_le_of_forall_hasSum hr₁_pos.le hr₁_lt_R hf
  let F : ℕ × ℕ → 𝕜 := fun q ↦
    (a q.1 * (μ * z) ^ q.1) * (((q.1 + q.2).choose q.1 : 𝕜) * (l * z) ^ q.2)
  let G : ℕ × ℕ → ℝ := fun q ↦
    C * (((q.1 + q.2).choose q.1 : ℝ) * (‖μ * z‖ / r₁) ^ q.1 * ‖l * z‖ ^ q.2)
  have hsum_uv : ‖μ * z‖ / r₁ + ‖l * z‖ < 1 := by
    have h1 : ‖μ * z‖ < r₁ * (1 - ‖l * z‖) := (div_lt_iff₀ hlz).mp hr₀_lt_r₁
    linarith [(div_lt_iff₀ hr₁_pos).mpr (by linarith : ‖μ * z‖ < (1 - ‖l * z‖) * r₁)]
  have hG_outer : Summable fun n : ℕ ↦ ∑' k : Fin (n + 1), G (antidiagSigmaEquiv ⟨n, k⟩) := by
    refine ((summable_geometric_of_lt_one (by positivity) hsum_uv).mul_left C).congr fun n ↦ ?_
    rw [tsum_fintype, add_pow, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    dsimp [antidiagSigmaEquiv, G]; rw [Nat.add_sub_of_le hk_le]; ring
  have hG_sigma : Summable (G ∘ antidiagSigmaEquiv) :=
    (summable_sigma_of_nonneg fun _ ↦ by dsimp [G]; positivity).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hG_outer⟩
  have hF_prod : Summable F := (antidiagSigmaEquiv.summable_iff.mp hG_sigma).of_norm_bounded
    fun ⟨k, m⟩ ↦ by
      dsimp only [F, G]; rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_natCast]
      have hak : ‖a k‖ ≤ C / r₁ ^ k := (le_div_iff₀ (pow_pos hr₁_pos k)).mpr (hC k)
      calc ‖a k‖ * ‖μ * z‖ ^ k * (↑((k + m).choose k) * ‖l * z‖ ^ m)
          ≤ (C / r₁ ^ k) * ‖μ * z‖ ^ k * (↑((k + m).choose k) * ‖l * z‖ ^ m) := by gcongr
        _ = C * (↑((k + m).choose k) * (‖μ * z‖ / r₁) ^ k * ‖l * z‖ ^ m) := by rw [div_pow]; ring
  have hg_fib : ∀ k : ℕ,
      HasSum (fun m : ℕ ↦ F (k, m)) ((1 - l * z)⁻¹ * (a k * (μ * z / (1 - l * z)) ^ k)) :=
    fun k ↦ by
      have hs := (hneg k (l * z) hz₁).mul_left (a k * (μ * z) ^ k)
      rwa [show a k * (μ * z) ^ k * (1 / (1 - l * z) ^ (k + 1)) =
          (1 - l * z)⁻¹ * (a k * (μ * z / (1 - l * z)) ^ k) by
        rw [one_div, pow_succ', mul_inv, div_pow]; ring] at hs
  have hF_hasSum : HasSum F ((1 - l * z)⁻¹ * f (μ * z / (1 - l * z))) :=
    (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mp (HasSum.sigma_of_hasSum
      ((hf _ (norm_div_one_sub_lt hz₁ hz₂)).mul_left (1 - l * z)⁻¹) hg_fib
      ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hF_prod))
  refine ((antidiagSigmaEquiv.hasSum_iff.mpr hF_hasSum).sigma
    (fun _ ↦ hasSum_fintype _)).congr_fun fun n ↦ ?_
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  simp only [Function.comp_apply, antidiagSigmaEquiv, Equiv.coe_fn_mk, F]
  rw [Nat.add_sub_of_le hk_le, mul_pow, mul_pow, show z ^ n = z ^ k.val * z ^ (n - k.val) by
    rw [← pow_add, Nat.add_sub_of_le hk_le]]
  ring

/-- General Euler transformation: for `‖l * z‖ < 1` and `‖μ * z‖ < R * (1 - ‖l * z‖)`, the
generating series of the generalized binomial transform of `a` converges to
`(1 - l * z)⁻¹ * f (μ * z / (1 - l * z))`. -/
theorem eulerTransform_hasSum {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {μ l z : ℂ} (hz₁ : ‖l * z‖ < 1) (hz₂ : ‖μ * z‖ < R * (1 - ‖l * z‖)) :
    HasSum
      (fun n ↦ z ^ n * ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * μ ^ k * l ^ (n - k) * a k)
      ((1 - l * z)⁻¹ * f (μ * z / (1 - l * z))) :=
  eulerTransform_hasSum_rclike (fun k _ hx ↦ negBinom_complex_hasSum k hx) hR hf hz₁ hz₂

private lemma hasSum_iteratedDeriv_of_differentiableOn {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {w : ℂ} (hw : ‖w‖ < R) :
    HasSum (fun k : ℕ ↦ (iteratedDeriv k f 0 / (k.factorial : ℂ)) * w ^ k) (f w) := by
  let r : ℝ := (‖w‖ + R) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
  have hr_lt : r < R := by dsimp [r]; linarith
  let rnn : NNReal := ⟨r, hr_pos.le⟩
  have hsub : Metric.closedBall (0 : ℂ) rnn ⊆ Metric.ball (0 : ℂ) R := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hr_lt
  have hcauchy := (hf.mono hsub).hasFPowerSeriesOnBall hr_pos
  obtain ⟨r', hr'⟩ := (hf.analyticAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hR))).hasFPowerSeriesAt
  have hw_eb : w ∈ Metric.eball (0 : ℂ) rnn := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.coe_nnreal_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp [rnn, r]; linarith)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    (hr'.exchange_radius hcauchy).hasSum hw_eb

/-- General Euler transformation for a function complex-differentiable on `Metric.ball 0 R`, using
its Taylor coefficients `iteratedDeriv k f 0 / k !`. -/
theorem eulerTransform_hasSum_of_differentiableOn {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    {μ l z : ℂ} (hz₁ : ‖l * z‖ < 1) (hz₂ : ‖μ * z‖ < R * (1 - ‖l * z‖)) :
    HasSum
      (fun n ↦ z ^ n * ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℂ) * μ ^ k * l ^ (n - k) * (iteratedDeriv k f 0 / (k.factorial : ℂ)))
      ((1 - l * z)⁻¹ * f (μ * z / (1 - l * z))) :=
  eulerTransform_hasSum hR (fun _ hw ↦ hasSum_iteratedDeriv_of_differentiableOn hR hf hw) hz₁ hz₂

/-- Standard Euler transformation: specialization of `eulerTransform_hasSum` to `μ = 1` and
`l = 1`. -/
theorem eulerTransform_one_one_hasSum {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {z : ℂ} (hz₁ : ‖z‖ < 1) (hz₂ : ‖z‖ < R * (1 - ‖z‖)) :
    HasSum (fun n ↦ z ^ n * ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * a k)
      ((1 - z)⁻¹ * f (z / (1 - z))) := by
  simpa using eulerTransform_hasSum hR hf (μ := 1) (l := 1) (z := z)
    (by simpa using hz₁) (by simpa using hz₂)

/-- Substituted Euler transformation (`t = z / (1 - z)`): recovers `f t` from the Euler-transformed
series when `1 + t ≠ 0`, `‖t / (1 + t)‖ < 1`, and `‖t / (1 + t)‖ < R * (1 - ‖t / (1 + t)‖)`. -/
theorem eulerTransform_subst_hasSum {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {t : ℂ} (ht0 : 1 + t ≠ 0) (ht₁ : ‖t / (1 + t)‖ < 1)
    (ht₂ : ‖t / (1 + t)‖ < R * (1 - ‖t / (1 + t)‖)) :
    HasSum
      (fun n ↦ (1 + t)⁻¹ * ((t / (1 + t)) ^ n *
        ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * a k))
      (f t) := by
  have h := (eulerTransform_one_one_hasSum hR hf ht₁ ht₂).mul_left (1 + t)⁻¹
  have hsub : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
  have harg : (t / (1 + t)) / (1 + t)⁻¹ = t := by field_simp
  rw [hsub, inv_inv, harg, inv_mul_cancel_left₀ ht0] at h
  exact h

private lemma euler_series_rel_partial_sum (a : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range N, (2 : ℂ) ^ (-(n + 1 : ℤ)) *
        ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * a k =
      (2 : ℂ) ^ (-(N : ℤ)) *
        ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * (∑ j ∈ range k, a j) := by
  let s : ℕ → ℂ := fun k ↦ ∑ j ∈ range k, a j
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hs0 : s 0 = 0 := by simp [s]
    have hpow : (2 : ℂ) ^ (-(N : ℤ)) = 2 * (2 : ℂ) ^ (-((N + 1 : ℕ) : ℤ)) := by
      rw [show (-(N : ℤ)) = 1 + (-((N + 1 : ℕ) : ℤ)) by omega, zpow_add₀ two_ne_zero, zpow_one]
    have hprev : ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * s k =
        ∑ k ∈ range N, (Nat.choose N (k + 1) : ℂ) * s (k + 1) := by
      rw [sum_range_succ' (fun k ↦ (Nat.choose N k : ℂ) * s k), Nat.choose_zero_right, hs0,
        mul_zero, add_zero]
    have hexpand : ∑ k ∈ range (N + 2), (Nat.choose (N + 1) k : ℂ) * s k =
        ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * s (k + 1) +
          ∑ k ∈ range N, (Nat.choose N (k + 1) : ℂ) * s (k + 1) := by
      rw [sum_range_succ' (fun k ↦ (Nat.choose (N + 1) k : ℂ) * s k), Nat.choose_zero_right,
        hs0, mul_zero, add_zero, show ∑ k ∈ range (N + 1), (Nat.choose (N + 1) (k + 1) : ℂ) *
            s (k + 1) = ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * s (k + 1) +
            ∑ k ∈ range (N + 1), (Nat.choose N (k + 1) : ℂ) * s (k + 1) by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ', Nat.cast_add, add_mul],
        sum_range_succ (fun k ↦ (Nat.choose N (k + 1) : ℂ) * s (k + 1)), Nat.choose_succ_self,
        Nat.cast_zero, zero_mul, add_zero]
    have hdiff : ∑ k ∈ range (N + 2), (Nat.choose (N + 1) k : ℂ) * s k -
        2 * ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * s k =
          ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * a k := by
      rw [hexpand, two_mul]; nth_rw 2 [hprev]
      rw [show ∀ A B C : ℂ, A + B - (C + B) = A - C by intros; ring, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by dsimp [s]; rw [sum_range_succ]; ring
    rw [show -((N : ℤ) + 1) = -((N + 1 : ℕ) : ℤ) by push_cast; ring, hpow, mul_assoc]
    calc 2 * ((2 : ℂ) ^ (-((N + 1 : ℕ) : ℤ)) * ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * s k) +
          (2 : ℂ) ^ (-((N + 1 : ℕ) : ℤ)) * ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * a k
        = (2 : ℂ) ^ (-((N + 1 : ℕ) : ℤ)) * (2 * ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * s k +
            ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * a k) := by ring
      _ = (2 : ℂ) ^ (-((N + 1 : ℕ) : ℤ)) *
            ∑ k ∈ range (N + 1 + 1), (Nat.choose (N + 1) k : ℂ) * s k := by rw [← hdiff]; ring_nf

/-- Partial-sum Euler series relation: if the partial sums of `a` converge to `S`, then the
partial sums of its Euler transform `(2 : ℂ) ^ (-(n + 1 : ℤ)) * ∑_{k ≤ n} C(n,k) a_k` also
converge to `S`. -/
theorem tendsto_euler_series_rel {a : ℕ → ℂ} {S : ℂ}
    (ha : Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 S)) :
    Tendsto (fun N ↦ ∑ n ∈ range N,
      (2 : ℂ) ^ (-(n + 1 : ℤ)) * ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * a k)
      atTop (𝓝 S) := by
  simp_rw [euler_series_rel_partial_sum]
  let s : ℕ → ℂ := fun k ↦ ∑ j ∈ range k, a j
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ha) (ε / 2) (half_pos hε)
  have hhead_tend : Tendsto (fun N : ℕ ↦
      (2 : ℝ) ^ (-(N : ℤ)) * ∑ k ∈ range K, (Nat.choose N k : ℝ) * ‖s k - S‖) atTop (𝓝 0) := by
    have hterm : ∀ k ∈ range K, Tendsto (fun N : ℕ ↦
        (2 : ℝ) ^ (-(N : ℤ)) * ((Nat.choose N k : ℝ) * ‖s k - S‖)) atTop (𝓝 0) := fun k _ ↦ by
      have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ k * (1 / 2 : ℝ) ^ N) * ‖s k - S‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one (r := (1 / 2 : ℝ)) k
          (by norm_num)).mul_const ‖s k - S‖
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ by positivity) fun N ↦ ?_
      have hchoose : (Nat.choose N k : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow N k
      rw [zpow_neg, zpow_natCast, ← one_div, one_div_pow]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchoose (norm_nonneg _))
        (by positivity)).trans_eq (by ring)
    simpa [mul_sum] using tendsto_finsetSum (range K) hterm
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hS_eq : S = (2 : ℂ) ^ (-(N : ℤ)) * ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * S := by
    rw [← sum_mul, show ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) = (2 : ℂ) ^ N by
      exact_mod_cast Nat.sum_range_choose N, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ two_ne_zero,
      neg_add_cancel, zpow_zero, one_mul]
  have hdiff : (2 : ℂ) ^ (-(N : ℤ)) * ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * s k - S =
      (2 : ℂ) ^ (-(N : ℤ)) * ∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * (s k - S) := by
    conv_lhs => rhs; rw [hS_eq]
    rw [← mul_sub, ← sum_sub_distrib]; exact congrArg _ (sum_congr rfl fun k _ ↦ by ring)
  rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_zpow, Complex.norm_ofNat]
  have hnorm_sum : ‖∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * (s k - S)‖ ≤
      ∑ k ∈ range (N + 1), (Nat.choose N k : ℝ) * ‖s k - S‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ ↦ by rw [norm_mul, Complex.norm_natCast])
  have hpt : ∀ k : ℕ, ‖s k - S‖ ≤ (if k < K then ‖s k - S‖ else 0) + ε / 2 := fun k ↦ by
    by_cases hk : k < K
    · simp only [hk, ↓reduceIte]; linarith
    · simp only [hk, ↓reduceIte, zero_add]; simpa [dist_eq_norm, s] using (hK k (not_lt.mp hk)).le
  have h1 : ∑ k ∈ range (N + 1), (Nat.choose N k : ℝ) * ‖s k - S‖ ≤
      (∑ k ∈ range (N + 1), if k < K then (Nat.choose N k : ℝ) * ‖s k - S‖ else 0) +
        (2 : ℝ) ^ N * (ε / 2) := by
    rw [← show ∑ k ∈ range (N + 1), (Nat.choose N k : ℝ) * (ε / 2) = (2 : ℝ) ^ N * (ε / 2) by
      rw [← sum_mul, show ∑ k ∈ range (N + 1), (Nat.choose N k : ℝ) = (2 : ℝ) ^ N by
        exact_mod_cast Nat.sum_range_choose N], ← sum_add_distrib]
    exact sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left (hpt k)
      (Nat.cast_nonneg (N.choose k))).trans_eq (by split_ifs <;> ring)
  have h2 : ∑ k ∈ range (N + 1), (if k < K then (Nat.choose N k : ℝ) * ‖s k - S‖ else 0) ≤
      ∑ k ∈ range K, (Nat.choose N k : ℝ) * ‖s k - S‖ := calc
    ∑ k ∈ range (N + 1), (if k < K then (Nat.choose N k : ℝ) * ‖s k - S‖ else 0)
        ≤ ∑ k ∈ range (max (N + 1) K), (if k < K then (Nat.choose N k : ℝ) * ‖s k - S‖ else 0) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) (fun _ _ _ ↦ by positivity)
    _ = ∑ k ∈ range K, (if k < K then (Nat.choose N k : ℝ) * ‖s k - S‖ else 0) :=
          (sum_subset (range_mono (le_max_right _ _)) fun k _ hk ↦ by
            simp only [mem_range, not_lt] at hk; simp [not_lt.mpr hk]).symm
    _ = ∑ k ∈ range K, (Nat.choose N k : ℝ) * ‖s k - S‖ :=
          sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk]
  have hhead_lt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hhead_lt
  calc (2 : ℝ) ^ (-(N : ℤ)) * ‖∑ k ∈ range (N + 1), (Nat.choose N k : ℂ) * (s k - S)‖
      ≤ (2 : ℝ) ^ (-(N : ℤ)) *
          ((∑ k ∈ range K, (Nat.choose N k : ℝ) * ‖s k - S‖) + (2 : ℝ) ^ N * (ε / 2)) := by
        gcongr; linarith
    _ = (2 : ℝ) ^ (-(N : ℤ)) * ∑ k ∈ range K, (Nat.choose N k : ℝ) * ‖s k - S‖ + ε / 2 := by
        rw [mul_add, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, neg_add_cancel,
          zpow_zero, one_mul]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Unconditional Euler series relation: if `HasSum a S`, then the Euler transform
`(2 : ℂ) ^ (-(n + 1 : ℤ)) * ∑_{k ≤ n} C(n,k) a_k` also satisfies `HasSum` to `S`. -/
theorem euler_series_rel_hasSum {a : ℕ → ℂ} {S : ℂ} (ha : HasSum a S) :
    HasSum
      (fun n : ℕ ↦ (2 : ℂ) ^ (-(n + 1 : ℤ)) * ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * a k)
      S := by
  let F : ℕ × ℕ → ℝ := fun q ↦
    (2 : ℝ) ^ (-((q.1 : ℤ) + (q.2 : ℤ) + 1)) * ((q.1 + q.2).choose q.1 : ℝ) * ‖a q.1‖
  have hF_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F (k, m)) ‖a k‖ := fun k ↦ by
    have hs := (negBinom_real_hasSum k (x := (2⁻¹ : ℝ)) (by norm_num)).mul_left
      ((2⁻¹ : ℝ) ^ (k + 1) * ‖a k‖)
    rw [show (2⁻¹ : ℝ) ^ (k + 1) * ‖a k‖ * (1 / (1 - 2⁻¹ : ℝ) ^ (k + 1)) = ‖a k‖ by
      rw [show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num]; field_simp] at hs
    refine hs.congr_fun fun m ↦ ?_
    dsimp [F]
    rw [show (-((k : ℤ) + (m : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) - (m : ℤ) by omega,
      zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]
    simp only [inv_pow]; field_simp
  have hF_anti : Summable (F ∘ antidiagSigmaEquiv) := antidiagSigmaEquiv.summable_iff.mpr
    ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mp ((summable_sigma_of_nonneg fun _ ↦ by
      dsimp [F]; positivity).mpr ⟨fun k ↦ (hF_row k).summable,
      (summable_norm_iff.mpr ha.summable).congr fun k ↦ (hF_row k).tsum_eq.symm⟩))
  have hbound : Summable fun n : ℕ ↦
      (2 : ℝ) ^ (-((n : ℤ) + 1)) * ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * ‖a k‖ := by
    refine (((summable_sigma_of_nonneg fun _ ↦ by dsimp [F]; positivity).mp hF_anti).2).congr
      fun n ↦ ?_
    rw [tsum_fintype, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    dsimp [antidiagSigmaEquiv, F]
    rw [Nat.add_sub_of_le hk_le,
      show (-((k.val : ℤ) + ((n - k.val : ℕ) : ℤ) + 1)) = -((n : ℤ) + 1) by omega]; ring
  have hsum_norm : Summable fun n : ℕ ↦
      ‖(2 : ℂ) ^ (-((n : ℤ) + 1)) * ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * a k‖ :=
    hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, Complex.norm_zpow, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ ↦ by
        rw [norm_mul, Complex.norm_natCast])) (by positivity)
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr
    (tendsto_euler_series_rel ha.tendsto_sum_nat)

/-! ### Section 3: Finite Inner Sums and Constant-Sequence Evaluation -/

/-- Unconditional ring identity for the constant-sequence floor-weighted binomial sum:
`4 * floorEulerSum n μ l (fun _ ↦ 1) =
2 * n * μ * (l + μ) ^ (n - 1) - ((l + μ) ^ n - (l - μ) ^ n)`. -/
theorem four_mul_floorEulerSum_const {R : Type*} [CommRing R] (n : ℕ) (μ l : R) :
    4 * floorEulerSum n μ l (fun _ ↦ 1) =
      2 * (n : R) * μ * (l + μ) ^ (n - 1) - ((l + μ) ^ n - (l - μ) ^ n) := by
  rw [floorEulerSum_def, mul_sum]
  have hsplit :
      ∑ k ∈ range (n + 1),
          4 * ((Nat.choose n k : R) * ((k / 2 : ℕ) : R) * μ ^ k * l ^ (n - k) * 1) =
        2 * (∑ k ∈ range (n + 1), (Nat.choose n k : R) * (k : R) * μ ^ k * l ^ (n - k)) -
          ((∑ k ∈ range (n + 1), (Nat.choose n k : R) * μ ^ k * l ^ (n - k)) -
            ∑ k ∈ range (n + 1), (Nat.choose n k : R) * (-μ) ^ k * l ^ (n - k)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hf := four_mul_nat_div_two (R := R) k
    rw [neg_eq_neg_one_mul, mul_pow]
    linear_combination (Nat.choose n k : R) * μ ^ k * l ^ (n - k) * hf
  have hsum_pos :
      ∑ k ∈ range (n + 1), (Nat.choose n k : R) * μ ^ k * l ^ (n - k) = (l + μ) ^ n := by
    rw [add_comm l μ, add_pow]; exact sum_congr rfl fun k _ ↦ by ring
  have hsum_neg :
      ∑ k ∈ range (n + 1), (Nat.choose n k : R) * (-μ) ^ k * l ^ (n - k) = (l - μ) ^ n := by
    rw [sub_eq_add_neg, add_comm l (-μ), add_pow]; exact sum_congr rfl fun k _ ↦ by ring
  have hsum_k :
      ∑ k ∈ range (n + 1), (Nat.choose n k : R) * (k : R) * μ ^ k * l ^ (n - k) =
        (n : R) * μ * (l + μ) ^ (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero,
        Nat.succ_sub_one, add_comm l μ, add_pow, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      have hch : (Nat.choose (m + 1) (k + 1) : R) * ((k + 1 : ℕ) : R) =
          ((m + 1 : ℕ) : R) * (Nat.choose m k : R) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc (Nat.choose (m + 1) (k + 1) : R) * ((k + 1 : ℕ) : R) * (μ ^ k * μ) * l ^ (m - k)
          = ((m + 1 : ℕ) : R) * (Nat.choose m k : R) * (μ ^ k * μ) * l ^ (m - k) := by rw [hch]
        _ = ((m + 1 : ℕ) : R) * μ * (μ ^ k * l ^ (m - k) * (Nat.choose m k : R)) := by ring
  rw [hsplit, hsum_pos, hsum_neg, hsum_k]; ring

/-- Constant-sequence floor-weighted binomial sum over a field of characteristic zero. -/
theorem floorEulerSum_const {K : Type*} [Field K] [CharZero K] (n : ℕ) (μ l : K) :
    floorEulerSum n μ l (fun _ ↦ 1) =
      μ * (n : K) / 2 * (l + μ) ^ (n - 1) - 1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) := by
  apply mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0)
  rw [four_mul_floorEulerSum_const]; ring

/-- Constant-sequence floor-weighted binomial sum over `ℝ`. -/
theorem floorEulerSum_const_real (n : ℕ) (μ l : ℝ) :
    floorEulerSum n μ l (fun _ ↦ 1) =
      μ * (n : ℝ) / 2 * (l + μ) ^ (n - 1) - 1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) :=
  floorEulerSum_const n μ l

/-- Constant-sequence floor-weighted binomial sum over `ℂ`. -/
theorem floorEulerSum_const_complex (n : ℕ) (μ l : ℂ) :
    floorEulerSum n μ l (fun _ ↦ 1) =
      μ * (n : ℂ) / 2 * (l + μ) ^ (n - 1) - 1 / 4 * ((l + μ) ^ n - (l - μ) ^ n) :=
  floorEulerSum_const n μ l

/-- Finite inner sum evaluation at `μ = 1 / lam` and `l = 1` for `lam ≠ 0`. -/
theorem floorEulerSum_inv_one {K : Type*} [Field K] [CharZero K] (n : ℕ) {lam : K}
    (hlam : lam ≠ 0) :
    floorEulerSum n (1 / lam) 1 (fun _ ↦ 1) =
      (n : K) / 2 * (1 / lam) * (1 + 1 / lam) ^ (n - 1) -
        1 / 4 * ((1 + 1 / lam) ^ n - (1 - 1 / lam) ^ n) := by
  rw [floorEulerSum_const]; field_simp

/-! ### Section 4: Floor-Weighted Euler Transform Theorem -/

private lemma hasDerivAt_powerSeries_of_forall_hasSum {𝕜 : Type*} [RCLike 𝕜] {R : ℝ} (hR : 0 < R)
    {f : 𝕜 → 𝕜} {a : ℕ → 𝕜} (hf : ∀ w : 𝕜, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {w₀ : 𝕜} (hw₀ : ‖w₀‖ < R) :
    HasDerivAt f (∑' k : ℕ, (k : 𝕜) * a k * w₀ ^ (k - 1)) w₀ ∧
      Summable (fun k : ℕ ↦ (k : 𝕜) * a k * w₀ ^ (k - 1)) := by
  obtain ⟨r₁, hw₀_lt_r₁, hr₁_lt_R⟩ := exists_between hw₀
  obtain ⟨r₂, hr₁_lt_r₂, hr₂_lt_R⟩ := exists_between hr₁_lt_R
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg w₀) hw₀_lt_r₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  obtain ⟨C, _, hC⟩ := norm_coeff_mul_pow_le_of_forall_hasSum hr₂_pos.le hr₂_lt_R hf
  let u : ℕ → ℝ := fun k ↦ (C / r₂) * (k : ℝ) * (r₁ / r₂) ^ (k - 1)
  have hu : Summable u := (summable_nat_add_iff 1).1 <| by
    have hnorm : ‖r₁ / r₂‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_lt_one hr₂_pos]; exact hr₁_lt_r₂
    refine (((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left (C / r₂)).add
      ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one hr₂_pos).mpr hr₁_lt_r₂)).mul_left (C / r₂))).congr fun k ↦ ?_
    dsimp [u]; simp only [pow_one]; push_cast; ring
  let g : ℕ → 𝕜 → 𝕜 := fun k z ↦ a k * z ^ k
  let g' : ℕ → 𝕜 → 𝕜 := fun k z ↦ (k : 𝕜) * a k * z ^ (k - 1)
  have hg : ∀ k z, z ∈ Metric.ball (0 : 𝕜) r₁ → HasDerivAt (g k) (g' k z) z := fun k z _ ↦ by
    refine ((hasDerivAt_pow k z).const_mul (a k)).congr_deriv ?_
    cases k with | zero => simp [g'] | succ _ => dsimp [g']; ring
  have hg' : ∀ k z, z ∈ Metric.ball (0 : 𝕜) r₁ → ‖g' k z‖ ≤ u k := fun k z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    cases k with
    | zero => simp [g', u]
    | succ m =>
      dsimp only [g', u]; rw [Nat.add_sub_cancel, norm_mul, norm_mul, RCLike.norm_natCast, norm_pow]
      have hak : ‖a (m + 1)‖ ≤ C / r₂ ^ (m + 1) := (le_div_iff₀ (pow_pos hr₂_pos _)).mpr (hC _)
      have hz_pow : ‖z‖ ^ m ≤ r₁ ^ m := pow_le_pow_left₀ (norm_nonneg _) hz.le m
      have hr₂_ne : r₂ ≠ 0 := hr₂_pos.ne'
      calc ((m + 1 : ℕ) : ℝ) * ‖a (m + 1)‖ * ‖z‖ ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * (C / r₂ ^ (m + 1)) * r₁ ^ m := by gcongr
        _ = C / r₂ * ((m + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ m := by rw [pow_succ', div_pow]; field_simp
  have hw₀_mem : w₀ ∈ Metric.ball (0 : 𝕜) r₁ := by rwa [Metric.mem_ball, dist_zero_right]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : 𝕜) r₁).isPreconnected hg hg' (Metric.mem_ball_self hr₁_pos)
    (hf 0 (by simpa using hR)).summable hw₀_mem
  have hcongr : (fun z ↦ ∑' k : ℕ, g k z) =ᶠ[𝓝 w₀] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw₀_mem] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz; exact (hf z (hz.trans hr₁_lt_R)).tsum_eq
  exact ⟨htsum.congr_of_eventuallyEq hcongr.symm,
    (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hg' k w₀ hw₀_mem)).of_norm⟩

private lemma floorEulerSum_hasSum_rclike {𝕜 : Type*} [RCLike 𝕜]
    (hneg : ∀ k : ℕ, ∀ x : 𝕜, ‖x‖ < 1 →
      HasSum (fun m : ℕ ↦ ((k + m).choose k : 𝕜) * x ^ m) (1 / (1 - x) ^ (k + 1)))
    {R : ℝ} (hR : 0 < R) {f : 𝕜 → 𝕜} {a : ℕ → 𝕜}
    (hf : ∀ w : 𝕜, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {μ l z df : 𝕜} (hz₁ : ‖l * z‖ < 1) (hz₂ : ‖μ * z‖ < R * (1 - ‖l * z‖))
    (hdf : HasDerivAt f df (μ * z / (1 - l * z))) :
    HasSum (fun n ↦ z ^ n * floorEulerSum n μ l a)
      (μ * z / (2 * (1 - l * z) ^ 2) * df -
        1 / 4 * (1 - l * z)⁻¹ * (f (μ * z / (1 - l * z)) - f (-μ * z / (1 - l * z)))) := by
  have h1lz_ne : 1 - l * z ≠ 0 := by
    intro h; have hn : ‖(1 : 𝕜)‖ ≤ ‖1 - l * z‖ + ‖l * z‖ := by
      calc ‖(1 : 𝕜)‖ = ‖(1 - l * z) + l * z‖ := by ring_nf
        _ ≤ ‖1 - l * z‖ + ‖l * z‖ := norm_add_le _ _
    rw [h, norm_zero, zero_add, norm_one] at hn; linarith
  let g : 𝕜 → 𝕜 := fun w ↦ w * deriv f w
  have hg : ∀ w : 𝕜, ‖w‖ < R → HasSum (fun k : ℕ ↦ ((k : 𝕜) * a k) * w ^ k) (g w) :=
    fun w hw ↦ by
      obtain ⟨hd, hs⟩ := hasDerivAt_powerSeries_of_forall_hasSum hR hf hw
      have hmul := hs.hasSum.mul_left w; rw [← hd.deriv] at hmul
      refine hmul.congr_fun fun k ↦ ?_
      cases k with | zero => simp | succ _ => rw [Nat.add_sub_cancel, pow_succ]; ring
  have h1 := eulerTransform_hasSum_rclike hneg hR hg hz₁ hz₂
  have h2 := eulerTransform_hasSum_rclike hneg hR hf hz₁ hz₂
  have h3 := eulerTransform_hasSum_rclike hneg hR hf (μ := -μ) (l := l) (z := z)
    hz₁ (by simpa [neg_mul] using hz₂)
  have hcomb := ((h1.mul_left 2).sub (h2.sub h3)).div_const 4
  have hterm : ∀ n : ℕ, z ^ n * floorEulerSum n μ l a =
      (2 * (z ^ n * ∑ k ∈ range (n + 1),
          (Nat.choose n k : 𝕜) * μ ^ k * l ^ (n - k) * ((k : 𝕜) * a k)) -
        (z ^ n * ∑ k ∈ range (n + 1), (Nat.choose n k : 𝕜) * μ ^ k * l ^ (n - k) * a k -
          z ^ n * ∑ k ∈ range (n + 1),
            (Nat.choose n k : 𝕜) * (-μ) ^ k * l ^ (n - k) * a k)) / 4 := fun n ↦ by
    rw [floorEulerSum_def, eq_comm, div_eq_iff (by norm_num : (4 : 𝕜) ≠ 0)]
    simp_rw [mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    linear_combination -(z ^ n * (Nat.choose n k : 𝕜) * μ ^ k * l ^ (n - k) * a k) *
      (four_mul_nat_div_two (R := 𝕜) k)
  rw [show (2 * ((1 - l * z)⁻¹ * g (μ * z / (1 - l * z))) -
        ((1 - l * z)⁻¹ * f (μ * z / (1 - l * z)) -
          (1 - l * z)⁻¹ * f ((-μ) * z / (1 - l * z)))) / 4 =
      μ * z / (2 * (1 - l * z) ^ 2) * df -
        1 / 4 * (1 - l * z)⁻¹ * (f (μ * z / (1 - l * z)) - f (-μ * z / (1 - l * z))) by
    dsimp [g]; rw [hdf.deriv, neg_mul]; field_simp; ring] at hcomb
  exact hcomb.congr_fun hterm

/-- Floor-weighted Euler transformation: given a power series `f w = ∑' k, a k * w ^ k` on
`‖w‖ < R` with derivative `df` at `μ * z / (1 - l * z)`, for `‖l * z‖ < 1` and
`‖μ * z‖ < R * (1 - ‖l * z‖)` the generating series of `floorEulerSum n μ l a` converges to the
closed form in `df` and `f`. -/
theorem floorEulerSum_hasSum {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {μ l z df : ℂ} (hz₁ : ‖l * z‖ < 1) (hz₂ : ‖μ * z‖ < R * (1 - ‖l * z‖))
    (hdf : HasDerivAt f df (μ * z / (1 - l * z))) :
    HasSum (fun n ↦ z ^ n * floorEulerSum n μ l a)
      (μ * z / (2 * (1 - l * z) ^ 2) * df -
        1 / 4 * (1 - l * z)⁻¹ * (f (μ * z / (1 - l * z)) - f (-μ * z / (1 - l * z)))) :=
  floorEulerSum_hasSum_rclike (fun k _ hx ↦ negBinom_complex_hasSum k hx) hR hf hz₁ hz₂ hdf

/-- Floor-weighted Euler transformation for a function complex-differentiable on
`Metric.ball 0 R`. -/
theorem floorEulerSum_hasSum_of_differentiableOn {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    {μ l z : ℂ} (hz₁ : ‖l * z‖ < 1) (hz₂ : ‖μ * z‖ < R * (1 - ‖l * z‖)) :
    HasSum (fun n ↦ z ^ n * floorEulerSum n μ l (fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)))
      (μ * z / (2 * (1 - l * z) ^ 2) * deriv f (μ * z / (1 - l * z)) -
        1 / 4 * (1 - l * z)⁻¹ * (f (μ * z / (1 - l * z)) - f (-μ * z / (1 - l * z)))) :=
  floorEulerSum_hasSum hR (fun _ hw ↦ hasSum_iteratedDeriv_of_differentiableOn hR hf hw) hz₁ hz₂
    ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; exact norm_div_one_sub_lt hz₁ hz₂))).hasDerivAt)

/-- Local analyticity version of the floor-weighted Euler transformation: if `f` is complex
analytic at `0`, the transformation holds on an open disc `‖z‖ < r` for every `μ, l : ℂ`. -/
theorem floorEulerSum_hasSum_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (μ l : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum
        (fun n ↦ z ^ n * floorEulerSum n μ l (fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)))
        (μ * z / (2 * (1 - l * z) ^ 2) * deriv f (μ * z / (1 - l * z)) -
          1 / 4 * (1 - l * z)⁻¹ * (f (μ * z / (1 - l * z)) - f (-μ * z / (1 - l * z)))) := by
  obtain ⟨_, r₀, hp⟩ := hf
  have hR_ex : ∃ R : ℝ, 0 < R ∧ (ENNReal.ofReal R) < r₀ := by
    rcases eq_or_ne r₀ ⊤ with rfl | hr₀_top
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · have hr₀_pos : 0 < r₀.toReal := ENNReal.toReal_pos hp.r_pos.ne' hr₀_top
      exact ⟨r₀.toReal / 2, half_pos hr₀_pos, ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr
        (half_lt_self hr₀_pos)).trans_eq (ENNReal.ofReal_toReal hr₀_top)⟩
  obtain ⟨R, hR, hR_lt⟩ := hR_ex
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) :=
    (hp.mono hp.r_pos le_rfl).analyticOnNhd.differentiableOn.mono fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz; rw [Metric.mem_eball, edist_zero_right,
        ← ofReal_norm]; exact ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hz).trans hR_lt
  refine ⟨R / (‖μ‖ + R * ‖l‖ + 1), by positivity, fun z hz ↦ ?_⟩
  have hprod : (‖μ‖ + R * ‖l‖ + 1) * ‖z‖ < R := (lt_div_iff₀' (by positivity)).mp hz
  exact floorEulerSum_hasSum_of_differentiableOn hR hf_diff
    (by rw [norm_mul]; nlinarith [norm_nonneg μ, norm_nonneg l, norm_nonneg z])
    (by rw [norm_mul, norm_mul]; nlinarith [norm_nonneg z])

/-- Special case `μ = 1, l = 1` of the floor-weighted Euler transformation. -/
theorem floorEulerSum_one_one_hasSum {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {z df : ℂ} (hz₁ : ‖z‖ < 1) (hz₂ : ‖z‖ < R * (1 - ‖z‖))
    (hdf : HasDerivAt f df (z / (1 - z))) :
    HasSum (fun n ↦ z ^ n * floorEulerSum n 1 1 a)
      (z / (2 * (1 - z) ^ 2) * df -
        1 / 4 * (1 - z)⁻¹ * (f (z / (1 - z)) - f (-z / (1 - z)))) := by
  simpa using floorEulerSum_hasSum hR hf (μ := 1) (l := 1) (z := z)
    (by simpa using hz₁) (by simpa using hz₂) (by simpa using hdf)

/-- Real version of the floor-weighted Euler transformation. -/
theorem floorEulerSum_real_hasSum {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ w : ℝ, |w| < R → HasSum (fun k ↦ a k * w ^ k) (f w))
    {μ l z df : ℝ} (hz₁ : |l * z| < 1) (hz₂ : |μ * z| < R * (1 - |l * z|))
    (hdf : HasDerivAt f df (μ * z / (1 - l * z))) :
    HasSum (fun n ↦ z ^ n * floorEulerSum n μ l a)
      (μ * z / (2 * (1 - l * z) ^ 2) * df -
        1 / 4 * (1 - l * z)⁻¹ * (f (μ * z / (1 - l * z)) - f (-μ * z / (1 - l * z)))) :=
  floorEulerSum_hasSum_rclike (fun k _ hx ↦ negBinom_real_hasSum k hx) hR
    (fun w hw ↦ hf w (by simpa [Real.norm_eq_abs] using hw))
    (by simpa [Real.norm_eq_abs] using hz₁) (by simpa [Real.norm_eq_abs] using hz₂) hdf

/-! ### Section 5: Repaired Limit Corollary, Analytic Bridges, and Erratum #1 -/

private lemma hasSum_odd_subseq_rclike {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → 𝕜} {f1 fm1 : 𝕜}
    (hf1 : HasSum a f1) (hfm1 : HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * a n) fm1) :
    HasSum (fun n : ℕ ↦ a (2 * n + 1)) (1 / 2 * (f1 - fm1)) := by
  let g : ℕ → 𝕜 := fun k ↦ 1 / 2 * (a k - (-1 : 𝕜) ^ k * a k)
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
    fun m₁ m₂ (h : 2 * m₁ + 1 = 2 * m₂ + 1) ↦ by omega
  have hg' : HasSum (fun n : ℕ ↦ g (2 * n + 1)) (1 / 2 * (f1 - fm1)) := by
    refine (hinj.hasSum_iff (f := g) fun k hk ↦ ?_).mpr ((hf1.sub hfm1).mul_left (1 / 2 : 𝕜))
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · dsimp [g]; simp [pow_mul]
    · exact False.elim (hk ⟨m, rfl⟩)
  refine hg'.congr_fun fun n ↦ ?_
  dsimp [g]; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring

private lemma floorEulerSum_limit_hasSum_rclike {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → 𝕜}
    {f1 fm1 df1 : 𝕜} (hf1 : HasSum a f1) (hfm1 : HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * a n) fm1)
    (hdf1 : HasSum (fun n : ℕ ↦ (n : 𝕜) * a n) df1) :
    HasSum (fun k : ℕ ↦ ((k / 2 : ℕ) : 𝕜) * a k) (1 / 2 * (df1 - ∑' n : ℕ, a (2 * n + 1))) := by
  have hodd := hasSum_odd_subseq_rclike hf1 hfm1
  have hcomb := ((hdf1.mul_left 2).sub (hf1.sub hfm1)).div_const 4
  rw [show (2 * df1 - (f1 - fm1)) / 4 = 1 / 2 * (df1 - ∑' n : ℕ, a (2 * n + 1)) by
    rw [hodd.tsum_eq]; ring] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  rw [eq_comm, div_eq_iff (by norm_num : (4 : 𝕜) ≠ 0)]
  linear_combination -(a k) * (four_mul_nat_div_two (R := 𝕜) k)

/-- Repaired limit corollary in `ℂ`: if `∑ a_n = f1`, `∑ (-1)^n a_n = fm1`, and `∑ n a_n = df1`
converge unconditionally (`HasSum`), then `∑ a_{2n+1}` is summable and
`∑ ⌊k/2⌋ a_k = (df1 - ∑' n, a (2n + 1)) / 2`. -/
theorem floorEulerSum_limit_hasSum {a : ℕ → ℂ} {f1 fm1 df1 : ℂ}
    (hf1 : HasSum a f1) (hfm1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * a n) fm1)
    (hdf1 : HasSum (fun n : ℕ ↦ (n : ℂ) * a n) df1) :
    HasSum (fun k : ℕ ↦ ((k / 2 : ℕ) : ℂ) * a k) (1 / 2 * (df1 - ∑' n : ℕ, a (2 * n + 1))) :=
  floorEulerSum_limit_hasSum_rclike hf1 hfm1 hdf1

/-- Odd-subsequence summability and sum in `ℂ` under the hypotheses of
`floorEulerSum_limit_hasSum`. -/
theorem floorEulerSum_limit_odd_hasSum {a : ℕ → ℂ} {f1 fm1 : ℂ}
    (hf1 : HasSum a f1) (hfm1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * a n) fm1) :
    HasSum (fun n : ℕ ↦ a (2 * n + 1)) (1 / 2 * (f1 - fm1)) :=
  hasSum_odd_subseq_rclike hf1 hfm1

/-- Evaluated `tsum` form of `floorEulerSum_limit_hasSum`. -/
theorem floorEulerSum_limit_tsum {a : ℕ → ℂ} {f1 fm1 df1 : ℂ}
    (hf1 : HasSum a f1) (hfm1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * a n) fm1)
    (hdf1 : HasSum (fun n : ℕ ↦ (n : ℂ) * a n) df1) :
    ∑' k : ℕ, ((k / 2 : ℕ) : ℂ) * a k = 1 / 2 * (df1 - ∑' n : ℕ, a (2 * n + 1)) :=
  (floorEulerSum_limit_hasSum hf1 hfm1 hdf1).tsum_eq

/-- Real version of `floorEulerSum_limit_hasSum`. -/
theorem floorEulerSum_limit_real_hasSum {a : ℕ → ℝ} {f1 fm1 df1 : ℝ}
    (hf1 : HasSum a f1) (hfm1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) fm1)
    (hdf1 : HasSum (fun n : ℕ ↦ (n : ℝ) * a n) df1) :
    HasSum (fun k : ℕ ↦ ((k / 2 : ℕ) : ℝ) * a k) (1 / 2 * (df1 - ∑' n : ℕ, a (2 * n + 1))) :=
  floorEulerSum_limit_hasSum_rclike hf1 hfm1 hdf1

/-- Real `tsum` form of `floorEulerSum_limit_real_hasSum`. -/
theorem floorEulerSum_limit_real_tsum {a : ℕ → ℝ} {f1 fm1 df1 : ℝ}
    (hf1 : HasSum a f1) (hfm1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) fm1)
    (hdf1 : HasSum (fun n : ℕ ↦ (n : ℝ) * a n) df1) :
    ∑' k : ℕ, ((k / 2 : ℕ) : ℝ) * a k = 1 / 2 * (df1 - ∑' n : ℕ, a (2 * n + 1)) :=
  (floorEulerSum_limit_real_hasSum hf1 hfm1 hdf1).tsum_eq

/-- Analytic-disc bridge for the repaired limit corollary: if `1 < R` and `f` is complex
differentiable on `Metric.ball 0 R`, then all series hypotheses at `± 1` hold automatically for
the Taylor coefficients `a n = iteratedDeriv n f 0 / n !`. -/
theorem floorEulerSum_limit_of_radius_gt_one {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    let a : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
    ∑' k : ℕ, ((k / 2 : ℕ) : ℂ) * a k = 1 / 2 * (deriv f 1 - ∑' n : ℕ, a (2 * n + 1)) := by
  intro a
  have hR0 : 0 < R := zero_lt_one.trans hR
  have h1_mem : ‖(1 : ℂ)‖ < R := by simpa using hR
  have hf1 : HasSum a (f 1) := by
    simpa [a] using hasSum_iteratedDeriv_of_differentiableOn hR0 hf h1_mem
  have hfm1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * a n) (f (-1)) :=
    (hasSum_iteratedDeriv_of_differentiableOn hR0 hf (by simpa using hR)).congr_fun
      fun n ↦ by dsimp [a]; ring
  have hdf1 : HasSum (fun n : ℕ ↦ (n : ℕ) * a n) (deriv f 1) := by
    obtain ⟨hd, hs⟩ := hasDerivAt_powerSeries_of_forall_hasSum hR0
      (fun _ hw ↦ hasSum_iteratedDeriv_of_differentiableOn hR0 hf hw) h1_mem
    rw [hd.deriv]; simpa [a] using hs.hasSum
  exact floorEulerSum_limit_tsum hf1 hfm1 hdf1

/-- Summable-derivative bridge on the unit disc: if `f` is represented by `∑ a_n w^n` on `‖w‖ < 1`
and `∑ n a_n` is summable, then `deriv f (t : ℂ) → ∑' n, n a_n` as `t → 1⁻` and
`∑' k, ⌊k/2⌋ a_k = (∑' n, n a_n - ∑' n, a (2n + 1)) / 2`. -/
theorem floorEulerSum_limit_of_summable_mul_nat {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n ↦ a n * w ^ n) (f w))
    (hna : Summable (fun n : ℕ ↦ (n : ℂ) * a n)) :
    Tendsto (fun t : ℝ ↦ deriv f (t : ℂ)) (𝓝[<] 1) (𝓝 (∑' n : ℕ, (n : ℂ) * a n)) ∧
      ∑' k : ℕ, ((k / 2 : ℕ) : ℂ) * a k =
        1 / 2 * ((∑' n : ℕ, (n : ℂ) * a n) - ∑' n : ℕ, a (2 * n + 1)) := by
  have ha_summable : Summable a := by
    refine (summable_norm_iff.mpr hna).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn)
  have ham1_summable : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * a n :=
    (summable_norm_iff.mpr ha_summable).of_norm_bounded fun n ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine ⟨?_, floorEulerSum_limit_tsum ha_summable.hasSum ham1_summable.hasSum hna.hasSum⟩
  let b : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ) * a (n + 1)
  have hb_hasSum : HasSum b (∑' n : ℕ, (n : ℂ) * a n) := by
    simpa [sum_range_one, b] using
      (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℂ) * a n) 1).mpr hna.hasSum
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hb_hasSum.tendsto_sum_nat
  rw [tendsto_map'_iff] at habel
  refine habel.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have ht_norm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  obtain ⟨hd, hs⟩ := hasDerivAt_powerSeries_of_forall_hasSum zero_lt_one hf ht_norm
  rw [Function.comp_apply, hd.deriv]
  have hs' : Summable fun n : ℕ ↦ b n * (t : ℂ) ^ n :=
    ((summable_nat_add_iff 1).2 hs).congr fun n ↦ rfl
  rw [hs'.hasSum.tsum_eq, hs.tsum_eq_zero_add]; simp [b]

private lemma tendsto_sum_range_neg_one_pow_div_succ :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n / (n + 1 : ℝ)) atTop (𝓝 (Real.log 2)) := by
  let b : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (n + 1 : ℝ)
  have hzero : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨L, hL⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero (fun m n hmn ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) hzero
  have hS : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, b n) atTop (𝓝 L) :=
    hL.congr fun _ ↦ sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x) / x) 1 :=
      ((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).div continuousAt_id one_ne_zero
    rw [show Real.log 2 = Real.log (1 + 1) / 1 by norm_num]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun x : ℝ ↦ ∑' n : ℕ, b n * x ^ n) =ᶠ[𝓝[<] 1] fun x : ℝ ↦ Real.log (1 + x) / x := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hx_norm : ‖(-x : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hsum_c : HasSum (fun n : ℕ ↦ ((b n * x ^ n : ℝ) : ℂ))
        ((Complex.log (1 + (x : ℂ))) / (x : ℂ)) := by
      rw [show Complex.log (1 + (x : ℂ)) / (x : ℂ) = (x : ℂ)⁻¹ * (- -Complex.log (1 - (-x : ℂ))) by
        rw [neg_neg, sub_neg_eq_add, div_eq_inv_mul]]
      refine ((Complex.hasSum_taylorSeries_neg_log' hx_norm).neg.mul_left (x : ℂ)⁻¹).congr_fun
        fun n ↦ ?_
      dsimp [b]; push_cast
      rw [neg_eq_neg_one_mul (x : ℂ), mul_pow, pow_succ]; field_simp; ring
    have hre := Complex.hasSum_re hsum_c
    rw [show (Complex.log (1 + (x : ℂ)) / (x : ℂ)).re = Real.log (1 + x) / x by
      rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by linarith [hx.1]), ← Complex.ofReal_div, Complex.ofReal_re]] at hre
    exact hre.tsum_eq
  rwa [tendsto_nhds_unique ((Real.tendsto_tsum_powerSeries_nhdsWithin_lt hS).congr' heq) hlog] at hS

/-- Counterexample showing that existence of `f 1`, `f (-1)`, and `f' 1` alone is insufficient
for convergence of `∑ ⌊k/2⌋ a_k`: for
`a k = if k = 0 then 0 else if Even k then (-1)^(k/2)/(k/2) else 0` and
`f z = -Complex.log (1 + z ^ 2)`, `f` is holomorphic on `{z | 0 < (1 + z ^ 2).re}` containing
`{0, 1, -1}`, `f w = ∑' n, a n * w ^ n` on `‖w‖ < 1`, both `∑ a_n` and `∑ (-1)^n a_n` converge
in partial sums to `f 1` and `f (-1)` respectively, `HasDerivAt f (-1) 1`, and
`HasSum (fun n ↦ a (2 * n + 1)) 0`, yet `∑' k, ⌊k/2⌋ a_k` fails both unconditional summability
and partial-sum convergence. -/
theorem erratum_cor2_counterexample :
    let a : ℕ → ℂ := fun k ↦
      if k = 0 then 0 else if Even k then (-1 : ℂ) ^ (k / 2) / ((k / 2 : ℕ) : ℂ) else 0
    let f : ℂ → ℂ := fun z ↦ -Complex.log (1 + z ^ 2)
    DifferentiableOn ℂ f {z | 0 < (1 + z ^ 2).re} ∧
      ({0, 1, -1} : Set ℂ) ⊆ {z | 0 < (1 + z ^ 2).re} ∧
      (∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n ↦ a n * w ^ n) (f w)) ∧
      Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 (f 1)) ∧
      Tendsto (fun N ↦ ∑ n ∈ range N, (-1 : ℂ) ^ n * a n) atTop (𝓝 (f (-1))) ∧
      HasDerivAt f (-1) 1 ∧
      HasSum (fun n ↦ a (2 * n + 1)) 0 ∧
      ¬ Summable (fun k ↦ ((k / 2 : ℕ) : ℂ) * a k) ∧
      ¬ ∃ L, Tendsto (fun N ↦ ∑ k ∈ range N, ((k / 2 : ℕ) : ℂ) * a k) atTop (𝓝 L) := by
  intro a f
  have hdiff : DifferentiableOn ℂ f {z | 0 < (1 + z ^ 2).re} := fun z hz ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * z) z :=
      ((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_pow 2 z)).congr_deriv (by simp)
    exact ((Complex.hasDerivAt_log (Or.inl hz)).comp z
      h1).neg.differentiableAt.differentiableWithinAt
  have hmem : ({0, 1, -1} : Set ℂ) ⊆ {z | 0 < (1 + z ^ 2).re} := fun z hz ↦ by
    rcases hz with rfl | rfl | rfl <;> simp [Set.mem_ofPred_eq]
  have hpow : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n ↦ a n * w ^ n) (f w) := fun w hw ↦ by
    have hw2 : ‖-(w ^ 2)‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith [norm_nonneg w]
    have hlog := Complex.hasSum_taylorSeries_neg_log' hw2
    rw [show -Complex.log (1 - -(w ^ 2)) = f w by dsimp [f]; rw [sub_neg_eq_add]] at hlog
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * (m + 1)) :=
      fun m₁ m₂ (h : 2 * (m₁ + 1) = 2 * (m₂ + 1)) ↦ by omega
    refine (hinj.hasSum_iff (f := fun n ↦ a n * w ^ n) fun n hn ↦ ?_).mp ?_
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [a]
      · rcases Nat.even_or_odd n with hev | hodd
        · obtain ⟨m, rfl⟩ := hev; have hm1 : 1 ≤ m := by omega
          exact False.elim (hn ⟨m - 1, by dsimp; omega⟩)
        · simp [a, hn0, Nat.not_even_iff_odd.mpr hodd]
    · refine hlog.congr_fun fun m ↦ ?_
      have ha_eq : a (2 * (m + 1)) = (-1 : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
        simp [a, even_two.mul_right _, Nat.mul_div_right _ zero_lt_two]
      rw [Function.comp_apply, ha_eq, neg_eq_neg_one_mul (w ^ 2), mul_pow, ← pow_mul,
        show 2 * (m + 1) = (m + 1) * 2 by ring]; push_cast; ring
  have hpartial : ∀ N : ℕ, ∑ n ∈ range N, a n =
      -(((∑ m ∈ range ((N - 1) / 2), (-1 : ℝ) ^ m / (m + 1 : ℝ) : ℝ) : ℂ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      rcases N with _ | M
      · simp [a]
      · rcases Nat.even_or_odd' (M + 1) with ⟨r, hr | hr⟩
        · rcases r with _ | m
          · omega
          · have hev : Even (M + 1) := ⟨m + 1, by omega⟩
            have ha_eq : a (M + 1) = -(((-1 : ℝ) ^ m / ((m : ℝ) + 1) : ℝ) : ℂ) := by
              have ha0 : a (M + 1) = (-1 : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
                simp [a, hev, show (M + 1) / 2 = m + 1 by omega]
              rw [ha0, pow_succ', neg_one_mul]; push_cast; ring
            rw [show (M + 1 + 1 - 1) / 2 = m + 1 by omega,
              show (M + 1 - 1) / 2 = m by omega, sum_range_succ, ha_eq]; push_cast; ring
        · have ha_eq : a (M + 1) = 0 := by
            simp only [a, Nat.not_even_iff_odd.mpr ⟨r, hr⟩, ↓reduceIte, ite_self]
          rw [show (M + 1 + 1 - 1) / 2 = r by omega, show (M + 1 - 1) / 2 = r by omega, ha_eq,
            add_zero]
  have hf1_val : f 1 = -((Real.log 2 : ℝ) : ℂ) := by
    dsimp [f]
    rw [one_pow, show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]
  have ha1 : Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 (f 1)) := by
    have hind : Tendsto (fun N : ℕ ↦ (N - 1) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B + 1, fun n hn ↦ by omega⟩
    have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sum_range_neg_one_pow_div_succ.comp hind)).neg
    rw [← hf1_val] at hcomp; exact hcomp.congr fun N ↦ (hpartial N).symm
  have ham1 : Tendsto (fun N ↦ ∑ n ∈ range N, (-1 : ℂ) ^ n * a n) atTop (𝓝 (f (-1))) := by
    rw [show f (-1) = f 1 by dsimp [f]; norm_num]
    exact ha1.congr fun N ↦ sum_congr rfl fun n _ ↦ by
      dsimp [a]; split_ifs with h0 hev
      · simp
      · obtain ⟨m, rfl⟩ := hev; rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      · simp
  have hderiv1 : HasDerivAt f (-1) 1 :=
    (((Complex.hasDerivAt_log (Or.inl (by norm_num))).comp 1
      ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).add (hasDerivAt_pow 2 (1 : ℂ)))).neg).congr_deriv
      (by norm_num)
  have hodd0 : HasSum (fun n ↦ a (2 * n + 1)) 0 := hasSum_zero.congr_fun fun n ↦ by
    dsimp [a]; simp [Nat.not_even_iff_odd.mpr ⟨n, rfl⟩]
  have hnot_tend : ¬ ∃ L, Tendsto (fun N ↦ ∑ k ∈ range N, ((k / 2 : ℕ) : ℂ) * a k) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hterm_tend : Tendsto (fun k : ℕ ↦ ((k / 2 : ℕ) : ℂ) * a k) atTop (𝓝 0) := by
      have hd := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
      rw [sub_self] at hd
      exact hd.congr fun N ↦ by
        dsimp only [Function.comp_apply]; rw [sum_range_succ, add_sub_cancel_left]
    have hsub_tend := (hterm_tend.comp (tendsto_atTop_atTop.mpr fun B ↦
      ⟨B, fun m hm ↦ by omega⟩ : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop)).norm
    rw [norm_zero] at hsub_tend
    have hnorm1 : ∀ m : ℕ, ‖(((2 * (m + 1) / 2 : ℕ) : ℂ) * a (2 * (m + 1)))‖ = 1 := fun m ↦ by
      have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [a, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero,
        and_false, or_self, ↓reduceIte, even_two.mul_right _, Nat.mul_div_right _ zero_lt_two]
      rw [mul_div_cancel₀ _ hm1_ne, norm_pow, norm_neg, norm_one, one_pow]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hsub_tend.congr fun m ↦ hnorm1 m))
  exact ⟨hdiff, hmem, hpow, ha1, ham1, hderiv1, hodd0,
    fun hs ↦ hnot_tend ⟨_, hs.hasSum.tendsto_sum_nat⟩, hnot_tend⟩

/-! ### Section 6: Zeta Series Application and Erratum #2 -/

/-- For `1 < s.re`, `Complex.polylog s 1 = riemannZeta s`. -/
theorem polylog_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.polylog s 1 = riemannZeta s := by
  rw [Complex.polylog_def, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact tsum_congr fun n ↦ by rw [one_pow]

private lemma summable_nat_div_add_one_pow {m : ℕ} (hm : 3 ≤ m) {g : ℕ → ℕ}
    (hg : ∀ k : ℕ, g k ≤ k + 1) :
    Summable (fun k : ℕ ↦ (g k : ℝ) / ((k + 1 : ℝ) ^ m)) := by
  refine (Harmonic.summable_one_div_nat_add_one_pow (by omega : 2 ≤ m - 1)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hg_le : (g k : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hg k
  rw [show (k + 1 : ℝ) ^ m = (k + 1 : ℝ) * (k + 1 : ℝ) ^ (m - 1) by
    rw [← pow_succ', show m - 1 + 1 = m by omega]]
  calc (g k : ℝ) / ((k + 1 : ℝ) * (k + 1 : ℝ) ^ (m - 1))
      ≤ ((k : ℝ) + 1) / ((k + 1 : ℝ) * (k + 1 : ℝ) ^ (m - 1)) := by gcongr
    _ = 1 / ((k : ℝ) + 1) ^ (m - 1) := by field_simp

/-- Summability of `k ↦ ⌊(k + 1) / 2⌋ / (k + 1) ^ m` for `3 ≤ m`. -/
theorem summable_floor_div_pow {m : ℕ} (hm : 3 ≤ m) :
    Summable (fun k : ℕ ↦ (((k + 1) / 2 : ℕ) : ℝ) / ((k + 1 : ℝ) ^ m)) :=
  summable_nat_div_add_one_pow hm fun k ↦ Nat.div_le_self (k + 1) 2

private lemma hasSum_floor_div_nat_pow_zeta {m : ℕ} (hm : 3 ≤ m) :
    HasSum (fun k : ℕ ↦ ((k / 2 : ℕ) : ℝ) / (k : ℝ) ^ m)
      (1 / 2 * ((riemannZeta ((m - 1 : ℕ) : ℂ)).re -
        (1 - (2 : ℝ) ^ (-(m : ℤ))) * (riemannZeta (m : ℂ)).re)) := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1 / (n : ℝ) ^ m
  have ha1 : HasSum a (riemannZeta (m : ℂ)).re := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one]; simp only [a, ↓reduceIte, sub_zero]
    exact (Harmonic.hasSum_one_div_nat_add_one_pow (by omega : 2 ≤ m)).congr_fun fun _ ↦ by simp
  have ham1 : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) :=
    (summable_norm_iff.mpr ha1.summable).of_norm_bounded fun n ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hda1 : HasSum (fun n : ℕ ↦ (n : ℝ) * a n) (riemannZeta ((m - 1 : ℕ) : ℂ)).re := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one]; simp only [Nat.cast_zero, zero_mul, sub_zero]
    refine (Harmonic.hasSum_one_div_nat_add_one_pow (by omega : 2 ≤ m - 1)).congr_fun fun k ↦ ?_
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((k : ℝ) + 1) ^ m = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (m - 1) by
      rw [← pow_succ', show m - 1 + 1 = m by omega]]; field_simp
  have hodd : ∑' n : ℕ, a (2 * n + 1) = (1 - (2 : ℝ) ^ (-(m : ℤ))) * (riemannZeta (m : ℂ)).re := by
    have heq : (fun n : ℕ ↦ a (2 * n + 1)) = fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ m := by
      ext n; simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [heq, Harmonic.tsum_one_div_two_mul_add_one_pow (by omega : 2 ≤ m), zpow_neg, zpow_natCast,
      one_div]
  have hlim := floorEulerSum_limit_real_hasSum ha1 ham1.hasSum hda1
  rw [hodd] at hlim
  refine hlim.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp [a]
  | succ j => simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one_div]

/-- For `3 ≤ m`, the shifted series `∑_{k=0}^\infty ⌊(k + 1) / 2⌋ / (k + 1) ^ m` converges
unconditionally to `((Re ζ(m - 1)) - (1 - 2 ^ (-m)) (Re ζ(m))) / 2`. -/
theorem hasSum_floor_div_pow_eq_zeta {m : ℕ} (hm : 3 ≤ m) :
    HasSum (fun k : ℕ ↦ (((k + 1) / 2 : ℕ) : ℝ) / ((k + 1 : ℝ) ^ m))
      (1 / 2 * ((riemannZeta ((m - 1 : ℕ) : ℂ)).re -
        (1 - (2 : ℝ) ^ (-(m : ℤ))) * (riemannZeta (m : ℂ)).re)) := by
  have h0 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ ((k / 2 : ℕ) : ℝ) / (k : ℝ) ^ m)).mpr
    (hasSum_floor_div_nat_pow_zeta hm)
  simp only [sum_range_one, Nat.zero_div, Nat.cast_zero, zero_div, sub_zero] at h0
  exact h0.congr_fun fun k ↦ by push_cast; rfl

/-- Evaluated `tsum` form of `hasSum_floor_div_pow_eq_zeta` for `3 ≤ m`:
`∑' k : ℕ, ⌊(k + 1) / 2⌋ / (k + 1) ^ m = ((Re ζ(m - 1)) - (1 - 2 ^ (-m)) (Re ζ(m))) / 2`. -/
theorem tsum_floor_div_pow_eq_zeta {m : ℕ} (hm : 3 ≤ m) :
    ∑' k : ℕ, (((k + 1) / 2 : ℕ) : ℝ) / ((k + 1 : ℝ) ^ m) =
      1 / 2 * ((riemannZeta ((m - 1 : ℕ) : ℂ)).re -
        (1 - (2 : ℝ) ^ (-(m : ℤ))) * (riemannZeta (m : ℂ)).re) :=
  (hasSum_floor_div_pow_eq_zeta hm).tsum_eq

/-- At `m = 3`, the shifted series `∑_{k=0}^\infty ⌊(k + 1) / 2⌋ / (k + 1) ^ 3` converges
unconditionally to `π ^ 2 / 12 - 7 / 16 * (Re ζ(3))`. -/
theorem hasSum_floor_div_cube :
    HasSum (fun k : ℕ ↦ (((k + 1) / 2 : ℕ) : ℝ) / ((k + 1 : ℝ) ^ 3))
      (Real.pi ^ 2 / 12 - 7 / 16 * (riemannZeta 3).re) := by
  convert hasSum_floor_div_pow_eq_zeta (by decide : 3 ≤ 3) using 1
  norm_num [Harmonic.riemannZeta_two_re]; ring

/-- Evaluated `tsum` form at `m = 3`:
`∑' k : ℕ, ⌊(k + 1) / 2⌋ / (k + 1) ^ 3 = π ^ 2 / 12 - 7 / 16 * (Re ζ(3))`. -/
theorem tsum_floor_div_cube :
    ∑' k : ℕ, (((k + 1) / 2 : ℕ) : ℝ) / ((k + 1 : ℝ) ^ 3) =
      Real.pi ^ 2 / 12 - 7 / 16 * (riemannZeta 3).re :=
  hasSum_floor_div_cube.tsum_eq

private def diagSigmaEquiv : (Σ k : ℕ, Fin (k / 2 + 1)) ≃ ℕ+ × ℕ where
  toFun p := (⟨p.1 + 1 - 2 * p.2.val, by have := p.2.isLt; omega⟩, p.2.val)
  invFun q := ⟨(q.1 : ℕ) + 2 * q.2 - 1, ⟨q.2, by have := q.1.pos; omega⟩⟩
  left_inv p := by
    rcases p with ⟨k, j⟩
    have hadd : (⟨k + 1 - 2 * j.val, by have := j.isLt; omega⟩ : ℕ+).val + 2 * j.val - 1 = k := by
      have := j.isLt; simp; omega
    exact Sigma.ext hadd ((Fin.heq_ext_iff (by dsimp; rw [hadd])).mpr rfl)
  right_inv q := by
    rcases q with ⟨n, j⟩; exact Prod.ext (PNat.eq (by have := n.pos; dsimp; omega)) rfl

/-- Repaired diagonal zeta series: for `3 ≤ m`,
`∑' n : ℕ+, ∑' j : ℕ, 1 / (n + 2 * j) ^ m = ((Re ζ(m - 1)) + (1 - 2 ^ (-m)) (Re ζ(m))) / 2`. -/
theorem tsum_gap_diagonal_series {m : ℕ} (hm : 3 ≤ m) :
    ∑' n : ℕ+, ∑' j : ℕ, (1 : ℝ) / ((n : ℝ) + 2 * j) ^ m =
      1 / 2 * ((riemannZeta ((m - 1 : ℕ) : ℂ)).re +
        (1 - (2 : ℝ) ^ (-(m : ℤ))) * (riemannZeta (m : ℂ)).re) := by
  let F : ℕ+ × ℕ → ℝ := fun q ↦ (1 : ℝ) / ((q.1 : ℝ) + 2 * q.2) ^ m
  have hfib : ∀ k : ℕ,
      (∑' j : Fin (k / 2 + 1), F (diagSigmaEquiv ⟨k, j⟩)) =
        ((k / 2 + 1 : ℕ) : ℝ) / (k + 1 : ℝ) ^ m := fun k ↦ by
    rw [tsum_fintype]
    have hterm : ∀ j : Fin (k / 2 + 1), F (diagSigmaEquiv ⟨k, j⟩) = 1 / (k + 1 : ℝ) ^ m :=
      fun j ↦ by
        have hlt := j.isLt; dsimp [F, diagSigmaEquiv]
        rw [show ((k + 1 - 2 * j.val : ℕ) : ℝ) + 2 * (j.val : ℝ) = (k : ℝ) + 1 by
          exact_mod_cast (by omega : k + 1 - 2 * j.val + 2 * j.val = k + 1)]
    simp_rw [hterm, sum_const, card_fin, nsmul_eq_mul, mul_one_div]
  have houter : Summable fun k : ℕ ↦ ∑' j : Fin (k / 2 + 1), F (diagSigmaEquiv ⟨k, j⟩) := by
    simp_rw [hfib]; exact summable_nat_div_add_one_pow hm fun k ↦ by omega
  have hsigma : Summable fun p : Σ k : ℕ, Fin (k / 2 + 1) ↦ F (diagSigmaEquiv p) :=
    (summable_sigma_of_nonneg fun _ ↦ by dsimp [F]; positivity).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, houter⟩
  have hprod : Summable F := diagSigmaEquiv.summable_iff.mp hsigma
  have hswap : ∑' n : ℕ+, ∑' j : ℕ, F (n, j) =
      ∑' k : ℕ, ((k / 2 + 1 : ℕ) : ℝ) / (k + 1 : ℝ) ^ m := by
    rw [← hprod.tsum_prod' ((summable_prod_of_nonneg fun _ ↦ by dsimp [F]; positivity).mp hprod).1,
      ← diagSigmaEquiv.tsum_eq F, hsigma.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    exact tsum_congr hfib
  have hsplit_term : ∀ k : ℕ, ((k / 2 + 1 : ℕ) : ℝ) / (k + 1 : ℝ) ^ m =
      (((k + 1) / 2 : ℕ) : ℝ) / (k + 1 : ℝ) ^ m +
        (if Even k then 1 / (k + 1 : ℝ) ^ m else 0) := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · simp only [even_two.mul_right r, ↓reduceIte, show (2 * r) / 2 + 1 = r + 1 by omega,
        show (2 * r + 1) / 2 = r by omega]; push_cast; ring
    · simp only [Nat.not_even_iff_odd.mpr ⟨r, rfl⟩, ↓reduceIte,
        show (2 * r + 1) / 2 + 1 = r + 1 by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
        add_zero]
  have heven_sum :
      HasSum (fun k : ℕ ↦ if Even k then 1 / (k + 1 : ℝ) ^ m else 0)
        ((1 - (2 : ℝ) ^ (-(m : ℤ))) * (riemannZeta (m : ℂ)).re) := by
    have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) :=
      fun r₁ r₂ (h : 2 * r₁ = 2 * r₂) ↦ by omega
    refine (hinj.hasSum_iff (f := fun k : ℕ ↦ if Even k then 1 / (k + 1 : ℝ) ^ m else 0)
      fun k hk ↦ ?_).mp ?_
    · rcases Nat.even_or_odd k with ⟨r, rfl⟩ | hodd
      · exact False.elim (hk ⟨r, by ring⟩)
      · simp [Nat.not_even_iff_odd.mpr hodd]
    · rw [zpow_neg, zpow_natCast, ← one_div]
      refine (Harmonic.hasSum_one_div_two_mul_add_one_pow (by omega : 2 ≤ m)).congr_fun
        fun r ↦ ?_
      simp only [Function.comp_apply, even_two.mul_right r, ↓reduceIte]; push_cast; rfl
  rw [hswap]; simp_rw [hsplit_term]
  rw [Summable.tsum_add (summable_floor_div_pow hm) heven_sum.summable,
    tsum_floor_div_pow_eq_zeta hm, heven_sum.tsum_eq]
  ring

/-- Counterexample at `m = 3` showing that the diagonal series
`∑' n : ℕ+, ∑' j : ℕ, 1 / (n + 2 * j) ^ 3` differs from the minus-signed formula
`((Re ζ(2)) - (7 / 8) * (Re ζ(3))) / 2`. -/
theorem erratum_gap_remark_counterexample :
    ∑' n : ℕ+, ∑' j : ℕ, (1 : ℝ) / ((n : ℝ) + 2 * j) ^ 3 ≠
      1 / 2 * ((riemannZeta 2).re - (2 ^ 3 - 1 : ℝ) / 2 ^ 3 * (riemannZeta 3).re) := by
  rw [tsum_gap_diagonal_series (by decide : 3 ≤ 3)]
  have hpos : 0 < (riemannZeta ((3 : ℕ) : ℂ)).re := Harmonic.riemannZeta_nat_re_pos (by decide)
  norm_num at hpos ⊢; linarith

end Papers.arxiv_2609_25190

end
