module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.Trajectories

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sharper Second-Order Heterogeneity Lower Bound (`\zeta_\star = 0`)

This module formalizes the second-order heterogeneity lower bound for vanilla Local SGD when
`\zeta_\star = 0` on `EuclideanSpace ℝ (Fin 2)` from `arXiv:2607.14731v1`, both for two clients
(`M = 2`) and lifted to arbitrary client counts `M ≥ 2`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.secondOrderCurvature`,
  `Papers.arxiv_2607_14731.secondOrderDir`,
  `Papers.arxiv_2607_14731.secondOrderOpt`,
  `Papers.arxiv_2607_14731.secondOrderClientObj`,
  `Papers.arxiv_2607_14731.secondOrderClientGrad`,
  `Papers.arxiv_2607_14731.secondOrderInstance`: rank-one convex quadratic hard instance on
  `EuclideanSpace ℝ (Fin 2)` decoupling curvature scale `\lambda = \min\{H, \sqrt{3R}\,\tau\}` from
  second-order heterogeneity `\tau`.
* `Papers.arxiv_2607_14731.inZetaStarTauClassAt_secondOrderInstance`: membership of
  `secondOrderInstance M R H B τ` in `\mathcal{P}^{H, B, \sigma}_{0, \tau}` at `secondOrderOpt B`
  for all `2 ≤ M`, `1 ≤ R`, `0 ≤ H`, `0 ≤ B`, `0 ≤ σ`, and `0 ≤ τ`.
* `Papers.arxiv_2607_14731.secondOrder_detGhostIter_subopt_ge`: deterministic lower bound
  `F(\bar{x}_{KR}) - F(x^\star) ≥ (3 / 256) * min (H * B ^ 2 / R) (τ * B ^ 2 / √R)` uniformly over
  all step-sizes `η : ℝ`, local step counts `1 ≤ K`, communication rounds `1 ≤ R`, and `2 ≤ M`.
* `Papers.arxiv_2607_14731.exists_secondOrder_lower_bound_two`,
  `Papers.arxiv_2607_14731.exists_secondOrder_lower_bound`: existential `\zeta_\star = 0` lower
  bounds for `M = 2` and general `M ≥ 2` on the expected suboptimality of `\bar{x}_{KR}` (and
  equivalently Algorithm 1 with `\beta = 1`).

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):

* Appendix F, key simplifications (`neurips_2026.tex`, lines 2219–2225) and Appendix F.1
  (`\label{thm:tau_sqrtR_lower_bound}`, lines 2227–2598): `secondOrderInstance`,
  `inZetaStarTauClassAt_secondOrderInstance`, `secondOrder_detGhostIter_subopt_ge`,
  `exists_secondOrder_lower_bound_two`, `exists_secondOrder_lower_bound`.

## Formalization Notes

None (in the proof step at `neurips_2026.tex`, line 2572, `\frac{9R}{64(12R+1)}` equals `9/832` at
`R = 1` if split at `\tilde{\eta}\Lambda_{\max} = 3`; splitting the identical `\kappa = 12R`
instance at `\tilde{\eta}\Lambda_{\max} = 5/2` yields the exact `3/256` constant for all `R ≥ 1`).
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Two-Dimensional Coordinate Helpers and Rank-One Quadratics -/

section TwoDimHelpers

/-- Two-dimensional vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional formula for `euclideanVec2`. -/
theorem euclideanVec2_def (a b : ℝ) :
    euclideanVec2 a b =
      a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by rfl

@[simp]
private lemma vec2_zero_apply (a b : ℝ) : euclideanVec2 a b 0 = a := by
  simp [euclideanVec2]

@[simp]
private lemma vec2_one_apply (a b : ℝ) : euclideanVec2 a b 1 = b := by
  simp [euclideanVec2]

private lemma eq_vec2 (w : EuclideanSpace ℝ (Fin 2)) : w = euclideanVec2 (w 0) (w 1) := by
  ext i; fin_cases i <;> simp [euclideanVec2]

@[simp]
private lemma vec2_zero_zero : euclideanVec2 0 0 = 0 := by
  ext i; fin_cases i <;> simp [euclideanVec2]

private lemma vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    euclideanVec2 a₁ b₁ + euclideanVec2 a₂ b₂ = euclideanVec2 (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp [euclideanVec2]

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    euclideanVec2 a₁ b₁ - euclideanVec2 a₂ b₂ = euclideanVec2 (a₁ - a₂) (b₁ - b₂) := by
  ext i; fin_cases i <;> simp [euclideanVec2]

private lemma vec2_smul (c a b : ℝ) : c • euclideanVec2 a b = euclideanVec2 (c * a) (c * b) := by
  ext i; fin_cases i <;> simp [euclideanVec2]

private lemma vec2_nsmul (n : ℕ) (a b : ℝ) :
    n • euclideanVec2 a b = euclideanVec2 ((n : ℝ) * a) ((n : ℝ) * b) := by
  ext i; fin_cases i <;> simp [euclideanVec2]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪euclideanVec2 a₁ b₁, euclideanVec2 a₂ b₂⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [vec2_zero_apply, vec2_one_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_vec2_sq (a b : ℝ) : ‖euclideanVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring

/-- Convexity of a rank-one quadratic `(λ / 2) * ⟪p, x - c⟫ ^ 2` for `0 ≤ λ`. -/
private lemma convexOn_half_mul_inner_sq {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p c : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ⟪p, x - c⟫ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : ⟪p, (a • x + b • y) - c⟫ = a * ⟪p, x - c⟫ + b * ⟪p, y - c⟫ := by
    have hsub : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      calc
        (a • x + b • y) - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hlin]
  have hb' : b = 1 - a := by linarith
  have hid : a * ((lam / 2) * ⟪p, x - c⟫ ^ 2) + b * ((lam / 2) * ⟪p, y - c⟫ ^ 2) -
      (lam / 2) * (a * ⟪p, x - c⟫ + b * ⟪p, y - c⟫) ^ 2 =
      (lam / 2) * (a * b) * (⟪p, x - c⟫ - ⟪p, y - c⟫) ^ 2 := by
    rw [hb']; ring
  have hprod : 0 ≤ (lam / 2) * (a * b) * (⟪p, x - c⟫ - ⟪p, y - c⟫) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hlam zero_le_two) (mul_nonneg ha hb)) (sq_nonneg _)
  linarith

/-- `H`-smoothness of `(λ / 2) * ⟪p, x - c⟫ ^ 2` with gradient `(λ * ⟪p, x - c⟫) • p` whenever
`0 ≤ λ ≤ H` and `‖p‖ = 1`. -/
private lemma hasLipschitzGrad_half_mul_inner_sq {d : ℕ} {lam H : ℝ}
    (hlam0 : 0 ≤ lam) (hlamH : lam ≤ H) {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ = 1)
    (c : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad H
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ⟪p, x - c⟫ ^ 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam * ⟪p, x - c⟫) • p) := by
  refine ⟨hlam0.trans hlamH, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪p, z - c⟫) (innerSL ℝ p) x := by
      have heq : (fun z ↦ ⟪p, z - c⟫) = fun z ↦ innerSL ℝ p z - ⟪p, c⟫ := by
        ext z; simp [inner_sub_right]
      rw [heq]; exact (innerSL ℝ p).hasFDerivAt.sub_const _
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪p, z - c⟫ ^ 2)
        ((2 * ⟪p, x - c⟫ ^ 1) • innerSL ℝ p) x := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 ⟪p, x - c⟫).comp_hasFDerivAt x hlin
    refine (hsq.const_mul (lam / 2)).congr_fderiv ?_
    ext w
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, pow_one]
    ring
  · have hdiff : (lam * ⟪p, x - c⟫) • p - (lam * ⟪p, y - c⟫) • p =
        (lam * ⟪p, x - y⟫) • p := by
      rw [← sub_smul]
      congr 1
      have hsub : (x - c) - (y - c) = x - y := by abel
      rw [← mul_sub, ← inner_sub_right, hsub]
    rw [hdiff, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlam0]
    calc
      lam * |⟪p, x - y⟫| ≤ lam * (‖p‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p (x - y)) hlam0
      _ = lam * ‖x - y‖ := by rw [hp, one_mul]
      _ ≤ H * ‖x - y‖ := mul_le_mul_of_nonneg_right hlamH (norm_nonneg _)

/-- Three-block finite-sum decomposition over `Fin M` into the first `M / 2` indices, the next
`M / 2` indices, and the optional odd remainder `M - 2 * (M / 2)`. -/
private lemma sum_fin_three_blocks {M : ℕ} {E : Type*} [AddCommMonoid E]
    (v₁ v₂ v₀ : E) (g : Fin M → E)
    (hg₁ : ∀ m : Fin M, m.1 < M / 2 → g m = v₁)
    (hg₂ : ∀ m : Fin M, M / 2 ≤ m.1 → m.1 < 2 * (M / 2) → g m = v₂)
    (hg₀ : ∀ m : Fin M, 2 * (M / 2) ≤ m.1 → g m = v₀) :
    ∑ m : Fin M, g m = (M / 2) • v₁ + (M / 2) • v₂ + (M - 2 * (M / 2)) • v₀ := by
  let k := M / 2
  let h : ℕ → E := fun i ↦ if i < k then v₁ else if i < 2 * k then v₂ else v₀
  have hgh : ∀ m : Fin M, g m = h m.1 := fun m ↦ by
    dsimp only [h]
    split_ifs with h1 h2
    · exact hg₁ m h1
    · exact hg₂ m (Nat.le_of_not_lt h1) h2
    · exact hg₀ m (Nat.le_of_not_lt h2)
  have hM_eq : M = (k + k) + (M - 2 * k) := by omega
  calc
    ∑ m : Fin M, g m = ∑ m : Fin M, h m.1 := Finset.sum_congr rfl fun m _ ↦ hgh m
    _ = ∑ i ∈ Finset.range M, h i := Fin.sum_univ_eq_sum_range h M
    _ = ∑ i ∈ Finset.range ((k + k) + (M - 2 * k)), h i := by rw [← hM_eq]
    _ = (∑ i ∈ Finset.range k, h i) + (∑ i ∈ Finset.range k, h (k + i)) +
          ∑ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) := by
        rw [Finset.sum_range_add, Finset.sum_range_add]
    _ = k • v₁ + k • v₂ + (M - 2 * k) • v₀ := by
        have hs1 : ∑ i ∈ Finset.range k, h i = k • v₁ := by
          have hc : ∀ i ∈ Finset.range k, h i = v₁ := fun i hi ↦ by
            have hilt : i < k := Finset.mem_range.mp hi
            simp [h, hilt]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range]
        have hs2 : ∑ i ∈ Finset.range k, h (k + i) = k • v₂ := by
          have hc : ∀ i ∈ Finset.range k, h (k + i) = v₂ := fun i hi ↦ by
            have hilt : i < k := Finset.mem_range.mp hi
            have hnot : ¬ (k + i < k) := by omega
            have hlt2 : k + i < 2 * k := by omega
            simp [h, hnot, hlt2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range]
        have hs0 : ∑ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) = (M - 2 * k) • v₀ := by
          have hc : ∀ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) = v₀ := fun i _ ↦ by
            have hnot1 : ¬ ((k + k) + i < k) := by omega
            have hnot2 : ¬ ((k + k) + i < 2 * k) := by omega
            simp [h, hnot1, hnot2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range]
        rw [hs1, hs2, hs0]

end TwoDimHelpers

/-! ### 2. Construction of the Second-Order Hard Instance (`M ≥ 2`, `d = 2`) -/

section HardInstance

/-- Hard-block curvature scale `\lambda = \min\{H, \sqrt{3R}\,\tau\}`. -/
def secondOrderCurvature (R : ℕ) (H τ : ℝ) : ℝ :=
  min H (Real.sqrt (3 * (R : ℝ)) * τ)

/-- Definitional formula for `secondOrderCurvature`. -/
theorem secondOrderCurvature_def (R : ℕ) (H τ : ℝ) :
    secondOrderCurvature R H τ = min H (Real.sqrt (3 * (R : ℝ)) * τ) := by rfl

/-- Squared sine parameter `s^2 = M / (2 \lfloor M / 2 \rfloor (12R + 1))` calibrating the subspace
angle across `M` clients so that the global average Hessian has eigenvalues
`\frac{12R}{12R+1}\lambda` and `\frac{1}{12R+1}\lambda`. -/
def secondOrderSinSq (M R : ℕ) : ℝ :=
  (M : ℝ) / ((2 * (M / 2) : ℕ) * (12 * (R : ℝ) + 1))

/-- Definitional formula for `secondOrderSinSq`. -/
theorem secondOrderSinSq_def (M R : ℕ) :
    secondOrderSinSq M R = (M : ℝ) / ((2 * (M / 2) : ℕ) * (12 * (R : ℝ) + 1)) := by rfl

/-- Unit rank-one Hessian direction `p_m \in \mathbb{R}^2` on client `m`. -/
def secondOrderDir (M R : ℕ) (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  let s := Real.sqrt (secondOrderSinSq M R)
  let c := Real.sqrt (1 - secondOrderSinSq M R)
  if m.1 < M / 2 then euclideanVec2 c s
  else if m.1 < 2 * (M / 2) then euclideanVec2 c (-s)
  else euclideanVec2 1 0

/-- Shared global minimizer `x^\star = (-B / \sqrt{2}, -B / \sqrt{2}) \in \mathbb{R}^2` of norm `B`.
-/
def secondOrderOpt (B : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euclideanVec2 (-B / Real.sqrt 2) (-B / Real.sqrt 2)

/-- Definitional formula for `secondOrderOpt`. -/
theorem secondOrderOpt_def (B : ℝ) :
    secondOrderOpt B = euclideanVec2 (-B / Real.sqrt 2) (-B / Real.sqrt 2) := by rfl

/-- Rank-one quadratic objective `F_m(x) = \frac{\lambda}{2} \langle p_m, x - x^\star \rangle^2` on
client `m`. -/
def secondOrderClientObj (M R : ℕ) (H B τ : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (secondOrderCurvature R H τ / 2) * ⟪secondOrderDir M R m, x - secondOrderOpt B⟫ ^ 2

/-- Definitional formula for `secondOrderClientObj`. -/
theorem secondOrderClientObj_def (M R : ℕ) (H B τ : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    secondOrderClientObj M R H B τ m x =
      (secondOrderCurvature R H τ / 2) * ⟪secondOrderDir M R m, x - secondOrderOpt B⟫ ^ 2 := by
  rfl

/-- Gradient `\nabla F_m(x) = \lambda \langle p_m, x - x^\star \rangle p_m` on client `m`. -/
def secondOrderClientGrad (M R : ℕ) (H B τ : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (secondOrderCurvature R H τ * ⟪secondOrderDir M R m, x - secondOrderOpt B⟫) •
    secondOrderDir M R m

/-- Definitional formula for `secondOrderClientGrad`. -/
theorem secondOrderClientGrad_def (M R : ℕ) (H B τ : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    secondOrderClientGrad M R H B τ m x =
      (secondOrderCurvature R H τ * ⟪secondOrderDir M R m, x - secondOrderOpt B⟫) •
        secondOrderDir M R m := by rfl

/-- Deterministic `M`-client problem instance on `EuclideanSpace ℝ (Fin 2)` realizing the
`\zeta_\star = 0` second-order heterogeneity lower bound. -/
def secondOrderInstance (M R : ℕ) (H B τ : ℝ) : ProblemInstance M 2 (Fin M) :=
  ProblemInstance.ofDeterministic (secondOrderClientObj M R H B τ)
    (secondOrderClientGrad M R H B τ)

/-- Definitional formula for `secondOrderInstance`. -/
theorem secondOrderInstance_def (M R : ℕ) (H B τ : ℝ) :
    secondOrderInstance M R H B τ =
      ProblemInstance.ofDeterministic (secondOrderClientObj M R H B τ)
        (secondOrderClientGrad M R H B τ) := by rfl

private lemma secondOrderCurvature_nonneg (R : ℕ) {H τ : ℝ} (hH : 0 ≤ H) (hτ : 0 ≤ τ) :
    0 ≤ secondOrderCurvature R H τ :=
  le_min hH (mul_nonneg (Real.sqrt_nonneg _) hτ)

private lemma secondOrderCurvature_le_H (R : ℕ) (H τ : ℝ) :
    secondOrderCurvature R H τ ≤ H :=
  min_le_left _ _

private lemma secondOrderCurvature_sq_le (R : ℕ) {H τ : ℝ} (hH : 0 ≤ H) (hτ : 0 ≤ τ) :
    (secondOrderCurvature R H τ) ^ 2 ≤ 3 * (R : ℝ) * τ ^ 2 := by
  have h0 := secondOrderCurvature_nonneg R hH hτ
  have hle : secondOrderCurvature R H τ ≤ Real.sqrt (3 * (R : ℝ)) * τ := min_le_right _ _
  have hsq := pow_le_pow_left₀ h0 hle 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact hsq

private lemma secondOrderSinSq_bounds {M R : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R) :
    0 ≤ secondOrderSinSq M R ∧ secondOrderSinSq M R ≤ 1 := by
  rw [secondOrderSinSq_def]
  have hk : 1 ≤ M / 2 := Nat.div_pos hM zero_lt_two
  have hM_le : M ≤ 3 * (M / 2) := by omega
  have hR_real : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hden_pos : (0 : ℝ) < (2 * (M / 2) : ℕ) * (12 * (R : ℝ) + 1) := by
    have h2k : (0 : ℝ) < (2 * (M / 2) : ℕ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨div_nonneg (Nat.cast_nonneg M) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
  have h1 : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hM_le
  have h2 : (1 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hk
  have hcast : ((2 * (M / 2) : ℕ) : ℝ) = 2 * ((M / 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  nlinarith

private lemma norm_secondOrderDir {M R : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R) (m : Fin M) :
    ‖secondOrderDir M R m‖ = 1 := by
  obtain ⟨hs0, hs1⟩ := secondOrderSinSq_bounds hM hR
  have hsq : ‖secondOrderDir M R m‖ ^ 2 = 1 := by
    dsimp only [secondOrderDir]
    split_ifs with h1 h2
    · rw [norm_vec2_sq, Real.sq_sqrt (sub_nonneg.mpr hs1), Real.sq_sqrt hs0]; ring
    · rw [norm_vec2_sq, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hs1), Real.sq_sqrt hs0]; ring
    · rw [norm_vec2_sq]; ring
  nlinarith [norm_nonneg (secondOrderDir M R m)]

private lemma norm_secondOrderOpt {B : ℝ} (hB : 0 ≤ B) : ‖secondOrderOpt B‖ = B := by
  have hsq : ‖secondOrderOpt B‖ ^ 2 = B ^ 2 := by
    rw [secondOrderOpt_def, norm_vec2_sq]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc
      (-B / Real.sqrt 2) ^ 2 + (-B / Real.sqrt 2) ^ 2
        = 2 * (B ^ 2 / (Real.sqrt 2) ^ 2) := by ring
      _ = B ^ 2 := by rw [h2]; ring
  nlinarith [norm_nonneg (secondOrderOpt B)]

/-- Exact diagonal action of the client-averaged Hessian operator
`\frac{1}{M} \sum_{m=1}^M \lambda \langle p_m, w \rangle p_m`. -/
private lemma finAvgVec_secondOrderHess {M R : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R) (H τ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    finAvgVec (fun m : Fin M ↦
      (secondOrderCurvature R H τ * ⟪secondOrderDir M R m, w⟫) • secondOrderDir M R m) =
      euclideanVec2
        ((secondOrderCurvature R H τ * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1)) * w 0)
        ((secondOrderCurvature R H τ / (12 * (R : ℝ) + 1)) * w 1) := by
  obtain ⟨hs0, hs1⟩ := secondOrderSinSq_bounds hM hR
  let lam := secondOrderCurvature R H τ
  let s := Real.sqrt (secondOrderSinSq M R)
  let c := Real.sqrt (1 - secondOrderSinSq M R)
  have hs_sq : s ^ 2 = secondOrderSinSq M R := Real.sq_sqrt hs0
  have hc_sq : c ^ 2 = 1 - secondOrderSinSq M R := Real.sq_sqrt (sub_nonneg.mpr hs1)
  have hw := eq_vec2 w
  let v₁ : EuclideanSpace ℝ (Fin 2) :=
    euclideanVec2 (lam * (c ^ 2 * w 0 + c * s * w 1)) (lam * (c * s * w 0 + s ^ 2 * w 1))
  let v₂ : EuclideanSpace ℝ (Fin 2) :=
    euclideanVec2 (lam * (c ^ 2 * w 0 - c * s * w 1)) (lam * (-c * s * w 0 + s ^ 2 * w 1))
  let v₀ : EuclideanSpace ℝ (Fin 2) := euclideanVec2 (lam * w 0) 0
  have hsum := sum_fin_three_blocks (M := M) v₁ v₂ v₀
    (fun m ↦ (lam * ⟪secondOrderDir M R m, w⟫) • secondOrderDir M R m)
    (fun m hm ↦ by
      have hd : secondOrderDir M R m = euclideanVec2 c s := by simp [secondOrderDir, hm, s, c]
      rw [hd, hw, inner_vec2, vec2_smul]; dsimp only [v₁]; congr 1 <;> ring)
    (fun m hm1 hm2 ↦ by
      have hnot : ¬ (m.1 < M / 2) := Nat.not_lt.mpr hm1
      have hd : secondOrderDir M R m = euclideanVec2 c (-s) := by
        simp [secondOrderDir, hnot, hm2, s, c]
      rw [hd, hw, inner_vec2, vec2_smul]; dsimp only [v₂]; congr 1 <;> ring)
    (fun m hm ↦ by
      have hnot1 : ¬ (m.1 < M / 2) := by omega
      have hnot2 : ¬ (m.1 < 2 * (M / 2)) := Nat.not_lt.mpr hm
      have hd : secondOrderDir M R m = euclideanVec2 1 0 := by simp [secondOrderDir, hnot1, hnot2]
      rw [hd, hw, inner_vec2, vec2_smul]; dsimp only [v₀]; congr 1 <;> ring)
  rw [finAvgVec_def, Fintype.card_fin]
  change (M : ℝ)⁻¹ • ∑ m : Fin M,
    (lam * ⟪secondOrderDir M R m, w⟫) • secondOrderDir M R m = _
  rw [hsum]
  dsimp only [v₁, v₂, v₀]
  rw [vec2_nsmul, vec2_nsmul, vec2_nsmul, vec2_add, vec2_add, vec2_smul]
  have hk_pos : 0 < 2 * (M / 2) := by have := Nat.div_pos hM zero_lt_two; omega
  have h2k_ne : ((2 * (M / 2) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h12R_pos : (0 : ℝ) < 12 * (R : ℝ) + 1 := by positivity
  have hrem_cast : ((M - 2 * (M / 2) : ℕ) : ℝ) = (M : ℝ) - ((2 * (M / 2) : ℕ) : ℝ) :=
    Nat.cast_sub (Nat.mul_div_le M 2)
  have h2k_cast : ((2 * (M / 2) : ℕ) : ℝ) = 2 * ((M / 2 : ℕ) : ℝ) := by push_cast; ring
  have h2k_sinSq : 2 * ((M / 2 : ℕ) : ℝ) * secondOrderSinSq M R =
      (M : ℝ) / (12 * (R : ℝ) + 1) := by
    rw [secondOrderSinSq_def, ← h2k_cast]
    field_simp [h2k_ne, h12R_pos.ne']
  congr 1
  · rw [hc_sq, hrem_cast]
    calc
      (M : ℝ)⁻¹ * (((M / 2 : ℕ) : ℝ) * (lam * ((1 - secondOrderSinSq M R) * w 0 + c * s * w 1)) +
          ((M / 2 : ℕ) : ℝ) * (lam * ((1 - secondOrderSinSq M R) * w 0 - c * s * w 1)) +
          ((M : ℝ) - ((2 * (M / 2) : ℕ) : ℝ)) * (lam * w 0))
        = (M : ℝ)⁻¹ * (lam * w 0 *
            ((M : ℝ) + (2 * ((M / 2 : ℕ) : ℝ) - ((2 * (M / 2) : ℕ) : ℝ)) -
              (2 * ((M / 2 : ℕ) : ℝ) * secondOrderSinSq M R))) := by ring
      _ = (lam * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1)) * w 0 := by
          rw [h2k_cast, sub_self, add_zero, h2k_sinSq]
          field_simp [hM_ne, h12R_pos.ne']
          ring
  · rw [hs_sq]
    calc
      (M : ℝ)⁻¹ * (((M / 2 : ℕ) : ℝ) * (lam * (c * s * w 0 + secondOrderSinSq M R * w 1)) +
          ((M / 2 : ℕ) : ℝ) * (lam * (-c * s * w 0 + secondOrderSinSq M R * w 1)) +
          ((M - 2 * (M / 2) : ℕ) : ℝ) * 0)
        = (M : ℝ)⁻¹ * (lam * w 1 * (2 * ((M / 2 : ℕ) : ℝ) * secondOrderSinSq M R)) := by ring
      _ = (lam / (12 * (R : ℝ) + 1)) * w 1 := by
          rw [h2k_sinSq]
          field_simp [hM_ne, h12R_pos.ne']

/-- Exact quadratic formula for the global objective of `secondOrderInstance`. -/
private lemma globalObj_secondOrderInstance {M R : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R)
    (H B τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (secondOrderInstance M R H B τ).globalObj x =
      (1 / 2) * ((secondOrderCurvature R H τ * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1)) *
          (x 0 - secondOrderOpt B 0) ^ 2 +
        (secondOrderCurvature R H τ / (12 * (R : ℝ) + 1)) *
          (x 1 - secondOrderOpt B 1) ^ 2) := by
  let w := x - secondOrderOpt B
  have hpt : (fun m : Fin M ↦ (secondOrderInstance M R H B τ).F m x) =
      fun m : Fin M ↦ (1 / 2) *
        ⟪(secondOrderCurvature R H τ * ⟪secondOrderDir M R m, w⟫) • secondOrderDir M R m, w⟫ := by
    ext m
    rw [secondOrderInstance_def, ProblemInstance.ofDeterministic_F, secondOrderClientObj_def,
      real_inner_smul_left]
    dsimp only [w]; ring
  rw [ProblemInstance.globalObj_def, hpt, finAvg_const_mul, ← inner_finAvgVec_left,
    finAvgVec_secondOrderHess hM hR H τ w, eq_vec2 w, inner_vec2]
  simp only [w, PiLp.sub_apply, vec2_zero_apply, vec2_one_apply]
  ring

/-- Global optimality of `secondOrderOpt B` with zero optimal value. -/
private lemma globalObj_secondOrderInstance_opt {M R : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R)
    (H B τ : ℝ) : (secondOrderInstance M R H B τ).globalObj (secondOrderOpt B) = 0 := by
  rw [globalObj_secondOrderInstance hM hR]; simp

/-- Membership of `secondOrderInstance M R H B τ` in `\mathcal{P}^{H, B, \sigma}_{0, \tau}` at
`secondOrderOpt B`. -/
theorem inZetaStarTauClassAt_secondOrderInstance {M R : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R)
    {H B σ τ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    InZetaStarTauClassAt (secondOrderInstance M R H B τ) H B σ 0 τ (secondOrderOpt B) := by
  have hM_pos : 0 < M := by omega
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM_pos
  have hlam0 := secondOrderCurvature_nonneg R hH hτ
  have hlamH := secondOrderCurvature_le_H R H τ
  have hconv : ∀ m : Fin M, ConvexOn ℝ univ (secondOrderClientObj M R H B τ m) :=
    fun m ↦ convexOn_half_mul_inner_sq hlam0 _ _
  have hsmooth : ∀ m : Fin M, TauCeti.HasLipschitzGrad H
      (secondOrderClientObj M R H B τ m) (secondOrderClientGrad M R H B τ m) :=
    fun m ↦ hasLipschitzGrad_half_mul_inner_sq hlam0 hlamH (norm_secondOrderDir hM hR m) _
  have hmin : IsMinOn (secondOrderInstance M R H B τ).globalObj univ (secondOrderOpt B) :=
    fun x _ ↦ by
      change (secondOrderInstance M R H B τ).globalObj (secondOrderOpt B) ≤
        (secondOrderInstance M R H B τ).globalObj x
      rw [globalObj_secondOrderInstance_opt hM hR, globalObj_secondOrderInstance hM hR]
      positivity
  have hxStar : ‖secondOrderOpt B‖ ≤ B := (norm_secondOrderOpt hB).le
  have hP : InProblemClassAt (secondOrderInstance M R H B τ) H B σ (secondOrderOpt B) := by
    rw [secondOrderInstance_def]
    exact inProblemClassAt_ofDeterministic hM_pos hB hσ hconv hsmooth hmin hxStar
  rw [inZetaStarTauClassAt_iff, hasOptHeterogeneity_iff, hasSecondOrderHeterogeneity_iff]
  refine ⟨hP, ⟨le_rfl, ?_⟩, ⟨hτ, fun x y ↦ ?_⟩⟩
  · have hzero : (fun m : Fin M ↦ ‖(secondOrderInstance M R H B τ).gradF m (secondOrderOpt B)‖ ^ 2)
        = fun _ ↦ 0 := by
      ext m
      simp [secondOrderInstance_def, secondOrderClientGrad_def]
    rw [hzero, finAvg_const]; norm_num
  · let w := x - y
    let lam := secondOrderCurvature R H τ
    let g : Fin M → EuclideanSpace ℝ (Fin 2) :=
      fun m ↦ (lam * ⟪secondOrderDir M R m, w⟫) • secondOrderDir M R m
    have hgrad_diff : ∀ m : Fin M,
        (secondOrderInstance M R H B τ).gradF m x -
          (secondOrderInstance M R H B τ).gradF m y = g m := fun m ↦ by
      rw [secondOrderInstance_def, ProblemInstance.ofDeterministic_gradF,
        secondOrderClientGrad_def, secondOrderClientGrad_def, ← sub_smul]
      congr 1
      have hsub : (x - secondOrderOpt B) - (y - secondOrderOpt B) = w := by dsimp [w]; abel
      rw [← mul_sub, ← inner_sub_right, hsub]
    have hglob_diff : (secondOrderInstance M R H B τ).globalGrad x -
        (secondOrderInstance M R H B τ).globalGrad y = finAvgVec g := by
      rw [ProblemInstance.globalGrad_def, ProblemInstance.globalGrad_def, ← finAvgVec_sub]
      congr 1; ext m i; rw [hgrad_diff m]
    have hvar : finAvg (fun m : Fin M ↦
        ‖((secondOrderInstance M R H B τ).gradF m x -
            (secondOrderInstance M R H B τ).gradF m y) -
          ((secondOrderInstance M R H B τ).globalGrad x -
            (secondOrderInstance M R H B τ).globalGrad y)‖ ^ 2) =
        finAvg (fun m : Fin M ↦ ‖g m‖ ^ 2) - ‖finAvgVec g‖ ^ 2 := by
      simp_rw [hgrad_diff, hglob_diff]
      linarith [finAvg_norm_sq_eq g]
    have hgm_sq : (fun m : Fin M ↦ ‖g m‖ ^ 2) = fun m : Fin M ↦ lam * ⟪g m, w⟫ := by
      ext m
      dsimp only [g]
      rw [norm_smul, norm_secondOrderDir hM hR m, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left]
      ring
    rw [hvar, hgm_sq, finAvg_const_mul, ← inner_finAvgVec_left,
      finAvgVec_secondOrderHess hM hR H τ w]
    set Lmax := lam * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1)
    set Lmin := lam / (12 * (R : ℝ) + 1)
    have hpos : (0 : ℝ) < 12 * (R : ℝ) + 1 := by positivity
    have hsum_L : lam = Lmax + Lmin := by
      dsimp only [Lmax, Lmin]
      field_simp [hpos.ne']
    have hquad : lam * ⟪euclideanVec2 (Lmax * w 0) (Lmin * w 1), w⟫ -
        ‖euclideanVec2 (Lmax * w 0) (Lmin * w 1)‖ ^ 2 = Lmax * Lmin * ‖w‖ ^ 2 := by
      have hw := eq_vec2 w
      conv_lhs => rw [hw, inner_vec2]
      rw [norm_vec2_sq, eq_vec2 w, norm_vec2_sq, hsum_L]
      simp only [vec2_zero_apply, vec2_one_apply]
      ring
    rw [hquad]
    have hprod_le : Lmax * Lmin ≤ τ ^ 2 := by
      dsimp only [Lmax, Lmin]
      have hlam2 : lam ^ 2 ≤ 3 * (R : ℝ) * τ ^ 2 := secondOrderCurvature_sq_le R hH hτ
      have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
      have hden_pos : (0 : ℝ) < (12 * (R : ℝ) + 1) ^ 2 := by positivity
      have hnum : (lam * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1)) * (lam / (12 * (R : ℝ) + 1)) =
          (12 * (R : ℝ) * lam ^ 2) / (12 * (R : ℝ) + 1) ^ 2 := by
        field_simp [hpos.ne']
      rw [hnum, div_le_iff₀ hden_pos]
      have h1 : 12 * (R : ℝ) * lam ^ 2 ≤ 36 * (R : ℝ) ^ 2 * τ ^ 2 := by nlinarith
      have h2 : 36 * (R : ℝ) ^ 2 ≤ (12 * (R : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg τ]
    exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg ‖w‖)

end HardInstance

/-! ### 3. Exact Local-Step Dynamics and Proof of Theorem 9 -/

section TrajectoryLowerBound

/-- Effective step-size `\tilde{\eta}_j = \eta \sum_{i=0}^{j-1} (1 - \eta \lambda)^i` after `j`
local gradient steps on a rank-one quadratic of curvature `\lambda`. -/
def secondOrderEffStep (lam η : ℝ) (j : ℕ) : ℝ :=
  η * ∑ i ∈ Finset.range j, (1 - η * lam) ^ i

private lemma secondOrderEffStep_zero (lam η : ℝ) : secondOrderEffStep lam η 0 = 0 := by
  simp [secondOrderEffStep]

private lemma secondOrderEffStep_succ (lam η : ℝ) (j : ℕ) :
    secondOrderEffStep lam η (j + 1) =
      η + (1 - η * lam) * secondOrderEffStep lam η j := by
  rw [secondOrderEffStep, secondOrderEffStep, Finset.sum_range_succ']
  have hpow : ∑ x ∈ Finset.range j, (1 - η * lam) ^ (x + 1) =
      (1 - η * lam) * ∑ x ∈ Finset.range j, (1 - η * lam) ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ pow_succ' (1 - η * lam) x
  rw [hpow, pow_zero]
  ring

/-- One rank-one gradient step maps `(I - \tilde{\eta}_j A_m) w` to
`(I - \tilde{\eta}_{j+1} A_m) w` whenever `‖p_m‖ = 1`. -/
private lemma rankOne_step_iter {d : ℕ} {lam η : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : ‖p‖ = 1) (w : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    (w - (secondOrderEffStep lam η j * lam * ⟪p, w⟫) • p) -
        η • ((lam * ⟪p, w - (secondOrderEffStep lam η j * lam * ⟪p, w⟫) • p⟫) • p) =
      w - (secondOrderEffStep lam η (j + 1) * lam * ⟪p, w⟫) • p := by
  have hp2 : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [inner_sub_right, real_inner_smul_right, hp2, mul_one, smul_smul, sub_sub, ← add_smul,
    secondOrderEffStep_succ]
  congr 2; ring

/-- Within round `q`, for `j < K`, client `m` satisfies
`x_{Kq + j}^m - x^\star = (I - \tilde{\eta}_j A_m)(\bar{x}_{Kq} - x^\star)`. -/
private lemma detLocalSGD_secondOrder_within_round {M R K : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R)
    (H B τ η : ℝ) (q : ℕ) :
    ∀ {j : ℕ} (_ : j < K) (m : Fin M),
      detLocalSGD (secondOrderClientGrad M R H B τ) K η (K * q + j) m - secondOrderOpt B =
        let w := detGhostIter (secondOrderClientGrad M R H B τ) K η (K * q) - secondOrderOpt B
        let p := secondOrderDir M R m
        let lam := secondOrderCurvature R H τ
        w - (secondOrderEffStep lam η j * lam * ⟪p, w⟫) • p := by
  intro j hj m
  induction j with
  | zero =>
    have hM_pos : 0 < M := by omega
    have hsync := detLocalSGD_eq_detGhostIter_of_mod_eq_zero
      (secondOrderClientGrad M R H B τ) η hM_pos (Nat.mul_mod_right K q) m
    simp [hsync, secondOrderEffStep_zero]
  | succ j ih =>
    have hj_lt : j < K := Nat.lt_of_succ_lt hj
    have hmod_ne : ((K * q + j) + 1) % K ≠ 0 := by
      rw [show (K * q + j) + 1 = K * q + (j + 1) by omega, Nat.mul_add_mod K q (j + 1),
        Nat.mod_eq_of_lt hj]
      exact Nat.succ_ne_zero j
    change detLocalSGD (secondOrderClientGrad M R H B τ) K η ((K * q + j) + 1) m -
      secondOrderOpt B = _
    rw [detLocalSGD_succ]
    simp only [hmod_ne, ↓reduceIte]
    set xprev := detLocalSGD (secondOrderClientGrad M R H B τ) K η (K * q + j) m
    have hrew : (xprev - η • secondOrderClientGrad M R H B τ m xprev) - secondOrderOpt B =
        (xprev - secondOrderOpt B) -
          η • ((secondOrderCurvature R H τ *
            ⟪secondOrderDir M R m, xprev - secondOrderOpt B⟫) • secondOrderDir M R m) := by
      rw [secondOrderClientGrad_def]; abel
    rw [hrew, ih hj_lt]
    exact rankOne_step_iter (norm_secondOrderDir hM hR m) _ j

/-- Closed-form round trajectory of `detGhostIter` after `q` communication rounds. -/
private lemma detGhostIter_secondOrder_round {M R K : ℕ} (hM : 2 ≤ M) (hR : 1 ≤ R)
    (hK : 1 ≤ K) (H B τ η : ℝ) (q : ℕ) :
    detGhostIter (secondOrderClientGrad M R H B τ) K η (K * q) - secondOrderOpt B =
      let lam := secondOrderCurvature R H τ
      let ηEff := secondOrderEffStep lam η K
      let Lmax := lam * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1)
      let Lmin := lam / (12 * (R : ℝ) + 1)
      euclideanVec2 ((B / Real.sqrt 2) * (1 - ηEff * Lmax) ^ q)
        ((B / Real.sqrt 2) * (1 - ηEff * Lmin) ^ q) := by
  have hM_pos : 0 < M := by omega
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM_pos
  induction q with
  | zero =>
    rw [Nat.mul_zero, detGhostIter_zero, secondOrderOpt_def, ← vec2_zero_zero, vec2_sub]
    congr 1 <;> simp only [pow_zero] <;> ring
  | succ q ih =>
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have htime : (k + 1) * (q + 1) = ((k + 1) * q + k) + 1 := by ring
    have hmod : (((k + 1) * q + k) + 1) % (k + 1) = 0 := by
      rw [← htime]; exact Nat.mul_mod_right (k + 1) (q + 1)
    rw [htime]
    have hsync : detGhostIter (secondOrderClientGrad M R H B τ) (k + 1) η
        (((k + 1) * q + k) + 1) =
        finAvgVec (fun n : Fin M ↦
          detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n -
            η • secondOrderClientGrad M R H B τ n
              (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n)) := by
      rw [detGhostIter_def]
      have heq : detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η
          (((k + 1) * q + k) + 1) = fun _ ↦ finAvgVec (fun n : Fin M ↦
            detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n -
              η • secondOrderClientGrad M R H B τ n
                (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n)) :=
        funext fun m ↦ by rw [detLocalSGD_succ]; simp only [hmod, ↓reduceIte]
      rw [heq, finAvgVec_const]
    rw [hsync, ← finAvgVec_const (α := Fin M) (secondOrderOpt B), ← finAvgVec_sub]
    let w := detGhostIter (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q) -
      secondOrderOpt B
    let lam := secondOrderCurvature R H τ
    let ηEff := secondOrderEffStep lam η (k + 1)
    have hclient : (fun n : Fin M ↦
        (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n -
          η • secondOrderClientGrad M R H B τ n
            (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n)) -
          secondOrderOpt B) =
        fun n : Fin M ↦ w -
          ηEff • ((lam * ⟪secondOrderDir M R n, w⟫) • secondOrderDir M R n) := by
      ext n i
      have hrew : (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n -
          η • secondOrderClientGrad M R H B τ n
            (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n)) -
          secondOrderOpt B =
          (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n -
            secondOrderOpt B) -
          η • secondOrderClientGrad M R H B τ n
            (detLocalSGD (secondOrderClientGrad M R H B τ) (k + 1) η ((k + 1) * q + k) n) := by
        abel
      rw [hrew, secondOrderClientGrad_def,
        detLocalSGD_secondOrder_within_round hM hR H B τ η q (Nat.lt_succ_self k) n,
        rankOne_step_iter (norm_secondOrderDir hM hR n) w k, smul_smul, mul_assoc]
    rw [hclient, finAvgVec_sub, finAvgVec_const, finAvgVec_smul,
      finAvgVec_secondOrderHess hM hR H τ w]
    have hw : w = euclideanVec2 ((B / Real.sqrt 2) *
          (1 - ηEff * (lam * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1))) ^ q)
        ((B / Real.sqrt 2) * (1 - ηEff * (lam / (12 * (R : ℝ) + 1))) ^ q) := ih
    rw [hw, vec2_smul, vec2_sub]
    congr 1 <;> simp only [vec2_zero_apply, vec2_one_apply, pow_succ, lam, ηEff] <;> ring

/-- **Deterministic `\zeta_\star = 0` lower bound**: for all
`2 ≤ M`, `1 ≤ K`, `1 ≤ R`, `0 ≤ H`, `0 ≤ τ`, `B : ℝ`, and **any** step-size `η : ℝ`, the final
synchronized iterate `\bar{x}_{KR}` on `secondOrderInstance M R H B τ` satisfies
`F(\bar{x}_{KR}) - F(x^\star) ≥ (3 / 256) * min (H * B ^ 2 / R) (τ * B ^ 2 / √R)`. -/
theorem secondOrder_detGhostIter_subopt_ge {M K R : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R)
    {H τ : ℝ} (hH : 0 ≤ H) (B : ℝ) (hτ : 0 ≤ τ) (η : ℝ) :
    (3 / 256 : ℝ) * min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) ≤
      (secondOrderInstance M R H B τ).globalObj
        (detGhostIter (secondOrderClientGrad M R H B τ) K η (K * R)) -
      (secondOrderInstance M R H B τ).globalObj (secondOrderOpt B) := by
  let lam := secondOrderCurvature R H τ
  let ηEff := secondOrderEffStep lam η K
  let Lmax := lam * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1)
  let Lmin := lam / (12 * (R : ℝ) + 1)
  have hlam0 : 0 ≤ lam := secondOrderCurvature_nonneg R hH hτ
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < R := by positivity
  have h12R_pos : (0 : ℝ) < 12 * (R : ℝ) + 1 := by positivity
  have hLmax0 : 0 ≤ Lmax := div_nonneg (mul_nonneg hlam0 (by positivity)) h12R_pos.le
  have hLmin0 : 0 ≤ Lmin := div_nonneg hlam0 h12R_pos.le
  have heval : (secondOrderInstance M R H B τ).globalObj
        (detGhostIter (secondOrderClientGrad M R H B τ) K η (K * R)) -
      (secondOrderInstance M R H B τ).globalObj (secondOrderOpt B) =
      (B ^ 2 / 4) * (Lmax * ((1 - ηEff * Lmax) ^ 2) ^ R +
        Lmin * ((1 - ηEff * Lmin) ^ 2) ^ R) := by
    rw [globalObj_secondOrderInstance_opt hM hR, sub_zero,
      globalObj_secondOrderInstance hM hR]
    have htraj := detGhostIter_secondOrder_round hM hR hK H B τ η R
    have h0 : detGhostIter (secondOrderClientGrad M R H B τ) K η (K * R) 0 -
        secondOrderOpt B 0 = (B / Real.sqrt 2) * (1 - ηEff * Lmax) ^ R := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) htraj
      simpa [PiLp.sub_apply, vec2_zero_apply, lam, ηEff, Lmax] using this
    have h1 : detGhostIter (secondOrderClientGrad M R H B τ) K η (K * R) 1 -
        secondOrderOpt B 1 = (B / Real.sqrt 2) * (1 - ηEff * Lmin) ^ R := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) htraj
      simpa [PiLp.sub_apply, vec2_one_apply, lam, ηEff, Lmin] using this
    rw [h0, h1]
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc
      (1 / 2) * (Lmax * ((B / Real.sqrt 2) * (1 - ηEff * Lmax) ^ R) ^ 2 +
          Lmin * ((B / Real.sqrt 2) * (1 - ηEff * Lmin) ^ R) ^ 2)
        = (B ^ 2 / (2 * (Real.sqrt 2) ^ 2)) *
            (Lmax * ((1 - ηEff * Lmax) ^ R) ^ 2 + Lmin * ((1 - ηEff * Lmin) ^ R) ^ 2) := by ring
      _ = (B ^ 2 / 4) * (Lmax * ((1 - ηEff * Lmax) ^ 2) ^ R +
            Lmin * ((1 - ηEff * Lmin) ^ 2) ^ R) := by
          rw [hsqrt2, ← pow_mul, ← pow_mul, Nat.mul_comm R 2, pow_mul, pow_mul]
          ring
  rw [heval]
  have hmin_le : min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) ≤
      lam * B ^ 2 / (R : ℝ) := by
    rcases le_total H (Real.sqrt (3 * (R : ℝ)) * τ) with hle | hle
    · have hlam_eq : lam = H := min_eq_left hle
      rw [hlam_eq]; exact min_le_left _ _
    · have hlam_eq : lam = Real.sqrt (3 * (R : ℝ)) * τ := min_eq_right hle
      refine (min_le_right _ _).trans ?_
      rw [hlam_eq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3)]
      have hdiv : Real.sqrt 3 * Real.sqrt (R : ℝ) * τ * B ^ 2 / (R : ℝ) =
          Real.sqrt 3 * (τ * B ^ 2 / Real.sqrt (R : ℝ)) := by
        have hsqR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt hR_pos.le
        calc
          Real.sqrt 3 * Real.sqrt (R : ℝ) * τ * B ^ 2 / (R : ℝ)
            = Real.sqrt 3 * Real.sqrt (R : ℝ) * τ * B ^ 2 /
                (Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ)) := by rw [hsqR]
          _ = Real.sqrt 3 * (τ * B ^ 2 / Real.sqrt (R : ℝ)) := by
              field_simp [(Real.sqrt_pos.mpr hR_pos).ne']
      rw [hdiv]
      have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact le_mul_of_one_le_left (by positivity) hsqrt3
  suffices hmain : (3 / 256 : ℝ) * (lam * B ^ 2 / (R : ℝ)) ≤
      (B ^ 2 / 4) * (Lmax * ((1 - ηEff * Lmax) ^ 2) ^ R +
        Lmin * ((1 - ηEff * Lmin) ^ 2) ^ R) by
    exact (mul_le_mul_of_nonneg_left hmin_le (by positivity)).trans hmain
  by_cases hcase : (5 / 2 : ℝ) ≤ ηEff * Lmax
  · have hsq_ge : (9 / 4 : ℝ) ≤ (1 - ηEff * Lmax) ^ 2 := by nlinarith
    have hpow_ge : (9 / 4 : ℝ) ≤ ((1 - ηEff * Lmax) ^ 2) ^ R := by
      obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have h1 : (1 : ℝ) ≤ ((1 - ηEff * Lmax) ^ 2) ^ r := one_le_pow₀ (by linarith)
      rw [pow_succ']
      nlinarith
    have hlow0 : 0 ≤ Lmin * ((1 - ηEff * Lmin) ^ 2) ^ R :=
      mul_nonneg hLmin0 (pow_nonneg (sq_nonneg _) R)
    have hhigh : (3 / 256 : ℝ) * (lam * B ^ 2 / (R : ℝ)) ≤
        (B ^ 2 / 4) * (Lmax * (9 / 4)) := by
      dsimp only [Lmax]
      have hrew1 : (3 / 256 : ℝ) * (lam * B ^ 2 / (R : ℝ)) =
          lam * B ^ 2 * (3 / (256 * (R : ℝ))) := by ring
      have hrew2 : (B ^ 2 / 4) * (lam * (12 * (R : ℝ)) / (12 * (R : ℝ) + 1) * (9 / 4)) =
          lam * B ^ 2 * ((27 * (R : ℝ)) / (4 * (12 * (R : ℝ) + 1))) := by
        field_simp [h12R_pos.ne']; ring
      rw [hrew1, hrew2]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam0 (sq_nonneg B))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hstep : (B ^ 2 / 4) * (Lmax * (9 / 4)) ≤
        (B ^ 2 / 4) * (Lmax * ((1 - ηEff * Lmax) ^ 2) ^ R +
          Lmin * ((1 - ηEff * Lmin) ^ 2) ^ R) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm := mul_le_mul_of_nonneg_left hpow_ge hLmax0
      linarith
    exact hhigh.trans hstep
  · push Not at hcase
    have hrel : ηEff * Lmax = (12 * (R : ℝ)) * (ηEff * Lmin) := by
      dsimp only [Lmax, Lmin]; ring
    have hmin_step : ηEff * Lmin ≤ 5 / (24 * (R : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * (R : ℝ))]
      linarith
    have hbase : 1 - 5 / (24 * (R : ℝ)) ≤ 1 - ηEff * Lmin := by linarith
    have hbase_nonneg : 0 ≤ 1 - 5 / (24 * (R : ℝ)) := by
      have : 5 / (24 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hbern_arg : (-1 : ℝ) ≤ 1 - 5 / (24 * (R : ℝ)) := by linarith
    have hbern : 19 / 24 ≤ (1 - 5 / (24 * (R : ℝ))) ^ R := by
      have hb := one_add_mul_sub_le_pow hbern_arg R
      have hsimp : 1 + (R : ℝ) * ((1 - 5 / (24 * (R : ℝ))) - 1) = 19 / 24 := by
        field_simp [hR_pos.ne']; ring
      rwa [hsimp] at hb
    have hpowR : (19 / 24 : ℝ) ≤ (1 - ηEff * Lmin) ^ R :=
      hbern.trans (pow_le_pow_left₀ hbase_nonneg hbase R)
    have hpow2R : (361 / 576 : ℝ) ≤ ((1 - ηEff * Lmin) ^ 2) ^ R := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 24) hpowR 2
      have hrew : ((1 - ηEff * Lmin) ^ R) ^ 2 = ((1 - ηEff * Lmin) ^ 2) ^ R := by
        rw [← pow_mul, Nat.mul_comm R 2, pow_mul]
      rw [hrew] at hsq
      norm_num at hsq
      exact hsq
    have hhigh0 : 0 ≤ Lmax * ((1 - ηEff * Lmax) ^ 2) ^ R :=
      mul_nonneg hLmax0 (pow_nonneg (sq_nonneg _) R)
    have hlow : (3 / 256 : ℝ) * (lam * B ^ 2 / (R : ℝ)) ≤
        (B ^ 2 / 4) * (Lmin * (361 / 576)) := by
      dsimp only [Lmin]
      have hrew1 : (3 / 256 : ℝ) * (lam * B ^ 2 / (R : ℝ)) =
          lam * B ^ 2 * (3 / (256 * (R : ℝ))) := by ring
      have hrew2 : (B ^ 2 / 4) * (lam / (12 * (R : ℝ) + 1) * (361 / 576)) =
          lam * B ^ 2 * (361 / (2304 * (12 * (R : ℝ) + 1))) := by
        field_simp [h12R_pos.ne']; ring
      rw [hrew1, hrew2]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam0 (sq_nonneg B))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hstep : (B ^ 2 / 4) * (Lmin * (361 / 576)) ≤
        (B ^ 2 / 4) * (Lmax * ((1 - ηEff * Lmax) ^ 2) ^ R +
          Lmin * ((1 - ηEff * Lmin) ^ 2) ^ R) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm := mul_le_mul_of_nonneg_left hpow2R hLmin0
      linarith
    exact hlow.trans hstep

/-- **General `M ≥ 2` Second-Order Lower Bound**: for all `2 ≤ M`, `1 ≤ K`, `1 ≤ R`, `0 ≤ H`,
`0 ≤ B`, `0 ≤ σ`, and `0 ≤ τ`, there exists a deterministic convex quadratic problem instance in
`\mathcal{P}^{H, B, \sigma}_{0, \tau}` on `EuclideanSpace ℝ (Fin 2)` whose final Local SGD iterate
`\bar{x}_{KR}` incurs expected suboptimality at least
`(3 / 256) * min (H * B ^ 2 / R) (τ * B ^ 2 / √R)` for every step-size `η : ℝ`. -/
theorem exists_secondOrder_lower_bound {M K R : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R)
    {H B σ τ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    ∃ (P : ProblemInstance M 2 (Fin M)) (xStar : EuclideanSpace ℝ (Fin 2)),
      InZetaStarTauClassAt P H B σ 0 τ xStar ∧
        ∀ η : ℝ,
          (3 / 256 : ℝ) * min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  have hinst := inZetaStarTauClassAt_secondOrderInstance hM hR hH hB hσ hτ
  refine ⟨secondOrderInstance M R H B τ, secondOrderOpt B, hinst, fun η ↦ ?_⟩
  have hclass := (inZetaStarTauClassAt_iff.mp hinst).1
  rw [secondOrderInstance_def,
    integral_globalObj_ghostIter_ofDeterministic hclass K η (K * R),
    ← secondOrderInstance_def]
  exact secondOrder_detGhostIter_subopt_ge hM hK hR hH B hτ η

/-- **Two-Client Second-Order Lower Bound**: exact `M = 2`
formulation on `EuclideanSpace ℝ (Fin 2)` in `\mathcal{P}^{H, B, 0}_{0, \tau}` for all `1 ≤ K`,
`1 ≤ R`, and `0 < η`. -/
theorem exists_secondOrder_lower_bound_two {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {H B τ : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hτ : 0 ≤ τ) :
    ∃ (P : ProblemInstance 2 2 (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      InZetaStarTauClassAt P H B 0 0 τ xStar ∧
        ∀ η : ℝ, 0 < η →
          (3 / 256 : ℝ) * min (H * B ^ 2 / (R : ℝ)) (τ * B ^ 2 / Real.sqrt (R : ℝ)) ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  obtain ⟨P, xStar, hP, hlb⟩ :=
    exists_secondOrder_lower_bound (le_refl 2) hK hR hH hB le_rfl hτ
  exact ⟨P, xStar, hP, fun η _ ↦ hlb η⟩

end TrajectoryLowerBound

end Papers.arxiv_2607_14731

end
