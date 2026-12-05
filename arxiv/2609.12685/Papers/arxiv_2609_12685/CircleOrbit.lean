module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Segal, "Self-dual sets up to a
   translation: a negative answer to Milman's question", arXiv:2609.12685,
   https://arxiv.org/abs/2609.12685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Invariant Circle Parametrization and Bidirectional Geometric Orbit

This module formalizes the invariant circle parametrization and geometric parameter orbit used in
Subsection 3.1 of Alex Segal's preprint *Self-dual sets up to a translation: a negative answer to
Milman's question* (`arXiv:2609.12685`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Invariant circle (`inner_sub_self_eq_one_iff_norm_sub_half_sq`, `circleRadius`,
  `circleParam`, `dualParam`)**: for `s = (m, 0)` with `m > 0`, the circle
  $\Gamma_s = \{p \in \mathbb{R}^2 : \langle p - s, p \rangle = 1\}$ has center $\frac{1}{2} s$,
  radius $R = \sqrt{1 + m^2 / 4}$, rational parametrization $p(t)$ (`t : Option ℝ`, with `none`
  for $\infty$), and shifted dual parametrization $q(t) = p(t) - s$.
- **Consecutive-vertex pairing (`orbitMultiplier`, `inner_dualParam_circleParam_some_some`)**:
  for $\lambda = \bigl((m + \sqrt{m^2 + 4}) / 2\bigr)^2 = (2R + m)/(2R - m)$,
  $$\langle q(t), p(u) \rangle - 1 = \frac{R(2R - m)(t - u)(u - \lambda t)}{(1 + t^2)(1 + u^2)}.$$
- **Orbit parameter set and compactness (`orbitParamSet`,
  `isCompact_image_circleParam_orbitParamSet`)**: for `m > 0` and `α > 0`, the image
  $p(\Lambda_\alpha)$ of
  $\Lambda_\alpha = \{0, \infty\} \cup \{\pm \alpha \lambda^n : n \in \mathbb{Z}\}$ is compact in
  $\mathbb{R}^2$.

## Source correspondence

- `\eqref{eq:Gamma-s}`, `\eqref{eq:AAB-identity}`, `\eqref{eq:A-difference}`,
  `\eqref{eq:q_t_p_u}`: `inner_sub_self_eq_one_iff_norm_sub_half_sq`, `circleRadius`,
  `orbitMultiplier`, `circleParam`, `dualParam`, `mem_circle_circleParam`,
  `inner_dualParam_circleParam_some_some`.
- `\eqref{eq:Lambda-alpha}` and vertex-set compactness: `orbitParamSet`,
  `isCompact_image_circleParam_orbitParamSet`.
-/

namespace Papers.arxiv_2609_12685

public section

open Filter Set
open scoped Topology RealInnerProductSpace

/-! ### Private coordinate helpers -/

private lemma single_zero_apply (c : ℝ) (j : Fin 2) :
    (EuclideanSpace.single (0 : Fin 2) c : EuclideanSpace ℝ (Fin 2)) j =
      if j = 0 then c else 0 := by
  simp [EuclideanSpace.single]

private lemma single_one_apply (c : ℝ) (j : Fin 2) :
    (EuclideanSpace.single (1 : Fin 2) c : EuclideanSpace ℝ (Fin 2)) j =
      if j = 1 then c else 0 := by
  simp [EuclideanSpace.single]

private lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### Invariant circle, radius, orbit multiplier, and rational parametrization -/

/-- Circle characterization `\eqref{eq:Gamma-s}`:
$\langle p - s, p \rangle = 1 \iff \|p - \tfrac{1}{2} s\|^2 = 1 + \tfrac{1}{4}\|s\|^2$. -/
theorem inner_sub_self_eq_one_iff_norm_sub_half_sq {n : ℕ}
    (s p : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (p - s) p = 1 ↔ ‖p - (1 / 2 : ℝ) • s‖ ^ 2 = 1 + ‖s‖ ^ 2 / 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm p s]
  constructor <;> intro h <;> linarith

/-- Radius $R = \sqrt{1 + m^2 / 4}$ of the invariant circle
$\Gamma_{(m,0)} = \{p \in \mathbb{R}^2 : \langle p - (m,0), p \rangle = 1\}$. -/
noncomputable def circleRadius (m : ℝ) : ℝ :=
  Real.sqrt (1 + m ^ 2 / 4)

/-- Definitional unfolding of `circleRadius`. -/
theorem circleRadius_def :
    circleRadius = fun m : ℝ ↦ Real.sqrt (1 + m ^ 2 / 4) := by
  funext m; rw [circleRadius]

/-- The circle radius $R = \sqrt{1 + m^2 / 4}$ is strictly positive for every `m : ℝ`. -/
theorem circleRadius_pos (m : ℝ) : 0 < circleRadius m := by
  rw [circleRadius]; exact Real.sqrt_pos.mpr (by positivity)

/-- Square of the circle radius: $R^2 = 1 + m^2 / 4$. -/
theorem circleRadius_sq (m : ℝ) : circleRadius m ^ 2 = 1 + m ^ 2 / 4 := by
  rw [circleRadius]; exact Real.sq_sqrt (by positivity)

/-- Cleared-denominator identity $4 R^2 = 4 + m^2$. -/
theorem four_mul_circleRadius_sq (m : ℝ) : 4 * circleRadius m ^ 2 = 4 + m ^ 2 := by
  linarith [circleRadius_sq m]

/-- The circle radius strictly exceeds $|m| / 2$. -/
theorem half_lt_circleRadius (m : ℝ) : |m| / 2 < circleRadius m := by
  have hsq : (|m| / 2) ^ 2 < circleRadius m ^ 2 := by
    rw [circleRadius_sq, div_pow, sq_abs]; linarith
  nlinarith [abs_nonneg m, (circleRadius_pos m).le]

/-- Positivity of $2R - m$ for every `m : ℝ`. -/
theorem two_mul_circleRadius_sub_pos (m : ℝ) : 0 < 2 * circleRadius m - m := by
  have := half_lt_circleRadius m; have := le_abs_self m; linarith

/-- Positivity of $2R + m$ for every `m : ℝ`. -/
theorem two_mul_circleRadius_add_pos (m : ℝ) : 0 < 2 * circleRadius m + m := by
  have := half_lt_circleRadius m; have := neg_le_abs m; linarith

/-- Consecutive-vertex parameter multiplier $\lambda = \bigl((m + \sqrt{m^2 + 4}) / 2\bigr)^2$. -/
noncomputable def orbitMultiplier (m : ℝ) : ℝ :=
  ((m + Real.sqrt (m ^ 2 + 4)) / 2) ^ 2

/-- Definitional unfolding of `orbitMultiplier`. -/
theorem orbitMultiplier_def :
    orbitMultiplier = fun m : ℝ ↦ ((m + Real.sqrt (m ^ 2 + 4)) / 2) ^ 2 := by
  funext m; rw [orbitMultiplier]

/-- For `m > 0`, the orbit multiplier satisfies $\lambda > 1$. -/
theorem one_lt_orbitMultiplier {m : ℝ} (hm : 0 < m) : 1 < orbitMultiplier m := by
  rw [orbitMultiplier]
  have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  have hs : 2 < Real.sqrt (m ^ 2 + 4) := by
    rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hbase : 1 < (m + Real.sqrt (m ^ 2 + 4)) / 2 := by linarith
  nlinarith

/-- For `m > 0`, the orbit multiplier is strictly positive. -/
theorem orbitMultiplier_pos {m : ℝ} (hm : 0 < m) : 0 < orbitMultiplier m :=
  zero_lt_one.trans (one_lt_orbitMultiplier hm)

/-- Ratio formula $\lambda = (2R + m) / (2R - m)$ for `m > 0`. -/
theorem orbitMultiplier_eq_div {m : ℝ} (hm : 0 < m) :
    orbitMultiplier m = (2 * circleRadius m + m) / (2 * circleRadius m - m) := by
  rw [orbitMultiplier]
  set R := circleRadius m
  set S := Real.sqrt (m ^ 2 + 4)
  have hR_pos : 0 < R := circleRadius_pos m
  have h4 : 4 * R ^ 2 = 4 + m ^ 2 := four_mul_circleRadius_sq m
  have hS_sq : S ^ 2 = m ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have h2R_eq_S : 2 * R = S := by
    have hsq : (2 * R) ^ 2 = S ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (m ^ 2 + 4)]
  have hden_ne : 2 * R - m ≠ 0 := (two_mul_circleRadius_sub_pos m).ne'
  field_simp [hden_ne]; rw [h2R_eq_S]; linear_combination (S + m) * hS_sq

/-- Rational parametrization $p(t)$ of $\Gamma_{(m,0)}$, with `none` representing $t = \infty$
and `some t` representing $t \in \mathbb{R}$. -/
noncomputable def circleParam (m : ℝ) : Option ℝ → EuclideanSpace ℝ (Fin 2)
  | none => (m / 2 - circleRadius m) • EuclideanSpace.single 0 1
  | some t =>
      (m / 2 + circleRadius m * ((1 - t ^ 2) / (1 + t ^ 2))) • EuclideanSpace.single 0 1 +
        (circleRadius m * (2 * t / (1 + t ^ 2))) • EuclideanSpace.single 1 1

/-- Definitional unfolding of `circleParam`. -/
theorem circleParam_def (m : ℝ) :
    circleParam m = fun t : Option ℝ ↦
      match t with
      | none => (m / 2 - circleRadius m) • EuclideanSpace.single 0 1
      | some u =>
          (m / 2 + circleRadius m * ((1 - u ^ 2) / (1 + u ^ 2))) • EuclideanSpace.single 0 1 +
            (circleRadius m * (2 * u / (1 + u ^ 2))) • EuclideanSpace.single 1 1 := by
  funext t; cases t <;> rw [circleParam]

/-- Evaluation of `circleParam` at `none` ($t = \infty$). -/
@[simp]
theorem circleParam_none (m : ℝ) :
    circleParam m none = (m / 2 - circleRadius m) • EuclideanSpace.single 0 1 := by
  rw [circleParam]

/-- Evaluation of `circleParam` at `some t` ($t \in \mathbb{R}$). -/
@[simp]
theorem circleParam_some (m t : ℝ) :
    circleParam m (some t) =
      (m / 2 + circleRadius m * ((1 - t ^ 2) / (1 + t ^ 2))) • EuclideanSpace.single 0 1 +
        (circleRadius m * (2 * t / (1 + t ^ 2))) • EuclideanSpace.single 1 1 := by
  rw [circleParam]

/-- First coordinate of `circleParam m none`. -/
theorem circleParam_none_zero (m : ℝ) :
    circleParam m none 0 = m / 2 - circleRadius m := by simp

/-- Second coordinate of `circleParam m none`. -/
theorem circleParam_none_one (m : ℝ) :
    circleParam m none 1 = 0 := by simp

/-- First coordinate of `circleParam m (some t)`. -/
theorem circleParam_some_zero (m t : ℝ) :
    circleParam m (some t) 0 = m / 2 + circleRadius m * ((1 - t ^ 2) / (1 + t ^ 2)) := by simp

/-- Second coordinate of `circleParam m (some t)`. -/
theorem circleParam_some_one (m t : ℝ) :
    circleParam m (some t) 1 = circleRadius m * (2 * t / (1 + t ^ 2)) := by simp

/-- Every point `circleParam m t` lies on the invariant circle
$\Gamma_{(m,0)} = \{p \in \mathbb{R}^2 : \langle p - (m,0), p \rangle = 1\}$. -/
theorem mem_circle_circleParam (m : ℝ) (t : Option ℝ) :
    inner ℝ (circleParam m t - m • EuclideanSpace.single 0 1) (circleParam m t) = 1 := by
  rw [inner_finTwo]
  have h4 : 4 * circleRadius m ^ 2 = 4 + m ^ 2 := four_mul_circleRadius_sq m
  cases t with
  | none => simp; linarith
  | some u =>
    have hu : 1 + u ^ 2 ≠ 0 := by positivity
    simp; field_simp [hu]; linear_combination (1 + u ^ 2) ^ 2 * h4

/-- Shifted dual normal $q(t) = p(t) - (m, 0)$ corresponding to a vertex parameter `t`. -/
noncomputable def dualParam (m : ℝ) (t : Option ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circleParam m t - m • EuclideanSpace.single 0 1

/-- Definitional unfolding of `dualParam`. -/
theorem dualParam_def (m : ℝ) :
    dualParam m = fun t : Option ℝ ↦ circleParam m t - m • EuclideanSpace.single 0 1 := by
  funext t; rw [dualParam]

/-- Evaluation of `dualParam` at `t`. -/
@[simp]
theorem dualParam_apply (m : ℝ) (t : Option ℝ) :
    dualParam m t = circleParam m t - m • EuclideanSpace.single 0 1 := by
  rw [dualParam]

/-! ### Algebraic inner-product identities -/

/-- Exact inner-product formula `\eqref{eq:q_t_p_u}` for finite parameters `t, u : ℝ` when `m > 0`:
$\langle q(t), p(u) \rangle - 1 = \frac{R(2R - m)(t - u)(u - \lambda t)}{(1 + t^2)(1 + u^2)}$. -/
theorem inner_dualParam_circleParam_some_some {m : ℝ} (hm : 0 < m) (t u : ℝ) :
    inner ℝ (dualParam m (some t)) (circleParam m (some u)) - 1 =
      circleRadius m * (2 * circleRadius m - m) * (t - u) * (u - orbitMultiplier m * t) /
        ((1 + t ^ 2) * (1 + u ^ 2)) := by
  rw [dualParam_apply, inner_finTwo]
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  have h4 : 4 * circleRadius m ^ 2 = 4 + m ^ 2 := four_mul_circleRadius_sq m
  have hden : 2 * circleRadius m - m ≠ 0 := (two_mul_circleRadius_sub_pos m).ne'
  rw [orbitMultiplier_eq_div hm]
  simp; field_simp [ht, hu, hden]
  have hR_sq : circleRadius m ^ 2 = 1 + m ^ 2 / 4 := circleRadius_sq m
  ring_nf
  rw [hR_sq]
  ring

/-- Self-pairing at $t = \infty$: $\langle q(\infty), p(\infty) \rangle = 1$. -/
theorem inner_dualParam_none_circleParam_none (m : ℝ) :
    inner ℝ (dualParam m none) (circleParam m none) = 1 := by
  rw [dualParam_apply]; exact mem_circle_circleParam m none

/-- Pairing of $q(\infty)$ with $p(u)$ ($u \in \mathbb{R}$):
$\langle q(\infty), p(u) \rangle - 1 = -R(2R + m)/(1 + u^2)$. -/
theorem inner_dualParam_none_circleParam_some (m u : ℝ) :
    inner ℝ (dualParam m none) (circleParam m (some u)) - 1 =
      -(circleRadius m * (2 * circleRadius m + m)) / (1 + u ^ 2) := by
  rw [dualParam_apply, inner_finTwo]
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  simp; field_simp [hu]; ring_nf; rw [circleRadius_sq m]; ring

/-- Pairing of $q(t)$ ($t \in \mathbb{R}$) with $p(\infty)$:
$\langle q(t), p(\infty) \rangle - 1 = -R(2R - m)/(1 + t^2)$. -/
theorem inner_dualParam_some_circleParam_none (m t : ℝ) :
    inner ℝ (dualParam m (some t)) (circleParam m none) - 1 =
      -(circleRadius m * (2 * circleRadius m - m)) / (1 + t ^ 2) := by
  rw [dualParam_apply, inner_finTwo]
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  simp; field_simp [ht]; ring_nf; rw [circleRadius_sq m]; ring

/-- Pairing of $q(0)$ with $p(u)$ ($u \in \mathbb{R}$) for `m > 0`:
$\langle q(0), p(u) \rangle - 1 = -R(2R - m) u^2 / (1 + u^2)$. -/
theorem inner_dualParam_some_zero_circleParam_some {m : ℝ} (hm : 0 < m) (u : ℝ) :
    inner ℝ (dualParam m (some 0)) (circleParam m (some u)) - 1 =
      -(circleRadius m * (2 * circleRadius m - m) * u ^ 2) / (1 + u ^ 2) := by
  rw [inner_dualParam_circleParam_some_some hm 0 u]; ring

/-- Pairing of $q(t)$ ($t \in \mathbb{R}$) with $p(0)$ for `m > 0`:
$\langle q(t), p(0) \rangle - 1 = -R(2R - m) \lambda t^2 / (1 + t^2)$. -/
theorem inner_dualParam_some_circleParam_some_zero {m : ℝ} (hm : 0 < m) (t : ℝ) :
    inner ℝ (dualParam m (some t)) (circleParam m (some 0)) - 1 =
      -(circleRadius m * (2 * circleRadius m - m) * orbitMultiplier m * t ^ 2) / (1 + t ^ 2) := by
  rw [inner_dualParam_circleParam_some_some hm t 0]; ring

/-- Pairing of $q(\infty)$ with $p(0)$:
$\langle q(\infty), p(0) \rangle - 1 = -R(2R + m)$. -/
theorem inner_dualParam_none_circleParam_some_zero (m : ℝ) :
    inner ℝ (dualParam m none) (circleParam m (some 0)) - 1 =
      -(circleRadius m * (2 * circleRadius m + m)) := by
  simpa using inner_dualParam_none_circleParam_some m 0

/-- Pairing of $q(0)$ with $p(\infty)$:
$\langle q(0), p(\infty) \rangle - 1 = -R(2R - m)$. -/
theorem inner_dualParam_some_zero_circleParam_none (m : ℝ) :
    inner ℝ (dualParam m (some 0)) (circleParam m none) - 1 =
      -(circleRadius m * (2 * circleRadius m - m)) := by
  simpa using inner_dualParam_some_circleParam_none m 0

/-! ### Orbit parameter set and compactness of the inscribed vertex set -/

/-- The bidirectional geometric parameter set
$\Lambda_\alpha = \{0, \infty\} \cup \{\alpha \lambda^n : n \in \mathbb{Z}\} \cup
\{-\alpha \lambda^n : n \in \mathbb{Z}\}$. -/
def orbitParamSet (m α : ℝ) : Set (Option ℝ) :=
  {none, some 0} ∪ {some (α * orbitMultiplier m ^ n) | n : ℤ} ∪
    {some (-(α * orbitMultiplier m ^ n)) | n : ℤ}

/-- Definitional unfolding of `orbitParamSet`. -/
theorem orbitParamSet_def (m α : ℝ) :
    orbitParamSet m α =
      {none, some 0} ∪ {some (α * orbitMultiplier m ^ n) | n : ℤ} ∪
        {some (-(α * orbitMultiplier m ^ n)) | n : ℤ} := by
  rw [orbitParamSet]

/-- Characterization of membership in `orbitParamSet m α`. -/
@[simp]
theorem mem_orbitParamSet_iff (m α : ℝ) (t : Option ℝ) :
    t ∈ orbitParamSet m α ↔
      t = none ∨ t = some 0 ∨
        (∃ n : ℤ, t = some (α * orbitMultiplier m ^ n)) ∨
        (∃ n : ℤ, t = some (-(α * orbitMultiplier m ^ n))) := by
  simp only [orbitParamSet, mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, or_assoc]
  simp only [eq_comm]

/-- The point at infinity `none` lies in `orbitParamSet m α`. -/
theorem none_mem_orbitParamSet (m α : ℝ) : none ∈ orbitParamSet m α := by simp

/-- The parameter `some 0` lies in `orbitParamSet m α`. -/
theorem some_zero_mem_orbitParamSet (m α : ℝ) : some 0 ∈ orbitParamSet m α := by simp

/-- Positive-orbit parameters `some (α * λ ^ n)` lie in `orbitParamSet m α`. -/
theorem some_mul_zpow_mem_orbitParamSet (m α : ℝ) (n : ℤ) :
    some (α * orbitMultiplier m ^ n) ∈ orbitParamSet m α := by
  rw [mem_orbitParamSet_iff]; exact Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))

/-- Negative-orbit parameters `some (-(α * λ ^ n))` lie in `orbitParamSet m α`. -/
theorem some_neg_mul_zpow_mem_orbitParamSet (m α : ℝ) (n : ℤ) :
    some (-(α * orbitMultiplier m ^ n)) ∈ orbitParamSet m α := by
  rw [mem_orbitParamSet_iff]; exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))

/-- Closure of `orbitParamSet m α` under forward multiplication `t ↦ orbitMultiplier m * t`. -/
theorem some_mul_orbitMultiplier_mem_orbitParamSet {m α t : ℝ} (hm : 0 < m)
    (ht : some t ∈ orbitParamSet m α) :
    some (orbitMultiplier m * t) ∈ orbitParamSet m α := by
  have hlam : orbitMultiplier m ≠ 0 := (orbitMultiplier_pos hm).ne'
  rw [mem_orbitParamSet_iff] at ht ⊢
  rcases ht with h | h | ⟨n, h⟩ | ⟨n, h⟩
  · cases h
  · cases h; right; left; simp
  · cases h; right; right; left; exact ⟨n + 1, congrArg some (by rw [zpow_add_one₀ hlam]; ring)⟩
  · cases h; right; right; right; exact ⟨n + 1, congrArg some (by rw [zpow_add_one₀ hlam]; ring)⟩

/-- Closure of `orbitParamSet m α` under backward division `t ↦ t / orbitMultiplier m`. -/
theorem some_div_orbitMultiplier_mem_orbitParamSet {m α t : ℝ} (hm : 0 < m)
    (ht : some t ∈ orbitParamSet m α) :
    some (t / orbitMultiplier m) ∈ orbitParamSet m α := by
  have hlam : orbitMultiplier m ≠ 0 := (orbitMultiplier_pos hm).ne'
  rw [mem_orbitParamSet_iff] at ht ⊢
  rcases ht with h | h | ⟨n, h⟩ | ⟨n, h⟩
  · cases h
  · cases h; right; left; simp
  · cases h; right; right; left; exact ⟨n - 1, congrArg some (by rw [zpow_sub_one₀ hlam]; ring)⟩
  · cases h; right; right; right; exact ⟨n - 1, congrArg some (by rw [zpow_sub_one₀ hlam]; ring)⟩

/-- Closure of `orbitParamSet m α` under sign reflection `t ↦ -t`. -/
theorem some_neg_mem_orbitParamSet {m α t : ℝ} (ht : some t ∈ orbitParamSet m α) :
    some (-t) ∈ orbitParamSet m α := by
  rw [mem_orbitParamSet_iff] at ht ⊢
  rcases ht with h | h | ⟨n, h⟩ | ⟨n, h⟩
  · cases h
  · cases h; right; left; simp
  · cases h; right; right; right; exact ⟨n, rfl⟩
  · cases h; right; right; left; exact ⟨n, by simp⟩

private lemma norm_circleParam_le (m : ℝ) (t : Option ℝ) :
    ‖circleParam m t‖ ≤ |m / 2| + circleRadius m := by
  have hR_pos : 0 < circleRadius m := circleRadius_pos m
  have hnorm_sq : ‖circleParam m t‖ ^ 2 ≤ (|m / 2| + circleRadius m) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_finTwo]
    cases t with
    | none =>
      simp only [circleParam_none_zero, circleParam_none_one, ← sq]
      nlinarith [neg_abs_le (m / 2), le_abs_self (m / 2), sq_abs (m / 2)]
    | some u =>
      have hu : 1 + u ^ 2 ≠ 0 := by positivity
      have hunit : ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + (2 * u / (1 + u ^ 2)) ^ 2 = 1 := by
        field_simp [hu]; ring
      have habs_le : (1 - u ^ 2) / (1 + u ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg u]
      have hneg_le : -1 ≤ (1 - u ^ 2) / (1 + u ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg u]
      have hcross : m * circleRadius m * ((1 - u ^ 2) / (1 + u ^ 2)) ≤
          2 * |m / 2| * circleRadius m := by
        rw [show m * circleRadius m = 2 * (m / 2) * circleRadius m by ring]
        by_cases hm0 : 0 ≤ m / 2
        · rw [abs_of_nonneg hm0]
          nlinarith [mul_nonneg hm0 (by linarith : 0 ≤ 1 - (1 - u ^ 2) / (1 + u ^ 2))]
        · push Not at hm0; rw [abs_of_neg hm0]
          nlinarith [mul_nonneg (by linarith : 0 ≤ -(m / 2))
            (by linarith : 0 ≤ 1 + (1 - u ^ 2) / (1 + u ^ 2))]
      simp only [circleParam_some_zero, circleParam_some_one]
      have hcoord :
          (m / 2 + circleRadius m * ((1 - u ^ 2) / (1 + u ^ 2))) *
              (m / 2 + circleRadius m * ((1 - u ^ 2) / (1 + u ^ 2))) +
            circleRadius m * (2 * u / (1 + u ^ 2)) *
              (circleRadius m * (2 * u / (1 + u ^ 2))) =
            (m / 2) ^ 2 + m * circleRadius m * ((1 - u ^ 2) / (1 + u ^ 2)) +
              circleRadius m ^ 2 *
                (((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + (2 * u / (1 + u ^ 2)) ^ 2) := by ring
      rw [hcoord, hunit, mul_one]
      nlinarith [sq_abs (m / 2)]
  nlinarith [norm_nonneg (circleParam m t), abs_nonneg (m / 2)]

private lemma continuous_circleParam_some (m : ℝ) :
    Continuous fun u : ℝ ↦ circleParam m (some u) :=
  ((continuous_const.add (continuous_const.mul
    ((continuous_const.sub (continuous_pow 2)).div
      (continuous_const.add (continuous_pow 2)) (fun x ↦ by dsimp; positivity)))).smul
    continuous_const).add
    ((continuous_const.mul ((continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_pow 2)) (fun x ↦ by dsimp; positivity))).smul
      continuous_const)

private lemma dist_sq_circleParam_some_none (m u : ℝ) :
    dist (circleParam m (some u)) (circleParam m none) ^ 2 =
      4 * circleRadius m ^ 2 / (1 + u ^ 2) := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_finTwo]
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  simp; field_simp [hu]; ring

private lemma tendsto_circleParam_some_atTop (m : ℝ) :
    Tendsto (fun u : ℝ ↦ circleParam m (some u)) atTop (nhds (circleParam m none)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsq : Tendsto (fun u : ℝ ↦ dist (circleParam m (some u)) (circleParam m none) ^ 2)
      atTop (nhds 0) := by
    simp only [dist_sq_circleParam_some_none]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by decide)))
  have hcomp :
      Tendsto (fun u : ℝ ↦ Real.sqrt (dist (circleParam m (some u)) (circleParam m none) ^ 2))
        atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  exact hcomp.congr fun u ↦ Real.sqrt_sq dist_nonneg

private lemma tendsto_circleParam_some_atBot (m : ℝ) :
    Tendsto (fun u : ℝ ↦ circleParam m (some u)) atBot (nhds (circleParam m none)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hneg_sq :
      (fun u : ℝ ↦ dist (circleParam m (some u)) (circleParam m none) ^ 2) =
        (fun u : ℝ ↦ dist (circleParam m (some u)) (circleParam m none) ^ 2) ∘ Neg.neg := by
    funext u
    simp only [Function.comp_apply, dist_sq_circleParam_some_none, neg_sq]
  have hsq : Tendsto (fun u : ℝ ↦ dist (circleParam m (some u)) (circleParam m none) ^ 2)
      atBot (nhds 0) := by
    rw [hneg_sq]
    have htop : Tendsto (fun u : ℝ ↦ dist (circleParam m (some u)) (circleParam m none) ^ 2)
        atTop (nhds 0) := by
      simp only [dist_sq_circleParam_some_none]
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by decide)))
    exact htop.comp tendsto_neg_atBot_atTop
  have hcomp :
      Tendsto (fun u : ℝ ↦ Real.sqrt (dist (circleParam m (some u)) (circleParam m none) ^ 2))
        atBot (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  exact hcomp.congr fun u ↦ Real.sqrt_sq dist_nonneg

private lemma tendsto_zpow_atTop_atTop_of_one_lt {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ r ^ (n : ℤ)) atTop atTop := by
  simpa using tendsto_pow_atTop_atTop_of_one_lt hr

private lemma tendsto_zpow_neg_atTop_zero_of_one_lt {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ r ^ (-(n : ℤ))) atTop (nhds 0) := by
  rw [show (fun n : ℕ ↦ r ^ (-(n : ℤ))) = fun n : ℕ ↦ (r ^ (n : ℤ))⁻¹ from
    funext fun n ↦ zpow_neg r n]
  exact tendsto_inv_atTop_zero.comp (tendsto_zpow_atTop_atTop_of_one_lt hr)

private lemma tendsto_const_subseq_unique {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    {y p : EuclideanSpace ℝ (Fin 2)} (hxy : Tendsto x atTop (nhds y))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hconst : ∀ j : ℕ, x (φ j) = p) : y = p :=
  tendsto_nhds_unique (hxy.comp hφ.tendsto_atTop)
    (by
      change Tendsto (fun j ↦ x (φ j)) atTop (nhds p)
      simp only [hconst]
      exact tendsto_const_nhds)

/-- For `m > 0` and `α > 0`, the image `circleParam m '' orbitParamSet m α` is compact in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_image_circleParam_orbitParamSet {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    IsCompact (circleParam m '' orbitParamSet m α) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isSeqClosed_iff_isClosed.mp ?_, ?_⟩
  · intro x y hx hxy
    choose t ht_mem ht_eq using hx
    by_cases h_inf_none : ∀ N : ℕ, ∃ k ≥ N, t k = none
    · obtain ⟨φ, hφ_mono, hφ_eq⟩ :=
        extraction_of_frequently_atTop (frequently_atTop.mpr h_inf_none)
      have hy : y = circleParam m none :=
        tendsto_const_subseq_unique hxy hφ_mono fun j ↦ by rw [← ht_eq (φ j), hφ_eq j]
      exact ⟨none, none_mem_orbitParamSet m α, hy.symm⟩
    · by_cases h_inf_zero : ∀ N : ℕ, ∃ k ≥ N, t k = some 0
      · obtain ⟨φ, hφ_mono, hφ_eq⟩ :=
          extraction_of_frequently_atTop (frequently_atTop.mpr h_inf_zero)
        have hy : y = circleParam m (some 0) :=
          tendsto_const_subseq_unique hxy hφ_mono fun j ↦ by rw [← ht_eq (φ j), hφ_eq j]
        exact ⟨some 0, some_zero_mem_orbitParamSet m α, hy.symm⟩
      · push Not at h_inf_none h_inf_zero
        obtain ⟨N₁, hN₁⟩ := h_inf_none; obtain ⟨N₂, hN₂⟩ := h_inf_zero
        set N := max N₁ N₂
        have hbranch : ∀ k ≥ N, ∃ (s : Bool) (n : ℤ),
            t k = some (if s then α * orbitMultiplier m ^ n else -(α * orbitMultiplier m ^ n)) := by
          intro k hk
          rcases (mem_orbitParamSet_iff m α (t k)).mp (ht_mem k) with h | h | ⟨n, h⟩ | ⟨n, h⟩
          · exact False.elim (hN₁ k (le_of_max_le_left hk) h)
          · exact False.elim (hN₂ k (le_of_max_le_right hk) h)
          · exact ⟨true, n, by simpa using h⟩
          · exact ⟨false, n, by simpa using h⟩
        choose s n hsn using fun j : ℕ ↦ hbranch (N + j) (Nat.le_add_right N j)
        have hex_sign : ∃ b : Bool, ∀ M : ℕ, ∃ j ≥ M, s j = b := by
          by_cases htrue : ∀ M : ℕ, ∃ j ≥ M, s j = true
          · exact ⟨true, htrue⟩
          · push Not at htrue; obtain ⟨M₀, hM₀⟩ := htrue
            refine ⟨false, fun M ↦ ⟨max M M₀, Nat.le_max_left M M₀, ?_⟩⟩
            have hne := hM₀ (max M M₀) (Nat.le_max_right M M₀)
            cases hs : s (max M M₀) <;> simp_all
        obtain ⟨b, hb⟩ := hex_sign
        obtain ⟨φ, hφ_mono, hφ_sign⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hb)
        set mseq : ℕ → ℤ := fun r ↦ n (φ r)
        have h_eq_r : ∀ r : ℕ, x (N + φ r) =
            circleParam m (some (if b then α * orbitMultiplier m ^ mseq r
              else -(α * orbitMultiplier m ^ mseq r))) := fun r ↦ by
          rw [← ht_eq (N + φ r), hsn (φ r), hφ_sign r]
        have h1 : Tendsto (fun r : ℕ ↦ x (φ r + N)) atTop (nhds y) :=
          hxy.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
        have hxy' : Tendsto (fun r : ℕ ↦ x (N + φ r)) atTop (nhds y) := by
          simpa [Nat.add_comm] using h1
        by_cases hbdd : ∃ B : ℕ, ∀ r : ℕ, (mseq r).natAbs ≤ B
        · obtain ⟨B, hB⟩ := hbdd
          have : Finite (Set.Icc (-(B : ℤ)) (B : ℤ)) :=
            (Set.finite_Icc (-(B : ℤ)) (B : ℤ)).to_subtype
          let g : ℕ → Set.Icc (-(B : ℤ)) (B : ℤ) := fun r ↦ ⟨mseq r, abs_le.mp (by
            rw [← Int.natAbs_of_nonneg (abs_nonneg _), Int.natAbs_abs]
            exact Int.ofNat_le.mpr (hB r))⟩
          obtain ⟨⟨z₀, hz₀⟩, hinf_z₀⟩ := Finite.exists_infinite_fiber g
          have hfreq_z₀ : ∃ᶠ r in atTop, g r = ⟨z₀, hz₀⟩ :=
            Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hinf_z₀)
          obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extraction_of_frequently_atTop hfreq_z₀
          set u₀ : ℝ := if b then α * orbitMultiplier m ^ z₀ else -(α * orbitMultiplier m ^ z₀)
          have hconst : ∀ q : ℕ, x (N + φ (ψ q)) = circleParam m (some u₀) := fun q ↦ by
            have hm_eq : mseq (ψ q) = z₀ := congrArg (fun p ↦ p.1) (hψ_eq q)
            rw [h_eq_r (ψ q), hm_eq]
          have hy : y = circleParam m (some u₀) :=
            tendsto_const_subseq_unique hxy' hψ_mono hconst
          refine ⟨some u₀, ?_, hy.symm⟩
          cases b
          · exact some_neg_mul_zpow_mem_orbitParamSet m α z₀
          · exact some_mul_zpow_mem_orbitParamSet m α z₀
        · push Not at hbdd
          have h_unbdd : ∀ K : ℕ, ∃ r ≥ K, K < (mseq r).natAbs := fun K ↦ by
            let B : ℕ := K + Finset.sup (Finset.range K) (fun r ↦ (mseq r).natAbs)
            obtain ⟨r, hr⟩ := hbdd B
            refine ⟨r, ?_, by omega⟩
            by_contra hrK
            push Not at hrK
            have hle : (mseq r).natAbs ≤
                Finset.sup (Finset.range K) (fun r ↦ (mseq r).natAbs) :=
              Finset.le_sup (f := fun r ↦ (mseq r).natAbs) (Finset.mem_range.mpr hrK)
            omega
          let ψ : ℕ → ℕ := Nat.rec (Classical.choose (h_unbdd 0)) fun k prev ↦
            Classical.choose (h_unbdd (max (prev + 1) (k + 1)))
          have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
            have hspec := (Classical.choose_spec (h_unbdd (max (ψ k + 1) (k + 1)))).1
            exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (le_max_left _ _)) hspec
          have hψ_gt : ∀ k : ℕ, k < (mseq (ψ k)).natAbs := fun k ↦ by
            cases k with
            | zero => exact (Classical.choose_spec (h_unbdd 0)).2
            | succ k =>
              have hspec := (Classical.choose_spec (h_unbdd (max (ψ k + 1) (k + 1)))).2
              exact lt_of_le_of_lt (le_max_right _ _) hspec
          have hlam : 1 < orbitMultiplier m := one_lt_orbitMultiplier hm
          by_cases hpos_inf : ∀ M : ℕ, ∃ q ≥ M, 0 ≤ mseq (ψ q)
          · obtain ⟨θ, hθ_mono, hθ_nonneg⟩ :=
              extraction_of_frequently_atTop (frequently_atTop.mpr hpos_inf)
            have h_ge : ∀ k : ℕ, (k : ℤ) ≤ mseq (ψ (θ k)) := fun k ↦ by
              calc (k : ℤ) ≤ ((mseq (ψ (θ k))).natAbs : ℤ) :=
                    Int.ofNat_le.mpr (le_of_lt (lt_of_le_of_lt (hθ_mono.id_le k) (hψ_gt (θ k))))
                _ = mseq (ψ (θ k)) := Int.natAbs_of_nonneg (hθ_nonneg k)
            have hu_top :
                Tendsto (fun k : ℕ ↦ α * orbitMultiplier m ^ mseq (ψ (θ k))) atTop atTop :=
              Tendsto.const_mul_atTop hα (tendsto_atTop_mono
                (fun k ↦ zpow_le_zpow_right₀ hlam.le (h_ge k))
                (tendsto_zpow_atTop_atTop_of_one_lt hlam))
            have hlim : Tendsto (fun k : ℕ ↦ x (N + φ (ψ (θ k)))) atTop
                (nhds (circleParam m none)) := by
              have h_eq' : (fun k : ℕ ↦ x (N + φ (ψ (θ k)))) = fun k ↦
                  circleParam m (some (if b then α * orbitMultiplier m ^ mseq (ψ (θ k))
                    else -(α * orbitMultiplier m ^ mseq (ψ (θ k))))) :=
                funext fun k ↦ h_eq_r (ψ (θ k))
              rw [h_eq']
              cases b
              · simpa [Function.comp_def] using
                  (tendsto_circleParam_some_atBot m).comp (tendsto_neg_atTop_atBot.comp hu_top)
              · simpa [Function.comp_def] using
                  (tendsto_circleParam_some_atTop m).comp hu_top
            exact ⟨none, none_mem_orbitParamSet m α,
              (tendsto_nhds_unique (hxy'.comp (hψ_mono.comp hθ_mono).tendsto_atTop) hlim).symm⟩
          · push Not at hpos_inf; obtain ⟨M₀, hM₀⟩ := hpos_inf
            have h_le : ∀ k : ℕ, mseq (ψ (M₀ + k)) ≤ -(k : ℤ) := fun k ↦ by
              have hneg : mseq (ψ (M₀ + k)) ≤ 0 := (hM₀ (M₀ + k) (Nat.le_add_right M₀ k)).le
              have hlt : M₀ + k < (mseq (ψ (M₀ + k))).natAbs := hψ_gt (M₀ + k)
              have hk : (k : ℤ) ≤ ((mseq (ψ (M₀ + k))).natAbs : ℤ) :=
                Int.ofNat_le.mpr (by omega)
              rw [Int.ofNat_natAbs_of_nonpos hneg] at hk
              linarith
            have hu_zero :
                Tendsto (fun k : ℕ ↦ α * orbitMultiplier m ^ mseq (ψ (M₀ + k))) atTop (nhds 0) := by
              simpa using tendsto_const_nhds.mul (tendsto_of_tendsto_of_tendsto_of_le_of_le
                tendsto_const_nhds (tendsto_zpow_neg_atTop_zero_of_one_lt hlam)
                (fun k ↦ (zpow_pos (orbitMultiplier_pos hm) _).le)
                (fun k ↦ zpow_le_zpow_right₀ hlam.le (h_le k)))
            have hcont : Tendsto (fun u : ℝ ↦ circleParam m (some u)) (nhds 0)
                (nhds (circleParam m (some 0))) :=
              (continuous_circleParam_some m).continuousAt (x := (0 : ℝ)) |>.tendsto
            have hlim : Tendsto (fun k : ℕ ↦ x (N + φ (ψ (M₀ + k)))) atTop
                (nhds (circleParam m (some 0))) := by
              have h_eq' : (fun k : ℕ ↦ x (N + φ (ψ (M₀ + k)))) = fun k ↦
                  circleParam m (some (if b then α * orbitMultiplier m ^ mseq (ψ (M₀ + k))
                    else -(α * orbitMultiplier m ^ mseq (ψ (M₀ + k))))) :=
                funext fun k ↦ h_eq_r (ψ (M₀ + k))
              rw [h_eq']
              cases b
              · change Tendsto
                  ((fun u : ℝ ↦ circleParam m (some u)) ∘
                    fun k ↦ -(α * orbitMultiplier m ^ mseq (ψ (M₀ + k))))
                  atTop (nhds (circleParam m (some 0)))
                exact hcont.comp (by simpa using hu_zero.neg)
              · change Tendsto
                  ((fun u : ℝ ↦ circleParam m (some u)) ∘
                    fun k ↦ α * orbitMultiplier m ^ mseq (ψ (M₀ + k)))
                  atTop (nhds (circleParam m (some 0)))
                exact hcont.comp hu_zero
            exact ⟨some 0, some_zero_mem_orbitParamSet m α, (tendsto_nhds_unique
              (hxy'.comp (hψ_mono.comp (fun _ _ h ↦ Nat.add_lt_add_left h M₀ :
                StrictMono (fun k : ℕ ↦ M₀ + k))).tendsto_atTop) hlim).symm⟩
  · refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).mpr
      ⟨|m / 2| + circleRadius m, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_circleParam_le m t

end

end Papers.arxiv_2609_12685
