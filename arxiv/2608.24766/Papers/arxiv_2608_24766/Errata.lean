module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw, Md Abu Talhamainuddin Ansary,
   Soundararajan Ganesan, Minvydas Ragulskis, "A Novel Fractional-Order Accelerated Gradient
   Descent Method for Nonlinear Optimization with Application to Posture Recognition",
   arXiv:2608.24766, https://arxiv.org/abs/2608.24766. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24766.AccelerationStep

/-!
# Formal Counterexamples and Repairs for Compiled Source Discrepancies

Constructs machine-checked counterexamples on genuine Euclidean and strongly convex quadratic
carriers (`EuclideanSpace ℝ (Fin 2)` and `remark31Quad`) for the three mathematical discrepancies
in `main.tex` of `arXiv:2608.24766`, together with the sharp
repaired inequalities under standard Lean axioms:

1. **Sign of $a_k$ (`main.tex:215`)**: `main.tex:215` defines $a_k := -\eta_k d^{k\top} d^k$ and
   asserts $a_k \ge 0$; for any nonzero direction $d^k$ and $\eta_k > 0$, $-\eta_k \|d^k\|^2 < 0$,
   whereas the inner product in `\eqref{Taylor2}` and `\eqref{equation6}` is
   $a_k = -\eta_k \langle g_k, d^k \rangle = \eta_k \|d^k\|^2 > 0$.
2. **Extra $\varsigma_k^2 \eta_k^2$ factor in Lemma 3.2 (`main.tex:275-280`)**: dividing
   `main.tex:272-273` by $\varsigma_k \eta_k > 0$ yields the upper threshold
   $2(1 - c_1)(-\langle g_k, d^k \rangle) / (C_{\alpha,\beta} d^{k\top} H(\xi) d^k)$, whereas
   `main.tex:279` prints an extraneous $\varsigma_k^2 \eta_k^2$ factor in the denominator.
3. **False non-monotone lower bound `\eqref{equation9}` (`main.tex:450-454`) and auxiliary bound
   $\mathcal{M}' < 1$ (`main.tex:489-493`)**: $(1 - \eta_k M)^2 / (2M)$ vanishes at $\eta_k = 1/M$
   rather than being bounded below by $\min\{(1 - M)^2, (1 - \sigma)^2\} / (2M)$, and
   $\mathcal{M}'$ can exceed $1$ even when $0 < m \le M$; dropping the unproved quadratic term
   gives the valid contraction factor $e_0 = 1 - 2 m c_1 \sigma / M \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2608_24766.erratum1_sign_of_a_counterexample`: concrete counterexample on
  `remark31Quad` at `x = 0` refuting $-\eta_k \langle d^k, d^k \rangle_{\mathbb{R}} \ge 0$.
- `Papers.arxiv_2608_24766.erratum1_sign_of_a_general`: general sign characterization showing
  $-\eta \langle d, d \rangle_{\mathbb{R}} < 0$ for every nonzero $d$ and $\eta > 0$.
- `Papers.arxiv_2608_24766.erratum2_stepsize_denominator_counterexample`: concrete parameter
  witness refuting the printed denominator in `main.tex:277-279` while satisfying the quadratic
  remainder inequality and repaired bound.
- `Papers.arxiv_2608_24766.erratum2_remark31Quad_counterexample`: realization of the Lemma 3.2
  denominator discrepancy on `remark31Quad`.
- `Papers.arxiv_2608_24766.erratum3_eq9_counterexample`: concrete counterexample at $\eta = 1/M$
  refuting `\eqref{equation9}` (`main.tex:451-454`).
- `Papers.arxiv_2608_24766.erratum3_mprime_counterexample`: concrete counterexample at $m = M = 3$
  refuting $\mathcal{M}' < 1$ (`main.tex:491-493`).
- `Papers.arxiv_2608_24766.erratum3_sharp_contraction_repair`: proof that the repaired decrease
  constant $c_1 \sigma / M$ yields $1 - 2 m c_1 \sigma / M \in (0, 1)$ for all $0 < m \le M$,
  $0 < c_1 \le 1/2$, and $0 < \sigma < 1$.

## Source correspondence

- `main.tex` (`\label{sec2}`, line 215):
  `erratum1_sign_of_a_counterexample`, `erratum1_sign_of_a_general`.
- `main.tex` (`\label{lem:stepsize_lb}`, lines 272–280):
  `erratum2_stepsize_denominator_counterexample`, `erratum2_remark31Quad_counterexample`.
- `main.tex` (`\label{theorem1}` and `\label{theorem2}`,
  lines 450–454 and 489–493): `erratum3_eq9_counterexample`, `erratum3_mprime_counterexample`,
  `erratum3_sharp_contraction_repair`.

## Formalization Notes

- All three discrepancies are documented with mathematical explanations in
  `README.md#formalization-notes` and proved here as Lean theorems.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2608_24766

/-! ### Helper Evaluations on the Remark 3.1 Quadratic Benchmark -/

/-- First coordinate of `remark31Grad 0` equals `-2`. -/
private lemma remark31Grad_zero_apply_zero : remark31Grad 0 0 = -2 := by
  simp

/-- Second coordinate of `remark31Grad 0` equals `-3`. -/
private lemma remark31Grad_zero_apply_one : remark31Grad 0 1 = -3 := by
  simp

/-- First coordinate of `cfagdDirection (remark31Grad 0)` equals `2`. -/
private lemma cfagdDir_remark31Grad_zero_apply_zero :
    cfagdDirection (remark31Grad 0) 0 = 2 := by
  simp

/-- Second coordinate of `cfagdDirection (remark31Grad 0)` equals `3`. -/
private lemma cfagdDir_remark31Grad_zero_apply_one :
    cfagdDirection (remark31Grad 0) 1 = 3 := by
  simp

/-- The negative gradient direction `cfagdDirection (remark31Grad 0)` is nonzero. -/
private lemma cfagdDir_remark31Grad_zero_ne_zero :
    cfagdDirection (remark31Grad 0) ≠ 0 := by
  intro h
  have h0 : cfagdDirection (remark31Grad 0) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [cfagdDir_remark31Grad_zero_apply_zero] at h0
  simp at h0

/-- Self inner product of `cfagdDirection (remark31Grad 0)` equals `13`. -/
private lemma inner_cfagdDir_remark31Grad_zero :
    ⟪cfagdDirection (remark31Grad 0), cfagdDirection (remark31Grad 0)⟫_ℝ = 13 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, cfagdDir_remark31Grad_zero_apply_zero,
    cfagdDir_remark31Grad_zero_apply_one]
  norm_num

/-- Squared Euclidean norm of `cfagdDirection (remark31Grad 0)` equals `13`. -/
private lemma norm_sq_cfagdDir_remark31Grad_zero :
    ‖cfagdDirection (remark31Grad 0)‖ ^ 2 = 13 := by
  rw [← real_inner_self_eq_norm_sq, inner_cfagdDir_remark31Grad_zero]

/-- Directional derivative `⟪remark31Grad 0, cfagdDirection (remark31Grad 0)⟫_ℝ` equals `-13`. -/
private lemma inner_grad_cfagdDir_remark31Grad_zero :
    ⟪remark31Grad 0, cfagdDirection (remark31Grad 0)⟫_ℝ = -13 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, remark31Grad_zero_apply_zero,
    remark31Grad_zero_apply_one, cfagdDir_remark31Grad_zero_apply_zero,
    cfagdDir_remark31Grad_zero_apply_one]
  norm_num

/-- Exact quadratic evaluation of `remark31Quad` along the ray `r • cfagdDirection (remark31Grad 0)`
from the origin. -/
private lemma remark31Quad_ray_zero (r : ℝ) :
    remark31Quad ((0 : EuclideanSpace ℝ (Fin 2)) + r • cfagdDirection (remark31Grad 0)) =
      remark31Quad 0 + r * ⟪remark31Grad 0, cfagdDirection (remark31Grad 0)⟫_ℝ +
        (1 / 2 : ℝ) * 1 * r ^ 2 * 92 := by
  rw [inner_grad_cfagdDir_remark31Grad_zero, remark31Quad_def, remark31Quad_def]
  simp only [zero_add, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    cfagdDir_remark31Grad_zero_apply_zero, cfagdDir_remark31Grad_zero_apply_one]
  ring

/-! ### Erratum 1: Sign of $a_k$ in `main.tex:215` -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` with `remark31Quad` at `x = 0`, `η = 1`, and
`d = cfagdDirection (remark31Grad 0)`: the literal formula `-(η * ⟪d, d⟫_ℝ)` in `main.tex:215`
evaluates to `-13 < 0` (refuting $a_k \ge 0$), whereas `-η * ⟪remark31Grad 0, d⟫_ℝ = η * ‖d‖ ^ 2
= 13 > 0`. -/
theorem erratum1_sign_of_a_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let g := remark31Grad x
    let d := cfagdDirection g
    let η : ℝ := 1
    0 < η ∧ IsDescentDirection g d ∧ d ≠ 0 ∧
      -(η * ⟪d, d⟫_ℝ) = -13 ∧ ¬ (0 ≤ -(η * ⟪d, d⟫_ℝ)) ∧
      -η * ⟪g, d⟫_ℝ = 13 ∧ η * ‖d‖ ^ 2 = 13 ∧ 0 < -η * ⟪g, d⟫_ℝ := by
  dsimp only
  refine ⟨by norm_num, ?_, cfagdDir_remark31Grad_zero_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDescentDirection_iff, inner_grad_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [inner_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [inner_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [inner_grad_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [norm_sq_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [inner_grad_cfagdDir_remark31Grad_zero]
    norm_num

/-- General sign characterization for Erratum 1 (`main.tex:215`): for any nonzero vector `d` in a
real inner product space and `0 < η`, the literal expression `-(η * ⟪d, d⟫_ℝ)` is strictly
negative, while for `d = cfagdDirection g`, `-η * ⟪g, d⟫_ℝ = η * ‖d‖ ^ 2 > 0`. -/
theorem erratum1_sign_of_a_general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E} (hg : g ≠ 0) {η : ℝ} (hη : 0 < η) :
    let d := cfagdDirection g;
    -(η * ⟪d, d⟫_ℝ) < 0 ∧ -η * ⟪g, d⟫_ℝ = η * ‖d‖ ^ 2 ∧ 0 < -η * ⟪g, d⟫_ℝ := by
  dsimp only
  have hd : cfagdDirection g ≠ 0 := by
    rw [cfagdDirection_apply]
    exact neg_ne_zero.mpr hg
  have hdd : 0 < ⟪cfagdDirection g, cfagdDirection g⟫_ℝ := real_inner_self_pos.mpr hd
  have hnorm : ‖cfagdDirection g‖ = ‖g‖ := by
    rw [cfagdDirection_apply, norm_neg]
  have ha : -η * ⟪g, cfagdDirection g⟫_ℝ = η * ‖cfagdDirection g‖ ^ 2 := by
    rw [accelA_eq_eta_norm_sq, hnorm]
  refine ⟨?_, ha, ?_⟩
  · nlinarith
  · rw [ha]
    have hpos : 0 < ‖cfagdDirection g‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
    exact mul_pos hη hpos

/-! ### Erratum 2: Extra $\varsigma_k^2 \eta_k^2$ Denominator Factor in Lemma 3.2 -/

/-- Counterexample to the printed step-size upper bound in `main.tex:277-279`: for `g_d = -4 < 0`,
`c₁ = 1 / 2 ∈ (0, 1)`, `curv = 2 > 0`, `ς = 2 > 0`, and `η = 1 > 0`, the quadratic remainder
inequality and repaired threshold `ς * η ≤ 2 * (1 - c₁) * (-g_d) / curv` (`2 ≤ 2`) hold,
whereas the printed bound `ς * η ≤ 2 * (1 - c₁) * (-g_d) / (curv * ς ^ 2 * η ^ 2)` (`2 ≤ 1 / 2`)
fails. -/
theorem erratum2_stepsize_denominator_counterexample :
    let g_d : ℝ := -4;
    let c₁ : ℝ := 1 / 2;
    let curv : ℝ := 2;
    let ς : ℝ := 2;
    let η : ℝ := 1;
    g_d < 0 ∧ c₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < curv ∧ 0 < ς ∧ 0 < η ∧
      (1 - c₁) * ς * η * g_d + (1 / 2) * ς ^ 2 * η ^ 2 * curv ≤ 0 ∧
      ς * η ≤ 2 * (1 - c₁) * (-g_d) / curv ∧
      ¬ (ς * η ≤ 2 * (1 - c₁) * (-g_d) / (curv * ς ^ 2 * η ^ 2)) := by
  dsimp only
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Realization of Erratum 2 (`main.tex:277-279`) on `remark31Quad` at `x = 0` along
`d = cfagdDirection (remark31Grad 0)` (with directional curvature `curv = 92`, `C = 1`,
`c₁ = 1 / 2`, `ς = 2`): at `η = 13 / 184` (`ς * η = 13 / 92`), `SatisfiesScaledArmijo` holds
via `lemma32_stepsize_bound`, while at `η = 1` (`ς * η = 2`), both `SatisfiesScaledArmijo` and
the printed inequality `ς * η ≤ 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) / (1 * ς ^ 2 * η ^ 2 * 92)` fail. -/
theorem erratum2_remark31Quad_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := 0;
    let g := remark31Grad x;
    let d := cfagdDirection g;
    let c₁ : ℝ := 1 / 2;
    let ς : ℝ := 2;
    SatisfiesScaledArmijo remark31Quad g c₁ x d ς (13 / 184) ∧
      ¬ SatisfiesScaledArmijo remark31Quad g c₁ x d ς 1 ∧
      ¬ (ς * (1 : ℝ) ≤ 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) / (1 * ς ^ 2 * (1 : ℝ) ^ 2 * 92)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine lemma32_stepsize_bound (C := 1) (quadCurv := 92)
      (le_of_eq (by rw [remark31Quad_ray_zero]; ring)) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [inner_grad_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [satisfiesScaledArmijo_iff, remark31Quad_ray_zero, inner_grad_cfagdDir_remark31Grad_zero]
    linarith
  · rw [inner_grad_cfagdDir_remark31Grad_zero]
    norm_num

/-! ### Erratum 3: Equation `(9)` (`main.tex:450-454`) and $\mathcal{M}', \mathcal{M}'' < 1$ -/

/-- Counterexample to `\eqref{equation9}` (`main.tex:450-454`): for `M = 2 > 1`,
`σ = 1 / 2 ∈ (0, 1)`, `η = 1 / 2 ∈ Set.Icc (σ / M) (1 / M)`, and
`d = cfagdDirection (remark31Grad 0) ≠ 0`, setting `a = η * ‖d‖ ^ 2` and `b = η ^ 2 * M * ‖d‖ ^ 2`
gives `(a - b) ^ 2 / (2 * b) = (1 - η * M) ^ 2 / (2 * M) * ‖d‖ ^ 2 = 0`, strictly smaller than
`min ((1 - M) ^ 2 / (2 * M)) ((1 - σ) ^ 2 / (2 * M)) * ‖d‖ ^ 2 = 13 / 16`. -/
theorem erratum3_eq9_counterexample :
    let M : ℝ := 2;
    let σ : ℝ := 1 / 2;
    let η : ℝ := 1 / 2;
    let d := cfagdDirection (remark31Grad 0);
    let a := η * ‖d‖ ^ 2;
    let b := η ^ 2 * M * ‖d‖ ^ 2;
    1 < M ∧ σ ∈ Set.Ioo (0 : ℝ) 1 ∧ η ∈ Set.Icc (σ / M) (1 / M) ∧ d ≠ 0 ∧
      (a - b) ^ 2 / (2 * b) = (1 - η * M) ^ 2 / (2 * M) * ‖d‖ ^ 2 ∧
      (1 - η * M) ^ 2 / (2 * M) * ‖d‖ ^ 2 = 0 ∧
      min ((1 - M) ^ 2 / (2 * M)) ((1 - σ) ^ 2 / (2 * M)) * ‖d‖ ^ 2 = 13 / 16 ∧
      (1 - η * M) ^ 2 / (2 * M) * ‖d‖ ^ 2 <
        min ((1 - M) ^ 2 / (2 * M)) ((1 - σ) ^ 2 / (2 * M)) * ‖d‖ ^ 2 := by
  dsimp only
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    cfagdDir_remark31Grad_zero_ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [norm_sq_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [norm_sq_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [norm_sq_cfagdDir_remark31Grad_zero]
    norm_num
  · rw [norm_sq_cfagdDir_remark31Grad_zero]
    norm_num

/-- Counterexample to `ℳ' < 1` in `main.tex:491-493`: for `m = 3`, `M = 3` (`0 < m ≤ M`),
`c₁ = 1 / 2 ∈ Set.Ioc 0 (1 / 2)`, and `σ = 1 / 2 ∈ Set.Ioo 0 1`, the auxiliary quantity
`ℳ' = 2 * m * c₁ * σ / M + (1 - M) ^ 2 * m / M` equals `9 / 2 > 1`. -/
theorem erratum3_mprime_counterexample :
    let m : ℝ := 3
    let M : ℝ := 3
    let c₁ : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    0 < m ∧ m ≤ M ∧ c₁ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ σ ∈ Set.Ioo (0 : ℝ) 1 ∧
      2 * m * c₁ * σ / M + (1 - M) ^ 2 * m / M = 9 / 2 ∧
      ¬ (2 * m * c₁ * σ / M + (1 - M) ^ 2 * m / M < 1) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩

/-- Sharp repair of the contraction bound in `main.tex:489-493`: for any function `f` satisfying
two-sided quadratic bounds `HasTwoSidedQuadBoundOn f grad m M s` on a nontrivial set `s` with
`0 < m`, retaining only the linear Armijo decrease constant `ℳ₀ = c₁ * σ / M` yields
`1 - 2 * m * (c₁ * σ / M) ∈ Set.Ioo 0 1` for all `0 < c₁ ≤ 1 / 2` and `0 < σ < 1`. -/
theorem erratum3_sharp_contraction_repair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {s : Set E} {m M c₁ σ : ℝ}
    (hs : s.Nontrivial) (hquad : HasTwoSidedQuadBoundOn f grad m M s)
    (hm : 0 < m) (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ 1 / 2)
    (hσ_pos : 0 < σ) (hσ_lt : σ < 1) :
    1 - 2 * m * (c₁ * σ / M) ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs
  obtain ⟨hlow, hhigh⟩ := hquad x hx y hy
  have hnorm_pos : 0 < ‖y - x‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hmM : m ≤ M := by nlinarith
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hterm_pos : 0 < 2 * m * (c₁ * σ / M) := by positivity
  have hmc : 2 * m * c₁ ≤ M := by nlinarith
  have hterm_lt : 2 * m * (c₁ * σ / M) < 1 := by
    have h1 : 2 * m * (c₁ * σ / M) = (2 * m * c₁) * σ / M := by ring
    rw [h1, div_lt_one hM]
    nlinarith
  exact ⟨sub_pos.mpr hterm_lt, sub_lt_self 1 hterm_pos⟩

end Papers.arxiv_2608_24766
