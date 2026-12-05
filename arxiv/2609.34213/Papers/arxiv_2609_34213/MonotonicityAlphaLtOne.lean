module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Shariat, Matt Hoogsteder-Riera, Marco
   Tomamichel, "Monotonicity of the Rényi channel capacity under non-signaling assisted channel
   simulation", arXiv:2609.34213 (v1), https://arxiv.org/abs/2609.34213. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RenyiCapacity.Minimax
public import Papers.arxiv_2609_34213.NonSignaling

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Monotonicity of Subcritical Rényi Capacity ($0 < \alpha < 1$)

Formalization of Lemma 2 in Section 3.2 of `arXiv:2609.34213`:
if a simulator channel $W'$ is non-signaling simulable from a base channel $W$, then for every
subcritical order $0 < \alpha < 1$,
$$R_\alpha(W') \le R_\alpha(W).$$

The proof follows the variational Legendre–Augustin argument of Section 3.2:
1. Introduce the exponentiated surrogate $S_\alpha(W) = \exp((\alpha - 1) R_\alpha(W))$, reversing
   the order ($R_\alpha(W') \le R_\alpha(W) \iff S_\alpha(W') \ge S_\alpha(W)$) since $\alpha < 1$.
2. Choose a subcritical Rényi center $\widetilde{Q} \in \mathrm{PMF}(Y)$ achieving
   $\min_{x \in X} \sum_y W(y \mid x)^\alpha \widetilde{Q}(y)^{1 - \alpha} = S_\alpha(W)$ via
   `InformationTheory.exists_renyiCenter_of_lt_one`, and push it forward through the forward
   marginal channel $F(y' \mid y)$ to $\widehat{Q}(y') = \sum_y F(y' \mid y) \widetilde{Q}(y)$.
3. For any fixed $x'^* \in X'$ and any strictly positive test function $f : Y' \to (0, \infty)$,
   define the conditional expectation test function
   $\widehat{f}_x(y) = \sum_{y'} (\Pi(x, y' \mid x'^*, y) / E(x \mid x'^*)) f(y')$ (or $1$ when
   $E(x \mid x'^*) = 0$), apply the subcritical Legendre representation
   `InformationTheory.rpow_eq_iInf_legendre_of_lt_one`, and apply Jensen's inequality to the
   convex power $t \mapsto t^\beta$ ($\beta = \alpha / (\alpha - 1) < 0$).
4. Optimize over $f > 0$ and take the minimum over $x'^* \in X'$ to obtain
   $S_\alpha(W) \le T \le S_\alpha(W')$.

## Main declarations

- `Papers.arxiv_2609_34213.subcriticalSurrogate`: exponentiated surrogate
  $S_\alpha(W) = \exp((\alpha - 1) R_\alpha(W))$.
- `Papers.arxiv_2609_34213.renyiCapacity_le_iff_subcriticalSurrogate_ge`: order-reversing
  reduction $R_\alpha(W') \le R_\alpha(W) \iff S_\alpha(W) \le S_\alpha(W')$ for $\alpha < 1$.
- `Papers.arxiv_2609_34213.subcriticalAugustin`: subcritical Augustin functional
  $\Psi_W(Q) = \inf_{x \in X} \sum_y W(y \mid x)^\alpha Q(y)^{1 - \alpha}$.
- `Papers.arxiv_2609_34213.pushforwardCenter`: pushforward output distribution
  $\widehat{Q}(y') = \sum_y F(y' \mid y) \widetilde{Q}(y)$.
- `Papers.arxiv_2609_34213.subcriticalLocalTestFn`: conditional-expectation test function
  $\widehat{f}_x(y)$ used in the subcritical Legendre–Jensen argument.
- `Papers.arxiv_2609_34213.renyiCapacity_le_of_nonSignalingSimulable_of_lt_one`:
  monotonicity $R_\alpha(W') \le R_\alpha(W)$ for all $0 < \alpha < 1$.

## Source correspondence

- `sec4alphalt1.tex` (Section 3.2):
  - `\label{lem:alphalt1}` (`\eqref{eq:lemma-alphalt1}`):
    `renyiCapacity_le_of_nonSignalingSimulable_of_lt_one`.
  - `\eqref{eq:surrogate-def-lt1}`, `\eqref{eq:reduction-lt1}`:
    `subcriticalSurrogate`, `renyiCapacity_le_iff_subcriticalSurrogate_ge`.
  - `\eqref{eq:augustin-functional-lt1}`: `subcriticalAugustin`.
  - `\eqref{eq:pushforward-lt1}`, `\eqref{eq:qhat-sum-lt1}`: `pushforwardCenter`,
    `pushforwardCenter_apply`, `toReal_pushforwardCenter_apply`.
  - `\eqref{eq:favg-lt1}`–`\eqref{eq:jensen-collapsed-lt1}`:
    `subcriticalLocalTestFn`, `subcriticalLocalTestFn_pos`, `subcriticalLocalTestFn_rpow_le`,
    `subcriticalLinearTerm_eq`, `subcriticalNonlinearTerm_le`.
  - `\eqref{eq:collapse-lt1}`–`\eqref{eq:monotonicity-chain-lt1}`:
    `subcriticalCenter_le_simulated_row`, `renyiCapacity_le_of_nonSignalingSimulable_of_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34213

private lemma box_eq_zero_of_backwardMarginal_eq_zero
    {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') {x : X} {x' : X'}
    (hE : B.backwardMarginal x' x = 0) (y : Y) (y' : Y') :
    B.box (x', y) (x, y') = 0 := by
  have hsum : ∑ y'' : Y', B.box (x', y) (x, y'') = 0 :=
    (B.sum_snd_box_eq_backwardMarginal x x' y).trans hE
  exact (Finset.sum_eq_zero_iff.1 hsum) y' (Finset.mem_univ y')

/-! ### Exponentiated surrogate and Augustin functional for $0 < \alpha < 1$ -/

section SubcriticalDefs

/-- Exponentiated surrogate $S_\alpha(W) = \exp((\alpha - 1) R_\alpha(W))$. -/
def subcriticalSurrogate {X Y : Type*} (α : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W)

/-- Definitional unfolding of `subcriticalSurrogate`. -/
lemma subcriticalSurrogate_def {X Y : Type*} (α : ℝ) (W : DiscreteChannel X Y) :
    subcriticalSurrogate α W = Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := rfl

/-- For $\alpha < 1$, comparing $R_\alpha$ is equivalent to comparing `subcriticalSurrogate` in
reverse order: $R_\alpha(W') \le R_\alpha(W) \iff S_\alpha(W) \le S_\alpha(W')$. -/
theorem renyiCapacity_le_iff_subcriticalSurrogate_ge {X Y X' Y' : Type*}
    {α : ℝ} (hα₁ : α < 1) (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) :
    renyiCapacity (ENNReal.ofReal α) W' ≤ renyiCapacity (ENNReal.ofReal α) W ↔
      subcriticalSurrogate α W ≤ subcriticalSurrogate α W' := by
  rw [subcriticalSurrogate_def, subcriticalSurrogate_def, Real.exp_le_exp]
  have hneg : α - 1 < 0 := sub_neg.2 hα₁
  have hpos : 0 < 1 - α := sub_pos.2 hα₁
  refine ⟨fun h ↦ mul_le_mul_of_nonpos_left h hneg.le, fun h ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h (inv_pos.2 hpos).le
  have hcancel : (1 - α)⁻¹ * (α - 1) = -1 := by
    have hne : 1 - α ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  rw [← mul_assoc, ← mul_assoc, hcancel] at hmul
  linarith

/-- Subcritical Augustin functional
$\Psi_W(Q) = \inf_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha Q(y)^{1 - \alpha}$. -/
def subcriticalAugustin {X Y : Type*} [Fintype Y]
    (α : ℝ) (W : DiscreteChannel X Y) (Q : PMF Y) : ℝ :=
  ⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (Q y).toReal ^ (1 - α)

/-- Definitional unfolding of `subcriticalAugustin`. -/
lemma subcriticalAugustin_def {X Y : Type*} [Fintype Y]
    (α : ℝ) (W : DiscreteChannel X Y) (Q : PMF Y) :
    subcriticalAugustin α W Q =
      ⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (Q y).toReal ^ (1 - α) := rfl

/-- Pushforward output distribution $\widehat{Q}(y') = \sum_{y \in Y} F(y' \mid y) \widetilde{Q}(y)$
obtained by passing a reference distribution $\widetilde{Q} \in \mathrm{PMF}(Y)$ through the
forward marginal channel $F = B.\mathrm{forwardMarginal}$ of a non-signaling box `B`. -/
def pushforwardCenter {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty X']
    (B : NonSignalingBox X Y X' Y') (Qtilde : PMF Y) : PMF Y' :=
  Qtilde.bind B.forwardMarginal

/-- Definitional unfolding of `pushforwardCenter`. -/
lemma pushforwardCenter_def {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty X']
    (B : NonSignalingBox X Y X' Y') (Qtilde : PMF Y) :
    pushforwardCenter B Qtilde = Qtilde.bind B.forwardMarginal := rfl

/-- Pointwise evaluation of `pushforwardCenter B Qtilde y'` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem pushforwardCenter_apply {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty X']
    (B : NonSignalingBox X Y X' Y') (Qtilde : PMF Y) (y' : Y') :
    pushforwardCenter B Qtilde y' = ∑ y : Y, Qtilde y * B.forwardMarginal y y' := by
  rw [pushforwardCenter_def, PMF.bind_apply, tsum_fintype]

/-- Real-valued pointwise probability `(pushforwardCenter B Qtilde y').toReal`. -/
theorem toReal_pushforwardCenter_apply {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty X']
    (B : NonSignalingBox X Y X' Y') (Qtilde : PMF Y) (y' : Y') :
    (pushforwardCenter B Qtilde y').toReal =
      ∑ y : Y, (Qtilde y).toReal * (B.forwardMarginal y y').toReal := by
  rw [pushforwardCenter_apply, ENNReal.toReal_sum fun y _ ↦
    ENNReal.mul_ne_top (Qtilde.apply_ne_top y) ((B.forwardMarginal y).apply_ne_top y')]
  exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul

end SubcriticalDefs

/-! ### Conditional-expectation test function and Legendre–Jensen inequalities -/

section SubcriticalTestFn

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]

/-- Conditional-expectation local test function
$\widehat{f}_x(y) = E(x \mid x'^*)^{-1} \sum_{y'} \Pi(x, y' \mid x'^*, y) f(y')$ when
$E(x \mid x'^*) > 0$, and $1$ when $E(x \mid x'^*) = 0$. -/
def subcriticalLocalTestFn (B : NonSignalingBox X Y X' Y') (x'star : X')
    (f : Y' → ℝ) (x : X) (y : Y) : ℝ :=
  if B.backwardMarginal x'star x = 0 then 1
  else (∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y') /
    (B.backwardMarginal x'star x).toReal

/-- Definitional unfolding of `subcriticalLocalTestFn`. -/
lemma subcriticalLocalTestFn_def (B : NonSignalingBox X Y X' Y') (x'star : X')
    (f : Y' → ℝ) (x : X) (y : Y) :
    subcriticalLocalTestFn B x'star f x y =
      if B.backwardMarginal x'star x = 0 then 1
      else (∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y') /
        (B.backwardMarginal x'star x).toReal := rfl

/-- Strict positivity of `subcriticalLocalTestFn B x'star f x y` whenever `f y' > 0` for all `y'`.
-/
theorem subcriticalLocalTestFn_pos (B : NonSignalingBox X Y X' Y') (x'star : X')
    {f : Y' → ℝ} (hf : ∀ y' : Y', 0 < f y') (x : X) (y : Y) :
    0 < subcriticalLocalTestFn B x'star f x y := by
  rw [subcriticalLocalTestFn_def]
  split_ifs with hE
  · exact zero_lt_one
  · have hEpos : 0 < (B.backwardMarginal x'star x).toReal :=
      ENNReal.toReal_pos hE ((B.backwardMarginal x'star).apply_ne_top x)
    have hsum_eq : ∑ y' : Y', (B.box (x'star, y) (x, y')).toReal =
        (B.backwardMarginal x'star x).toReal :=
      B.toReal_sum_snd_box_eq_backwardMarginal x x'star y
    have hex_pos : ∃ y'₀ : Y', 0 < (B.box (x'star, y) (x, y'₀)).toReal := by
      by_contra! hle
      have hsum_le : ∑ y' : Y', (B.box (x'star, y) (x, y')).toReal ≤ 0 :=
        Finset.sum_nonpos fun y' _ ↦ hle y'
      linarith
    obtain ⟨y'₀, hy'₀⟩ := hex_pos
    have hnum_pos : 0 < ∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y' :=
      (mul_pos hy'₀ (hf y'₀)).trans_le
        (Finset.single_le_sum
          (f := fun y' : Y' ↦ (B.box (x'star, y) (x, y')).toReal * f y')
          (fun y' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf y').le) (Finset.mem_univ y'₀))
    exact div_pos hnum_pos hEpos

/-- Convexity / Jensen inequality for negative powers $\beta < 0$ applied to the conditional
expectation $\widehat{f}_x(y)$ when $E(x \mid x'^*) \ne 0$:
$$\widehat{f}_x(y)^\beta \le
  \frac{1}{E(x \mid x'^*)} \sum_{y'}
    \Pi(x, y' \mid x'^*, y) f(y')^\beta.$$ -/
theorem subcriticalLocalTestFn_rpow_le (B : NonSignalingBox X Y X' Y') (x'star : X')
    {f : Y' → ℝ} (hf : ∀ y' : Y', 0 < f y') {β : ℝ} (hβ : β < 0)
    {x : X} (hE : B.backwardMarginal x'star x ≠ 0) (y : Y) :
    subcriticalLocalTestFn B x'star f x y ^ β ≤
      (∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y' ^ β) /
        (B.backwardMarginal x'star x).toReal := by
  have hEpos : 0 < (B.backwardMarginal x'star x).toReal :=
    ENNReal.toReal_pos hE ((B.backwardMarginal x'star).apply_ne_top x)
  let w : Y' → ℝ := fun y' ↦
    (B.box (x'star, y) (x, y')).toReal / (B.backwardMarginal x'star x).toReal
  have hw_nn : ∀ y' : Y', 0 ≤ w y' := fun y' ↦
    div_nonneg ENNReal.toReal_nonneg hEpos.le
  have hw_sum : ∑ y' : Y', w y' = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, B.toReal_sum_snd_box_eq_backwardMarginal, div_self hEpos.ne']
  set t₀ : ℝ := subcriticalLocalTestFn B x'star f x y
  have ht₀_pos : 0 < t₀ := subcriticalLocalTestFn_pos B x'star hf x y
  have ht₀_eq : ∑ y' : Y', w y' * f y' = t₀ := by
    dsimp [t₀, w]
    rw [subcriticalLocalTestFn_def, ite_eq_right_iff.2 fun h ↦ absurd h hE]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hr_gt_one : 1 < 1 - β := by linarith
  have hr_pos : 0 < 1 - β := zero_lt_one.trans hr_gt_one
  have htangent : ∀ y' : Y',
      t₀ ^ β + β * t₀ ^ (β - 1) * (f y' - t₀) ≤ f y' ^ β := by
    intro y'
    have ht_pos : 0 < f y' := hf y'
    have hratio_pos : 0 < f y' / t₀ := div_pos ht_pos ht₀_pos
    have hy := young_inequality_rpow hr_gt_one
      (Real.rpow_nonneg hratio_pos.le (β / (1 - β)))
      (Real.rpow_nonneg hratio_pos.le (-β / (1 - β)))
    have hmul_ab : (f y' / t₀) ^ (β / (1 - β)) * (f y' / t₀) ^ (-β / (1 - β)) = 1 := by
      rw [← Real.rpow_add hratio_pos,
        show β / (1 - β) + -β / (1 - β) = 0 by ring, Real.rpow_zero]
    have ha_pow : ((f y' / t₀) ^ (β / (1 - β))) ^ (1 - β) = f y' ^ β / t₀ ^ β := by
      rw [← Real.rpow_mul hratio_pos.le, div_mul_cancel₀ _ hr_pos.ne',
        Real.div_rpow ht_pos.le ht₀_pos.le]
    have hb_pow : ((f y' / t₀) ^ (-β / (1 - β))) ^ ((1 - β) / (1 - β - 1)) = f y' / t₀ := by
      rw [← Real.rpow_mul hratio_pos.le,
        show (-β / (1 - β)) * ((1 - β) / (1 - β - 1)) = 1 by
          have h1 : 1 - β ≠ 0 := hr_pos.ne'
          have h2 : 1 - β - 1 ≠ 0 := by linarith
          field_simp [h1, h2]
          ring,
        Real.rpow_one]
    rw [hmul_ab, ha_pow, hb_pow] at hy
    have hmul := mul_le_mul_of_nonneg_left hy
      (mul_pos hr_pos (Real.rpow_pos_of_pos ht₀_pos β)).le
    have hlhs : (1 - β) * t₀ ^ β * 1 = (1 - β) * t₀ ^ β := mul_one _
    have hrhs1 : (1 - β) * t₀ ^ β * (f y' ^ β / t₀ ^ β / (1 - β)) = f y' ^ β := by
      have ht0b_ne : t₀ ^ β ≠ 0 := (Real.rpow_pos_of_pos ht₀_pos β).ne'
      have h1b_ne : 1 - β ≠ 0 := hr_pos.ne'
      field_simp [ht0b_ne, h1b_ne]
    have hrhs2 : (1 - β) * t₀ ^ β * (f y' / t₀ / ((1 - β) / (1 - β - 1))) =
        -β * t₀ ^ (β - 1) * f y' := by
      have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
      have h1b_ne : 1 - β ≠ 0 := hr_pos.ne'
      have hsub : t₀ ^ (β - 1) = t₀ ^ β / t₀ := by
        rw [Real.rpow_sub ht₀_pos, Real.rpow_one]
      rw [hsub]
      field_simp [ht₀_ne, h1b_ne]
      ring
    rw [hlhs, mul_add, hrhs1, hrhs2] at hmul
    set u : ℝ := t₀ ^ (β - 1)
    have hut : u * t₀ = t₀ ^ β := by
      dsimp [u]
      rw [← Real.rpow_add_one ht₀_pos.ne', sub_add_cancel]
    calc t₀ ^ β + β * u * (f y' - t₀)
        = (1 - β) * t₀ ^ β - (-β * u * f y') := by
            calc t₀ ^ β + β * u * (f y' - t₀)
                = t₀ ^ β + β * u * f y' - β * (u * t₀) := by ring
              _ = t₀ ^ β + β * u * f y' - β * t₀ ^ β := by rw [hut]
              _ = (1 - β) * t₀ ^ β - (-β * u * f y') := by ring
      _ ≤ f y' ^ β := by linarith
  have hsum_le : ∑ y' : Y', w y' * (t₀ ^ β + β * t₀ ^ (β - 1) * (f y' - t₀)) ≤
      ∑ y' : Y', w y' * f y' ^ β :=
    Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (htangent y') (hw_nn y')
  have hlhs_sum : ∑ y' : Y', w y' * (t₀ ^ β + β * t₀ ^ (β - 1) * (f y' - t₀)) = t₀ ^ β := by
    have hterm : ∀ y' : Y',
        w y' * (t₀ ^ β + β * t₀ ^ (β - 1) * (f y' - t₀)) =
          w y' * t₀ ^ β + β * t₀ ^ (β - 1) * (w y' * f y' - w y' * t₀) := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw_sum, one_mul, ht₀_eq, sub_self, mul_zero, add_zero]
  have hrhs_sum : ∑ y' : Y', w y' * f y' ^ β =
      (∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y' ^ β) /
        (B.backwardMarginal x'star x).toReal := by
    dsimp [w]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hlhs_sum, hrhs_sum] at hsum_le
  exact hsum_le

/-- Linear term identity (`\eqref{eq:linear-term-lt1}`):
$$\sum_{x \in X} E(x \mid x'^*) \sum_{y \in Y} W(y \mid x)\, \widehat{f}_x(y) =
  \sum_{y' \in Y'} f(y')\, W'(y' \mid x'^*).$$ -/
theorem subcriticalLinearTerm_eq (B : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) (x'star : X') (f : Y' → ℝ) :
    (∑ x : X, (B.backwardMarginal x'star x).toReal *
      ∑ y : Y, (W x y).toReal * subcriticalLocalTestFn B x'star f x y) =
      ∑ y' : Y', f y' * (B.simulatedChannel W x'star y').toReal := by
  have hterm : ∀ x : X,
      (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal * subcriticalLocalTestFn B x'star f x y =
      ∑ y : Y, ∑ y' : Y', (W x y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y') := by
    intro x
    by_cases hE : B.backwardMarginal x'star x = 0
    · rw [hE, ENNReal.toReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
      rw [box_eq_zero_of_backwardMarginal_eq_zero B hE y y', ENNReal.toReal_zero, zero_mul,
        mul_zero]
    · have hEpos : 0 < (B.backwardMarginal x'star x).toReal :=
        ENNReal.toReal_pos hE ((B.backwardMarginal x'star).apply_ne_top x)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [subcriticalLocalTestFn_def, ite_eq_right_iff.2 fun h ↦ absurd h hE]
      calc (B.backwardMarginal x'star x).toReal *
            ((W x y).toReal *
              ((∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y') /
                (B.backwardMarginal x'star x).toReal))
          = (W x y).toReal *
              ((B.backwardMarginal x'star x).toReal *
                ((∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y') /
                  (B.backwardMarginal x'star x).toReal)) := by ring
        _ = (W x y).toReal * ∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y' := by
              rw [mul_div_cancel₀ _ hEpos.ne']
        _ = ∑ y' : Y', (W x y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y') :=
              Finset.mul_sum _ _ _
  simp_rw [hterm]
  have hreord : (∑ x : X, ∑ y : Y, ∑ y' : Y',
      (W x y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y')) =
      ∑ y : Y, ∑ y' : Y', ∑ x : X,
        f y' * ((B.box (x'star, y) (x, y')).toReal * (W x y).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hreord, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [Finset.sum_comm, B.toReal_simulatedChannel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

/-- Nonlinear term bound (`\eqref{eq:jensen-collapsed-lt1}`):
$$\sum_{x \in X} E(x \mid x'^*) \sum_{y \in Y} \widetilde{Q}(y)\, \widehat{f}_x(y)^\beta \le
  \sum_{y' \in Y'} f(y')^\beta\, \widehat{Q}(y').$$ -/
theorem subcriticalNonlinearTerm_le (B : NonSignalingBox X Y X' Y') [Nonempty X']
    (Qtilde : PMF Y) (x'star : X') {f : Y' → ℝ} (hf : ∀ y' : Y', 0 < f y')
    {β : ℝ} (hβ : β < 0) :
    (∑ x : X, (B.backwardMarginal x'star x).toReal *
      ∑ y : Y, (Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β) ≤
      ∑ y' : Y', f y' ^ β * (pushforwardCenter B Qtilde y').toReal := by
  have hterm : ∀ x : X,
      (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β ≤
      ∑ y : Y, ∑ y' : Y',
        (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β) := by
    intro x
    by_cases hE : B.backwardMarginal x'star x = 0
    · rw [hE, ENNReal.toReal_zero, zero_mul]
      have hrhs0 : ∑ y : Y, ∑ y' : Y',
          (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun y' _ ↦ by
          rw [box_eq_zero_of_backwardMarginal_eq_zero B hE y y', ENNReal.toReal_zero, zero_mul,
            mul_zero]
      exact hrhs0.ge
    · have hEpos : 0 < (B.backwardMarginal x'star x).toReal :=
        ENNReal.toReal_pos hE ((B.backwardMarginal x'star).apply_ne_top x)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hj := subcriticalLocalTestFn_rpow_le B x'star hf hβ hE y
      calc (B.backwardMarginal x'star x).toReal *
            ((Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β)
          = (Qtilde y).toReal *
              ((B.backwardMarginal x'star x).toReal *
                subcriticalLocalTestFn B x'star f x y ^ β) := by ring
        _ ≤ (Qtilde y).toReal *
              ((B.backwardMarginal x'star x).toReal *
                ((∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y' ^ β) /
                  (B.backwardMarginal x'star x).toReal)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hj hEpos.le) ENNReal.toReal_nonneg
        _ = (Qtilde y).toReal * ∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y' ^ β := by
              rw [mul_div_cancel₀ _ hEpos.ne']
        _ = ∑ y' : Y', (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β) :=
              Finset.mul_sum _ _ _
  have hreord : (∑ x : X, ∑ y : Y, ∑ y' : Y',
      (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β)) =
      ∑ y' : Y', ∑ y : Y,
        (Qtilde y).toReal * f y' ^ β * ∑ x : X, (B.box (x'star, y) (x, y')).toReal := by
    rw [Finset.sum_comm (f := fun (x : X) (y : Y) ↦
      ∑ y' : Y', (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β))]
    have hinner : ∀ y : Y,
        (∑ x : X, ∑ y' : Y', (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β)) =
        ∑ y' : Y', (Qtilde y).toReal * f y' ^ β * ∑ x : X, (B.box (x'star, y) (x, y')).toReal := by
      intro y
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℝ) rfl fun y' _ ↦ ?_
      rw [Finset.mul_sum Finset.univ _ _]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hinner]
    exact Finset.sum_comm
  calc (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β)
      ≤ ∑ x : X, ∑ y : Y, ∑ y' : Y',
          (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β) :=
          Finset.sum_le_sum fun x _ ↦ hterm x
    _ = ∑ y' : Y', ∑ y : Y,
          (Qtilde y).toReal * f y' ^ β * ∑ x : X, (B.box (x'star, y) (x, y')).toReal := hreord
    _ = ∑ y' : Y', f y' ^ β * (pushforwardCenter B Qtilde y').toReal := by
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [toReal_pushforwardCenter_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [B.toReal_sum_fst_box_eq_forwardMarginal]
          ring

/-- Pointwise row comparison (`\eqref{eq:infimum-taken-lt1}`–`\eqref{eq:final-bound-lt1}`) for
$0 < \alpha < 1$: for any `Qtilde : PMF Y` and `x'star : X'`,
$$\inf_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha \widetilde{Q}(y)^{1 - \alpha} \le
  \sum_{y' \in Y'} W'(y' \mid x'^*)^\alpha \widehat{Q}(y')^{1 - \alpha}.$$ -/
theorem subcriticalCenter_le_simulated_row (B : NonSignalingBox X Y X' Y')
    [Nonempty X']
    (W : DiscreteChannel X Y) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (Qtilde : PMF Y) (x'star : X') :
    (⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) ≤
      ∑ y' : Y', (B.simulatedChannel W x'star y').toReal ^ α *
        (pushforwardCenter B Qtilde y').toReal ^ (1 - α) := by
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα₁
  set β : ℝ := α / (α - 1)
  have hβ_neg : β < 0 := div_neg_of_pos_of_neg hα₀ (sub_neg.2 hα₁)
  have hinv_β : -(1 / β) = (1 - α) / α := by
    have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
    have hα_ne : α ≠ 0 := hα₀.ne'
    dsimp [β]
    field_simp [hα1_ne, hα_ne]
    ring
  have hmain_f : ∀ (f : Y' → ℝ), (∀ y', 0 < f y') →
      (1 / α) * (∑ x : X, (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) ≤
      ∑ y' : Y', ((B.simulatedChannel W x'star y').toReal * f y' -
        (1 / β) * ((pushforwardCenter B Qtilde y').toReal * f y' ^ β)) := by
    intro f hf
    have hleg_xy : ∀ x : X, ∀ y : Y,
        (1 / α) * ((W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) ≤
          (W x y).toReal * subcriticalLocalTestFn B x'star f x y -
            (1 / β) * ((Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β) := by
      intro x y
      set fhat : ℝ := subcriticalLocalTestFn B x'star f x y
      have hfhat_pos : 0 < fhat := subcriticalLocalTestFn_pos B x'star hf x y
      rcases eq_or_ne (Qtilde y) 0 with hq0 | hqne
      · rw [hq0, ENNReal.toReal_zero, Real.zero_rpow h1α_pos.ne', mul_zero, mul_zero, zero_mul,
          mul_zero, sub_zero]
        exact mul_nonneg ENNReal.toReal_nonneg hfhat_pos.le
      · have hqpos : 0 < (Qtilde y).toReal := ENNReal.toReal_pos hqne (Qtilde.apply_ne_top y)
        let c : {c : ℝ // 0 < c} := ⟨fhat⁻¹, inv_pos.2 hfhat_pos⟩
        have hleg := (rpow_eq_iInf_legendre_of_lt_one (a := (W x y).toReal / (Qtilde y).toReal)
          hα₀ hα₁ (div_nonneg ENNReal.toReal_nonneg hqpos.le)).trans_le
          (ciInf_le ⟨0, by rintro _ ⟨⟨c', hc'⟩, rfl⟩; positivity⟩ c)
        have hc_inv : c.1⁻¹ = fhat := inv_inv fhat
        have hc_pow : c.1 ^ (α / (1 - α)) = fhat ^ β := by
          dsimp [c]
          rw [← Real.rpow_neg_one, ← Real.rpow_mul hfhat_pos.le]
          congr 1
          have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
          have h1α_ne : 1 - α ≠ 0 := h1α_pos.ne'
          dsimp [β]
          field_simp [hα1_ne, h1α_ne]
          ring
        rw [hc_inv, hc_pow] at hleg
        have hmul := mul_le_mul_of_nonneg_left hleg hqpos.le
        have hlhs : (Qtilde y).toReal * ((W x y).toReal / (Qtilde y).toReal) ^ α =
            (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α) := by
          rw [Real.div_rpow ENNReal.toReal_nonneg hqpos.le,
            mul_div_assoc', mul_comm ((Qtilde y).toReal),
            div_eq_mul_inv, ← Real.rpow_neg hqpos.le, mul_assoc,
            ← Real.rpow_one_add' hqpos.le h1α_pos.ne',
            show (1 : ℝ) + -α = 1 - α by ring]
        have hrhs : (Qtilde y).toReal *
            (α * fhat * ((W x y).toReal / (Qtilde y).toReal) + (1 - α) * fhat ^ β) =
            α * ((W x y).toReal * fhat +
              ((1 - α) / α) * ((Qtilde y).toReal * fhat ^ β)) := by
          have h1 : (Qtilde y).toReal * (α * fhat * ((W x y).toReal / (Qtilde y).toReal)) =
              α * ((W x y).toReal * fhat) := by
            calc (Qtilde y).toReal * (α * fhat * ((W x y).toReal / (Qtilde y).toReal))
                = α * fhat * ((Qtilde y).toReal * ((W x y).toReal / (Qtilde y).toReal)) := by ring
              _ = α * fhat * (W x y).toReal := by rw [mul_div_cancel₀ _ hqpos.ne']
              _ = α * ((W x y).toReal * fhat) := by ring
          have h2 : (Qtilde y).toReal * ((1 - α) * fhat ^ β) =
              α * (((1 - α) / α) * ((Qtilde y).toReal * fhat ^ β)) := by
            have hcancel : α * ((1 - α) / α) = 1 - α := mul_div_cancel₀ _ hα₀.ne'
            calc (Qtilde y).toReal * ((1 - α) * fhat ^ β)
                = (1 - α) * ((Qtilde y).toReal * fhat ^ β) := by ring
              _ = (α * ((1 - α) / α)) * ((Qtilde y).toReal * fhat ^ β) := by rw [hcancel]
              _ = α * (((1 - α) / α) * ((Qtilde y).toReal * fhat ^ β)) := by ring
          rw [mul_add, h1, h2, mul_add]
        rw [hlhs, hrhs] at hmul
        have hdiv := mul_le_mul_of_nonneg_left hmul (inv_pos.2 hα₀).le
        rw [← mul_assoc α⁻¹ α, inv_mul_cancel₀ hα₀.ne', one_mul, ← one_div] at hdiv
        rw [show (W x y).toReal * fhat - 1 / β * ((Qtilde y).toReal * fhat ^ β) =
          (W x y).toReal * fhat + -(1 / β) * ((Qtilde y).toReal * fhat ^ β) by ring, hinv_β]
        exact hdiv
    have hsum_xy : (1 / α) * (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) ≤
        (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (W x y).toReal * subcriticalLocalTestFn B x'star f x y) -
        (1 / β) * (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β) := by
      rw [Finset.mul_sum]
      have hsub_eq :
          (∑ x : X, (B.backwardMarginal x'star x).toReal *
            ∑ y : Y, (W x y).toReal * subcriticalLocalTestFn B x'star f x y) -
          (1 / β) * (∑ x : X, (B.backwardMarginal x'star x).toReal *
            ∑ y : Y, (Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β) =
          ∑ x : X, (B.backwardMarginal x'star x).toReal *
            ∑ y : Y, ((W x y).toReal * subcriticalLocalTestFn B x'star f x y -
              (1 / β) * ((Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        calc (B.backwardMarginal x'star x).toReal *
              (∑ y : Y, (W x y).toReal * subcriticalLocalTestFn B x'star f x y) -
            (1 / β) * ((B.backwardMarginal x'star x).toReal *
              ∑ y : Y, (Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β)
            = (∑ y : Y, (B.backwardMarginal x'star x).toReal *
                ((W x y).toReal * subcriticalLocalTestFn B x'star f x y)) -
              (∑ y : Y, (B.backwardMarginal x'star x).toReal *
                ((1 / β) * ((Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β))) := by
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ = ∑ y : Y, (B.backwardMarginal x'star x).toReal *
                ((W x y).toReal * subcriticalLocalTestFn B x'star f x y -
                  (1 / β) * ((Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β)) := by
                  rw [← Finset.sum_sub_distrib]
                  simp_rw [← mul_sub]
          _ = (B.backwardMarginal x'star x).toReal *
                ∑ y : Y, ((W x y).toReal * subcriticalLocalTestFn B x'star f x y -
                  (1 / β) * ((Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β)) :=
                  (Finset.mul_sum _ _ _).symm
      rw [hsub_eq]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      calc 1 / α * (B.backwardMarginal x'star x).toReal *
            ((W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α))
          = (B.backwardMarginal x'star x).toReal *
              ((1 / α) * ((W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α))) := by ring
        _ ≤ (B.backwardMarginal x'star x).toReal *
              ((W x y).toReal * subcriticalLocalTestFn B x'star f x y -
                (1 / β) * ((Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β)) :=
              mul_le_mul_of_nonneg_left (hleg_xy x y) ENNReal.toReal_nonneg
    have hnonlin := subcriticalNonlinearTerm_le B Qtilde x'star hf hβ_neg
    have hneg_inv_β_pos : 0 < -(1 / β) := by
      rw [hinv_β]
      exact div_pos h1α_pos hα₀
    have hcomb :
        (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (W x y).toReal * subcriticalLocalTestFn B x'star f x y) -
        (1 / β) * (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (Qtilde y).toReal * subcriticalLocalTestFn B x'star f x y ^ β) ≤
        ∑ y' : Y', ((B.simulatedChannel W x'star y').toReal * f y' -
          (1 / β) * ((pushforwardCenter B Qtilde y').toReal * f y' ^ β)) := by
      rw [subcriticalLinearTerm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcomm_w : (∑ y' : Y', f y' * (B.simulatedChannel W x'star y').toReal) =
          ∑ y' : Y', (B.simulatedChannel W x'star y').toReal * f y' :=
        Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
      have hcomm_q : (∑ y' : Y', f y' ^ β * (pushforwardCenter B Qtilde y').toReal) =
          ∑ y' : Y', (pushforwardCenter B Qtilde y').toReal * f y' ^ β :=
        Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
      rw [hcomm_w]
      rw [hcomm_q] at hnonlin
      have hsub := mul_le_mul_of_nonneg_left hnonlin hneg_inv_β_pos.le
      linarith
    exact hsum_xy.trans hcomb
  have havg_le_sum :
      (∑ x : X, (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) ≤
      ∑ y' : Y', (B.simulatedChannel W x'star y').toReal ^ α *
        (pushforwardCenter B Qtilde y').toReal ^ (1 - α) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let _ : Nonempty Y' := (B.simulatedChannel W x'star).support_nonempty.nonempty
    let N : ℝ := Fintype.card Y'
    have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
    let δ : ℝ := ε / (2 * α * N)
    have hδ_pos : 0 < δ := by positivity
    let f : Y' → ℝ := fun y' ↦
      if pushforwardCenter B Qtilde y' = 0 then
        δ / ((B.simulatedChannel W x'star y').toReal + 1)
      else if B.simulatedChannel W x'star y' = 0 then
        (δ / (((1 - α) / α) * (pushforwardCenter B Qtilde y').toReal)) ^ β⁻¹
      else
        ((B.simulatedChannel W x'star y').toReal /
          (pushforwardCenter B Qtilde y').toReal) ^ (α - 1) + δ
    have hf_pos : ∀ y' : Y', 0 < f y' := by
      intro y'
      dsimp only [f]
      by_cases hq : pushforwardCenter B Qtilde y' = 0
      · rw [ite_eq_left hq]
        exact div_pos hδ_pos (by positivity)
      · rw [ite_eq_right hq]
        by_cases hw : B.simulatedChannel W x'star y' = 0
        · rw [ite_eq_left hw]
          have hqpos : 0 < (pushforwardCenter B Qtilde y').toReal :=
            ENNReal.toReal_pos hq ((pushforwardCenter B Qtilde).apply_ne_top y')
          exact Real.rpow_pos_of_pos (by positivity) _
        · rw [ite_eq_right hw]
          exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by positivity) _) hδ_pos
    have hterm_y' : ∀ y' : Y',
        (B.simulatedChannel W x'star y').toReal * f y' -
          (1 / β) * ((pushforwardCenter B Qtilde y').toReal * f y' ^ β) ≤
        (1 / α) * ((B.simulatedChannel W x'star y').toReal ^ α *
          (pushforwardCenter B Qtilde y').toReal ^ (1 - α)) + δ := by
      intro y'
      set w' : ℝ := (B.simulatedChannel W x'star y').toReal
      set q' : ℝ := (pushforwardCenter B Qtilde y').toReal
      by_cases hq : pushforwardCenter B Qtilde y' = 0
      · have hfy' : f y' = δ / (w' + 1) := by
          dsimp only [f, w']
          rw [ite_eq_left hq]
        have hq0 : q' = 0 := by simp [q', hq]
        rw [hfy', hq0, Real.zero_rpow h1α_pos.ne', mul_zero, mul_zero, zero_mul, mul_zero, sub_zero,
          zero_add]
        have hle1 : w' / (w' + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        calc w' * (δ / (w' + 1)) = δ * (w' / (w' + 1)) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hle1 hδ_pos.le
          _ = δ := mul_one δ
      · by_cases hw : B.simulatedChannel W x'star y' = 0
        · have hw0 : w' = 0 := by simp [w', hw]
          have hqpos : 0 < q' :=
            ENNReal.toReal_pos hq ((pushforwardCenter B Qtilde).apply_ne_top y')
          set r₀ : ℝ := δ / (((1 - α) / α) * q')
          have hfy' : f y' = r₀ ^ β⁻¹ := by
            dsimp only [f, q', r₀]
            rw [ite_eq_right hq, ite_eq_left hw]
          have hr₀_pos : 0 < r₀ := by positivity
          have hr₀_pow : (r₀ ^ β⁻¹) ^ β = r₀ := by
            rw [← Real.rpow_mul hr₀_pos.le, inv_mul_cancel₀ hβ_neg.ne, Real.rpow_one]
          rw [hfy', hw0, zero_mul, zero_sub, hr₀_pow, Real.zero_rpow hα₀.ne', zero_mul, mul_zero,
            zero_add]
          have hval : -(1 / β * (q' * r₀)) = δ := by
            have h1 : -(1 / β * (q' * r₀)) = (-(1 / β)) * q' * r₀ := by ring
            rw [h1, hinv_β]
            dsimp [r₀]
            have hne : ((1 - α) / α) * q' ≠ 0 := by positivity
            field_simp [hne]
          exact hval.le
        · have hfy' : f y' = (w' / q') ^ (α - 1) + δ := by
            dsimp only [f, w', q']
            rw [ite_eq_right hq, ite_eq_right hw]
          rw [hfy']
          have hqpos : 0 < q' :=
            ENNReal.toReal_pos hq ((pushforwardCenter B Qtilde).apply_ne_top y')
          have hwpos : 0 < w' :=
            ENNReal.toReal_pos hw ((B.simulatedChannel W x'star).apply_ne_top y')
          set c : ℝ := (w' / q') ^ (α - 1) + δ
          have hc_pos : 0 < c :=
            add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by positivity) _) hδ_pos
          have hc_rpow_le : c ^ β ≤ ((w' / q') ^ (α - 1)) ^ β :=
            Real.rpow_le_rpow_of_nonpos
              (Real.rpow_pos_of_pos (div_pos hwpos hqpos) _) (by linarith [hδ_pos]) hβ_neg.le
          have hneg_inv_β : -(1 / β) = (1 - α) / α := hinv_β
          have hsub_le : w' * c - (1 / β) * (q' * c ^ β) ≤
              w' * ((w' / q') ^ (α - 1) + δ) -
                (1 / β) * (q' * ((w' / q') ^ (α - 1)) ^ β) := by
            have hmul_c : -(1 / β) * (q' * c ^ β) ≤
                -(1 / β) * (q' * ((w' / q') ^ (α - 1)) ^ β) := by
              rw [hneg_inv_β]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hc_rpow_le hqpos.le) (div_pos h1α_pos hα₀).le
            linarith
          have hexact : w' * (w' / q') ^ (α - 1) - (1 / β) * (q' * ((w' / q') ^ (α - 1)) ^ β) =
              (1 / α) * (w' ^ α * q' ^ (1 - α)) := by
            rcases eq_or_ne w' 0 with hw0 | hwne
            · rw [hw0, zero_div, Real.zero_rpow (sub_ne_zero.2 hα₁.ne),
                Real.zero_rpow hβ_neg.ne, Real.zero_rpow hα₀.ne']
              ring
            · have hwpos : 0 < w' := lt_of_le_of_ne ENNReal.toReal_nonneg hwne.symm
              have hratio_pos : 0 < w' / q' := div_pos hwpos hqpos
              have hterm1 : w' * (w' / q') ^ (α - 1) = w' ^ α * q' ^ (1 - α) := by
                rw [Real.div_rpow hwpos.le hqpos.le, mul_div_assoc',
                  ← Real.rpow_one_add' hwpos.le (by linarith : (1 : ℝ) + (α - 1) ≠ 0),
                  add_sub_cancel, div_eq_mul_inv, ← Real.rpow_neg hqpos.le, neg_sub]
              have hterm2 : q' * ((w' / q') ^ (α - 1)) ^ β = w' ^ α * q' ^ (1 - α) := by
                have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
                rw [← Real.rpow_mul hratio_pos.le,
                  show (α - 1) * β = α by dsimp [β]; field_simp [hα1_ne],
                  Real.div_rpow hwpos.le hqpos.le, mul_div_left_comm,
                  div_eq_mul_inv, ← Real.rpow_neg hqpos.le,
                  ← Real.rpow_one_add' hqpos.le h1α_pos.ne',
                  show (1 : ℝ) + -α = 1 - α by ring]
              rw [hterm1, hterm2]
              have hcoeff : (1 : ℝ) - (1 / β) = 1 / α := by
                have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
                have hα_ne : α ≠ 0 := hα₀.ne'
                dsimp [β]
                field_simp [hα1_ne, hα_ne]
                ring
              calc w' ^ α * q' ^ (1 - α) - (1 / β) * (w' ^ α * q' ^ (1 - α))
                  = (1 - (1 / β)) * (w' ^ α * q' ^ (1 - α)) := by ring
                _ = (1 / α) * (w' ^ α * q' ^ (1 - α)) := by rw [hcoeff]
          have hw'_le_one : w' ≤ 1 :=
            ENNReal.toReal_mono ENNReal.one_ne_top ((B.simulatedChannel W x'star).coe_le_one y')
          have hw'δ : w' * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hw'_le_one
          calc w' * c - (1 / β) * (q' * c ^ β)
              ≤ w' * ((w' / q') ^ (α - 1) + δ) -
                  (1 / β) * (q' * ((w' / q') ^ (α - 1)) ^ β) := hsub_le
            _ = (w' * (w' / q') ^ (α - 1) -
                  (1 / β) * (q' * ((w' / q') ^ (α - 1)) ^ β)) + w' * δ := by ring
            _ ≤ (1 / α) * (w' ^ α * q' ^ (1 - α)) + δ := by linarith [hexact, hw'δ]
    have hstep := (hmain_f f hf_pos).trans
      ((Finset.sum_le_sum fun y' _ ↦ hterm_y' y').trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]))
    have hmul_α := mul_le_mul_of_nonneg_left hstep hα₀.le
    rw [← mul_assoc, mul_one_div_cancel hα₀.ne', one_mul, mul_add, ← mul_assoc,
      mul_one_div_cancel hα₀.ne', one_mul] at hmul_α
    have hNδ : α * (N * δ) = ε / 2 := by
      dsimp [δ]
      field_simp
    linarith
  have hbdd : BddBelow (Set.range fun x : X ↦
      ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) :=
    Set.Finite.bddBelow (Set.finite_range _)
  have hinf_le_avg :
      (⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) ≤
      ∑ x : X, (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α) := by
    calc (⨅ x : X, ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α))
        = ∑ x : X, (B.backwardMarginal x'star x).toReal *
            (⨅ x₀ : X, ∑ y : Y, (W x₀ y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) := by
            rw [← Finset.sum_mul, (B.backwardMarginal x'star).sum_toReal_eq_one, one_mul]
      _ ≤ ∑ x : X, (B.backwardMarginal x'star x).toReal *
            ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (ciInf_le hbdd x) ENNReal.toReal_nonneg
  exact hinf_le_avg.trans havg_le_sum

end SubcriticalTestFn

section SubcriticalMain

/-- **Monotonicity of subcritical Rényi channel capacity ($0 < \alpha < 1$)**
(Lemma 2): if `W'` is non-signaling simulable from `W`, then
$$R_\alpha(W') \le R_\alpha(W).$$ -/
theorem renyiCapacity_le_of_nonSignalingSimulable_of_lt_one {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    renyiCapacity (ENNReal.ofReal α) W' ≤ renyiCapacity (ENNReal.ofReal α) W := by
  rcases isEmpty_or_nonempty X' with hEmpty' | hNonempty'
  · rw [renyiCapacity_eq_zero_of_isEmpty]
    exact renyiCapacity_nonneg _ W
  · obtain ⟨B, rfl⟩ := h
    let _ : Nonempty X := (B.backwardMarginal (Classical.arbitrary X')).support_nonempty.nonempty
    rw [renyiCapacity_le_iff_subcriticalSurrogate_ge hα₁]
    obtain ⟨Qtilde, _, hQtilde⟩ := exists_renyiCenter_of_lt_one hα₀ hα₁ W
    let Qhat : PMF Y' := pushforwardCenter B Qtilde
    have hT_ge : subcriticalSurrogate α W ≤
        ⨅ x' : X', ∑ y' : Y', (B.simulatedChannel W x' y').toReal ^ α *
          (Qhat y').toReal ^ (1 - α) := by
      rw [subcriticalSurrogate_def, ← hQtilde]
      exact le_ciInf fun x' ↦ subcriticalCenter_le_simulated_row B W hα₀ hα₁ Qtilde x'
    have hbdd_q : BddAbove (Set.range fun Q : PMF Y' ↦
        ⨅ x' : X', ∑ y' : Y', (B.simulatedChannel W x' y').toReal ^ α *
          (Q y').toReal ^ (1 - α)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨Q, rfl⟩
      have hbdd_x' : BddBelow (Set.range fun x' : X' ↦
          ∑ y' : Y', (B.simulatedChannel W x' y').toReal ^ α * (Q y').toReal ^ (1 - α)) :=
        Set.Finite.bddBelow (Set.finite_range _)
      refine (ciInf_le hbdd_x' (Classical.arbitrary X')).trans ?_
      calc ∑ y' : Y', (B.simulatedChannel W (Classical.arbitrary X') y').toReal ^ α *
              (Q y').toReal ^ (1 - α)
          ≤ ∑ y' : Y', (α * (B.simulatedChannel W (Classical.arbitrary X') y').toReal +
              (1 - α) * (Q y').toReal) :=
              Finset.sum_le_sum fun y' _ ↦
                Real.geom_mean_le_arith_mean2_weighted hα₀.le (sub_pos.2 hα₁).le
                  ENNReal.toReal_nonneg ENNReal.toReal_nonneg (add_sub_cancel α 1)
        _ = α * (∑ y' : Y', (B.simulatedChannel W (Classical.arbitrary X') y').toReal) +
              (1 - α) * (∑ y' : Y', (Q y').toReal) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by
              rw [(B.simulatedChannel W (Classical.arbitrary X')).sum_toReal_eq_one,
                Q.sum_toReal_eq_one]
              ring
    have hS'_ge :
        (⨅ x' : X', ∑ y' : Y', (B.simulatedChannel W x' y').toReal ^ α *
          (Qhat y').toReal ^ (1 - α)) ≤
        subcriticalSurrogate α (B.simulatedChannel W) := by
      rw [subcriticalSurrogate_def, exp_sub_one_mul_renyiCapacity_eq_iSup_iInf hα₀ hα₁]
      exact le_ciSup hbdd_q Qhat
    exact hT_ge.trans hS'_ge

end SubcriticalMain

end Papers.arxiv_2609_34213

end
