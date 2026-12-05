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
public import PaperLib.InformationTheory.RenyiCapacity.Variational
public import Papers.arxiv_2609_34213.MonotonicityAlphaLtOne
public import Papers.arxiv_2609_34213.NonSignaling

/-!
# Monotonicity of Rényi Channel Capacity for $\alpha > 1$

Formalization of Section 3.3 (`sec5alphagt1.tex`): Lemma 3, proving $R_\alpha(W') \le R_\alpha(W)$
for all $1 < \alpha < \infty$ when $W'$ is non-signaling simulable from $W$.

## Main declarations

- `Papers.arxiv_2609_34213.supercriticalSurrogate`: the exponentiated surrogate
  $S_\alpha(W) = \exp((\alpha - 1) R_\alpha(W))$ (`\eqref{eq:surrogate-def}`).
- `Papers.arxiv_2609_34213.supercriticalAugustin`: the inner supremum functional
  $\Phi_W(Q) = \max_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha Q(y)^{1 - \alpha}$
  (`\eqref{eq:augustin-functional-def}`).
- `Papers.arxiv_2609_34213.pushforwardCenter_pos_of_simulatedChannel_pos`: support inclusion
  $W'(y' \mid x') > 0 \implies \widehat{Q}(y') > 0$
  (`\eqref{eq:support-sim-expand}`–`\eqref{eq:qhat-support}`).
- `Papers.arxiv_2609_34213.supercriticalLocalTestFn`,
  `Papers.arxiv_2609_34213.supercriticalLocalTestFn_rpow_le`: conditional test function
  $\widehat{f}_x(y)$ (`\eqref{eq:favg}`) and Jensen bound for $\beta = \alpha/(\alpha - 1) > 1$
  (`\eqref{eq:jensen-ineq}`).
- `Papers.arxiv_2609_34213.supercriticalSimulatedRow_le_center`: row comparison
  $\sum_{y'} W'(y' \mid x'^*)^\alpha \widehat{Q}(y')^{1 - \alpha} \le \Phi_W(\widetilde{Q})$
  (`\eqref{eq:collapse}`–`\eqref{eq:final-bound}`).
- `renyiCapacity_le_of_nonSignalingSimulable_of_one_lt`: Lemma 3, $R_\alpha(W') \le R_\alpha(W)$
  for $1 < \alpha < \infty$.

## Source correspondence

- `sec5alphagt1.tex` (Section 3.3):
  - `\eqref{eq:surrogate-def}`–`\eqref{eq:surrogate-gt1}`: `supercriticalSurrogate`,
    `renyiCapacity_le_iff_supercriticalSurrogate_le`.
  - `\eqref{eq:augustin-functional-def}`: `supercriticalAugustin`.
  - `\eqref{eq:pushforward-gt1}`–`\eqref{eq:qhat-support}`:
    `pushforwardCenter_pos_of_simulatedChannel_pos`.
  - `\eqref{eq:favg}`–`\eqref{eq:jensen-collapsed}`: `supercriticalLocalTestFn`,
    `supercriticalLocalTestFn_rpow_le`, `supercriticalLinearTerm_eq`,
    `supercriticalNonlinearTerm_le`.
  - `\eqref{eq:collapse}`–`\eqref{eq:monotonicity-chain}` and Lemma 3:
    `supercriticalSimulatedRow_le_center`, `renyiCapacity_le_of_nonSignalingSimulable_of_one_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34213

/-! ### Supercritical surrogate, Augustin functional, and support inclusion -/

section SupercriticalSurrogate

/-- Exponentiated surrogate $S_\alpha(W) = \exp((\alpha - 1) R_\alpha(W))$ for $\alpha > 1$
(`\eqref{eq:surrogate-def}`). -/
def supercriticalSurrogate {X Y : Type*} (α : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W)

/-- Definitional unfolding of `supercriticalSurrogate`. -/
lemma supercriticalSurrogate_def {X Y : Type*} (α : ℝ) (W : DiscreteChannel X Y) :
    supercriticalSurrogate α W = Real.exp ((α - 1) * renyiCapacity (ENNReal.ofReal α) W) := rfl

/-- Monotonicity equivalence (`\eqref{eq:reduction-gt1}`): for $\alpha > 1$,
$R_\alpha(W') \le R_\alpha(W) \iff S_\alpha(W') \le S_\alpha(W)$. -/
theorem renyiCapacity_le_iff_supercriticalSurrogate_le {X Y X' Y' : Type*}
    {α : ℝ} (hα : 1 < α)
    (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) :
    renyiCapacity (ENNReal.ofReal α) W' ≤ renyiCapacity (ENNReal.ofReal α) W ↔
      supercriticalSurrogate α W' ≤ supercriticalSurrogate α W := by
  have hpos : 0 < α - 1 := sub_pos.2 hα
  rw [supercriticalSurrogate_def, supercriticalSurrogate_def, Real.exp_le_exp,
    mul_le_mul_iff_right₀ hpos]

/-- Supercritical Augustin functional (`\eqref{eq:augustin-functional-def}`):
$\Phi_W(Q) = \sup_{x \in X} \sum_{y \in Y} W(y \mid x)^\alpha Q(y)^{1 - \alpha}$. -/
def supercriticalAugustin {X Y : Type*} [Fintype Y]
    (α : ℝ) (W : DiscreteChannel X Y) (Q : PMF Y) : ℝ :=
  ⨆ x : X, ∑ y : Y, (W x y).toReal ^ α * (Q y).toReal ^ (1 - α)

/-- Definitional unfolding of `supercriticalAugustin`. -/
lemma supercriticalAugustin_def {X Y : Type*} [Fintype Y]
    (α : ℝ) (W : DiscreteChannel X Y) (Q : PMF Y) :
    supercriticalAugustin α W Q =
      ⨆ x : X, ∑ y : Y, (W x y).toReal ^ α * (Q y).toReal ^ (1 - α) := rfl

end SupercriticalSurrogate

section SupercriticalSupport

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]

/-- Support propagation (`\eqref{eq:support-sim-expand}`–`\eqref{eq:qhat-support}`): if
$\widetilde{Q}$ covers every positive transition of $W$ ($W(y \mid x) > 0 \implies
\widetilde{Q}(y) > 0$), then the pushforward center $\widehat{Q}(y') = \sum_y F(y' \mid y)
\widetilde{Q}(y)$ covers every positive transition of the simulated channel $W'$. -/
theorem pushforwardCenter_pos_of_simulatedChannel_pos (B : NonSignalingBox X Y X' Y')
    [Nonempty X'] {W : DiscreteChannel X Y} {Qtilde : PMF Y}
    (hQtilde : ∀ x y, 0 < W x y → 0 < Qtilde y)
    {x' : X'} {y' : Y'} (hW' : 0 < B.simulatedChannel W x' y') :
    0 < pushforwardCenter B Qtilde y' := by
  have hex : ∃ x : X, ∃ y : Y, 0 < B.box (x', y) (x, y') ∧ 0 < W x y := by
    by_contra! hall
    have hzero : B.simulatedChannel W x' y' = 0 := by
      rw [B.simulatedChannel_apply]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      rcases eq_or_ne (B.box (x', y) (x, y')) 0 with hb0 | hbne
      · simp [hb0]
      · have hw0 : W x y = 0 := by
          by_contra hwne
          exact not_lt.2 (hall x y (pos_iff_ne_zero.2 hbne)) (pos_iff_ne_zero.2 hwne)
        simp [hw0]
    exact hW'.ne' hzero
  obtain ⟨x, y, hbox, hW⟩ := hex
  have hQ : 0 < Qtilde y := hQtilde x y hW
  have hF : 0 < B.forwardMarginal y y' := by
    rw [← B.sum_fst_box_eq_forwardMarginal y y' x']
    exact hbox.trans_le (Finset.single_le_sum
      (f := fun x'' : X ↦ B.box (x', y) (x'', y')) (fun _ _ ↦ zero_le) (Finset.mem_univ x))
  rw [pushforwardCenter_apply]
  exact (ENNReal.mul_pos hQ.ne' hF.ne').trans_le
    (Finset.single_le_sum (f := fun y'' : Y ↦ Qtilde y'' * B.forwardMarginal y'' y')
      (fun _ _ ↦ zero_le) (Finset.mem_univ y))

end SupercriticalSupport

/-! ### Local test function, Jensen bound for $\beta > 1$, and row comparison -/

section SupercriticalProof

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]

/-- Local test function (`\eqref{eq:favg}`) induced by `f : Y' → ℝ` at `x'star : X'`:
$$\widehat{f}_x(y) := \frac{1}{E(x \mid x'^*)} \sum_{y' \in Y'}
  \Pi(x, y' \mid x'^*, y)\, f(y'),$$
defined as $0$ when $E(x \mid x'^*) = 0$. -/
def supercriticalLocalTestFn (B : NonSignalingBox X Y X' Y') (x'star : X')
    (f : Y' → ℝ) (x : X) (y : Y) : ℝ :=
  if B.backwardMarginal x'star x = 0 then 0
  else (∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y') /
    (B.backwardMarginal x'star x).toReal

/-- Definitional unfolding of `supercriticalLocalTestFn`. -/
lemma supercriticalLocalTestFn_def (B : NonSignalingBox X Y X' Y') (x'star : X')
    (f : Y' → ℝ) (x : X) (y : Y) :
    supercriticalLocalTestFn B x'star f x y =
      if B.backwardMarginal x'star x = 0 then 0
      else (∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y') /
        (B.backwardMarginal x'star x).toReal := rfl

/-- Nonnegativity of `supercriticalLocalTestFn` whenever `∀ y', 0 ≤ f y'`. -/
theorem supercriticalLocalTestFn_nonneg (B : NonSignalingBox X Y X' Y') (x'star : X')
    {f : Y' → ℝ} (hf : ∀ y' : Y', 0 ≤ f y') (x : X) (y : Y) :
    0 ≤ supercriticalLocalTestFn B x'star f x y := by
  rw [supercriticalLocalTestFn_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun y' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf y'))
      ENNReal.toReal_nonneg

private lemma box_eq_zero_of_backwardMarginal_eq_zero' (B : NonSignalingBox X Y X' Y')
    {x' : X'} {x : X} (hE : B.backwardMarginal x' x = 0) (y : Y) (y' : Y') :
    B.box (x', y) (x, y') = 0 := by
  have hsum : ∑ y'' : Y', B.box (x', y) (x, y'') = 0 := by
    rw [B.sum_snd_box_eq_backwardMarginal, hE]
  exact (Finset.sum_eq_zero_iff.1 hsum) y' (Finset.mem_univ y')

/-- Convexity / Jensen inequality for powers $\beta > 1$ (`\eqref{eq:jensen-ineq}`) applied to
the conditional expectation $\widehat{f}_x(y)$ when $E(x \mid x'^*) \ne 0$:
$$\widehat{f}_x(y)^\beta \le \frac{1}{E(x \mid x'^*)} \sum_{y'}
  \Pi(x, y' \mid x'^*, y)\, f(y')^\beta.$$ -/
theorem supercriticalLocalTestFn_rpow_le (B : NonSignalingBox X Y X' Y') (x'star : X')
    {f : Y' → ℝ} (hf : ∀ y' : Y', 0 ≤ f y') {β : ℝ} (hβ : 1 < β)
    {x : X} (hE : B.backwardMarginal x'star x ≠ 0) (y : Y) :
    supercriticalLocalTestFn B x'star f x y ^ β ≤
      (∑ y' : Y', (B.box (x'star, y) (x, y')).toReal * f y' ^ β) /
        (B.backwardMarginal x'star x).toReal := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hβ1_pos : 0 < β - 1 := sub_pos.2 hβ
  have hEpos : 0 < (B.backwardMarginal x'star x).toReal :=
    ENNReal.toReal_pos hE ((B.backwardMarginal x'star).apply_ne_top x)
  let w : Y' → ℝ := fun y' ↦
    (B.box (x'star, y) (x, y')).toReal / (B.backwardMarginal x'star x).toReal
  have hw_nn : ∀ y' : Y', 0 ≤ w y' := fun y' ↦
    div_nonneg ENNReal.toReal_nonneg hEpos.le
  have hw_sum : ∑ y' : Y', w y' = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, B.toReal_sum_snd_box_eq_backwardMarginal, div_self hEpos.ne']
  set t₀ : ℝ := supercriticalLocalTestFn B x'star f x y
  have ht₀_nn : 0 ≤ t₀ := supercriticalLocalTestFn_nonneg B x'star hf x y
  have ht₀_eq : ∑ y' : Y', w y' * f y' = t₀ := by
    dsimp [t₀, w]
    rw [supercriticalLocalTestFn_def, ite_eq_right_iff.2 fun h ↦ absurd h hE]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have htangent : ∀ y' : Y',
      t₀ ^ β + β * t₀ ^ (β - 1) * (f y' - t₀) ≤ f y' ^ β := by
    intro y'
    rcases ht₀_nn.eq_or_lt with ht₀_zero | ht₀_pos
    · rw [← ht₀_zero, Real.zero_rpow hβ_pos.ne', Real.zero_rpow hβ1_pos.ne',
        mul_zero, zero_mul, add_zero]
      exact Real.rpow_nonneg (hf y') β
    · have hy := young_inequality_rpow hβ (hf y') (Real.rpow_nonneg ht₀_pos.le (β - 1))
      have hb_pow : (t₀ ^ (β - 1)) ^ (β / (β - 1)) = t₀ ^ β := by
        rw [← Real.rpow_mul ht₀_pos.le, mul_div_cancel₀ _ hβ1_pos.ne']
      rw [hb_pow] at hy
      have hmul := mul_le_mul_of_nonneg_left hy hβ_pos.le
      have hrhs1 : β * (f y' ^ β / β) = f y' ^ β := mul_div_cancel₀ _ hβ_pos.ne'
      have hrhs2 : β * (t₀ ^ β / (β / (β - 1))) = (β - 1) * t₀ ^ β := by
        have h1 : β ≠ 0 := hβ_pos.ne'
        have h2 : β - 1 ≠ 0 := hβ1_pos.ne'
        field_simp [h1, h2]
      rw [mul_add, hrhs1, hrhs2] at hmul
      have hut : t₀ ^ (β - 1) * t₀ = t₀ ^ β := by
        rw [← Real.rpow_add_one ht₀_pos.ne', sub_add_cancel]
      calc t₀ ^ β + β * t₀ ^ (β - 1) * (f y' - t₀)
          = β * (f y' * t₀ ^ (β - 1)) - (β - 1) * t₀ ^ β := by
              calc t₀ ^ β + β * t₀ ^ (β - 1) * (f y' - t₀)
                  = t₀ ^ β + β * (f y' * t₀ ^ (β - 1)) - β * (t₀ ^ (β - 1) * t₀) := by ring
                _ = t₀ ^ β + β * (f y' * t₀ ^ (β - 1)) - β * t₀ ^ β := by rw [hut]
                _ = β * (f y' * t₀ ^ (β - 1)) - (β - 1) * t₀ ^ β := by ring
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

/-- Linear term identity (`\eqref{eq:linear-term}`):
$$\sum_{x \in X} E(x \mid x'^*) \sum_{y \in Y} W(y \mid x)\, \widehat{f}_x(y) =
  \sum_{y' \in Y'} f(y')\, W'(y' \mid x'^*).$$ -/
theorem supercriticalLinearTerm_eq (B : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) (x'star : X') (f : Y' → ℝ) :
    (∑ x : X, (B.backwardMarginal x'star x).toReal *
      ∑ y : Y, (W x y).toReal * supercriticalLocalTestFn B x'star f x y) =
      ∑ y' : Y', f y' * (B.simulatedChannel W x'star y').toReal := by
  have hterm : ∀ x : X,
      (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal * supercriticalLocalTestFn B x'star f x y =
      ∑ y : Y, ∑ y' : Y', (W x y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y') := by
    intro x
    by_cases hE : B.backwardMarginal x'star x = 0
    · rw [hE, ENNReal.toReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
      rw [box_eq_zero_of_backwardMarginal_eq_zero' B hE y y', ENNReal.toReal_zero, zero_mul,
        mul_zero]
    · have hEpos : 0 < (B.backwardMarginal x'star x).toReal :=
        ENNReal.toReal_pos hE ((B.backwardMarginal x'star).apply_ne_top x)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [supercriticalLocalTestFn_def, ite_eq_right_iff.2 fun h ↦ absurd h hE]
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
    refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun y' _ ↦
      Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hreord, Finset.sum_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun y' _ ↦ ?_
  rw [Finset.sum_comm, B.toReal_simulatedChannel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

/-- Nonlinear term bound (`\eqref{eq:jensen-collapsed}`) for $\beta > 1$:
$$\sum_{x \in X} E(x \mid x'^*) \sum_{y \in Y} \widetilde{Q}(y)\, \widehat{f}_x(y)^\beta \le
  \sum_{y' \in Y'} f(y')^\beta\, \widehat{Q}(y').$$ -/
theorem supercriticalNonlinearTerm_le (B : NonSignalingBox X Y X' Y') [Nonempty X']
    (Qtilde : PMF Y) (x'star : X') {f : Y' → ℝ} (hf : ∀ y' : Y', 0 ≤ f y')
    {β : ℝ} (hβ : 1 < β) :
    (∑ x : X, (B.backwardMarginal x'star x).toReal *
      ∑ y : Y, (Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β) ≤
      ∑ y' : Y', f y' ^ β * (pushforwardCenter B Qtilde y').toReal := by
  have hterm : ∀ x : X,
      (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β ≤
      ∑ y : Y, ∑ y' : Y',
        (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β) := by
    intro x
    by_cases hE : B.backwardMarginal x'star x = 0
    · rw [hE, ENNReal.toReal_zero, zero_mul]
      have hrhs0 : ∑ y : Y, ∑ y' : Y',
          (Qtilde y).toReal * ((B.box (x'star, y) (x, y')).toReal * f y' ^ β) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun y' _ ↦ by
          rw [box_eq_zero_of_backwardMarginal_eq_zero' B hE y y', ENNReal.toReal_zero, zero_mul,
            mul_zero]
      exact hrhs0.ge
    · have hEpos : 0 < (B.backwardMarginal x'star x).toReal :=
        ENNReal.toReal_pos hE ((B.backwardMarginal x'star).apply_ne_top x)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hj := supercriticalLocalTestFn_rpow_le B x'star hf hβ hE y
      calc (B.backwardMarginal x'star x).toReal *
            ((Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β)
          = (Qtilde y).toReal *
              ((B.backwardMarginal x'star x).toReal *
                supercriticalLocalTestFn B x'star f x y ^ β) := by ring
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
          ∑ y : Y, (Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β)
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

/-- Pointwise row comparison (`\eqref{eq:collapse}`–`\eqref{eq:final-bound}`) for $\alpha > 1$:
for any covering center $\widetilde{Q}$ ($W(y \mid x) > 0 \implies \widetilde{Q}(y) > 0$) and
$x'^* \in X'$,
$$\sum_{y' \in Y'} W'(y' \mid x'^*)^\alpha \widehat{Q}(y')^{1 - \alpha} \le
  \Phi_W(\widetilde{Q}).$$ -/
theorem supercriticalSimulatedRow_le_center (B : NonSignalingBox X Y X' Y')
    [Nonempty X'] (W : DiscreteChannel X Y) {α : ℝ} (hα : 1 < α)
    {Qtilde : PMF Y} (hQtilde : ∀ x y, 0 < W x y → 0 < Qtilde y) (x'star : X') :
    (∑ y' : Y', (B.simulatedChannel W x'star y').toReal ^ α *
      (pushforwardCenter B Qtilde y').toReal ^ (1 - α)) ≤
      supercriticalAugustin α W Qtilde := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have h1α_neg : 1 - α < 0 := sub_neg.2 hα
  set β : ℝ := α / (α - 1)
  have hβ_gt_one : 1 < β := by
    dsimp [β]
    rw [one_lt_div hα1_pos]
    linarith
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt_one
  have hconj : 1 / α + 1 / β = 1 := by
    have h1 : α ≠ 0 := hα_pos.ne'
    have h2 : α - 1 ≠ 0 := hα1_pos.ne'
    dsimp [β]
    field_simp [h1, h2]
    ring
  let f : Y' → ℝ := fun y' ↦
    if pushforwardCenter B Qtilde y' = 0 then 0
    else ((B.simulatedChannel W x'star y').toReal /
      (pushforwardCenter B Qtilde y').toReal) ^ (α - 1)
  have hf_nn : ∀ y' : Y', 0 ≤ f y' := by
    intro y'
    dsimp only [f]
    by_cases hq : pushforwardCenter B Qtilde y' = 0
    · rw [ite_eq_left hq]
    · rw [ite_eq_right hq]
      exact Real.rpow_nonneg (by positivity) _
  have hsim_eq :
      (1 / α) * (∑ y' : Y', (B.simulatedChannel W x'star y').toReal ^ α *
        (pushforwardCenter B Qtilde y').toReal ^ (1 - α)) =
      ∑ y' : Y', ((B.simulatedChannel W x'star y').toReal * f y' -
        (1 / β) * ((pushforwardCenter B Qtilde y').toReal * f y' ^ β)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    set w' : ℝ := (B.simulatedChannel W x'star y').toReal
    set q' : ℝ := (pushforwardCenter B Qtilde y').toReal
    by_cases hq : pushforwardCenter B Qtilde y' = 0
    · have hfy' : f y' = 0 := by
        dsimp only [f]
        rw [ite_eq_left hq]
      have hq0 : q' = 0 := by simp [q', hq]
      have hw0 : w' = 0 := by
        have hW'0 : B.simulatedChannel W x'star y' = 0 := by
          by_contra hne
          exact absurd
            (hq ▸ pushforwardCenter_pos_of_simulatedChannel_pos B hQtilde (pos_iff_ne_zero.2 hne))
            (lt_irrefl 0)
        simp [w', hW'0]
      rw [hfy', hw0, hq0, Real.zero_rpow hα_pos.ne', Real.zero_rpow h1α_neg.ne,
        Real.zero_rpow hβ_pos.ne']
      ring
    · have hfy' : f y' = (w' / q') ^ (α - 1) := by
        dsimp only [f, w', q']
        rw [ite_eq_right hq]
      rw [hfy']
      have hqpos : 0 < q' := ENNReal.toReal_pos hq ((pushforwardCenter B Qtilde).apply_ne_top y')
      rcases eq_or_ne (B.simulatedChannel W x'star y') 0 with hw_enn0 | hw_enn_ne
      · have hw0 : w' = 0 := by simp [w', hw_enn0]
        rw [hw0, zero_div, Real.zero_rpow hα1_pos.ne', Real.zero_rpow hβ_pos.ne',
          Real.zero_rpow hα_pos.ne']
        ring
      · have hwpos : 0 < w' :=
          ENNReal.toReal_pos hw_enn_ne ((B.simulatedChannel W x'star).apply_ne_top y')
        have hratio_pos : 0 < w' / q' := div_pos hwpos hqpos
        have hterm1 : w' * (w' / q') ^ (α - 1) = w' ^ α * q' ^ (1 - α) := by
          rw [Real.div_rpow hwpos.le hqpos.le, mul_div_assoc',
            ← Real.rpow_one_add' hwpos.le (by linarith : (1 : ℝ) + (α - 1) ≠ 0),
            add_sub_cancel, div_eq_mul_inv, ← Real.rpow_neg hqpos.le,
            show -(α - 1) = 1 - α by ring]
        have hterm2 : q' * ((w' / q') ^ (α - 1)) ^ β = w' ^ α * q' ^ (1 - α) := by
          rw [← Real.rpow_mul hratio_pos.le,
            show (α - 1) * β = α by
              have h2 : α - 1 ≠ 0 := hα1_pos.ne'
              dsimp [β]
              field_simp [h2],
            Real.div_rpow hwpos.le hqpos.le, mul_div_assoc', mul_comm q',
            div_eq_mul_inv, ← Real.rpow_neg hqpos.le, mul_assoc,
            ← Real.rpow_one_add' hqpos.le (by linarith : (1 : ℝ) + -α ≠ 0),
            show (1 : ℝ) + -α = 1 - α by ring]
        rw [hterm1, hterm2]
        have hsub1 : (1 : ℝ) - 1 / β = 1 / α := by linarith [hconj]
        calc (1 / α) * (w' ^ α * q' ^ (1 - α))
            = (1 - 1 / β) * (w' ^ α * q' ^ (1 - α)) := by rw [hsub1]
          _ = w' ^ α * q' ^ (1 - α) - 1 / β * (w' ^ α * q' ^ (1 - α)) := by ring
  have hyoung_xy : ∀ x : X, ∀ y : Y,
      (W x y).toReal * supercriticalLocalTestFn B x'star f x y -
        (1 / β) * ((Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β) ≤
      (1 / α) * ((W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) := by
    intro x y
    set fhat : ℝ := supercriticalLocalTestFn B x'star f x y
    have hfhat_nn : 0 ≤ fhat := supercriticalLocalTestFn_nonneg B x'star hf_nn x y
    rcases eq_or_ne (Qtilde y) 0 with hq0 | hqne
    · have hW0 : W x y = 0 := by
        by_contra hne
        exact absurd (hq0 ▸ hQtilde x y (pos_iff_ne_zero.2 hne)) (lt_irrefl 0)
      rw [hW0, hq0, ENNReal.toReal_zero, Real.zero_rpow hα_pos.ne', Real.zero_rpow h1α_neg.ne]
      ring_nf
      exact le_rfl
    · have hqpos : 0 < (Qtilde y).toReal := ENNReal.toReal_pos hqne (Qtilde.apply_ne_top y)
      let a : ℝ := (W x y).toReal * (Qtilde y).toReal ^ ((1 - α) / α)
      let b : ℝ := (Qtilde y).toReal ^ (1 / β) * fhat
      have ha_nn : 0 ≤ a := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hqpos.le _)
      have hb_nn : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hqpos.le _) hfhat_nn
      have hy := young_inequality_rpow hα ha_nn hb_nn
      have hab : a * b = (W x y).toReal * fhat := by
        dsimp [a, b]
        have hexp0 : (1 - α) / α + 1 / β = 0 := by
          have h1 : α ≠ 0 := hα_pos.ne'
          have h2 : α - 1 ≠ 0 := hα1_pos.ne'
          dsimp [β]
          field_simp [h1, h2]
          ring
        calc (W x y).toReal * (Qtilde y).toReal ^ ((1 - α) / α) *
              ((Qtilde y).toReal ^ (1 / β) * fhat)
            = (W x y).toReal * ((Qtilde y).toReal ^ ((1 - α) / α) *
                (Qtilde y).toReal ^ (1 / β)) * fhat := by ring
          _ = (W x y).toReal * (Qtilde y).toReal ^ ((1 - α) / α + 1 / β) * fhat := by
                rw [← Real.rpow_add hqpos]
          _ = (W x y).toReal * fhat := by rw [hexp0, Real.rpow_zero, mul_one]
      have ha_pow : a ^ α / α = (1 / α) * ((W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) := by
        dsimp [a]
        rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hqpos.le _),
          ← Real.rpow_mul hqpos.le, div_mul_cancel₀ _ hα_pos.ne']
        ring
      have hb_pow : b ^ (α / (α - 1)) / (α / (α - 1)) =
          (1 / β) * ((Qtilde y).toReal * fhat ^ β) := by
        dsimp [b, β]
        rw [Real.mul_rpow (Real.rpow_nonneg hqpos.le _) hfhat_nn,
          ← Real.rpow_mul hqpos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
        ring
      rw [hab, ha_pow, hb_pow] at hy
      linarith
  have hnonlin := supercriticalNonlinearTerm_le B Qtilde x'star hf_nn hβ_gt_one
  have hcomb :
      (1 / α) * (∑ y' : Y', (B.simulatedChannel W x'star y').toReal ^ α *
        (pushforwardCenter B Qtilde y').toReal ^ (1 - α)) ≤
      (1 / α) * (∑ x : X, (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) := by
    rw [hsim_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcomm_w : (∑ y' : Y', (B.simulatedChannel W x'star y').toReal * f y') =
        ∑ y' : Y', f y' * (B.simulatedChannel W x'star y').toReal :=
      Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
    have hcomm_q : (∑ y' : Y', (pushforwardCenter B Qtilde y').toReal * f y' ^ β) =
        ∑ y' : Y', f y' ^ β * (pushforwardCenter B Qtilde y').toReal :=
      Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
    rw [hcomm_w, hcomm_q]
    have hsub :
        (∑ y' : Y', f y' * (B.simulatedChannel W x'star y').toReal) -
        (1 / β) * (∑ y' : Y', f y' ^ β * (pushforwardCenter B Qtilde y').toReal) ≤
        (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (W x y).toReal * supercriticalLocalTestFn B x'star f x y) -
        (1 / β) * (∑ x : X, (B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β) := by
      rw [supercriticalLinearTerm_eq]
      have hmul := mul_le_mul_of_nonneg_left hnonlin (one_div_nonneg.2 hβ_pos.le)
      linarith
    refine hsub.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum,
      show (1 / β) * ((B.backwardMarginal x'star x).toReal *
          ∑ y : Y, (Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β) =
        ∑ y : Y, (B.backwardMarginal x'star x).toReal *
          ((1 / β) * ((Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β)) by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    calc (B.backwardMarginal x'star x).toReal *
          ((W x y).toReal * supercriticalLocalTestFn B x'star f x y) -
          (B.backwardMarginal x'star x).toReal *
            ((1 / β) * ((Qtilde y).toReal * supercriticalLocalTestFn B x'star f x y ^ β))
        = (B.backwardMarginal x'star x).toReal *
            ((W x y).toReal * supercriticalLocalTestFn B x'star f x y -
              (1 / β) * ((Qtilde y).toReal *
                supercriticalLocalTestFn B x'star f x y ^ β)) := by ring
      _ ≤ (B.backwardMarginal x'star x).toReal *
            ((1 / α) * ((W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α))) :=
            mul_le_mul_of_nonneg_left (hyoung_xy x y) ENNReal.toReal_nonneg
      _ = 1 / α * ((B.backwardMarginal x'star x).toReal *
            ((W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α))) := by ring
  have hrow_le_avg :
      (∑ y' : Y', (B.simulatedChannel W x'star y').toReal ^ α *
        (pushforwardCenter B Qtilde y').toReal ^ (1 - α)) ≤
      ∑ x : X, (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb hα_pos.le
    rw [← mul_assoc α (1 / α), mul_one_div_cancel hα_pos.ne', one_mul,
      ← mul_assoc α (1 / α), mul_one_div_cancel hα_pos.ne', one_mul] at hmul
    exact hmul
  have hbdd : BddAbove (Set.range fun x : X ↦
      ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  refine hrow_le_avg.trans ?_
  rw [supercriticalAugustin_def]
  calc ∑ x : X, (B.backwardMarginal x'star x).toReal *
        ∑ y : Y, (W x y).toReal ^ α * (Qtilde y).toReal ^ (1 - α)
      ≤ ∑ x : X, (B.backwardMarginal x'star x).toReal *
          ⨆ x' : X, ∑ y : Y, (W x' y).toReal ^ α * (Qtilde y).toReal ^ (1 - α) :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (le_ciSup hbdd x) ENNReal.toReal_nonneg
    _ = ⨆ x' : X, ∑ y : Y, (W x' y).toReal ^ α * (Qtilde y).toReal ^ (1 - α) := by
          have hE1 : ∑ x : X, (B.backwardMarginal x'star x).toReal = 1 := by
            rw [← ENNReal.toReal_sum fun _ _ ↦ (B.backwardMarginal x'star).apply_ne_top _,
              (tsum_fintype (fun x : X ↦ (B.backwardMarginal x'star) x)).symm.trans
                (B.backwardMarginal x'star).tsum_coe, ENNReal.toReal_one]
          rw [← Finset.sum_mul, hE1, one_mul]

end SupercriticalProof

section SupercriticalMain

/-- **Monotonicity of supercritical Rényi channel capacity ($\alpha > 1$)**
(Lemma 3): if `W'` is non-signaling simulable from `W`, then
$$R_\alpha(W') \le R_\alpha(W).$$ -/
theorem renyiCapacity_le_of_nonSignalingSimulable_of_one_lt {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) {α : ℝ} (hα : 1 < α) :
    renyiCapacity (ENNReal.ofReal α) W' ≤ renyiCapacity (ENNReal.ofReal α) W := by
  rcases isEmpty_or_nonempty X' with hEmpty' | hNonempty'
  · rw [renyiCapacity_eq_zero_of_isEmpty]
    exact renyiCapacity_nonneg _ W
  · obtain ⟨B, rfl⟩ := h
    let _ : Nonempty X := (B.backwardMarginal (Classical.arbitrary X')).support_nonempty.nonempty
    rw [renyiCapacity_le_iff_supercriticalSurrogate_le hα]
    obtain ⟨Qtilde, hQtilde_cov, _, hQtilde⟩ := exists_renyiCenter_of_one_lt hα W
    let Qhat : PMF Y' := pushforwardCenter B Qtilde
    have hQhat_cov : ∀ x' y', 0 < B.simulatedChannel W x' y' → 0 < Qhat y' := fun x' y' hW' ↦
      pushforwardCenter_pos_of_simulatedChannel_pos B hQtilde_cov hW'
    have hbdd_q : BddBelow (Set.range fun q : {q : PMF Y' //
        ∀ x' y', 0 < B.simulatedChannel W x' y' → 0 < q.1 y'} ↦
        supercriticalAugustin α (B.simulatedChannel W) q.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      dsimp only
      rw [supercriticalAugustin_def]
      have hbdd_x' : BddAbove (Set.range fun x' : X' ↦
          ∑ y' : Y', (B.simulatedChannel W x' y').toReal ^ α * (q.1 y').toReal ^ (1 - α)) :=
        Set.Finite.bddAbove (Set.finite_range _)
      exact (Finset.sum_nonneg fun y' _ ↦
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
          (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))).trans
        (le_ciSup hbdd_x' (Classical.arbitrary X'))
    have hS'_le : supercriticalSurrogate α (B.simulatedChannel W) ≤
        supercriticalAugustin α (B.simulatedChannel W) Qhat := by
      rw [supercriticalSurrogate_def, exp_sub_one_mul_renyiCapacity_eq_iInf_iSup hα]
      exact ciInf_le hbdd_q ⟨Qhat, hQhat_cov⟩
    have hT_le : supercriticalAugustin α (B.simulatedChannel W) Qhat ≤
        supercriticalSurrogate α W := by
      rw [supercriticalAugustin_def, supercriticalSurrogate_def, ← hQtilde]
      exact ciSup_le fun x' ↦ supercriticalSimulatedRow_le_center B W hα hQtilde_cov x'
    exact hS'_le.trans hT_le

end SupercriticalMain

end Papers.arxiv_2609_34213

end
