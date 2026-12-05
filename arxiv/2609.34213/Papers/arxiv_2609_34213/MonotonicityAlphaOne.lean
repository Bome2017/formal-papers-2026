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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RenyiCapacity.Basic
public import Papers.arxiv_2609_34213.NonSignaling

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Monotonicity of Shannon Capacity Under Non-Signaling Simulation

Formalization of the monotonicity of Shannon channel capacity (order $\alpha = 1$) under
non-signaling assisted channel simulation: if a discrete channel $W'$ is non-signaling simulable
from a base channel $W$, then for every input distribution $P_{X'}$ the simulated mutual
information satisfies $I(X'; Y') \le I(X; Y)$ under the induced input distribution
$P_X = P_{X'} \circ E$, and consequently $C(W') \le C(W)$.

## Main declarations

- `Papers.arxiv_2609_34213.inducedInputPMF`: input distribution $P_X = P_{X'} \circ E$ induced
  on $X$ by $P_{X'} \in \mathrm{PMF}(X')$ via $E = B.\mathrm{backwardMarginal}$.
- `Papers.arxiv_2609_34213.condYGivenX'`: effective conditional channel $p(y \mid x') =
  \sum_x E(x \mid x') W(y \mid x)$ from $X'$ to $Y$.
- `Papers.arxiv_2609_34213.simJointPMF`: four-variable joint distribution
  $p(x', x, y, y') = P_{X'}(x') \Pi(x, y' \mid x', y) W(y \mid x)$ on
  $X' \times X \times Y \times Y'$.
- `Papers.arxiv_2609_34213.simLogRatioArg`: log-ratio factor
  $A(x', x, y, y') = \frac{W(y \mid x) p(y')}{p(y) W'(y' \mid x')}$.
- `Papers.arxiv_2609_34213.simJointPMF_markov_condMutualInfo`,
  `Papers.arxiv_2609_34213.simJointPMF_chain_rule_identity`,
  `Papers.arxiv_2609_34213.channelMutualInfoNat_sub_eq_cond_entropy`,
  `Papers.arxiv_2609_34213.channelMutualInfoNat_sub_eq_sum_log`: chain-rule entropy
  decomposition and log-ratio sum representation of
  $I_{\mathrm{nat}}(X; Y) - I_{\mathrm{nat}}(X'; Y')$.
- `Papers.arxiv_2609_34213.channelMutualInfoNat_simulatedChannel_le`,
  `Papers.arxiv_2609_34213.channelMutualInfo_simulatedChannel_le`: mutual information data
  processing inequalities under non-signaling simulation.
- `Papers.arxiv_2609_34213.natInfoCapacity_le_of_nonSignalingSimulable`,
  `Papers.arxiv_2609_34213.infoCapacity_le_of_nonSignalingSimulable`: monotonicity of natural and
  base-$2$ Shannon capacities $C(W') \le C(W)$ under non-signaling simulation.

## Source correspondence

- `sec3alphaeq1.tex` (Section 3.1):
  - `\label{lem:alphaeq1}` (`\eqref{eq:lemma-alphaeq1}`):
    `infoCapacity_le_of_nonSignalingSimulable`, `natInfoCapacity_le_of_nonSignalingSimulable`.
  - `\eqref{eq:a1-mi-drop}`:
    `channelMutualInfoNat_simulatedChannel_le`, `channelMutualInfo_simulatedChannel_le`.
  - `\eqref{eq:a1-joint}`–`\eqref{eq:a1-outer}`: `simJointPMF`,
    `sum_y'_toReal_simJointPMF`, `simJointPMF_markov_condMutualInfo`, `sum_x_y_toReal_simJointPMF`.
  - `\eqref{eq:a1-chain1}`–`\eqref{eq:a1-identity-H}`:
    `simJointPMF_chain_rule_identity`, `channelMutualInfoNat_sub_eq_cond_entropy`.
  - `\eqref{eq:a1-I}`–`\eqref{eq:a1-A}`: `simLogRatioArg`,
    `channelMutualInfoNat_sub_eq_sum_log`, `channelMutualInfoNat_sub_eq_sum_log_pos_support`.
  - `\eqref{eq:a1-reduced}`–`\eqref{eq:a1-sum5}`:
    `one_sub_sum_inv_le_channelMutualInfoNat_sub`, `sum_joint_mul_inv_simLogRatioArg_le_one`.
  - `\eqref{eq:a1-final}`: `natInfoCapacity_le_of_nonSignalingSimulable`,
    `infoCapacity_le_of_nonSignalingSimulable`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34213

private lemma pmf_sum_eq_one' {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 :=
  (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Induced input distribution and four-variable joint distribution -/

section InducedAndJoint

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]

/-- Input distribution $P_X(x) = \sum_{x'} P_{X'}(x') E(x \mid x')$ induced on `X` by an input
distribution `pX' : PMF X'` through the backward marginal `B.backwardMarginal` of a non-signaling
super-channel `B : NonSignalingBox X Y X' Y'`. -/
def inducedInputPMF (B : NonSignalingBox X Y X' Y') (pX' : PMF X') : PMF X :=
  pX'.bind B.backwardMarginal

/-- Definitional unfolding of `inducedInputPMF`. -/
lemma inducedInputPMF_def (B : NonSignalingBox X Y X' Y') (pX' : PMF X') :
    inducedInputPMF B pX' = pX'.bind B.backwardMarginal := rfl

/-- Pointwise transition mass `(inducedInputPMF B pX') x` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem inducedInputPMF_apply (B : NonSignalingBox X Y X' Y') (pX' : PMF X') (x : X) :
    inducedInputPMF B pX' x = ∑ x' : X', pX' x' * B.backwardMarginal x' x := by
  rw [inducedInputPMF_def, PMF.bind_apply, tsum_fintype]

/-- Real-valued pointwise probability `(inducedInputPMF B pX' x).toReal`. -/
theorem toReal_inducedInputPMF_apply (B : NonSignalingBox X Y X' Y') (pX' : PMF X') (x : X) :
    (inducedInputPMF B pX' x).toReal =
      ∑ x' : X', (pX' x').toReal * (B.backwardMarginal x' x).toReal := by
  rw [inducedInputPMF_apply, ENNReal.toReal_sum fun x' _ ↦
    ENNReal.mul_ne_top (pX'.apply_ne_top x') ((B.backwardMarginal x').apply_ne_top x)]
  exact Finset.sum_congr rfl fun x' _ ↦ ENNReal.toReal_mul

/-- Effective conditional channel $p(y \mid x') = \sum_{x} E(x \mid x') W(y \mid x)$ from `X'` to
`Y` obtained by composing the backward marginal `B.backwardMarginal` with `W`. -/
def condYGivenX' (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) :
    DiscreteChannel X' Y :=
  fun x' ↦ channelOutputPMF (B.backwardMarginal x') W

/-- Definitional unfolding of `condYGivenX'`. -/
lemma condYGivenX'_def (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) :
    condYGivenX' B W = fun x' ↦ channelOutputPMF (B.backwardMarginal x') W := rfl

/-- Pointwise transition probability `condYGivenX' B W x' y` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem condYGivenX'_apply (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (x' : X') (y : Y) :
    condYGivenX' B W x' y = ∑ x : X, B.backwardMarginal x' x * W x y := by
  rw [condYGivenX'_def, channelOutputPMF_apply_fintype]

/-- Real-valued pointwise transition probability `(condYGivenX' B W x' y).toReal`. -/
theorem toReal_condYGivenX'_apply (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (x' : X') (y : Y) :
    (condYGivenX' B W x' y).toReal =
      ∑ x : X, (B.backwardMarginal x' x).toReal * (W x y).toReal := by
  rw [condYGivenX'_def, toReal_channelOutputPMF_apply]

/-- Marginal output distribution of `condYGivenX' B W` under `pX'` equals the output distribution
of `W` under `inducedInputPMF B pX'`. -/
theorem channelOutputPMF_condYGivenX' (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') :
    channelOutputPMF pX' (condYGivenX' B W) = channelOutputPMF (inducedInputPMF B pX') W := by
  ext y
  simp only [channelOutputPMF_apply_fintype, condYGivenX'_apply, inducedInputPMF_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Four-variable joint distribution
$p(x', x, y, y') = P_{X'}(x') \Pi(x, y' \mid x', y) W(y \mid x)$ on `X' × X × Y × Y'` induced by
an input distribution `pX'`, a non-signaling super-channel `B`, and a base channel `W`. -/
def simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    PMF (X' × X × Y × Y') :=
  PMF.ofFintype
    (fun z : X' × X × Y × Y' ↦
      pX' z.1 * B.box (z.1, z.2.2.1) (z.2.1, z.2.2.2) * W z.2.1 z.2.2.1)
    (by
      simp_rw [Fintype.sum_prod_type]
      calc ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
              pX' x' * B.box (x', y) (x, y') * W x y
          = ∑ x' : X', pX' x' * ∑ x : X, ∑ y : Y,
              (∑ y' : Y', B.box (x', y) (x, y')) * W x y := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
        _ = ∑ x' : X', pX' x' * ∑ x : X, B.backwardMarginal x' x * ∑ y : Y, W x y := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [B.sum_snd_box_eq_backwardMarginal]
        _ = ∑ x' : X', pX' x' * ∑ x : X, B.backwardMarginal x' x := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [pmf_sum_eq_one' (W x), mul_one]
        _ = ∑ x' : X', pX' x' := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [pmf_sum_eq_one' (B.backwardMarginal x'), mul_one]
        _ = 1 := pmf_sum_eq_one' pX')

/-- Definitional unfolding of `simJointPMF`. -/
lemma simJointPMF_def (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    simJointPMF B W pX' = PMF.ofFintype
      (fun z : X' × X × Y × Y' ↦
        pX' z.1 * B.box (z.1, z.2.2.1) (z.2.1, z.2.2.2) * W z.2.1 z.2.2.1)
      (by
        simp_rw [Fintype.sum_prod_type]
        calc ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
                pX' x' * B.box (x', y) (x, y') * W x y
            = ∑ x' : X', pX' x' * ∑ x : X, ∑ y : Y,
                (∑ y' : Y', B.box (x', y) (x, y')) * W x y := by
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
          _ = ∑ x' : X', pX' x' * ∑ x : X, B.backwardMarginal x' x * ∑ y : Y, W x y := by
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                congr 1
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [B.sum_snd_box_eq_backwardMarginal]
          _ = ∑ x' : X', pX' x' * ∑ x : X, B.backwardMarginal x' x := by
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                congr 1
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [pmf_sum_eq_one' (W x), mul_one]
          _ = ∑ x' : X', pX' x' := by
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [pmf_sum_eq_one' (B.backwardMarginal x'), mul_one]
          _ = 1 := pmf_sum_eq_one' pX') := rfl

/-- Pointwise evaluation of `simJointPMF B W pX'` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem simJointPMF_apply (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (x' : X') (x : X) (y : Y) (y' : Y') :
    simJointPMF B W pX' (x', x, y, y') = pX' x' * B.box (x', y) (x, y') * W x y := rfl

/-- Real-valued pointwise evaluation of `simJointPMF B W pX'`. -/
theorem toReal_simJointPMF_apply (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (x' : X') (x : X) (y : Y) (y' : Y') :
    (simJointPMF B W pX' (x', x, y, y')).toReal =
      (pX' x').toReal * (B.box (x', y) (x, y')).toReal * (W x y).toReal := by
  rw [simJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- Total real-valued probability mass of `simJointPMF B W pX'` equals `1`. -/
theorem sum_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') :
    ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
      (simJointPMF B W pX' (x', x, y, y')).toReal = 1 := by
  have h1 := (simJointPMF B W pX').sum_toReal_eq_one
  simpa only [Fintype.sum_prod_type] using h1

/-- Summing `simJointPMF` over `y'` yields the `(X', X, Y)` marginal
$p(x', x, y) = P_{X'}(x') E(x \mid x') W(y \mid x)$ via no-backward signaling. -/
theorem sum_y'_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (x' : X') (x : X) (y : Y) :
    ∑ y' : Y', (simJointPMF B W pX' (x', x, y, y')).toReal =
      (pX' x').toReal * (B.backwardMarginal x' x).toReal * (W x y).toReal := by
  simp_rw [toReal_simJointPMF_apply, ← Finset.sum_mul, ← Finset.mul_sum,
    B.toReal_sum_snd_box_eq_backwardMarginal]

/-- Summing `simJointPMF` over `y, y'` yields the `(X', X)` marginal
$p(x', x) = P_{X'}(x') E(x \mid x')$. -/
theorem sum_y_y'_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (x' : X') (x : X) :
    ∑ y : Y, ∑ y' : Y', (simJointPMF B W pX' (x', x, y, y')).toReal =
      (pX' x').toReal * (B.backwardMarginal x' x).toReal := by
  simp_rw [sum_y'_toReal_simJointPMF, ← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]

/-- Summing `simJointPMF` over `x, y'` yields the `(X', Y)` marginal
$p(x', y) = P_{X'}(x') p(y \mid x')$. -/
theorem sum_x_y'_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (x' : X') (y : Y) :
    ∑ x : X, ∑ y' : Y', (simJointPMF B W pX' (x', x, y, y')).toReal =
      (pX' x').toReal * (condYGivenX' B W x' y).toReal := by
  simp_rw [sum_y'_toReal_simJointPMF, mul_assoc, ← Finset.mul_sum, toReal_condYGivenX'_apply]

/-- Summing `simJointPMF` over `x', y'` yields the `(X, Y)` marginal
$p(x, y) = P_X(x) W(y \mid x)$. -/
theorem sum_x'_y'_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (x : X) (y : Y) :
    ∑ x' : X', ∑ y' : Y', (simJointPMF B W pX' (x', x, y, y')).toReal =
      (inducedInputPMF B pX' x).toReal * (W x y).toReal := by
  simp_rw [sum_y'_toReal_simJointPMF, ← Finset.sum_mul, toReal_inducedInputPMF_apply]

/-- Summing `simJointPMF` over `x, y` yields the `(X', Y')` marginal
$p(x', y') = P_{X'}(x') W'(y' \mid x')$. -/
theorem sum_x_y_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (x' : X') (y' : Y') :
    ∑ x : X, ∑ y : Y, (simJointPMF B W pX' (x', x, y, y')).toReal =
      (pX' x').toReal * (B.simulatedChannel W x' y').toReal := by
  simp_rw [toReal_simJointPMF_apply, mul_assoc, ← Finset.mul_sum,
    B.toReal_simulatedChannel_apply]

/-- Summing `simJointPMF` over `x', x, y'` yields the `Y` output marginal $p_Y(y)$. -/
theorem sum_x'_x_y'_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (y : Y) :
    ∑ x' : X', ∑ x : X, ∑ y' : Y', (simJointPMF B W pX' (x', x, y, y')).toReal =
      (channelOutputPMF (inducedInputPMF B pX') W y).toReal := by
  rw [Finset.sum_comm]
  simp_rw [sum_x'_y'_toReal_simJointPMF, toReal_channelOutputPMF_apply]

/-- Summing `simJointPMF` over `x', x, y` yields the `Y'` simulated output marginal $p_{Y'}(y')$. -/
theorem sum_x'_x_y_toReal_simJointPMF (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (pX' : PMF X') (y' : Y') :
    ∑ x' : X', ∑ x : X, ∑ y : Y, (simJointPMF B W pX' (x', x, y, y')).toReal =
      (channelOutputPMF pX' (B.simulatedChannel W) y').toReal := by
  simp_rw [sum_x_y_toReal_simJointPMF, toReal_channelOutputPMF_apply]

private lemma pos_factors_of_simJointPMF_pos {B : NonSignalingBox X Y X' Y'}
    {W : DiscreteChannel X Y} {pX' : PMF X'} {x' : X'} {x : X} {y : Y} {y' : Y'}
    (hpos : 0 < (simJointPMF B W pX' (x', x, y, y')).toReal) :
    0 < (pX' x').toReal ∧
      0 < (B.box (x', y) (x, y')).toReal ∧
      0 < (W x y).toReal ∧
      0 < (B.backwardMarginal x' x).toReal ∧
      0 < (inducedInputPMF B pX' x).toReal ∧
      0 < (channelOutputPMF (inducedInputPMF B pX') W y).toReal ∧
      0 < (B.simulatedChannel W x' y').toReal ∧
      0 < (channelOutputPMF pX' (B.simulatedChannel W) y').toReal ∧
      0 < (condYGivenX' B W x' y).toReal := by
  rw [toReal_simJointPMF_apply] at hpos
  have hpX' : 0 < (pX' x').toReal := by
    by_contra h
    have h0 : (pX' x').toReal = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
    simp [h0] at hpos
  have hbox : 0 < (B.box (x', y) (x, y')).toReal := by
    by_contra h
    have h0 : (B.box (x', y) (x, y')).toReal = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
    simp [h0] at hpos
  have hW : 0 < (W x y).toReal := by
    by_contra h
    have h0 : (W x y).toReal = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
    simp [h0] at hpos
  have hE : 0 < (B.backwardMarginal x' x).toReal := by
    rw [← B.toReal_sum_snd_box_eq_backwardMarginal x x' y]
    exact lt_of_lt_of_le hbox (Finset.single_le_sum
      (f := fun y'' : Y' ↦ (B.box (x', y) (x, y'')).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y'))
  have hpX : 0 < (inducedInputPMF B pX' x).toReal := by
    rw [toReal_inducedInputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hpX' hE) (Finset.single_le_sum
      (f := fun x'' : X' ↦ (pX' x'').toReal * (B.backwardMarginal x'' x).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x'))
  have hpY : 0 < (channelOutputPMF (inducedInputPMF B pX') W y).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hpX hW) (Finset.single_le_sum
      (f := fun x'' : X ↦ (inducedInputPMF B pX' x'').toReal * (W x'' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
  have hW' : 0 < (B.simulatedChannel W x' y').toReal := by
    rw [B.toReal_simulatedChannel_apply]
    have hinner : (B.box (x', y) (x, y')).toReal * (W x y).toReal ≤
        ∑ y'' : Y, (B.box (x', y'') (x, y')).toReal * (W x y'').toReal :=
      Finset.single_le_sum
        (f := fun y'' : Y ↦ (B.box (x', y'') (x, y')).toReal * (W x y'').toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ y)
    exact lt_of_lt_of_le (mul_pos hbox hW) (hinner.trans (Finset.single_le_sum
      (f := fun x'' : X ↦ ∑ y'' : Y, (B.box (x', y'') (x'', y')).toReal * (W x'' y'').toReal)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_univ x)))
  have hpY' : 0 < (channelOutputPMF pX' (B.simulatedChannel W) y').toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact lt_of_lt_of_le (mul_pos hpX' hW') (Finset.single_le_sum
      (f := fun x'' : X' ↦ (pX' x'').toReal * (B.simulatedChannel W x'' y').toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x'))
  have hcond : 0 < (condYGivenX' B W x' y).toReal := by
    rw [toReal_condYGivenX'_apply]
    exact lt_of_lt_of_le (mul_pos hE hW) (Finset.single_le_sum
      (f := fun x'' : X ↦ (B.backwardMarginal x' x'').toReal * (W x'' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
  exact ⟨hpX', hbox, hW, hE, hpX, hpY, hW', hpY', hcond⟩

end InducedAndJoint

/-! ### Chain-rule decomposition and log-ratio identity -/

section ChainRuleAndLogRatio

open MeasureTheory ProbabilityTheory

private lemma toMeasure_real_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (S : Set Ω) :
    p.toMeasure.real S = ∑ ω : Ω, S.indicator (fun x ↦ (p x).toReal) ω := by
  classical
  conv_lhs =>
    rw [Measure.real, show S = ((Finset.univ.filter (· ∈ S) : Finset Ω) : Set Ω) by ext ω; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum fun ω _ ↦ measure_ne_top _ _,
      Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ S
  · simp [hω, p.toMeasure_apply_singleton ω (measurableSet_singleton ω)]
  · simp [hω]

private lemma map_XY_simJointPMF {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    (simJointPMF B W pX').map (fun ω : X' × X × Y × Y' ↦ (ω.2.1, ω.2.2.1)) =
      channelJointPMF (inducedInputPMF B pX') W := by
  classical
  ext ⟨x₀, y₀⟩
  rw [PMF.map_apply, tsum_fintype, channelJointPMF_apply, inducedInputPMF_apply, Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type, simJointPMF_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single x₀]
  · rw [Finset.sum_comm, Finset.sum_eq_single y₀]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [← B.sum_snd_box_eq_backwardMarginal x₀ x' y₀, Finset.mul_sum, Finset.sum_mul]
    · intro y _ hy
      refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
      simp [hy.symm]
    · intro hy₀
      exact False.elim (hy₀ (Finset.mem_univ y₀))
  · intro x _ hx
    refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun y' _ ↦ ?_
    simp [hx.symm]
  · intro hx₀
    exact False.elim (hx₀ (Finset.mem_univ x₀))

private lemma map_X'Y'_simJointPMF {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    (simJointPMF B W pX').map (fun ω : X' × X × Y × Y' ↦ (ω.1, ω.2.2.2)) =
      channelJointPMF pX' (B.simulatedChannel W) := by
  classical
  ext ⟨x'₀, y'₀⟩
  rw [PMF.map_apply, tsum_fintype, channelJointPMF_apply, B.simulatedChannel_apply, Finset.mul_sum]
  simp_rw [Fintype.sum_prod_type, simJointPMF_apply]
  rw [Finset.sum_eq_single x'₀]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single y'₀]
    · simp only [↓reduceIte]; ring
    · intro y' _ hy'
      simp [hy'.symm]
    · intro hy'₀
      exact False.elim (hy'₀ (Finset.mem_univ y'₀))
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun y' _ ↦ ?_
    simp [hx'.symm]
  · intro hx'₀
    exact False.elim (hx'₀ (Finset.mem_univ x'₀))

/-- Markov property $I(X'; Y \mid X) = 0$ on the four-variable joint distribution `simJointPMF`. -/
theorem simJointPMF_markov_condMutualInfo {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace X'] [MeasurableSingletonClass X']
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    condMutualInfoRVReal Prod.fst (fun ω : X' × X × Y × Y' ↦ ω.2.2.1)
      (fun ω : X' × X × Y × Y' ↦ ω.2.1) (simJointPMF B W pX').toMeasure = 0 := by
  rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  intro x' y x
  simp_rw [toMeasure_real_eq_sum, Fintype.sum_prod_type]
  have h1 : (∑ a : X', ∑ b : X, ∑ c : Y, ∑ d : Y',
      (Prod.fst ⁻¹' {x'} ∩ ((fun ω : X' × X × Y × Y' ↦ ω.2.2.1) ⁻¹' {y} ∩
        (fun ω : X' × X × Y × Y' ↦ ω.2.1) ⁻¹' {x})).indicator
        (fun ω ↦ (simJointPMF B W pX' ω).toReal) (a, b, c, d)) =
      (pX' x').toReal * (B.backwardMarginal x' x).toReal * (W x y).toReal := by
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_self,
            Set.indicator_of_mem]
          exact sum_y'_toReal_simJointPMF B W pX' x' x y
        · intro c _ hc
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          exact Set.indicator_of_notMem (by simp [hc]) _
        · intro hy
          exact False.elim (hy (Finset.mem_univ y))
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        exact Set.indicator_of_notMem (by simp [hb]) _
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun d _ ↦ ?_
      exact Set.indicator_of_notMem (by simp [ha]) _
    · intro hx'
      exact False.elim (hx' (Finset.mem_univ x'))
  have h2 : (∑ a : X', ∑ b : X, ∑ c : Y, ∑ d : Y',
      ((fun ω : X' × X × Y × Y' ↦ ω.2.1) ⁻¹' {x}).indicator
        (fun ω ↦ (simJointPMF B W pX' ω).toReal) (a, b, c, d)) =
      (inducedInputPMF B pX' x).toReal := by
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
      simp_rw [sum_y_y'_toReal_simJointPMF, toReal_inducedInputPMF_apply]
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun d _ ↦ ?_
      exact Set.indicator_of_notMem (by simp [hb]) _
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  have h3 : (∑ a : X', ∑ b : X, ∑ c : Y, ∑ d : Y',
      (Prod.fst ⁻¹' {x'} ∩ (fun ω : X' × X × Y × Y' ↦ ω.2.1) ⁻¹' {x}).indicator
        (fun ω ↦ (simJointPMF B W pX' ω).toReal) (a, b, c, d)) =
      (pX' x').toReal * (B.backwardMarginal x' x).toReal := by
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single x]
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_self,
          Set.indicator_of_mem]
        exact sum_y_y'_toReal_simJointPMF B W pX' x' x
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        exact Set.indicator_of_notMem (by simp [hb]) _
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun d _ ↦ ?_
      exact Set.indicator_of_notMem (by simp [ha]) _
    · intro hx'
      exact False.elim (hx' (Finset.mem_univ x'))
  have h4 : (∑ a : X', ∑ b : X, ∑ c : Y, ∑ d : Y',
      ((fun ω : X' × X × Y × Y' ↦ ω.2.2.1) ⁻¹' {y} ∩
        (fun ω : X' × X × Y × Y' ↦ ω.2.1) ⁻¹' {x}).indicator
        (fun ω ↦ (simJointPMF B W pX' ω).toReal) (a, b, c, d)) =
      (inducedInputPMF B pX' x).toReal * (W x y).toReal := by
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · rw [Finset.sum_comm, Finset.sum_eq_single y]
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_self,
          Set.indicator_of_mem]
        exact sum_x'_y'_toReal_simJointPMF B W pX' x y
      · intro c _ hc
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        exact Set.indicator_of_notMem (by simp [hc]) _
      · intro hy
        exact False.elim (hy (Finset.mem_univ y))
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun d _ ↦ ?_
      exact Set.indicator_of_notMem (by simp [hb]) _
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  rw [h1, h2, h3, h4]
  ring

/-- Chain-rule identity
$I_{\mathrm{nat}}(X; Y) - I_{\mathrm{nat}}(X'; Y') = I(X; Y \mid X') + H(X' \mid Y') - H(X' \mid Y)$
on the four-variable joint distribution `simJointPMF`. -/
theorem simJointPMF_chain_rule_identity {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace X'] [MeasurableSingletonClass X']
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    channelMutualInfoNat (inducedInputPMF B pX') W -
        channelMutualInfoNat pX' (B.simulatedChannel W) =
      condMutualInfoRVReal (fun ω : X' × X × Y × Y' ↦ ω.2.1)
          (fun ω : X' × X × Y × Y' ↦ ω.2.2.1) Prod.fst (simJointPMF B W pX').toMeasure +
        condEntropyRVReal Prod.fst (fun ω : X' × X × Y × Y' ↦ ω.2.2.2)
          (simJointPMF B W pX').toMeasure -
        condEntropyRVReal Prod.fst (fun ω : X' × X × Y × Y' ↦ ω.2.2.1)
          (simJointPMF B W pX').toMeasure := by
  let P := (simJointPMF B W pX').toMeasure
  let rvX' : X' × X × Y × Y' → X' := Prod.fst
  let rvX : X' × X × Y × Y' → X := fun ω ↦ ω.2.1
  let rvY : X' × X × Y × Y' → Y := fun ω ↦ ω.2.2.1
  let rvY' : X' × X × Y × Y' → Y' := fun ω ↦ ω.2.2.2
  have hX' : AEMeasurable rvX' P := Measurable.of_discrete.aemeasurable
  have hX : AEMeasurable rvX P := Measurable.of_discrete.aemeasurable
  have hY : AEMeasurable rvY P := Measurable.of_discrete.aemeasurable
  have hY' : AEMeasurable rvY' P := Measurable.of_discrete.aemeasurable
  have hMI_XY : (mutualInfoRV rvX rvY P).toReal =
      channelMutualInfoNat (inducedInputPMF B pX') W := by
    rw [mutualInfoRV_def]
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, map_XY_simJointPMF,
      channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, ← toReal_mutualInfo_channelJointPMF,
      mul_div_cancel₀ _ log_two_pos'.ne']
  have hMI_X'Y' : (mutualInfoRV rvX' rvY' P).toReal =
      channelMutualInfoNat pX' (B.simulatedChannel W) := by
    rw [mutualInfoRV_def]
    dsimp only [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, map_X'Y'_simJointPMF,
      channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, ← toReal_mutualInfo_channelJointPMF,
      mul_div_cancel₀ _ log_two_pos'.ne']
  have hswapY : condEntropyRVReal rvX' (fun ω ↦ (rvY ω, rvY' ω)) P =
      condEntropyRVReal rvX' (fun ω ↦ (rvY' ω, rvY ω)) P := by
    change _ = condEntropyRVReal rvX' (MeasurableEquiv.prodComm ∘ fun ω ↦ (rvY ω, rvY' ω)) P
    exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hX' (hY.prodMk hY')).symm
  have hswapX : condEntropyRVReal rvY (fun ω ↦ (rvX' ω, rvX ω)) P =
      condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvX' ω)) P := by
    change _ = condEntropyRVReal rvY (MeasurableEquiv.prodComm ∘ fun ω ↦ (rvX' ω, rvX ω)) P
    exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hX'.prodMk hX)).symm
  have hchain1 : (mutualInfoRV rvX' rvY P).toReal + condMutualInfoRVReal rvX' rvY' rvY P =
      (mutualInfoRV rvX' rvY' P).toReal + condMutualInfoRVReal rvX' rvY rvY' P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX' hY,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX' hY',
      condMutualInfoRVReal_eq_cond_sub hX' hY' hY,
      condMutualInfoRVReal_eq_cond_sub hX' hY hY', hswapY]
    ring
  have hchain2 : (mutualInfoRV rvX' rvY P).toReal + condMutualInfoRVReal rvX rvY rvX' P =
      (mutualInfoRV rvX rvY P).toReal + condMutualInfoRVReal rvX' rvY rvX P := by
    have hcomm1 : condMutualInfoRVReal rvX rvY rvX' P = condMutualInfoRVReal rvY rvX rvX' P :=
      condMutualInfoRVReal_comm hX hY hX'
    have hcomm2 : condMutualInfoRVReal rvX' rvY rvX P = condMutualInfoRVReal rvY rvX' rvX P :=
      condMutualInfoRVReal_comm hX' hY hX
    rw [hcomm1, hcomm2,
      toReal_mutualInfoRV_eq_add_sub_joint hX' hY,
      shannonEntropyRVReal_prod_eq_left hX' hY,
      toReal_mutualInfoRV_eq_add_sub_joint hX hY,
      shannonEntropyRVReal_prod_eq_left hX hY,
      condMutualInfoRVReal_eq_cond_sub hY hX hX',
      condMutualInfoRVReal_eq_cond_sub hY hX' hX, hswapX]
    ring
  have hmarkov : condMutualInfoRVReal rvX' rvY rvX P = 0 :=
    simJointPMF_markov_condMutualInfo B W pX'
  have hdiff : condMutualInfoRVReal rvX' rvY rvY' P - condMutualInfoRVReal rvX' rvY' rvY P =
      condEntropyRVReal rvX' rvY' P - condEntropyRVReal rvX' rvY P := by
    rw [condMutualInfoRVReal_eq_cond_sub hX' hY hY',
      condMutualInfoRVReal_eq_cond_sub hX' hY' hY, hswapY]
    ring
  change channelMutualInfoNat (inducedInputPMF B pX') W -
      channelMutualInfoNat pX' (B.simulatedChannel W) =
    condMutualInfoRVReal rvX rvY rvX' P + condEntropyRVReal rvX' rvY' P -
      condEntropyRVReal rvX' rvY P
  linarith

private lemma condEntropy_channelJointPMF_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF α) (K : DiscreteChannel α β) :
    pmfShannonEntropyReal (channelJointPMF q K) -
        pmfShannonEntropyReal (channelOutputPMF q K) =
      - ∑ a : α, ∑ b : β, ((q a).toReal * (K a b).toReal) *
          Real.log (((q a).toReal * (K a b).toReal) / (channelOutputPMF q K b).toReal) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, pmfShannonEntropyReal_def]
  have hout : (∑ b : β, Real.negMulLog (channelOutputPMF q K b).toReal) =
      ∑ a : α, ∑ b : β, ((q a).toReal * (K a b).toReal) *
        (- Real.log (channelOutputPMF q K b).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply, Real.negMulLog_def]
    ring
  rw [hout, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]
  set u := (q a).toReal * (K a b).toReal
  set v := (channelOutputPMF q K b).toReal
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < u :=
      lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hu)
    have hv_pos : 0 < v := by
      rw [show v = ∑ a' : α, (q a').toReal * (K a' b).toReal from
        toReal_channelOutputPMF_apply q K b]
      exact lt_of_lt_of_le hu_pos (Finset.single_le_sum
        (f := fun a' : α ↦ (q a').toReal * (K a' b).toReal)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ a))
    rw [Real.negMulLog_def, Real.log_div hu_pos.ne' hv_pos.ne']
    ring

/-- Pure-`PMF` conditional-entropy form of the mutual-information difference
$I_{\mathrm{nat}}(X; Y) - I_{\mathrm{nat}}(X'; Y') =
I(X; Y \mid X') + H(X' \mid Y') - H(X' \mid Y)$. -/
theorem channelMutualInfoNat_sub_eq_cond_entropy {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    channelMutualInfoNat (inducedInputPMF B pX') W -
        channelMutualInfoNat pX' (B.simulatedChannel W) =
      (∑ x' : X', (pX' x').toReal * channelMutualInfoNat (B.backwardMarginal x') W) +
        (pmfShannonEntropyReal (channelJointPMF pX' (B.simulatedChannel W)) -
          pmfShannonEntropyReal (channelOutputPMF pX' (B.simulatedChannel W))) -
        (pmfShannonEntropyReal (channelJointPMF pX' (condYGivenX' B W)) -
          pmfShannonEntropyReal (channelOutputPMF (inducedInputPMF B pX') W)) := by
  have h1 : channelMutualInfoNat (inducedInputPMF B pX') W =
      pmfShannonEntropyReal (channelOutputPMF (inducedInputPMF B pX') W) -
        ∑ x' : X', (pX' x').toReal *
          ∑ x : X, (B.backwardMarginal x' x).toReal * pmfShannonEntropyReal (W x) := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    congr 1
    simp_rw [toReal_inducedInputPMF_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
  have h2 : (∑ x' : X', (pX' x').toReal * channelMutualInfoNat (B.backwardMarginal x') W) =
      (∑ x' : X', (pX' x').toReal * pmfShannonEntropyReal (condYGivenX' B W x')) -
        ∑ x' : X', (pX' x').toReal *
          ∑ x : X, (B.backwardMarginal x' x).toReal * pmfShannonEntropyReal (W x) := by
    simp_rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, condYGivenX'_def, mul_sub,
      Finset.sum_sub_distrib]
  have h3 : channelMutualInfoNat pX' (B.simulatedChannel W) =
      pmfShannonEntropyReal (channelOutputPMF pX' (B.simulatedChannel W)) -
        ∑ x' : X', (pX' x').toReal * pmfShannonEntropyReal (B.simulatedChannel W x') :=
    channelMutualInfoNat_eq_sub_pmfShannonEntropyReal pX' (B.simulatedChannel W)
  have h4 : pmfShannonEntropyReal (channelJointPMF pX' (B.simulatedChannel W)) =
      pmfShannonEntropyReal pX' +
        ∑ x' : X', (pX' x').toReal * pmfShannonEntropyReal (B.simulatedChannel W x') :=
    pmfShannonEntropyReal_channelJointPMF pX' (B.simulatedChannel W)
  have h5 : pmfShannonEntropyReal (channelJointPMF pX' (condYGivenX' B W)) =
      pmfShannonEntropyReal pX' +
        ∑ x' : X', (pX' x').toReal * pmfShannonEntropyReal (condYGivenX' B W x') :=
    pmfShannonEntropyReal_channelJointPMF pX' (condYGivenX' B W)
  linarith

/-- Log-ratio factor
$A(x', x, y, y') = \frac{W(y \mid x) p(y')}{p(y) W'(y' \mid x')}$ appearing in the integral
representation of $I_{\mathrm{nat}}(X; Y) - I_{\mathrm{nat}}(X'; Y')$. -/
def simLogRatioArg {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X')
    (x' : X') (x : X) (y : Y) (y' : Y') : ℝ :=
  ((W x y).toReal * (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) /
    ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
      (B.simulatedChannel W x' y').toReal)

/-- Definitional unfolding of `simLogRatioArg`. -/
lemma simLogRatioArg_def {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X')
    (x' : X') (x : X) (y : Y) (y' : Y') :
    simLogRatioArg B W pX' x' x y y' =
      ((W x y).toReal * (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) /
        ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
          (B.simulatedChannel W x' y').toReal) := rfl

/-- Strict positivity of `simLogRatioArg B W pX' x' x y y'` on positive-probability tuples. -/
theorem simLogRatioArg_pos {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X')
    {x' : X'} {x : X} {y : Y} {y' : Y'}
    (hpos : 0 < (simJointPMF B W pX' (x', x, y, y')).toReal) :
    0 < simLogRatioArg B W pX' x' x y y' := by
  obtain ⟨_, _, hW, _, _, hpY, hW', hpY', _⟩ := pos_factors_of_simJointPMF_pos hpos
  rw [simLogRatioArg_def]
  exact div_pos (mul_pos hW hpY') (mul_pos hpY hW')

/-- Exact log-ratio identity for $I_{\mathrm{nat}}(X; Y) - I_{\mathrm{nat}}(X'; Y')$:
$$I_{\mathrm{nat}}(P_X, W) - I_{\mathrm{nat}}(P_{X'}, W') =
  \sum_{x', x, y, y'} p(x', x, y, y') \log A(x', x, y, y').$$ -/
theorem channelMutualInfoNat_sub_eq_sum_log {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    channelMutualInfoNat (inducedInputPMF B pX') W -
        channelMutualInfoNat pX' (B.simulatedChannel W) =
      ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
        (simJointPMF B W pX' (x', x, y, y')).toReal *
          Real.log (simLogRatioArg B W pX' x' x y y') := by
  rw [channelMutualInfoNat_sub_eq_cond_entropy]
  have hterm1 :
      (∑ x' : X', (pX' x').toReal * channelMutualInfoNat (B.backwardMarginal x') W) =
        ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
          (simJointPMF B W pX' (x', x, y, y')).toReal *
            Real.log ((W x y).toReal / (condYGivenX' B W x' y).toReal) := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [channelMutualInfoNat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, sum_y'_toReal_simJointPMF, condYGivenX'_def]
    ring
  have hterm2 :
      pmfShannonEntropyReal (channelJointPMF pX' (B.simulatedChannel W)) -
          pmfShannonEntropyReal (channelOutputPMF pX' (B.simulatedChannel W)) =
        - ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
          (simJointPMF B W pX' (x', x, y, y')).toReal *
            Real.log (((pX' x').toReal * (B.simulatedChannel W x' y').toReal) /
              (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
    rw [condEntropy_channelJointPMF_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    calc ∑ y' : Y', ((pX' x').toReal * (B.simulatedChannel W x' y').toReal) *
            Real.log (((pX' x').toReal * (B.simulatedChannel W x' y').toReal) /
              (channelOutputPMF pX' (B.simulatedChannel W) y').toReal)
        = ∑ y' : Y', ∑ x : X, ∑ y : Y,
            (simJointPMF B W pX' (x', x, y, y')).toReal *
              Real.log (((pX' x').toReal * (B.simulatedChannel W x' y').toReal) /
                (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [← sum_x_y_toReal_simJointPMF]
            simp_rw [Finset.sum_mul]
      _ = ∑ x : X, ∑ y : Y, ∑ y' : Y',
            (simJointPMF B W pX' (x', x, y, y')).toReal *
              Real.log (((pX' x').toReal * (B.simulatedChannel W x' y').toReal) /
                (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  have hterm3 :
      pmfShannonEntropyReal (channelJointPMF pX' (condYGivenX' B W)) -
          pmfShannonEntropyReal (channelOutputPMF (inducedInputPMF B pX') W) =
        - ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
          (simJointPMF B W pX' (x', x, y, y')).toReal *
            Real.log (((pX' x').toReal * (condYGivenX' B W x' y).toReal) /
              (channelOutputPMF (inducedInputPMF B pX') W y).toReal) := by
    have hcond := condEntropy_channelJointPMF_eq_sum pX' (condYGivenX' B W)
    rw [channelOutputPMF_condYGivenX'] at hcond
    rw [hcond]
    congr 1
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    calc ∑ y : Y, ((pX' x').toReal * (condYGivenX' B W x' y).toReal) *
            Real.log (((pX' x').toReal * (condYGivenX' B W x' y).toReal) /
              (channelOutputPMF (inducedInputPMF B pX') W y).toReal)
        = ∑ y : Y, ∑ x : X, ∑ y' : Y',
            (simJointPMF B W pX' (x', x, y, y')).toReal *
              Real.log (((pX' x').toReal * (condYGivenX' B W x' y).toReal) /
                (channelOutputPMF (inducedInputPMF B pX') W y).toReal) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← sum_x_y'_toReal_simJointPMF]
            simp_rw [Finset.sum_mul]
      _ = ∑ x : X, ∑ y : Y, ∑ y' : Y',
            (simJointPMF B W pX' (x', x, y, y')).toReal *
              Real.log (((pX' x').toReal * (condYGivenX' B W x' y).toReal) /
                (channelOutputPMF (inducedInputPMF B pX') W y).toReal) := Finset.sum_comm
  rw [hterm1, hterm2, hterm3, sub_neg_eq_add]
  simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  by_cases hp : (simJointPMF B W pX' (x', x, y, y')).toReal = 0
  · rw [hp, zero_mul, zero_mul, zero_mul, zero_mul, neg_zero, add_zero, add_zero]
  · have hpos : 0 < (simJointPMF B W pX' (x', x, y, y')).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    obtain ⟨hpX', _, hW, _, _, hpY, hW', hpY', hcond⟩ := pos_factors_of_simJointPMF_pos hpos
    rw [simLogRatioArg_def,
      Real.log_div hW.ne' hcond.ne',
      Real.log_div (mul_pos hpX' hW').ne' hpY'.ne',
      Real.log_div (mul_pos hpX' hcond).ne' hpY.ne',
      Real.log_mul hpX'.ne' hW'.ne',
      Real.log_mul hpX'.ne' hcond.ne',
      Real.log_div (mul_pos hW hpY').ne' (mul_pos hpY hW').ne',
      Real.log_mul hW.ne' hpY'.ne',
      Real.log_mul hpY.ne' hW'.ne']
    ring

/-- Filtered positive-support form of `channelMutualInfoNat_sub_eq_sum_log` matching the support
convention $p(x', x, y, y') > 0$. -/
theorem channelMutualInfoNat_sub_eq_sum_log_pos_support {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    channelMutualInfoNat (inducedInputPMF B pX') W -
        channelMutualInfoNat pX' (B.simulatedChannel W) =
      ∑ z ∈ Finset.univ.filter
          (fun z : X' × X × Y × Y' ↦ 0 < (simJointPMF B W pX' z).toReal),
        (simJointPMF B W pX' z).toReal *
          Real.log (simLogRatioArg B W pX' z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  rw [channelMutualInfoNat_sub_eq_sum_log, Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  split_ifs with hpos
  · rfl
  · have h0 : (simJointPMF B W pX' (x', x, y, y')).toReal = 0 :=
      le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
    rw [h0, zero_mul]

end ChainRuleAndLogRatio

/-! ### Concavity bound, no-forward signaling cancellation, and capacity monotonicity -/

section MonotonicityProof

/-- Lower bound via $\log t \ge 1 - t^{-1}$ (`Real.one_sub_inv_le_log_of_pos`):
$$1 - \sum_{x', x, y, y'} p(x', x, y, y') A(x', x, y, y')^{-1} \le
  I_{\mathrm{nat}}(P_X, W) - I_{\mathrm{nat}}(P_{X'}, W').$$ -/
theorem one_sub_sum_inv_le_channelMutualInfoNat_sub {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    1 - ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
        (simJointPMF B W pX' (x', x, y, y')).toReal *
          (simLogRatioArg B W pX' x' x y y')⁻¹ ≤
      channelMutualInfoNat (inducedInputPMF B pX') W -
        channelMutualInfoNat pX' (B.simulatedChannel W) := by
  rw [channelMutualInfoNat_sub_eq_sum_log]
  have hsum : (1 - ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
      (simJointPMF B W pX' (x', x, y, y')).toReal *
        (simLogRatioArg B W pX' x' x y y')⁻¹) =
      ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
        (simJointPMF B W pX' (x', x, y, y')).toReal *
          (1 - (simLogRatioArg B W pX' x' x y y')⁻¹) := by
    conv_lhs => rw [← sum_toReal_simJointPMF B W pX']
    simp_rw [← Finset.sum_sub_distrib, ← mul_one_sub]
  rw [hsum]
  refine Finset.sum_le_sum fun x' _ ↦ Finset.sum_le_sum fun x _ ↦
    Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun y' _ ↦ ?_
  by_cases hp : (simJointPMF B W pX' (x', x, y, y')).toReal = 0
  · rw [hp, zero_mul, zero_mul]
  · have hpos : 0 < (simJointPMF B W pX' (x', x, y, y')).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    exact mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (simLogRatioArg_pos B W pX' hpos))
      ENNReal.toReal_nonneg

private lemma simJointPMF_mul_inv_simLogRatioArg_le {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X')
    (x' : X') (x : X) (y : Y) (y' : Y') :
    (simJointPMF B W pX' (x', x, y, y')).toReal * (simLogRatioArg B W pX' x' x y y')⁻¹ ≤
      (pX' x').toReal * (B.box (x', y) (x, y')).toReal *
        ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
          (B.simulatedChannel W x' y').toReal /
          (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
  by_cases hp : (simJointPMF B W pX' (x', x, y, y')).toReal = 0
  · rw [hp, zero_mul]
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  · have hpos : 0 < (simJointPMF B W pX' (x', x, y, y')).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    obtain ⟨_, _, hW, _, _, hpY, hW', hpY', _⟩ := pos_factors_of_simJointPMF_pos hpos
    rw [toReal_simJointPMF_apply, simLogRatioArg_def, inv_div]
    have heq : (pX' x').toReal * (B.box (x', y) (x, y')).toReal * (W x y).toReal *
        ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
          (B.simulatedChannel W x' y').toReal /
          ((W x y).toReal * (channelOutputPMF pX' (B.simulatedChannel W) y').toReal)) =
        (pX' x').toReal * (B.box (x', y) (x, y')).toReal *
          ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
            (B.simulatedChannel W x' y').toReal /
            (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
      have hW_ne : (W x y).toReal ≠ 0 := hW.ne'
      have hpY'_ne : (channelOutputPMF pX' (B.simulatedChannel W) y').toReal ≠ 0 := hpY'.ne'
      field_simp
    exact le_of_eq heq

/-- Cancellation and no-forward signaling bound:
$$\sum_{x', x, y, y'} p(x', x, y, y') A(x', x, y, y')^{-1} \le 1.$$ -/
theorem sum_joint_mul_inv_simLogRatioArg_le_one {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
      (simJointPMF B W pX' (x', x, y, y')).toReal *
        (simLogRatioArg B W pX' x' x y y')⁻¹ ≤ 1 := by
  obtain ⟨x'₀, _⟩ := pX'.support_nonempty
  have _ : Nonempty X' := ⟨x'₀⟩
  have h1 : (∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
      (simJointPMF B W pX' (x', x, y, y')).toReal *
        (simLogRatioArg B W pX' x' x y y')⁻¹) ≤
      ∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
        (pX' x').toReal * (B.box (x', y) (x, y')).toReal *
          ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
            (B.simulatedChannel W x' y').toReal /
            (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) :=
    Finset.sum_le_sum fun x' _ ↦ Finset.sum_le_sum fun x _ ↦
      Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun y' _ ↦
        simJointPMF_mul_inv_simLogRatioArg_le B W pX' x' x y y'
  have h2 : (∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
      (pX' x').toReal * (B.box (x', y) (x, y')).toReal *
        ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
          (B.simulatedChannel W x' y').toReal /
          (channelOutputPMF pX' (B.simulatedChannel W) y').toReal)) =
      ∑ y' : Y',
        (∑ y : Y, (channelOutputPMF (inducedInputPMF B pX') W y).toReal *
          (B.forwardMarginal y y').toReal) *
        (∑ x' : X', (pX' x').toReal * (B.simulatedChannel W x' y').toReal /
          (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
    calc (∑ x' : X', ∑ x : X, ∑ y : Y, ∑ y' : Y',
            (pX' x').toReal * (B.box (x', y) (x, y')).toReal *
              ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
                (B.simulatedChannel W x' y').toReal /
                (channelOutputPMF pX' (B.simulatedChannel W) y').toReal))
        = ∑ x' : X', ∑ y' : Y',
            ((pX' x').toReal * (B.simulatedChannel W x' y').toReal /
              (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) *
            ∑ y : Y, (channelOutputPMF (inducedInputPMF B pX') W y).toReal *
              ∑ x : X, (B.box (x', y) (x, y')).toReal := by
            refine Finset.sum_congr rfl fun x' _ ↦ ?_
            rw [Finset.sum_comm]
            have hswap : (∑ y : Y, ∑ x : X, ∑ y' : Y',
                (pX' x').toReal * (B.box (x', y) (x, y')).toReal *
                  ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
                    (B.simulatedChannel W x' y').toReal /
                    (channelOutputPMF pX' (B.simulatedChannel W) y').toReal)) =
                ∑ y' : Y', ∑ y : Y, ∑ x : X,
                  (pX' x').toReal * (B.box (x', y) (x, y')).toReal *
                    ((channelOutputPMF (inducedInputPMF B pX') W y).toReal *
                      (B.simulatedChannel W x' y').toReal /
                      (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
              rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm, Finset.sum_comm]
            rw [hswap]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x' : X', ∑ y' : Y',
            ((pX' x').toReal * (B.simulatedChannel W x' y').toReal /
              (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) *
            ∑ y : Y, (channelOutputPMF (inducedInputPMF B pX') W y).toReal *
              (B.forwardMarginal y y').toReal := by
            refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [B.toReal_sum_fst_box_eq_forwardMarginal y y' x']
      _ = ∑ y' : Y',
            (∑ y : Y, (channelOutputPMF (inducedInputPMF B pX') W y).toReal *
              (B.forwardMarginal y y').toReal) *
            (∑ x' : X', (pX' x').toReal * (B.simulatedChannel W x' y').toReal /
              (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x' _ ↦ mul_comm _ _
  have hinner : ∀ y' : Y',
      (∑ x' : X', (pX' x').toReal * (B.simulatedChannel W x' y').toReal /
        (channelOutputPMF pX' (B.simulatedChannel W) y').toReal) ≤ 1 := by
    intro y'
    set denom := (channelOutputPMF pX' (B.simulatedChannel W) y').toReal
    have hdenom_eq : denom = ∑ x' : X', (pX' x').toReal * (B.simulatedChannel W x' y').toReal :=
      toReal_channelOutputPMF_apply pX' (B.simulatedChannel W) y'
    by_cases h0 : denom = 0
    · rw [h0] at hdenom_eq
      have hterm0 : ∀ x' ∈ Finset.univ,
          (pX' x').toReal * (B.simulatedChannel W x' y').toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hdenom_eq.symm
      have hsum0 :
          (∑ x' : X', (pX' x').toReal * (B.simulatedChannel W x' y').toReal / denom) = 0 :=
        Finset.sum_eq_zero fun x' hx' ↦ by rw [hterm0 x' hx', zero_div]
      rw [hsum0]
      exact zero_le_one
    · have hpos : 0 < denom := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      rw [← Finset.sum_div, ← hdenom_eq, div_self hpos.ne']
  have h3 : (∑ y' : Y',
      (∑ y : Y, (channelOutputPMF (inducedInputPMF B pX') W y).toReal *
        (B.forwardMarginal y y').toReal) *
      (∑ x' : X', (pX' x').toReal * (B.simulatedChannel W x' y').toReal /
        (channelOutputPMF pX' (B.simulatedChannel W) y').toReal)) ≤
      ∑ y' : Y', ∑ y : Y, (channelOutputPMF (inducedInputPMF B pX') W y).toReal *
        (B.forwardMarginal y y').toReal := by
    refine Finset.sum_le_sum fun y' _ ↦ ?_
    exact mul_le_of_le_one_right
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (hinner y')
  have h4 : (∑ y' : Y', ∑ y : Y, (channelOutputPMF (inducedInputPMF B pX') W y).toReal *
      (B.forwardMarginal y y').toReal) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (B.forwardMarginal _).sum_toReal_eq_one, mul_one,
      (channelOutputPMF (inducedInputPMF B pX') W).sum_toReal_eq_one]
  exact h1.trans (h2.trans_le (h3.trans_eq h4))

/-- Natural-logarithm mutual information data-processing inequality under non-signaling simulation:
for every input distribution `pX' : PMF X'`,
`channelMutualInfoNat pX' (B.simulatedChannel W) ≤`
`channelMutualInfoNat (inducedInputPMF B pX') W`. -/
theorem channelMutualInfoNat_simulatedChannel_le {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    channelMutualInfoNat pX' (B.simulatedChannel W) ≤
      channelMutualInfoNat (inducedInputPMF B pX') W := by
  have h1 := one_sub_sum_inv_le_channelMutualInfoNat_sub B W pX'
  have h2 := sum_joint_mul_inv_simLogRatioArg_le_one B W pX'
  linarith

/-- Base-$2$ mutual information data-processing inequality under non-signaling simulation:
for every input distribution `pX' : PMF X'`,
`channelMutualInfo pX' (B.simulatedChannel W) ≤ channelMutualInfo (inducedInputPMF B pX') W`. -/
theorem channelMutualInfo_simulatedChannel_le {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (W : DiscreteChannel X Y) (pX' : PMF X') :
    channelMutualInfo pX' (B.simulatedChannel W) ≤
      channelMutualInfo (inducedInputPMF B pX') W := by
  have hnat := channelMutualInfoNat_simulatedChannel_le B W pX'
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    channelMutualInfoNat_eq_log_two_mul_channelMutualInfo] at hnat
  exact le_of_mul_le_mul_left hnat log_two_pos'

/-- Natural-logarithm Shannon capacity is monotone under non-signaling channel simulation:
if `NonSignalingSimulable W' W`, then `natInfoCapacity W' ≤ natInfoCapacity W`. -/
theorem natInfoCapacity_le_of_nonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) :
    natInfoCapacity W' ≤ natInfoCapacity W := by
  rcases isEmpty_or_nonempty X' with hEmpty' | hNonempty'
  · have hemptyPMF : IsEmpty (PMF X') := ⟨fun p ↦ by
      obtain ⟨x', _⟩ := p.support_nonempty
      exact IsEmpty.false x'⟩
    have hW' : natInfoCapacity W' = 0 := by
      rw [natInfoCapacity_def, Set.range_eq_empty, Real.sSup_empty]
    rw [hW']
    rcases isEmpty_or_nonempty X with hEmpty | hNonempty
    · have hemptyPMFX : IsEmpty (PMF X) := ⟨fun p ↦ by
        obtain ⟨x, _⟩ := p.support_nonempty
        exact IsEmpty.false x⟩
      rw [natInfoCapacity_def, Set.range_eq_empty, Real.sSup_empty]
    · exact natInfoCapacity_nonneg W
  · obtain ⟨B, rfl⟩ := h
    obtain ⟨pX'₀, _, hpX'₀⟩ := exists_isMaxOn_channelMutualInfoNat (B.simulatedChannel W)
    exact hpX'₀.symm.trans_le
      ((channelMutualInfoNat_simulatedChannel_le B W pX'₀).trans
        (channelMutualInfoNat_le_natInfoCapacity (inducedInputPMF B pX'₀) W))

/-- **Monotonicity of Shannon capacity under non-signaling simulation** (order $\alpha = 1$):
if `W'` is non-signaling simulable from `W`, then `infoCapacity W' ≤ infoCapacity W`. -/
theorem infoCapacity_le_of_nonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) :
    infoCapacity W' ≤ infoCapacity W := by
  have hnat := natInfoCapacity_le_of_nonSignalingSimulable h
  rw [natInfoCapacity_eq_log_two_mul_infoCapacity,
    natInfoCapacity_eq_log_two_mul_infoCapacity] at hnat
  exact le_of_mul_le_mul_left hnat log_two_pos'

end MonotonicityProof

end Papers.arxiv_2609_34213

end
