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

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Signaling Super-Channels and Channel Simulation

Formalization of non-signaling super-channels, marginal pre- and post-processing channels,
non-signaling assisted channel simulation, one-way no-forward signaling boxes, separable
pre- and post-processing boxes, and concrete binary channel benchmarks.

## Main declarations

- `Papers.arxiv_2609_34213.NonSignalingBox`: conditional joint distributions
  `Π(x, y' | x', y)` satisfying no-backward signaling and no-forward signaling.
- `Papers.arxiv_2609_34213.NonSignalingBox.backwardMarginal`,
  `Papers.arxiv_2609_34213.NonSignalingBox.forwardMarginal`,
  `Papers.arxiv_2609_34213.NonSignalingBox.simulatedChannel`: canonical marginal channels
  $E(x \mid x')$ and $F(y' \mid y)$, together with the simulated channel
  $W'(y' \mid x') = \sum_{x, y} \Pi(x, y' \mid x', y)\, W(y \mid x)$ and its normalization proof.
- `Papers.arxiv_2609_34213.NonSignalingSimulable`,
  `Papers.arxiv_2609_34213.NonSignalingSimulable.refl`,
  `Papers.arxiv_2609_34213.NonSignalingSimulable.trans`: non-signaling channel simulation
  preorder.
- `Papers.arxiv_2609_34213.ForwardNonSignalingBox`,
  `Papers.arxiv_2609_34213.ForwardNonSignalingSimulable`,
  `Papers.arxiv_2609_34213.NonSignalingBox.toForwardNonSignalingBox`,
  `Papers.arxiv_2609_34213.NonSignalingSimulable.forwardNonSignalingSimulable`: one-way
  no-forward signaling boxes and simulation relation.
- `Papers.arxiv_2609_34213.separableBox`,
  `Papers.arxiv_2609_34213.simulatedChannel_separableBox`: embedding of independent
  pre- and post-processing into non-signaling super-channels.
- `Papers.arxiv_2609_34213.noiselessBoolChannel`,
  `Papers.arxiv_2609_34213.sharedBitBox`, `Papers.arxiv_2609_34213.prBox`,
  `Papers.arxiv_2609_34213.backwardSignalingOnlyBox`: concrete `Bool` benchmarks separating
  separable pre- and post-processing, non-signaling boxes, and one-way no-forward signaling
  boxes.

## Source correspondence

- `sec2prelim.tex` (Section 2.3):
  - `\label{def:ns-simulation}` (`\eqref{eq:ns-simulation}`, `\eqref{eq:ns1}`, `\eqref{eq:ns2}`):
    `NonSignalingBox`, `NonSignalingBox.backwardMarginal`,
    `NonSignalingBox.sum_snd_box_eq_backwardMarginal`, `NonSignalingBox.forwardMarginal`,
    `NonSignalingBox.sum_fst_box_eq_forwardMarginal`, `NonSignalingBox.simulatedChannel`,
    `NonSignalingSimulable`.
  - `\eqref{eq:norm-1}`–`\eqref{eq:norm-6}`: normalization proof inside
    `NonSignalingBox.simulatedChannel`.
- `sec6alphainf.tex`:
  - Remark `\label{rem:only-ns2}`: `ForwardNonSignalingBox`, `ForwardNonSignalingSimulable`,
    `NonSignalingBox.toForwardNonSignalingBox`,
    `NonSignalingSimulable.forwardNonSignalingSimulable`, `backwardSignalingOnlyBox`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34213

private lemma pmf_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, p a = 1 :=
  (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe

private lemma sum_comm' {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) : ∑ a : α, ∑ b : β, f a b = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

private lemma sum_swap_22 {α β γ δ M : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
          Finset.sum_congr rfl fun a _ ↦ sum_comm' _
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := sum_comm' _
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ sum_comm' _
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
          Finset.sum_congr rfl fun c _ ↦ sum_comm' _

/-! ### Non-signaling super-channel boxes and marginal channels -/

/-- A non-signaling super-channel box mediating a simulation of a channel from `X'` to `Y'` out
of a base channel from `X` to `Y`. It assigns to each pair `(x', y) : X' × Y` a joint probability
mass function `box (x', y)` on `X × Y'` satisfying both no-backward signaling (the `X`-marginal
is independent of `y`) and no-forward signaling (the `Y'`-marginal is independent of `x'`). -/
@[ext]
structure NonSignalingBox (X Y X' Y' : Type*)
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] where
  /-- Conditional joint distribution `Π(x, y' | x', y)` on `X × Y'` given `(x', y) : X' × Y`. -/
  box : (X' × Y) → PMF (X × Y')
  /-- No-backward signaling condition: for fixed `x : X` and `x' : X'`, the marginal sum
  `∑ y' : Y', box (x', y) (x, y')` is independent of `y : Y`. -/
  noBackwardSignaling :
    ∀ (x : X) (x' : X') (y₁ y₂ : Y),
      ∑ y' : Y', box (x', y₁) (x, y') = ∑ y' : Y', box (x', y₂) (x, y')
  /-- No-forward signaling condition: for fixed `y : Y` and `y' : Y'`, the marginal sum
  `∑ x : X, box (x', y) (x, y')` is independent of `x' : X'`. -/
  noForwardSignaling :
    ∀ (y : Y) (y' : Y') (x'₁ x'₂ : X'),
      ∑ x : X, box (x'₁, y) (x, y') = ∑ x : X, box (x'₂, y) (x, y')

namespace NonSignalingBox

section MarginalsAndSimulation

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

/-- Canonical backward marginal channel `E(x | x') = ∑ y', Π(x, y' | x', y)` from `X'` to `X`,
well-defined independently of `y : Y` by the no-backward signaling condition. -/
def backwardMarginal [Nonempty Y] (B : NonSignalingBox X Y X' Y') : DiscreteChannel X' X :=
  fun x' ↦ (B.box (x', Classical.arbitrary Y)).map Prod.fst

/-- Definitional unfolding of `NonSignalingBox.backwardMarginal`. -/
lemma backwardMarginal_def [Nonempty Y] (B : NonSignalingBox X Y X' Y') :
    B.backwardMarginal = fun x' ↦ (B.box (x', Classical.arbitrary Y)).map Prod.fst := rfl

/-- Summing `B.box (x', y) (x, y')` over `y' : Y'` yields `B.backwardMarginal x' x` for every
`y : Y`. -/
@[simp]
theorem sum_snd_box_eq_backwardMarginal [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (x : X) (x' : X') (y : Y) :
    ∑ y' : Y', B.box (x', y) (x, y') = B.backwardMarginal x' x := by
  rw [backwardMarginal_def, PMF.map_fst_apply_fintype]
  exact B.noBackwardSignaling x x' y (Classical.arbitrary Y)

/-- Real-valued marginal identity for `NonSignalingBox.backwardMarginal`. -/
theorem toReal_sum_snd_box_eq_backwardMarginal [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (x : X) (x' : X') (y : Y) :
    ∑ y' : Y', (B.box (x', y) (x, y')).toReal = (B.backwardMarginal x' x).toReal := by
  rw [← ENNReal.toReal_sum fun y' _ ↦ (B.box (x', y)).apply_ne_top (x, y'),
    sum_snd_box_eq_backwardMarginal]

/-- For every `x' : X'` and `y : Y`, the first marginal of `B.box (x', y)` equals
`B.backwardMarginal x'`. -/
@[simp]
theorem map_fst_box_eq_backwardMarginal [Nonempty Y]
    (B : NonSignalingBox X Y X' Y') (x' : X') (y : Y) :
    (B.box (x', y)).map Prod.fst = B.backwardMarginal x' := by
  ext x
  rw [PMF.map_fst_apply_fintype, sum_snd_box_eq_backwardMarginal]

/-- Canonical forward marginal channel `F(y' | y) = ∑ x, Π(x, y' | x', y)` from `Y` to `Y'`,
well-defined independently of `x' : X'` by the no-forward signaling condition. -/
def forwardMarginal [Nonempty X'] (B : NonSignalingBox X Y X' Y') : DiscreteChannel Y Y' :=
  fun y ↦ (B.box (Classical.arbitrary X', y)).map Prod.snd

/-- Definitional unfolding of `NonSignalingBox.forwardMarginal`. -/
lemma forwardMarginal_def [Nonempty X'] (B : NonSignalingBox X Y X' Y') :
    B.forwardMarginal = fun y ↦ (B.box (Classical.arbitrary X', y)).map Prod.snd := rfl

/-- Summing `B.box (x', y) (x, y')` over `x : X` yields `B.forwardMarginal y y'` for every
`x' : X'`. -/
@[simp]
theorem sum_fst_box_eq_forwardMarginal [Nonempty X']
    (B : NonSignalingBox X Y X' Y') (y : Y) (y' : Y') (x' : X') :
    ∑ x : X, B.box (x', y) (x, y') = B.forwardMarginal y y' := by
  rw [forwardMarginal_def, PMF.map_snd_apply_fintype]
  exact B.noForwardSignaling y y' x' (Classical.arbitrary X')

/-- Real-valued marginal identity for `NonSignalingBox.forwardMarginal`. -/
theorem toReal_sum_fst_box_eq_forwardMarginal [Nonempty X']
    (B : NonSignalingBox X Y X' Y') (y : Y) (y' : Y') (x' : X') :
    ∑ x : X, (B.box (x', y) (x, y')).toReal = (B.forwardMarginal y y').toReal := by
  rw [← ENNReal.toReal_sum fun x _ ↦ (B.box (x', y)).apply_ne_top (x, y'),
    sum_fst_box_eq_forwardMarginal]

/-- For every `x' : X'` and `y : Y`, the second marginal of `B.box (x', y)` equals
`B.forwardMarginal y`. -/
@[simp]
theorem map_snd_box_eq_forwardMarginal [Nonempty X']
    (B : NonSignalingBox X Y X' Y') (x' : X') (y : Y) :
    (B.box (x', y)).map Prod.snd = B.forwardMarginal y := by
  ext y'
  rw [PMF.map_snd_apply_fintype, sum_fst_box_eq_forwardMarginal]

/-- Channel simulated from a base channel `W : DiscreteChannel X Y` by wrapping the non-signaling
super-channel `B : NonSignalingBox X Y X' Y'` around `W`:
`W'(y' | x') = ∑ x : X, ∑ y : Y, Π(x, y' | x', y) * W(y | x)`.
Normalization over `y' : Y'` follows from the no-backward signaling condition. -/
def simulatedChannel [Nonempty Y] (B : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) : DiscreteChannel X' Y' :=
  fun x' ↦ PMF.ofFintype
    (fun y' : Y' ↦ ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y)
    (by
      calc ∑ y' : Y', ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y
          = ∑ x : X, ∑ y : Y, ∑ y' : Y', W x y * B.box (x', y) (x, y') := by
              rw [sum_comm']
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [sum_comm']
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              exact Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
        _ = ∑ x : X, ∑ y : Y, W x y * B.backwardMarginal x' x := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              rw [← Finset.mul_sum, sum_snd_box_eq_backwardMarginal]
        _ = ∑ x : X, B.backwardMarginal x' x * ∑ y : Y, W x y := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
        _ = ∑ x : X, B.backwardMarginal x' x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [pmf_sum_eq_one (W x), mul_one]
        _ = 1 := pmf_sum_eq_one (B.backwardMarginal x'))

/-- Definitional unfolding of `NonSignalingBox.simulatedChannel`. -/
lemma simulatedChannel_def [Nonempty Y] (B : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) :
    B.simulatedChannel W = fun x' ↦ PMF.ofFintype
      (fun y' : Y' ↦ ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y)
      (by
        calc ∑ y' : Y', ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y
            = ∑ x : X, ∑ y : Y, ∑ y' : Y', W x y * B.box (x', y) (x, y') := by
                rw [sum_comm']
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [sum_comm']
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                exact Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
          _ = ∑ x : X, ∑ y : Y, W x y * B.backwardMarginal x' x := by
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← Finset.mul_sum, sum_snd_box_eq_backwardMarginal]
          _ = ∑ x : X, B.backwardMarginal x' x * ∑ y : Y, W x y := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
          _ = ∑ x : X, B.backwardMarginal x' x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [pmf_sum_eq_one (W x), mul_one]
          _ = 1 := pmf_sum_eq_one (B.backwardMarginal x')) := rfl

/-- Pointwise transition probability `B.simulatedChannel W x' y'` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem simulatedChannel_apply [Nonempty Y] (B : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) (x' : X') (y' : Y') :
    B.simulatedChannel W x' y' = ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y := rfl

/-- Product-sum form of `B.simulatedChannel W x' y'`. -/
theorem simulatedChannel_apply_prod [Nonempty Y] (B : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) (x' : X') (y' : Y') :
    B.simulatedChannel W x' y' = ∑ z : X × Y, B.box (x', z.2) (z.1, y') * W z.1 z.2 := by
  rw [simulatedChannel_apply, Fintype.sum_prod_type]

/-- Real-valued pointwise transition probability `(B.simulatedChannel W x' y').toReal`. -/
theorem toReal_simulatedChannel_apply [Nonempty Y] (B : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) (x' : X') (y' : Y') :
    (B.simulatedChannel W x' y').toReal =
      ∑ x : X, ∑ y : Y, (B.box (x', y) (x, y')).toReal * (W x y).toReal := by
  rw [simulatedChannel_apply, ENNReal.toReal_sum fun x _ ↦
    ENNReal.sum_ne_top.mpr fun y _ ↦
      ENNReal.mul_ne_top ((B.box (x', y)).apply_ne_top (x, y')) ((W x).apply_ne_top y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_sum fun y _ ↦
    ENNReal.mul_ne_top ((B.box (x', y)).apply_ne_top (x, y')) ((W x).apply_ne_top y)]
  exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul

end MarginalsAndSimulation

/-! ### Identity and composition of non-signaling super-channels -/

section IdentityAndComposition

/-- Identity non-signaling super-channel box on `(X, Y)`, forwarding `x' ↦ x` and `y ↦ y'`
deterministically via `PMF.pure`. -/
def id (X Y : Type*) [Fintype X] [Fintype Y] : NonSignalingBox X Y X Y where
  box p := PMF.pure p
  noBackwardSignaling x x' y₁ y₂ := by
    classical
    rw [Finset.sum_eq_single y₁, Finset.sum_eq_single y₂]
    · simp only [PMF.pure_apply, Prod.mk.injEq, and_true]
    · intro y' _ hy'
      simp [PMF.pure_apply, hy']
    · intro hy₂
      exact False.elim (hy₂ (Finset.mem_univ y₂))
    · intro y' _ hy'
      simp [PMF.pure_apply, hy']
    · intro hy₁
      exact False.elim (hy₁ (Finset.mem_univ y₁))
  noForwardSignaling y y' x'₁ x'₂ := by
    classical
    rw [Finset.sum_eq_single x'₁, Finset.sum_eq_single x'₂]
    · simp only [PMF.pure_apply, Prod.mk.injEq, true_and]
    · intro x _ hx
      simp [PMF.pure_apply, hx]
    · intro hx'₂
      exact False.elim (hx'₂ (Finset.mem_univ x'₂))
    · intro x _ hx
      simp [PMF.pure_apply, hx]
    · intro hx'₁
      exact False.elim (hx'₁ (Finset.mem_univ x'₁))

/-- Evaluation of the identity non-signaling box `(NonSignalingBox.id X Y).box`. -/
@[simp, grind =]
theorem id_box (X Y : Type*) [Fintype X] [Fintype Y] (p : X × Y) :
    (NonSignalingBox.id X Y).box p = PMF.pure p := rfl

/-- The backward marginal of `NonSignalingBox.id X Y` is the noiseless channel `PMF.pure`. -/
@[simp]
theorem backwardMarginal_id (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty Y] :
    (NonSignalingBox.id X Y).backwardMarginal = PMF.pure := by
  classical
  ext x' x
  rw [← sum_snd_box_eq_backwardMarginal _ x x' (Classical.arbitrary Y), id_box,
    Finset.sum_eq_single (Classical.arbitrary Y)]
  · simp [PMF.pure_apply, eq_comm]
  · intro y' _ hy'
    simp [PMF.pure_apply, hy']
  · intro hy
    exact False.elim (hy (Finset.mem_univ (Classical.arbitrary Y)))

/-- The forward marginal of `NonSignalingBox.id X Y` is the noiseless channel `PMF.pure`. -/
@[simp]
theorem forwardMarginal_id (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] :
    (NonSignalingBox.id X Y).forwardMarginal = PMF.pure := by
  classical
  ext y y'
  rw [← sum_fst_box_eq_forwardMarginal _ y y' (Classical.arbitrary X), id_box,
    Finset.sum_eq_single (Classical.arbitrary X)]
  · simp [PMF.pure_apply, eq_comm]
  · intro x _ hx
    simp [PMF.pure_apply, hx]
  · intro hx
    exact False.elim (hx (Finset.mem_univ (Classical.arbitrary X)))

/-- Simulating a channel `W` through `NonSignalingBox.id X Y` recovers `W`. -/
@[simp, grind =]
theorem simulatedChannel_id {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DiscreteChannel X Y) :
    (NonSignalingBox.id X Y).simulatedChannel W = W := by
  classical
  ext x' y'
  rw [simulatedChannel_apply, Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single y']
    · simp [PMF.pure_apply]
    · intro y _ hy
      simp [PMF.pure_apply, hy.symm]
    · intro hy'
      exact False.elim (hy' (Finset.mem_univ y'))
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [PMF.pure_apply, hx]
  · intro hx'
    exact False.elim (hx' (Finset.mem_univ x'))

/-- Sequential composition of two non-signaling super-channel boxes `B₂` and `B₁`:
`(B₂.comp B₁)(x, y'' | x'', y) = ∑ x' : X', ∑ y' : Y', B₁(x, y' | x', y) * B₂(x', y'' | x'', y')`.
-/
def comp {X Y X' Y' X'' Y'' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype X''] [Fintype Y'']
    [Nonempty Y] [Nonempty Y']
    (B₂ : NonSignalingBox X' Y' X'' Y'') (B₁ : NonSignalingBox X Y X' Y') :
    NonSignalingBox X Y X'' Y'' where
  box p := PMF.ofFintype
    (fun q : X × Y'' ↦
      ∑ x' : X', ∑ y' : Y', B₁.box (x', p.2) (q.1, y') * B₂.box (p.1, y') (x', q.2))
    (by
      calc ∑ q : X × Y'', ∑ x' : X', ∑ y' : Y',
              B₁.box (x', p.2) (q.1, y') * B₂.box (p.1, y') (x', q.2)
          = ∑ x : X, ∑ x' : X', ∑ y' : Y', ∑ y'' : Y'',
              B₁.box (x', p.2) (x, y') * B₂.box (p.1, y') (x', y'') := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [sum_comm']
              refine Finset.sum_congr rfl fun x' _ ↦ sum_comm' _
        _ = ∑ x' : X', ∑ y' : Y', ∑ x : X,
              B₁.box (x', p.2) (x, y') * ∑ y'' : Y'', B₂.box (p.1, y') (x', y'') := by
              rw [sum_comm']
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [sum_comm']
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.mul_sum]
        _ = ∑ x' : X', B₂.backwardMarginal p.1 x' *
              ∑ x : X, ∑ y' : Y', B₁.box (x', p.2) (x, y') := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [sum_comm', Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              rw [sum_snd_box_eq_backwardMarginal, mul_comm]
        _ = ∑ x' : X', B₂.backwardMarginal p.1 x' := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [← Fintype.sum_prod_type, pmf_sum_eq_one (B₁.box (x', p.2)), mul_one]
        _ = 1 := pmf_sum_eq_one (B₂.backwardMarginal p.1))
  noBackwardSignaling x x'' y₁ y₂ := by
    have hsum : ∀ y : Y,
        (∑ y'' : Y'', ∑ x' : X', ∑ y' : Y',
          B₁.box (x', y) (x, y') * B₂.box (x'', y') (x', y'')) =
        ∑ x' : X', B₁.backwardMarginal x' x * B₂.backwardMarginal x'' x' := fun y ↦ by
      rw [sum_comm']
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [sum_comm']
      calc ∑ y' : Y', ∑ y'' : Y'', B₁.box (x', y) (x, y') * B₂.box (x'', y') (x', y'')
          = ∑ y' : Y', B₁.box (x', y) (x, y') * B₂.backwardMarginal x'' x' := by
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              rw [← Finset.mul_sum, sum_snd_box_eq_backwardMarginal]
        _ = B₁.backwardMarginal x' x * B₂.backwardMarginal x'' x' := by
              rw [← Finset.sum_mul, sum_snd_box_eq_backwardMarginal]
    dsimp only [PMF.ofFintype_apply]
    rw [hsum y₁, hsum y₂]
  noForwardSignaling y y'' x''₁ x''₂ := by
    dsimp only [PMF.ofFintype_apply]
    rcases isEmpty_or_nonempty X' with _ | hX'
    · simp
    · have _ : Nonempty X'' := ⟨x''₁⟩
      have hsum : ∀ x'' : X'',
          (∑ x : X, ∑ x' : X', ∑ y' : Y',
            B₁.box (x', y) (x, y') * B₂.box (x'', y') (x', y'')) =
          ∑ y' : Y', B₁.forwardMarginal y y' * B₂.forwardMarginal y' y'' := fun x'' ↦ by
        rw [sum_comm']
        calc ∑ x' : X', ∑ x : X, ∑ y' : Y',
                B₁.box (x', y) (x, y') * B₂.box (x'', y') (x', y'')
            = ∑ x' : X', ∑ y' : Y',
                B₁.forwardMarginal y y' * B₂.box (x'', y') (x', y'') := by
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [sum_comm']
                refine Finset.sum_congr rfl fun y' _ ↦ ?_
                rw [← Finset.sum_mul, sum_fst_box_eq_forwardMarginal]
          _ = ∑ y' : Y', B₁.forwardMarginal y y' * B₂.forwardMarginal y' y'' := by
                rw [sum_comm']
                refine Finset.sum_congr rfl fun y' _ ↦ ?_
                rw [← Finset.mul_sum, sum_fst_box_eq_forwardMarginal]
      rw [hsum x''₁, hsum x''₂]

/-- Pointwise evaluation of `(B₂.comp B₁).box (x'', y) (x, y'')`. -/
@[simp, grind =]
theorem comp_box {X Y X' Y' X'' Y'' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype X''] [Fintype Y'']
    [Nonempty Y] [Nonempty Y']
    (B₂ : NonSignalingBox X' Y' X'' Y'') (B₁ : NonSignalingBox X Y X' Y')
    (x'' : X'') (y : Y) (x : X) (y'' : Y'') :
    (B₂.comp B₁).box (x'', y) (x, y'') =
      ∑ x' : X', ∑ y' : Y', B₁.box (x', y) (x, y') * B₂.box (x'', y') (x', y'') := rfl

/-- The backward marginal of `B₂.comp B₁` is the channel composition of `B₂.backwardMarginal`
followed by `B₁.backwardMarginal`. -/
theorem backwardMarginal_comp {X Y X' Y' X'' Y'' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype X''] [Fintype Y'']
    [Nonempty Y] [Nonempty Y']
    (B₂ : NonSignalingBox X' Y' X'' Y'') (B₁ : NonSignalingBox X Y X' Y') :
    (B₂.comp B₁).backwardMarginal =
      fun x'' ↦ (B₂.backwardMarginal x'').bind B₁.backwardMarginal := by
  ext x'' x
  rw [← sum_snd_box_eq_backwardMarginal _ x x'' (Classical.arbitrary Y),
    PMF.bind_apply, tsum_fintype]
  simp only [comp_box]
  rw [sum_comm']
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [sum_comm']
  calc ∑ y' : Y', ∑ y'' : Y'',
          B₁.box (x', Classical.arbitrary Y) (x, y') * B₂.box (x'', y') (x', y'')
      = ∑ y' : Y', B₁.box (x', Classical.arbitrary Y) (x, y') * B₂.backwardMarginal x'' x' := by
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [← Finset.mul_sum, sum_snd_box_eq_backwardMarginal]
    _ = B₂.backwardMarginal x'' x' * B₁.backwardMarginal x' x := by
          rw [← Finset.sum_mul, sum_snd_box_eq_backwardMarginal, mul_comm]

/-- The forward marginal of `B₂.comp B₁` is the channel composition of `B₁.forwardMarginal`
followed by `B₂.forwardMarginal`. -/
theorem forwardMarginal_comp {X Y X' Y' X'' Y'' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype X''] [Fintype Y'']
    [Nonempty Y] [Nonempty X'] [Nonempty Y'] [Nonempty X'']
    (B₂ : NonSignalingBox X' Y' X'' Y'') (B₁ : NonSignalingBox X Y X' Y') :
    (B₂.comp B₁).forwardMarginal =
      fun y ↦ (B₁.forwardMarginal y).bind B₂.forwardMarginal := by
  ext y y''
  rw [← sum_fst_box_eq_forwardMarginal _ y y'' (Classical.arbitrary X''),
    PMF.bind_apply, tsum_fintype]
  simp only [comp_box]
  calc ∑ x : X, ∑ x' : X', ∑ y' : Y',
          B₁.box (x', y) (x, y') * B₂.box (Classical.arbitrary X'', y') (x', y'')
      = ∑ x' : X', ∑ y' : Y', ∑ x : X,
          B₁.box (x', y) (x, y') * B₂.box (Classical.arbitrary X'', y') (x', y'') := by
          rw [sum_comm']
          exact Finset.sum_congr rfl fun x' _ ↦ sum_comm' _
    _ = ∑ x' : X', ∑ y' : Y',
          B₁.forwardMarginal y y' * B₂.box (Classical.arbitrary X'', y') (x', y'') := by
          refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [← Finset.sum_mul, sum_fst_box_eq_forwardMarginal]
    _ = ∑ y' : Y', B₁.forwardMarginal y y' * B₂.forwardMarginal y' y'' := by
          rw [sum_comm']
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [← Finset.mul_sum, sum_fst_box_eq_forwardMarginal]

/-- Simulating `W` through `B₂.comp B₁` equals simulating `B₁.simulatedChannel W` through `B₂`. -/
@[simp, grind =]
theorem simulatedChannel_comp {X Y X' Y' X'' Y'' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype X''] [Fintype Y'']
    [Nonempty Y] [Nonempty Y']
    (B₂ : NonSignalingBox X' Y' X'' Y'') (B₁ : NonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y) :
    (B₂.comp B₁).simulatedChannel W = B₂.simulatedChannel (B₁.simulatedChannel W) := by
  ext x'' y''
  simp only [simulatedChannel_apply, comp_box, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap_22]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

end IdentityAndComposition

end NonSignalingBox

/-! ### Non-signaling channel simulation relation -/

section NonSignalingSimulable

/-- A channel `W' : DiscreteChannel X' Y'` is non-signaling simulable from a base channel
`W : DiscreteChannel X Y` if there exists a non-signaling super-channel box
`B : NonSignalingBox X Y X' Y'` such that `B.simulatedChannel W = W'`. -/
def NonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) : Prop :=
  ∃ B : NonSignalingBox X Y X' Y', B.simulatedChannel W = W'

/-- Definitional unfolding of `NonSignalingSimulable`. -/
lemma nonSignalingSimulable_def {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) :
    NonSignalingSimulable W' W =
      (∃ B : NonSignalingBox X Y X' Y', B.simulatedChannel W = W') := rfl

/-- Equivalence characterization of `NonSignalingSimulable`. -/
@[simp, grind =]
theorem nonSignalingSimulable_iff {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) :
    NonSignalingSimulable W' W ↔
      ∃ B : NonSignalingBox X Y X' Y', B.simulatedChannel W = W' := Iff.rfl

/-- Every discrete channel `W` is non-signaling simulable from itself via `NonSignalingBox.id`. -/
theorem NonSignalingSimulable.refl {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (W : DiscreteChannel X Y) : NonSignalingSimulable W W :=
  ⟨NonSignalingBox.id X Y, NonSignalingBox.simulatedChannel_id W⟩

/-- Transitivity of non-signaling channel simulation via `NonSignalingBox.comp`. -/
theorem NonSignalingSimulable.trans {X Y X' Y' X'' Y'' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype X''] [Fintype Y'']
    [Nonempty Y] [Nonempty Y']
    {W'' : DiscreteChannel X'' Y''} {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h₂ : NonSignalingSimulable W'' W') (h₁ : NonSignalingSimulable W' W) :
    NonSignalingSimulable W'' W := by
  obtain ⟨B₂, rfl⟩ := h₂
  obtain ⟨B₁, rfl⟩ := h₁
  exact ⟨B₂.comp B₁, NonSignalingBox.simulatedChannel_comp B₂ B₁ W⟩

end NonSignalingSimulable

/-! ### One-way no-forward signaling boxes -/

/-- A one-way no-forward signaling super-channel box: a conditional joint distribution
`box : (X' × Y) → PMF (X × Y')` satisfying the no-forward signaling constraint
`∑ x : X, box (x'₁, y) (x, y') = ∑ x : X, box (x'₂, y) (x, y')`, without requiring
no-backward signaling. -/
@[ext]
structure ForwardNonSignalingBox (X Y X' Y' : Type*)
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] where
  /-- Conditional joint distribution `Π(x, y' | x', y)` on `X × Y'` given `(x', y) : X' × Y`. -/
  box : (X' × Y) → PMF (X × Y')
  /-- No-forward signaling condition: for fixed `y : Y` and `y' : Y'`, the marginal sum
  `∑ x : X, box (x', y) (x, y')` is independent of `x' : X'`. -/
  noForwardSignaling :
    ∀ (y : Y) (y' : Y') (x'₁ x'₂ : X'),
      ∑ x : X, box (x'₁, y) (x, y') = ∑ x : X, box (x'₂, y) (x, y')

namespace ForwardNonSignalingBox

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

/-- Canonical forward marginal channel `F(y' | y) = ∑ x, Π(x, y' | x', y)` from `Y` to `Y'`
for a `ForwardNonSignalingBox`. -/
def forwardMarginal [Nonempty X'] (B : ForwardNonSignalingBox X Y X' Y') :
    DiscreteChannel Y Y' :=
  fun y ↦ (B.box (Classical.arbitrary X', y)).map Prod.snd

/-- Definitional unfolding of `ForwardNonSignalingBox.forwardMarginal`. -/
lemma forwardMarginal_def [Nonempty X'] (B : ForwardNonSignalingBox X Y X' Y') :
    B.forwardMarginal = fun y ↦ (B.box (Classical.arbitrary X', y)).map Prod.snd := rfl

/-- Summing `B.box (x', y) (x, y')` over `x : X` yields `B.forwardMarginal y y'` for every
`x' : X'`. -/
@[simp]
theorem sum_fst_box_eq_forwardMarginal [Nonempty X']
    (B : ForwardNonSignalingBox X Y X' Y') (y : Y) (y' : Y') (x' : X') :
    ∑ x : X, B.box (x', y) (x, y') = B.forwardMarginal y y' := by
  rw [forwardMarginal_def, PMF.map_snd_apply_fintype]
  exact B.noForwardSignaling y y' x' (Classical.arbitrary X')

/-- Real-valued marginal identity for `ForwardNonSignalingBox.forwardMarginal`. -/
theorem toReal_sum_fst_box_eq_forwardMarginal [Nonempty X']
    (B : ForwardNonSignalingBox X Y X' Y') (y : Y) (y' : Y') (x' : X') :
    ∑ x : X, (B.box (x', y) (x, y')).toReal = (B.forwardMarginal y y').toReal := by
  rw [← ENNReal.toReal_sum fun x _ ↦ (B.box (x', y)).apply_ne_top (x, y'),
    sum_fst_box_eq_forwardMarginal]

/-- For every `x' : X'` and `y : Y`, the second marginal of `B.box (x', y)` equals
`B.forwardMarginal y`. -/
@[simp]
theorem map_snd_box_eq_forwardMarginal [Nonempty X']
    (B : ForwardNonSignalingBox X Y X' Y') (x' : X') (y : Y) :
    (B.box (x', y)).map Prod.snd = B.forwardMarginal y := by
  ext y'
  rw [PMF.map_snd_apply_fintype, sum_fst_box_eq_forwardMarginal]

/-- Channel simulated from `W : DiscreteChannel X Y` by a one-way no-forward signaling box `B`
when the simulation sum defines a normalized probability distribution for every `x' : X'`. -/
def simulatedChannel (B : ForwardNonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (hnorm : ∀ x' : X',
      ∑ y' : Y', ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y = 1) :
    DiscreteChannel X' Y' :=
  fun x' ↦ PMF.ofFintype
    (fun y' : Y' ↦ ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y)
    (hnorm x')

/-- Definitional unfolding of `ForwardNonSignalingBox.simulatedChannel`. -/
lemma simulatedChannel_def (B : ForwardNonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (hnorm : ∀ x' : X',
      ∑ y' : Y', ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y = 1) :
    B.simulatedChannel W hnorm = fun x' ↦ PMF.ofFintype
      (fun y' : Y' ↦ ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y)
      (hnorm x') := rfl

/-- Pointwise transition probability `B.simulatedChannel W hnorm x' y'` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem simulatedChannel_apply (B : ForwardNonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y)
    (hnorm : ∀ x' : X',
      ∑ y' : Y', ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y = 1)
    (x' : X') (y' : Y') :
    B.simulatedChannel W hnorm x' y' =
      ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y := rfl

/-- Real-valued pointwise transition probability `(B.simulatedChannel W hnorm x' y').toReal`. -/
theorem toReal_simulatedChannel_apply (B : ForwardNonSignalingBox X Y X' Y')
    (W : DiscreteChannel X Y)
    (hnorm : ∀ x' : X',
      ∑ y' : Y', ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y = 1)
    (x' : X') (y' : Y') :
    (B.simulatedChannel W hnorm x' y').toReal =
      ∑ x : X, ∑ y : Y, (B.box (x', y) (x, y')).toReal * (W x y).toReal := by
  rw [simulatedChannel_apply, ENNReal.toReal_sum fun x _ ↦
    ENNReal.sum_ne_top.mpr fun y _ ↦
      ENNReal.mul_ne_top ((B.box (x', y)).apply_ne_top (x, y')) ((W x).apply_ne_top y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_sum fun y _ ↦
    ENNReal.mul_ne_top ((B.box (x', y)).apply_ne_top (x, y')) ((W x).apply_ne_top y)]
  exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul

end ForwardNonSignalingBox

/-- Forgetful embedding of a two-way `NonSignalingBox` into `ForwardNonSignalingBox`. -/
def NonSignalingBox.toForwardNonSignalingBox {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (B : NonSignalingBox X Y X' Y') : ForwardNonSignalingBox X Y X' Y' where
  box := B.box
  noForwardSignaling := B.noForwardSignaling

/-- Definitional unfolding of `NonSignalingBox.toForwardNonSignalingBox`. -/
lemma NonSignalingBox.toForwardNonSignalingBox_def {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (B : NonSignalingBox X Y X' Y') :
    B.toForwardNonSignalingBox =
      ⟨B.box, B.noForwardSignaling⟩ := rfl

/-- The underlying box of `B.toForwardNonSignalingBox` equals `B.box`. -/
@[simp, grind =]
theorem NonSignalingBox.toForwardNonSignalingBox_box {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (B : NonSignalingBox X Y X' Y') :
    B.toForwardNonSignalingBox.box = B.box := rfl

/-- The forward marginal of `B.toForwardNonSignalingBox` equals `B.forwardMarginal`. -/
@[simp, grind =]
theorem NonSignalingBox.toForwardNonSignalingBox_forwardMarginal {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty X']
    (B : NonSignalingBox X Y X' Y') :
    B.toForwardNonSignalingBox.forwardMarginal = B.forwardMarginal := rfl

/-- A channel `W' : DiscreteChannel X' Y'` is one-way forward-non-signaling simulable from
`W : DiscreteChannel X Y` if there exists a `ForwardNonSignalingBox X Y X' Y'` realizing `W'`
via the super-channel simulation formula. -/
def ForwardNonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) : Prop :=
  ∃ B : ForwardNonSignalingBox X Y X' Y',
    ∀ (x' : X') (y' : Y'),
      W' x' y' = ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y

/-- Definitional unfolding of `ForwardNonSignalingSimulable`. -/
lemma forwardNonSignalingSimulable_def {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) :
    ForwardNonSignalingSimulable W' W =
      (∃ B : ForwardNonSignalingBox X Y X' Y',
        ∀ (x' : X') (y' : Y'),
          W' x' y' = ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y) := rfl

/-- Equivalence characterization of `ForwardNonSignalingSimulable`. -/
@[simp, grind =]
theorem forwardNonSignalingSimulable_iff {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (W' : DiscreteChannel X' Y') (W : DiscreteChannel X Y) :
    ForwardNonSignalingSimulable W' W ↔
      ∃ B : ForwardNonSignalingBox X Y X' Y',
        ∀ (x' : X') (y' : Y'),
          W' x' y' = ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y := Iff.rfl

/-- Every non-signaling simulable channel pair is also forward-non-signaling simulable. -/
theorem NonSignalingSimulable.forwardNonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) :
    ForwardNonSignalingSimulable W' W := by
  obtain ⟨B, rfl⟩ := h
  exact ⟨B.toForwardNonSignalingBox, fun x' y' ↦ B.simulatedChannel_apply W x' y'⟩

/-- Every discrete channel `W` is forward-non-signaling simulable from itself. -/
theorem ForwardNonSignalingSimulable.refl {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) : ForwardNonSignalingSimulable W W := by
  classical
  refine ⟨(NonSignalingBox.id X Y).toForwardNonSignalingBox, fun x' y' ↦ ?_⟩
  rw [NonSignalingBox.toForwardNonSignalingBox_box, Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single y']
    · simp [PMF.pure_apply]
    · intro y _ hy
      simp [PMF.pure_apply, hy.symm]
    · intro hy'
      exact False.elim (hy' (Finset.mem_univ y'))
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [PMF.pure_apply, hx]
  · intro hx'
    exact False.elim (hx' (Finset.mem_univ x'))

/-- Any normalized channel `B.simulatedChannel W hnorm` obtained from a `ForwardNonSignalingBox`
is `ForwardNonSignalingSimulable` from `W`. -/
theorem ForwardNonSignalingSimulable.simulatedChannel {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (B : ForwardNonSignalingBox X Y X' Y') (W : DiscreteChannel X Y)
    (hnorm : ∀ x' : X',
      ∑ y' : Y', ∑ x : X, ∑ y : Y, B.box (x', y) (x, y') * W x y = 1) :
    ForwardNonSignalingSimulable (B.simulatedChannel W hnorm) W :=
  ⟨B, fun _ _ ↦ rfl⟩

/-! ### Canonical separable pre- and post-processing boxes -/

section SeparableBoxes

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

/-- Canonical separable super-channel box `separableBox E F` formed from independent pre-processing
`E : DiscreteChannel X' X` and post-processing `F : DiscreteChannel Y Y'` via product
distributions `(E x').prod (F y)`. -/
def separableBox (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y') :
    NonSignalingBox X Y X' Y' where
  box p := (E p.1).prod (F p.2)
  noBackwardSignaling x x' y₁ y₂ := by
    simp only [PMF.prod_apply, ← Finset.mul_sum, pmf_sum_eq_one]
  noForwardSignaling y y' x'₁ x'₂ := by
    simp only [PMF.prod_apply, ← Finset.sum_mul, pmf_sum_eq_one]

/-- Definitional unfolding of `separableBox`. -/
lemma separableBox_def (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y') :
    separableBox E F =
      { box := fun p ↦ (E p.1).prod (F p.2)
        noBackwardSignaling := fun x x' y₁ y₂ ↦ by
          simp only [PMF.prod_apply, ← Finset.mul_sum, pmf_sum_eq_one]
        noForwardSignaling := fun y y' x'₁ x'₂ ↦ by
          simp only [PMF.prod_apply, ← Finset.sum_mul, pmf_sum_eq_one] } := rfl

/-- Pointwise evaluation of `(separableBox E F).box (x', y) (x, y')`. -/
@[simp, grind =]
theorem separableBox_box (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y')
    (x' : X') (y : Y) (x : X) (y' : Y') :
    (separableBox E F).box (x', y) (x, y') = E x' x * F y y' :=
  PMF.prod_apply (E x') (F y) (x, y')

/-- The backward marginal of `separableBox E F` recovers the pre-processing channel `E`. -/
@[simp, grind =]
theorem backwardMarginal_separableBox [Nonempty Y]
    (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y') :
    (separableBox E F).backwardMarginal = E := by
  ext x' x
  rw [← NonSignalingBox.sum_snd_box_eq_backwardMarginal _ x x' (Classical.arbitrary Y)]
  simp only [separableBox_box, ← Finset.mul_sum, pmf_sum_eq_one, mul_one]

/-- The forward marginal of `separableBox E F` recovers the post-processing channel `F`. -/
@[simp, grind =]
theorem forwardMarginal_separableBox [Nonempty X']
    (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y') :
    (separableBox E F).forwardMarginal = F := by
  ext y y'
  rw [← NonSignalingBox.sum_fst_box_eq_forwardMarginal _ y y' (Classical.arbitrary X')]
  simp only [separableBox_box, ← Finset.sum_mul, pmf_sum_eq_one, one_mul]

/-- Simulating `W` through `separableBox E F` yields the Kleisli composition
`fun x' ↦ (E x').bind fun x ↦ (W x).bind F` of pre-processing `E`, base channel `W`, and
post-processing `F`. -/
theorem simulatedChannel_separableBox [Nonempty Y]
    (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y') (W : DiscreteChannel X Y) :
    (separableBox E F).simulatedChannel W =
      fun x' ↦ (E x').bind fun x ↦ (W x).bind F := by
  ext x' y'
  rw [NonSignalingBox.simulatedChannel_apply, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [separableBox_box]
  ring

/-- Pointwise transition probability of `(separableBox E F).simulatedChannel W` in `ℝ≥0∞`. -/
theorem simulatedChannel_separableBox_apply [Nonempty Y]
    (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y')
    (W : DiscreteChannel X Y) (x' : X') (y' : Y') :
    (separableBox E F).simulatedChannel W x' y' =
      ∑ x : X, ∑ y : Y, E x' x * W x y * F y y' := by
  rw [NonSignalingBox.simulatedChannel_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [separableBox_box]
  ring

/-- Real-valued pointwise transition probability of `(separableBox E F).simulatedChannel W`. -/
theorem toReal_simulatedChannel_separableBox_apply [Nonempty Y]
    (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y')
    (W : DiscreteChannel X Y) (x' : X') (y' : Y') :
    ((separableBox E F).simulatedChannel W x' y').toReal =
      ∑ x : X, ∑ y : Y, (E x' x).toReal * (W x y).toReal * (F y y').toReal := by
  rw [NonSignalingBox.toReal_simulatedChannel_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [separableBox_box, ENNReal.toReal_mul]
  ring

/-- Independent pre-processing `E` and post-processing `F` around `W` is always non-signaling
simulable from `W`. -/
theorem nonSignalingSimulable_separable [Nonempty Y]
    (E : DiscreteChannel X' X) (F : DiscreteChannel Y Y') (W : DiscreteChannel X Y) :
    NonSignalingSimulable (fun x' ↦ (E x').bind fun x ↦ (W x).bind F) W :=
  ⟨separableBox E F, simulatedChannel_separableBox E F W⟩

end SeparableBoxes

/-! ### Concrete binary channel and super-channel benchmarks on `Bool` -/

section BoolBenchmarks

/-- Noiseless binary channel on `Bool`, mapping each input `x : Bool` to `PMF.pure x`. -/
def noiselessBoolChannel : DiscreteChannel Bool Bool := PMF.pure

/-- Definitional unfolding of `noiselessBoolChannel`. -/
lemma noiselessBoolChannel_def : noiselessBoolChannel = PMF.pure := rfl

/-- Pointwise evaluation of `noiselessBoolChannel` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem noiselessBoolChannel_apply (x y : Bool) :
    noiselessBoolChannel x y = if y = x then 1 else 0 := by
  simp only [noiselessBoolChannel_def, PMF.pure_apply]
  split_ifs <;> simp_all

/-- Real-valued pointwise evaluation of `noiselessBoolChannel`. -/
theorem toReal_noiselessBoolChannel_apply (x y : Bool) :
    (noiselessBoolChannel x y).toReal = if y = x then 1 else 0 := by
  rw [noiselessBoolChannel_apply]
  split_ifs <;> simp

/-- Binary bit-flip channel on `Bool`, mapping `x` deterministically to `!x`. -/
def bitFlipBoolChannel : DiscreteChannel Bool Bool := fun x ↦ PMF.pure (!x)

/-- Definitional unfolding of `bitFlipBoolChannel`. -/
lemma bitFlipBoolChannel_def : bitFlipBoolChannel = fun x ↦ PMF.pure (!x) := rfl

/-- Pointwise evaluation of `bitFlipBoolChannel` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem bitFlipBoolChannel_apply (x y : Bool) :
    bitFlipBoolChannel x y = if y = !x then 1 else 0 := by
  simp only [bitFlipBoolChannel_def, PMF.pure_apply]
  split_ifs <;> simp_all

/-- Binary asymmetric Z-channel on `Bool`: input `false` is transmitted noiselessly
(`PMF.pure false`) while input `true` is mapped to `PMF.uniformFintype Bool`. -/
def zBoolChannel : DiscreteChannel Bool Bool :=
  fun x ↦ if x then PMF.uniformFintype Bool else PMF.pure false

/-- Definitional unfolding of `zBoolChannel`. -/
lemma zBoolChannel_def :
    zBoolChannel = fun x ↦ if x then PMF.uniformFintype Bool else PMF.pure false := rfl

/-- Pointwise evaluation of `zBoolChannel` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem zBoolChannel_apply (x y : Bool) :
    zBoolChannel x y =
      if x then (2 : ℝ≥0∞)⁻¹ else if y = false then 1 else 0 := by
  cases x
  · simp [zBoolChannel_def, PMF.pure_apply]
  · simp [zBoolChannel_def]

/-- Real-valued pointwise evaluation of `zBoolChannel`. -/
theorem toReal_zBoolChannel_apply (x y : Bool) :
    (zBoolChannel x y).toReal =
      if x then 1 / 2 else if y = false then 1 else 0 := by
  rw [zBoolChannel_apply]
  cases x <;> cases y <;> norm_num

/-- Every binary symmetric channel `binarySymmetricChannel p hp0 hp1` is non-signaling simulable
from `noiselessBoolChannel`. -/
theorem nonSignalingSimulable_binarySymmetricChannel_of_noiseless
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    NonSignalingSimulable (binarySymmetricChannel p hp0 hp1) noiselessBoolChannel := by
  refine ⟨separableBox noiselessBoolChannel (binarySymmetricChannel p hp0 hp1), ?_⟩
  ext x' y'
  rw [simulatedChannel_separableBox_apply]
  cases x' <;> cases y' <;> simp

/-- Sequential composition of two binary symmetric channels with crossover probabilities `p` and `q`
is non-signaling simulable from `binarySymmetricChannel p hp0 hp1`. -/
theorem nonSignalingSimulable_binarySymmetricChannel_comp
    (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    NonSignalingSimulable
      (binarySymmetricChannel (p * (1 - q) + (1 - p) * q)
        (by nlinarith) (by nlinarith))
      (binarySymmetricChannel p hp0 hp1) := by
  refine ⟨separableBox noiselessBoolChannel (binarySymmetricChannel q hq0 hq1), ?_⟩
  ext x' y'
  apply (ENNReal.toReal_eq_toReal_iff'
    (((separableBox _ _).simulatedChannel _ x').apply_ne_top y')
    ((binarySymmetricChannel _ _ _ x').apply_ne_top y')).mp
  rw [toReal_simulatedChannel_separableBox_apply]
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hpq0 : 0 ≤ p * (1 - q) + (1 - p) * q := by nlinarith
  have hpq1 : 0 ≤ 1 - (p * (1 - q) + (1 - p) * q) := by nlinarith
  cases x' <;> cases y' <;>
    simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1',
      ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hq1',
      ENNReal.toReal_ofReal hpq0, ENNReal.toReal_ofReal hpq1] <;>
    ring

/-- Shared-randomness non-signaling box on `Bool` correlating `x = x' ⊕ r` and `y' = y ⊕ r`
for a uniform shared random bit `r : Bool`. -/
def sharedBitBox : NonSignalingBox Bool Bool Bool Bool where
  box p := PMF.ofFintype
    (fun q : Bool × Bool ↦
      if (Bool.xor q.1 q.2 == Bool.xor p.1 p.2) = true then (2⁻¹ : ℝ≥0∞) else 0)
    (by
      have hcard : (Finset.univ.filter
          fun q : Bool × Bool ↦ (Bool.xor q.1 q.2 == Bool.xor p.1 p.2) = true).card = 2 := by
        cases p with | mk x' y => cases x' <;> cases y <;> decide
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hcard, nsmul_eq_mul,
        Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  noBackwardSignaling x x' y₁ y₂ := by
    cases x <;> cases x' <;> cases y₁ <;> cases y₂ <;> simp
  noForwardSignaling y y' x'₁ x'₂ := by
    cases y <;> cases y' <;> cases x'₁ <;> cases x'₂ <;> simp

/-- Pointwise evaluation of `sharedBitBox.box` in `ℝ≥0∞`. -/
theorem sharedBitBox_apply (x' y x y' : Bool) :
    sharedBitBox.box (x', y) (x, y') =
      if (Bool.xor x y' == Bool.xor x' y) = true then (2⁻¹ : ℝ≥0∞) else 0 := rfl

/-- Real-valued pointwise evaluation of `sharedBitBox.box`. -/
theorem toReal_sharedBitBox_apply (x' y x y' : Bool) :
    (sharedBitBox.box (x', y) (x, y')).toReal =
      if (Bool.xor x y' == Bool.xor x' y) = true then 1 / 2 else 0 := by
  rw [sharedBitBox_apply]
  split_ifs <;> norm_num

/-- The backward marginal of `sharedBitBox` is uniform on `Bool`. -/
theorem backwardMarginal_sharedBitBox (x' : Bool) :
    sharedBitBox.backwardMarginal x' = PMF.uniformFintype Bool := by
  ext x
  rw [← NonSignalingBox.sum_snd_box_eq_backwardMarginal _ x x' false]
  cases x <;> cases x' <;> simp [sharedBitBox_apply]

/-- The forward marginal of `sharedBitBox` is uniform on `Bool`. -/
theorem forwardMarginal_sharedBitBox (y : Bool) :
    sharedBitBox.forwardMarginal y = PMF.uniformFintype Bool := by
  ext y'
  rw [← NonSignalingBox.sum_fst_box_eq_forwardMarginal _ y y' false]
  cases y <;> cases y' <;> simp [sharedBitBox_apply]

/-- Wrapping `sharedBitBox` around the asymmetric Z-channel `zBoolChannel` simulates the symmetric
channel `binarySymmetricChannel (1 / 4)`. -/
theorem simulatedChannel_sharedBitBox_zBoolChannel :
    sharedBitBox.simulatedChannel zBoolChannel =
      binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) := by
  ext x' y'
  apply (ENNReal.toReal_eq_toReal_iff'
    ((sharedBitBox.simulatedChannel zBoolChannel x').apply_ne_top y')
    ((binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) x').apply_ne_top y')).mp
  rw [NonSignalingBox.toReal_simulatedChannel_apply, toReal_binarySymmetricChannel_apply]
  cases x' <;> cases y' <;>
    simp [toReal_sharedBitBox_apply] <;> norm_num

/-- `binarySymmetricChannel (1 / 4)` is non-signaling simulable from `zBoolChannel`. -/
theorem nonSignalingSimulable_bscQuarter_zBoolChannel :
    NonSignalingSimulable
      (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)) zBoolChannel :=
  ⟨sharedBitBox, simulatedChannel_sharedBitBox_zBoolChannel⟩

/-- Strictness of non-signaling simulation over independent pre- and post-processing: no
separable box `separableBox E F` can simulate `binarySymmetricChannel (1 / 4)` from
`zBoolChannel`. -/
theorem not_separable_simulatedChannel_bscQuarter_zBoolChannel :
    ¬ ∃ E F : DiscreteChannel Bool Bool,
      (separableBox E F).simulatedChannel zBoolChannel =
        binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) := by
  rintro ⟨E, F, hEq⟩
  have h0 : ((separableBox E F).simulatedChannel zBoolChannel false false).toReal = 3 / 4 := by
    rw [hEq, toReal_binarySymmetricChannel_apply]
    norm_num
  have h1 : ((separableBox E F).simulatedChannel zBoolChannel true false).toReal = 1 / 4 := by
    rw [hEq, toReal_binarySymmetricChannel_apply]
    norm_num
  rw [toReal_simulatedChannel_separableBox_apply] at h0 h1
  simp only [Fintype.sum_bool, toReal_zBoolChannel_apply,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h0 h1
  set p : ℝ := (F false false).toReal
  set q : ℝ := (F true false).toReal
  set a : ℝ := (E false false).toReal
  set b : ℝ := (E true false).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have ha1 : (E false true).toReal + a = 1 := by
    simpa [a] using (E false).sum_toReal_eq_one
  have hb1 : (E true true).toReal + b = 1 := by
    simpa [b] using (E true).sum_toReal_eq_one
  have hq1 : (F true true).toReal + q = 1 := by
    simpa [q] using (F true).sum_toReal_eq_one
  have ha_le : a ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := E false true)]
  have hb_le : b ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := E true true)]
  have hq_le : q ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := F true true)]
  have heq0 : a * p + (1 - a) * ((p + q) / 2) = 3 / 4 := by
    have : (E false true).toReal = 1 - a := by linarith
    rw [this] at h0
    linarith
  have heq1 : b * p + (1 - b) * ((p + q) / 2) = 1 / 4 := by
    have : (E true true).toReal = 1 - b := by linarith
    rw [this] at h1
    linarith
  rcases le_total ((p + q) / 2) p with hrp | hpr
  · have hp_ge : 3 / 4 ≤ p := by nlinarith
    have hr_le : (p + q) / 2 ≤ 1 / 4 := by nlinarith
    linarith
  · have hr_ge : 3 / 4 ≤ (p + q) / 2 := by nlinarith
    have hp_le : p ≤ 1 / 4 := by nlinarith
    linarith

/-- Popescu–Rohrlich (PR) non-signaling box on `Bool`, assigning mass `1 / 2` to pairs `(x, y')`
with `x ⊕ y' = x' ∧ y` and `0` otherwise. -/
def prBox : NonSignalingBox Bool Bool Bool Bool where
  box p := PMF.ofFintype
    (fun q : Bool × Bool ↦
      if (Bool.xor q.1 q.2 == (p.1 && p.2)) = true then (2⁻¹ : ℝ≥0∞) else 0)
    (by
      have hcard : (Finset.univ.filter
          fun q : Bool × Bool ↦ (Bool.xor q.1 q.2 == (p.1 && p.2)) = true).card = 2 := by
        cases p with | mk x' y => cases x' <;> cases y <;> decide
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hcard, nsmul_eq_mul,
        Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  noBackwardSignaling x x' y₁ y₂ := by
    cases x <;> cases x' <;> cases y₁ <;> cases y₂ <;> simp
  noForwardSignaling y y' x'₁ x'₂ := by
    cases y <;> cases y' <;> cases x'₁ <;> cases x'₂ <;> simp

/-- Pointwise evaluation of `prBox.box` in `ℝ≥0∞`. -/
theorem prBox_apply (x' y x y' : Bool) :
    prBox.box (x', y) (x, y') =
      if (Bool.xor x y' == (x' && y)) = true then (2⁻¹ : ℝ≥0∞) else 0 := rfl

/-- Real-valued pointwise evaluation of `prBox.box`. -/
theorem toReal_prBox_apply (x' y x y' : Bool) :
    (prBox.box (x', y) (x, y')).toReal =
      if (Bool.xor x y' == (x' && y)) = true then 1 / 2 else 0 := by
  rw [prBox_apply]
  split_ifs <;> norm_num

/-- The backward marginal of `prBox` is uniform on `Bool`. -/
theorem backwardMarginal_prBox (x' : Bool) :
    prBox.backwardMarginal x' = PMF.uniformFintype Bool := by
  ext x
  rw [← NonSignalingBox.sum_snd_box_eq_backwardMarginal _ x x' false]
  cases x <;> cases x' <;> simp [prBox_apply]

/-- The forward marginal of `prBox` is uniform on `Bool`. -/
theorem forwardMarginal_prBox (y : Bool) :
    prBox.forwardMarginal y = PMF.uniformFintype Bool := by
  ext y'
  rw [← NonSignalingBox.sum_fst_box_eq_forwardMarginal _ y y' false]
  cases y <;> cases y' <;> simp [prBox_apply]

/-- `prBox` is not of the separable product form `separableBox E F` for any channels `E` and `F`.
-/
theorem prBox_ne_separableBox (E F : DiscreteChannel Bool Bool) :
    prBox ≠ separableBox E F := by
  intro hEq
  have h00 : E false false * F false false = (2⁻¹ : ℝ≥0∞) := by
    simpa [prBox_apply] using
      congrArg (fun B : NonSignalingBox Bool Bool Bool Bool ↦ B.box (false, false) (false, false))
        hEq.symm
  have h11 : E false true * F true true = (2⁻¹ : ℝ≥0∞) := by
    simpa [prBox_apply] using
      congrArg (fun B : NonSignalingBox Bool Bool Bool Bool ↦ B.box (false, true) (true, true))
        hEq.symm
  have h01 : E false false * F true true = 0 := by
    simpa [prBox_apply] using
      congrArg (fun B : NonSignalingBox Bool Bool Bool Bool ↦ B.box (false, true) (false, true))
        hEq.symm
  rcases mul_eq_zero.mp h01 with hE | hF
  · rw [hE, zero_mul] at h00
    exact absurd h00.symm (by simp)
  · rw [hF, mul_zero] at h11
    exact absurd h11.symm (by simp)

/-- One-way no-forward signaling box on `Bool` that signals `y` backward into `x` while keeping
the `Y'`-marginal constant (`PMF.pure true`), demonstrating that `ForwardNonSignalingBox` is
strictly larger than `NonSignalingBox`. -/
def backwardSignalingOnlyBox : ForwardNonSignalingBox Bool Bool Bool Bool where
  box p := PMF.pure (p.2, true)
  noForwardSignaling _ _ _ _ := rfl

/-- Pointwise evaluation of `backwardSignalingOnlyBox.box` in `ℝ≥0∞`. -/
theorem backwardSignalingOnlyBox_apply (x' y x y' : Bool) :
    backwardSignalingOnlyBox.box (x', y) (x, y') =
      if (x, y') = (y, true) then 1 else 0 := by
  simp only [backwardSignalingOnlyBox, PMF.pure_apply]
  split_ifs <;> simp_all

/-- `backwardSignalingOnlyBox` violates no-backward signaling and therefore does not arise from
any `NonSignalingBox`. -/
theorem not_exists_nonSignalingBox_toForwardNonSignalingBox_eq :
    ¬ ∃ B : NonSignalingBox Bool Bool Bool Bool,
      B.toForwardNonSignalingBox = backwardSignalingOnlyBox := by
  rintro ⟨B, hEq⟩
  have hns := B.noBackwardSignaling true false true false
  have hbox : ∀ p, B.box p = backwardSignalingOnlyBox.box p := fun p ↦
    congrArg (fun F : ForwardNonSignalingBox Bool Bool Bool Bool ↦ F.box p) hEq
  simp only [hbox, backwardSignalingOnlyBox_apply, Fintype.sum_bool] at hns
  norm_num at hns

/-- Even though `backwardSignalingOnlyBox` violates no-backward signaling, wrapping it around
`binarySymmetricChannel (1 / 2)` still produces a valid normalized channel `fun _ ↦ PMF.pure true`.
-/
theorem forwardNonSignalingSimulable_constTrue_bscHalf :
    ForwardNonSignalingSimulable (fun _ : Bool ↦ PMF.pure true)
      (binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num)) := by
  refine ⟨backwardSignalingOnlyBox, fun x' y' ↦ ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff'
    ((PMF.pure true).apply_ne_top y')
    (ENNReal.sum_ne_top.mpr fun x _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦
      ENNReal.mul_ne_top ((backwardSignalingOnlyBox.box (x', y)).apply_ne_top (x, y'))
        ((binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num) x).apply_ne_top y))).mp
  rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦
    ENNReal.mul_ne_top ((backwardSignalingOnlyBox.box (x', y)).apply_ne_top (x, y'))
      ((binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num) x).apply_ne_top y)]
  cases x' <;> cases y' <;>
    simp [backwardSignalingOnlyBox_apply, PMF.pure_apply] <;>
    norm_num

end BoolBenchmarks

end Papers.arxiv_2609_34213

end
