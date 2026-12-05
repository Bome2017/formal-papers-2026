module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Motzkin paths with two
   variants of level steps on odd levels -- a kernel method approach", arXiv:2605.10113,
   https://arxiv.org/abs/2605.10113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Two-Layer Motzkin Automaton and Bivariate Generating Series

Formalization of the two-layer Motzkin automaton and its univariate, bivariate, and open-path
generating series over commutative semirings and commutative rings.

## Main declarations

- `ParityLayer`, `TwoLayerWalk`: parity layers (`even`, `odd`) and length-`n` automaton walks.
- `ParityMotzkinStep`, `ParityMotzkinPath`, `oddVariantWeight`, `evenVariantWeight`,
  `OddVariantMotzkinPath`, `EvenVariantMotzkinPath`, `card_parityMotzkinPath_eq_motzkinWeightSum`:
  parity-weighted Motzkin paths and cardinality bridge to `Combinatorics.motzkinWeightSum`.
- `even_of_twoLayerWalk_even`, `odd_of_twoLayerWalk_odd`, `isEmpty_twoLayerWalk_odd_even`,
  `isEmpty_twoLayerWalk_even_odd`, `twoLayerWalkEquivParityMotzkinPath`, `twoLayerWalkEvenEquiv`,
  `twoLayerWalkOddEquiv`, `isEmpty_twoLayerWalk_of_lt`: reachability invariants and bijections.
- `topWalkSeries`, `botWalkSeries`, `topWalkSeries_zero_eq`, `topWalkSeries_succ_eq`,
  `botWalkSeries_zero_eq`, `botWalkSeries_succ_eq`: univariate walk series and step recurrences.
- `bivarTopSeries`, `bivarBotSeries`, `bivarSystem_top`, `bivarSystem_bot`, `bivarDenom`,
  `bivarDenom_one_two`, `bivarDenom_two_one`, `bivarDenom_mul_bivarTopSeries`,
  `bivarDenom_mul_bivarBotSeries`: bivariate generating series in `(R⟦X⟧)⟦X⟧` and kernel system.
- `openWalkSeries`, `coeff_openWalkSeries_eq_card_oddVariant`,
  `coeff_openWalkSeries_eq_card_evenVariant`, `openWalkSeries_functional_eq`: open-path
  generating series and linear functional equation.
- `evalSeries`, `evalSeries_C`, `evalSeries_X`: evaluation ring homomorphism for bivariate series.

## Source correspondence

- `A176677-neu.tex` (`arXiv:2605.10113v2`), Sections 1 & 3
  (`\label{pso1}`, `\label{pso2}`, `\label{pso3}`).
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2605_10113

/-! ### Parity layers and the two-layer Motzkin automaton -/

/-- Parity layer of the two-layer Motzkin automaton (`even` on top, `odd` at bottom). -/
inductive ParityLayer : Type | even : ParityLayer | odd : ParityLayer deriving DecidableEq, Repr

namespace ParityLayer

instance instFintype : Fintype ParityLayer where
  elems := ⟨[ParityLayer.even, ParityLayer.odd], by decide⟩
  complete l := by cases l <;> simp

/-- Opposite parity layer (`even ↔ odd`). -/
@[expose] def flip : ParityLayer → ParityLayer | .even => .odd | .odd => .even

@[simp] theorem flip_even : flip .even = .odd := rfl
@[simp] theorem flip_odd : flip .odd = .even := rfl
@[simp] theorem flip_flip (l : ParityLayer) : l.flip.flip = l := by cases l <;> rfl

/-- Number of level-step loop variants on layer `l` (`wTop` on `even`, `wBot` on `odd`). -/
@[expose] def levelCount (wTop wBot : ℕ) : ParityLayer → ℕ | .even => wTop | .odd => wBot

@[simp] theorem levelCount_even (wTop wBot : ℕ) : levelCount wTop wBot .even = wTop := rfl
@[simp] theorem levelCount_odd (wTop wBot : ℕ) : levelCount wTop wBot .odd = wBot := rfl

/-- Parity indicator (`0` for `even`, `1` for `odd`). -/
@[expose] def toNat : ParityLayer → ℕ | .even => 0 | .odd => 1

@[simp] theorem toNat_even : toNat .even = 0 := rfl
@[simp] theorem toNat_odd : toNat .odd = 1 := rfl

private lemma even_add_flip_toNat (i : ℕ) (l : ParityLayer) :
    Even (i + 1 + l.toNat) ↔ Even (i + l.flip.toNat) := by
  cases l <;> simp [Nat.even_add_one, add_assoc]

end ParityLayer

/-- Length-`n` walk in the two-layer Motzkin automaton from `q₁` to `q₂`, with `wTop` level
variants on `even` states and `wBot` level variants on `odd` states. -/
inductive TwoLayerWalk (wTop wBot : ℕ) : ℕ → ℕ × ParityLayer → ℕ × ParityLayer → Type
  | nil (q : ℕ × ParityLayer) : TwoLayerWalk wTop wBot 0 q q
  | up {n i : ℕ} {layer : ParityLayer} {q : ℕ × ParityLayer}
      (tail : TwoLayerWalk wTop wBot n (i + 1, layer.flip) q) :
      TwoLayerWalk wTop wBot (n + 1) (i, layer) q
  | level {n i : ℕ} {layer : ParityLayer} {q : ℕ × ParityLayer}
      (c : Fin (layer.levelCount wTop wBot)) (tail : TwoLayerWalk wTop wBot n (i, layer) q) :
      TwoLayerWalk wTop wBot (n + 1) (i, layer) q
  | down {n i : ℕ} {layer : ParityLayer} {q : ℕ × ParityLayer}
      (tail : TwoLayerWalk wTop wBot n (i, layer.flip) q) :
      TwoLayerWalk wTop wBot (n + 1) (i + 1, layer) q

namespace TwoLayerWalk

/-- First-step decomposition of a non-empty walk in the two-layer automaton. -/
def equivSuccLeft (wTop wBot n i : ℕ) (layer : ParityLayer) (q : ℕ × ParityLayer) :
    TwoLayerWalk wTop wBot (n + 1) (i, layer) q ≃
      TwoLayerWalk wTop wBot n (i + 1, layer.flip) q ⊕
        (Fin (layer.levelCount wTop wBot) × TwoLayerWalk wTop wBot n (i, layer) q) ⊕
        (match i with | 0 => Empty | i' + 1 => TwoLayerWalk wTop wBot n (i', layer.flip) q) where
  toFun
    | .up t => Sum.inl t | .level c t => Sum.inr (Sum.inl (c, t)) | .down t => Sum.inr (Sum.inr t)
  invFun
    | Sum.inl t => .up t | Sum.inr (Sum.inl (c, t)) => .level c t
    | Sum.inr (Sum.inr t) => match i, t with | 0, t => t.elim | _ + 1, t => .down t
  left_inv w := by cases w <;> rfl
  right_inv x := by
    rcases x with _ | ⟨_, _⟩ | t
    · rfl
    · rfl
    · cases i with | zero => exact t.elim | succ _ => rfl

instance instDecidableEq (wTop wBot : ℕ) :
    ∀ {n : ℕ} {q₁ q₂ : ℕ × ParityLayer}, DecidableEq (TwoLayerWalk wTop wBot n q₁ q₂)
  | 0, q₁, q₂ =>
    if h : q₁ = q₂ then by subst h; exact fun a b ↦ isTrue (by cases a; cases b; rfl)
    else fun a ↦ False.elim (by cases a; exact h rfl)
  | n + 1, (i, layer), q₂ =>
    let _ := instDecidableEq wTop wBot (n := n) (q₁ := (i + 1, layer.flip)) (q₂ := q₂)
    let _ := instDecidableEq wTop wBot (n := n) (q₁ := (i, layer)) (q₂ := q₂)
    let _ : DecidableEq (match i with
        | 0 => Empty | i' + 1 => TwoLayerWalk wTop wBot n (i', layer.flip) q₂) :=
      match i with | 0 => inferInstanceAs (DecidableEq Empty) | _ + 1 => instDecidableEq wTop wBot
    (equivSuccLeft wTop wBot n i layer q₂).decidableEq

instance instFintype (wTop wBot : ℕ) :
    ∀ {n : ℕ} {q₁ q₂ : ℕ × ParityLayer}, Fintype (TwoLayerWalk wTop wBot n q₁ q₂)
  | 0, q₁, q₂ =>
    if h : q₁ = q₂ then ⟨{h ▸ .nil q₁}, fun w ↦ by cases w; simp⟩
    else ⟨∅, fun w ↦ by cases w; exact False.elim (h rfl)⟩
  | n + 1, (i, layer), q₂ =>
    let _ := instFintype wTop wBot (n := n) (q₁ := (i + 1, layer.flip)) (q₂ := q₂)
    let _ := instFintype wTop wBot (n := n) (q₁ := (i, layer)) (q₂ := q₂)
    let _ : Fintype (match i with
        | 0 => Empty | i' + 1 => TwoLayerWalk wTop wBot n (i', layer.flip) q₂) :=
      match i with | 0 => inferInstanceAs (Fintype Empty) | _ + 1 => instFintype wTop wBot
    Fintype.ofEquiv _ (equivSuccLeft wTop wBot n i layer q₂).symm

/-- Append a single step `s : TwoLayerWalk wTop wBot 1 q₂ q₃` to a length-`n` walk. -/
def snoc {wTop wBot : ℕ} {q₁ : ℕ × ParityLayer} :
    ∀ {n : ℕ} {q₂ q₃ : ℕ × ParityLayer},
      TwoLayerWalk wTop wBot n q₁ q₂ → TwoLayerWalk wTop wBot 1 q₂ q₃ →
      TwoLayerWalk wTop wBot (n + 1) q₁ q₃
  | _, _, _, .nil _, s => s
  | _, _, _, .up t, s => .up (t.snoc s)
  | _, _, _, .level c t, s => .level c (t.snoc s)
  | _, _, _, .down t, s => .down (t.snoc s)

private def splitLast {wTop wBot : ℕ} :
    ∀ {n : ℕ} {q₁ q₃ : ℕ × ParityLayer}, TwoLayerWalk wTop wBot (n + 1) q₁ q₃ →
      Σ q₂ : ℕ × ParityLayer, TwoLayerWalk wTop wBot n q₁ q₂ × TwoLayerWalk wTop wBot 1 q₂ q₃
  | 0, q₁, _, w => ⟨q₁, .nil q₁, w⟩
  | n + 1, _, _, .up t => let ⟨q₂, pre, s⟩ := splitLast (n := n) t; ⟨q₂, .up pre, s⟩
  | n + 1, _, _, .level c t => let ⟨q₂, pre, s⟩ := splitLast (n := n) t; ⟨q₂, .level c pre, s⟩
  | n + 1, _, _, .down t => let ⟨q₂, pre, s⟩ := splitLast (n := n) t; ⟨q₂, .down pre, s⟩

private lemma snoc_splitLast {wTop wBot : ℕ} :
    ∀ {n : ℕ} {q₁ q₃ : ℕ × ParityLayer} (w : TwoLayerWalk wTop wBot (n + 1) q₁ q₃),
      (splitLast w).2.1.snoc (splitLast w).2.2 = w
  | 0, _, _, _ => rfl
  | n + 1, _, _, .up t => by
    have ih := snoc_splitLast (n := n) t
    rw [splitLast]; generalize splitLast (n := n) t = p at ih ⊢
    rcases p with ⟨_, _, _⟩; exact congrArg up ih
  | n + 1, _, _, .level c t => by
    have ih := snoc_splitLast (n := n) t
    rw [splitLast]; generalize splitLast (n := n) t = p at ih ⊢
    rcases p with ⟨_, _, _⟩; exact congrArg (level c) ih
  | n + 1, _, _, .down t => by
    have ih := snoc_splitLast (n := n) t
    rw [splitLast]; generalize splitLast (n := n) t = p at ih ⊢
    rcases p with ⟨_, _, _⟩; exact congrArg down ih

private lemma splitLast_snoc {wTop wBot : ℕ} {q₁ : ℕ × ParityLayer} :
    ∀ {n : ℕ} {q₂ q₃ : ℕ × ParityLayer}
      (pre : TwoLayerWalk wTop wBot n q₁ q₂) (s : TwoLayerWalk wTop wBot 1 q₂ q₃),
      splitLast (pre.snoc s) = ⟨q₂, pre, s⟩
  | 0, _, _, .nil _, _ => rfl
  | n + 1, _, _, .up t, s => by
    have ih := splitLast_snoc (n := n) t s
    rw [snoc, splitLast]; generalize splitLast (t.snoc s) = p at ih ⊢; subst ih; rfl
  | n + 1, _, _, .level c t, s => by
    have ih := splitLast_snoc (n := n) t s
    rw [snoc, splitLast]; generalize splitLast (t.snoc s) = p at ih ⊢; subst ih; rfl
  | n + 1, _, _, .down t, s => by
    have ih := splitLast_snoc (n := n) t s
    rw [snoc, splitLast]; generalize splitLast (t.snoc s) = p at ih ⊢; subst ih; rfl

private def toRightSplit {wTop wBot n : ℕ} {q₁ : ℕ × ParityLayer} :
    ∀ (i : ℕ) (layer : ParityLayer),
      (Σ q₂, TwoLayerWalk wTop wBot n q₁ q₂ × TwoLayerWalk wTop wBot 1 q₂ (i, layer)) →
      (match i with | 0 => Empty | i' + 1 => TwoLayerWalk wTop wBot n q₁ (i', layer.flip)) ⊕
        (Fin (layer.levelCount wTop wBot) × TwoLayerWalk wTop wBot n q₁ (i, layer)) ⊕
        TwoLayerWalk wTop wBot n q₁ (i + 1, layer.flip)
  | _ + 1, .even, ⟨(_, .odd), pre, .up (.nil _)⟩ => Sum.inl pre
  | _ + 1, .odd, ⟨(_, .even), pre, .up (.nil _)⟩ => Sum.inl pre
  | _, .even, ⟨(_, .even), pre, .level c (.nil _)⟩ => Sum.inr (Sum.inl (c, pre))
  | _, .odd, ⟨(_, .odd), pre, .level c (.nil _)⟩ => Sum.inr (Sum.inl (c, pre))
  | _, .even, ⟨(_, .odd), pre, .down (.nil _)⟩ => Sum.inr (Sum.inr pre)
  | _, .odd, ⟨(_, .even), pre, .down (.nil _)⟩ => Sum.inr (Sum.inr pre)

private def fromRightSplit {wTop wBot n : ℕ} {q₁ : ℕ × ParityLayer}
    (i : ℕ) (layer : ParityLayer) :
    (match i with | 0 => Empty | i' + 1 => TwoLayerWalk wTop wBot n q₁ (i', layer.flip)) ⊕
      (Fin (layer.levelCount wTop wBot) × TwoLayerWalk wTop wBot n q₁ (i, layer)) ⊕
      TwoLayerWalk wTop wBot n q₁ (i + 1, layer.flip) →
    TwoLayerWalk wTop wBot (n + 1) q₁ (i, layer)
  | Sum.inl pre =>
    match i, layer, pre with
    | 0, _, pre => pre.elim
    | i' + 1, .even, pre => pre.snoc (.up (.nil (i' + 1, .even)))
    | i' + 1, .odd, pre => pre.snoc (.up (.nil (i' + 1, .odd)))
  | Sum.inr (Sum.inl (c, pre)) => pre.snoc (.level c (.nil (i, layer)))
  | Sum.inr (Sum.inr pre) =>
    match layer, pre with
    | .even, pre => pre.snoc (.down (.nil (i, .even)))
    | .odd, pre => pre.snoc (.down (.nil (i, .odd)))

private lemma fromRightSplit_toRightSplit {wTop wBot n : ℕ} {q₁ : ℕ × ParityLayer}
    (i : ℕ) (layer : ParityLayer)
    (p : Σ q₂, TwoLayerWalk wTop wBot n q₁ q₂ × TwoLayerWalk wTop wBot 1 q₂ (i, layer)) :
    fromRightSplit i layer (toRightSplit i layer p) = p.2.1.snoc p.2.2 := by
  rcases p with ⟨⟨_, l₂⟩, _, s⟩
  cases s with
  | up t => cases t; cases l₂ <;> rfl
  | level _ t => cases t; cases layer <;> cases i <;> rfl
  | down t => cases t; cases l₂ <;> cases i <;> rfl

/-- Last-step decomposition of walks ending at `(i, layer)`. -/
def equivSuccRight (wTop wBot n : ℕ) (q₁ : ℕ × ParityLayer) (i : ℕ) (layer : ParityLayer) :
    TwoLayerWalk wTop wBot (n + 1) q₁ (i, layer) ≃
      (match i with | 0 => Empty | i' + 1 => TwoLayerWalk wTop wBot n q₁ (i', layer.flip)) ⊕
        (Fin (layer.levelCount wTop wBot) × TwoLayerWalk wTop wBot n q₁ (i, layer)) ⊕
        TwoLayerWalk wTop wBot n q₁ (i + 1, layer.flip) where
  toFun w := toRightSplit i layer (splitLast w)
  invFun := fromRightSplit i layer
  left_inv w := (fromRightSplit_toRightSplit i layer (splitLast w)).trans (snoc_splitLast w)
  right_inv x := by
    rcases x with pre | ⟨c, pre⟩ | pre
    · cases i with
      | zero => exact pre.elim
      | succ _ => cases layer <;> (dsimp only [fromRightSplit]; rw [splitLast_snoc]; rfl)
    · cases layer <;> (dsimp only [fromRightSplit]; rw [splitLast_snoc]; cases i <;> rfl)
    · cases layer <;> (dsimp only [fromRightSplit]; rw [splitLast_snoc]; cases i <;> rfl)

end TwoLayerWalk

private lemma twoLayerWalk_invariant {wTop wBot n : ℕ} {q₁ q₂ : ℕ × ParityLayer}
    (w : TwoLayerWalk wTop wBot n q₁ q₂) :
    (Even (q₁.1 + q₁.2.toNat) ↔ Even (q₂.1 + q₂.2.toNat)) ∧ q₂.1 ≤ q₁.1 + n := by
  induction w with
  | nil _ => exact ⟨Iff.rfl, Nat.le_add_right _ 0⟩
  | @up _ i layer _ _ ih =>
    have h : Even (i + layer.toNat) ↔ Even (i + 1 + layer.flip.toNat) := by
      simpa using (ParityLayer.even_add_flip_toNat i layer.flip).symm
    exact ⟨h.trans ih.1, by omega⟩
  | @level _ _ _ _ _ _ ih => exact ⟨ih.1, by omega⟩
  | @down _ i layer _ _ ih =>
    exact ⟨(ParityLayer.even_add_flip_toNat i layer).trans ih.1, by omega⟩

/-- Any walk in the two-layer automaton from `(0, even)` to `(i, even)` implies `Even i`. -/
theorem even_of_twoLayerWalk_even {wTop wBot n i : ℕ}
    (w : TwoLayerWalk wTop wBot n (0, .even) (i, .even)) : Even i := by
  simpa using (twoLayerWalk_invariant w).1.mp Even.zero

/-- Any walk in the two-layer automaton from `(0, even)` to `(i, odd)` implies `Odd i`. -/
theorem odd_of_twoLayerWalk_odd {wTop wBot n i : ℕ}
    (w : TwoLayerWalk wTop wBot n (0, .even) (i, .odd)) : Odd i := by
  have h : Even (i + 1) := by simpa using (twoLayerWalk_invariant w).1.mp Even.zero
  exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h)

/-- Odd-indexed states on the top (`even`) layer are unreachable from `(0, even)`. -/
theorem isEmpty_twoLayerWalk_odd_even {wTop wBot n i : ℕ} (hi : Odd i) :
    IsEmpty (TwoLayerWalk wTop wBot n (0, .even) (i, .even)) :=
  ⟨fun w ↦ (Nat.not_even_iff_odd.mpr hi) (even_of_twoLayerWalk_even w)⟩

/-- Even-indexed states on the bottom (`odd`) layer are unreachable from `(0, even)`. -/
theorem isEmpty_twoLayerWalk_even_odd {wTop wBot n i : ℕ} (hi : Even i) :
    IsEmpty (TwoLayerWalk wTop wBot n (0, .even) (i, .odd)) :=
  ⟨fun w ↦ (Nat.not_odd_iff_even.mpr hi) (odd_of_twoLayerWalk_odd w)⟩

/-- No walk of length `n` from `(0, even)` can reach height `i > n`. -/
theorem isEmpty_twoLayerWalk_of_lt {wTop wBot n i : ℕ} {layer : ParityLayer} (h : n < i) :
    IsEmpty (TwoLayerWalk wTop wBot n (0, .even) (i, layer)) :=
  ⟨fun w ↦ by have := (twoLayerWalk_invariant w).2; omega⟩

/-! ### Parity-weighted Motzkin paths and Figure 1–2 equivalences -/

/-- Elementary step of a Motzkin path at height `y` with `w y` variants of level steps. -/
inductive ParityMotzkinStep (w : ℕ → ℕ) (y : ℕ) : Type
  | up : ParityMotzkinStep w y
  | level (c : Fin (w y)) : ParityMotzkinStep w y
  | down : ParityMotzkinStep w y
  deriving DecidableEq, Repr

namespace ParityMotzkinStep

instance instFintype (w : ℕ → ℕ) (y : ℕ) : Fintype (ParityMotzkinStep w y) :=
  Fintype.ofEquiv (Unit ⊕ Fin (w y) ⊕ Unit)
    { toFun := fun
        | Sum.inl () => .up | Sum.inr (Sum.inl c) => .level c | Sum.inr (Sum.inr ()) => .down
      invFun := fun
        | .up => Sum.inl () | .level c => Sum.inr (Sum.inl c) | .down => Sum.inr (Sum.inr ())
      left_inv := fun x ↦ by rcases x with ⟨⟩ | c | ⟨⟩ <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Height transition from `y` along a `ParityMotzkinStep`. -/
@[expose] def nextHeight? {w : ℕ → ℕ} {y : ℕ} : ParityMotzkinStep w y → Option ℕ
  | .up => some (y + 1) | .level _ => some y | .down => match y with | 0 => none | y' + 1 => some y'

@[simp] theorem nextHeight?_up {w : ℕ → ℕ} (y : ℕ) :
    (ParityMotzkinStep.up : ParityMotzkinStep w y).nextHeight? = some (y + 1) := rfl
@[simp] theorem nextHeight?_level {w : ℕ → ℕ} (y : ℕ) (c : Fin (w y)) :
    (ParityMotzkinStep.level c : ParityMotzkinStep w y).nextHeight? = some y := rfl
@[simp] theorem nextHeight?_down_zero {w : ℕ → ℕ} :
    (ParityMotzkinStep.down : ParityMotzkinStep w 0).nextHeight? = none := rfl
@[simp] theorem nextHeight?_down_succ {w : ℕ → ℕ} (y : ℕ) :
    (ParityMotzkinStep.down : ParityMotzkinStep w (y + 1)).nextHeight? = some y := rfl

end ParityMotzkinStep

/-- Length-`p` Motzkin path in `ℕ × ℕ` from height `j` to `l` with `w y` level variants at `y`. -/
inductive ParityMotzkinPath (w : ℕ → ℕ) : ℕ → ℕ → ℕ → Type
  | nil (j : ℕ) : ParityMotzkinPath w 0 j j
  | cons {p j k l : ℕ} (s : ParityMotzkinStep w j) (hs : s.nextHeight? = some k)
      (tail : ParityMotzkinPath w p k l) : ParityMotzkinPath w (p + 1) j l

namespace ParityMotzkinPath

/-- First-step decomposition of a non-empty `ParityMotzkinPath`. -/
def equivSuccLeft (w : ℕ → ℕ) (p j l : ℕ) :
    ParityMotzkinPath w (p + 1) j l ≃
      ParityMotzkinPath w p (j + 1) l ⊕ (Fin (w j) × ParityMotzkinPath w p j l) ⊕
        (match j with | 0 => Empty | j' + 1 => ParityMotzkinPath w p j' l) where
  toFun
    | .cons .up hs tail => Sum.inl (Option.some.inj hs ▸ tail)
    | .cons (.level c) hs tail => Sum.inr (Sum.inl (c, Option.some.inj hs ▸ tail))
    | .cons .down hs tail =>
      match j, hs, tail with
      | 0, hs, _ => False.elim (by simp at hs)
      | _ + 1, hs, tail => Sum.inr (Sum.inr (Option.some.inj hs ▸ tail))
  invFun
    | Sum.inl tail => .cons .up rfl tail
    | Sum.inr (Sum.inl (c, tail)) => .cons (.level c) rfl tail
    | Sum.inr (Sum.inr y) => match j, y with | 0, y => y.elim | _ + 1, y => .cons .down rfl y
  left_inv ω := by
    cases ω with
    | @cons _ _ k _ s hs tail =>
      cases s with
      | up => obtain rfl : j + 1 = k := Option.some.inj hs; rfl
      | level c => obtain rfl : j = k := Option.some.inj hs; rfl
      | down =>
        cases j with
        | zero => simp at hs
        | succ j' => obtain rfl : j' = k := Option.some.inj hs; rfl
  right_inv x := by
    rcases x with _ | ⟨_, _⟩ | y
    · rfl
    · rfl
    · cases j with | zero => exact y.elim | succ _ => rfl

instance instDecidableEq (w : ℕ → ℕ) : ∀ {p j l : ℕ}, DecidableEq (ParityMotzkinPath w p j l)
  | 0, j, l =>
    if h : j = l then by subst h; exact fun a b ↦ isTrue (by cases a; cases b; rfl)
    else fun a ↦ False.elim (by cases a; exact h rfl)
  | p + 1, j, l =>
    let _ := instDecidableEq w (p := p) (j := j + 1) (l := l)
    let _ := instDecidableEq w (p := p) (j := j) (l := l)
    let _ : DecidableEq (match j with | 0 => Empty | j' + 1 => ParityMotzkinPath w p j' l) :=
      match j with | 0 => inferInstanceAs (DecidableEq Empty) | _ + 1 => instDecidableEq w
    (equivSuccLeft w p j l).decidableEq

instance instFintype (w : ℕ → ℕ) : ∀ {p j l : ℕ}, Fintype (ParityMotzkinPath w p j l)
  | 0, j, l =>
    if h : j = l then ⟨{h ▸ .nil j}, fun ω ↦ by cases ω; simp⟩
    else ⟨∅, fun ω ↦ by cases ω; exact False.elim (h rfl)⟩
  | p + 1, j, l =>
    let _ := instFintype w (p := p) (j := j + 1) (l := l)
    let _ := instFintype w (p := p) (j := j) (l := l)
    let _ : Fintype (match j with | 0 => Empty | j' + 1 => ParityMotzkinPath w p j' l) :=
      match j with | 0 => inferInstanceAs (Fintype Empty) | _ + 1 => instFintype w
    Fintype.ofEquiv _ (equivSuccLeft w p j l).symm

lemma le_add_of_path {w : ℕ → ℕ} : ∀ {p j l : ℕ}, ParityMotzkinPath w p j l → l ≤ j + p
  | 0, j, _, .nil _ => Nat.le_add_right j 0
  | p + 1, j, _, .cons s hs tail => by
    have ih := le_add_of_path tail
    cases s with
    | up => obtain rfl : j + 1 = _ := Option.some.inj hs; omega
    | level _ => obtain rfl : j = _ := Option.some.inj hs; omega
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = _ := Option.some.inj hs; omega

instance instFintypeSigma (w : ℕ → ℕ) (n j : ℕ) :
    Fintype (Σ l : ℕ, ParityMotzkinPath w n j l) :=
  Fintype.ofEquiv (Σ l : Fin (j + n + 1), ParityMotzkinPath w n j l.1)
    { toFun := fun ⟨l, ω⟩ ↦ ⟨l.1, ω⟩
      invFun := fun ⟨l, ω⟩ ↦ ⟨⟨l, Nat.lt_succ_of_le (le_add_of_path ω)⟩, ω⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

end ParityMotzkinPath

/-- Level-step variant count at height `y` with two variants on odd levels. -/
@[expose] def oddVariantWeight (y : ℕ) : ℕ := if Even y then 1 else 2

/-- Level-step variant count at height `y` with two variants on even levels. -/
@[expose] def evenVariantWeight (y : ℕ) : ℕ := if Even y then 2 else 1

/-- Motzkin path of length `p` from `j` to `l` with two level-step variants on odd levels. -/
abbrev OddVariantMotzkinPath (p j l : ℕ) : Type := ParityMotzkinPath oddVariantWeight p j l

/-- Motzkin path of length `p` from `j` to `l` with two level-step variants on even levels. -/
abbrev EvenVariantMotzkinPath (p j l : ℕ) : Type := ParityMotzkinPath evenVariantWeight p j l

/-- Cardinality of `ParityMotzkinPath w p j l` as `Combinatorics.motzkinWeightSum`. -/
theorem card_parityMotzkinPath_eq_motzkinWeightSum (w : ℕ → ℕ) (p j l : ℕ) :
    Fintype.card (ParityMotzkinPath w p j l) =
      Combinatorics.motzkinWeightSum w (fun _ ↦ (1 : ℕ)) p j l := by
  induction p generalizing j l with
  | zero =>
    rw [Combinatorics.motzkinWeightSum_zero]
    by_cases h : j = l
    · subst h
      have hu : ∀ ω : ParityMotzkinPath w 0 j j, ω = .nil j := fun ω ↦ by cases ω; rfl
      have : Unique (ParityMotzkinPath w 0 j j) := ⟨⟨.nil j⟩, hu⟩; simp
    · have : IsEmpty (ParityMotzkinPath w 0 j l) := ⟨fun ω ↦ by cases ω; exact h rfl⟩; simp [h]
  | succ p ih =>
    rw [Combinatorics.motzkinWeightSum_succ_left]
    cases j with
    | zero => rw [Fintype.card_congr (ParityMotzkinPath.equivSuccLeft w p 0 l)]; simp [ih]
    | succ j' =>
      rw [Fintype.card_congr (ParityMotzkinPath.equivSuccLeft w p (j' + 1) l)]
      simp [ih, add_assoc]

private def layerAt (j : ℕ) (l₀ : ParityLayer) (y : ℕ) : ParityLayer :=
  if Even (j + y) then l₀ else l₀.flip

private lemma layerAt_succ_flip (j : ℕ) (l₀ : ParityLayer) :
    layerAt (j + 1) l₀.flip = layerAt j l₀ := by
  ext y; by_cases h : Even (j + y)
  · have h' : ¬ Even (j + 1 + y) := by rw [add_right_comm, Nat.even_add_one]; exact not_not.mpr h
    simp [layerAt, h, h']
  · have h' : Even (j + 1 + y) := by rw [add_right_comm, Nat.even_add_one]; exact h
    simp [layerAt, h, h']

private def walkWeightFrom (wTop wBot j : ℕ) (l₀ : ParityLayer) (y : ℕ) : ℕ :=
  (layerAt j l₀ y).levelCount wTop wBot

private lemma walkWeightFrom_self (wTop wBot j : ℕ) (l₀ : ParityLayer) :
    walkWeightFrom wTop wBot j l₀ j = l₀.levelCount wTop wBot := by
  have hev : Even (j + j) := ⟨j, by ring⟩; simp [walkWeightFrom, layerAt, hev]

private lemma walkWeightFrom_succ_flip (wTop wBot j : ℕ) (l₀ : ParityLayer) :
    walkWeightFrom wTop wBot (j + 1) l₀.flip = walkWeightFrom wTop wBot j l₀ := by
  funext y; simp [walkWeightFrom, layerAt_succ_flip]

private lemma walkWeightFrom_zero_even (wTop wBot : ℕ) :
    walkWeightFrom wTop wBot 0 .even = fun y ↦ if Even y then wTop else wBot := by
  funext y; by_cases h : Even y <;> simp [walkWeightFrom, layerAt, h]

private def walkMidEquiv (wTop wBot n j : ℕ) (l₀ : ParityLayer) (l : ℕ)
    (ih : (Σ layer : ParityLayer, TwoLayerWalk wTop wBot n (j, l₀) (l, layer)) ≃
      ParityMotzkinPath (walkWeightFrom wTop wBot j l₀) n j l) :
    (Σ layer, Fin (l₀.levelCount wTop wBot) × TwoLayerWalk wTop wBot n (j, l₀) (l, layer)) ≃
      Fin (walkWeightFrom wTop wBot j l₀ j) ×
        ParityMotzkinPath (walkWeightFrom wTop wBot j l₀) n j l :=
  (Equiv.sigmaCongrRight (fun _ ↦ Equiv.prodComm _ _)).trans
    ((Equiv.sigmaProdDistrib (fun layer ↦ TwoLayerWalk wTop wBot n (j, l₀) (l, layer))
      (Fin (l₀.levelCount wTop wBot))).symm.trans
      ((Equiv.prodComm _ _).trans
        (Equiv.prodCongr (Equiv.cast (congrArg Fin (walkWeightFrom_self wTop wBot j l₀).symm)) ih)))

private def walkUpEquiv (wTop wBot n j : ℕ) (l₀ : ParityLayer) (l : ℕ)
    (ih : (Σ layer : ParityLayer, TwoLayerWalk wTop wBot n (j + 1, l₀.flip) (l, layer)) ≃
      ParityMotzkinPath (walkWeightFrom wTop wBot (j + 1) l₀.flip) n (j + 1) l) :
    (Σ layer, TwoLayerWalk wTop wBot n (j + 1, l₀.flip) (l, layer)) ≃
      ParityMotzkinPath (walkWeightFrom wTop wBot j l₀) n (j + 1) l :=
  ih.trans (Equiv.cast (congrArg (fun w ↦ ParityMotzkinPath w n (j + 1) l)
    (walkWeightFrom_succ_flip wTop wBot j l₀)))

private def walkEquivFrom (wTop wBot : ℕ) :
    ∀ (n j : ℕ) (l₀ : ParityLayer) (l : ℕ),
      (Σ layer : ParityLayer, TwoLayerWalk wTop wBot n (j, l₀) (l, layer)) ≃
        ParityMotzkinPath (walkWeightFrom wTop wBot j l₀) n j l
  | 0, j, l₀, l =>
    if h : j = l then by
      subst h
      have h1 : ∀ x : Σ layer : ParityLayer, TwoLayerWalk wTop wBot 0 (j, l₀) (j, layer),
          x = ⟨l₀, .nil (j, l₀)⟩ := fun ⟨_, w⟩ ↦ by cases w; rfl
      have h2 : ∀ y : ParityMotzkinPath (walkWeightFrom wTop wBot j l₀) 0 j j, y = .nil j :=
        fun y ↦ by cases y; rfl
      let _ : Unique (Σ layer : ParityLayer, TwoLayerWalk wTop wBot 0 (j, l₀) (j, layer)) :=
        ⟨⟨⟨l₀, .nil (j, l₀)⟩⟩, h1⟩
      let _ : Unique (ParityMotzkinPath (walkWeightFrom wTop wBot j l₀) 0 j j) := ⟨⟨.nil j⟩, h2⟩
      exact Equiv.ofUnique _ _
    else
      have _ : IsEmpty (Σ layer : ParityLayer, TwoLayerWalk wTop wBot 0 (j, l₀) (l, layer)) :=
        ⟨fun ⟨_, w⟩ ↦ by cases w; exact h rfl⟩
      have _ : IsEmpty (ParityMotzkinPath (walkWeightFrom wTop wBot j l₀) 0 j l) :=
        ⟨fun y ↦ by cases y; exact h rfl⟩
      Equiv.equivOfIsEmpty _ _
  | n + 1, 0, l₀, l =>
    let e1 := Equiv.sigmaCongrRight
      (fun layer ↦ (TwoLayerWalk.equivSuccLeft wTop wBot n 0 l₀ (l, layer)).trans
        (Equiv.sumAssoc _ _ _).symm)
    let e2 := Equiv.sigmaSumDistrib
      (fun layer ↦ TwoLayerWalk wTop wBot n (1, l₀.flip) (l, layer))
      (fun layer ↦ Fin (l₀.levelCount wTop wBot) × TwoLayerWalk wTop wBot n (0, l₀) (l, layer))
    let e3 := Equiv.sigmaSumDistrib
      (fun layer ↦ TwoLayerWalk wTop wBot n (1, l₀.flip) (l, layer) ⊕
        (Fin (l₀.levelCount wTop wBot) × TwoLayerWalk wTop wBot n (0, l₀) (l, layer)))
      (fun _ ↦ Empty)
    let eMid := walkMidEquiv wTop wBot n 0 l₀ l (walkEquivFrom wTop wBot n 0 l₀ l)
    let eUp := walkUpEquiv wTop wBot n 0 l₀ l (walkEquivFrom wTop wBot n 1 l₀.flip l)
    let eEmpty : (Σ _ : ParityLayer, Empty) ≃ Empty :=
      (Equiv.sigmaEquivProd ParityLayer Empty).trans (Equiv.prodEmpty ParityLayer)
    e1.trans (e3.trans ((Equiv.sumCongr e2 eEmpty).trans
      (((Equiv.sumCongr (Equiv.sumCongr eUp eMid) (Equiv.refl Empty)).trans
        (Equiv.sumAssoc _ _ _)).trans
        (ParityMotzkinPath.equivSuccLeft (walkWeightFrom wTop wBot 0 l₀) n 0 l).symm)))
  | n + 1, j' + 1, l₀, l =>
    let e1 := Equiv.sigmaCongrRight
      (fun layer ↦ (TwoLayerWalk.equivSuccLeft wTop wBot n (j' + 1) l₀ (l, layer)).trans
        (Equiv.sumAssoc _ _ _).symm)
    let e2 := Equiv.sigmaSumDistrib
      (fun layer ↦ TwoLayerWalk wTop wBot n (j' + 2, l₀.flip) (l, layer))
      (fun layer ↦ Fin (l₀.levelCount wTop wBot) ×
        TwoLayerWalk wTop wBot n (j' + 1, l₀) (l, layer))
    let e3 := Equiv.sigmaSumDistrib
      (fun layer ↦ TwoLayerWalk wTop wBot n (j' + 2, l₀.flip) (l, layer) ⊕
        (Fin (l₀.levelCount wTop wBot) × TwoLayerWalk wTop wBot n (j' + 1, l₀) (l, layer)))
      (fun layer ↦ TwoLayerWalk wTop wBot n (j', l₀.flip) (l, layer))
    let eMid := walkMidEquiv wTop wBot n (j' + 1) l₀ l (walkEquivFrom wTop wBot n (j' + 1) l₀ l)
    let eUp := walkUpEquiv wTop wBot n (j' + 1) l₀ l (walkEquivFrom wTop wBot n (j' + 2) l₀.flip l)
    let hw : walkWeightFrom wTop wBot j' l₀.flip = walkWeightFrom wTop wBot (j' + 1) l₀ := by
      simpa using (walkWeightFrom_succ_flip wTop wBot j' l₀.flip).symm
    let eDown : (Σ layer, TwoLayerWalk wTop wBot n (j', l₀.flip) (l, layer)) ≃
        ParityMotzkinPath (walkWeightFrom wTop wBot (j' + 1) l₀) n j' l :=
      (walkEquivFrom wTop wBot n j' l₀.flip l).trans
        (Equiv.cast (congrArg (fun w ↦ ParityMotzkinPath w n j' l) hw))
    e1.trans (e3.trans ((Equiv.sumCongr e2 (Equiv.refl _)).trans
      (((Equiv.sumCongr (Equiv.sumCongr eUp eMid) eDown).trans (Equiv.sumAssoc _ _ _)).trans
        (ParityMotzkinPath.equivSuccLeft (walkWeightFrom wTop wBot (j' + 1) l₀)
          n (j' + 1) l).symm)))

/-- Bijection between two-layer automaton walks from `(0, even)` to height `i` (across both
layers) and single-layer parity-weighted Motzkin paths from `0` to `i`. -/
def twoLayerWalkEquivParityMotzkinPath (wTop wBot n i : ℕ) :
    (Σ layer : ParityLayer, TwoLayerWalk wTop wBot n (0, .even) (i, layer)) ≃
      ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 i :=
  (walkEquivFrom wTop wBot n 0 .even i).trans
    (Equiv.cast (congrArg (fun w ↦ ParityMotzkinPath w n 0 i) (walkWeightFrom_zero_even wTop wBot)))

private def twoLayerWalkLayerEquiv (wTop wBot n i : ℕ) (layer : ParityLayer)
    (h : IsEmpty (TwoLayerWalk wTop wBot n (0, .even) (i, layer.flip))) :
    TwoLayerWalk wTop wBot n (0, .even) (i, layer) ≃
      ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 i :=
  Equiv.trans
    { toFun := fun w ↦ ⟨layer, w⟩
      invFun
        | ⟨.even, w⟩ => match layer with | .even => w | .odd => IsEmpty.elim h w
        | ⟨.odd, w⟩ => match layer with | .even => IsEmpty.elim h w | .odd => w
      left_inv := fun _ ↦ by cases layer <;> rfl
      right_inv := fun ⟨l, w⟩ ↦ by
        cases layer <;> cases l <;> first | rfl | exact IsEmpty.elim h w }
    (twoLayerWalkEquivParityMotzkinPath wTop wBot n i)

/-- Bijection between two-layer automaton walks from `(0, even)` to `(i, even)` for even `i`
and single-layer parity-weighted Motzkin paths from `0` to `i`. -/
def twoLayerWalkEvenEquiv (wTop wBot n : ℕ) {i : ℕ} (hi : Even i) :
    TwoLayerWalk wTop wBot n (0, .even) (i, .even) ≃
      ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 i :=
  twoLayerWalkLayerEquiv wTop wBot n i .even
    (isEmpty_twoLayerWalk_even_odd (wTop := wTop) (wBot := wBot) (n := n) hi)

/-- Bijection between two-layer automaton walks from `(0, even)` to `(i, odd)` for odd `i`
and single-layer parity-weighted Motzkin paths from `0` to `i`. -/
def twoLayerWalkOddEquiv (wTop wBot n : ℕ) {i : ℕ} (hi : Odd i) :
    TwoLayerWalk wTop wBot n (0, .even) (i, .odd) ≃
      ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 i :=
  twoLayerWalkLayerEquiv wTop wBot n i .odd
    (isEmpty_twoLayerWalk_odd_even (wTop := wTop) (wBot := wBot) (n := n) hi)

/-! ### Univariate generating series and step recurrences -/

noncomputable section

/-- Univariate generating series `f_i(z)` of walks from `(0, even)` to `(i, even)`. -/
def topWalkSeries (R : Type*) [Semiring R] (wTop wBot i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i, .even)) : R)

/-- Univariate generating series `g_i(z)` of walks from `(0, even)` to `(i, odd)`. -/
def botWalkSeries (R : Type*) [Semiring R] (wTop wBot i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i, .odd)) : R)

@[simp] theorem coeff_topWalkSeries (R : Type*) [Semiring R] (wTop wBot i n : ℕ) :
    PowerSeries.coeff n (topWalkSeries R wTop wBot i) =
      (Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i, .even)) : R) :=
  PowerSeries.coeff_mk n _

@[simp] theorem coeff_botWalkSeries (R : Type*) [Semiring R] (wTop wBot i n : ℕ) :
    PowerSeries.coeff n (botWalkSeries R wTop wBot i) =
      (Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i, .odd)) : R) :=
  PowerSeries.coeff_mk n _

/-- For even `i`, `coeff n (topWalkSeries R wTop wBot i)` counts parity-weighted Motzkin paths. -/
theorem coeff_topWalkSeries_eq_card_even (R : Type*) [Semiring R] (wTop wBot n : ℕ)
    {i : ℕ} (hi : Even i) :
    PowerSeries.coeff n (topWalkSeries R wTop wBot i) =
      (Fintype.card (ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 i) : R) := by
  rw [coeff_topWalkSeries, Fintype.card_congr (twoLayerWalkEvenEquiv wTop wBot n hi)]

/-- For odd `i`, `coeff n (botWalkSeries R wTop wBot i)` counts parity-weighted Motzkin paths. -/
theorem coeff_botWalkSeries_eq_card_odd (R : Type*) [Semiring R] (wTop wBot n : ℕ)
    {i : ℕ} (hi : Odd i) :
    PowerSeries.coeff n (botWalkSeries R wTop wBot i) =
      (Fintype.card (ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 i) : R) := by
  rw [coeff_botWalkSeries, Fintype.card_congr (twoLayerWalkOddEquiv wTop wBot n hi)]

/-- `topWalkSeries` vanishes at odd heights `i`. -/
theorem topWalkSeries_odd_eq_zero (R : Type*) [Semiring R] (wTop wBot : ℕ) {i : ℕ} (hi : Odd i) :
    topWalkSeries R wTop wBot i = 0 := by
  ext n; let _ := isEmpty_twoLayerWalk_odd_even (wTop := wTop) (wBot := wBot) (n := n) hi; simp

/-- `botWalkSeries` vanishes at even heights `i`. -/
theorem botWalkSeries_even_eq_zero (R : Type*) [Semiring R] (wTop wBot : ℕ)
    {i : ℕ} (hi : Even i) : botWalkSeries R wTop wBot i = 0 := by
  ext n; let _ := isEmpty_twoLayerWalk_even_odd (wTop := wTop) (wBot := wBot) (n := n) hi; simp

/-- `botWalkSeries` vanishes at height `0`. -/
theorem botWalkSeries_zero (R : Type*) [Semiring R] (wTop wBot : ℕ) :
    botWalkSeries R wTop wBot 0 = 0 := botWalkSeries_even_eq_zero R wTop wBot Even.zero

/-- Coefficients of `topWalkSeries` vanish below height `i`. -/
theorem coeff_topWalkSeries_eq_zero_of_lt (R : Type*) [Semiring R] (wTop wBot : ℕ)
    {i n : ℕ} (h : n < i) : PowerSeries.coeff n (topWalkSeries R wTop wBot i) = 0 := by
  let _ := isEmpty_twoLayerWalk_of_lt (wTop := wTop) (wBot := wBot) (layer := .even) h; simp

/-- Coefficients of `botWalkSeries` vanish below height `i`. -/
theorem coeff_botWalkSeries_eq_zero_of_lt (R : Type*) [Semiring R] (wTop wBot : ℕ)
    {i n : ℕ} (h : n < i) : PowerSeries.coeff n (botWalkSeries R wTop wBot i) = 0 := by
  let _ := isEmpty_twoLayerWalk_of_lt (wTop := wTop) (wBot := wBot) (layer := .odd) h; simp

private lemma card_twoLayerWalk_succ_zero (wTop wBot n : ℕ) (layer : ParityLayer) :
    Fintype.card (TwoLayerWalk wTop wBot (n + 1) (0, .even) (0, layer)) =
      layer.levelCount wTop wBot * Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (0, layer)) +
        Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (1, layer.flip)) := by
  rw [Fintype.card_congr (TwoLayerWalk.equivSuccRight wTop wBot n (0, .even) 0 layer)]; simp

private lemma card_twoLayerWalk_succ_succ (wTop wBot n i : ℕ) (layer : ParityLayer) :
    Fintype.card (TwoLayerWalk wTop wBot (n + 1) (0, .even) (i + 1, layer)) =
      layer.levelCount wTop wBot *
          Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i + 1, layer)) +
        Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i + 2, layer.flip)) +
        Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i, layer.flip)) := by
  rw [Fintype.card_congr (TwoLayerWalk.equivSuccRight wTop wBot n (0, .even) (i + 1) layer)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private def layerWalkSeries (R : Type*) [Semiring R] (wTop wBot : ℕ) : ParityLayer → ℕ → R⟦X⟧
  | .even => topWalkSeries R wTop wBot | .odd => botWalkSeries R wTop wBot

private lemma layerWalkSeries_zero_eq (R : Type*) [Semiring R] (wTop wBot : ℕ)
    (layer : ParityLayer) :
    layerWalkSeries R wTop wBot layer 0 =
      (match layer with | .even => (1 : R⟦X⟧) | .odd => 0) +
        (layer.levelCount wTop wBot : R⟦X⟧) * PowerSeries.X *
          layerWalkSeries R wTop wBot layer 0 +
        PowerSeries.X * layerWalkSeries R wTop wBot layer.flip 1 := by
  cases layer <;> ext (_ | n)
  · have hu : ∀ w : TwoLayerWalk wTop wBot 0 (0, .even) (0, .even), w = .nil (0, .even) :=
      fun w ↦ by cases w; rfl
    have : Unique (TwoLayerWalk wTop wBot 0 (0, .even) (0, .even)) := ⟨⟨.nil (0, .even)⟩, hu⟩
    simp [layerWalkSeries]
  · simp only [layerWalkSeries, map_add, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, zero_add, mul_assoc, PowerSeries.coeff_natCast_mul,
      PowerSeries.coeff_succ_X_mul, coeff_topWalkSeries, coeff_botWalkSeries,
      card_twoLayerWalk_succ_zero, ParityLayer.levelCount_even, ParityLayer.flip_even]
    push_cast; rfl
  · let _ := isEmpty_twoLayerWalk_even_odd (wTop := wTop) (wBot := wBot) (n := 0) Even.zero
    simp [layerWalkSeries]
  · simp only [layerWalkSeries, zero_add, map_add, mul_assoc, PowerSeries.coeff_natCast_mul,
      PowerSeries.coeff_succ_X_mul, coeff_botWalkSeries, coeff_topWalkSeries,
      card_twoLayerWalk_succ_zero, ParityLayer.levelCount_odd, ParityLayer.flip_odd]
    push_cast; rfl

private lemma layerWalkSeries_succ_eq (R : Type*) [Semiring R] (wTop wBot : ℕ)
    (layer : ParityLayer) (i : ℕ) :
    layerWalkSeries R wTop wBot layer (i + 1) =
      (layer.levelCount wTop wBot : R⟦X⟧) * PowerSeries.X *
          layerWalkSeries R wTop wBot layer (i + 1) +
        PowerSeries.X * layerWalkSeries R wTop wBot layer.flip (i + 2) +
        PowerSeries.X * layerWalkSeries R wTop wBot layer.flip i := by
  cases layer <;> ext (_ | n)
  · let _ := isEmpty_twoLayerWalk_of_lt (wTop := wTop) (wBot := wBot) (layer := .even)
      (Nat.zero_lt_succ i)
    simp [layerWalkSeries]
  · simp only [layerWalkSeries, map_add, mul_assoc, PowerSeries.coeff_natCast_mul,
      PowerSeries.coeff_succ_X_mul, coeff_topWalkSeries, coeff_botWalkSeries,
      card_twoLayerWalk_succ_succ, ParityLayer.levelCount_even, ParityLayer.flip_even]
    push_cast; rfl
  · let _ := isEmpty_twoLayerWalk_of_lt (wTop := wTop) (wBot := wBot) (layer := .odd)
      (Nat.zero_lt_succ i)
    simp [layerWalkSeries]
  · simp only [layerWalkSeries, map_add, mul_assoc, PowerSeries.coeff_natCast_mul,
      PowerSeries.coeff_succ_X_mul, coeff_botWalkSeries, coeff_topWalkSeries,
      card_twoLayerWalk_succ_succ, ParityLayer.levelCount_odd, ParityLayer.flip_odd]
    push_cast; rfl

/-- Boundary recurrence `f_0(z) = 1 + wTop * z * f_0(z) + z * g_1(z)`. -/
theorem topWalkSeries_zero_eq (R : Type*) [Semiring R] (wTop wBot : ℕ) :
    topWalkSeries R wTop wBot 0 =
      1 + (wTop : R⟦X⟧) * PowerSeries.X * topWalkSeries R wTop wBot 0 +
        PowerSeries.X * botWalkSeries R wTop wBot 1 :=
  layerWalkSeries_zero_eq R wTop wBot .even

/-- Step recurrence `f_{i+1}(z) = wTop * z * f_{i+1}(z) + z * g_{i+2}(z) + z * g_i(z)`. -/
theorem topWalkSeries_succ_eq (R : Type*) [Semiring R] (wTop wBot i : ℕ) :
    topWalkSeries R wTop wBot (i + 1) =
      (wTop : R⟦X⟧) * PowerSeries.X * topWalkSeries R wTop wBot (i + 1) +
        PowerSeries.X * botWalkSeries R wTop wBot (i + 2) +
        PowerSeries.X * botWalkSeries R wTop wBot i :=
  layerWalkSeries_succ_eq R wTop wBot .even i

/-- Boundary recurrence `g_0(z) = wBot * z * g_0(z) + z * f_1(z)`. -/
theorem botWalkSeries_zero_eq (R : Type*) [Semiring R] (wTop wBot : ℕ) :
    botWalkSeries R wTop wBot 0 =
      (wBot : R⟦X⟧) * PowerSeries.X * botWalkSeries R wTop wBot 0 +
        PowerSeries.X * topWalkSeries R wTop wBot 1 := by
  simpa [layerWalkSeries] using layerWalkSeries_zero_eq R wTop wBot .odd

/-- Step recurrence `g_{i+1}(z) = wBot * z * g_{i+1}(z) + z * f_{i+2}(z) + z * f_i(z)`. -/
theorem botWalkSeries_succ_eq (R : Type*) [Semiring R] (wTop wBot i : ℕ) :
    botWalkSeries R wTop wBot (i + 1) =
      (wBot : R⟦X⟧) * PowerSeries.X * botWalkSeries R wTop wBot (i + 1) +
        PowerSeries.X * topWalkSeries R wTop wBot (i + 2) +
        PowerSeries.X * topWalkSeries R wTop wBot i :=
  layerWalkSeries_succ_eq R wTop wBot .odd i

/-! ### Bivariate generating series and cleared linear system -/

/-- Bivariate generating series `F(z, u) = ∑_{i ≥ 0} f_i(z) u^i` in `(R⟦X⟧)⟦X⟧`. -/
def bivarTopSeries (R : Type*) [Semiring R] (wTop wBot : ℕ) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (topWalkSeries R wTop wBot)

/-- Bivariate generating series `G(z, u) = ∑_{i ≥ 0} g_i(z) u^i` in `(R⟦X⟧)⟦X⟧`. -/
def bivarBotSeries (R : Type*) [Semiring R] (wTop wBot : ℕ) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (botWalkSeries R wTop wBot)

@[simp] theorem coeff_bivarTopSeries (R : Type*) [Semiring R] (wTop wBot i : ℕ) :
    PowerSeries.coeff i (bivarTopSeries R wTop wBot) = topWalkSeries R wTop wBot i :=
  PowerSeries.coeff_mk i _

@[simp] theorem coeff_bivarBotSeries (R : Type*) [Semiring R] (wTop wBot i : ℕ) :
    PowerSeries.coeff i (bivarBotSeries R wTop wBot) = botWalkSeries R wTop wBot i :=
  PowerSeries.coeff_mk i _

/-- First cleared bivariate equation: `(1 - wTop * z) u F(z, u) - z (u^2 + 1) G(z, u) = u`. -/
theorem bivarSystem_top (R : Type*) [CommRing R] (wTop wBot : ℕ) :
    (PowerSeries.C (1 - (wTop : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
        bivarTopSeries R wTop wBot -
      PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1) * bivarBotSeries R wTop wBot =
      PowerSeries.X := by
  set F := bivarTopSeries R wTop wBot; set G := bivarBotSeries R wTop wBot
  have h1 :
      (PowerSeries.C (1 - (wTop : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) * F -
        PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1) * G =
      PowerSeries.C (1 - (wTop : R⟦X⟧) * PowerSeries.X) * (PowerSeries.X * F) -
        PowerSeries.C PowerSeries.X * (G * PowerSeries.X ^ 2 + G) := by ring
  rw [h1, PowerSeries.ext_iff]; intro i
  rcases i with _ | _ | k
  · have h0 : PowerSeries.coeff 0 (G * PowerSeries.X ^ 2) = 0 := by
      rw [pow_two, ← mul_assoc, PowerSeries.coeff_zero_mul_X]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, h0, zero_add,
      PowerSeries.coeff_zero_X_mul, mul_zero, zero_sub, coeff_bivarBotSeries,
      botWalkSeries_zero, mul_zero, neg_zero, PowerSeries.coeff_zero_X]
  · have htop := topWalkSeries_zero_eq R wTop wBot
    have h1x : PowerSeries.coeff 1 (G * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']; simp
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, h1x, zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_bivarTopSeries, coeff_bivarBotSeries,
      PowerSeries.coeff_one_X]
    linear_combination htop
  · have htop := topWalkSeries_succ_eq R wTop wBot k
    have h2x : PowerSeries.coeff (k + 2) (G * PowerSeries.X ^ 2) =
        botWalkSeries R wTop wBot k := by
      rw [PowerSeries.coeff_mul_X_pow']
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right]
      exact coeff_bivarBotSeries R wTop wBot k
    have hk : PowerSeries.coeff (k + 2) (PowerSeries.X : (R⟦X⟧)⟦X⟧) = 0 := by
      simp [PowerSeries.coeff_X]
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, h2x,
      PowerSeries.coeff_succ_X_mul, coeff_bivarTopSeries, coeff_bivarBotSeries, hk]
    linear_combination htop

/-- Second cleared bivariate equation:
`-z (u^2 + 1) F(z, u) + (1 - wBot * z) u G(z, u) = -z f_0(z)`. -/
theorem bivarSystem_bot (R : Type*) [CommRing R] (wTop wBot : ℕ) :
    -(PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1)) * bivarTopSeries R wTop wBot +
      (PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
        bivarBotSeries R wTop wBot =
      -(PowerSeries.C (PowerSeries.X * topWalkSeries R wTop wBot 0)) := by
  set F := bivarTopSeries R wTop wBot; set G := bivarBotSeries R wTop wBot
  have h1 :
      -(PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1)) * F +
        (PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) * G =
      -(PowerSeries.C PowerSeries.X * (F * PowerSeries.X ^ 2 + F)) +
        PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * (PowerSeries.X * G) := by ring
  rw [h1, PowerSeries.ext_iff]; intro i
  rcases i with _ | _ | k
  · have h0 : PowerSeries.coeff 0 (F * PowerSeries.X ^ 2) = 0 := by
      rw [pow_two, ← mul_assoc, PowerSeries.coeff_zero_mul_X]
    rw [map_add, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, h0, zero_add,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, coeff_bivarTopSeries, map_neg,
      PowerSeries.coeff_zero_C]
  · have hbot := botWalkSeries_zero_eq R wTop wBot
    have h1x : PowerSeries.coeff 1 (F * PowerSeries.X ^ 2) = 0 := by
      rw [PowerSeries.coeff_mul_X_pow']; simp
    rw [map_add, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, h1x, zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_bivarTopSeries, coeff_bivarBotSeries, map_neg,
      PowerSeries.coeff_succ_C, neg_zero]
    linear_combination hbot
  · have hbot := botWalkSeries_succ_eq R wTop wBot k
    have h2x : PowerSeries.coeff (k + 2) (F * PowerSeries.X ^ 2) =
        topWalkSeries R wTop wBot k := by
      rw [PowerSeries.coeff_mul_X_pow']
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right]
      exact coeff_bivarTopSeries R wTop wBot k
    rw [map_add, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, h2x,
      PowerSeries.coeff_succ_X_mul, coeff_bivarTopSeries, coeff_bivarBotSeries, map_neg,
      PowerSeries.coeff_succ_C, neg_zero]
    linear_combination hbot

/-- Cleared kernel denominator
`z^2 + z^2 u^4 - ((1 - wTop * z)(1 - wBot * z) - 2 z^2) u^2` in `(R⟦X⟧)⟦X⟧`. -/
@[expose] def bivarDenom (R : Type*) [CommRing R] (wTop wBot : ℕ) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.C (PowerSeries.X ^ 2) + PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X ^ 4 -
    PowerSeries.C ((1 - (wTop : R⟦X⟧) * PowerSeries.X) * (1 - (wBot : R⟦X⟧) * PowerSeries.X) -
      2 * PowerSeries.X ^ 2) * PowerSeries.X ^ 2

private lemma bivarDenom_of_mul_eq (R : Type*) [CommRing R] (wTop wBot : ℕ)
    (h : (1 - (wTop : R⟦X⟧) * PowerSeries.X) * (1 - (wBot : R⟦X⟧) * PowerSeries.X) -
      2 * PowerSeries.X ^ 2 = 1 - 3 * PowerSeries.X) :
    bivarDenom R wTop wBot =
      PowerSeries.C (PowerSeries.X ^ 2) + PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * PowerSeries.X) * PowerSeries.X ^ 2 := by
  rw [bivarDenom, h, map_sub, map_one]; ring

/-- Specialization of `bivarDenom` to `(wTop, wBot) = (1, 2)`. -/
theorem bivarDenom_one_two (R : Type*) [CommRing R] :
    bivarDenom R 1 2 =
      PowerSeries.C (PowerSeries.X ^ 2) + PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * PowerSeries.X) * PowerSeries.X ^ 2 :=
  bivarDenom_of_mul_eq R 1 2 (by push_cast; ring)

/-- Specialization of `bivarDenom` to `(wTop, wBot) = (2, 1)`. -/
theorem bivarDenom_two_one (R : Type*) [CommRing R] :
    bivarDenom R 2 1 =
      PowerSeries.C (PowerSeries.X ^ 2) + PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * PowerSeries.X) * PowerSeries.X ^ 2 :=
  bivarDenom_of_mul_eq R 2 1 (by push_cast; ring)

private lemma bivarDenom_eq_det (R : Type*) [CommRing R] (wTop wBot : ℕ) :
    bivarDenom R wTop wBot =
      (PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1)) ^ 2 -
        (PowerSeries.C (1 - (wTop : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
          (PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) := by
  rw [bivarDenom]; simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]; ring

/-- Cleared bivariate rational identity for `bivarTopSeries`. -/
theorem bivarDenom_mul_bivarTopSeries (R : Type*) [CommRing R] (wTop wBot : ℕ) :
    bivarDenom R wTop wBot * bivarTopSeries R wTop wBot =
      PowerSeries.C (PowerSeries.X ^ 2 * topWalkSeries R wTop wBot 0) * (PowerSeries.X ^ 2 + 1) -
        PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * PowerSeries.X ^ 2 := by
  have hcomb : bivarDenom R wTop wBot * bivarTopSeries R wTop wBot =
      -(PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1)) *
        (-(PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1)) * bivarTopSeries R wTop wBot +
          (PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
            bivarBotSeries R wTop wBot) -
      (PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
        ((PowerSeries.C (1 - (wTop : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
            bivarTopSeries R wTop wBot -
          PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1) * bivarBotSeries R wTop wBot) := by
    rw [bivarDenom_eq_det]; ring
  rw [hcomb, bivarSystem_top, bivarSystem_bot]; simp only [map_mul, map_pow]; ring

/-- Cleared bivariate rational identity for `bivarBotSeries`. -/
theorem bivarDenom_mul_bivarBotSeries (R : Type*) [CommRing R] (wTop wBot : ℕ) :
    bivarDenom R wTop wBot * bivarBotSeries R wTop wBot =
      -(PowerSeries.C PowerSeries.X * PowerSeries.X *
        (PowerSeries.C (1 - (1 - (wTop : R⟦X⟧) * PowerSeries.X) *
          topWalkSeries R wTop wBot 0) + PowerSeries.X ^ 2)) := by
  have hcomb : bivarDenom R wTop wBot * bivarBotSeries R wTop wBot =
      -(PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1)) *
        ((PowerSeries.C (1 - (wTop : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
            bivarTopSeries R wTop wBot -
          PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1) * bivarBotSeries R wTop wBot) -
      (PowerSeries.C (1 - (wTop : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
        (-(PowerSeries.C PowerSeries.X * (PowerSeries.X ^ 2 + 1)) * bivarTopSeries R wTop wBot +
          (PowerSeries.C (1 - (wBot : R⟦X⟧) * PowerSeries.X) * PowerSeries.X) *
            bivarBotSeries R wTop wBot) := by
    rw [bivarDenom_eq_det]; ring
  rw [hcomb, bivarSystem_top, bivarSystem_bot]; simp only [map_sub, map_mul, map_one]; ring

/-! ### Open-path generating series and functional equation -/

/-- Univariate generating series of all open walks in the two-layer automaton from `(0, even)`. -/
def openWalkSeries (R : Type*) [Semiring R] (wTop wBot : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ i ∈ Finset.range (n + 1),
      (PowerSeries.coeff n (topWalkSeries R wTop wBot i) +
        PowerSeries.coeff n (botWalkSeries R wTop wBot i))

private lemma coeff_openWalkSeries_eq_card (R : Type*) [Semiring R] (wTop wBot n : ℕ) :
    PowerSeries.coeff n (openWalkSeries R wTop wBot) =
      (Fintype.card
        (Σ l, ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 l) : R) := by
  rw [openWalkSeries, PowerSeries.coeff_mk]
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (PowerSeries.coeff n (topWalkSeries R wTop wBot i) +
        PowerSeries.coeff n (botWalkSeries R wTop wBot i)) =
      ((∑ i ∈ Finset.range (n + 1),
        Fintype.card
          (ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 i) : ℕ) : R) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_topWalkSeries, coeff_botWalkSeries, ← Nat.cast_add]; congr 1
    have h1 : Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i, .even)) +
        Fintype.card (TwoLayerWalk wTop wBot n (0, .even) (i, .odd)) =
        Fintype.card (Σ layer : ParityLayer, TwoLayerWalk wTop wBot n (0, .even) (i, layer)) := by
      rw [Fintype.card_sigma]
      have huniv : (Finset.univ : Finset ParityLayer) = {ParityLayer.even, ParityLayer.odd} := by
        ext x; cases x <;> simp
      rw [huniv, Finset.sum_pair (by decide)]
    rw [h1, Fintype.card_congr (twoLayerWalkEquivParityMotzkinPath wTop wBot n i)]
  rw [hsum]; congr 1
  let e : (Σ l, ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 l) ≃
      (Σ l : Fin (n + 1), ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 l.1) :=
    { toFun := fun ⟨l, ω⟩ ↦
        ⟨⟨l, Nat.lt_succ_of_le (by simpa using ParityMotzkinPath.le_add_of_path ω)⟩, ω⟩
      invFun := fun ⟨⟨l, _⟩, ω⟩ ↦ ⟨l, ω⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun l ↦
      Fintype.card (ParityMotzkinPath (fun y ↦ if Even y then wTop else wBot) n 0 l)) (n + 1)]

/-- `coeff n (openWalkSeries R 1 2)` counts open `OddVariantMotzkinPath`s of length `n`. -/
theorem coeff_openWalkSeries_eq_card_oddVariant (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (openWalkSeries R 1 2) =
      (Fintype.card (Σ l, OddVariantMotzkinPath n 0 l) : R) := by
  have hw : (fun y ↦ if Even y then 1 else 2) = oddVariantWeight := rfl
  simpa [hw] using coeff_openWalkSeries_eq_card R 1 2 n

/-- `coeff n (openWalkSeries R 2 1)` counts open `EvenVariantMotzkinPath`s of length `n`. -/
theorem coeff_openWalkSeries_eq_card_evenVariant (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (openWalkSeries R 2 1) =
      (Fintype.card (Σ l, EvenVariantMotzkinPath n 0 l) : R) := by
  have hw : (fun y ↦ if Even y then 2 else 1) = evenVariantWeight := rfl
  simpa [hw] using coeff_openWalkSeries_eq_card R 2 1 n

private def partialSum (R : Type*) [Semiring R] (wTop wBot : ℕ) (layer : ParityLayer) (N : ℕ) :
    R⟦X⟧ :=
  ∑ i ∈ Finset.range (N + 1), layerWalkSeries R wTop wBot layer i

private lemma partialSum_eq (R : Type*) [CommRing R] (wTop wBot : ℕ) (layer : ParityLayer) (N : ℕ) :
    (1 - (layer.levelCount wTop wBot : R⟦X⟧) * PowerSeries.X) *
        partialSum R wTop wBot layer N =
      (match layer with
        | .even => (1 : R⟦X⟧) | .odd => -(PowerSeries.X * topWalkSeries R wTop wBot 0)) +
        2 * PowerSeries.X * partialSum R wTop wBot layer.flip N +
        PowerSeries.X * (layerWalkSeries R wTop wBot layer.flip (N + 1) -
          layerWalkSeries R wTop wBot layer.flip N) := by
  induction N with
  | zero =>
    have h0 := layerWalkSeries_zero_eq R wTop wBot layer
    cases layer
    · have hb0 : layerWalkSeries R wTop wBot ParityLayer.even.flip 0 = 0 :=
        botWalkSeries_zero R wTop wBot
      simp only [partialSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hb0, sub_zero]
      linear_combination h0
    · simp only [partialSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        ParityLayer.flip_odd, layerWalkSeries] at h0 ⊢
      linear_combination h0
  | succ N ih =>
    have hsucc := layerWalkSeries_succ_eq R wTop wBot layer N
    simp only [partialSum, Finset.sum_range_succ, mul_add] at ih ⊢; linear_combination ih + hsucc

private lemma coeff_mul_X_mul_tail_zero {R : Type*} [CommRing R] (P S : R⟦X⟧) (n : ℕ)
    (hS : ∀ k < n, PowerSeries.coeff k S = 0) :
    PowerSeries.coeff n (PowerSeries.X * P * S) = 0 := by
  rcases n with _ | m
  · rw [mul_assoc, PowerSeries.coeff_zero_X_mul]
  · rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, Finset.sum_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [hS b (Nat.lt_succ_of_le (Nat.le.intro (add_comm b a ▸ Finset.mem_antidiagonal.mp hab))),
      mul_zero]

/-- Linear functional equation for `openWalkSeries`. -/
theorem openWalkSeries_functional_eq (R : Type*) [CommRing R] (wTop wBot : ℕ) :
    (1 - ((wTop + wBot : ℕ) : R⟦X⟧) * PowerSeries.X +
        (((wTop * wBot : ℕ) : R⟦X⟧) - 4) * PowerSeries.X ^ 2) *
      openWalkSeries R wTop wBot =
      1 + (2 - (wBot : R⟦X⟧)) * PowerSeries.X -
        PowerSeries.X * (1 + (2 - (wTop : R⟦X⟧)) * PowerSeries.X) *
          topWalkSeries R wTop wBot 0 := by
  set Δ : R⟦X⟧ :=
    1 - ((wTop + wBot : ℕ) : R⟦X⟧) * PowerSeries.X +
      (((wTop * wBot : ℕ) : R⟦X⟧) - 4) * PowerSeries.X ^ 2
  set rhs : R⟦X⟧ :=
    1 + (2 - (wBot : R⟦X⟧)) * PowerSeries.X -
      PowerSeries.X * (1 + (2 - (wTop : R⟦X⟧)) * PowerSeries.X) *
        topWalkSeries R wTop wBot 0
  ext n
  have htop := partialSum_eq R wTop wBot .even n; have hbot := partialSum_eq R wTop wBot .odd n
  simp only [ParityLayer.levelCount_even, ParityLayer.levelCount_odd, ParityLayer.flip_even,
    ParityLayer.flip_odd, layerWalkSeries] at htop hbot
  have hΔ : Δ =
      (1 - (wTop : R⟦X⟧) * PowerSeries.X) * (1 - (wBot : R⟦X⟧) * PowerSeries.X) -
        4 * PowerSeries.X ^ 2 := by
    simp only [Δ, Nat.cast_add, Nat.cast_mul]; ring
  have hpart :
      Δ * (partialSum R wTop wBot .even n + partialSum R wTop wBot .odd n) =
        rhs +
          PowerSeries.X * (1 + (2 - (wBot : R⟦X⟧)) * PowerSeries.X) *
            (botWalkSeries R wTop wBot (n + 1) - botWalkSeries R wTop wBot n) +
          PowerSeries.X * (1 + (2 - (wTop : R⟦X⟧)) * PowerSeries.X) *
            (topWalkSeries R wTop wBot (n + 1) - topWalkSeries R wTop wBot n) := by
    rw [hΔ]
    linear_combination
      (1 + (2 - (wBot : R⟦X⟧)) * PowerSeries.X) * htop +
      (1 + (2 - (wTop : R⟦X⟧)) * PowerSeries.X) * hbot
  have htail1 :
      PowerSeries.coeff n
        (PowerSeries.X * (1 + (2 - (wBot : R⟦X⟧)) * PowerSeries.X) *
          (botWalkSeries R wTop wBot (n + 1) - botWalkSeries R wTop wBot n)) = 0 := by
    refine coeff_mul_X_mul_tail_zero _ _ n fun k hk ↦ ?_
    rw [map_sub, coeff_botWalkSeries_eq_zero_of_lt R wTop wBot (by omega),
      coeff_botWalkSeries_eq_zero_of_lt R wTop wBot hk, sub_zero]
  have htail2 :
      PowerSeries.coeff n
        (PowerSeries.X * (1 + (2 - (wTop : R⟦X⟧)) * PowerSeries.X) *
          (topWalkSeries R wTop wBot (n + 1) - topWalkSeries R wTop wBot n)) = 0 := by
    refine coeff_mul_X_mul_tail_zero _ _ n fun k hk ↦ ?_
    rw [map_sub, coeff_topWalkSeries_eq_zero_of_lt R wTop wBot (by omega),
      coeff_topWalkSeries_eq_zero_of_lt R wTop wBot hk, sub_zero]
  have hopen :
      PowerSeries.coeff n (Δ * openWalkSeries R wTop wBot) =
        PowerSeries.coeff n
          (Δ * (partialSum R wTop wBot .even n + partialSum R wTop wBot .odd n)) := by
    simp only [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_; congr 1
    have hbn : b ≤ n := Nat.le.intro (add_comm b a ▸ Finset.mem_antidiagonal.mp hab)
    rw [openWalkSeries, PowerSeries.coeff_mk]
    simp only [partialSum, layerWalkSeries, map_add, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hbn)) fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [coeff_topWalkSeries_eq_zero_of_lt R wTop wBot hi,
      coeff_botWalkSeries_eq_zero_of_lt R wTop wBot hi, add_zero]
  rw [hopen, hpart]; simp [htail1, htail2]

/-! ### Elementary evaluation ring homomorphism for bivariate series -/

private lemma coeff_mul_pow_eq_zero_of_lt {R : Type*} [CommRing R] {s : R⟦X⟧}
    (hs : PowerSeries.constantCoeff s = 0) (a : R⟦X⟧) {n d : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (a * s ^ d) = 0 :=
  PowerSeries.coeff_mul_of_lt_order
    (lt_of_lt_of_le (Nat.cast_lt.mpr hnd) (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hs))

private lemma sum_range_coeff_mul_pow_eq {R : Type*} [CommRing R] {s : R⟦X⟧}
    (hs : PowerSeries.constantCoeff s = 0) (f : (R⟦X⟧)⟦X⟧) {n N : ℕ} (hnN : n ≤ N) :
    (∑ d ∈ Finset.range (N + 1), PowerSeries.coeff n (PowerSeries.coeff d f * s ^ d)) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d f * s ^ d) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnN)) fun d _ hd ↦ ?_
  rw [Finset.mem_range, not_lt] at hd
  exact coeff_mul_pow_eq_zero_of_lt hs _ hd

private lemma sum_range_antidiagonal_eq_sum_range {M : Type*} [AddCommMonoid M]
    (n : ℕ) (F : ℕ → ℕ → M) (hzero : ∀ a b, n < a + b → F a b = 0) :
    (∑ d ∈ Finset.range (n + 1), ∑ ab ∈ Finset.antidiagonal d, F ab.1 ab.2) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), F a b := by
  have h1 : ∀ d ∈ Finset.range (n + 1),
      (∑ ab ∈ Finset.antidiagonal d, F ab.1 ab.2) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          if a + b = d then F a b else 0 := by
    intro d hd
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
    have hinner : ∀ a ∈ Finset.range (n + 1),
        (∑ b ∈ Finset.range (n + 1), if a + b = d then F a b else 0) =
          if a ≤ d then F a (d - a) else 0 := by
      intro a _; split_ifs with had
      · rw [Finset.sum_eq_single (d - a)]
        · simp [Nat.add_sub_of_le had]
        · intro b _ hne; exact ite_eq_right (fun hab ↦ hne (Nat.eq_sub_of_add_eq' hab))
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      · refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right (fun hab ↦ had (by omega))
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (· ≤ d) = Finset.range (d + 1) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a + b ≤ n
  · rw [Finset.sum_eq_single (a + b)]
    · simp
    · intro d _ hne; exact ite_eq_right (fun h ↦ hne h.symm)
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hab)))
  · rw [not_le] at hab; rw [hzero a b hab]
    refine Finset.sum_eq_zero fun d hd ↦ ite_eq_right fun h ↦ ?_
    have hdlt := Finset.mem_range.mp hd; omega

/-- Elementary evaluation ring homomorphism `(R⟦X⟧)⟦X⟧ →+* R⟦X⟧` substituting `s` (with
`constantCoeff s = 0`) for the outer indeterminate `X`. -/
def evalSeries {R : Type*} [CommRing R] (s : R⟦X⟧) (hs : PowerSeries.constantCoeff s = 0) :
    (R⟦X⟧)⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦
    ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d f * s ^ d)
  map_zero' := by ext n; simp
  map_one' := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · refine Finset.sum_eq_zero fun d _ ↦ ?_; rcases d with _ | d' <;> simp [hn]
  map_add' f g := by ext n; simp [add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    ext n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]; simp only [PowerSeries.coeff_mk]
    let T : ℕ × ℕ → ℕ → ℕ → R := fun pq a b ↦
      PowerSeries.coeff pq.1 (PowerSeries.coeff a f * s ^ a) *
        PowerSeries.coeff pq.2 (PowerSeries.coeff b g * s ^ b)
    have hRHS :
        (∑ pq ∈ Finset.antidiagonal n,
          (∑ a ∈ Finset.range (pq.1 + 1), PowerSeries.coeff pq.1 (PowerSeries.coeff a f * s ^ a)) *
          (∑ b ∈ Finset.range (pq.2 + 1), PowerSeries.coeff pq.2 (PowerSeries.coeff b g * s ^ b))) =
        ∑ pq ∈ Finset.antidiagonal n, ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          T pq a b := by
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hp1 : pq.1 ≤ n := Nat.le.intro (Finset.mem_antidiagonal.mp hpq)
      have hp2 : pq.2 ≤ n := Nat.le.intro (add_comm pq.2 pq.1 ▸ Finset.mem_antidiagonal.mp hpq)
      rw [← sum_range_coeff_mul_pow_eq hs f hp1, ← sum_range_coeff_mul_pow_eq hs g hp2,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    have hLHS :
        (∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d (f * g) * s ^ d)) =
        ∑ pq ∈ Finset.antidiagonal n, ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          T pq a b := by
      have h1 :
          (∑ d ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff d (f * g) * s ^ d)) =
          ∑ d ∈ Finset.range (n + 1), ∑ pq ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal d,
            T pq ab.1 ab.2 := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [PowerSeries.coeff_mul d f g, Finset.sum_mul, map_sum]
        have hstep : ∀ ab ∈ Finset.antidiagonal d,
            PowerSeries.coeff n (PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g * s ^ d) =
              ∑ pq ∈ Finset.antidiagonal n, T pq ab.1 ab.2 := by
          intro ab hab
          have hpow : PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g * s ^ d =
              (PowerSeries.coeff ab.1 f * s ^ ab.1) * (PowerSeries.coeff ab.2 g * s ^ ab.2) := by
            rw [← Finset.mem_antidiagonal.mp hab, pow_add]; ring
          rw [hpow, PowerSeries.coeff_mul]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hpqn : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
      refine sum_range_antidiagonal_eq_sum_range n (T pq) fun a b hab ↦ ?_
      by_cases ha : pq.1 < a
      · simp [T, coeff_mul_pow_eq_zero_of_lt hs _ ha]
      · simp [T, coeff_mul_pow_eq_zero_of_lt hs _ (by omega : pq.2 < b)]
    exact hLHS.trans hRHS.symm

@[simp] theorem evalSeries_C {R : Type*} [CommRing R] (s : R⟦X⟧)
    (hs : PowerSeries.constantCoeff s = 0) (a : R⟦X⟧) :
    evalSeries s hs (PowerSeries.C a) = a := by
  ext n; simp only [evalSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_C_of_ne_zero]

@[simp] theorem evalSeries_X {R : Type*} [CommRing R] (s : R⟦X⟧)
    (hs : PowerSeries.constantCoeff s = 0) :
    evalSeries s hs PowerSeries.X = s := by
  ext n; simp only [evalSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rcases n with _ | m
  · simp [hs]
  · rw [Finset.sum_eq_single 1] <;> simp +contextual [PowerSeries.coeff_X]

end

end Papers.arxiv_2605_10113
