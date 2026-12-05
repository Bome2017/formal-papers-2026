module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanay Bhattacharjee, Ameya Panse, Jayalal
   Sarma, "A Hierarchy of Tinhofer Graphs: Separations and Membership Testing",
   arXiv:2605.19702, https://arxiv.org/abs/2605.19702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19702.Characterization
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Two-Gadget CFI Family, Flip-Parity Invariant, and Hierarchy Upper Bounds

Constructs the two-gadget vertex-colored Cai–Fürer–Immerman family `twoCFIGraph a b` (specializing
both to the exact Section 4 graph `sec4Graph k := twoCFIGraph 1 k` and to the symmetric repair
`symSec4Graph k := twoCFIGraph k k`), proves `Lemma 4.1` (`lemma_k_flip_parity`), and establishes
the hierarchy upper bounds of Section 4 of Bhattacharjee, Panse, and Sarma (`arXiv:2605.19702`)
under standard Lean axioms:

1. **`twoCFIGraph a b` (`sec4Graph k` and `symSec4Graph k`)**: combines $X_{a+2}$ (with $2$ shared
   input pairs and $a$ private output pairs) and $X_{b+2}$ (with the same $2$ shared input pairs
   and $b$ private output pairs).
2. **`Lemma 4.1` (`lemma:k-flip-parity`, `k-tinhofer.tex:452-455`)**: in `sec4Graph k`, every
   color-preserving automorphism flips $P_0$ if and only if it flips an odd number of the pairs
   $P_3, \dots, P_{k+2}$.
3. **Upper bounds and `Lemma 4.2` counterexample for $k \ge 2$**: `twoCFIGraph a b` fails to be
   $(a + 1)$-Tinhofer whenever $b \ge 1$ (`not_isKTinhofer_succ_twoCFIGraph`). In particular,
   `sec4Graph k` is not $2$-Tinhofer for $k \ge 1$ (and hence fails to be $k$-Tinhofer for every
   $k \ge 2$: `not_isKTinhofer_sec4Graph_of_two_le`), while `symSec4Graph k` is not
   $(k + 1)$-Tinhofer (`not_isKTinhofer_succ_symSec4Graph`).
-/

public section

namespace Papers.arxiv_2605_19702

open PaperLib
open scoped CharTwo

/-! ### 1. Two-Gadget CFI Family `twoCFIGraph a b` (`sec4Graph k` and `symSec4Graph k`) -/

/-- Index type for external vertex pairs of `twoCFIGraph a b`:
* `Sum.inl s` (`s : Fin 2`): shared input pairs $P_1, P_2$;
* `Sum.inr (Sum.inl i)` (`i : Fin a`): private output pairs of the left gadget $X_{a+2}$;
* `Sum.inr (Sum.inr j)` (`j : Fin b`): private output pairs of the right gadget $X_{b+2}$. -/
abbrev TwoCFIPairIdx (a b : ℕ) : Type := Fin 2 ⊕ Fin a ⊕ Fin b

/-- Even-parity bit-vectors over a finite index type `ι`. -/
abbrev EvenBitVec (ι : Type) [Fintype ι] : Type :=
  {x : ι → ZMod 2 // ∑ i, x i = 0}

/-- Embed the pair indices of the left gadget $X_{a+2}$ into `TwoCFIPairIdx a b`. -/
@[expose]
def leftPairIdx {a b : ℕ} : Fin 2 ⊕ Fin a → TwoCFIPairIdx a b
  | .inl s => .inl s
  | .inr i => .inr (.inl i)

/-- `leftPairIdx` on shared input pair `Sum.inl s`. -/
@[simp]
theorem leftPairIdx_inl {a b : ℕ} (s : Fin 2) :
    leftPairIdx (a := a) (b := b) (.inl s) = .inl s := rfl

/-- `leftPairIdx` on private left pair `Sum.inr i`. -/
@[simp]
theorem leftPairIdx_inr {a b : ℕ} (i : Fin a) :
    leftPairIdx (a := a) (b := b) (.inr i) = .inr (.inl i) := rfl

/-- Embed the pair indices of the right gadget $X_{b+2}$ into `TwoCFIPairIdx a b`. -/
@[expose]
def rightPairIdx {a b : ℕ} : Fin 2 ⊕ Fin b → TwoCFIPairIdx a b
  | .inl s => .inl s
  | .inr j => .inr (.inr j)

/-- `rightPairIdx` on shared input pair `Sum.inl s`. -/
@[simp]
theorem rightPairIdx_inl {a b : ℕ} (s : Fin 2) :
    rightPairIdx (a := a) (b := b) (.inl s) = .inl s := rfl

/-- `rightPairIdx` on private right pair `Sum.inr j`. -/
@[simp]
theorem rightPairIdx_inr {a b : ℕ} (j : Fin b) :
    rightPairIdx (a := a) (b := b) (.inr j) = .inr (.inr j) := rfl

theorem leftPairIdx_injective {a b : ℕ} : Function.Injective (@leftPairIdx a b) := by
  rintro (s₁ | i₁) (s₂ | i₂) h <;> simp [leftPairIdx] at h <;> simp [h]

theorem rightPairIdx_injective {a b : ℕ} : Function.Injective (@rightPairIdx a b) := by
  rintro (s₁ | j₁) (s₂ | j₂) h <;> simp [rightPairIdx] at h <;> simp [h]

/-- Vertices of the two-gadget vertex-colored CFI graph `twoCFIGraph a b`. -/
inductive TwoCFIVertex (a b : ℕ) : Type
  /-- External pair vertex: `bit = 0` is $a_p$ and `bit = 1` is $b_p$ in pair $P_p$. -/
  | pair (p : TwoCFIPairIdx a b) (bit : ZMod 2)
  /-- Intermediate vertex of the left CFI gadget $X_{a+2}$ ($F$). -/
  | leftMid (x : EvenBitVec (Fin 2 ⊕ Fin a))
  /-- Intermediate vertex of the right CFI gadget $X_{b+2}$ ($F'$). -/
  | rightMid (y : EvenBitVec (Fin 2 ⊕ Fin b))
  deriving DecidableEq

instance instFintypeTwoCFIVertex (a b : ℕ) : Fintype (TwoCFIVertex a b) :=
  Fintype.ofEquiv
    ((TwoCFIPairIdx a b × ZMod 2) ⊕
      EvenBitVec (Fin 2 ⊕ Fin a) ⊕ EvenBitVec (Fin 2 ⊕ Fin b))
    { toFun
        | .inl ⟨p, bit⟩ => .pair p bit
        | .inr (.inl x) => .leftMid x
        | .inr (.inr y) => .rightMid y
      invFun
        | .pair p bit => .inl ⟨p, bit⟩
        | .leftMid x => .inr (.inl x)
        | .rightMid y => .inr (.inr y)
      left_inv z := by rcases z with ⟨_, _⟩ | _ | _ <;> rfl
      right_inv v := by cases v <;> rfl }

/-- Color alphabet of `twoCFIGraph a b`: distinct color `Sum.inl p` for each external pair $P_p$,
`Sum.inr false` for $F$, and `Sum.inr true` for $F'$. -/
abbrev TwoCFIColor (a b : ℕ) : Type := TwoCFIPairIdx a b ⊕ Bool

/-- Initial vertex coloring of `twoCFIGraph a b` (`k-tinhofer.tex:211, 390`). -/
@[expose]
def twoCFIColor {a b : ℕ} : TwoCFIVertex a b → TwoCFIColor a b
  | .pair p _ => .inl p
  | .leftMid _ => .inr false
  | .rightMid _ => .inr true

/-- Color of an external pair vertex in `twoCFIColor`. -/
@[simp]
theorem twoCFIColor_pair {a b : ℕ} (p : TwoCFIPairIdx a b) (bit : ZMod 2) :
    twoCFIColor (a := a) (b := b) (.pair p bit) = .inl p := rfl

/-- Color of a left intermediate vertex in `twoCFIColor`. -/
@[simp]
theorem twoCFIColor_leftMid {a b : ℕ} (x : EvenBitVec (Fin 2 ⊕ Fin a)) :
    twoCFIColor (a := a) (b := b) (.leftMid x) = .inr false := rfl

/-- Color of a right intermediate vertex in `twoCFIColor`. -/
@[simp]
theorem twoCFIColor_rightMid {a b : ℕ} (y : EvenBitVec (Fin 2 ⊕ Fin b)) :
    twoCFIColor (a := a) (b := b) (.rightMid y) = .inr true := rfl

/-- Adjacency relation of the two-gadget CFI construction `twoCFIGraph a b`. -/
@[expose]
def twoCFIAdj {a b : ℕ} : TwoCFIVertex a b → TwoCFIVertex a b → Prop
  | .leftMid x, .pair p bit => ∃ idx : Fin 2 ⊕ Fin a, leftPairIdx idx = p ∧ x.1 idx = bit
  | .pair p bit, .leftMid x => ∃ idx : Fin 2 ⊕ Fin a, leftPairIdx idx = p ∧ x.1 idx = bit
  | .rightMid y, .pair p bit => ∃ idx : Fin 2 ⊕ Fin b, rightPairIdx idx = p ∧ y.1 idx = bit
  | .pair p bit, .rightMid y => ∃ idx : Fin 2 ⊕ Fin b, rightPairIdx idx = p ∧ y.1 idx = bit
  | _, _ => False

lemma twoCFIAdj_symm {a b : ℕ} {u v : TwoCFIVertex a b} (h : twoCFIAdj u v) :
    twoCFIAdj v u := by
  cases u <;> cases v <;> exact h

lemma twoCFIAdj_irrefl {a b : ℕ} (u : TwoCFIVertex a b) : ¬ twoCFIAdj u u := by
  cases u <;> simp [twoCFIAdj]

/-- Underlying simple graph of `twoCFIGraph a b`. -/
@[expose]
def twoCFISimpleGraph (a b : ℕ) : SimpleGraph (TwoCFIVertex a b) where
  Adj := twoCFIAdj
  symm := ⟨fun _ _ => twoCFIAdj_symm⟩
  loopless := ⟨twoCFIAdj_irrefl⟩

instance instDecidableRelTwoCFISimpleGraph (a b : ℕ) :
    DecidableRel (twoCFISimpleGraph a b).Adj
  | .leftMid x, .pair p bit =>
    decidable_of_iff' (∃ idx : Fin 2 ⊕ Fin a, leftPairIdx idx = p ∧ x.1 idx = bit) Iff.rfl
  | .pair p bit, .leftMid x =>
    decidable_of_iff' (∃ idx : Fin 2 ⊕ Fin a, leftPairIdx idx = p ∧ x.1 idx = bit) Iff.rfl
  | .rightMid y, .pair p bit =>
    decidable_of_iff' (∃ idx : Fin 2 ⊕ Fin b, rightPairIdx idx = p ∧ y.1 idx = bit) Iff.rfl
  | .pair p bit, .rightMid y =>
    decidable_of_iff' (∃ idx : Fin 2 ⊕ Fin b, rightPairIdx idx = p ∧ y.1 idx = bit) Iff.rfl
  | .pair _ _, .pair _ _ => isFalse id
  | .leftMid _, .leftMid _ => isFalse id
  | .leftMid _, .rightMid _ => isFalse id
  | .rightMid _, .leftMid _ => isFalse id
  | .rightMid _, .rightMid _ => isFalse id

/-- Vertex-colored two-gadget CFI graph combining $X_{a+2}$ and $X_{b+2}$ over two shared input
pairs. -/
abbrev twoCFIGraph (a b : ℕ) : VertexColoredGraph (TwoCFIVertex a b) (TwoCFIColor a b) where
  graph := twoCFISimpleGraph a b
  color := twoCFIColor

/-- Underlying simple graph of `twoCFIGraph a b`. -/
@[simp]
theorem twoCFIGraph_graph (a b : ℕ) : (twoCFIGraph a b).graph = twoCFISimpleGraph a b := rfl

/-- Coloring function of `twoCFIGraph a b`. -/
@[simp]
theorem twoCFIGraph_color (a b : ℕ) : (twoCFIGraph a b).color = @twoCFIColor a b := rfl

/-- Exact Section 4 graph $H$ (`k-tinhofer.tex:390`), combining $X_3(P_1, P_2, P_0)$ and
$X_{k+2}(P_1, P_2, P_3, \dots, P_{k+2})$. -/
abbrev sec4Graph (k : ℕ) : VertexColoredGraph (TwoCFIVertex 1 k) (TwoCFIColor 1 k) :=
  twoCFIGraph 1 k

/-- Symmetric Section 4 repair $H_{k, k}$ combining two $X_{k+2}$ gadgets sharing $P_1, P_2$ with
$k$ private output pairs each (`symSec4Graph 1 = sec4Graph 1` definitionally). -/
abbrev symSec4Graph (k : ℕ) : VertexColoredGraph (TwoCFIVertex k k) (TwoCFIColor k k) :=
  twoCFIGraph k k

/-- Underlying simple graph of `symSec4Graph k`. -/
@[simp]
theorem symSec4Graph_graph (k : ℕ) : (symSec4Graph k).graph = twoCFISimpleGraph k k := rfl

/-- Coloring function of `symSec4Graph k`. -/
@[simp]
theorem symSec4Graph_color (k : ℕ) : (symSec4Graph k).color = @twoCFIColor k k := rfl

/-! ### 2. Automorphism Group Classification and `Lemma 4.1` (`lemma:k-flip-parity`) -/

section Automorphisms

variable {a b : ℕ}

/-- Flip indicator $\delta_\varphi(p) \in \mathbb{Z}/2\mathbb{Z}$ of an automorphism $\varphi$ on
external pair $P_p$: equals `1` when $\varphi$ swaps $a_p$ and $b_p$, and `0` when $\varphi$ fixes
$P_p$ pointwise. -/
def pairFlipBit (φ : ColoredAut (twoCFIGraph a b)) (p : TwoCFIPairIdx a b) : ZMod 2 :=
  match φ (.pair p 0) with
  | .pair _ bit => bit
  | _ => 0

/-- Predicate that $\varphi$ flips external pair $P_p = \{a_p, b_p\}$ (`k-tinhofer.tex:213`). -/
def FlipsPair (φ : ColoredAut (twoCFIGraph a b)) (p : TwoCFIPairIdx a b) : Prop :=
  φ (.pair p 0) = .pair p 1 ∧ φ (.pair p 1) = .pair p 0

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

theorem zmod2_eq_or_add_one {x y : ZMod 2} (hne : x ≠ y) : y = x + 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · rfl
  · exact (hne rfl).elim

private lemma aut_apply_pair (φ : ColoredAut (twoCFIGraph a b))
    (p : TwoCFIPairIdx a b) (bit : ZMod 2) :
    φ (.pair p bit) = .pair p (bit + pairFlipBit φ p) := by
  have hc0 := φ.color_apply (.pair p 0)
  cases h0 : φ (.pair p 0) with
  | leftMid _ =>
    rw [h0] at hc0
    simp at hc0
  | rightMid _ =>
    rw [h0] at hc0
    simp at hc0
  | pair p₀ b₀ =>
    rw [h0] at hc0
    have hp₀ : p₀ = p := by simpa using hc0
    cases hp₀
    have hflip : pairFlipBit φ p = b₀ := by
      unfold pairFlipBit
      rw [h0]
    rw [hflip]
    rcases zmod2_eq_zero_or_one bit with rfl | rfl
    · rw [zero_add, h0]
    · have hc1 := φ.color_apply (.pair p 1)
      cases h1 : φ (.pair p 1) with
      | leftMid _ =>
        rw [h1] at hc1
        simp at hc1
      | rightMid _ =>
        rw [h1] at hc1
        simp at hc1
      | pair p₁ b₁ =>
        rw [h1] at hc1
        have hp₁ : p₁ = p := by simpa using hc1
        cases hp₁
        have hne : b₀ ≠ b₁ := fun heq => by
          have hinj : (TwoCFIVertex.pair p 0 : TwoCFIVertex a b) = .pair p 1 :=
            φ.toEquiv.injective (h0.trans (heq ▸ h1.symm))
          cases hinj
        rw [zmod2_eq_or_add_one hne, add_comm]

theorem flipsPair_iff_pairFlipBit_eq_one (φ : ColoredAut (twoCFIGraph a b))
    (p : TwoCFIPairIdx a b) :
    FlipsPair φ p ↔ pairFlipBit φ p = 1 := by
  unfold FlipsPair
  rw [aut_apply_pair φ p 0, aut_apply_pair φ p 1]
  simp only [TwoCFIVertex.pair.injEq, true_and, zero_add]
  rcases zmod2_eq_zero_or_one (pairFlipBit φ p) with hd | hd <;> rw [hd] <;> decide

private lemma aut_apply_leftMid (φ : ColoredAut (twoCFIGraph a b))
    (x : EvenBitVec (Fin 2 ⊕ Fin a)) :
    ∃ x' : EvenBitVec (Fin 2 ⊕ Fin a),
      φ (.leftMid x) = .leftMid x' ∧
      ∀ idx : Fin 2 ⊕ Fin a, x'.1 idx = x.1 idx + pairFlipBit φ (leftPairIdx idx) := by
  have hc := φ.color_apply (.leftMid x)
  cases hx : φ (.leftMid x) with
  | pair _ _ =>
    rw [hx] at hc
    simp at hc
  | rightMid _ =>
    rw [hx] at hc
    simp at hc
  | leftMid x' =>
    refine ⟨x', rfl, fun idx => ?_⟩
    have hadj : (twoCFIGraph a b).graph.Adj (.leftMid x) (.pair (leftPairIdx idx) (x.1 idx)) :=
      ⟨idx, rfl, rfl⟩
    have hadj' : (twoCFIGraph a b).graph.Adj (φ (.leftMid x))
        (φ (.pair (leftPairIdx idx) (x.1 idx))) := φ.adj_apply_iff.mpr hadj
    rw [hx, aut_apply_pair] at hadj'
    obtain ⟨idx', hidx', hbit⟩ := hadj'
    cases leftPairIdx_injective hidx'
    exact hbit

private lemma aut_apply_rightMid (φ : ColoredAut (twoCFIGraph a b))
    (y : EvenBitVec (Fin 2 ⊕ Fin b)) :
    ∃ y' : EvenBitVec (Fin 2 ⊕ Fin b),
      φ (.rightMid y) = .rightMid y' ∧
      ∀ idx : Fin 2 ⊕ Fin b, y'.1 idx = y.1 idx + pairFlipBit φ (rightPairIdx idx) := by
  have hc := φ.color_apply (.rightMid y)
  cases hy : φ (.rightMid y) with
  | pair _ _ =>
    rw [hy] at hc
    simp at hc
  | leftMid _ =>
    rw [hy] at hc
    simp at hc
  | rightMid y' =>
    refine ⟨y', rfl, fun idx => ?_⟩
    have hadj : (twoCFIGraph a b).graph.Adj (.rightMid y) (.pair (rightPairIdx idx) (y.1 idx)) :=
      ⟨idx, rfl, rfl⟩
    have hadj' : (twoCFIGraph a b).graph.Adj (φ (.rightMid y))
        (φ (.pair (rightPairIdx idx) (y.1 idx))) := φ.adj_apply_iff.mpr hadj
    rw [hy, aut_apply_pair] at hadj'
    obtain ⟨idx', hidx', hbit⟩ := hadj'
    cases rightPairIdx_injective hidx'
    exact hbit

/-- Every color-preserving automorphism of `twoCFIGraph a b` flips an even number of pairs in the
left gadget $X_{a+2}$. -/
theorem sum_pairFlipBit_left_eq_zero (φ : ColoredAut (twoCFIGraph a b)) :
    (∑ idx : Fin 2 ⊕ Fin a, pairFlipBit φ (leftPairIdx idx)) = 0 := by
  let x₀ : EvenBitVec (Fin 2 ⊕ Fin a) := ⟨0, by simp⟩
  obtain ⟨x', _, hx'⟩ := aut_apply_leftMid φ x₀
  have hsum : (∑ idx : Fin 2 ⊕ Fin a, x'.1 idx) =
      ∑ idx : Fin 2 ⊕ Fin a, pairFlipBit φ (leftPairIdx idx) := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    simpa [x₀] using hx' idx
  exact hsum.symm.trans x'.2

/-- Every color-preserving automorphism of `twoCFIGraph a b` flips an even number of pairs in the
right gadget $X_{b+2}$. -/
theorem sum_pairFlipBit_right_eq_zero (φ : ColoredAut (twoCFIGraph a b)) :
    (∑ idx : Fin 2 ⊕ Fin b, pairFlipBit φ (rightPairIdx idx)) = 0 := by
  let y₀ : EvenBitVec (Fin 2 ⊕ Fin b) := ⟨0, by simp⟩
  obtain ⟨y', _, hy'⟩ := aut_apply_rightMid φ y₀
  have hsum : (∑ idx : Fin 2 ⊕ Fin b, y'.1 idx) =
      ∑ idx : Fin 2 ⊕ Fin b, pairFlipBit φ (rightPairIdx idx) := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    simpa [y₀] using hy' idx
  exact hsum.symm.trans y'.2

private def flipVertex (δ : TwoCFIPairIdx a b → ZMod 2)
    (hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0)
    (hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0) :
    TwoCFIVertex a b → TwoCFIVertex a b
  | .pair p bit => .pair p (bit + δ p)
  | .leftMid x =>
    .leftMid ⟨fun idx => x.1 idx + δ (leftPairIdx idx), by
      rw [Finset.sum_add_distrib, x.2, hL, add_zero]⟩
  | .rightMid y =>
    .rightMid ⟨fun idx => y.1 idx + δ (rightPairIdx idx), by
      rw [Finset.sum_add_distrib, y.2, hR, add_zero]⟩

private lemma flipVertex_involutive (δ : TwoCFIPairIdx a b → ZMod 2)
    (hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0)
    (hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0)
    (v : TwoCFIVertex a b) :
    flipVertex δ hL hR (flipVertex δ hL hR v) = v := by
  cases v with
  | pair p bit => simp [flipVertex, CharTwo.add_cancel_right]
  | leftMid x =>
    simp only [flipVertex, TwoCFIVertex.leftMid.injEq]
    ext idx
    exact CharTwo.add_cancel_right (x.1 idx) (δ (leftPairIdx idx))
  | rightMid y =>
    simp only [flipVertex, TwoCFIVertex.rightMid.injEq]
    ext idx
    exact CharTwo.add_cancel_right (y.1 idx) (δ (rightPairIdx idx))

/-- Construct a color-preserving automorphism of `twoCFIGraph a b` from any pair-flip vector `δ`
whose sums on both gadgets vanish in `ZMod 2`. -/
def autOfFlip (δ : TwoCFIPairIdx a b → ZMod 2)
    (hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0)
    (hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0) :
    ColoredAut (twoCFIGraph a b) where
  toIso :=
    { toFun := flipVertex δ hL hR
      invFun := flipVertex δ hL hR
      left_inv := flipVertex_involutive δ hL hR
      right_inv := flipVertex_involutive δ hL hR
      map_rel_iff' := by
        have hadj_imp : ∀ u v, (twoCFIGraph a b).graph.Adj u v →
            (twoCFIGraph a b).graph.Adj (flipVertex δ hL hR u) (flipVertex δ hL hR v) := by
          intro u v huv
          cases u <;> cases v <;> try exact False.elim huv
          · obtain ⟨idx, rfl, rfl⟩ := huv
            exact ⟨idx, rfl, rfl⟩
          · obtain ⟨idx, rfl, rfl⟩ := huv
            exact ⟨idx, rfl, rfl⟩
          · obtain ⟨idx, rfl, rfl⟩ := huv
            exact ⟨idx, rfl, rfl⟩
          · obtain ⟨idx, rfl, rfl⟩ := huv
            exact ⟨idx, rfl, rfl⟩
        intro u v
        refine ⟨fun h => ?_, hadj_imp u v⟩
        have h' := hadj_imp (flipVertex δ hL hR u) (flipVertex δ hL hR v) h
        rwa [flipVertex_involutive, flipVertex_involutive] at h' }
  map_color v := by cases v <;> rfl

@[simp]
theorem autOfFlip_pair (δ : TwoCFIPairIdx a b → ZMod 2)
    (hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0)
    (hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0)
    (p : TwoCFIPairIdx a b) (bit : ZMod 2) :
    autOfFlip δ hL hR (.pair p bit) = .pair p (bit + δ p) := by rfl

@[simp]
theorem autOfFlip_leftMid (δ : TwoCFIPairIdx a b → ZMod 2)
    (hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0)
    (hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0)
    (x : EvenBitVec (Fin 2 ⊕ Fin a)) :
    autOfFlip δ hL hR (.leftMid x) =
      .leftMid ⟨fun idx => x.1 idx + δ (leftPairIdx idx), by
        rw [Finset.sum_add_distrib, x.2, hL, add_zero]⟩ := by rfl

@[simp]
theorem autOfFlip_rightMid (δ : TwoCFIPairIdx a b → ZMod 2)
    (hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0)
    (hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0)
    (y : EvenBitVec (Fin 2 ⊕ Fin b)) :
    autOfFlip δ hL hR (.rightMid y) =
      .rightMid ⟨fun idx => y.1 idx + δ (rightPairIdx idx), by
        rw [Finset.sum_add_distrib, y.2, hR, add_zero]⟩ := by rfl

/-- **`Lemma 4.1` (`lemma:k-flip-parity`, `k-tinhofer.tex:452-455`)**:
In the Section 4 graph $H$ (`sec4Graph k`), every color-preserving automorphism $\varphi$ flips
$P_0$ (`Sum.inr (Sum.inl 0)`) if and only if $\varphi$ flips an odd number of the output pairs
$P_3, \dots, P_{k+2}$ (`Sum.inr (Sum.inr j)` for `j : Fin k`). -/
theorem lemma_k_flip_parity (k : ℕ) (φ : ColoredAut (sec4Graph k)) :
    FlipsPair φ (.inr (.inl 0)) ↔
      Odd ((Finset.univ.filter (fun j : Fin k =>
        pairFlipBit φ (.inr (.inr j)) = 1)).card) := by
  have hL := sum_pairFlipBit_left_eq_zero φ
  have hR := sum_pairFlipBit_right_eq_zero φ
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one] at hL
  rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hR
  simp only [leftPairIdx, rightPairIdx] at hL hR
  have hsum_eq : pairFlipBit φ (.inr (.inl 0)) =
      ∑ j : Fin k, pairFlipBit φ (.inr (.inr j)) := by
    have hadd : (pairFlipBit φ (.inl 0) + pairFlipBit φ (.inl 1) +
        pairFlipBit φ (.inr (.inl 0))) +
        (pairFlipBit φ (.inl 0) + pairFlipBit φ (.inl 1) +
          ∑ j : Fin k, pairFlipBit φ (.inr (.inr j))) = 0 := by
      rw [hL, hR, add_zero]
    have hcancel : (pairFlipBit φ (.inl 0) + pairFlipBit φ (.inl 1) +
        pairFlipBit φ (.inr (.inl 0))) +
        (pairFlipBit φ (.inl 0) + pairFlipBit φ (.inl 1) +
          ∑ j : Fin k, pairFlipBit φ (.inr (.inr j))) =
        pairFlipBit φ (.inr (.inl 0)) + ∑ j : Fin k, pairFlipBit φ (.inr (.inr j)) := by
      abel_nf
      rw [CharTwo.two_zsmul, CharTwo.two_zsmul, zero_add, zero_add]
    rw [hcancel] at hadd
    exact CharTwo.add_eq_zero.mp hadd
  rw [flipsPair_iff_pairFlipBit_eq_one, hsum_eq]
  have hcard_cast : (∑ j : Fin k, pairFlipBit φ (.inr (.inr j))) =
      ((Finset.univ.filter (fun j : Fin k =>
        pairFlipBit φ (.inr (.inr j)) = 1)).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (pairFlipBit φ (.inr (.inr j))) with hb | hb <;>
      rw [hb] <;> decide
  rw [hcard_cast, Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one
    (Finset.univ.filter (fun j : Fin k => pairFlipBit φ (.inr (.inr j)) = 1)).card with h0 | h1
  · have hz : (((Finset.univ.filter (fun j : Fin k =>
        pairFlipBit φ (.inr (.inr j)) = 1)).card : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr h0))
    rw [hz, h0]
    decide
  · have ho : (((Finset.univ.filter (fun j : Fin k =>
        pairFlipBit φ (.inr (.inr j)) = 1)).card : ℕ) : ZMod 2) = 1 := by
      have hdiv := Nat.div_add_mod
        (Finset.univ.filter (fun j : Fin k => pairFlipBit φ (.inr (.inr j)) = 1)).card 2
      have hcast : (((Finset.univ.filter (fun j : Fin k =>
          pairFlipBit φ (.inr (.inr j)) = 1)).card : ℕ) : ZMod 2) =
          ((2 * ((Finset.univ.filter (fun j : Fin k =>
            pairFlipBit φ (.inr (.inr j)) = 1)).card / 2) + 1 : ℕ) : ZMod 2) := by
        conv_lhs => rw [← hdiv, h1]
      simpa using hcast
    rw [ho, h1]
    decide

end Automorphisms

/-! ### 3. Upper Bounds: Failure of $(a+1)$-Tinhoferness on `twoCFIGraph a b` ($b \ge 1$) -/

section UpperBounds

private lemma card_evenBitVec_coord_eq {b : ℕ} (idx : Fin 2 ⊕ Fin b) :
    (Finset.univ.filter (fun y : EvenBitVec (Fin 2 ⊕ Fin b) => y.1 idx = 0)).card =
      (Finset.univ.filter (fun y : EvenBitVec (Fin 2 ⊕ Fin b) => y.1 idx = 1)).card := by
  let idx' : Fin 2 ⊕ Fin b := if idx = .inl 0 then .inl 1 else .inl 0
  have hne : idx' ≠ idx := by
    rcases idx with s | j
    · fin_cases s <;> simp [idx']
    · simp [idx']
  let toggle (y : EvenBitVec (Fin 2 ⊕ Fin b)) : EvenBitVec (Fin 2 ⊕ Fin b) :=
    ⟨y.1 + Pi.single idx 1 + Pi.single idx' 1, by
      simp only [Pi.add_apply, Finset.sum_add_distrib, y.2, Fintype.sum_pi_single', zero_add]
      decide⟩
  have htoggle_inv : ∀ y : EvenBitVec (Fin 2 ⊕ Fin b), toggle (toggle y) = y := by
    intro y
    ext t
    simp only [toggle, Pi.add_apply]
    abel_nf
    simp
  refine Finset.card_bij (fun y _ => toggle y)
    (fun y hy => by
      have hy0 : y.1 idx = 0 := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [toggle, hy0, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm])
    (fun y₁ _ y₂ _ h => by
      have ht := congrArg toggle h
      rwa [htoggle_inv, htoggle_inv] at ht)
    (fun y hy => ⟨toggle y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hy1 : y.1 idx = 1 := (Finset.mem_filter.mp hy).2
      simp [toggle, hy1, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]⟩,
      htoggle_inv y⟩)

/-- Individualizing all $a$ left private vertices `pair (.inr (.inl i)) 0` (`S.card = a`) leaves
all of `rightMid` in a single cell of $P_S(\mathrm{twoCFIGraph}\,a\,b)$ while forcing
$\delta(P_1) + \delta(P_2) = 0$ in $\mathrm{Aut}_S$; hence `twoCFIGraph a b` is **not**
$(a + 1)$-Tinhofer whenever $b \ge 1$. -/
theorem not_isKTinhofer_succ_twoCFIGraph (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ¬ (twoCFIGraph a b).IsKTinhofer (a + 1) := by
  rw [introthmcharacterization (twoCFIGraph a b) a]
  intro hall
  let S : Finset (TwoCFIVertex a b) :=
    Finset.univ.image (fun i : Fin a => TwoCFIVertex.pair (.inr (.inl i)) 0)
  have hScard : S.card ≤ a := Finset.card_image_le.trans (by simp)
  let π : TwoCFIVertex a b →
      (Fin 2 ⊕ (Fin a × ZMod 2) ⊕ Fin b) ⊕ (Fin a → ZMod 2) ⊕ Unit
    | .pair p bit =>
      .inl (match p with
        | .inl s => .inl s
        | .inr (.inl i) => .inr (.inl (i, bit))
        | .inr (.inr j) => .inr (.inr j))
    | .leftMid x => .inr (.inl fun i => x.1 (.inr i))
    | .rightMid _ => .inr (.inr ())
  have hπ_refines : Setoid.ker π ≤
      Setoid.ker (PaperLib.SimpleGraph.individualizeSet (twoCFIGraph a b).color (S : Set _)) := by
    intro u v huv
    rw [PaperLib.SimpleGraph.ker_individualizeSet_iff]
    have hmem_S : ∀ z : TwoCFIVertex a b, z ∈ (S : Set _) ↔
        ∃ i : Fin a, z = .pair (.inr (.inl i)) 0 := by
      intro z
      simp [S, eq_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro huS
      obtain ⟨i, rfl⟩ := (hmem_S u).mp huS
      cases v with
      | leftMid _ => simp [Setoid.ker_def, π] at huv
      | rightMid _ => simp [Setoid.ker_def, π] at huv
      | pair p bit =>
        rcases p with s | (i' | j')
        · simp [Setoid.ker_def, π] at huv
        · rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj huv))) with ⟨rfl, rfl⟩
          rfl
        · simp [Setoid.ker_def, π] at huv
    · intro hvS
      obtain ⟨i, rfl⟩ := (hmem_S v).mp hvS
      cases u with
      | leftMid _ => simp [Setoid.ker_def, π] at huv
      | rightMid _ => simp [Setoid.ker_def, π] at huv
      | pair p bit =>
        rcases p with s | (i' | j')
        · simp [Setoid.ker_def, π] at huv
        · rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj huv))) with ⟨rfl, rfl⟩
          rfl
        · simp [Setoid.ker_def, π] at huv
    · cases u with
      | leftMid _ => cases v <;> simp [Setoid.ker_def, π] at huv ⊢
      | rightMid _ => cases v <;> simp [Setoid.ker_def, π] at huv ⊢
      | pair p₁ b₁ =>
        cases v with
        | leftMid _ | rightMid _ => simp [Setoid.ker_def, π] at huv
        | pair p₂ b₂ =>
          rw [twoCFIGraph_color, twoCFIColor_pair, twoCFIColor_pair]
          rcases p₁ with s₁ | (i₁ | j₁) <;> rcases p₂ with s₂ | (i₂ | j₂) <;>
            simp_all [Setoid.ker_def, π]
  have hπ_eq : (twoCFIGraph a b).graph.IsEquitable π := by
    rw [SimpleGraph.isEquitable_iff_card_filter]
    intro u v huv col
    cases u with
    | pair p₁ b₁ =>
      cases v with
      | leftMid _ => simp [π] at huv
      | rightMid _ => simp [π] at huv
      | pair p₂ b₂ =>
        rcases p₁ with s₁ | (i₁ | j₁) <;> rcases p₂ with s₂ | (i₂ | j₂) <;>
          simp only [π, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at huv
        · subst huv
          rcases col with c₀ | (q | _)
          · have h1 : ∀ bit, ((twoCFISimpleGraph a b).neighborFinset (.pair (.inl s₁) bit)).filter
                (fun z => π z = .inl c₀) = ∅ := by
              intro bit
              ext z
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
                iff_false, not_and]
              intro hadj hzπ
              cases z with
              | pair _ _ => cases hadj
              | leftMid _ | rightMid _ => simp [π] at hzπ
            simp [h1]
          · let mkLeft (bit : ZMod 2) : EvenBitVec (Fin 2 ⊕ Fin a) :=
              ⟨fun idx => match idx with
                | .inl s => if s = s₁ then bit else bit + ∑ i : Fin a, q i
                | .inr i => q i, by
                rw [Fintype.sum_sum_type, Fin.sum_univ_two]
                fin_cases s₁
                · simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, one_ne_zero]
                  rw [← add_assoc bit bit, CharTwo.add_self_eq_zero, zero_add,
                    CharTwo.add_self_eq_zero]
                · simp only [Fin.isValue, Fin.mk_one, zero_ne_one, ↓reduceIte]
                  rw [add_right_comm bit _ bit, CharTwo.add_self_eq_zero, zero_add,
                    CharTwo.add_self_eq_zero]⟩
            have hcard_one : ∀ bit : ZMod 2,
                (((twoCFISimpleGraph a b).neighborFinset (.pair (.inl s₁) bit)).filter
                  (fun z => π z = .inr (.inl q))).card = 1 := by
              intro bit
              rw [Finset.card_eq_one]
              refine ⟨.leftMid (mkLeft bit), ?_⟩
              ext z
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hadj, hzπ⟩
                cases z with
                | pair _ _ => cases hadj
                | rightMid _ => simp [π] at hzπ
                | leftMid x =>
                  have hq : ∀ i : Fin a, x.1 (.inr i) = q i :=
                    fun i => congrFun (Sum.inl.inj (Sum.inr.inj hzπ)) i
                  obtain ⟨idx, hidx, hxbit⟩ := hadj
                  have hidx_eq : idx = .inl s₁ := by
                    rcases idx with s | i
                    · exact congrArg Sum.inl (Sum.inl.inj hidx)
                    · simp [leftPairIdx] at hidx
                  subst hidx_eq
                  congr 1
                  ext t
                  rcases t with s | i
                  · by_cases hs : s = s₁
                    · subst hs; simpa [mkLeft] using hxbit
                    · have hsum := x.2
                      rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hsum
                      have hq_sum : (∑ i : Fin a, x.1 (.inr i)) = ∑ i : Fin a, q i :=
                        Finset.sum_congr rfl fun i _ => hq i
                      rw [hq_sum] at hsum
                      fin_cases s <;> fin_cases s₁
                      · exact (hs rfl).elim
                      · simp only [Fin.mk_one, Fin.isValue] at hxbit
                        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, ↓reduceIte,
                          mkLeft]
                        have h0 := CharTwo.add_eq_zero.mp hsum
                        have h0' := congrArg (· + bit) h0
                        rw [hxbit, CharTwo.add_cancel_right] at h0'
                        rw [h0', add_comm]
                      · simp only [Fin.zero_eta, Fin.isValue] at hxbit
                        simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
                          mkLeft]
                        have h0 := CharTwo.add_eq_zero.mp hsum
                        rw [← h0, hxbit, ← add_assoc bit bit, CharTwo.add_self_eq_zero]
                        exact (zero_add _).symm
                      · exact (hs rfl).elim
                  · exact hq i
              · rintro rfl
                exact ⟨⟨.inl s₁, rfl, by simp [mkLeft]⟩, rfl⟩
            rw [hcard_one b₁, hcard_one b₂]
          · have hbij_right : ∀ bit : ZMod 2,
                (((twoCFISimpleGraph a b).neighborFinset (.pair (.inl s₁) bit)).filter
                  (fun z => π z = .inr (.inr ()))).card =
                  (Finset.univ.filter
                    (fun y : EvenBitVec (Fin 2 ⊕ Fin b) => y.1 (.inl s₁) = bit)).card := by
              intro bit
              have heq_set : ((twoCFISimpleGraph a b).neighborFinset (.pair (.inl s₁) bit)).filter
                  (fun z => π z = .inr (.inr ())) =
                  (Finset.univ.filter (fun y : EvenBitVec (Fin 2 ⊕ Fin b) =>
                    y.1 (.inl s₁) = bit)).image TwoCFIVertex.rightMid := by
                ext z
                simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
                  Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hadj, hzπ⟩
                  cases z with
                  | pair _ _ => cases hadj
                  | leftMid _ => simp [π] at hzπ
                  | rightMid y =>
                    obtain ⟨idx, hidx, hy⟩ := hadj
                    rcases idx with s | _
                    · cases Sum.inl.inj hidx
                      exact ⟨y, hy, rfl⟩
                    · simp [rightPairIdx] at hidx
                · rintro ⟨y, hy, rfl⟩
                  exact ⟨⟨.inl s₁, rfl, hy⟩, rfl⟩
              rw [heq_set, Finset.card_image_of_injective _ fun _ _ => TwoCFIVertex.rightMid.inj]
            rw [hbij_right b₁, hbij_right b₂]
            rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
            · rfl
            · exact card_evenBitVec_coord_eq (.inl s₁)
            · exact (card_evenBitVec_coord_eq (.inl s₁)).symm
            · rfl
        · rcases huv with ⟨rfl, rfl⟩
          rfl
        · subst huv
          rcases col with c₀ | (q | _)
          · have h1 : ∀ bit, ((twoCFISimpleGraph a b).neighborFinset
                (.pair (.inr (.inr j₁)) bit)).filter (fun z => π z = .inl c₀) = ∅ := by
              intro bit; ext z
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
                iff_false, not_and]
              intro hadj hzπ
              cases z with
              | pair _ _ => cases hadj
              | leftMid _ | rightMid _ => simp [π] at hzπ
            simp [h1]
          · have h1 : ∀ bit, ((twoCFISimpleGraph a b).neighborFinset
                (.pair (.inr (.inr j₁)) bit)).filter (fun z => π z = .inr (.inl q)) = ∅ := by
              intro bit; ext z
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
                iff_false, not_and]
              intro hadj hzπ
              cases z with
              | pair _ _ => cases hadj
              | rightMid _ => simp [π] at hzπ
              | leftMid _ =>
                obtain ⟨idx, hidx, _⟩ := hadj
                rcases idx with _ | _ <;> simp [leftPairIdx] at hidx
            simp [h1]
          · have hbij_right : ∀ bit : ZMod 2,
                (((twoCFISimpleGraph a b).neighborFinset (.pair (.inr (.inr j₁)) bit)).filter
                  (fun z => π z = .inr (.inr ()))).card =
                  (Finset.univ.filter
                    (fun y : EvenBitVec (Fin 2 ⊕ Fin b) => y.1 (.inr j₁) = bit)).card := by
              intro bit
              have heq_set : ((twoCFISimpleGraph a b).neighborFinset
                  (.pair (.inr (.inr j₁)) bit)).filter (fun z => π z = .inr (.inr ())) =
                  (Finset.univ.filter (fun y : EvenBitVec (Fin 2 ⊕ Fin b) =>
                    y.1 (.inr j₁) = bit)).image TwoCFIVertex.rightMid := by
                ext z
                simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
                  Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hadj, hzπ⟩
                  cases z with
                  | pair _ _ => cases hadj
                  | leftMid _ => simp [π] at hzπ
                  | rightMid y =>
                    obtain ⟨idx, hidx, hy⟩ := hadj
                    rcases idx with _ | j
                    · simp [rightPairIdx] at hidx
                    · cases Sum.inr.inj (Sum.inr.inj hidx)
                      exact ⟨y, hy, rfl⟩
                · rintro ⟨y, hy, rfl⟩
                  exact ⟨⟨.inr j₁, rfl, hy⟩, rfl⟩
              rw [heq_set, Finset.card_image_of_injective _ fun _ _ => TwoCFIVertex.rightMid.inj]
            rw [hbij_right b₁, hbij_right b₂]
            rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
            · rfl
            · exact card_evenBitVec_coord_eq (.inr j₁)
            · exact (card_evenBitVec_coord_eq (.inr j₁)).symm
            · rfl
    | leftMid x₁ =>
      cases v with
      | pair _ _ => simp [π] at huv
      | rightMid _ => simp [π] at huv
      | leftMid x₂ =>
        have hq : ∀ i : Fin a, x₁.1 (.inr i) = x₂.1 (.inr i) :=
          fun i => congrFun (Sum.inl.inj (Sum.inr.inj huv)) i
        have h_unique_nei : ∀ (x : EvenBitVec (Fin 2 ⊕ Fin a)) (p : TwoCFIPairIdx a b),
            (∃ idx, leftPairIdx idx = p) →
            (((twoCFISimpleGraph a b).neighborFinset (.leftMid x)).filter
              (fun z => ∃ bit, z = .pair p bit)).card = 1 := by
          intro x p ⟨idx, hidx⟩
          subst hidx
          rw [Finset.card_eq_one]
          refine ⟨.pair (leftPairIdx idx) (x.1 idx), ?_⟩
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, bit, rfl⟩
            obtain ⟨idx', hidx', hxbit⟩ := hadj
            cases leftPairIdx_injective hidx'
            rw [hxbit]
          · rintro rfl
            exact ⟨⟨idx, rfl, rfl⟩, x.1 idx, rfl⟩
        rcases col with (s | (⟨i, bit⟩ | j)) | c₁
        · have hf : ∀ x : EvenBitVec (Fin 2 ⊕ Fin a),
              ((twoCFISimpleGraph a b).neighborFinset (.leftMid x)).filter
                (fun z => π z = .inl (.inl s)) =
              ((twoCFISimpleGraph a b).neighborFinset (.leftMid x)).filter
                (fun z => ∃ b₀, z = .pair (.inl s) b₀) := by
            intro x
            refine Finset.filter_congr fun z _ => ?_
            cases z with
            | leftMid _ | rightMid _ => simp [π]
            | pair p b₁ => rcases p with s' | (_ | _) <;> simp [π]
          rw [hf x₁, hf x₂, h_unique_nei x₁ (.inl s) ⟨.inl s, rfl⟩,
            h_unique_nei x₂ (.inl s) ⟨.inl s, rfl⟩]
        · have hf : ∀ x : EvenBitVec (Fin 2 ⊕ Fin a),
              ((twoCFISimpleGraph a b).neighborFinset (.leftMid x)).filter
                (fun z => π z = .inl (.inr (.inl (i, bit)))) =
              if x.1 (.inr i) = bit then {.pair (.inr (.inl i)) bit} else ∅ := by
            intro x; ext z
            by_cases hxb : x.1 (.inr i) = bit
            · simp only [hxb, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hadj, hzπ⟩
                cases z with
                | leftMid _ | rightMid _ => simp [π] at hzπ
                | pair p b₀ =>
                  rcases p with _ | (i' | _)
                  · simp [π] at hzπ
                  · rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hzπ))) with
                      ⟨rfl, rfl⟩
                    rfl
                  · simp [π] at hzπ
              · rintro rfl
                exact ⟨⟨.inr i, rfl, hxb⟩, rfl⟩
            · simp only [hxb, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
                Finset.notMem_empty, iff_false, not_and]
              intro hadj hzπ
              cases z with
              | leftMid _ | rightMid _ => simp [π] at hzπ
              | pair p b₀ =>
                rcases p with _ | (i' | _)
                · simp [π] at hzπ
                · rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hzπ))) with
                    ⟨rfl, rfl⟩
                  obtain ⟨idx, hidx, hbit⟩ := hadj
                  cases @leftPairIdx_injective a b idx (.inr i') hidx
                  exact hxb hbit
                · simp [π] at hzπ
          rw [hf x₁, hf x₂, hq i]
        · have hf : ∀ x : EvenBitVec (Fin 2 ⊕ Fin a),
              ((twoCFISimpleGraph a b).neighborFinset (.leftMid x)).filter
                (fun z => π z = .inl (.inr (.inr j))) = ∅ := by
            intro x; ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
              iff_false, not_and]
            intro hadj hzπ
            cases z with
            | leftMid _ | rightMid _ => simp [π] at hzπ
            | pair p _ =>
              rcases p with _ | (_ | j')
              · simp [π] at hzπ
              · simp [π] at hzπ
              · cases Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hzπ))
                obtain ⟨idx, hidx, _⟩ := hadj
                rcases idx with _ | _ <;> simp [leftPairIdx] at hidx
          simp [hf]
        · have hf : ∀ x : EvenBitVec (Fin 2 ⊕ Fin a),
              ((twoCFISimpleGraph a b).neighborFinset (.leftMid x)).filter
                (fun z => π z = .inr c₁) = ∅ := by
            intro x; ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
              iff_false, not_and]
            intro hadj hzπ
            cases z with
            | pair _ _ => simp [π] at hzπ
            | leftMid _ | rightMid _ => cases hadj
          simp [hf]
    | rightMid y₁ =>
      cases v with
      | pair _ _ => simp [π] at huv
      | leftMid _ => simp [π] at huv
      | rightMid y₂ =>
        have h_unique_nei : ∀ (y : EvenBitVec (Fin 2 ⊕ Fin b)) (idx : Fin 2 ⊕ Fin b),
            (((twoCFISimpleGraph a b).neighborFinset (.rightMid y)).filter
              (fun z => ∃ bit, z = .pair (rightPairIdx idx) bit)).card = 1 := by
          intro y idx
          rw [Finset.card_eq_one]
          refine ⟨.pair (rightPairIdx idx) (y.1 idx), ?_⟩
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, bit, rfl⟩
            obtain ⟨idx', hidx', hybit⟩ := hadj
            cases rightPairIdx_injective hidx'
            rw [hybit]
          · rintro rfl
            exact ⟨⟨idx, rfl, rfl⟩, y.1 idx, rfl⟩
        rcases col with (s | (⟨i, bit⟩ | j)) | c₁
        · have hf : ∀ y : EvenBitVec (Fin 2 ⊕ Fin b),
              ((twoCFISimpleGraph a b).neighborFinset (.rightMid y)).filter
                (fun z => π z = .inl (.inl s)) =
              ((twoCFISimpleGraph a b).neighborFinset (.rightMid y)).filter
                (fun z => ∃ b₀, z = .pair (rightPairIdx (.inl s)) b₀) := by
            intro y
            refine Finset.filter_congr fun z _ => ?_
            cases z with
            | leftMid _ | rightMid _ => simp [π]
            | pair p b₁ => rcases p with s' | (_ | _) <;> simp [π, rightPairIdx]
          rw [hf y₁, hf y₂, h_unique_nei y₁ (.inl s), h_unique_nei y₂ (.inl s)]
        · have hf : ∀ y : EvenBitVec (Fin 2 ⊕ Fin b),
              ((twoCFISimpleGraph a b).neighborFinset (.rightMid y)).filter
                (fun z => π z = .inl (.inr (.inl (i, bit)))) = ∅ := by
            intro y; ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
              iff_false, not_and]
            intro hadj hzπ
            cases z with
            | leftMid _ | rightMid _ => simp [π] at hzπ
            | pair p _ =>
              rcases p with _ | (i' | _)
              · simp [π] at hzπ
              · rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hzπ))) with
                  ⟨rfl, rfl⟩
                obtain ⟨idx, hidx, _⟩ := hadj
                rcases idx with _ | _ <;> simp [rightPairIdx] at hidx
              · simp [π] at hzπ
          simp [hf]
        · have hf : ∀ y : EvenBitVec (Fin 2 ⊕ Fin b),
              ((twoCFISimpleGraph a b).neighborFinset (.rightMid y)).filter
                (fun z => π z = .inl (.inr (.inr j))) =
              ((twoCFISimpleGraph a b).neighborFinset (.rightMid y)).filter
                (fun z => ∃ b₀, z = .pair (rightPairIdx (.inr j)) b₀) := by
            intro y
            refine Finset.filter_congr fun z _ => ?_
            cases z with
            | leftMid _ | rightMid _ => simp [π]
            | pair p b₁ => rcases p with _ | (_ | j') <;> simp [π, rightPairIdx]
          rw [hf y₁, hf y₂, h_unique_nei y₁ (.inr j), h_unique_nei y₂ (.inr j)]
        · have hf : ∀ y : EvenBitVec (Fin 2 ⊕ Fin b),
              ((twoCFISimpleGraph a b).neighborFinset (.rightMid y)).filter
                (fun z => π z = .inr c₁) = ∅ := by
            intro y; ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
              iff_false, not_and]
            intro hadj hzπ
            cases z with
            | pair _ _ => simp [π] at hzπ
            | leftMid _ | rightMid _ => cases hadj
          simp [hf]
  have hle_PS : Setoid.ker π ≤ (twoCFIGraph a b).stablePartitionAfter S :=
    hπ_eq.ker_le_ker_stableColoring hπ_refines
  let j₀ : Fin b := ⟨0, hb⟩
  let y₀ : EvenBitVec (Fin 2 ⊕ Fin b) := ⟨0, by simp⟩
  let y₁ : EvenBitVec (Fin 2 ⊕ Fin b) :=
    ⟨Pi.single (.inl 0) 1 + Pi.single (.inr j₀) 1, by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
      decide⟩
  have hPS : (twoCFIGraph a b).stablePartitionAfter S (.rightMid y₀) (.rightMid y₁) :=
    hle_PS rfl
  obtain ⟨φ, hφS, hφy⟩ : (twoCFIGraph a b).stabilizerOrbitSetoid S (.rightMid y₀) (.rightMid y₁) :=
    (hall S hScard).symm ▸ hPS
  have hfix_left : ∀ i : Fin a, pairFlipBit φ (.inr (.inl i)) = 0 := by
    intro i
    have hmem : TwoCFIVertex.pair (.inr (.inl i)) 0 ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hfix := hφS _ hmem
    have hap := aut_apply_pair φ (.inr (.inl i)) 0
    rw [hfix, zero_add] at hap
    exact (TwoCFIVertex.pair.inj hap).2.symm
  have hL := sum_pairFlipBit_left_eq_zero φ
  rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hL
  simp only [leftPairIdx, hfix_left, Finset.sum_const_zero, add_zero] at hL
  obtain ⟨y', hy'_eq, hy'_bits⟩ := aut_apply_rightMid φ y₀
  have hy'_y₁ : y' = y₁ := TwoCFIVertex.rightMid.inj (hy'_eq.symm.trans hφy)
  subst hy'_y₁
  have hb0 : pairFlipBit φ (.inl 0) = 1 := by
    simpa [y₀, y₁, rightPairIdx] using (hy'_bits (.inl 0)).symm
  have hb1 : pairFlipBit φ (.inl 1) = 0 := by
    simpa [y₀, y₁, rightPairIdx] using (hy'_bits (.inl 1)).symm
  rw [hb0, hb1] at hL
  exact one_ne_zero hL

/-- Counterexample to `Lemma 4.2` (`lemma:strict-k-tinhofer`, `k-tinhofer.tex:460-463`) for
$k \ge 2$: `sec4Graph k = twoCFIGraph 1 k` is **not** $2$-Tinhofer whenever $k \ge 1$. -/
theorem not_isKTinhofer_two_sec4Graph {k : ℕ} (hk : 1 ≤ k) :
    ¬ (sec4Graph k).IsKTinhofer 2 :=
  not_isKTinhofer_succ_twoCFIGraph 1 hk

/-- Consequently, for every $k \ge 2$, `sec4Graph k` fails to be $k$-Tinhofer. -/
theorem not_isKTinhofer_sec4Graph_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ (sec4Graph k).IsKTinhofer k :=
  fun h => not_isKTinhofer_two_sec4Graph (Nat.le_trans (by decide : 1 ≤ 2) hk) (h.mono hk)

/-- `sec4Graph k` is not $(k + 1)$-Tinhofer for every $k \ge 1$. -/
theorem not_isKTinhofer_succ_sec4Graph {k : ℕ} (hk : 1 ≤ k) :
    ¬ (sec4Graph k).IsKTinhofer (k + 1) :=
  fun h => not_isKTinhofer_two_sec4Graph hk (h.mono (by omega))

/-- The symmetric repair `symSec4Graph k = twoCFIGraph k k` is not $(k + 1)$-Tinhofer for every
$k \ge 1$. -/
theorem not_isKTinhofer_succ_symSec4Graph {k : ℕ} (hk : 1 ≤ k) :
    ¬ (symSec4Graph k).IsKTinhofer (k + 1) :=
  not_isKTinhofer_succ_twoCFIGraph k hk

end UpperBounds

end Papers.arxiv_2605_19702
