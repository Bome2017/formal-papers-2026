module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cremer, "Selecting the 7th
   Smallest of 16 Elements Takes Exactly 28 Comparisons", arXiv:2610.18740 (v1),
   https://arxiv.org/abs/2610.18740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18740.WeightBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Runner-Up Opening, 16-Element Poset $R_{16}$, and Early Endgame Reductions

Formalizes Section 4 (`\label{sec:structure}`) and Figure 1 (`\label{fig:v7structure}`) of
Jonathan Cremer, *Selecting the 7th Smallest of 16 Elements Takes Exactly 28 Comparisons*
(`arXiv:2610.18740v1`), strictly under standard Lean axioms:
1. Canonical posets $T_4, R_8, R_{16}$ (`posetT4`, `posetR8`, `posetR16`, `r16Elem`,
   `posetR16_generators`).
2. 15-comparison runner-up opening (`openingSteps`, `runnerUpOpeningTree`,
   `runnerUpOpening_preserves_R16`, `selectionComplexity_16_le_opening`).
3. 16th/17th-comparison reductions in Figure 1(c) (`branch16Lt_too_small`, `branch17LL_too_large`,
   `branch17RL_too_large`).
4. Suboptimality of $R_{16}$ for ranks $1, 2, 3$ (`fgWeight_R16_ge_1`, `fgWeight_R16_ge_2`,
   `fgWeight_R16_ge_3`, `opening_suboptimal_ranks_1_to_3`).

## Main declarations

- `Papers.arxiv_2610_18740.posetT4`, `Papers.arxiv_2610_18740.posetR8`,
  `Papers.arxiv_2610_18740.posetR16`, `Papers.arxiv_2610_18740.r16Elem`,
  `Papers.arxiv_2610_18740.posetR16_generators`
- `Papers.arxiv_2610_18740.openingSteps`, `Papers.arxiv_2610_18740.runnerUpOpeningTree`,
  `Papers.arxiv_2610_18740.runnerUpOpening_preserves_R16`,
  `Papers.arxiv_2610_18740.selectionComplexity_16_le_opening`
- `Papers.arxiv_2610_18740.branch16Lt_too_small`,
  `Papers.arxiv_2610_18740.branch17LL_too_large`,
  `Papers.arxiv_2610_18740.branch17RL_too_large`
- `Papers.arxiv_2610_18740.fgWeight_R16_ge_1`, `Papers.arxiv_2610_18740.fgWeight_R16_ge_2`,
  `Papers.arxiv_2610_18740.fgWeight_R16_ge_3`,
  `Papers.arxiv_2610_18740.opening_suboptimal_ranks_1_to_3`

## Source correspondence

`selection-7-of-16.tex` (`arXiv:2610.18740v1`, Section 4
`\label{sec:structure}`, lines 342--369) and `fig_v7_structure.tex`
(`\label{fig:v7structure}`).
-/

@[expose] public section
namespace Papers.arxiv_2610_18740
open Order

section CanonicalPosets
/-- Boolean relation matrix for the 4-element tournament poset $T_4$. -/
def leT4B : Fin 4 → Fin 4 → Bool
  | ⟨0, _⟩, _ => true
  | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => true
  | _, _ => false
/-- Four-element tournament poset $T_4$ on $\{w, b, r, d\}$ (`0..3`) with $w<b, w<r, r<d$. -/
@[instance_reducible]
def posetT4 : PartialOrder (Fin 4) where
  le a b := leT4B a b = true
  lt a b := leT4B a b = true ∧ leT4B b a ≠ true
  le_refl a := (show ∀ i : Fin 4, leT4B i i = true by decide) a
  le_trans a b c :=
    (show ∀ i j k : Fin 4, leT4B i j = true → leT4B j k = true → leT4B i k = true by decide) a b c
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b :=
    (show ∀ i j : Fin 4, leT4B i j = true → leT4B j i = true → i = j by decide) a b
@[simp] lemma posetT4_le_iff {a b : Fin 4} : posetT4.le a b ↔ leT4B a b = true := Iff.rfl
@[simp] lemma posetT4_lt_iff {a b : Fin 4} :
    posetT4.lt a b ↔ leT4B a b = true ∧ leT4B b a ≠ true := Iff.rfl
/-- Boolean relation matrix for the 8-element runner-up poset $R_8$. -/
def leR8B (a b : Fin 8) : Bool :=
  let ga := a.1 / 4; let gb := b.1 / 4; let ra := a.1 % 4; let rb := b.1 % 4
  (ga == gb && leT4B ⟨ra, Nat.mod_lt _ (by omega)⟩ ⟨rb, Nat.mod_lt _ (by omega)⟩) ||
  (ga == 0 && gb == 1 && (ra == 0 || ra == 2) && (rb == 2 || rb == 3))
/-- Eight-element runner-up poset $R_8$: two $T_4$ groups (`0..3`, `4..7`) with $r_0 < r_1$. -/
@[instance_reducible]
def posetR8 : PartialOrder (Fin 8) where
  le a b := leR8B a b = true
  lt a b := leR8B a b = true ∧ leR8B b a ≠ true
  le_refl a := (show ∀ i : Fin 8, leR8B i i = true by decide) a
  le_trans a b c :=
    (show ∀ i j k : Fin 8, leR8B i j = true → leR8B j k = true → leR8B i k = true by decide) a b c
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b :=
    (show ∀ i j : Fin 8, leR8B i j = true → leR8B j i = true → i = j by decide) a b
@[simp] lemma posetR8_le_iff {a b : Fin 8} : posetR8.le a b ↔ leR8B a b = true := Iff.rfl
@[simp] lemma posetR8_lt_iff {a b : Fin 8} :
    posetR8.lt a b ↔ leR8B a b = true ∧ leR8B b a ≠ true := Iff.rfl
/-- Boolean relation matrix for the 16-element runner-up poset $R_{16}$. -/
def leR16B (a b : Fin 16) : Bool :=
  let ga := a.1 / 4; let gb := b.1 / 4; let ra := a.1 % 4; let rb := b.1 % 4
  let same := ga == gb && leT4B ⟨ra, Nat.mod_lt _ (by omega)⟩ ⟨rb, Nat.mod_lt _ (by omega)⟩
  let rA_le_rB := ga == 0 && gb == 1 && (ra == 0 || ra == 2) && (rb == 2 || rb == 3)
  let rA_le_rCD := ga == 0 && (gb == 2 || gb == 3) && (ra == 0 || ra == 2) && (rb == 2 || rb == 3)
  let rC_le_rD := ga == 2 && gb == 3 && (ra == 0 || ra == 2) && (rb == 2 || rb == 3)
  same || rA_le_rB || rA_le_rCD || rC_le_rD
/-- Sixteen-element runner-up poset $R_{16}$ on `Fin 16` (`g*4 + k` for groups $A,B,C,D$ and
roles $w,b,r,d$): each group forms $T_4$ and runner-ups satisfy $r_A < r_B$, $r_A < r_C < r_D$. -/
@[instance_reducible]
def posetR16 : PartialOrder (Fin 16) where
  le a b := leR16B a b = true
  lt a b := leR16B a b = true ∧ leR16B b a ≠ true
  le_refl a := (show ∀ i : Fin 16, leR16B i i = true by decide) a
  le_trans a b c :=
    (show ∀ i j k : Fin 16, leR16B i j = true → leR16B j k = true → leR16B i k = true by decide)
      a b c
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b :=
    (show ∀ i j : Fin 16, leR16B i j = true → leR16B j i = true → i = j by decide) a b
@[simp] lemma posetR16_le_iff {a b : Fin 16} : posetR16.le a b ↔ leR16B a b = true := Iff.rfl
@[simp] lemma posetR16_lt_iff {a b : Fin 16} :
    posetR16.lt a b ↔ leR16B a b = true ∧ leR16B b a ≠ true := Iff.rfl
/-- Element constructor in $R_{16}$: group `g : Fin 4` ($A..D$) and role `r : Fin 4` ($w,b,r,d$).
-/
abbrev r16Elem (g r : Fin 4) : Fin 16 := ⟨g.1 * 4 + r.1, by omega⟩
private def ltR16B (a b : Fin 16) : Bool := leR16B a b && !leR16B b a
private lemma posetR16_lt_of_bool {a b : Fin 16} (h : ltR16B a b = true) : posetR16.lt a b := by
  simp only [ltR16B, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, Bool.eq_false_iff.mp h.2⟩
/-- Key generating strict inequalities of $R_{16}$ (Figure 1(b)). -/
theorem posetR16_generators :
    (∀ g : Fin 4,
      posetR16.lt (r16Elem g 0) (r16Elem g 1) ∧
      posetR16.lt (r16Elem g 0) (r16Elem g 2) ∧
      posetR16.lt (r16Elem g 2) (r16Elem g 3)) ∧
    posetR16.lt (r16Elem 0 2) (r16Elem 1 2) ∧
    posetR16.lt (r16Elem 0 2) (r16Elem 2 2) ∧
    posetR16.lt (r16Elem 2 2) (r16Elem 3 2) := by
  have h1 : ∀ g : Fin 4, ltR16B (r16Elem g 0) (r16Elem g 1) = true ∧
      ltR16B (r16Elem g 0) (r16Elem g 2) = true ∧
      ltR16B (r16Elem g 2) (r16Elem g 3) = true := by decide
  have h2 : ltR16B (r16Elem 0 2) (r16Elem 1 2) = true ∧
      ltR16B (r16Elem 0 2) (r16Elem 2 2) = true ∧
      ltR16B (r16Elem 2 2) (r16Elem 3 2) = true := by decide
  exact ⟨fun g ↦ ⟨posetR16_lt_of_bool (h1 g).1, posetR16_lt_of_bool (h1 g).2.1,
    posetR16_lt_of_bool (h1 g).2.2⟩, posetR16_lt_of_bool h2.1, posetR16_lt_of_bool h2.2.1,
    posetR16_lt_of_bool h2.2.2⟩
end CanonicalPosets
section RunnerUpOpening
/-- Permutation swapping `(w, b)` with `(r, d)` inside group `g`. -/
def swapT4Pair (g : Fin 4) : Equiv.Perm (Fin 16) :=
  (Equiv.swap (r16Elem g 0) (r16Elem g 2)).trans (Equiv.swap (r16Elem g 1) (r16Elem g 3))
/-- Group-swapping underlying map on `Fin 16` exchanging $T_4$ groups `a` and `b`. -/
def swapT4GroupsFn (a b : Fin 4) (x : Fin 16) : Fin 16 :=
  let g := x.1 / 4; let r := x.1 % 4
  let g' := if g == a.1 then b.1 else if g == b.1 then a.1 else g
  ⟨g' * 4 + r, by have hg : g' < 4 := by dsimp [g']; split_ifs <;> [exact b.2; exact a.2; omega]
                  omega⟩
/-- Permutation swapping the two $T_4$ groups `a` and `b` in `Fin 16`. -/
def swapT4Groups (a b : Fin 4) : Equiv.Perm (Fin 16) :=
  ⟨swapT4GroupsFn a b, swapT4GroupsFn a b,
    (show ∀ a₀ b₀ : Fin 4, ∀ x₀ : Fin 16,
      swapT4GroupsFn a₀ b₀ (swapT4GroupsFn a₀ b₀ x₀) = x₀ by decide) a b,
    (show ∀ a₀ b₀ : Fin 4, ∀ x₀ : Fin 16,
      swapT4GroupsFn a₀ b₀ (swapT4GroupsFn a₀ b₀ x₀) = x₀ by decide) a b⟩
/-- Permutation swapping the first 8-element $R_8$ half (`0..7`) with the second half (`8..15`). -/
def swapHalf : Equiv.Perm (Fin 16) :=
  let sw : Fin 16 → Fin 16 := fun x ↦ ⟨(x.1 + 8) % 16, Nat.mod_lt _ (by omega)⟩
  ⟨sw, sw, fun x ↦ by ext; dsimp [sw]; omega, fun x ↦ by ext; dsimp [sw]; omega⟩
/-- The 8 disjoint-pair comparison steps of the runner-up opening. -/
def pairSteps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)) :=
  [ (0, 1, Equiv.swap 0 1), (2, 3, Equiv.swap 2 3), (4, 5, Equiv.swap 4 5), (6, 7, Equiv.swap 6 7),
    (8, 9, Equiv.swap 8 9), (10, 11, Equiv.swap 10 11), (12, 13, Equiv.swap 12 13),
    (14, 15, Equiv.swap 14 15) ]
/-- The 4 group-final comparison steps forming four $T_4$ components. -/
def groupFinalSteps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)) :=
  [ (0, 2, swapT4Pair 0), (4, 6, swapT4Pair 1), (8, 10, swapT4Pair 2), (12, 14, swapT4Pair 3) ]
/-- The 2 half-runner-up comparison steps forming two $R_8$ components. -/
def runnerUpHalfSteps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)) :=
  [ (2, 6, swapT4Groups 0 1), (10, 14, swapT4Groups 2 3) ]
/-- The 1 final runner-up comparison step assembling $R_{16}$. -/
def runnerUpFinalSteps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)) := [(2, 10, swapHalf)]
/-- Ordered list of the 15 comparison-and-relabeling steps of the runner-up opening. -/
def openingSteps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)) :=
  pairSteps ++ groupFinalSteps ++ runnerUpHalfSteps ++ runnerUpFinalSteps
lemma length_openingSteps : openingSteps.length = 15 := rfl
/-- Continuation-passing builder for a binary comparison-tree prefix. -/
def buildPrefixTree :
    List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)) → Equiv.Perm (Fin 16) →
      (Equiv.Perm (Fin 16) → ComparisonTree (Fin 16)) → ComparisonTree (Fin 16)
  | [], σ, cont => cont σ
  | (i, j, τ) :: rest, σ, cont =>
    .node (σ i) (σ j) (buildPrefixTree rest σ cont) (buildPrefixTree rest (τ.trans σ) cont)
/-- Explicit 15-comparison runner-up opening `ComparisonTree (Fin 16)` parameterized by a
continuation `cont : Equiv.Perm (Fin 16) → ComparisonTree (Fin 16)`. -/
def runnerUpOpeningTree (cont : Equiv.Perm (Fin 16) → ComparisonTree (Fin 16)) :
    ComparisonTree (Fin 16) :=
  buildPrefixTree openingSteps 1 cont
lemma runnerUpOpeningTree_def (cont : Equiv.Perm (Fin 16) → ComparisonTree (Fin 16)) :
    runnerUpOpeningTree cont = buildPrefixTree openingSteps 1 cont := rfl
/-- Permutation state reached after executing comparison-and-relabeling steps under `lt`. -/
def runOpeningPerm (lt : Fin 16 → Fin 16 → Bool) :
    List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)) → Equiv.Perm (Fin 16) → Equiv.Perm (Fin 16)
  | [], σ => σ
  | (i, j, τ) :: rest, σ =>
    runOpeningPerm lt rest (if lt (σ i) (σ j) then σ else τ.trans σ)
private lemma runOpeningPerm_append (lt : Fin 16 → Fin 16 → Bool)
    (s₁ s₂ : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16))) (σ : Equiv.Perm (Fin 16)) :
    runOpeningPerm lt (s₁ ++ s₂) σ = runOpeningPerm lt s₂ (runOpeningPerm lt s₁ σ) := by
  induction s₁ generalizing σ with
  | nil => rfl | cons a rest ih => rcases a with ⟨i, j, τ⟩; exact ih _
/-- Evaluating `buildPrefixTree` delegates to `cont` at `runOpeningPerm lt steps σ` and adds
`steps.length` comparisons. -/
theorem buildPrefixTree_eval_and_cost (lt : Fin 16 → Fin 16 → Bool)
    (steps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16))) (σ : Equiv.Perm (Fin 16))
    (cont : Equiv.Perm (Fin 16) → ComparisonTree (Fin 16)) :
    (buildPrefixTree steps σ cont).eval lt = (cont (runOpeningPerm lt steps σ)).eval lt ∧
      (buildPrefixTree steps σ cont).pathCost lt =
        steps.length + (cont (runOpeningPerm lt steps σ)).pathCost lt := by
  induction steps generalizing σ with
  | nil => simp [buildPrefixTree, runOpeningPerm]
  | cons s rest ih =>
    rcases s with ⟨i, j, τ⟩
    simp only [buildPrefixTree, runOpeningPerm, ComparisonTree.eval_node,
      ComparisonTree.pathCost_node, List.length_cons]
    by_cases h : lt (σ i) (σ j)
    · simp only [h, ↓reduceIte]; exact ⟨(ih σ).1, by have := (ih σ).2; omega⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(ih (τ.trans σ)).1, by have := (ih (τ.trans σ)).2; omega⟩
private def cstep (lt : Fin 16 → Fin 16 → Bool) (i j : Fin 16) (τ : Equiv.Perm (Fin 16))
    (σ : Equiv.Perm (Fin 16)) : Equiv.Perm (Fin 16) :=
  if lt (σ i) (σ j) then σ else τ.trans σ
private lemma runOpeningPerm_cons (lt : Fin 16 → Fin 16 → Bool) (i j : Fin 16)
    (τ : Equiv.Perm (Fin 16)) (rest : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16)))
    (σ : Equiv.Perm (Fin 16)) :
    runOpeningPerm lt ((i, j, τ) :: rest) σ = runOpeningPerm lt rest (cstep lt i j τ σ) := rfl
private lemma step_lt_of_apply {e : Fin 16 ≃ Fin 16} (σ : Equiv.Perm (Fin 16))
    {i j : Fin 16} {τ : Equiv.Perm (Fin 16)} (hτi : τ i = j) (hτj : τ j = i) :
    let lt : Fin 16 → Fin 16 → Bool := fun x y ↦ decide (e.symm x < e.symm y)
    e.symm (cstep lt i j τ σ i) ≤ e.symm (cstep lt i j τ σ j) := by
  intro lt; by_cases h : lt (σ i) (σ j)
  · simp only [cstep, h, ↓reduceIte]; simp only [lt, decide_eq_true_eq] at h; exact h.le
  · simp only [cstep, h, Bool.false_eq_true, ↓reduceIte]
    simp only [lt, decide_eq_true_eq, not_lt] at h; simpa [Equiv.trans_apply, hτi, hτj] using h
private lemma step_disj_fix {lt : Fin 16 → Fin 16 → Bool} (σ : Equiv.Perm (Fin 16))
    (i j : Fin 16) (τ : Equiv.Perm (Fin 16)) {k : Fin 16} (hfix : τ k = k) :
    cstep lt i j τ σ k = σ k := by dsimp only [cstep]; split_ifs <;> simp [Equiv.trans_apply, hfix]
private lemma swapT4Pair_apply (g r : Fin 4) :
    swapT4Pair g (r16Elem g r) = r16Elem g ⟨(r.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩ :=
  (show ∀ g₀ r₀ : Fin 4, swapT4Pair g₀ (r16Elem g₀ r₀) =
    r16Elem g₀ ⟨(r₀.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩ by decide) g r
private lemma swapT4Pair_other {g g' : Fin 4} (hne : g' ≠ g) (r : Fin 4) :
    swapT4Pair g (r16Elem g' r) = r16Elem g' r :=
  (show ∀ a b c : Fin 4, b ≠ a → swapT4Pair a (r16Elem b c) = r16Elem b c by decide) g g' r hne
private lemma swapT4Groups_apply_left (a b r : Fin 4) :
    swapT4Groups a b (r16Elem a r) = r16Elem b r :=
  (show ∀ a₀ b₀ r₀ : Fin 4, swapT4GroupsFn a₀ b₀ (r16Elem a₀ r₀) = r16Elem b₀ r₀ by decide) a b r
private lemma swapT4Groups_apply_right (a b r : Fin 4) :
    swapT4Groups a b (r16Elem b r) = r16Elem a r :=
  (show ∀ a₀ b₀ r₀ : Fin 4, swapT4GroupsFn a₀ b₀ (r16Elem b₀ r₀) = r16Elem a₀ r₀ by decide) a b r
private lemma swapT4Groups_other {a b g : Fin 4} (ha : g ≠ a) (hb : g ≠ b) (r : Fin 4) :
    swapT4Groups a b (r16Elem g r) = r16Elem g r :=
  (show ∀ a₀ b₀ g₀ r₀ : Fin 4, g₀ ≠ a₀ → g₀ ≠ b₀ →
    swapT4GroupsFn a₀ b₀ (r16Elem g₀ r₀) = r16Elem g₀ r₀ by decide) a b g r ha hb
private lemma swapHalf_r16Elem (g r : Fin 4) :
    swapHalf (r16Elem g r) = r16Elem ⟨(g.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩ r :=
  (show ∀ g₀ r₀ : Fin 4, swapHalf (r16Elem g₀ r₀) =
    r16Elem ⟨(g₀.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩ r₀ by decide) g r
private lemma runOpeningPerm_cstep_disj (lt : Fin 16 → Fin 16 → Bool) :
    ∀ (steps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16))) (σ : Equiv.Perm (Fin 16))
      (x : Fin 16), (∀ s ∈ steps, s.2.2 x = x) → runOpeningPerm lt steps σ x = σ x
  | [], σ, _, _ => rfl
  | (i, j, τ) :: rest, σ, x, hx => by
    rw [runOpeningPerm_cons, runOpeningPerm_cstep_disj lt rest _ x
      (fun t ht ↦ hx t (List.mem_cons_of_mem _ ht)),
      step_disj_fix σ i j τ (hx _ List.mem_cons_self)]
private lemma runOpeningPerm_pairSteps (e : Fin 16 ≃ Fin 16) :
    let lt : Fin 16 → Fin 16 → Bool := fun x y ↦ decide (e.symm x < e.symm y)
    let σ₁ := runOpeningPerm lt pairSteps 1
    ∀ g : Fin 4, e.symm (σ₁ (r16Elem g 0)) ≤ e.symm (σ₁ (r16Elem g 1)) ∧
      e.symm (σ₁ (r16Elem g 2)) ≤ e.symm (σ₁ (r16Elem g 3)) := by
  intro lt σ₁
  have hdisj : ∀ (steps : List (Fin 16 × Fin 16 × Equiv.Perm (Fin 16))) (σ₀ : Equiv.Perm (Fin 16)),
      steps.Nodup → (∀ s ∈ steps, s.2.2 = Equiv.swap s.1 s.2.1 ∧ s.1 ≠ s.2.1) →
      (∀ s₁ ∈ steps, ∀ s₂ ∈ steps, s₁ ≠ s₂ →
        s₁.1 ≠ s₂.1 ∧ s₁.1 ≠ s₂.2.1 ∧ s₁.2.1 ≠ s₂.1 ∧ s₁.2.1 ≠ s₂.2.1) →
      ∀ s ∈ steps, e.symm (runOpeningPerm lt steps σ₀ s.1) ≤
        e.symm (runOpeningPerm lt steps σ₀ s.2.1) := by
    intro steps
    induction steps with
    | nil => intro _ _ _ _ _ hs; nomatch hs
    | cons a rest ih =>
      intro σ₀ hnd hsw hdisj s hs
      have ha_nd : a ∉ rest := (List.nodup_cons.mp hnd).1
      have ha_sw := hsw a List.mem_cons_self
      rcases List.mem_cons.mp hs with rfl | hs_rest
      · have hfix : ∀ x ∈ ([s.1, s.2.1] : List (Fin 16)), ∀ t ∈ rest, t.2.2 x = x := by
          intro x hx t ht
          have hd := hdisj t (List.mem_cons_of_mem _ ht) s List.mem_cons_self
            fun heq ↦ ha_nd (heq ▸ ht)
          rw [(hsw t (List.mem_cons_of_mem _ ht)).1]
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact Equiv.swap_apply_of_ne_of_ne hd.1.symm hd.2.2.1.symm
          · rcases List.mem_singleton.mp hx2 with rfl
            exact Equiv.swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.symm
        rw [runOpeningPerm_cons, runOpeningPerm_cstep_disj lt rest _ s.1
            (hfix s.1 List.mem_cons_self), runOpeningPerm_cstep_disj lt rest _ s.2.1
            (hfix s.2.1 (by simp)), ha_sw.1]
        exact step_lt_of_apply σ₀ (Equiv.swap_apply_left s.1 s.2.1)
          (Equiv.swap_apply_right s.1 s.2.1)
      · rw [runOpeningPerm_cons]
        exact ih (cstep lt a.1 a.2.1 a.2.2 σ₀) (List.nodup_cons.mp hnd).2
          (fun t ht ↦ hsw t (List.mem_cons_of_mem _ ht))
          (fun t₁ ht₁ t₂ ht₂ hne ↦ hdisj t₁ (List.mem_cons_of_mem _ ht₁)
            t₂ (List.mem_cons_of_mem _ ht₂) hne) s hs_rest
  have hp := hdisj pairSteps 1 (by decide) (fun s hs ↦ by fin_cases hs <;> exact ⟨rfl, by decide⟩)
    (fun s₁ hs₁ s₂ hs₂ hne ↦ by
      fin_cases hs₁ <;> fin_cases hs₂ <;> first | exact (hne rfl).elim | decide)
  intro g; fin_cases g
  · exact ⟨hp (0, 1, Equiv.swap 0 1) (by simp [pairSteps]),
      hp (2, 3, Equiv.swap 2 3) (by simp [pairSteps])⟩
  · exact ⟨hp (4, 5, Equiv.swap 4 5) (by simp [pairSteps]),
      hp (6, 7, Equiv.swap 6 7) (by simp [pairSteps])⟩
  · exact ⟨hp (8, 9, Equiv.swap 8 9) (by simp [pairSteps]),
      hp (10, 11, Equiv.swap 10 11) (by simp [pairSteps])⟩
  · exact ⟨hp (12, 13, Equiv.swap 12 13) (by simp [pairSteps]),
      hp (14, 15, Equiv.swap 14 15) (by simp [pairSteps])⟩
private def T4Ordered (f : Fin 16 → Fin 16) (σ : Equiv.Perm (Fin 16)) (g : Fin 4) : Prop :=
  f (σ (r16Elem g 0)) ≤ f (σ (r16Elem g 1)) ∧ f (σ (r16Elem g 0)) ≤ f (σ (r16Elem g 2)) ∧
  f (σ (r16Elem g 2)) ≤ f (σ (r16Elem g 3))
private lemma runOpeningPerm_groupFinalSteps (e : Fin 16 ≃ Fin 16) :
    let lt : Fin 16 → Fin 16 → Bool := fun x y ↦ decide (e.symm x < e.symm y)
    let σ₂ := runOpeningPerm lt groupFinalSteps (runOpeningPerm lt pairSteps 1)
    ∀ g : Fin 4, T4Ordered e.symm σ₂ g := by
  intro lt σ₂ g; set σ₁ := runOpeningPerm lt pairSteps 1
  let stepG (k : Fin 4) (σ : Equiv.Perm (Fin 16)) :=
    cstep lt (r16Elem k 0) (r16Elem k 2) (swapT4Pair k) σ
  have hσ₂ : σ₂ = stepG 3 (stepG 2 (stepG 1 (stepG 0 σ₁))) := rfl
  have hstep_ok (k : Fin 4) (σ : Equiv.Perm (Fin 16))
      (hp : e.symm (σ (r16Elem k 0)) ≤ e.symm (σ (r16Elem k 1)) ∧
        e.symm (σ (r16Elem k 2)) ≤ e.symm (σ (r16Elem k 3))) : T4Ordered e.symm (stepG k σ) k := by
    by_cases h : lt (σ (r16Elem k 0)) (σ (r16Elem k 2))
    · simp only [T4Ordered, stepG, cstep, h, ↓reduceIte]
      exact ⟨hp.1, (by simp only [lt, decide_eq_true_eq] at h; exact h.le), hp.2⟩
    · simp only [T4Ordered, stepG, cstep, h, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
        swapT4Pair_apply]
      exact ⟨hp.2, (by simp only [lt, decide_eq_true_eq, not_lt] at h; exact h), hp.1⟩
  have hfixG (k g' : Fin 4) (hne : g' ≠ k) (σ : Equiv.Perm (Fin 16)) (r : Fin 4) :
      stepG k σ (r16Elem g' r) = σ (r16Elem g' r) :=
    step_disj_fix σ (r16Elem k 0) (r16Elem k 2) (swapT4Pair k) (swapT4Pair_other hne r)
  have hT4_fix (k g' : Fin 4) (hne : g' ≠ k) (σ : Equiv.Perm (Fin 16))
      (ht : T4Ordered e.symm σ g') : T4Ordered e.symm (stepG k σ) g' := by
    simpa only [T4Ordered, hfixG k g' hne] using ht
  have hp := runOpeningPerm_pairSteps e
  have ht0 := hstep_ok 0 σ₁ (hp 0)
  have ht1 := hstep_ok 1 (stepG 0 σ₁) (by simp only [hfixG 0 1 (by decide)]; exact hp 1)
  have ht2 := hstep_ok 2 (stepG 1 (stepG 0 σ₁))
    (by simp only [hfixG 1 2 (by decide), hfixG 0 2 (by decide)]; exact hp 2)
  have ht3 := hstep_ok 3 (stepG 2 (stepG 1 (stepG 0 σ₁)))
    (by simp only [hfixG 2 3 (by decide), hfixG 1 3 (by decide), hfixG 0 3 (by decide)]; exact hp 3)
  rw [hσ₂]; fin_cases g
  · exact hT4_fix 3 0 (by decide) _ (hT4_fix 2 0 (by decide) _ (hT4_fix 1 0 (by decide) _ ht0))
  · exact hT4_fix 3 1 (by decide) _ (hT4_fix 2 1 (by decide) _ ht1)
  · exact hT4_fix 3 2 (by decide) _ ht2
  · exact ht3
private def R16StepRel (u v : Fin 16) : Prop :=
  u = v ∨
  (∃ g : Fin 4, (u = r16Elem g 0 ∧ (v = r16Elem g 1 ∨ v = r16Elem g 2)) ∨
    (u = r16Elem g 2 ∧ v = r16Elem g 3)) ∨
  (u = r16Elem 0 2 ∧ (v = r16Elem 1 2 ∨ v = r16Elem 2 2)) ∨
  (u = r16Elem 2 2 ∧ v = r16Elem 3 2)
private def r16StepBool (u v : Fin 16) : Bool :=
  (u == v) ||
  let gu := u.1 / 4; let ru := u.1 % 4; let gv := v.1 / 4; let rv := v.1 % 4
  (gu == gv && ((ru == 0 && (rv == 1 || rv == 2)) || (ru == 2 && rv == 3))) ||
  (u.1 == 2 && (v.1 == 6 || v.1 == 10)) || (u.1 == 10 && v.1 == 14)
private def hop1Fn (u v : Fin 16) : Fin 16 :=
  if h : u.1 % 4 == 0 && (u.1 / 4 != v.1 / 4 || v.1 % 4 == 3) then
    ⟨u.1 + 2, by simp only [Bool.and_eq_true, beq_iff_eq] at h; omega⟩ else u
private def hop2Fn (u v : Fin 16) : Fin 16 :=
  let a := hop1Fn u v; if a.1 == 2 && v.1 / 4 == 3 then 10 else a
private def hop3Fn (u v : Fin 16) : Fin 16 :=
  if h : u.1 / 4 != v.1 / 4 && v.1 % 4 == 3 then
    ⟨v.1 - 1, by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h; omega⟩ else v
private lemma r16Step_of_bool {u v : Fin 16} (h : r16StepBool u v = true) : R16StepRel u v := by
  dsimp only [r16StepBool] at h
  rcases Bool.or_eq_true _ _ |>.mp h with huv | hrest
  · exact Or.inl (beq_iff_eq.mp huv)
  · rcases Bool.or_eq_true _ _ |>.mp hrest with h1 | h4
    · rcases Bool.or_eq_true _ _ |>.mp h1 with hsame | h3
      · rcases Bool.and_eq_true _ _ |>.mp hsame with ⟨hg, hru⟩
        have hge : u.1 / 4 = v.1 / 4 := beq_iff_eq.mp hg
        refine Or.inr (Or.inl ⟨⟨u.1 / 4, by omega⟩, ?_⟩)
        rcases Bool.or_eq_true _ _ |>.mp hru with ha | hb
        · rcases Bool.and_eq_true _ _ |>.mp ha with ⟨hu0, hv12⟩
          have hu0' := beq_iff_eq.mp hu0
          refine Or.inl ⟨by ext; dsimp [r16Elem]; omega, ?_⟩
          rcases Bool.or_eq_true _ _ |>.mp hv12 with hv1 | hv2
          · exact Or.inl (by ext; dsimp [r16Elem]; have := beq_iff_eq.mp hv1; omega)
          · exact Or.inr (by ext; dsimp [r16Elem]; have := beq_iff_eq.mp hv2; omega)
        · rcases Bool.and_eq_true _ _ |>.mp hb with ⟨hu2, hv3⟩
          have hu2' := beq_iff_eq.mp hu2; have hv3' := beq_iff_eq.mp hv3
          exact Or.inr ⟨by ext; dsimp [r16Elem]; omega, by ext; dsimp [r16Elem]; omega⟩
      · rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨hu2, hv610⟩
        refine Or.inr (Or.inr (Or.inl ⟨by ext; exact beq_iff_eq.mp hu2, ?_⟩))
        rcases Bool.or_eq_true _ _ |>.mp hv610 with hv6 | hv10
        · exact Or.inl (by ext; exact beq_iff_eq.mp hv6)
        · exact Or.inr (by ext; exact beq_iff_eq.mp hv10)
    · rcases Bool.and_eq_true _ _ |>.mp h4 with ⟨hu10, hv14⟩
      exact Or.inr (Or.inr (Or.inr ⟨by ext; exact beq_iff_eq.mp hu10,
        by ext; exact beq_iff_eq.mp hv14⟩))
private lemma r16Step_factor (u v : Fin 16) (huv : posetR16.le u v) :
    ∃ a b c : Fin 16, R16StepRel u a ∧ R16StepRel a b ∧ R16StepRel b c ∧ R16StepRel c v := by
  have hdec : ∀ u₀ v₀ : Fin 16, leR16B u₀ v₀ = true →
      r16StepBool u₀ (hop1Fn u₀ v₀) = true ∧ r16StepBool (hop1Fn u₀ v₀) (hop2Fn u₀ v₀) = true ∧
      r16StepBool (hop2Fn u₀ v₀) (hop3Fn u₀ v₀) = true ∧
      r16StepBool (hop3Fn u₀ v₀) v₀ = true := by decide
  obtain ⟨h1, h2, h3, h4⟩ := hdec u v huv
  exact ⟨hop1Fn u v, hop2Fn u v, hop3Fn u v,
    r16Step_of_bool h1, r16Step_of_bool h2, r16Step_of_bool h3, r16Step_of_bool h4⟩
/-- On every bijection `e : Fin 16 ≃ Fin 16`, executing the 15-comparison runner-up opening yields
a permutation `σ = runOpeningPerm lt openingSteps 1` realizing `posetR16` inside `e`: whenever
`posetR16.le u v`, we have `e.symm (σ u) ≤ e.symm (σ v)`. -/
theorem runnerUpOpening_preserves_R16 (e : Fin 16 ≃ Fin 16) :
    let lt : Fin 16 → Fin 16 → Bool := fun x y ↦ decide (e.symm x < e.symm y)
    let σ := runOpeningPerm lt openingSteps 1
    ∀ u v : Fin 16, posetR16.le u v → e.symm (σ u) ≤ e.symm (σ v) := by
  intro lt σ
  let σ₁ := runOpeningPerm lt pairSteps 1; let σ₂ := runOpeningPerm lt groupFinalSteps σ₁
  let σ₃ := runOpeningPerm lt runnerUpHalfSteps σ₂
  have hσ_eq : σ = runOpeningPerm lt runnerUpFinalSteps σ₃ := by
    simp only [σ, σ₃, σ₂, σ₁, openingSteps, runOpeningPerm_append]
  let stepR8 (a b : Fin 4) (σ₀ : Equiv.Perm (Fin 16)) :=
    cstep lt (r16Elem a 2) (r16Elem b 2) (swapT4Groups a b) σ₀
  have hσ₃ : σ₃ = stepR8 2 3 (stepR8 0 1 σ₂) := rfl
  have hstepR8_t4 (a b : Fin 4) (σ₀ : Equiv.Perm (Fin 16))
      (ht : ∀ g : Fin 4, T4Ordered e.symm σ₀ g) (g : Fin 4) :
      T4Ordered e.symm (stepR8 a b σ₀) g := by
    by_cases h : lt (σ₀ (r16Elem a 2)) (σ₀ (r16Elem b 2))
    · simp only [stepR8, cstep, h, ↓reduceIte]; exact ht g
    · simp only [stepR8, cstep, h, Bool.false_eq_true, ↓reduceIte, T4Ordered, Equiv.trans_apply]
      by_cases hga : g = a
      · subst hga; simp only [swapT4Groups_apply_left]; exact ht b
      · by_cases hgb : g = b
        · subst hgb; simp only [swapT4Groups_apply_right]; exact ht a
        · simp only [swapT4Groups_other hga hgb]; exact ht g
  have hstepR8_lt (a b : Fin 4) (σ₀ : Equiv.Perm (Fin 16)) :
      e.symm (stepR8 a b σ₀ (r16Elem a 2)) ≤ e.symm (stepR8 a b σ₀ (r16Elem b 2)) :=
    step_lt_of_apply σ₀ (swapT4Groups_apply_left a b 2) (swapT4Groups_apply_right a b 2)
  have ht₃ : ∀ g : Fin 4, T4Ordered e.symm σ₃ g := by
    rw [hσ₃]; exact hstepR8_t4 2 3 _ (hstepR8_t4 0 1 σ₂ (runOpeningPerm_groupFinalSteps e))
  have hr01_3 : e.symm (σ₃ (r16Elem 0 2)) ≤ e.symm (σ₃ (r16Elem 1 2)) := by
    have h0 := step_disj_fix (lt := lt) (stepR8 0 1 σ₂) (r16Elem 2 2) (r16Elem 3 2)
      (swapT4Groups 2 3) (swapT4Groups_other (by decide) (by decide) (g := 0) 2)
    have h1 := step_disj_fix (lt := lt) (stepR8 0 1 σ₂) (r16Elem 2 2) (r16Elem 3 2)
      (swapT4Groups 2 3) (swapT4Groups_other (by decide) (by decide) (g := 1) 2)
    rw [hσ₃]
    change e.symm (stepR8 2 3 (stepR8 0 1 σ₂) (r16Elem 0 2)) ≤
      e.symm (stepR8 2 3 (stepR8 0 1 σ₂) (r16Elem 1 2))
    dsimp only [stepR8] at h0 h1 ⊢; rw [h0, h1]; exact hstepR8_lt 0 1 σ₂
  have hr23_3 : e.symm (σ₃ (r16Elem 2 2)) ≤ e.symm (σ₃ (r16Elem 3 2)) := by
    rw [hσ₃]; exact hstepR8_lt 2 3 _
  have ht : ∀ g : Fin 4, T4Ordered e.symm σ g := by
    rw [hσ_eq, runnerUpFinalSteps, runOpeningPerm_cons, runOpeningPerm]
    change ∀ g : Fin 4, T4Ordered e.symm (cstep lt (r16Elem 0 2) (r16Elem 2 2) swapHalf σ₃) g
    by_cases h : lt (σ₃ (r16Elem 0 2)) (σ₃ (r16Elem 2 2))
    · simp only [cstep, h, ↓reduceIte]; exact ht₃
    · simp only [cstep, h, Bool.false_eq_true, ↓reduceIte]
      intro g; simp only [T4Ordered, Equiv.trans_apply, swapHalf_r16Elem]
      exact ht₃ ⟨(g.1 + 2) % 4, Nat.mod_lt _ (by omega)⟩
  have hru : e.symm (σ (r16Elem 0 2)) ≤ e.symm (σ (r16Elem 1 2)) ∧
      e.symm (σ (r16Elem 0 2)) ≤ e.symm (σ (r16Elem 2 2)) ∧
      e.symm (σ (r16Elem 2 2)) ≤ e.symm (σ (r16Elem 3 2)) := by
    rw [hσ_eq, runnerUpFinalSteps, runOpeningPerm_cons, runOpeningPerm]
    change e.symm ((cstep lt 2 10 swapHalf σ₃) (r16Elem 0 2)) ≤
        e.symm ((cstep lt 2 10 swapHalf σ₃) (r16Elem 1 2)) ∧
      e.symm ((cstep lt 2 10 swapHalf σ₃) (r16Elem 0 2)) ≤
        e.symm ((cstep lt 2 10 swapHalf σ₃) (r16Elem 2 2)) ∧
      e.symm ((cstep lt 2 10 swapHalf σ₃) (r16Elem 2 2)) ≤
        e.symm ((cstep lt 2 10 swapHalf σ₃) (r16Elem 3 2))
    by_cases h : lt (σ₃ 2) (σ₃ 10)
    · simp only [cstep, h, ↓reduceIte]
      exact ⟨hr01_3, (by simp only [lt, decide_eq_true_eq] at h; exact h.le), hr23_3⟩
    · simp only [cstep, h, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply, swapHalf_r16Elem]
      exact ⟨hr23_3, (by simp only [lt, decide_eq_true_eq, not_lt] at h; exact h), hr01_3⟩
  have hstep_le : ∀ x y : Fin 16, R16StepRel x y → e.symm (σ x) ≤ e.symm (σ y) := by
    intro x y hxy
    rcases hxy with rfl | ⟨g, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    exacts [le_rfl, (ht g).1, (ht g).2.1, (ht g).2.2, hru.1, hru.2.1, hru.2.2]
  intro u v huv; obtain ⟨a, b, c, h1, h2, h3, h4⟩ := r16Step_factor u v huv
  exact ((hstep_le u a h1).trans (hstep_le a b h2)).trans
    ((hstep_le b c h3).trans (hstep_le c v h4))
/-- **15-comparison runner-up opening complexity bound**: $V_i(16) \le 15 + V_i(R_{16})$ for
$1 \le i \le 16$. -/
theorem selectionComplexity_16_le_opening {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 16) :
    selectionComplexity 16 i ≤ 15 + posetSelectionComplexity posetR16 i := by
  have hc16 : Fintype.card (Fin 16) = 16 := Fintype.card_fin 16
  obtain ⟨T_R16, hsel, hd⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity posetR16
    hi1 (by omega)
  let T_full : ComparisonTree (Fin 16) := runnerUpOpeningTree fun σ ↦ T_R16.map σ
  rw [selectionComplexity_def, posetSelectionComplexity_le_iff_hasWorstCostLe hi1 (by omega)]
  refine ⟨T_full, ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, by omega⟩, fun e _ ↦ ?_⟩,
    fun e _ ↦ ?_⟩
  · let lt : Fin 16 → Fin 16 → Bool := fun x y ↦ decide (e.symm x < e.symm y)
    let σ := runOpeningPerm lt openingSteps 1
    let e' : Fin (Fintype.card (Fin 16)) ≃ Fin 16 := e.trans σ.symm
    have he' : @Equiv.IsLinearExtension _ _ _ posetR16.toLE e' := fun j k hjk ↦ by
      have hle := runnerUpOpening_preserves_R16 e (e' j) (e' k) hjk
      have hj : σ (e' j) = e j := by simp [e', σ]
      have hk : σ (e' k) = e k := by simp [e', σ]
      change e.symm (σ (e' j)) ≤ e.symm (σ (e' k)) at hle
      rw [hj, hk] at hle; simpa only [Equiv.symm_apply_apply] using hle
    have hlt_eq : (fun x y : Fin 16 ↦ lt (σ x) (σ y)) =
        fun x y ↦ decide (e'.symm x < e'.symm y) := by
      funext x y; exact decide_eq_decide.mpr (by simp [e', σ])
    obtain ⟨hev_pre, _⟩ := buildPrefixTree_eval_and_cost lt openingSteps 1 fun τ ↦ T_R16.map τ
    change T_full.eval lt = e ⟨i - 1, _⟩; dsimp only [T_full]
    rw [runnerUpOpeningTree_def, hev_pre, ComparisonTree.eval_map, hlt_eq, hsel.eval_eq e' he']
    change σ (e' ⟨i - 1, _⟩) = e ⟨i - 1, _⟩; simp [e', σ]
  · let lt : Fin 16 → Fin 16 → Bool := fun x y ↦ decide (e.symm x < e.symm y)
    obtain ⟨_, hcost_pre⟩ := buildPrefixTree_eval_and_cost lt openingSteps 1 fun τ ↦ T_R16.map τ
    change T_full.pathCost lt ≤ _; dsimp only [T_full]
    rw [runnerUpOpeningTree_def, hcost_pre, length_openingSteps, ComparisonTree.pathCost_map]
    exact Nat.add_le_add_left ((ComparisonTree.pathCost_le_depth T_R16 _).trans hd.le) 15
end RunnerUpOpening
section EndgameReductions
lemma r16_incomp_rB_bC : Incomparable posetR16 (r16Elem 1 2) (r16Elem 2 1) := by
  refine ⟨?_, ?_⟩ <;> simp [posetR16_le_iff, leR16B, leT4B]
/-- Partial order $R_{16} + (r_B < b_C)$ after the 16th comparison $r_B < b_C$ in Figure 1(c). -/
@[instance_reducible]
def posetR16_branch16Lt : PartialOrder (Fin 16) := addComparison posetR16 r16_incomp_rB_bC.2
private def lt16LtB (u v : Fin 16) : Bool :=
  (leR16B u v || (leR16B u (r16Elem 1 2) && leR16B (r16Elem 2 1) v)) &&
  !(leR16B v u || (leR16B v (r16Elem 1 2) && leR16B (r16Elem 2 1) u))
private lemma branch16Lt_lt_iff_lt16LtB (u v : Fin 16) :
    posetR16_branch16Lt.lt u v ↔ lt16LtB u v = true := by
  change (posetR16.le u v ∨ posetR16.le u (r16Elem 1 2) ∧ posetR16.le (r16Elem 2 1) v) ∧
      ¬ (posetR16.le v u ∨ posetR16.le v (r16Elem 1 2) ∧ posetR16.le (r16Elem 2 1) u) ↔ _
  simp only [posetR16_le_iff, lt16LtB, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, Bool.eq_false_iff, ne_eq]
private lemma card_subtype_ne_fin {α : Type*} [Fintype α] (z : α) [Fintype {x : α // x ≠ z}] :
    Fintype.card {x : α // x ≠ z} = Fintype.card α - 1 := by
  rw [← Nat.card_eq_fintype_card, Order.natCard_subtype_ne, Nat.card_eq_fintype_card]
private lemma card_filter_lt_eq_ncard {α : Type*} [Fintype α] (P : PartialOrder α)
    (pB : α → α → Bool) (hp : ∀ x y, P.lt x y ↔ pB x y = true) (z : α) (k : ℕ)
    (h : k ≤ (Finset.univ.filter fun x : α ↦ pB x z = true).card) :
    k ≤ {x : α | P.lt x z}.ncard := by
  classical rwa [Set.ncard_eq_toFinset_card,
    show {x : α | P.lt x z}.toFinite.toFinset = Finset.univ.filter fun x : α ↦ pB x z = true by
      ext; simp [hp]]
private lemma card_filter_gt_eq_ncard {α : Type*} [Fintype α] (P : PartialOrder α)
    (pB : α → α → Bool) (hp : ∀ x y, P.lt x y ↔ pB x y = true) (z : α) (k : ℕ)
    (h : k ≤ (Finset.univ.filter fun x : α ↦ pB z x = true).card) :
    k ≤ {x : α | P.lt z x}.ncard := by
  classical rwa [Set.ncard_eq_toFinset_card,
    show {x : α | P.lt z x}.toFinite.toFinset = Finset.univ.filter fun x : α ↦ pB z x = true by
      ext; simp [hp]]
/-- Left branch of the 16th comparison ($r_B < b_C$, Figure 1(c)): $w_A$ has 10 strict
successors, so deleting $w_A$ reduces $(16, 7)$ to $(15, 6)$. -/
theorem branch16Lt_too_small :
    let P16 := posetR16_branch16Lt
    Fintype.card {x : Fin 16 // x ≠ r16Elem 0 0} = 15 ∧
      posetSelectionComplexity P16 7 =
        posetSelectionComplexity (subposetNe P16 (r16Elem 0 0)) 6 := by
  intro P16
  have hcard : Fintype.card {x : Fin 16 // x ≠ r16Elem 0 0} = 15 := by
    rw [card_subtype_ne_fin, Fintype.card_fin]
  have hsucc : 16 - 7 + 1 ≤ {x : Fin 16 | P16.lt (r16Elem 0 0) x}.ncard :=
    card_filter_gt_eq_ncard P16 lt16LtB branch16Lt_lt_iff_lt16LtB (r16Elem 0 0) 10 (by decide)
  exact ⟨hcard, (posetSelectionComplexity_subposet_of_too_small P16 (z := r16Elem 0 0)
    (i := 7) (by omega) (by simp) (by simpa using hsucc)).2⟩
lemma branch16Lt_sub_incomp_bB_rC :
    let P15 := subposetNe posetR16_branch16Lt (r16Elem 0 0)
    Incomparable P15 ⟨r16Elem 1 1, by decide⟩ ⟨r16Elem 2 2, by decide⟩ := by
  refine ⟨?_, ?_⟩ <;> simp [addComparison_le_iff, leR16B, leT4B]
/-- 15-element poset after dropping $w_A$ in the $r_B < b_C$ branch and adding $b_B < r_C$. -/
@[instance_reducible]
def posetR16_branch17LL : PartialOrder {x : Fin 16 // x ≠ r16Elem 0 0} :=
  addComparison (subposetNe posetR16_branch16Lt (r16Elem 0 0)) branch16Lt_sub_incomp_bB_rC.2
private def le16LtB (u v : Fin 16) : Bool :=
  leR16B u v || (leR16B u (r16Elem 1 2) && leR16B (r16Elem 2 1) v)
private def lt17LLB (u v : Fin 16) : Bool :=
  (le16LtB u v || (le16LtB u (r16Elem 1 1) && le16LtB (r16Elem 2 2) v)) &&
  !(le16LtB v u || (le16LtB v (r16Elem 1 1) && le16LtB (r16Elem 2 2) u))
private lemma branch17LL_lt_iff_lt17LLB (u v : {x : Fin 16 // x ≠ r16Elem 0 0}) :
    posetR16_branch17LL.lt u v ↔ lt17LLB u.1 v.1 = true := by
  change ((posetR16_branch16Lt.le u.1 v.1 ∨
      posetR16_branch16Lt.le u.1 (r16Elem 1 1) ∧ posetR16_branch16Lt.le (r16Elem 2 2) v.1) ∧
    ¬ (posetR16_branch16Lt.le v.1 u.1 ∨
      posetR16_branch16Lt.le v.1 (r16Elem 1 1) ∧ posetR16_branch16Lt.le (r16Elem 2 2) u.1)) ↔ _
  simp only [addComparison_le_iff, posetR16_le_iff, le16LtB, lt17LLB, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, Bool.eq_false_iff, ne_eq]
private lemma card_fin16_pred_le_ncard {α : Type*} [Fintype α] (P : PartialOrder α)
    (toFin : α → Fin 16) (pB : Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b, P.lt a b ↔ pB (toFin a) (toFin b) = true) (z : α) (k : ℕ)
    (h : k ≤ (Finset.univ.filter fun a : α ↦ pB (toFin a) (toFin z) = true).card) :
    k ≤ {u : α | P.lt u z}.ncard := by
  classical rwa [Set.ncard_eq_toFinset_card,
    show {u : α | P.lt u z}.toFinite.toFinset =
      Finset.univ.filter fun a : α ↦ pB (toFin a) (toFin z) = true by ext; simp [hp]]
/-- Left-left branch of comparison 17 ($b_B < r_C$ after $r_B < b_C$ and dropping $w_A$, Figure
1(c)): discarding $r_D$ and $d_D$ sequentially reduces $(15, 6)$ to $(13, 6)$. -/
theorem branch17LL_too_large :
    let P17 := posetR16_branch17LL
    let rD : {x : Fin 16 // x ≠ r16Elem 0 0} := ⟨r16Elem 3 2, by decide⟩
    let dD : {x : Fin 16 // x ≠ r16Elem 0 0} := ⟨r16Elem 3 3, by decide⟩
    let dD' : {u : {x : Fin 16 // x ≠ r16Elem 0 0} // u ≠ rD} := ⟨dD, by decide⟩
    Fintype.card {u : {x : Fin 16 // x ≠ r16Elem 0 0} // u ≠ rD} = 14 ∧
      Fintype.card {v : {u : {x : Fin 16 // x ≠ r16Elem 0 0} // u ≠ rD} // v ≠ dD'} = 13 ∧
      posetSelectionComplexity P17 6 =
        posetSelectionComplexity (subposetNe (subposetNe P17 rD) dD') 6 := by
  intro P17 rD dD dD'
  have hc15 := branch16Lt_too_small.1
  have hc14 : Fintype.card {u : {x : Fin 16 // x ≠ r16Elem 0 0} // u ≠ rD} = 14 := by
    rw [card_subtype_ne_fin, hc15]
  have hc13 :
      Fintype.card {v : {u : {x : Fin 16 // x ≠ r16Elem 0 0} // u ≠ rD} // v ≠ dD'} = 13 := by
    rw [card_subtype_ne_fin, hc14]
  have hrD_pred : 6 ≤ {u : {x : Fin 16 // x ≠ r16Elem 0 0} | P17.lt u rD}.ncard :=
    card_fin16_pred_le_ncard P17 Subtype.val lt17LLB branch17LL_lt_iff_lt17LLB rD 6 (by decide)
  have h1 := (posetSelectionComplexity_subposet_of_too_large P17 (z := rD) (i := 6)
    (by omega) (by omega) hrD_pred).2
  have hdD_pred : 6 ≤ {v : {u : {x : Fin 16 // x ≠ r16Elem 0 0} // u ≠ rD} |
      (subposetNe P17 rD).lt v dD'}.ncard :=
    card_fin16_pred_le_ncard (subposetNe P17 rD) (fun v ↦ v.1.1) lt17LLB
      (fun a b ↦ branch17LL_lt_iff_lt17LLB a.1 b.1) dD' 6 (by decide)
  have h2 := (posetSelectionComplexity_subposet_of_too_large (subposetNe P17 rD) (z := dD')
    (i := 6) (by omega) (by omega) hdD_pred).2
  exact ⟨hc14, hc13, h1.trans h2⟩
lemma branch16Gt_incomp_bA_rC :
    let P16R := addComparison posetR16 r16_incomp_rB_bC.1
    Incomparable P16R (r16Elem 0 1) (r16Elem 2 2) := by
  refine ⟨?_, ?_⟩ <;> simp [addComparison_le_iff, posetR16_le_iff, leR16B, leT4B]
/-- 16-element poset $R_{16} + (b_C < r_B) + (b_A < r_C)$ in the right-left branch of Figure 1(c).
-/
@[instance_reducible]
def posetR16_branch17RL : PartialOrder (Fin 16) :=
  addComparison (addComparison posetR16 r16_incomp_rB_bC.1) branch16Gt_incomp_bA_rC.2
private def le16GtB (u v : Fin 16) : Bool :=
  leR16B u v || (leR16B u (r16Elem 2 1) && leR16B (r16Elem 1 2) v)
private def lt17RLB (u v : Fin 16) : Bool :=
  (le16GtB u v || (le16GtB u (r16Elem 0 1) && le16GtB (r16Elem 2 2) v)) &&
  !(le16GtB v u || (le16GtB v (r16Elem 0 1) && le16GtB (r16Elem 2 2) u))
private lemma branch17RL_lt_iff_lt17RLB (u v : Fin 16) :
    posetR16_branch17RL.lt u v ↔ lt17RLB u v = true := by
  change (((addComparison posetR16 r16_incomp_rB_bC.1).le u v ∨
      (addComparison posetR16 r16_incomp_rB_bC.1).le u (r16Elem 0 1) ∧
      (addComparison posetR16 r16_incomp_rB_bC.1).le (r16Elem 2 2) v) ∧
    ¬ ((addComparison posetR16 r16_incomp_rB_bC.1).le v u ∨
      (addComparison posetR16 r16_incomp_rB_bC.1).le v (r16Elem 0 1) ∧
      (addComparison posetR16 r16_incomp_rB_bC.1).le (r16Elem 2 2) u)) ↔ _
  simp only [addComparison_le_iff, posetR16_le_iff, le16GtB, lt17RLB, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, Bool.eq_false_iff, ne_eq]
/-- Right-left branch of comparison 17 ($b_A < r_C$ after $b_C < r_B$, Figure 1(c)): $d_D$ has 7
strict predecessors, so discarding $d_D$ reduces $(16, 7)$ to $(15, 7)$. -/
theorem branch17RL_too_large :
    let P17 := posetR16_branch17RL
    Fintype.card {x : Fin 16 // x ≠ r16Elem 3 3} = 15 ∧
      posetSelectionComplexity P17 7 =
        posetSelectionComplexity (subposetNe P17 (r16Elem 3 3)) 7 := by
  intro P17
  have hcard : Fintype.card {x : Fin 16 // x ≠ r16Elem 3 3} = 15 := by
    rw [card_subtype_ne_fin, Fintype.card_fin]
  have hpred : 7 ≤ {x : Fin 16 | P17.lt x (r16Elem 3 3)}.ncard :=
    card_filter_lt_eq_ncard P17 lt17RLB branch17RL_lt_iff_lt17RLB (r16Elem 3 3) 7 (by decide)
  exact ⟨hcard, (posetSelectionComplexity_subposet_of_too_large P17 (z := r16Elem 3 3)
    (i := 7) (by omega) (by simp) hpred).2⟩
end EndgameReductions
section Suboptimality
private def isLowerListR16 (L : List (Fin 16)) : Bool :=
  L.all fun v ↦ (List.finRange 16).all fun u ↦ !(leR16B u v) || L.elem u
private def checkWitnessListR16 (k : ℕ) (wits : List (List (Fin 16) × List (Fin 16))) : Bool :=
  (wits.map (fun w ↦ w.1.toFinset)).Nodup &&
  wits.all fun (L, mins) ↦
    L.Nodup && (L.length == k) && isLowerListR16 L && mins.Nodup &&
    mins.all (fun x ↦ !(L.elem x) &&
      (List.finRange 16).all fun y ↦ (L.elem y) || !(leR16B y x) || (y == x)) && !mins.isEmpty
private def fgWitnessSum (wits : List (List (Fin 16) × List (Fin 16))) : ℕ :=
  (wits.map fun (_, mins) ↦ 2 ^ (mins.length - 1)).sum
private lemma fgWeight_R16_ge_of_witnesses {i : ℕ}
    (wits : List (List (Fin 16) × List (Fin 16)))
    (hok : checkWitnessListR16 (i - 1) wits = true) :
    fgWitnessSum wits ≤ fgWeight posetR16 i := by
  classical
  simp only [checkWitnessListR16, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hnodup_set, hok_all⟩
  have hw_nd := List.Nodup.of_map (fun w : List (Fin 16) × List (Fin 16) ↦ w.1.toFinset) hnodup_set
  have hmem_lower : ∀ w ∈ wits, IsSizedDownSet posetR16 (i - 1) (w.1.toFinset : Set (Fin 16)) := by
    intro ⟨L, mins⟩ hw; have h1 := hok_all (L, mins) hw
    simp only [Bool.not_eq_true', beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨⟨⟨hL_nd, hL_len⟩, hL_low⟩, _⟩, _⟩, _⟩
    refine ⟨fun u v huv hv ↦ ?_, ?_⟩
    · simp only [Finset.mem_coe, List.mem_toFinset] at hv ⊢
      simp only [isLowerListR16, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.elem_eq_mem, decide_eq_true_eq] at hL_low
      rcases hL_low u hv v (List.mem_finRange v) with h | h
      · exact (Bool.eq_false_iff.mp h (posetR16_le_iff.mp huv)).elim
      · exact h
    · rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hL_nd, hL_len]
  have hb_ge : ∀ w ∈ wits, w.2.length - 1 ≤ bVal posetR16 (w.1.toFinset : Set (Fin 16)) := by
    intro ⟨L, mins⟩ hw; have h1 := hok_all (L, mins) hw
    simp only [Bool.not_eq_true', beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hmins_nd⟩, hmins_all⟩, _⟩
    have hsub : (mins.toFinset : Set (Fin 16)) ⊆
        {x : Fin 16 | @Minimal (Fin 16) posetR16.toLE (· ∈ (L.toFinset : Set (Fin 16))ᶜ) x} := by
      intro x hx; simp only [Finset.mem_coe, List.mem_toFinset] at hx
      have hmx := hmins_all x hx
      simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true,
        beq_iff_eq] at hmx
      refine ⟨by simpa using hmx.1, fun y hy hyx ↦ ?_⟩
      have hy_not : y ∉ L := by simpa using hy
      rcases hmx.2 y (List.mem_finRange y) with (hyL | hnot_le) | rfl
      · exact (hy_not (by simpa [List.elem_eq_mem] using hyL)).elim
      · exact (Bool.eq_false_iff.mp hnot_le (posetR16_le_iff.mp hyx)).elim
      · exact posetR16.le_refl y
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hmins_nd] at hc
    change mins.length - 1 ≤ bVal posetR16 (L.toFinset : Set (Fin 16)); rw [bVal_def]; omega
  rw [fgWeight_def, fgWitnessSum, ← List.sum_toFinset _ hw_nd]
  let S := {L : Set (Fin 16) | IsSizedDownSet posetR16 (i - 1) L}.toFinite.toFinset
  let key : List (Fin 16) × List (Fin 16) → Set (Fin 16) := fun w ↦ (w.1.toFinset : Set (Fin 16))
  have hkey_inj : ∀ a ∈ wits.toFinset, ∀ b ∈ wits.toFinset, key a = key b → a = b := by
    have hinj : ∀ ls : List (List (Fin 16) × List (Fin 16)), (ls.map fun w ↦ w.1.toFinset).Nodup →
        ∀ a ∈ ls, ∀ b ∈ ls, a.1.toFinset = b.1.toFinset → a = b := by
      intro ls; induction ls with
      | nil => intro _ a ha; nomatch ha
      | cons c cs ih =>
        intro hnd a ha b hb heq
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        exacts [rfl, (hnd.1 ⟨b, hb', heq.symm⟩).elim, (hnd.1 ⟨a, ha', heq⟩).elim,
          ih hnd.2 a ha' b hb' heq]
    exact fun a ha b hb hkey ↦ hinj wits hnodup_set a (List.mem_toFinset.mp ha) b
      (List.mem_toFinset.mp hb) (Finset.coe_inj.mp hkey)
  refine (Finset.sum_le_sum fun w hw ↦
    Nat.pow_le_pow_right (by omega) (hb_ge w (List.mem_toFinset.mp hw))).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun L ↦ 2 ^ bVal posetR16 L)
    (s := wits.toFinset.image key) (t := S) ?_ (fun _ _ _ ↦ Nat.zero_le _)).trans' ?_
  · intro L hL; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hL
    exact (Set.Finite.mem_toFinset _).mpr (hmem_lower w (List.mem_toFinset.mp hw))
  · rw [Finset.sum_image hkey_inj]
private def witsR16_1 : List (List (Fin 16) × List (Fin 16)) := [([], [0, 4, 8, 12])]
private def witsR16_2 : List (List (Fin 16) × List (Fin 16)) :=
  [ ([0], [1, 2, 4, 8, 12]), ([4], [0, 5, 8, 12]),
    ([8], [0, 4, 9, 12]), ([12], [0, 4, 8, 13]) ]
private def witsR16_3 : List (List (Fin 16) × List (Fin 16)) :=
  [ ([0, 1], [2, 4, 8, 12]), ([0, 2], [1, 3, 4, 8, 12]), ([0, 4], [1, 2, 5, 8, 12]),
    ([0, 8], [1, 2, 4, 9, 12]), ([0, 12], [1, 2, 4, 8, 13]), ([4, 5], [0, 8, 12]),
    ([4, 8], [0, 5, 9, 12]), ([4, 12], [0, 5, 8, 13]), ([8, 9], [0, 4, 12]),
    ([8, 12], [0, 4, 9, 13]), ([12, 13], [0, 4, 8]) ]
/-- Lower bound $\mathrm{FG}(R_{16}, 1) \ge 8$ via the empty down-set with 4 minimal elements. -/
theorem fgWeight_R16_ge_1 : 8 ≤ fgWeight posetR16 1 :=
  (by decide : fgWitnessSum witsR16_1 = 8) ▸ fgWeight_R16_ge_of_witnesses witsR16_1 (by decide)
/-- Lower bound $\mathrm{FG}(R_{16}, 2) \ge 40$ via the 4 down-sets of size 1. -/
theorem fgWeight_R16_ge_2 : 40 ≤ fgWeight posetR16 2 :=
  (by decide : fgWitnessSum witsR16_2 = 40) ▸ fgWeight_R16_ge_of_witnesses witsR16_2 (by decide)
/-- Lower bound $\mathrm{FG}(R_{16}, 3) \ge 108$ via the 11 down-sets of size 2. -/
theorem fgWeight_R16_ge_3 : 108 ≤ fgWeight posetR16 3 :=
  (by decide : fgWitnessSum witsR16_3 = 108) ▸ fgWeight_R16_ge_of_witnesses witsR16_3 (by decide)
/-- **Suboptimality of the $R_{16}$ opening for ranks $1, 2, 3$** (Section 4):
$V_i(16) < 15 + \mathrm{LB}(R_{16}, i) \le 15 + V_i(R_{16})$ for $i \in \{1, 2, 3\}$. -/
theorem opening_suboptimal_ranks_1_to_3 :
    (3 ≤ combinedLB posetR16 1 ∧
      selectionComplexity 16 1 < 15 + combinedLB posetR16 1 ∧
      selectionComplexity 16 1 < 15 + posetSelectionComplexity posetR16 1) ∧
    (6 ≤ combinedLB posetR16 2 ∧
      selectionComplexity 16 2 < 15 + combinedLB posetR16 2 ∧
      selectionComplexity 16 2 < 15 + posetSelectionComplexity posetR16 2) ∧
    (7 ≤ combinedLB posetR16 3 ∧
      selectionComplexity 16 3 < 15 + combinedLB posetR16 3 ∧
      selectionComplexity 16 3 < 15 + posetSelectionComplexity posetR16 3) := by
  have hc1 := cor_combined posetR16 (i := 1) (by omega) (by simp)
  have hc2 := cor_combined posetR16 (i := 2) (by omega) (by simp)
  have hc3 := cor_combined posetR16 (i := 3) (by omega) (by simp)
  have hlb1 : 3 ≤ combinedLB posetR16 1 := (show 3 ≤ Nat.clog 2 8 by decide).trans
    ((Nat.clog_mono_right 2 fgWeight_R16_ge_1).trans hc1.2.2.1)
  have hlb2 : 6 ≤ combinedLB posetR16 2 := (show 6 ≤ Nat.clog 2 40 by decide).trans
    ((Nat.clog_mono_right 2 fgWeight_R16_ge_2).trans hc2.2.2.1)
  have hlb3 : 7 ≤ combinedLB posetR16 3 := (show 7 ≤ Nat.clog 2 108 by decide).trans
    ((Nat.clog_mono_right 2 fgWeight_R16_ge_3).trans hc3.2.2.1)
  have hv1 : selectionComplexity 16 1 = 15 := selectionComplexity_one (by omega)
  have hv2 : selectionComplexity 16 2 ≤ 18 := by
    have hhs := selectionComplexity_le_hadianSobel (n := 16) (i := 2) (by omega) (by omega)
    have h4 : Nat.clog 2 (16 + 2 - 2) = 4 := by decide
    rw [h4] at hhs; omega
  have hv3 : selectionComplexity 16 3 ≤ 21 := by
    have hhs := selectionComplexity_le_hadianSobel (n := 16) (i := 3) (by omega) (by omega)
    have h4 : Nat.clog 2 (16 + 2 - 3) = 4 := by decide
    rw [h4] at hhs; omega
  exact ⟨⟨hlb1, by omega, by omega⟩, ⟨hlb2, by omega, by omega⟩, ⟨hlb3, by omega, by omega⟩⟩
end Suboptimality
end Papers.arxiv_2610_18740
