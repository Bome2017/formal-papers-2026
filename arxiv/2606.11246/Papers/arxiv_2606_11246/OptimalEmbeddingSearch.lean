module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Nineteen to the Dozen:
   Embedding the Neo-Riemannian Tonnetz into a Cyclic 19_3 Symmetric Configuration",
   arXiv:2606.11246 (v1), https://arxiv.org/abs/2606.11246v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11246.TonnetzConfigs

import Mathlib.Tactic.Linarith

/-!
# Branch-and-Bound Enumeration of Optimal $D_{222} \hookrightarrow 19_3$ Realizations

Defines the 5-limit Just Intonation pitch map, the 16 anchor triads and 8 wolf triads,
the five explicit realizations `solution1` through `solution5` (Tables 1 and 2 of
Paweł Nurowski's `arXiv:2606.11246v1`), and the branch-and-bound pruning invariants.
-/

@[expose] public section

namespace Papers.arxiv_2606_11246

open SimpleGraph

/-- Decidable Boolean lift of a symmetric binary relation to `Sym2 α`. -/
def sym2Pred {α : Type*} (P : α → α → Prop) (hsymm : ∀ a b, P a b ↔ P b a)
    [∀ a b, Decidable (P a b)] : Sym2 α → Bool :=
  Sym2.lift ⟨fun a b => decide (P a b), fun a b => by simp [hsymm a b]⟩

@[simp]
theorem sym2Pred_mk {α : Type*} (P : α → α → Prop) (hsymm : ∀ a b, P a b ↔ P b a)
    [∀ a b, Decidable (P a b)] (a b : α) :
    (sym2Pred P hsymm s(a, b) = true) ↔ P a b := by
  simp [sym2Pred]

/-! ### Section 3: Just Intonation Subset, Anchors, and Wolf Chords -/

/-- The 12-pitch 5-limit Just Intonation subset $S_{JI} \subset \mathbb{Z}_{19}$. -/
def jiSubset19 : Finset (ZMod 19) :=
  {0, 2, 3, 5, 6, 8, 10, 11, 13, 14, 16, 17}

/-- $S_{JI}$ has cardinality $12$. -/
theorem jiSubset19_card : jiSubset19.card = 12 := by
  decide

/-- The natural 12-TET to 19-TET Just Intonation pitch-class map
$\phi : \mathbb{Z}_{12} \to \mathbb{Z}_{19}$. -/
def jiPitchMap (k : ZMod 12) : ZMod 19 :=
  match (k.val : ℕ) with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 6
  | 5 => 8
  | 6 => 10
  | 7 => 11
  | 8 => 13
  | 9 => 14
  | 10 => 16
  | _ => 17

/-- `jiPitchMap` is injective. -/
theorem jiPitchMap_injective : Function.Injective jiPitchMap := by
  intro a b
  revert a b
  decide

/-- The image of `jiPitchMap` is `jiSubset19`. -/
theorem jiPitchMap_range : Finset.univ.image jiPitchMap = jiSubset19 := by
  decide

/-- Image of a 12-TET triad's pitch classes in $\mathbb{Z}_{19}$ under `jiPitchMap`. -/
def naiveTriadMap (c : ZMod 12 ⊕ ZMod 12) : Finset (ZMod 19) :=
  (triad12Pitches c).image jiPitchMap

/-- Canonical anchor assignment sending each of the 16 undistorted 12-TET triads to its exact
matching $19_3$ vertex, and each of the 8 wolf chords to `none`. -/
def anchorChord19 : ZMod 12 ⊕ ZMod 12 → Option (ZMod 19 ⊕ ZMod 19)
  | Sum.inl k =>
    match (k.val : ℕ) with
    | 0 => some (Sum.inl 0)
    | 1 => some (Sum.inl 2)
    | 3 => some (Sum.inl 5)
    | 5 => some (Sum.inl 8)
    | 6 => some (Sum.inl 10)
    | 7 => some (Sum.inl 11)
    | 8 => some (Sum.inl 13)
    | 10 => some (Sum.inl 16)
    | _ => none
  | Sum.inr k =>
    match (k.val : ℕ) with
    | 0 => some (Sum.inr 0)
    | 2 => some (Sum.inr 3)
    | 3 => some (Sum.inr 5)
    | 4 => some (Sum.inr 6)
    | 5 => some (Sum.inr 8)
    | 7 => some (Sum.inr 11)
    | 9 => some (Sum.inr 14)
    | 10 => some (Sum.inr 16)
    | _ => none

/-- `anchorChord19 c = some v` holds if and only if the 19-TET triad `v` has pitch-class set
equal to `naiveTriadMap c`. -/
theorem anchorChord19_iff_triad19Pitches (c : ZMod 12 ⊕ ZMod 12) (v : ZMod 19 ⊕ ZMod 19) :
    anchorChord19 c = some v ↔ triad19Pitches v = naiveTriadMap c := by
  have hall : ∀ (c : ZMod 12 ⊕ ZMod 12) (v : ZMod 19 ⊕ ZMod 19),
      anchorChord19 c = some v ↔ triad19Pitches v = naiveTriadMap c := by
    decide
  exact hall c v

/-- The finite set of 16 undistorted ("perfect") 12-TET triads locked as anchors. -/
def perfectChords12 : Finset (ZMod 12 ⊕ ZMod 12) :=
  Finset.univ.filter (fun c => (anchorChord19 c).isSome)

/-- The finite set of 8 distorted ("wolf") 12-TET triads requiring topological repair. -/
def wolfChords12 : Finset (ZMod 12 ⊕ ZMod 12) :=
  Finset.univ.filter (fun c => (anchorChord19 c).isNone)

/-- There are exactly $16$ perfect anchor chords in `tonnetz12`. -/
theorem perfectChords12_card : perfectChords12.card = 16 := by
  decide

/-- Exactly $8$ of the $16$ perfect anchor chords are Major triads. -/
theorem perfectChords12_major_card :
    (perfectChords12.filter (fun c => c.isLeft = true)).card = 8 := by
  decide

/-- Exactly $8$ of the $16$ perfect anchor chords are minor triads. -/
theorem perfectChords12_minor_card :
    (perfectChords12.filter (fun c => c.isRight = true)).card = 8 := by
  decide

/-- Explicit enumeration of the 8 wolf chords $\{M^{12}_2, M^{12}_4, M^{12}_9, M^{12}_{11},
m^{12}_1, m^{12}_6, m^{12}_8, m^{12}_{11}\}$. -/
theorem wolfChords12_eq :
    wolfChords12 =
      {Sum.inl 2, Sum.inl 4, Sum.inl 9, Sum.inl 11,
       Sum.inr 1, Sum.inr 6, Sum.inr 8, Sum.inr 11} := by
  decide

/-- There are exactly $8$ wolf chords in `tonnetz12`. -/
theorem wolfChords12_card : wolfChords12.card = 8 := by
  decide

/-- Distinct anchor chords in `tonnetz12` map to distinct vertices of `tonnetz19`. -/
theorem anchorChord19_injective (c₁ c₂ : ZMod 12 ⊕ ZMod 12) (v : ZMod 19 ⊕ ZMod 19)
    (h₁ : anchorChord19 c₁ = some v) (h₂ : anchorChord19 c₂ = some v) : c₁ = c₂ := by
  have hall : ∀ a b : ZMod 12 ⊕ ZMod 12,
      (anchorChord19 a).isSome = true → (anchorChord19 b).isSome = true →
      anchorChord19 a = anchorChord19 b → a = b := by
    decide
  exact hall c₁ c₂ (by simp [h₁]) (by simp [h₂]) (h₁.trans h₂.symm)

/-- Every voice-leading edge of `tonnetz12` between two anchor chords is preserved in
`tonnetz19`. -/
theorem anchor_edges_preserved (c₁ c₂ : ZMod 12 ⊕ ZMod 12) (v₁ v₂ : ZMod 19 ⊕ ZMod 19)
    (h₁ : anchorChord19 c₁ = some v₁) (h₂ : anchorChord19 c₂ = some v₂)
    (hadj : tonnetz12.Adj c₁ c₂) : tonnetz19.Adj v₁ v₂ := by
  have hall : ∀ a b : ZMod 12 ⊕ ZMod 12,
      tonnetz12.Adj a b → (anchorChord19 a).isSome = true → (anchorChord19 b).isSome = true →
      tonnetz19.Adj ((anchorChord19 a).getD (Sum.inl 0)) ((anchorChord19 b).getD (Sum.inl 0)) := by
    decide
  have h := hall c₁ c₂ hadj (by simp [h₁]) (by simp [h₂])
  simpa [h₁, h₂] using h

/-- Exactly $20$ of the $36$ edges of `tonnetz12` join two anchor chords. -/
theorem anchor_edges_count :
    (tonnetz12.edgeFinset.filter (fun e =>
      sym2Pred (fun a b => (anchorChord19 a).isSome ∧ (anchorChord19 b).isSome)
        (fun _ _ => and_comm) e = true)).card = 20 := by
  decide

/-- Compatibility of a vertex injection
$f : \mathbb{Z}_{12} \oplus \mathbb{Z}_{12} \hookrightarrow \mathbb{Z}_{19} \oplus \mathbb{Z}_{19}$
with the 16 rigid anchor chords. -/
def IsAnchorCompatibleEmbed (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) : Prop :=
  ∀ i v, anchorChord19 i = some v → f i = v

/-- Number of edges of `tonnetz12` preserved in `tonnetz19` under an embedding `f`. -/
def preservedEdgesEmbed (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) : ℕ :=
  (tonnetz12.edgeFinset.filter (fun e =>
    sym2Pred (fun u v => tonnetz19.Adj (f u) (f v))
      (fun _ _ => SimpleGraph.adj_comm _ _ _) e = true)).card

/-! ### Section 4 & Theorem 1: The Five Optimal Realizations -/

/-- Helper constructing a vertex embedding from an anchor-locking function `g` with proof of
injectivity. -/
def mkEmbed12To19 (g : ZMod 12 ⊕ ZMod 12 → ZMod 19 ⊕ ZMod 19)
    (hinj : Function.Injective g) : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) where
  toFun := g
  inj' := hinj

/-- Underlying vertex map for the first optimal embedding (`Table 1`, Solution 1). -/
def sol1Fun (c : ZMod 12 ⊕ ZMod 12) : ZMod 19 ⊕ ZMod 19 :=
  match anchorChord19 c with
  | some v => v
  | none =>
    match c with
    | Sum.inl k =>
      match (k.val : ℕ) with
      | 2 => Sum.inl 3
      | 4 => Sum.inl 7
      | 9 => Sum.inl 14
      | 11 => Sum.inl 18
      | _ => Sum.inl 0
    | Sum.inr k =>
      match (k.val : ℕ) with
      | 1 => Sum.inr 2
      | 6 => Sum.inr 9
      | 8 => Sum.inr 13
      | 11 => Sum.inr 17
      | _ => Sum.inl 0

/-- Underlying vertex map for the second optimal embedding (`Table 2`, Solution 2). -/
def sol2Fun (c : ZMod 12 ⊕ ZMod 12) : ZMod 19 ⊕ ZMod 19 :=
  match anchorChord19 c with
  | some v => v
  | none =>
    match c with
    | Sum.inl k =>
      match (k.val : ℕ) with
      | 2 => Sum.inl 3
      | 4 => Sum.inl 7
      | 9 => Sum.inl 15
      | 11 => Sum.inl 18
      | _ => Sum.inl 0
    | Sum.inr k =>
      match (k.val : ℕ) with
      | 1 => Sum.inr 2
      | 6 => Sum.inr 10
      | 8 => Sum.inr 13
      | 11 => Sum.inr 17
      | _ => Sum.inl 0

/-- Underlying vertex map for the third optimal embedding (`Table 2`, Solution 3). -/
def sol3Fun (c : ZMod 12 ⊕ ZMod 12) : ZMod 19 ⊕ ZMod 19 :=
  match anchorChord19 c with
  | some v => v
  | none =>
    match c with
    | Sum.inl k =>
      match (k.val : ℕ) with
      | 2 => Sum.inl 3
      | 4 => Sum.inl 6
      | 9 => Sum.inl 14
      | 11 => Sum.inl 17
      | _ => Sum.inl 0
    | Sum.inr k =>
      match (k.val : ℕ) with
      | 1 => Sum.inr 1
      | 6 => Sum.inr 9
      | 8 => Sum.inr 12
      | 11 => Sum.inr 17
      | _ => Sum.inl 0

/-- Underlying vertex map for the fourth optimal embedding (`Table 2`, Solution 4). -/
def sol4Fun (c : ZMod 12 ⊕ ZMod 12) : ZMod 19 ⊕ ZMod 19 :=
  match anchorChord19 c with
  | some v => v
  | none =>
    match c with
    | Sum.inl k =>
      match (k.val : ℕ) with
      | 2 => Sum.inl 4
      | 4 => Sum.inl 7
      | 9 => Sum.inl 15
      | 11 => Sum.inl 18
      | _ => Sum.inl 0
    | Sum.inr k =>
      match (k.val : ℕ) with
      | 1 => Sum.inr 2
      | 6 => Sum.inr 10
      | 8 => Sum.inr 13
      | 11 => Sum.inr 18
      | _ => Sum.inl 0

/-- Underlying vertex map for the fifth optimal embedding (`Table 2`, Solution 5). -/
def sol5Fun (c : ZMod 12 ⊕ ZMod 12) : ZMod 19 ⊕ ZMod 19 :=
  match anchorChord19 c with
  | some v => v
  | none =>
    match c with
    | Sum.inl k =>
      match (k.val : ℕ) with
      | 2 => Sum.inl 3
      | 4 => Sum.inl 6
      | 9 => Sum.inl 14
      | 11 => Sum.inl 18
      | _ => Sum.inl 0
    | Sum.inr k =>
      match (k.val : ℕ) with
      | 1 => Sum.inr 1
      | 6 => Sum.inr 9
      | 8 => Sum.inr 13
      | 11 => Sum.inr 17
      | _ => Sum.inl 0

/-- Canonical Solution 1 (Table 1 of `arXiv:2606.11246v1`), placing the 8 wolf chords at
$M^{19}_3, M^{19}_7, M^{19}_{14}, M^{19}_{18}, m^{19}_2, m^{19}_9, m^{19}_{13}, m^{19}_{17}$. -/
def solution1 : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) :=
  mkEmbed12To19 sol1Fun (by intro a b; revert a b; decide)

/-- Alternative optimal Solution 2 (Table 2, column 1 of `arXiv:2606.11246v1`). -/
def solution2 : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) :=
  mkEmbed12To19 sol2Fun (by intro a b; revert a b; decide)

/-- Alternative optimal Solution 3 (Table 2, column 2 of `arXiv:2606.11246v1`). -/
def solution3 : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) :=
  mkEmbed12To19 sol3Fun (by intro a b; revert a b; decide)

/-- Alternative optimal Solution 4 (Table 2, column 3 of `arXiv:2606.11246v1`). -/
def solution4 : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) :=
  mkEmbed12To19 sol4Fun (by intro a b; revert a b; decide)

/-- Alternative optimal Solution 5 (Table 2, column 4 of `arXiv:2606.11246v1`). -/
def solution5 : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19) :=
  mkEmbed12To19 sol5Fun (by intro a b; revert a b; decide)

/-- `solution1` locks all 16 anchor chords. -/
theorem solution1_compatible : IsAnchorCompatibleEmbed solution1 := by
  intro i v; revert i v; decide

/-- `solution2` locks all 16 anchor chords. -/
theorem solution2_compatible : IsAnchorCompatibleEmbed solution2 := by
  intro i v; revert i v; decide

/-- `solution3` locks all 16 anchor chords. -/
theorem solution3_compatible : IsAnchorCompatibleEmbed solution3 := by
  intro i v; revert i v; decide

/-- `solution4` locks all 16 anchor chords. -/
theorem solution4_compatible : IsAnchorCompatibleEmbed solution4 := by
  intro i v; revert i v; decide

/-- `solution5` locks all 16 anchor chords. -/
theorem solution5_compatible : IsAnchorCompatibleEmbed solution5 := by
  intro i v; revert i v; decide

/-- `solution1` preserves exactly $32$ edges of `tonnetz12`. -/
theorem solution1_preservedEdges : preservedEdgesEmbed solution1 = 32 := by
  decide

/-- `solution2` preserves exactly $32$ edges of `tonnetz12`. -/
theorem solution2_preservedEdges : preservedEdgesEmbed solution2 = 32 := by
  decide

/-- `solution3` preserves exactly $32$ edges of `tonnetz12`. -/
theorem solution3_preservedEdges : preservedEdgesEmbed solution3 = 32 := by
  decide

/-- `solution4` preserves exactly $32$ edges of `tonnetz12`. -/
theorem solution4_preservedEdges : preservedEdgesEmbed solution4 = 32 := by
  decide

/-- `solution5` preserves exactly $32$ edges of `tonnetz12`. -/
theorem solution5_preservedEdges : preservedEdgesEmbed solution5 = 32 := by
  decide

/-- The five optimal embeddings `solution1` through `solution5` are pairwise distinct. -/
theorem solutions_pairwise_distinct :
    solution1 ≠ solution2 ∧ solution1 ≠ solution3 ∧ solution1 ≠ solution4 ∧
    solution1 ≠ solution5 ∧ solution2 ≠ solution3 ∧ solution2 ≠ solution4 ∧
    solution2 ≠ solution5 ∧ solution3 ≠ solution4 ∧ solution3 ≠ solution5 ∧
    solution4 ≠ solution5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h
  · exact absurd (congrArg (fun f => f (Sum.inl 9)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 4)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 2)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 4)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 4)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 2)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 4)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 2)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 11)) h) (by decide)
  · exact absurd (congrArg (fun f => f (Sum.inl 2)) h) (by decide)

/-! #### Branch-and-Bound Enumeration over the 8 Wolf Chords -/

/-- Equivalence identifying `Fin 24` with the 24 triads `ZMod 12 ⊕ ZMod 12`. -/
def v12Equiv : Fin 24 ≃ ZMod 12 ⊕ ZMod 12 where
  toFun i :=
    if i.val < 12 then Sum.inl (i.val : ZMod 12) else Sum.inr ((i.val - 12 : Nat) : ZMod 12)
  invFun
    | Sum.inl k => ⟨k.val, Nat.lt_trans (ZMod.val_lt k) (by decide)⟩
    | Sum.inr k => ⟨k.val + 12, Nat.add_lt_add_right (ZMod.val_lt k) 12⟩
  left_inv i := by revert i; decide
  right_inv x := by revert x; decide

/-- Equivalence identifying `Fin 38` with the 38 triads `ZMod 19 ⊕ ZMod 19`. -/
def v19Equiv : Fin 38 ≃ ZMod 19 ⊕ ZMod 19 where
  toFun i :=
    if i.val < 19 then Sum.inl (i.val : ZMod 19) else Sum.inr ((i.val - 19 : Nat) : ZMod 19)
  invFun
    | Sum.inl r => ⟨r.val, Nat.lt_trans (ZMod.val_lt r) (by decide)⟩
    | Sum.inr r => ⟨r.val + 19, Nat.add_lt_add_right (ZMod.val_lt r) 19⟩
  left_inv i := by revert i; decide
  right_inv x := by revert x; decide

/-- Boolean adjacency predicate on `Nat` indices of `tonnetz12`. -/
def adj12Nat (i j : Nat) : Bool :=
  (i < 12 && 12 ≤ j &&
    (let d := if j - 12 ≥ i then j - 12 - i else j - i; d == 0 || d == 4 || d == 9)) ||
  (12 ≤ i && j < 12 &&
    (let d := if i - 12 ≥ j then i - 12 - j else i - j; d == 0 || d == 4 || d == 9))

/-- Boolean adjacency predicate on `Nat` indices of `tonnetz19`. -/
def adj19Nat (u v : Nat) : Bool :=
  (u < 19 && 19 ≤ v &&
    (let d := if v - 19 ≥ u then v - 19 - u else v - u; d == 0 || d == 6 || d == 14)) ||
  (19 ≤ u && v < 19 &&
    (let d := if u - 19 ≥ v then u - 19 - v else u - v; d == 0 || d == 6 || d == 14))

/-- Boolean adjacency on `Fin 24` corresponding to `tonnetz12.Adj`. -/
def adj12b (i j : Fin 24) : Bool := adj12Nat i.val j.val

/-- Boolean adjacency on `Fin 38` corresponding to `tonnetz19.Adj`. -/
def adj19b (u v : Fin 38) : Bool := adj19Nat u.val v.val

theorem adj12b_iff (i j : Fin 24) :
    adj12b i j = true ↔ tonnetz12.Adj (v12Equiv i) (v12Equiv j) := by
  revert i j
  decide

theorem adj19b_iff (u v : Fin 38) :
    adj19b u v = true ↔ tonnetz19.Adj (v19Equiv u) (v19Equiv v) := by
  revert u v
  decide

/-- Precomputed `Fin 24` neighbor list in `tonnetz12` for each of the 8 wolf chords. -/
def nbrs12Nat : Nat → List Nat
  | 2 => [14, 18, 23]
  | 18 => [6, 2, 9]
  | 9 => [21, 13, 18]
  | 13 => [1, 9, 4]
  | 4 => [16, 20, 13]
  | 20 => [8, 4, 11]
  | 11 => [23, 15, 20]
  | 23 => [11, 7, 2]
  | _ => []

/-- Precomputed `Fin 38` neighbor list in `tonnetz19` for every vertex `0..37`. -/
def adj19NbrsNat : Nat → List Nat
  | 0 => [19, 25, 33] | 1 => [20, 26, 34] | 2 => [21, 27, 35] | 3 => [22, 28, 36]
  | 4 => [23, 29, 37] | 5 => [24, 30, 19] | 6 => [25, 31, 20] | 7 => [26, 32, 21]
  | 8 => [27, 33, 22] | 9 => [28, 34, 23] | 10 => [29, 35, 24] | 11 => [30, 36, 25]
  | 12 => [31, 37, 26] | 13 => [32, 19, 27] | 14 => [33, 20, 28] | 15 => [34, 21, 29]
  | 16 => [35, 22, 30] | 17 => [36, 23, 31] | 18 => [37, 24, 32]
  | 19 => [0, 13, 5] | 20 => [1, 14, 6] | 21 => [2, 15, 7] | 22 => [3, 16, 8]
  | 23 => [4, 17, 9] | 24 => [5, 18, 10] | 25 => [6, 0, 11] | 26 => [7, 1, 12]
  | 27 => [8, 2, 13] | 28 => [9, 3, 14] | 29 => [10, 4, 15] | 30 => [11, 5, 16]
  | 31 => [12, 6, 17] | 32 => [13, 7, 18] | 33 => [14, 8, 0] | 34 => [15, 9, 1]
  | 35 => [16, 10, 2] | 36 => [17, 11, 3] | 37 => [18, 12, 4] | _ => []

theorem adj19NbrsNat_spec (u v : Fin 38) :
    v.val ∈ adj19NbrsNat u.val ↔ adj19b u v = true := by
  revert u v
  decide

/-- Natural-number lookup table for `anchorChord19`. -/
def anchorLookupNat : Nat → Option Nat
  | 0 => some 0 | 1 => some 2 | 3 => some 5 | 5 => some 8 | 6 => some 10 | 7 => some 11
  | 8 => some 13 | 10 => some 16 | 12 => some 19 | 14 => some 22 | 15 => some 24
  | 16 => some 25 | 17 => some 27 | 19 => some 30 | 21 => some 33 | 22 => some 35
  | _ => none

theorem anchorLookupNat_spec (i : Fin 24) :
    anchorLookupNat i.val =
      (anchorChord19 (v12Equiv i)).map (fun v => (v19Equiv.symm v).val) := by
  revert i
  decide

/-- Explicit `Nat × Nat` list of the 16 anchor-chord pairs. -/
def anchors16Nat : List (Nat × Nat) :=
  [ (0, 0), (1, 2), (3, 5), (5, 8), (6, 10), (7, 11), (8, 13), (10, 16),
    (12, 19), (14, 22), (15, 24), (16, 25), (17, 27), (19, 30), (21, 33), (22, 35) ]

/-- Explicit `Fin 24 × Fin 38` list of the 16 anchor-chord pairs. -/
def anchors16 : List (Fin 24 × Fin 38) :=
  [ (0, 0), (1, 2), (3, 5), (5, 8), (6, 10), (7, 11), (8, 13), (10, 16),
    (12, 19), (14, 22), (15, 24), (16, 25), (17, 27), (19, 30), (21, 33), (22, 35) ]

theorem anchors16_mem_iff (p : Fin 24 × Fin 38) :
    p ∈ anchors16 ↔ anchorChord19 (v12Equiv p.1) = some (v19Equiv p.2) := by
  have hall_opt : anchors16Nat.all (fun q => anchorLookupNat q.1 == some q.2) = true := by
    decide
  have hall_mem : (List.range 24).all (fun n =>
      match anchorLookupNat n with
      | none => true
      | some k => anchors16Nat.contains (n, k)) = true := by decide
  have hmap12 : anchors16.map (fun q => (q.1.val, q.2.val)) = anchors16Nat := by decide
  constructor
  · intro hp
    have hp_nat : (p.1.val, p.2.val) ∈ anchors16Nat := by
      rw [← hmap12]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [List.all_eq_true] at hall_opt
    have hopt_p : anchorLookupNat p.1.val = some p.2.val :=
      beq_iff_eq.mp (hall_opt (p.1.val, p.2.val) hp_nat)
    have hopt := hopt_p.symm.trans (anchorLookupNat_spec p.1)
    cases hch : anchorChord19 (v12Equiv p.1) with
    | none => simp [hch] at hopt
    | some v =>
      simp only [hch, Option.map_some, Option.some.injEq] at hopt
      have hv : v19Equiv.symm v = p.2 := Fin.ext hopt.symm
      rw [← hv, Equiv.apply_symm_apply]
  · intro hch
    have hopt : anchorLookupNat p.1.val = some p.2.val := by
      rw [anchorLookupNat_spec p.1, hch]
      simp
    rw [List.all_eq_true] at hall_mem
    have hi := hall_mem p.1.val (List.mem_range.mpr p.1.isLt)
    rw [hopt] at hi
    dsimp only at hi
    rw [List.contains_iff_mem, ← hmap12, List.mem_map] at hi
    rcases hi with ⟨q, hq, hq_eq⟩
    have hq1 : q.1 = p.1 := Fin.ext (congrArg Prod.fst hq_eq)
    have hq2 : q.2 = p.2 := Fin.ext (congrArg Prod.snd hq_eq)
    exact (Prod.ext hq1 hq2) ▸ hq

/-- Ordered `Fin 24` path of the 8 wolf chords used for branch-and-bound pruning. -/
def wolves8Nat : List Nat :=
  [2, 18, 9, 13, 4, 20, 11, 23]

/-- Unique zero-broken-anchor target in `Fin 38` for each of the 8 wolf chords. -/
def pref8Nat : List Nat :=
  [3, 29, 14, 21, 6, 32, 18, 36]

/-- The 22 vertices in `Fin 38` not locked by the 16 anchor chords. -/
def avail22Nat : List Nat :=
  [ 1, 3, 4, 6, 7, 9, 12, 14, 15, 17, 18,
    20, 21, 23, 26, 28, 29, 31, 32, 34, 36, 37 ]

theorem not_mem_anchors16_snd_imp_avail22 {v : Fin 38}
    (hv : ∀ p ∈ anchors16, p.2 ≠ v) : v.val ∈ avail22Nat := by
  have hall : (List.range 38).all (fun n =>
      (anchors16Nat.any fun p => p.2 == n) || avail22Nat.contains n) = true := by
    decide
  have hmap2 : anchors16.map (fun q => q.2.val) = anchors16Nat.map Prod.snd := by decide
  have hv_lt : v.val ∈ List.range 38 := List.mem_range.mpr v.isLt
  rw [List.all_eq_true] at hall
  have hv_or := hall v.val hv_lt
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at hv_or
  rcases hv_or with ⟨p, hp_mem, hp2⟩ | havail
  · exfalso
    have hp2_mem : p.2 ∈ anchors16Nat.map Prod.snd := List.mem_map.mpr ⟨p, hp_mem, rfl⟩
    rw [← hmap2, List.mem_map] at hp2_mem
    rcases hp2_mem with ⟨q, hq_mem, hq2⟩
    exact hv q hq_mem (Fin.ext (hq2.trans hp2))
  · exact havail

/-- Looks up the placed `Fin 38` image of `u` across anchors and partial wolf assignments. -/
def lookupPlacedNat (mapping : List (Nat × Nat)) (u : Nat) : Option Nat :=
  match anchorLookupNat u with
  | some mu => some mu
  | none =>
    match mapping with
    | [] => none
    | p :: ps => if p.1 == u then some p.2 else lookupPlacedNat ps u

theorem lookupPlacedNat_of_anchorLookup_none {u : Nat}
    (hopt : anchorLookupNat u = none) (M : List (Nat × Nat)) :
    lookupPlacedNat M u =
      match M with
      | [] => none
      | p :: ps => if p.1 == u then some p.2 else lookupPlacedNat ps u := by
  cases M <;> simp [lookupPlacedNat, hopt]

/-- Counts newly broken `tonnetz12` edges incident to wolf chord `w` when mapped to `v`. -/
def addedBrokenNat (mapping : List (Nat × Nat)) (w v : Nat) : Nat :=
  let nbrs := adj19NbrsNat v
  (nbrs12Nat w).countP fun u =>
    match lookupPlacedNat mapping u with
    | none => false
    | some mu => !nbrs.contains mu

/-- Lower bound on broken anchor edges forced by already-chosen wolf images. -/
def forcedBrokenNat (chosen : List Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (if chosen.contains p then 1 else 0) + forcedBrokenNat chosen ps

/-- One-step lookahead lower bound on broken edges for the next wolf chord. -/
def lookaheadBrokenNat (chosen : List Nat) (v : Nat) : List Nat → Nat
  | [] => 0
  | p2 :: _ => if !(v :: chosen).contains p2 && !(adj19NbrsNat v).contains p2 then 1 else 0

/-- Structural `flatMap` helper for kernel-reducible branch-and-bound evaluation. -/
def appendMap {α β : Type*} (f : α → List β) : List α → List β
  | [] => []
  | a :: as => f a ++ appendMap f as

/-- Depth-first branch-and-bound search over wolf placements with at most 4 broken edges. -/
def searchWolvesNat :
    List Nat → List Nat → List (Nat × Nat) → List Nat → Nat → List (List (Nat × Nat))
  | [], _, mapping, _, broken => if broken ≤ 4 then [mapping] else []
  | w :: ws, prefs, mapping, chosen, broken =>
      if 4 < broken + forcedBrokenNat chosen prefs then []
      else
        appendMap (fun v =>
          if chosen.contains v then []
          else
            let b' := broken + addedBrokenNat mapping w v
            let ch' := v :: chosen
            if b' + lookaheadBrokenNat chosen v prefs.tail +
                forcedBrokenNat ch' prefs.tail ≤ 4 then
              searchWolvesNat ws prefs.tail ((w, v) :: mapping) ch' b'
            else []) avail22Nat

/-- Single breadth-first expansion step of `searchWolvesNat` for one wolf chord `w`. -/
def stepWolvesNat (w : Nat) (remPrefs : List Nat)
    (states : List (List (Nat × Nat) × List Nat × Nat)) :
    List (List (Nat × Nat) × List Nat × Nat) :=
  appendMap (fun st =>
    if 4 < st.2.2 + forcedBrokenNat st.2.1 remPrefs then []
    else
      appendMap (fun v =>
        if st.2.1.contains v then []
        else
          let b' := st.2.2 + addedBrokenNat st.1 w v
          let ch' := v :: st.2.1
          if b' + lookaheadBrokenNat st.2.1 v remPrefs.tail +
              forcedBrokenNat ch' remPrefs.tail ≤ 4 then
            [((w, v) :: st.1, ch', b')]
          else []) avail22Nat) states

/-- Iterated state-transition runner corresponding to `searchWolvesNat`. -/
def runWolvesNat :
    List Nat → List Nat → List (List (Nat × Nat) × List Nat × Nat) →
      List (List (Nat × Nat) × List Nat × Nat)
  | [], _, states => states
  | w :: ws, prefs, states => runWolvesNat ws prefs.tail (stepWolvesNat w prefs states)

theorem appendMap_append {α β : Type*} (f : α → List β) (A B : List α) :
    appendMap f (A ++ B) = appendMap f A ++ appendMap f B := by
  induction A with
  | nil => rfl
  | cons a as ih => simp [appendMap, ih, List.append_assoc]

theorem appendMap_congr {α β : Type*} {f g : α → List β} (L : List α)
    (h : ∀ a ∈ L, f a = g a) : appendMap f L = appendMap g L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [appendMap]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem appendMap_appendMap {α β γ : Type*} (L : List α) (f : α → List β)
    (g : β → List γ) :
    appendMap g (appendMap f L) = appendMap (fun a => appendMap g (f a)) L := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [appendMap, appendMap_append, ih]

theorem searchWolvesNat_eq_run :
    ∀ (ws prefs : List Nat) (states : List (List (Nat × Nat) × List Nat × Nat)),
      appendMap (fun st => searchWolvesNat ws prefs st.1 st.2.1 st.2.2) states =
        ((runWolvesNat ws prefs states).filter fun st => decide (st.2.2 ≤ 4)).map Prod.fst
  | [], _, states => by
    induction states with
    | nil => rfl
    | cons st sts ih =>
      simp only [appendMap, searchWolvesNat] at ih ⊢
      rw [ih]
      simp only [runWolvesNat, List.filter_cons, decide_eq_true_eq]
      split <;> simp
  | w :: ws, prefs, states => by
    have hstep :
        appendMap (fun st => searchWolvesNat (w :: ws) prefs st.1 st.2.1 st.2.2) states =
          appendMap (fun st => searchWolvesNat ws prefs.tail st.1 st.2.1 st.2.2)
            (stepWolvesNat w prefs states) := by
      unfold stepWolvesNat
      rw [appendMap_appendMap]
      refine appendMap_congr states fun st _ => ?_
      simp only [searchWolvesNat]
      split
      · simp [appendMap]
      · rw [appendMap_appendMap]
        refine appendMap_congr avail22Nat fun v _ => ?_
        split
        · simp [appendMap]
        · split
          · simp [appendMap]
          · simp [appendMap]
    rw [hstep, searchWolvesNat_eq_run ws prefs.tail (stepWolvesNat w prefs states), runWolvesNat]

theorem searchWolvesNat_zero_eq_filter (ws prefs : List Nat) :
    searchWolvesNat ws prefs [] [] 0 =
      ((runWolvesNat ws prefs [([], [], 0)]).filter
        fun st => decide (st.2.2 ≤ 4)).map Prod.fst := by
  simpa [appendMap] using searchWolvesNat_eq_run ws prefs [([], [], 0)]

theorem stepWolvesNat_append (w : Nat) (rem : List Nat)
    (A B : List (List (Nat × Nat) × List Nat × Nat)) :
    stepWolvesNat w rem (A ++ B) = stepWolvesNat w rem A ++ stepWolvesNat w rem B :=
  appendMap_append _ A B

theorem runWolvesNat_append :
    ∀ (ws prefs : List Nat) (A B : List (List (Nat × Nat) × List Nat × Nat)),
      runWolvesNat ws prefs (A ++ B) = runWolvesNat ws prefs A ++ runWolvesNat ws prefs B
  | [], _, A, B => rfl
  | w :: ws, prefs, A, B => by
    simp only [runWolvesNat, stepWolvesNat_append]
    exact runWolvesNat_append ws prefs.tail _ _

/-- Canonical ordered list of the 36 undirected edges of `tonnetz12` on `Fin 24`. -/
def allEdges12List : List (Fin 24 × Fin 24) :=
  (List.finRange 24).flatMap fun i =>
    ((List.finRange 24).filter (fun j => decide (i.val < j.val) && adj12b i j)).map
      (fun j => (i, j))

theorem allEdges12List_length : allEdges12List.length = 36 := by
  decide

theorem allEdges12List_nodup : allEdges12List.Nodup := by
  decide

theorem mem_allEdges12List_iff (p : Fin 24 × Fin 24) :
    p ∈ allEdges12List ↔ p.1.val < p.2.val ∧ adj12b p.1 p.2 = true := by
  rcases p with ⟨i, j⟩
  simp only [allEdges12List, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨hlt, hadj⟩, rfl, rfl⟩
    exact ⟨hlt, hadj⟩
  · rintro ⟨hlt, hadj⟩
    exact ⟨i, j, ⟨hlt, hadj⟩, rfl, rfl⟩

/-- Number of `tonnetz12` edges broken by `g : Fin 24 → Fin 38`. -/
def brokenEdgesFin (g : Fin 24 → Fin 38) : Nat :=
  (allEdges12List.filter fun p => !adj19b (g p.1) (g p.2)).length

/-- Number of `tonnetz12` edges preserved by `g : Fin 24 → Fin 38`. -/
def preservedEdgesFin (g : Fin 24 → Fin 38) : Nat :=
  (allEdges12List.filter fun p => adj19b (g p.1) (g p.2)).length

theorem filter_not_length_add_filter_length {α : Type*} (L : List α) (q : α → Bool) :
    (L.filter (fun x => !q x)).length + (L.filter q).length = L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases q a <;> simp <;> omega

theorem broken_add_preserved_fin (g : Fin 24 → Fin 38) :
    brokenEdgesFin g + preservedEdgesFin g = 36 := by
  rw [brokenEdgesFin, preservedEdgesFin,
    filter_not_length_add_filter_length allEdges12List (fun p => adj19b (g p.1) (g p.2)),
    allEdges12List_length]

theorem preservedEdgesEmbed_eq_fin
    (f : (ZMod 12 ⊕ ZMod 12) ↪ (ZMod 19 ⊕ ZMod 19)) :
    preservedEdgesEmbed f = preservedEdgesFin (fun i => v19Equiv.symm (f (v12Equiv i))) := by
  let g : Fin 24 → Fin 38 := fun i => v19Equiv.symm (f (v12Equiv i))
  let P : Fin 24 × Fin 24 → Prop := fun p =>
    p.1.val < p.2.val ∧ tonnetz12.Adj (v12Equiv p.1) (v12Equiv p.2) ∧
      tonnetz19.Adj (f (v12Equiv p.1)) (f (v12Equiv p.2))
  let E := tonnetz12.edgeFinset.filter (fun e =>
    sym2Pred (fun u v => tonnetz19.Adj (f u) (f v))
      (fun _ _ => SimpleGraph.adj_comm _ _ _) e = true)
  have hnodup : (allEdges12List.filter fun p => adj19b (g p.1) (g p.2)).Nodup :=
    allEdges12List_nodup.filter _
  have hlen : preservedEdgesFin g = (Finset.univ.filter P).card := by
    unfold preservedEdgesFin
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext p
    simp only [List.mem_toFinset, List.mem_filter, mem_allEdges12List_iff, adj12b_iff, adj19b_iff,
      Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_univ, true_and, P, g]
    exact and_assoc
  rw [hlen]
  have hbij : Function.Bijective
      (fun p : {p : Fin 24 × Fin 24 // p ∈ Finset.univ.filter P} =>
        (⟨s(v12Equiv p.1.1, v12Equiv p.1.2), by
          have hp := p.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
          simp [E, hp.2.1, hp.2.2]⟩ : {e : Sym2 (ZMod 12 ⊕ ZMod 12) // e ∈ E})) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩ heq
      have heq' : s(v12Equiv i₁, v12Equiv j₁) = s(v12Equiv i₂, v12Equiv j₂) :=
        congrArg Subtype.val heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext (v12Equiv.injective h1) (v12Equiv.injective h2))
      · have hi : i₁ = j₂ := v12Equiv.injective h1
        have hj : j₁ = i₂ := v12Equiv.injective h2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, sym2Pred_mk] at he
        let i := v12Equiv.symm u
        let j := v12Equiv.symm v
        have huv : u ≠ v := tonnetz12.ne_of_adj he.1
        have hij : i ≠ j := fun h => huv (v12Equiv.symm.injective h)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · refine ⟨⟨(i, j), ?_⟩, Subtype.ext (by simp [i, j])⟩
          have hlt' : v12Equiv.symm u < v12Equiv.symm v := Fin.lt_def.mpr hlt
          simp [P, i, j, hlt', he.1, he.2]
        · refine ⟨⟨(j, i), ?_⟩, Subtype.ext (by simp [i, j, Sym2.eq_swap])⟩
          have hgt' : v12Equiv.symm v < v12Equiv.symm u := Fin.lt_def.mpr hgt
          simp [P, i, j, hgt', he.1.symm, he.2.symm]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard.symm

/-- Number of `tonnetz12` edges induced on vertex list `S` that are broken by `g`. -/
def brokenOnSet (g : Fin 24 → Fin 38) (S : List (Fin 24)) : Nat :=
  ((S.flatMap fun u => S.map fun v => (u, v)).filter fun p =>
    decide (p.1.val < p.2.val) && adj12b p.1 p.2 && !adj19b (g p.1) (g p.2)).length

theorem brokenOnSet_def (g : Fin 24 → Fin 38) (S : List (Fin 24)) :
    brokenOnSet g S = ((S.flatMap fun u => S.map fun v => (u, v)).filter fun p =>
      decide (p.1.val < p.2.val) && adj12b p.1 p.2 && !adj19b (g p.1) (g p.2)).length :=
  rfl

theorem nodup_pairs {α : Type*} {S : List α} (hS : S.Nodup) :
    (S.flatMap fun u => S.map fun v => (u, v)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => hS.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine hS.imp_of_mem fun {u₁ u₂} _ _ hne => List.disjoint_left.mpr fun p hp1 hp2 => ?_
  rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hp2 with ⟨_, _, h2⟩
  exact hne (Prod.mk.inj h2).1.symm

theorem brokenOnSet_le_brokenEdgesFin {g : Fin 24 → Fin 38} {S : List (Fin 24)}
    (hS : S.Nodup) : brokenOnSet g S ≤ brokenEdgesFin g := by
  unfold brokenOnSet brokenEdgesFin
  have hnd1 : ((S.flatMap fun u => S.map fun v => (u, v)).filter fun p =>
      decide (p.1.val < p.2.val) && adj12b p.1 p.2 && !adj19b (g p.1) (g p.2)).Nodup :=
    (nodup_pairs hS).filter _
  have hnd2 : (allEdges12List.filter fun p => !adj19b (g p.1) (g p.2)).Nodup :=
    allEdges12List_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  refine Finset.card_le_card fun p hp => ?_
  simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    mem_allEdges12List_iff] at hp ⊢
  exact ⟨⟨hp.2.1.1, hp.2.1.2⟩, hp.2.2⟩

theorem flatMap_cons_pair_perm {α β : Type*} (w : β) (S : List α) (L : List β) :
    (S.flatMap (fun u => (u, w) :: L.map (fun v => (u, v)))).Perm
      (S.map (fun u => (u, w)) ++ S.flatMap (fun u => L.map (fun v => (u, v)))) := by
  induction S with
  | nil => simp
  | cons u us ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    exact List.Perm.cons (u, w) ((List.Perm.append_left _ ih).trans
      (List.perm_append_comm_assoc _ _ _))

theorem brokenOnSet_cons {g : Fin 24 → Fin 38} {w : Fin 24} {S : List (Fin 24)}
    (hw : w ∉ S) :
    brokenOnSet g (w :: S) =
      brokenOnSet g S + S.countP (fun u => adj12b w u && !adj19b (g w) (g u)) := by
  unfold brokenOnSet
  let Q : Fin 24 × Fin 24 → Bool := fun p =>
    decide (p.1.val < p.2.val) && adj12b p.1 p.2 && !adj19b (g p.1) (g p.2)
  have hadj12_sym : ∀ a b : Fin 24, adj12b a b = adj12b b a := by decide
  have hadj19_sym : ∀ a b : Fin 38, adj19b a b = adj19b b a := by decide
  have hsym : ∀ u : Fin 24,
      Q (u, w) = (decide (u.val < w.val) && adj12b w u && !adj19b (g w) (g u)) := by
    intro u
    simp [Q, hadj12_sym u w, hadj19_sym (g u) (g w)]
  have hsplit : ∀ u ∈ S,
      (if Q (w, u) = true then 1 else 0) + (if Q (u, w) = true then 1 else 0) =
      (if (adj12b w u && !adj19b (g w) (g u)) = true then 1 else 0) := by
    intro u hu
    rw [hsym u]
    have hne : w ≠ u := fun h => hw (h ▸ hu)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt_fin : w < u := Fin.lt_def.mpr hlt
      have hgt_fin : ¬ (u < w) := fun h => Nat.not_lt.mpr (le_of_lt hlt) (Fin.lt_def.mp h)
      simp [Q, hlt_fin, hgt_fin]
    · have hgt_fin : u < w := Fin.lt_def.mpr hgt
      have hlt_fin : ¬ (w < u) := fun h => Nat.not_lt.mpr (le_of_lt hgt) (Fin.lt_def.mp h)
      simp [Q, hlt_fin, hgt_fin]
  let p1 : Fin 24 → Bool := fun u => Q (w, u)
  let p2 : Fin 24 → Bool := fun u => Q (u, w)
  let p3 : Fin 24 → Bool := fun u => adj12b w u && !adj19b (g w) (g u)
  have hsum : (S.filter p1).length + (S.filter p2).length = S.countP p3 := by
    induction S with
    | nil => simp
    | cons u us ih =>
      have h0 : (if p1 u = true then 1 else 0) + (if p2 u = true then 1 else 0) =
          (if p3 u = true then 1 else 0) := hsplit u List.mem_cons_self
      simp only [List.filter_cons, List.countP_cons]
      have ih' := ih (fun h => hw (List.mem_cons_of_mem _ h))
        (fun x hx => hsplit x (List.mem_cons_of_mem _ hx))
      cases h1 : p1 u <;> cases h2 : p2 u <;> cases h3 : p3 u <;>
        simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.length_cons] at h0 ⊢ <;>
        omega
  have hprod : ((w :: S).flatMap fun u => (w :: S).map fun v => (u, v)) =
      (w, w) :: (S.map (fun u => (w, u)) ++
        S.flatMap (fun u => (u, w) :: S.map (fun v => (u, v)))) := by
    simp [List.flatMap_cons, List.map_cons]
  have hperm1 : ((w :: S).flatMap fun u => (w :: S).map fun v => (u, v)).Perm
      ((w, w) :: (S.map (fun u => (w, u)) ++ (S.map (fun u => (u, w)) ++
        (S.flatMap fun u => S.map fun v => (u, v))))) := by
    rw [hprod]
    exact List.Perm.cons (w, w) (List.Perm.append_left _ (flatMap_cons_pair_perm w S S))
  have hlen : (((w :: S).flatMap fun u => (w :: S).map fun v => (u, v)).filter Q).length =
      (S.filter fun u => Q (w, u)).length +
      (S.filter fun u => Q (u, w)).length +
      ((S.flatMap fun u => S.map fun v => (u, v)).filter Q).length := by
    rw [(hperm1.filter Q).length_eq, List.filter_cons]
    have hww : Q (w, w) = false := by simp [Q]
    simp [hww, List.filter_append, List.filter_map, Function.comp_def, Nat.add_assoc]
  change (((w :: S).flatMap fun u => (w :: S).map fun v => (u, v)).filter Q).length =
      ((S.flatMap fun u => S.map fun v => (u, v)).filter Q).length + S.countP p3
  have hlen' : (((w :: S).flatMap fun u => (w :: S).map fun v => (u, v)).filter Q).length =
      (S.filter p1).length + (S.filter p2).length +
      ((S.flatMap fun u => S.map fun v => (u, v)).filter Q).length := hlen
  omega

theorem nbrs12Nat_spec (w : Fin 24) (hw : w.val ∈ wolves8Nat) (u : Fin 24) :
    u.val ∈ nbrs12Nat w.val ↔ adj12b w u = true := by
  revert w hw u
  decide

theorem addedBrokenNat_eq_countP {g : Fin 24 → Fin 38}
    (hg_anc : ∀ p ∈ anchors16, g p.1 = p.2)
    {mapping : List (Nat × Nat)}
    (hmap : ∀ p ∈ mapping, ∃ i : Fin 24, p.1 = i.val ∧ p.2 = (g i).val)
    (hnodup : (mapping.map Prod.fst).Nodup)
    (S : List (Fin 24)) (hS_nd : S.Nodup)
    (hS : ∀ u : Fin 24, u ∈ S ↔ anchorLookupNat u.val ≠ none ∨ u.val ∈ mapping.map Prod.fst)
    {w : Fin 24} (hw : w.val ∈ wolves8Nat) :
    addedBrokenNat mapping w.val (g w).val =
      S.countP (fun u => adj12b w u && !adj19b (g w) (g u)) := by
  have hanc_eq : ∀ u : Fin 24, ∀ mu : Nat,
      anchorLookupNat u.val = some mu → u ∈ S ∧ (g u).val = mu := by
    intro u mu hopt
    have hmem : u ∈ S := (hS u).mpr (Or.inl (by simp [hopt]))
    have hopt' := hopt.symm.trans (anchorLookupNat_spec u)
    cases hch : anchorChord19 (v12Equiv u) with
    | none => simp [hch] at hopt'
    | some v =>
      simp only [hch, Option.map_some, Option.some.injEq] at hopt'
      have hv_lt : mu < 38 := hopt' ▸ (v19Equiv.symm v).isLt
      have hv_eq : v19Equiv ⟨mu, hv_lt⟩ = v := by
        have : (⟨mu, hv_lt⟩ : Fin 38) = v19Equiv.symm v := Fin.ext hopt'
        rw [this, Equiv.apply_symm_apply]
      have hpair : (u, ⟨mu, hv_lt⟩) ∈ anchors16 :=
        (anchors16_mem_iff (u, ⟨mu, hv_lt⟩)).mpr (hch.trans (congrArg some hv_eq.symm))
      exact ⟨hmem, congrArg Fin.val (hg_anc (u, ⟨mu, hv_lt⟩) hpair)⟩
  have hlookup : ∀ u : Fin 24, lookupPlacedNat mapping u.val =
      if u ∈ S then some (g u).val else none := by
    intro u
    cases hopt : anchorLookupNat u.val with
    | some mu =>
      obtain ⟨huS, hgu⟩ := hanc_eq u mu hopt
      unfold lookupPlacedNat
      rw [hopt]
      simp [huS, hgu]
    | none =>
      have hmem_iff : u ∈ S ↔ u.val ∈ mapping.map Prod.fst := by
        simpa [hopt] using hS u
      suffices ∀ M : List (Nat × Nat),
          (∀ p ∈ M, ∃ i : Fin 24, p.1 = i.val ∧ p.2 = (g i).val) →
          (M.map Prod.fst).Nodup →
          lookupPlacedNat M u.val = if u.val ∈ M.map Prod.fst then some (g u).val else none by
        rw [this mapping hmap hnodup]
        by_cases hu : u ∈ S
        · have hu' := hmem_iff.mp hu
          simp [hu, hu']
        · have hu' : u.val ∉ mapping.map Prod.fst := fun h => hu (hmem_iff.mpr h)
          simp [hu, hu']
      intro M hM hMnd
      induction M with
      | nil => simp [lookupPlacedNat, hopt]
      | cons p ps ih =>
        rw [lookupPlacedNat_of_anchorLookup_none hopt]
        simp only [List.map_cons, List.mem_cons, List.nodup_cons] at hMnd ⊢
        obtain ⟨i, hp1, hp2⟩ := hM p List.mem_cons_self
        rw [hp1, hp2]
        by_cases hiu : i = u
        · subst hiu
          simp
        · have hne_i : i.val ≠ u.val := fun h => hiu (Fin.ext h)
          have hne_sym : u.val ≠ i.val := Ne.symm hne_i
          have hih := ih (fun q hq => hM q (List.mem_cons_of_mem _ hq)) hMnd.2
          simp only [beq_iff_eq, hne_i, hne_sym, ↓reduceIte, false_or, hih]
  unfold addedBrokenNat
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hlt24 : ∀ a ∈ wolves8Nat, ∀ b ∈ nbrs12Nat a, b < 24 := by decide
  have hnbr_nd : ∀ a ∈ wolves8Nat, (nbrs12Nat a).Nodup := by decide
  have hnd1 : ((nbrs12Nat w.val).filter (fun u =>
      match lookupPlacedNat mapping u with
      | none => false
      | some mu => !(adj19NbrsNat (g w).val).contains mu)).Nodup :=
    (hnbr_nd w.val hw).filter _
  have hnd2 : (S.filter (fun u => adj12b w u && !adj19b (g w) (g u))).Nodup :=
    hS_nd.filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  refine Finset.card_bij (fun k hk => ⟨k, by
    simp only [List.mem_toFinset, List.mem_filter] at hk
    exact hlt24 w.val hw k hk.1⟩) ?_ ?_ ?_
  · intro k hk
    simp only [List.mem_toFinset, List.mem_filter] at hk ⊢
    let u : Fin 24 := ⟨k, hlt24 w.val hw k hk.1⟩
    have hadj : adj12b w u = true := (nbrs12Nat_spec w hw u).mp hk.1
    have h2 := hk.2
    rw [hlookup u] at h2
    by_cases huS : u ∈ S
    · simp only [huS, ↓reduceIte, Bool.not_eq_true'] at h2
      have hadj19 : adj19b (g w) (g u) = false := by
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        have hmem19 := (adj19NbrsNat_spec (g w) (g u)).mpr htrue
        have hcont : (adj19NbrsNat (g w).val).contains (g u).val = true :=
          List.contains_iff_mem.mpr hmem19
        rw [hcont] at h2
        cases h2
      simp [u, huS, hadj, hadj19]
    · simp [huS] at h2
  · intro k₁ _ k₂ _ heq
    exact congrArg Fin.val heq
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hu
    refine ⟨u.val, ?_, Fin.ext rfl⟩
    simp only [List.mem_toFinset, List.mem_filter]
    refine ⟨(nbrs12Nat_spec w hw u).mpr hu.2.1, ?_⟩
    rw [hlookup u]
    simp only [hu.1, ↓reduceIte, Bool.not_eq_true']
    by_cases hmem19 : (g u).val ∈ adj19NbrsNat (g w).val
    · have htrue := (adj19NbrsNat_spec (g w) (g u)).mp hmem19
      rw [hu.2.2] at htrue
      cases htrue
    · simp [hmem19]

/-- Checks that `p` is the unique non-anchor neighbor in `Fin 38` of the anchor adjacent to `w`. -/
def wolfPrefBool (w : Fin 24) (p : Fin 38) : Bool :=
  anchors16.any fun a =>
    adj12b w a.1 && avail22Nat.all (fun v => !adj19Nat v a.2.val || (v == p.val))

/-- The `k`-th wolf chord in the branch-and-bound order (`k : Fin 8`). -/
def wolfAt (k : Fin 8) : Fin 24 :=
  ⟨wolves8Nat[k.val], by revert k; decide⟩

/-- The preferred `Fin 38` target of the `k`-th wolf chord (`k : Fin 8`). -/
def prefAt (k : Fin 8) : Fin 38 :=
  ⟨pref8Nat[k.val], by revert k; decide⟩

theorem wolfAt_prefAt_spec (k : Fin 8) :
    wolfPrefBool (wolfAt k) (prefAt k) = true := by
  revert k
  decide

theorem wolves8Nat_eq_finRange :
    (List.finRange 8).map (fun k => (wolfAt k).val) = wolves8Nat := by
  decide

theorem pref8Nat_eq_finRange :
    (List.finRange 8).map (fun k => (prefAt k).val) = pref8Nat := by
  decide

theorem wolfAt_mem_wolves8Nat (k : Fin 8) : (wolfAt k).val ∈ wolves8Nat := by
  revert k
  decide

theorem wolfAt_not_anchor (k : Fin 8) :
    (wolfAt k).val ∉ anchors16Nat.map Prod.fst := by
  revert k
  decide

theorem avail22Nat_of_not_anchor {g : Fin 24 → Fin 38}
    (hg_inj : Function.Injective g)
    (hg_anc : ∀ p ∈ anchors16, g p.1 = p.2)
    {w : Fin 24} (hw : w.val ∉ anchors16Nat.map Prod.fst) :
    (g w).val ∈ avail22Nat := by
  refine not_mem_anchors16_snd_imp_avail22 fun p hp hpeq => ?_
  have h2 : p.1 = w := hg_inj ((hg_anc p hp).trans hpeq)
  have hmap1 : anchors16.map (fun q => q.1.val) = anchors16Nat.map Prod.fst := by decide
  have hp_mem : p.1.val ∈ anchors16Nat.map Prod.fst := by
    rw [← hmap1]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  exact hw (h2 ▸ hp_mem)

theorem forcedBrokenNat_le_cons (v : Nat) (chosen : List Nat) (L : List Nat) :
    forcedBrokenNat chosen L ≤ forcedBrokenNat (v :: chosen) L := by
  induction L with
  | nil => simp [forcedBrokenNat]
  | cons q qs ih =>
    simp only [forcedBrokenNat, List.contains_cons]
    cases (q == v) <;> cases chosen.contains q <;> simp <;> omega

/-- Checks that consecutive wolf chords in a list are adjacent in `tonnetz12`. -/
def adjChainWolvesBool : List (Fin 8) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => adj12b (wolfAt a) (wolfAt b) && adjChainWolvesBool (b :: rest)

theorem adjChainWolves_finRange : adjChainWolvesBool (List.finRange 8) = true := by
  decide

theorem step_wolf_broken_ge_one {g : Fin 24 → Fin 38}
    (hg_inj : Function.Injective g)
    (hg_anc : ∀ p ∈ anchors16, g p.1 = p.2)
    (k : Fin 8) {S : List (Fin 24)}
    (hanc_sub : ∀ p ∈ anchors16, p.1 ∈ S)
    (hne_pref : g (wolfAt k) ≠ prefAt k) :
    1 ≤ S.countP (fun u => adj12b (wolfAt k) u && !adj19b (g (wolfAt k)) (g u)) := by
  have hw_spec := wolfAt_prefAt_spec k
  simp only [wolfPrefBool, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hw_spec
  obtain ⟨a, ha_mem, hadj_wa, huniq⟩ := hw_spec
  have ha_in_S : a.1 ∈ S := hanc_sub a ha_mem
  have hga : g a.1 = a.2 := hg_anc a ha_mem
  have hgw_avail : (g (wolfAt k)).val ∈ avail22Nat :=
    avail22Nat_of_not_anchor hg_inj hg_anc (wolfAt_not_anchor k)
  have hnot_adj19 : adj19b (g (wolfAt k)) (g a.1) = false := by
    rw [hga]
    by_contra htrue
    rw [Bool.not_eq_false] at htrue
    rcases huniq (g (wolfAt k)).val hgw_avail with hfalse | heq
    · unfold adj19b at htrue
      rw [htrue] at hfalse
      cases hfalse
    · exact hne_pref (Fin.ext heq)
  rw [List.countP_eq_length_filter]
  exact List.length_pos_iff_exists_mem.mpr ⟨a.1, by simp [ha_in_S, hadj_wa, hnot_adj19]⟩

theorem broken_plus_forced_le {g : Fin 24 → Fin 38}
    (hg_inj : Function.Injective g)
    (hg_anc : ∀ p ∈ anchors16, g p.1 = p.2)
    {ks : List (Fin 8)} {S : List (Fin 24)} {chosen : List Nat}
    (hks_nd : ks.Nodup)
    (hS_nd : S.Nodup)
    (hdisj : ∀ k ∈ ks, ∀ u ∈ S, wolfAt k ≠ u)
    (hanc_sub : ∀ p ∈ anchors16, p.1 ∈ S)
    (hchosen : ∀ v ∈ chosen, ∃ u ∈ S, (g u).val = v) :
    brokenOnSet g S + forcedBrokenNat chosen (ks.map fun k => (prefAt k).val) ≤
      brokenEdgesFin g := by
  induction ks generalizing S chosen with
  | nil =>
    simp only [List.map_nil, forcedBrokenNat, Nat.add_zero]
    exact brokenOnSet_le_brokenEdgesFin hS_nd
  | cons k ks' ih =>
    simp only [List.nodup_cons] at hks_nd
    have hw_not_S : wolfAt k ∉ S := fun hm => hdisj k List.mem_cons_self (wolfAt k) hm rfl
    have hdisj' : ∀ k' ∈ ks', ∀ u ∈ wolfAt k :: S, wolfAt k' ≠ u := by
      intro k' hk' u hu
      rcases List.mem_cons.mp hu with rfl | hm'
      · intro heq
        have hk_eq : k' = k := by
          have hinj : Function.Injective wolfAt := by decide
          exact hinj heq
        exact hks_nd.1 (hk_eq ▸ hk')
      · exact hdisj k' (List.mem_cons_of_mem _ hk') u hm'
    have hchosen' : ∀ v ∈ (g (wolfAt k)).val :: chosen, ∃ u ∈ wolfAt k :: S, (g u).val = v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨wolfAt k, List.mem_cons_self, rfl⟩
      · rcases hchosen v hv' with ⟨u, huS, hgu⟩
        exact ⟨u, List.mem_cons_of_mem _ huS, hgu⟩
    have hih := ih hks_nd.2 (List.nodup_cons.mpr ⟨hw_not_S, hS_nd⟩) hdisj'
      (fun q hq => List.mem_cons_of_mem _ (hanc_sub q hq)) hchosen'
    have hcons : brokenOnSet g (wolfAt k :: S) =
        brokenOnSet g S +
          S.countP (fun u => adj12b (wolfAt k) u && !adj19b (g (wolfAt k)) (g u)) :=
      brokenOnSet_cons hw_not_S
    rw [hcons] at hih
    have hfc := forcedBrokenNat_le_cons (g (wolfAt k)).val chosen (ks'.map fun j => (prefAt j).val)
    by_cases hbit : chosen.contains (prefAt k).val = true
    · rcases hchosen (prefAt k).val (List.contains_iff_mem.mp hbit) with ⟨u, huS, hgu⟩
      have hwu : wolfAt k ≠ u := fun h => hw_not_S (h ▸ huS)
      have hgwp : g (wolfAt k) ≠ prefAt k := fun h =>
        hwu (hg_inj (Fin.ext ((congrArg Fin.val h).trans hgu.symm)))
      have hcnt_ge := step_wolf_broken_ge_one hg_inj hg_anc k hanc_sub hgwp
      simp only [List.map_cons, forcedBrokenNat, hbit, ↓reduceIte]
      omega
    · simp only [List.map_cons, forcedBrokenNat, hbit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega

theorem broken_step_lookahead_le {g : Fin 24 → Fin 38}
    (hg_inj : Function.Injective g)
    (hg_anc : ∀ p ∈ anchors16, g p.1 = p.2)
    {k : Fin 8} {ks' : List (Fin 8)} {S : List (Fin 24)} {chosen : List Nat}
    (hchain : adjChainWolvesBool (k :: ks') = true)
    (hks_nd : (k :: ks').Nodup)
    (hS_nd : S.Nodup)
    (hdisj : ∀ j ∈ k :: ks', ∀ u ∈ S, wolfAt j ≠ u)
    (hanc_sub : ∀ p ∈ anchors16, p.1 ∈ S)
    (hchosen : ∀ v ∈ chosen, ∃ u ∈ S, (g u).val = v) :
    brokenOnSet g S +
      S.countP (fun u => adj12b (wolfAt k) u && !adj19b (g (wolfAt k)) (g u)) +
      lookaheadBrokenNat chosen (g (wolfAt k)).val (ks'.map fun j => (prefAt j).val) +
      forcedBrokenNat ((g (wolfAt k)).val :: chosen) (ks'.map fun j => (prefAt j).val) ≤
      brokenEdgesFin g := by
  simp only [List.nodup_cons] at hks_nd
  have hw_not_S : wolfAt k ∉ S := fun hm => hdisj k List.mem_cons_self (wolfAt k) hm rfl
  have hS1_nd : (wolfAt k :: S).Nodup := List.nodup_cons.mpr ⟨hw_not_S, hS_nd⟩
  have hcons1 : brokenOnSet g (wolfAt k :: S) =
      brokenOnSet g S +
        S.countP (fun u => adj12b (wolfAt k) u && !adj19b (g (wolfAt k)) (g u)) :=
    brokenOnSet_cons hw_not_S
  cases ks' with
  | nil =>
    simp only [List.map_nil, lookaheadBrokenNat, forcedBrokenNat, Nat.add_zero]
    rw [← hcons1]
    exact brokenOnSet_le_brokenEdgesFin hS1_nd
  | cons k' ks'' =>
    simp only [adjChainWolvesBool, Bool.and_eq_true] at hchain
    have hadj_kk' : adj12b (wolfAt k) (wolfAt k') = true := hchain.1
    have hdisj1 : ∀ j ∈ k' :: ks'', ∀ u ∈ wolfAt k :: S, wolfAt j ≠ u := by
      intro j hj u hu
      rcases List.mem_cons.mp hu with rfl | hm'
      · intro heq
        have hinj : Function.Injective wolfAt := by decide
        exact hks_nd.1 ((hinj heq) ▸ hj)
      · exact hdisj j (List.mem_cons_of_mem _ hj) u hm'
    have hchosen1 : ∀ v ∈ (g (wolfAt k)).val :: chosen,
        ∃ u ∈ wolfAt k :: S, (g u).val = v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨wolfAt k, List.mem_cons_self, rfl⟩
      · rcases hchosen v hv' with ⟨u, huS, hgu⟩
        exact ⟨u, List.mem_cons_of_mem _ huS, hgu⟩
    have hanc1 : ∀ p ∈ anchors16, p.1 ∈ wolfAt k :: S :=
      fun q hq => List.mem_cons_of_mem _ (hanc_sub q hq)
    simp only [List.map_cons, lookaheadBrokenNat]
    by_cases hlook :
        (!((g (wolfAt k)).val :: chosen).contains (prefAt k').val &&
          !(adj19NbrsNat (g (wolfAt k)).val).contains (prefAt k').val) = true
    · simp only [hlook, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlook
      have hk'_not_S1 : wolfAt k' ∉ wolfAt k :: S :=
        fun hm => hdisj1 k' List.mem_cons_self (wolfAt k') hm rfl
      have hS2_nd : (wolfAt k' :: wolfAt k :: S).Nodup :=
        List.nodup_cons.mpr ⟨hk'_not_S1, hS1_nd⟩
      simp only [List.nodup_cons] at hks_nd
      have hdisj2 : ∀ j ∈ ks'', ∀ u ∈ wolfAt k' :: wolfAt k :: S, wolfAt j ≠ u := by
        intro j hj u hu
        rcases List.mem_cons.mp hu with rfl | hm'
        · intro heq
          have hinj : Function.Injective wolfAt := by decide
          exact hks_nd.2.1 ((hinj heq) ▸ hj)
        · exact hdisj1 j (List.mem_cons_of_mem _ hj) u hm'
      have hchosen2 : ∀ v ∈ (g (wolfAt k')).val :: (g (wolfAt k)).val :: chosen,
          ∃ u ∈ wolfAt k' :: wolfAt k :: S, (g u).val = v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨wolfAt k', List.mem_cons_self, rfl⟩
        · rcases hchosen1 v hv' with ⟨u, huS, hgu⟩
          exact ⟨u, List.mem_cons_of_mem _ huS, hgu⟩
      have hih2 := broken_plus_forced_le hg_inj hg_anc hks_nd.2.2 hS2_nd hdisj2
        (fun q hq => List.mem_cons_of_mem _ (hanc1 q hq)) hchosen2
      have hcons2 : brokenOnSet g (wolfAt k' :: wolfAt k :: S) =
          brokenOnSet g (wolfAt k :: S) +
            (wolfAt k :: S).countP
              (fun u => adj12b (wolfAt k') u && !adj19b (g (wolfAt k')) (g u)) :=
        brokenOnSet_cons hk'_not_S1
      have hstep2_ge : 1 ≤ (wolfAt k :: S).countP
          (fun u => adj12b (wolfAt k') u && !adj19b (g (wolfAt k')) (g u)) := by
        by_cases hg_eq : g (wolfAt k') = prefAt k'
        · have hadj12_sym : ∀ a b : Fin 24, adj12b a b = adj12b b a := by decide
          have hadj19_sym : ∀ a b : Fin 38, adj19b a b = adj19b b a := by decide
          have hnot19 : adj19b (g (wolfAt k')) (g (wolfAt k)) = false := by
            rw [hadj19_sym, hg_eq]
            by_contra htrue
            rw [Bool.not_eq_false] at htrue
            have hmem19 := (adj19NbrsNat_spec (g (wolfAt k)) (prefAt k')).mpr htrue
            have hcont : (adj19NbrsNat (g (wolfAt k)).val).contains (prefAt k').val = true :=
              List.contains_iff_mem.mpr hmem19
            rw [hcont] at hlook
            cases hlook.2
          rw [List.countP_eq_length_filter]
          refine List.length_pos_iff_exists_mem.mpr ⟨wolfAt k, ?_⟩
          simp [hadj12_sym (wolfAt k') (wolfAt k), hadj_kk', hnot19]
        · exact step_wolf_broken_ge_one hg_inj hg_anc k' hanc1 hg_eq
      have hfc_head :
          forcedBrokenNat ((g (wolfAt k)).val :: chosen)
            ((prefAt k').val :: ks''.map fun j => (prefAt j).val) =
          forcedBrokenNat ((g (wolfAt k)).val :: chosen) (ks''.map fun j => (prefAt j).val) := by
        simp only [forcedBrokenNat, hlook.1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hfc2 := forcedBrokenNat_le_cons (g (wolfAt k')).val ((g (wolfAt k)).val :: chosen)
        (ks''.map fun j => (prefAt j).val)
      rw [hcons2, hcons1] at hih2
      rw [hfc_head]
      omega
    · simp only [hlook, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hih1 := broken_plus_forced_le hg_inj hg_anc hks_nd.2 hS1_nd hdisj1 hanc1 hchosen1
      rw [← hcons1]
      simpa [List.map_cons] using hih1

theorem searchWolvesNat_complete {g : Fin 24 → Fin 38}
    (hg_inj : Function.Injective g)
    (hg_anc : ∀ p ∈ anchors16, g p.1 = p.2)
    (hg_brk : brokenEdgesFin g ≤ 4)
    {ks : List (Fin 8)} {mapping : List (Nat × Nat)} {chosen : List Nat} {S : List (Fin 24)}
    (hchain : adjChainWolvesBool ks = true)
    (hks_nd : ks.Nodup)
    (hmap_val : ∀ p ∈ mapping, ∃ i : Fin 24, p.1 = i.val ∧ p.2 = (g i).val)
    (hmap_nd : (mapping.map Prod.fst).Nodup)
    (hS_nd : S.Nodup)
    (hS_iff : ∀ u : Fin 24, u ∈ S ↔ anchorLookupNat u.val ≠ none ∨ u.val ∈ mapping.map Prod.fst)
    (hdisj : ∀ k ∈ ks, ∀ u ∈ S, wolfAt k ≠ u)
    (hanc_sub : ∀ p ∈ anchors16, p.1 ∈ S)
    (hchosen : ∀ v ∈ chosen, ∃ u ∈ S, (g u).val = v) :
    ∃ res ∈ searchWolvesNat (ks.map fun k => (wolfAt k).val) (ks.map fun k => (prefAt k).val)
        mapping chosen (brokenOnSet g S),
      ∀ p ∈ res, ∃ i : Fin 24, p.1 = i.val ∧ p.2 = (g i).val := by
  induction ks generalizing mapping chosen S with
  | nil =>
    have hle : brokenOnSet g S ≤ 4 := (brokenOnSet_le_brokenEdgesFin hS_nd).trans hg_brk
    simp only [List.map_nil, searchWolvesNat, hle, ↓reduceIte, List.mem_singleton]
    exact ⟨mapping, rfl, hmap_val⟩
  | cons k ks' ih =>
    simp only [List.nodup_cons] at hks_nd
    let wf : Fin 24 := wolfAt k
    have hbound : brokenOnSet g S +
        forcedBrokenNat chosen ((prefAt k).val :: ks'.map fun j => (prefAt j).val) ≤ 4 := by
      have h := broken_plus_forced_le hg_inj hg_anc (List.nodup_cons.mpr hks_nd) hS_nd
        hdisj hanc_sub hchosen
      exact h.trans hg_brk
    have hnot_gt :
        ¬ (4 < brokenOnSet g S +
          forcedBrokenNat chosen ((prefAt k).val :: ks'.map fun j => (prefAt j).val)) :=
      Nat.not_lt.mpr hbound
    simp only [List.map_cons, searchWolvesNat, hnot_gt, ↓reduceIte]
    dsimp only [List.tail_cons]
    have hw_not_S : wf ∉ S := fun hm => hdisj k List.mem_cons_self wf hm rfl
    have hgw_avail : (g wf).val ∈ avail22Nat :=
      avail22Nat_of_not_anchor hg_inj hg_anc (wolfAt_not_anchor k)
    have hgw_unused : chosen.contains (g wf).val = false := by
      by_contra htrue
      rw [Bool.not_eq_false] at htrue
      rcases hchosen (g wf).val (List.contains_iff_mem.mp htrue) with ⟨u, huS, hgu⟩
      exact hw_not_S (hg_inj (Fin.ext hgu) ▸ huS)
    have hb'_eq :
        brokenOnSet g S + addedBrokenNat mapping wf.val (g wf).val =
          brokenOnSet g (wf :: S) := by
      rw [addedBrokenNat_eq_countP hg_anc hmap_val hmap_nd S hS_nd hS_iff
        (wolfAt_mem_wolves8Nat k), brokenOnSet_cons hw_not_S]
    have hlook_le :
        brokenOnSet g S + addedBrokenNat mapping wf.val (g wf).val +
          lookaheadBrokenNat chosen (g wf).val (ks'.map fun j => (prefAt j).val) +
          forcedBrokenNat ((g wf).val :: chosen) (ks'.map fun j => (prefAt j).val) ≤ 4 := by
      rw [addedBrokenNat_eq_countP hg_anc hmap_val hmap_nd S hS_nd hS_iff
        (wolfAt_mem_wolves8Nat k)]
      exact (broken_step_lookahead_le hg_inj hg_anc hchain
        (List.nodup_cons.mpr hks_nd) hS_nd hdisj hanc_sub hchosen).trans hg_brk
    have hchain' : adjChainWolvesBool ks' = true := by
      cases ks' with
      | nil => rfl
      | cons _ _ =>
        simp only [adjChainWolvesBool, Bool.and_eq_true] at hchain
        exact hchain.2
    obtain ⟨res, hres_mem, hres_val⟩ := ih hchain' hks_nd.2
      (mapping := (wf.val, (g wf).val) :: mapping)
      (chosen := (g wf).val :: chosen)
      (S := wf :: S)
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨wf, rfl, rfl⟩
        · exact hmap_val q hq')
      (List.nodup_cons.mpr ⟨fun hm => hw_not_S ((hS_iff wf).mpr (Or.inr hm)), hmap_nd⟩)
      (List.nodup_cons.mpr ⟨hw_not_S, hS_nd⟩)
      (fun u => by
        simp only [List.mem_cons, List.map_cons]
        constructor
        · rintro (rfl | hu)
          · exact Or.inr (Or.inl rfl)
          · rcases (hS_iff u).mp hu with hanc | hmap_u
            · exact Or.inl hanc
            · exact Or.inr (Or.inr hmap_u)
        · rintro (hanc | huval | hmap_u)
          · exact Or.inr ((hS_iff u).mpr (Or.inl hanc))
          · exact Or.inl (Fin.ext huval)
          · exact Or.inr ((hS_iff u).mpr (Or.inr hmap_u)))
      (fun k' hk' u hu => by
        rcases List.mem_cons.mp hu with rfl | hm'
        · intro heq
          have hinj : Function.Injective wolfAt := by decide
          exact hks_nd.1 ((hinj heq) ▸ hk')
        · exact hdisj k' (List.mem_cons_of_mem _ hk') u hm')
      (fun q hq => List.mem_cons_of_mem _ (hanc_sub q hq))
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨wf, List.mem_cons_self, rfl⟩
        · rcases hchosen v hv' with ⟨u, huS, hgu⟩
          exact ⟨u, List.mem_cons_of_mem _ huS, hgu⟩)
    refine ⟨res, ?_, hres_val⟩
    have hmem_bind : ∀ (L : List Nat) (f : Nat → List (List (Nat × Nat))),
        ∀ x ∈ L, ∀ y ∈ f x, y ∈ appendMap f L := by
      intro L f x hx y hy
      induction L with
      | nil => simp at hx
      | cons a as ihL =>
        simp only [appendMap, List.mem_append]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl hy
        · exact Or.inr (ihL hx')
    refine hmem_bind avail22Nat _ (g wf).val hgw_avail res ?_
    simp only [hgw_unused, Bool.false_eq_true, ↓reduceIte]
    rw [hb'_eq] at hlook_le ⊢
    by_cases hcond :
        brokenOnSet g (wf :: S) +
          lookaheadBrokenNat chosen (g wf).val (ks'.map fun j => (prefAt j).val) +
          forcedBrokenNat ((g wf).val :: chosen) (ks'.map fun j => (prefAt j).val) ≤ 4
    · simp only [hcond, ↓reduceIte]
      exact hres_mem
    · exact absurd hlook_le hcond

end Papers.arxiv_2606_11246
