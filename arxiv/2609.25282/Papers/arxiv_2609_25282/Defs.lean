module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štefan Gyürki, "An infinite family of
   intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure",
   arXiv:2609.25282, https://arxiv.org/abs/2609.25282v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Schurian
public import PaperLib.Combinatorics.Digraph.DoublyRegularTournament
public import PaperLib.Combinatorics.Digraph.ExtendedAut
public import PaperLib.FieldTheory.Finite.CarlitzPermutation
public import Mathlib.Data.ZMod.Basic

/-!
# Shared Definitions for `arXiv:2609.25282`

Shared definitions and `@[simp, grind =]` / `_def` / `_iff` API for Štefan Gyürki, *"An infinite
family of intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure"*
(`arXiv:2609.25282`, 2026):

1. `schemeMatrix T R`: the six `(0, 1)`-basis matrices `R₀, ..., R₅` on `V × Fin 2`
   (`MScript35.tex` lines 360--374).
2. `SzekeresVertex p`, `szekeresInfty p`, `IsFourthPower p`, `szekeresCoset p`,
   `szekeresTournament p`: fourth-power cosets in `(ZMod p)ˣ` and the Szekeres tournament `S_p`
   (`MScript35.tex` lines 501--519).
3. `gammaP p` and `gammaPScheme p`: the doubled Szekeres digraph `Γ_p = Γ(S_p)` and its rank-six
   scheme `X(S_p)` (`MScript35.tex` lines 536--541).
4. `intransDRT15` and `rigidDRT23`: explicit doubly regular tournaments of orders `15` and `23`
   witnessing the sporadic Section 3.6 constructions (`MScript35.tex` lines 574--597).
-/

public section

abbrev _root_.Digraph.IsDSRGWith := @PaperLib.Digraph.IsDSRGWith

abbrev _root_.Digraph.IsProperDSRGWith := @PaperLib.Digraph.IsProperDSRGWith

namespace Papers.arxiv_2609_25282

open Digraph

/-! ### 1. Six-Class Basis Matrices on `V × Fin 2` (`MScript35.tex` lines 360--374) -/

/-- The six `(0, 1)`-basis matrices `R₀, ..., R₅` on `V × Fin 2` associated with a digraph `T`
on `V`: `R₀ = [[1, 0], [0, 1]]`, `R₁ = [[0, 1], [1, 0]]`, `R₂ = [[0, Bᵀ], [B, 0]]`,
`R₃ = [[0, B], [Bᵀ, 0]]`, `R₄ = [[B, 0], [0, Bᵀ]]`, `R₅ = [[Bᵀ, 0], [0, B]]`, where
`B = T.adjMatrix R`. -/
@[expose] noncomputable def schemeMatrix {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] [DecidableEq V] : Fin 6 → Matrix (V × Fin 2) (V × Fin 2) R
  | 0 => twoLayerBlock 1 0 0 1
  | 1 => twoLayerBlock 0 1 1 0
  | 2 => twoLayerBlock 0 (Matrix.transpose (T.adjMatrix R)) (T.adjMatrix R) 0
  | 3 => twoLayerBlock 0 (T.adjMatrix R) (Matrix.transpose (T.adjMatrix R)) 0
  | 4 => twoLayerBlock (T.adjMatrix R) 0 0 (Matrix.transpose (T.adjMatrix R))
  | 5 => twoLayerBlock (Matrix.transpose (T.adjMatrix R)) 0 0 (T.adjMatrix R)

/-- Definitional unfolding of `schemeMatrix`. -/
lemma schemeMatrix_def {V : Type*} (T : Digraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] (i : Fin 6) :
    schemeMatrix T R i = match i with
      | 0 => twoLayerBlock 1 0 0 1
      | 1 => twoLayerBlock 0 1 1 0
      | 2 => twoLayerBlock 0 (Matrix.transpose (T.adjMatrix R)) (T.adjMatrix R) 0
      | 3 => twoLayerBlock 0 (T.adjMatrix R) (Matrix.transpose (T.adjMatrix R)) 0
      | 4 => twoLayerBlock (T.adjMatrix R) 0 0 (Matrix.transpose (T.adjMatrix R))
      | 5 => twoLayerBlock (Matrix.transpose (T.adjMatrix R)) 0 0 (T.adjMatrix R) := by
  fin_cases i <;> rfl

/-- Evaluation of `schemeMatrix` at index `0`. -/
@[simp, grind =] theorem schemeMatrix_zero {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] [DecidableEq V] :
    schemeMatrix T R 0 = twoLayerBlock 1 0 0 1 := rfl

/-- Evaluation of `schemeMatrix` at index `1`. -/
@[simp, grind =] theorem schemeMatrix_one {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] [DecidableEq V] :
    schemeMatrix T R 1 = twoLayerBlock 0 1 1 0 := rfl

/-- Evaluation of `schemeMatrix` at index `2`. -/
@[simp, grind =] theorem schemeMatrix_two {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] [DecidableEq V] :
    schemeMatrix T R 2 = twoLayerBlock 0 (Matrix.transpose (T.adjMatrix R)) (T.adjMatrix R) 0 := rfl

/-- Evaluation of `schemeMatrix` at index `3`. -/
@[simp, grind =] theorem schemeMatrix_three {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] [DecidableEq V] :
    schemeMatrix T R 3 = twoLayerBlock 0 (T.adjMatrix R) (Matrix.transpose (T.adjMatrix R)) 0 := rfl

/-- Evaluation of `schemeMatrix` at index `4`. -/
@[simp, grind =] theorem schemeMatrix_four {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] [DecidableEq V] :
    schemeMatrix T R 4 = twoLayerBlock (T.adjMatrix R) 0 0 (Matrix.transpose (T.adjMatrix R)) := rfl

/-- Evaluation of `schemeMatrix` at index `5`. -/
@[simp, grind =] theorem schemeMatrix_five {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] [DecidableEq V] :
    schemeMatrix T R 5 = twoLayerBlock (Matrix.transpose (T.adjMatrix R)) 0 0 (T.adjMatrix R) := rfl

/-! ### 2. Szekeres Tournament Definitions (`MScript35.tex` lines 501--519) -/

/-- Vertex type `(ZMod p × Fin 2) ⊕ Unit` of the Szekeres tournament `S_p`. -/
abbrev SzekeresVertex (p : ℕ) := (ZMod p × Fin 2) ⊕ Unit

/-- The distinguished infinity vertex `∞` of the Szekeres tournament `S_p`. -/
@[expose] def szekeresInfty (p : ℕ) : SzekeresVertex p := Sum.inr ()

lemma szekeresInfty_def (p : ℕ) : szekeresInfty p = Sum.inr () := rfl

/-- `IsFourthPower p a` asserts that `a : ZMod p` is a nonzero fourth power. -/
@[expose] def IsFourthPower (p : ℕ) (a : ZMod p) : Prop :=
  a ≠ 0 ∧ ∃ x : ZMod p, x ^ 4 = a

lemma isFourthPower_def (p : ℕ) (a : ZMod p) :
    IsFourthPower p a = (a ≠ 0 ∧ ∃ x : ZMod p, x ^ 4 = a) := rfl

@[simp, grind =] theorem isFourthPower_iff (p : ℕ) (a : ZMod p) :
    IsFourthPower p a ↔ a ≠ 0 ∧ ∃ x : ZMod p, x ^ 4 = a := .rfl

instance instDecidablePredIsFourthPower (p : ℕ) [NeZero p] :
    DecidablePred (IsFourthPower p) :=
  fun a ↦ inferInstanceAs (Decidable (a ≠ 0 ∧ ∃ x : ZMod p, x ^ 4 = a))

/-- The `k`-th coset `2^k H₄` (`k : ZMod 4`) of the fourth-power subgroup `H₄ ≤ (ZMod p)ˣ`. -/
@[expose] def szekeresCoset (p : ℕ) (k : ZMod 4) (a : ZMod p) : Prop :=
  ∃ x : (ZMod p)ˣ, a = (2 ^ k.val : ZMod p) * (x : ZMod p) ^ 4

lemma szekeresCoset_def (p : ℕ) (k : ZMod 4) (a : ZMod p) :
    szekeresCoset p k a =
      ∃ x : (ZMod p)ˣ, a = (2 ^ k.val : ZMod p) * (x : ZMod p) ^ 4 := rfl

@[grind =] theorem szekeresCoset_iff (p : ℕ) (k : ZMod 4) (a : ZMod p) :
    szekeresCoset p k a ↔
      ∃ x : (ZMod p)ˣ, a = (2 ^ k.val : ZMod p) * (x : ZMod p) ^ 4 := .rfl

instance instDecidableRelSzekeresCoset (p : ℕ) [NeZero p] :
    DecidableRel (szekeresCoset p) :=
  fun k a ↦ inferInstanceAs
    (Decidable (∃ x : (ZMod p)ˣ, a = (2 ^ k.val : ZMod p) * (x : ZMod p) ^ 4))

/-- The Szekeres tournament `S_p` on `(ZMod p × Fin 2) ⊕ Unit` for prime `p ≡ 5 (mod 8)`. -/
@[expose] def szekeresTournament (p : ℕ) : Digraph (SzekeresVertex p) where
  Adj u v := match u, v with
    | Sum.inl (a, 0), Sum.inl (b, 0) => szekeresCoset p 0 (b - a) ∨ szekeresCoset p 1 (b - a)
    | Sum.inl (a, 0), Sum.inl (b, 1) =>
        b = a ∨ szekeresCoset p 0 (b - a) ∨ szekeresCoset p 3 (b - a)
    | Sum.inl (a, 1), Sum.inl (b, 0) => szekeresCoset p 0 (b - a) ∨ szekeresCoset p 3 (b - a)
    | Sum.inl (a, 1), Sum.inl (b, 1) => szekeresCoset p 2 (b - a) ∨ szekeresCoset p 3 (b - a)
    | Sum.inl (_, 1), Sum.inr () => True
    | Sum.inr (), Sum.inl (_, 0) => True
    | _, _ => False

lemma szekeresTournament_def (p : ℕ) :
    szekeresTournament p =
      ⟨fun u v ↦ match u, v with
        | Sum.inl (a, 0), Sum.inl (b, 0) =>
            szekeresCoset p 0 (b - a) ∨ szekeresCoset p 1 (b - a)
        | Sum.inl (a, 0), Sum.inl (b, 1) =>
            b = a ∨ szekeresCoset p 0 (b - a) ∨ szekeresCoset p 3 (b - a)
        | Sum.inl (a, 1), Sum.inl (b, 0) =>
            szekeresCoset p 0 (b - a) ∨ szekeresCoset p 3 (b - a)
        | Sum.inl (a, 1), Sum.inl (b, 1) =>
            szekeresCoset p 2 (b - a) ∨ szekeresCoset p 3 (b - a)
        | Sum.inl (_, 1), Sum.inr () => True
        | Sum.inr (), Sum.inl (_, 0) => True
        | _, _ => False⟩ := rfl

@[simp, grind =] theorem szekeresTournament_adj_zero_zero (p : ℕ) (a b : ZMod p) :
    (szekeresTournament p).Adj (Sum.inl (a, 0)) (Sum.inl (b, 0)) ↔
      szekeresCoset p 0 (b - a) ∨ szekeresCoset p 1 (b - a) := .rfl

@[simp, grind =] theorem szekeresTournament_adj_zero_one (p : ℕ) (a b : ZMod p) :
    (szekeresTournament p).Adj (Sum.inl (a, 0)) (Sum.inl (b, 1)) ↔
      b = a ∨ szekeresCoset p 0 (b - a) ∨ szekeresCoset p 3 (b - a) := .rfl

@[simp, grind =] theorem szekeresTournament_adj_one_zero (p : ℕ) (a b : ZMod p) :
    (szekeresTournament p).Adj (Sum.inl (a, 1)) (Sum.inl (b, 0)) ↔
      szekeresCoset p 0 (b - a) ∨ szekeresCoset p 3 (b - a) := .rfl

@[simp, grind =] theorem szekeresTournament_adj_one_one (p : ℕ) (a b : ZMod p) :
    (szekeresTournament p).Adj (Sum.inl (a, 1)) (Sum.inl (b, 1)) ↔
      szekeresCoset p 2 (b - a) ∨ szekeresCoset p 3 (b - a) := .rfl

@[simp] theorem szekeresTournament_adj_zero_infty (p : ℕ) (a : ZMod p) :
    ¬ (szekeresTournament p).Adj (Sum.inl (a, 0)) (szekeresInfty p) := fun h ↦ h

@[simp] theorem szekeresTournament_adj_one_infty (p : ℕ) (a : ZMod p) :
    (szekeresTournament p).Adj (Sum.inl (a, 1)) (szekeresInfty p) := trivial

@[simp] theorem szekeresTournament_adj_infty_zero (p : ℕ) (b : ZMod p) :
    (szekeresTournament p).Adj (szekeresInfty p) (Sum.inl (b, 0)) := trivial

@[simp] theorem szekeresTournament_adj_infty_one (p : ℕ) (b : ZMod p) :
    ¬ (szekeresTournament p).Adj (szekeresInfty p) (Sum.inl (b, 1)) := fun h ↦ h

@[simp] theorem szekeresTournament_adj_infty_infty (p : ℕ) :
    ¬ (szekeresTournament p).Adj (szekeresInfty p) (szekeresInfty p) := fun h ↦ h

/-! ### 3. Doubling Digraph `Γ(T)` (`[[B, Bᵀ], [B,
  Bᵀ]]`) and `Γ_p` (`MScript35.tex` lines 330--335, 536--541) -/

/-- The doubling digraph `Γ(T)` on `V × Fin 2` in the paper's block convention
`A = [[B, Bᵀ], [B, Bᵀ]]` (`MScript35.tex` lines 330--335), isomorphic to
`Digraph.doublingDigraph T` via swapping the second coordinate `i ↦ 1 - i`. -/
@[expose] def paperDoublingDigraph {V : Type*} (T : Digraph V) : Digraph (V × Fin 2) where
  Adj p q := if q.2 = 0 then T.Adj p.1 q.1 else T.Adj q.1 p.1

lemma paperDoublingDigraph_def {V : Type*} (T : Digraph V) :
    paperDoublingDigraph T =
      ⟨fun p q ↦ if q.2 = 0 then T.Adj p.1 q.1 else T.Adj q.1 p.1⟩ := rfl

@[simp, grind =] theorem paperDoublingDigraph_adj {V : Type*} (T : Digraph V) (p q : V × Fin 2) :
    (paperDoublingDigraph T).Adj p q ↔ if q.2 = 0 then T.Adj p.1 q.1 else T.Adj q.1 p.1 := .rfl

theorem paperDoublingDigraph_adj_zero {V : Type*} (T : Digraph V) (x y : V) (i : Fin 2) :
    (paperDoublingDigraph T).Adj (x, i) (y, 0) ↔ T.Adj x y := by simp

theorem paperDoublingDigraph_adj_one {V : Type*} (T : Digraph V) (x y : V) (i : Fin 2) :
    (paperDoublingDigraph T).Adj (x, i) (y, 1) ↔ T.Adj y x := by simp

/-- The doubled Szekeres digraph `Γ_p = Γ(S_p)` on `SzekeresVertex p × Fin 2`
(`MScript35.tex` lines 536--541). -/
abbrev gammaP (p : ℕ) : Digraph (SzekeresVertex p × Fin 2) :=
  paperDoublingDigraph (szekeresTournament p)

/-- The six-class association scheme `X(S_p)` on `SzekeresVertex p × Fin 2`. -/
noncomputable abbrev gammaPScheme (p : ℕ) :
    Fin 6 → Matrix (SzekeresVertex p × Fin 2) (SzekeresVertex p × Fin 2) ℂ :=
  schemeMatrix (szekeresTournament p) ℂ

/-! ### 4. Sporadic Order-15 and Order-23 Tournaments (`MScript35.tex` lines 574--597) -/

/-- Row bitmask table for the order-`15` intransitive doubly regular tournament `intransDRT15`. -/
@[expose] def intransDRT15Mask (u : Fin 15) : ℕ :=
  (#[254, 5932, 11864, 23728, 14690, 29380, 25994, 19222,
    26669, 20825, 9137, 18019, 3525, 6795, 13335])[u.val]!

/-- Explicit non-vertex-transitive doubly regular tournament of order `15` (`q = 3`), whose
doubling digraph has order `30` (`MScript35.tex` lines 574--579). -/
@[expose] def intransDRT15 : Digraph (Fin 15) where
  Adj u v := (intransDRT15Mask u).testBit v.val

lemma intransDRT15_def :
    intransDRT15 = ⟨fun u v : Fin 15 ↦ (intransDRT15Mask u).testBit v.val⟩ := rfl

@[simp, grind =] theorem intransDRT15_adj (u v : Fin 15) :
    intransDRT15.Adj u v ↔ (intransDRT15Mask u).testBit v.val := .rfl

instance instDecidableRelIntransDRT15Adj : DecidableRel intransDRT15.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((intransDRT15Mask u).testBit v.val))

/-- Row bitmask table for the order-`23` rigid non-self-reversed doubly regular tournament
`rigidDRT23`. -/
@[expose] def rigidDRT23Mask (u : Fin 23) : ℕ :=
  (#[5633792, 8326273, 2782531, 118183, 5509583, 2986519, 4405803, 3435109,
    5161698, 5008414, 866800, 5939509, 3713930, 3621178, 7380082, 1255126,
    6445972, 1595065, 1824844, 6414553, 6883180, 429913, 2536620])[u.val]!

/-- Explicit rigid, non-self-reversed doubly regular tournament of order `23` (`q = 5`),
constructed via a negacyclic Goethals--Seidel skew-Hadamard matrix of order `24`; its doubling
digraph is a rigid proper DSRG with parameters `(46, 22, 11, 10, 11)`
(`MScript35.tex` lines 581--597). -/
@[expose] def rigidDRT23 : Digraph (Fin 23) where
  Adj u v := (rigidDRT23Mask u).testBit v.val

lemma rigidDRT23_def :
    rigidDRT23 = ⟨fun u v : Fin 23 ↦ (rigidDRT23Mask u).testBit v.val⟩ := rfl

@[simp, grind =] theorem rigidDRT23_adj (u v : Fin 23) :
    rigidDRT23.Adj u v ↔ (rigidDRT23Mask u).testBit v.val := .rfl

instance instDecidableRelRigidDRT23Adj : DecidableRel rigidDRT23.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((rigidDRT23Mask u).testBit v.val))

end Papers.arxiv_2609_25282
