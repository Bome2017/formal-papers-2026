module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm `Direachability` and Lemma 2.1 (`lem:reachability-correctness`)

This module formalizes the recursive DAG algorithm `Direachability` and its correctness proof from
Section 2 of Shimon Kogan and Merav Parter, *Multi-Source Reachability in Near-Optimal Time*
(`arXiv:2606.25612`, `main.tex:513-563`):

* `direachabilityLiteral` and `direachabilityLiteral_counterexample`: the literal pseudocode of
  `main.tex:524-541` drops direct `S → V_r` edges in Step 5 (and `S → V_ℓ` edges in Step 3),
  yielding a compiling counterexample on the 2-vertex DAG `0 → 1`.
* `direachability`: the repaired divide-and-conquer algorithm retaining source-to-interval edges
  in Steps 3 and 5, parameterized by any valid witness-multiplication subroutine `witMul`.
* `right_reachability_iff` (`eq:right-reachability`, `main.tex:558`) and
  `lem_reachability_correctness` (`lem:reachability-correctness`, `main.tex:545-563`): exact
  non-reflexive reachability and acyclic predecessor-matrix correctness on DAGs of size `2^k`.
* `padDigraph`: padding an arbitrary `n`-vertex DAG to `N ≥ n` vertices (`main.tex:514` footnote).
* `direachabilityIter` and `direachabilityIter_correct`: flat in-order binary-tree iterative
  execution computing the exact same reachability relation, used directly by the Word-RAM backend.
-/

public section

namespace Papers.arxiv_2606_25612

/-! ### Witness-multiplication oracle type and canonical fallback -/

/-- Type of a witness-multiplication routine taking Boolean matrices `A : a × b` and `B : b × c`
and returning a witness matrix `W : a × c → Option (Fin b)`. -/
abbrev WitnessMulFn : Type :=
  ∀ {a b c : ℕ}, Matrix (Fin a) (Fin b) Bool → Matrix (Fin b) (Fin c) Bool →
    Matrix (Fin a) (Fin c) (Option (Fin b))

/-- Correctness predicate for a witness-multiplication routine. -/
@[expose] def IsValidWitnessMul (witMul : WitnessMulFn) : Prop :=
  ∀ {a b c : ℕ} (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool),
    IsWitnessMatrix A B (witMul A B)

/-- Canonical witness-multiplication function selecting the smallest witness index. -/
@[expose] def canonicalWitnessMul : WitnessMulFn := fun {_ b _} A B ↦
  Matrix.of fun i j ↦ (List.finRange b).find? fun k ↦ A i k && B k j

/-- `canonicalWitnessMul` is a valid witness-multiplication function. -/
theorem isValidWitnessMul_canonical : IsValidWitnessMul canonicalWitnessMul := by
  intro a b c A B i j
  constructor
  · intro hnone
    simp only [canonicalWitnessMul, Matrix.of_apply, List.find?_eq_none] at hnone
    rw [Bool.eq_false_iff]
    intro htrue
    rw [boolMatMul_eq_true_iff] at htrue
    obtain ⟨k, hA, hB⟩ := htrue
    have := hnone k (List.mem_finRange k)
    simp [hA, hB] at this
  · intro k hsome
    simp only [canonicalWitnessMul, Matrix.of_apply] at hsome
    have hspec := List.find?_some hsome
    simpa [Bool.and_eq_true] using hspec

/-! ### Literal pseudocode counterexample (`main.tex:524-541`) -/

/-- Helper embedding of a subinterval `[lo, lo + m)` into `Fin n`. -/
@[expose] def intervalVertex {n : ℕ} (lo m : ℕ) (h : lo + m ≤ n) (j : Fin m) : Fin n :=
  ⟨lo + j.val, by omega⟩

/-- Literal translation of Algorithm `Direachability` (`main.tex:524-541`) on interval
`[lo, lo + 2^d)`: Step 3 restricts to `G[V_ℓ]` alone and Step 5 forms
`E_r = E(G[V_r]) ∪ ({(s_i, u'_j) | Z(i, j) = 1} \ E(G))`. -/
@[expose] noncomputable def direachabilityLiteral (witMul : WitnessMulFn) {n a : ℕ}
    (G : Digraph (Fin n)) (S : Fin a → Fin n) :
    (d lo : ℕ) → (lo + 2 ^ d ≤ n) →
      Matrix (Fin a) (Fin (2 ^ d)) Bool × Matrix (Fin a) (Fin (2 ^ d)) (Option (Fin n))
  | 0, lo, h =>
    let v : Fin n := ⟨lo, by omega⟩
    let R : Matrix (Fin a) (Fin 1) Bool := Matrix.of fun i _ ↦
      by classical exact decide (G.Adj (S i) v)
    let P : Matrix (Fin a) (Fin 1) (Option (Fin n)) := Matrix.of fun i _ ↦
      if R i 0 then some (S i) else none
    (R, P)
  | d + 1, lo, h =>
    let mid := lo + 2 ^ d
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hle : lo + 2 ^ d ≤ n := by have := Nat.two_pow_pos d; omega
    have hre : mid + 2 ^ d ≤ n := by dsimp only [mid]; omega
    let Gₗ : Digraph (Fin n) :=
      { Adj := fun u v ↦ G.Adj u v ∧ lo ≤ u.val ∧ u.val < mid ∧ lo ≤ v.val ∧ v.val < mid }
    let resₗ := direachabilityLiteral witMul Gₗ S d lo hle
    let Rₗ := resₗ.1
    let Pₗ := resₗ.2
    let Eₗᵣ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) Bool :=
      Matrix.of fun x y ↦ by
        classical exact decide (G.Adj (intervalVertex lo (2 ^ d) hle x)
          (intervalVertex mid (2 ^ d) hre y))
    let W := witMul Rₗ Eₗᵣ
    let Eshort : Fin n → Fin n → Prop := fun u v ↦
      (∃ i : Fin a, ∃ j : Fin (2 ^ d),
        u = S i ∧ v = intervalVertex mid (2 ^ d) hre j ∧ (W i j).isSome = true) ∧ ¬ G.Adj u v
    let Gᵣ : Digraph (Fin n) :=
      { Adj := fun u v ↦
          (G.Adj u v ∧ mid ≤ u.val ∧ u.val < lo + 2 ^ (d + 1) ∧
            mid ≤ v.val ∧ v.val < lo + 2 ^ (d + 1)) ∨ Eshort u v }
    let resᵣ := direachabilityLiteral witMul Gᵣ S d mid hre
    let Rᵣ := resᵣ.1
    let Pᵣ' : Matrix (Fin a) (Fin (2 ^ d)) (Option (Fin n)) := Matrix.of fun i j ↦
      by
        classical
        exact if (W i j).isSome ∧ ¬ G.Adj (S i) (intervalVertex mid (2 ^ d) hre j)
          then (W i j).map (intervalVertex lo (2 ^ d) hle)
          else resᵣ.2 i j
    let R : Matrix (Fin a) (Fin (2 ^ (d + 1))) Bool :=
      Matrix.of fun i j ↦ concatCols Rₗ Rᵣ i (Fin.cast hpow j)
    let P : Matrix (Fin a) (Fin (2 ^ (d + 1))) (Option (Fin n)) :=
      Matrix.of fun i j ↦ concatCols Pₗ Pᵣ' i (Fin.cast hpow j)
    (R, P)

/-- **Counterexample to the literal pseudocode (`main.tex:537`)**: on the 2-vertex topologically
ordered DAG `0 → 1` (`twoVertexEdgeDAG`) with source `S = [0]`, for every witness-multiplication
function `witMul`, `direachabilityLiteral` reports vertex `1` unreachable from `0`, even though
`Reachable twoVertexEdgeDAG 0 1` holds. -/
theorem direachabilityLiteral_counterexample (witMul : WitnessMulFn) :
    let S : Fin 1 → Fin 2 := fun _ ↦ 0
    (direachabilityLiteral witMul twoVertexEdgeDAG S 1 0 (by decide)).1 0 1 = false ∧
      Reachable twoVertexEdgeDAG (S 0) 1 := by
  intro S
  refine ⟨?_, Reachable.single ⟨rfl, rfl⟩⟩
  have hpow : 2 ^ 1 = 2 ^ 0 + 2 ^ 0 := rfl
  change concatCols _ _ 0 (Fin.cast hpow (1 : Fin 2)) = false
  have hcast : Fin.cast hpow (1 : Fin 2) = ⟨2 ^ 0 + (0 : Fin (2 ^ 0)).val, by decide⟩ := rfl
  rw [hcast, concatCols_right]
  classical
  dsimp only [direachabilityLiteral, Matrix.of_apply]
  rw [decide_eq_false_iff_not]
  rintro (⟨_, h10, _⟩ | ⟨_, hnot⟩)
  · exact absurd h10 (by simp [S])
  · exact hnot ⟨rfl, rfl⟩

/-! ### Repaired Algorithm `Direachability` and Lemma 2.1 (`lem:reachability-correctness`) -/

/-- Recursive subinstance invariant for `direachability` on interval `[lo, lo + m)`:
1. `G` is topologically ordered (`u < v` on every edge);
2. every edge of `G` has target in `[lo, lo + m)`;
3. every edge of `G` has source in `[lo, lo + m)` or in `range S`. -/
@[expose] def ValidSubinstance {n a : ℕ} (G : Digraph (Fin n)) (S : Fin a → Fin n)
    (lo m : ℕ) : Prop :=
  IsTopoOrdered G ∧
  (∀ u v : Fin n, G.Adj u v → lo ≤ v.val ∧ v.val < lo + m) ∧
  (∀ u v : Fin n, G.Adj u v → lo ≤ u.val ∨ ∃ i : Fin a, S i = u)

/-- Any topologically ordered digraph on `Fin n` satisfies `ValidSubinstance` on `[0, n)`. -/
theorem validSubinstance_full {n a : ℕ} {G : Digraph (Fin n)} (hG : IsTopoOrdered G)
    (S : Fin a → Fin n) : ValidSubinstance G S 0 n :=
  ⟨hG, fun _ v _ ↦ ⟨Nat.zero_le _, by omega⟩, fun u _ _ ↦ Or.inl (Nat.zero_le u.val)⟩

/-- In a `ValidSubinstance G S lo m`, every reachable target lies in `[lo, lo + m)`. -/
theorem ValidSubinstance.target_mem {n a : ℕ} {G : Digraph (Fin n)} {S : Fin a → Fin n}
    {lo m : ℕ} (hV : ValidSubinstance G S lo m) {u v : Fin n} (h : Reachable G u v) :
    lo ≤ v.val ∧ v.val < lo + m := by
  cases h with
  | single hadj => exact hV.2.1 _ _ hadj
  | tail _ hadj => exact hV.2.1 _ _ hadj

/-- Left subinstance `G_ℓ` for Step 3 of `direachability`: keeps all edges of `G` entering
`[lo, lo + 2^d)` (both internal `V_ℓ × V_ℓ` edges and source-to-`V_ℓ` edges). -/
@[expose] def leftSubgraph {n : ℕ} (G : Digraph (Fin n)) (mid : ℕ) : Digraph (Fin n) where
  Adj u v := G.Adj u v ∧ v.val < mid

/-- Right augmented graph `G_r` for Steps 5–6 of `direachability`: keeps `E(G[V_r])`, retains
source edges `E(G) ∩ (S × V_r)`, and adds shortcut edges from `Z_{ℓ → r}`. -/
@[expose] def rightAugmentedGraph {n a d : ℕ} (G : Digraph (Fin n)) (S : Fin a → Fin n)
    (mid hi : ℕ) (hre : mid + 2 ^ d ≤ n) (Z : Matrix (Fin a) (Fin (2 ^ d)) Bool) :
    Digraph (Fin n) where
  Adj u v :=
    (mid ≤ v.val ∧ v.val < hi) ∧
    ((mid ≤ u.val ∧ G.Adj u v) ∨
      (∃ i : Fin a, S i = u ∧
        (G.Adj u v ∨ ∃ j : Fin (2 ^ d), v = intervalVertex mid (2 ^ d) hre j ∧ Z i j = true)))

/-- Repaired Algorithm `Direachability` (`main.tex:522-541`), retaining `S → V_ℓ` edges in Step 3
and `S → V_r` edges in Step 5 while augmenting `G_r` with shortcut edges from `Z_{ℓ → r}` and
updating shortcut predecessors in Step 7. -/
@[expose] noncomputable def direachability (witMul : WitnessMulFn) {n a : ℕ}
    (G : Digraph (Fin n)) (S : Fin a → Fin n) :
    (d lo : ℕ) → (lo + 2 ^ d ≤ n) →
      Matrix (Fin a) (Fin (2 ^ d)) Bool × Matrix (Fin a) (Fin (2 ^ d)) (Option (Fin n))
  | 0, lo, h =>
    let v : Fin n := ⟨lo, by omega⟩
    let R : Matrix (Fin a) (Fin 1) Bool := Matrix.of fun i _ ↦
      by classical exact decide (G.Adj (S i) v)
    let P : Matrix (Fin a) (Fin 1) (Option (Fin n)) := Matrix.of fun i _ ↦
      if R i 0 then some (S i) else none
    (R, P)
  | d + 1, lo, h =>
    let mid := lo + 2 ^ d
    let hi := lo + 2 ^ (d + 1)
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hle : lo + 2 ^ d ≤ n := by have := Nat.two_pow_pos d; omega
    have hre : mid + 2 ^ d ≤ n := by dsimp only [mid]; omega
    let Gₗ := leftSubgraph G mid
    let resₗ := direachability witMul Gₗ S d lo hle
    let Rₗ := resₗ.1
    let Pₗ := resₗ.2
    let Eₗᵣ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) Bool :=
      Matrix.of fun x y ↦ by
        classical exact decide (G.Adj (intervalVertex lo (2 ^ d) hle x)
          (intervalVertex mid (2 ^ d) hre y))
    let W := witMul Rₗ Eₗᵣ
    let Z : Matrix (Fin a) (Fin (2 ^ d)) Bool := Matrix.of fun i j ↦ (W i j).isSome
    let Gᵣ := rightAugmentedGraph G S mid hi hre Z
    let resᵣ := direachability witMul Gᵣ S d mid hre
    let Rᵣ := resᵣ.1
    let Pᵣ : Matrix (Fin a) (Fin (2 ^ d)) (Option (Fin n)) := Matrix.of fun i j ↦
      by
        classical
        exact if Z i j = true ∧ ¬ G.Adj (S i) (intervalVertex mid (2 ^ d) hre j)
          then (W i j).map (intervalVertex lo (2 ^ d) hle)
          else resᵣ.2 i j
    let R : Matrix (Fin a) (Fin (2 ^ (d + 1))) Bool :=
      Matrix.of fun i j ↦ concatCols Rₗ Rᵣ i (Fin.cast hpow j)
    let P : Matrix (Fin a) (Fin (2 ^ (d + 1))) (Option (Fin n)) :=
      Matrix.of fun i j ↦ concatCols Pₗ Pᵣ i (Fin.cast hpow j)
    (R, P)

/-- `leftSubgraph G (lo + 2^d)` preserves `ValidSubinstance`. -/
theorem validSubinstance_leftSubgraph {n a d lo : ℕ} {G : Digraph (Fin n)} {S : Fin a → Fin n}
    (hV : ValidSubinstance G S lo (2 ^ (d + 1))) :
    ValidSubinstance (leftSubgraph G (lo + 2 ^ d)) S lo (2 ^ d) :=
  ⟨fun u v h ↦ hV.1 u v h.1, fun u v h ↦ ⟨(hV.2.1 u v h.1).1, h.2⟩,
    fun u v h ↦ hV.2.2 u v h.1⟩

/-- Reachability to any vertex in `[lo, mid)` is identical in `leftSubgraph G mid` and `G`. -/
theorem reachable_leftSubgraph_iff {n : ℕ} {G : Digraph (Fin n)} (hG : IsTopoOrdered G)
    {mid : ℕ} {u v : Fin n} (hv : v.val < mid) :
    Reachable (leftSubgraph G mid) u v ↔ Reachable G u v := by
  constructor
  · exact Reachable.mono (G := leftSubgraph G mid) (H := G) fun _ _ h ↦ h.1
  · intro h
    induction h with
    | single hadj => exact Reachable.single ⟨hadj, hv⟩
    | @tail w y h₁ h₂ ih =>
      have hw : w.val < mid := lt_trans (hG w y h₂) hv
      exact Reachable.tail (ih hw) ⟨h₂, hv⟩

/-- Key equivalence **Eq. (2.2)** (`eq:right-reachability`, `main.tex:558`): under the left-half
reachability invariant for `Z`, a right-half vertex `v ∈ [mid, hi)` is reachable from `S i` in
`rightAugmentedGraph` iff it is reachable from `S i` in `G`. -/
theorem right_reachability_iff {n a d lo : ℕ} {G : Digraph (Fin n)} {S : Fin a → Fin n}
    (hV : ValidSubinstance G S lo (2 ^ (d + 1)))
    (hle : lo + 2 ^ d ≤ n) (hre : lo + 2 ^ d + 2 ^ d ≤ n)
    {Z : Matrix (Fin a) (Fin (2 ^ d)) Bool}
    (hZ : ∀ (i : Fin a) (j : Fin (2 ^ d)),
      Z i j = true ↔ ∃ x : Fin (2 ^ d),
        Reachable G (S i) (intervalVertex lo (2 ^ d) hle x) ∧
          G.Adj (intervalVertex lo (2 ^ d) hle x)
            (intervalVertex (lo + 2 ^ d) (2 ^ d) hre j)) :
    let mid := lo + 2 ^ d
    let hi := lo + 2 ^ (d + 1)
    let Gᵣ := rightAugmentedGraph G S mid hi hre Z
    ValidSubinstance Gᵣ S mid (2 ^ d) ∧
    ∀ (i : Fin a) (j : Fin (2 ^ d)),
      Reachable Gᵣ (S i) (intervalVertex mid (2 ^ d) hre j) ↔
        Reachable G (S i) (intervalVertex mid (2 ^ d) hre j) := by
  intro mid hi Gᵣ
  have hhi : hi = mid + 2 ^ d := by dsimp only [hi, mid]; rw [pow_succ]; omega
  have hGᵣ_to_G : ∀ u v : Fin n, Gᵣ.Adj u v → Reachable G u v := by
    intro u v h
    rcases h.2 with ⟨_, hadj⟩ | ⟨i, rfl, hadj | ⟨j, rfl, hZij⟩⟩
    · exact Reachable.single hadj
    · exact Reachable.single hadj
    · obtain ⟨x, hreach, hadj⟩ := (hZ i j).mp hZij
      exact Reachable.tail hreach hadj
  have hVᵣ : ValidSubinstance Gᵣ S mid (2 ^ d) := by
    refine ⟨fun u v h ↦ hV.1.lt_of_reachable (hGᵣ_to_G u v h),
      fun u v h ↦ ⟨h.1.1, by have := h.1.2; omega⟩, fun u v h ↦ ?_⟩
    rcases h.2 with ⟨hu, _⟩ | ⟨i, hSi, _⟩
    · exact Or.inl hu
    · exact Or.inr ⟨i, hSi⟩
  refine ⟨hVᵣ, fun i j ↦ ⟨fun hreach ↦ ?_, fun h ↦ ?_⟩⟩
  · generalize hv_eq : intervalVertex mid (2 ^ d) hre j = v at hreach
    clear hv_eq
    induction hreach with
    | single hadj => exact hGᵣ_to_G _ _ hadj
    | tail _ hadj ih => exact ih.trans (hGᵣ_to_G _ _ hadj)
  · suffices ∀ v : Fin n, mid ≤ v.val → v.val < hi → Reachable G (S i) v → Reachable Gᵣ (S i) v by
      exact this (intervalVertex mid (2 ^ d) hre j) (by simp [intervalVertex])
        (by simp [intervalVertex]; omega) h
    intro v hvlo hvhi hreach
    induction hreach with
    | @single v hadj =>
      exact Reachable.single ⟨⟨hvlo, hvhi⟩, Or.inr ⟨i, rfl, Or.inl hadj⟩⟩
    | @tail w v h₁ h₂ ih =>
      have hw := hV.target_mem h₁
      by_cases hwmid : w.val < mid
      · have hw_eq : w = intervalVertex lo (2 ^ d) hle ⟨w.val - lo, by omega⟩ := by
          ext; simp [intervalVertex]; omega
        have hv_eq : v = intervalVertex mid (2 ^ d) hre ⟨v.val - mid, by omega⟩ := by
          ext; simp [intervalVertex]; omega
        have hZtrue : Z i ⟨v.val - mid, by omega⟩ = true := by
          rw [hZ]
          refine ⟨⟨w.val - lo, by omega⟩, ?_, ?_⟩
          · rwa [← hw_eq]
          · rwa [← hw_eq, ← hv_eq]
        exact Reachable.single ⟨⟨hvlo, hvhi⟩,
          Or.inr ⟨i, rfl, Or.inr ⟨⟨v.val - mid, by omega⟩, hv_eq, hZtrue⟩⟩⟩
      · have hw_ge : mid ≤ w.val := by omega
        have hw_lt : w.val < hi := by omega
        exact Reachable.tail (ih hw_ge hw_lt) ⟨⟨hvlo, hvhi⟩, Or.inl ⟨hw_ge, h₂⟩⟩

/-- Interval predecessor specification returned by `direachability` on `[lo, lo + 2^d)`. -/
@[expose] def IsIntervalPredecessor {n a m : ℕ} (G : Digraph (Fin n)) (S : Fin a → Fin n)
    (lo : ℕ) (h : lo + m ≤ n) (R : Matrix (Fin a) (Fin m) Bool)
    (P : Matrix (Fin a) (Fin m) (Option (Fin n))) : Prop :=
  ∀ (i : Fin a) (j : Fin m),
    (R i j = false → P i j = none) ∧
    (R i j = true → ∃ w : Fin n, P i j = some w ∧ G.Adj w (intervalVertex lo m h j) ∧
      (w = S i ∨ Reachable G (S i) w))

/-- Inductive correctness theorem for `direachability` on any `ValidSubinstance` of size `2^d`
(proof of **Lemma 2.1**, `lem:reachability-correctness`, `main.tex:545-563`). -/
theorem direachability_correct_sub {witMul : WitnessMulFn} (hWit : IsValidWitnessMul witMul)
    {n a : ℕ} (S : Fin a → Fin n) :
    ∀ (d lo : ℕ) (h : lo + 2 ^ d ≤ n) (G : Digraph (Fin n)),
      ValidSubinstance G S lo (2 ^ d) →
      let res := direachability witMul G S d lo h
      (∀ (i : Fin a) (j : Fin (2 ^ d)),
        res.1 i j = true ↔ Reachable G (S i) (intervalVertex lo (2 ^ d) h j)) ∧
      IsIntervalPredecessor G S lo h res.1 res.2
  | 0, lo, h, G, hV => by
    intro res
    have hbase : ∀ (i : Fin a) (j : Fin (2 ^ 0)),
        Reachable G (S i) (intervalVertex lo (2 ^ 0) h j) ↔
          G.Adj (S i) (intervalVertex lo (2 ^ 0) h j) := by
      intro i j
      constructor
      · intro hreach
        cases hreach with
        | single hadj => exact hadj
        | @tail w _ h₁ h₂ =>
          have hw := hV.target_mem h₁
          have hlt : w.val < (intervalVertex lo (2 ^ 0) h j).val := hV.1 w _ h₂
          have hj0 : j.val = 0 := by omega
          simp only [intervalVertex, hj0, Nat.add_zero] at hlt
          omega
      · exact Reachable.single
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hj : j = 0 := Fin.ext (by omega)
      subst hj
      have hres1 : res.1 i 0 = true ↔ G.Adj (S i) (intervalVertex lo (2 ^ 0) h 0) := by
        simp [res, direachability, intervalVertex]
      rw [hres1, hbase i 0]
    · have hj : j = 0 := Fin.ext (by omega)
      subst hj
      have hres2 : res.2 i 0 = if res.1 i 0 then some (S i) else none := rfl
      constructor
      · intro hfalse
        rw [hres2, hfalse]; rfl
      · intro htrue
        have hadj : G.Adj (S i) (intervalVertex lo (2 ^ 0) h 0) := by
          have hres1 : res.1 i 0 = true ↔ G.Adj (S i) (intervalVertex lo (2 ^ 0) h 0) := by
            simp [res, direachability, intervalVertex]
          exact hres1.mp htrue
        exact ⟨S i, by rw [hres2, htrue]; rfl, hadj, Or.inl rfl⟩
  | d + 1, lo, h, G, hV => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hle : lo + 2 ^ d ≤ n := by have := Nat.two_pow_pos d; omega
    have hre : lo + 2 ^ d + 2 ^ d ≤ n := by omega
    set mid := lo + 2 ^ d
    set hi := lo + 2 ^ (d + 1)
    set Gₗ := leftSubgraph G mid
    have hVₗ : ValidSubinstance Gₗ S lo (2 ^ d) := validSubinstance_leftSubgraph hV
    obtain ⟨hRₗ_sub, hPₗ_sub⟩ := direachability_correct_sub hWit S d lo hle Gₗ hVₗ
    set resₗ := direachability witMul Gₗ S d lo hle
    set Rₗ := resₗ.1
    set Pₗ := resₗ.2
    have hRₗ : ∀ (i : Fin a) (x : Fin (2 ^ d)),
        Rₗ i x = true ↔ Reachable G (S i) (intervalVertex lo (2 ^ d) hle x) := by
      intro i x
      rw [hRₗ_sub i x, reachable_leftSubgraph_iff hV.1 (by simp [intervalVertex, mid])]
    set Eₗᵣ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) Bool :=
      Matrix.of fun x y ↦ by
        classical exact decide (G.Adj (intervalVertex lo (2 ^ d) hle x)
          (intervalVertex mid (2 ^ d) hre y))
    set W := witMul Rₗ Eₗᵣ
    set Z : Matrix (Fin a) (Fin (2 ^ d)) Bool := Matrix.of fun i j ↦ (W i j).isSome
    have hW : IsWitnessMatrix Rₗ Eₗᵣ W := hWit Rₗ Eₗᵣ
    have hZ : ∀ (i : Fin a) (j : Fin (2 ^ d)),
        Z i j = true ↔ ∃ x : Fin (2 ^ d),
          Reachable G (S i) (intervalVertex lo (2 ^ d) hle x) ∧
            G.Adj (intervalVertex lo (2 ^ d) hle x) (intervalVertex mid (2 ^ d) hre j) := by
      intro i j
      simp only [Z, Matrix.of_apply, hW.isSome_iff, boolMatMul_eq_true_iff, hRₗ]
      constructor
      · rintro ⟨x, hx, hE⟩
        exact ⟨x, hx, by classical simpa [Eₗᵣ] using hE⟩
      · rintro ⟨x, hx, hadj⟩
        exact ⟨x, hx, by classical simpa [Eₗᵣ] using hadj⟩
    obtain ⟨hVᵣ, hRight⟩ := right_reachability_iff hV hle hre hZ
    set Gᵣ := rightAugmentedGraph G S mid hi hre Z
    obtain ⟨hRᵣ_sub, hPᵣ_sub⟩ := direachability_correct_sub hWit S d mid hre Gᵣ hVᵣ
    set resᵣ := direachability witMul Gᵣ S d mid hre
    set Rᵣ := resᵣ.1
    have hRᵣ : ∀ (i : Fin a) (j : Fin (2 ^ d)),
        Rᵣ i j = true ↔ Reachable G (S i) (intervalVertex mid (2 ^ d) hre j) := by
      intro i j
      rw [hRᵣ_sub i j, hRight i j]
    intro res
    have hres_R : ∀ (i : Fin a) (j : Fin (2 ^ (d + 1))),
        res.1 i j = concatCols Rₗ Rᵣ i (Fin.cast hpow j) := fun _ _ ↦ rfl
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [hres_R]
      by_cases hj : j.val < 2 ^ d
      · have hcast : Fin.cast hpow j = ⟨(⟨j.val, hj⟩ : Fin (2 ^ d)).val, by omega⟩ := rfl
        rw [hcast, concatCols_left, hRₗ]
        rfl
      · have hcast : Fin.cast hpow j =
            ⟨2 ^ d + (⟨j.val - 2 ^ d, by omega⟩ : Fin (2 ^ d)).val, by omega⟩ := by
          ext; simp; omega
        rw [hcast, concatCols_right, hRᵣ]
        have hv : intervalVertex mid (2 ^ d) hre ⟨j.val - 2 ^ d, by omega⟩ =
            intervalVertex lo (2 ^ (d + 1)) h j := by
          ext; simp [intervalVertex, mid]; omega
        rw [hv]
    · by_cases hj : j.val < 2 ^ d
      · set jₗ : Fin (2 ^ d) := ⟨j.val, hj⟩
        have hcast : Fin.cast hpow j = ⟨jₗ.val, by omega⟩ := rfl
        have hv : intervalVertex lo (2 ^ d) hle jₗ = intervalVertex lo (2 ^ (d + 1)) h j := rfl
        have hReq : res.1 i j = Rₗ i jₗ := by rw [hres_R, hcast, concatCols_left]
        have hPeq : res.2 i j = Pₗ i jₗ := by
          change concatCols Pₗ _ i (Fin.cast hpow j) = Pₗ i jₗ
          rw [hcast, concatCols_left]
        rw [hReq, hPeq, ← hv]
        constructor
        · exact (hPₗ_sub i jₗ).1
        · intro htrue
          obtain ⟨w, hPw, hadjₗ, hreachₗ⟩ := (hPₗ_sub i jₗ).2 htrue
          refine ⟨w, hPw, hadjₗ.1, ?_⟩
          rcases hreachₗ with rfl | hrl
          · exact Or.inl rfl
          · exact Or.inr (Reachable.mono (G := Gₗ) (H := G) (fun _ _ h ↦ h.1) hrl)
      · set jᵣ : Fin (2 ^ d) := ⟨j.val - 2 ^ d, by omega⟩
        have hcast : Fin.cast hpow j = ⟨2 ^ d + jᵣ.val, by omega⟩ := by
          ext; simp [jᵣ]; omega
        have hv : intervalVertex mid (2 ^ d) hre jᵣ = intervalVertex lo (2 ^ (d + 1)) h j := by
          ext; simp [intervalVertex, mid, jᵣ]; omega
        have hReq : res.1 i j = Rᵣ i jᵣ := by rw [hres_R, hcast, concatCols_right]
        have hPeq : res.2 i j =
            (by classical
              exact if Z i jᵣ = true ∧ ¬ G.Adj (S i) (intervalVertex mid (2 ^ d) hre jᵣ)
                then (W i jᵣ).map (intervalVertex lo (2 ^ d) hle)
                else resᵣ.2 i jᵣ) := by
          change concatCols Pₗ _ i (Fin.cast hpow j) = _
          rw [hcast, concatCols_right]
          rfl
        rw [hReq, hPeq, ← hv]
        classical
        constructor
        · intro hfalse
          have hZfalse : Z i jᵣ = false := by
            by_contra hZt
            have hZt' : Z i jᵣ = true := by cases hZ' : Z i jᵣ <;> simp_all
            obtain ⟨x, hx, hadj⟩ := (hZ i jᵣ).mp hZt'
            have hRr_true : Rᵣ i jᵣ = true := (hRᵣ i jᵣ).mpr (Reachable.tail hx hadj)
            rw [hRr_true] at hfalse
            exact Bool.false_ne_true hfalse.symm
          simp [hZfalse, (hPᵣ_sub i jᵣ).1 hfalse]
        · intro htrue
          split_ifs with hshort
          · have hsome : (W i jᵣ).isSome = true := hshort.1
            obtain ⟨x, hWx⟩ := Option.isSome_iff_exists.mp hsome
            obtain ⟨hRlx, hEx⟩ := (hW i jᵣ).2 x hWx
            refine ⟨intervalVertex lo (2 ^ d) hle x, by simp [hWx], ?_, Or.inr ((hRₗ i x).mp hRlx)⟩
            simpa [Eₗᵣ] using hEx
          · obtain ⟨w, hPw, hadjᵣ, hreachᵣ⟩ := (hPᵣ_sub i jᵣ).2 htrue
            have hGadj : G.Adj w (intervalVertex mid (2 ^ d) hre jᵣ) := by
              rcases hadjᵣ.2 with ⟨_, hG⟩ | ⟨i', hSi', hG | ⟨j', hj', hZi'⟩⟩
              · exact hG
              · exact hG
              · have hwlt : w.val < mid := by
                  obtain ⟨x, hx, _⟩ := (hZ i' j').mp hZi'
                  have hlt := hV.1.lt_of_reachable hx
                  have hxlt : (intervalVertex lo (2 ^ d) hle x).val < mid := by
                    simp [intervalVertex, mid]
                  rw [← hSi']
                  exact lt_trans hlt hxlt
                have hw_eq : w = S i := by
                  rcases hreachᵣ with h | h
                  · exact h
                  · have := hVᵣ.target_mem h
                    omega
                subst hw_eq
                have hj'_eq : j' = jᵣ := by
                  ext
                  have := congrArg Fin.val hj'
                  simp only [intervalVertex] at this
                  omega
                subst hj'_eq
                have hZi : Z i jᵣ = true := by
                  rw [hZ]
                  obtain ⟨x, hx, hadjx⟩ := (hZ i' jᵣ).mp hZi'
                  rw [hSi'] at hx
                  exact ⟨x, hx, hadjx⟩
                by_contra hnotG
                exact hshort ⟨hZi, hnotG⟩
            refine ⟨w, hPw, hGadj, ?_⟩
            rcases hreachᵣ with rfl | hr
            · exact Or.inl rfl
            · exact Or.inr (by
                have hw := hVᵣ.target_mem hr
                have hw_eq : w = intervalVertex mid (2 ^ d) hre ⟨w.val - mid, by omega⟩ := by
                  ext; simp [intervalVertex]; omega
                rw [hw_eq] at hr ⊢
                exact (hRight i ⟨w.val - mid, by omega⟩).mp hr)

/-- **Lemma 2.1 (`lem:reachability-correctness`, `main.tex:545-563`)**:
For any topologically ordered DAG `G` on `2^k` vertices, any sources `S : Fin a → Fin (2^k)`, and
any valid witness multiplication routine `witMul`, `direachability witMul G S k 0 (by simp)`
outputs:
1. the exact non-reflexive reachability matrix `R` (`R i j = true ↔ Reachable G (S i) j`), and
2. an acyclic path-recovering predecessor matrix `P` for `R`. -/
theorem lem_reachability_correctness {witMul : WitnessMulFn} (hWit : IsValidWitnessMul witMul)
    {k a : ℕ} {G : Digraph (Fin (2 ^ k))} (hG : IsTopoOrdered G) (S : Fin a → Fin (2 ^ k)) :
    let res := direachability witMul G S k 0 (by simp)
    (∀ i j, res.1 i j = true ↔ Reachable G (S i) j) ∧
    IsAcyclicPredecessorMatrix G S res.1 res.2 := by
  intro res
  obtain ⟨hR, hP⟩ := direachability_correct_sub hWit S k 0 (by simp) G (validSubinstance_full hG S)
  have hR' : ∀ i j, res.1 i j = true ↔ Reachable G (S i) j := fun i j ↦ by
    simpa [intervalVertex] using hR i j
  have hP' : IsPredecessorMatrix G S res.1 res.2 := by
    intro i j
    refine ⟨(hP i j).1, fun htrue ↦ ?_⟩
    obtain ⟨w, hPw, hadj, hreach⟩ := (hP i j).2 htrue
    have hadj' : G.Adj w j := by simpa [intervalVertex] using hadj
    refine ⟨w, hPw, hadj', ?_⟩
    rcases hreach with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr ((hR' i w).mpr hr)
  exact ⟨hR', hP'.toAcyclic_of_isTopoOrdered hG⟩

/-! ### Power-of-two padding for arbitrary DAGs (`main.tex:514` footnote) -/

/-- Pad an `n`-vertex digraph with isolated vertices to `N ≥ n` vertices (`main.tex:514`
footnote). -/
@[expose] def padDigraph {n : ℕ} (N : ℕ) (_hN : n ≤ N) (G : Digraph (Fin n)) : Digraph (Fin N) where
  Adj u v := ∃ (hu : u.val < n) (hv : v.val < n), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩

/-- Adjacency characterization of `padDigraph`. -/
theorem padDigraph_adj_iff {n N : ℕ} (hN : n ≤ N) (G : Digraph (Fin n)) (u v : Fin N) :
    (padDigraph N hN G).Adj u v ↔
      ∃ (hu : u.val < n) (hv : v.val < n), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
  Iff.rfl

/-- Padding preserves topological ordering. -/
theorem isTopoOrdered_padDigraph {n N : ℕ} (hN : n ≤ N) {G : Digraph (Fin n)}
    (hG : IsTopoOrdered G) : IsTopoOrdered (padDigraph N hN G) := by
  rintro u v ⟨hu, hv, hadj⟩
  exact Fin.mk_lt_mk.mpr (hG ⟨u.val, hu⟩ ⟨v.val, hv⟩ hadj)

/-- Padding preserves non-reflexive reachability identically on original vertices. -/
theorem reachable_padDigraph_iff {n N : ℕ} (hN : n ≤ N) {G : Digraph (Fin n)}
    (u v : Fin n) :
    Reachable (padDigraph N hN G) (Fin.castLE hN u) (Fin.castLE hN v) ↔ Reachable G u v := by
  constructor
  · intro h
    suffices ∀ x y : Fin N, Reachable (padDigraph N hN G) x y →
        ∃ (hx : x.val < n) (hy : y.val < n), Reachable G ⟨x.val, hx⟩ ⟨y.val, hy⟩ by
      obtain ⟨_, _, hr⟩ := this _ _ h
      exact hr
    intro x y hr
    induction hr with
    | single hadj =>
      obtain ⟨hx, hy, hadj'⟩ := hadj
      exact ⟨hx, hy, Reachable.single hadj'⟩
    | tail _ hadj ih =>
      obtain ⟨hx, _, hr₁⟩ := ih
      obtain ⟨_, hz, hadj'⟩ := hadj
      exact ⟨hx, hz, Reachable.tail hr₁ hadj'⟩
  · intro h
    induction h with
    | single hadj => exact Reachable.single ⟨_, _, hadj⟩
    | tail _ hadj ih => exact Reachable.tail ih ⟨_, _, hadj⟩

/-! ### Flat in-order binary-tree iterative execution (matching the Word-RAM driver) -/

/-- Exact 2-adic power `2^(v₂(m))` for `m ≥ 1` computed by repeated halving (returns `1` for
`m = 0`). -/
@[expose] def lowBitPow : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    if (m + 1) % 2 = 0 then 2 * lowBitPow ((m + 1) / 2) else 1

/-- `lowBitPow m` divides `m` when `m ≥ 1`, and is a positive power of `2` with odd quotient. -/
theorem lowBitPow_spec {m : ℕ} (hm : 0 < m) :
    ∃ h q : ℕ, lowBitPow m = 2 ^ h ∧ m = (2 * q + 1) * 2 ^ h := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      unfold lowBitPow
      by_cases heven : (m' + 1) % 2 = 0
      · simp only [heven, ite_true]
        have hpos : 0 < (m' + 1) / 2 := by omega
        have hlt : (m' + 1) / 2 < m' + 1 := by omega
        obtain ⟨h, q, hpow, hmul⟩ := ih ((m' + 1) / 2) hlt hpos
        refine ⟨h + 1, q, ?_, ?_⟩
        · rw [hpow, pow_succ']
        · rw [pow_succ']
          have h2 : m' + 1 = 2 * ((m' + 1) / 2) := by omega
          rw [h2, hmul]
          ring
      · simp only [heven, ite_false]
        refine ⟨0, m' / 2, by simp, ?_⟩
        omega

/-- Clean dyadic-split lemma on aligned intervals `[r * 2^d, (r + 1) * 2^d)`. -/
private theorem exists_dyadic_split_aligned :
    ∀ (d r w u : ℕ), r * 2 ^ d ≤ w → w < u → u < (r + 1) * 2 ^ d →
      ∃ m h q : ℕ, m = (2 * q + 1) * 2 ^ h ∧ w < m ∧ m ≤ u ∧
        m - 2 ^ h ≤ w ∧ u < m + 2 ^ h
  | 0, r, w, u, hlo, hwu, hhi => by simp at hlo hhi; omega
  | d + 1, r, w, u, hlo, hwu, hhi => by
    set mid := (2 * r + 1) * 2 ^ d
    have hlow : r * 2 ^ (d + 1) = (2 * r) * 2 ^ d := by rw [pow_succ']; ring
    have hhigh : (r + 1) * 2 ^ (d + 1) = (2 * r + 2) * 2 ^ d := by rw [pow_succ']; ring
    rw [hlow] at hlo
    rw [hhigh] at hhi
    by_cases hw : w < mid
    · by_cases hu : u < mid
      · exact exists_dyadic_split_aligned d (2 * r) w u hlo hwu
          (by dsimp only [mid] at hu; linarith)
      · refine ⟨mid, d, r, rfl, hw, by omega, ?_, ?_⟩
        · have hsub : mid - 2 ^ d = (2 * r) * 2 ^ d := by
            dsimp only [mid]; rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
          rw [hsub]; exact hlo
        · dsimp only [mid]; linarith
    · exact exists_dyadic_split_aligned d (2 * r + 1) w u (by omega) hwu (by linarith)

/-- Every pair `w < u` has a dyadic midpoint `m ∈ (w, u]` with `m - lowBitPow m ≤ w` and
`u < m + lowBitPow m`. -/
theorem exists_dyadic_split {w u : ℕ} (hwu : w < u) :
    ∃ m : ℕ, w < m ∧ m ≤ u ∧ m - lowBitPow m ≤ w ∧ u < m + lowBitPow m := by
  have hu : u < (0 + 1) * 2 ^ (u + 1) := by
    have := Nat.lt_two_pow_self (n := u + 1); simpa using Nat.lt_of_succ_lt this
  obtain ⟨m, h, q, hmq, hwm, hmu, hlo, hhi⟩ :=
    exists_dyadic_split_aligned (u + 1) 0 w u (by simp) hwu hu
  have hmpos : 0 < m := by omega
  obtain ⟨h', q', hlb, hmq'⟩ := lowBitPow_spec hmpos
  have hh : h' = h := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv : 2 ^ (h' + 1) ∣ 2 ^ h := Nat.pow_dvd_pow 2 (by omega)
      have hdivm : 2 ^ (h' + 1) ∣ m := dvd_trans hdiv ⟨2 * q + 1, by rw [hmq]; ring⟩
      rw [hmq', pow_succ] at hdivm
      obtain ⟨k, hk⟩ := hdivm
      have hpos2 : 0 < 2 ^ h' := Nat.two_pow_pos h'
      have hEq : (2 * q' + 1) * 2 ^ h' = (2 * k) * 2 ^ h' := by linarith
      have := Nat.eq_of_mul_eq_mul_right hpos2 hEq
      omega
    · have hdiv : 2 ^ (h + 1) ∣ 2 ^ h' := Nat.pow_dvd_pow 2 (by omega)
      have hdivm : 2 ^ (h + 1) ∣ m := dvd_trans hdiv ⟨2 * q' + 1, by rw [hmq']; ring⟩
      rw [hmq, pow_succ] at hdivm
      obtain ⟨k, hk⟩ := hdivm
      have hpos2 : 0 < 2 ^ h := Nat.two_pow_pos h
      have hEq : (2 * q + 1) * 2 ^ h = (2 * k) * 2 ^ h := by linarith
      have := Nat.eq_of_mul_eq_mul_right hpos2 hEq
      omega
  rw [hh] at hlb
  exact ⟨m, hwm, hmu, by rw [hlb]; exact hlo, by rw [hlb]; exact hhi⟩

/-- Flat iterative in-order step processing vertex `v` of a topologically ordered DAG `G` on
`Fin (2^k)`. -/
@[expose] def direachIterStep {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    (v : ℕ) (shortcut : Matrix (Fin a) (Fin (2 ^ k)) Bool) :
    Matrix (Fin a) (Fin (2 ^ k)) Bool :=
  let m := v + 1
  if m < 2 ^ k then
    let b := lowBitPow m
    Matrix.of fun i u ↦
      shortcut i u ||
        if m ≤ u.val ∧ u.val < m + b then
          decide (∃ w : Fin (2 ^ k), m - b ≤ w.val ∧ w.val < m ∧
            shortcut i w = true ∧ G.Adj w u)
        else false
  else shortcut

/-- Run `direachIterStep` for `v = 0, 1, ..., t - 1` starting from the initial direct-edge matrix
`shortcut₀ i u = decide (G.Adj (S i) u)`. -/
@[expose] def direachIterAux {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    (S : Fin a → Fin (2 ^ k)) : ℕ → Matrix (Fin a) (Fin (2 ^ k)) Bool
  | 0 => Matrix.of fun i u ↦ decide (G.Adj (S i) u)
  | t + 1 => direachIterStep G t (direachIterAux G S t)

/-- Flat iterative multi-source reachability on a topologically ordered DAG of size `2^k`. -/
@[expose] def direachabilityIter {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    (S : Fin a → Fin (2 ^ k)) : Matrix (Fin a) (Fin (2 ^ k)) Bool :=
  direachIterAux G S (2 ^ k)

/-- Entry formula for `direachIterStep` when `v + 1 < 2 ^ k`. -/
theorem direachIterStep_apply_of_lt {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    {v : ℕ} (hv : v + 1 < 2 ^ k) (shortcut : Matrix (Fin a) (Fin (2 ^ k)) Bool)
    (i : Fin a) (u : Fin (2 ^ k)) :
    direachIterStep G v shortcut i u =
      (shortcut i u ||
        if v + 1 ≤ u.val ∧ u.val < v + 1 + lowBitPow (v + 1) then
          decide (∃ w : Fin (2 ^ k), v + 1 - lowBitPow (v + 1) ≤ w.val ∧ w.val < v + 1 ∧
            shortcut i w = true ∧ G.Adj w u)
        else false) := by
  simp [direachIterStep, hv]

/-- `direachIterStep` is the identity when `2 ^ k ≤ v + 1`. -/
theorem direachIterStep_of_le {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    {v : ℕ} (hv : 2 ^ k ≤ v + 1) (shortcut : Matrix (Fin a) (Fin (2 ^ k)) Bool) :
    direachIterStep G v shortcut = shortcut := by
  have hnot : ¬ (v + 1 < 2 ^ k) := by omega
  simp [direachIterStep, hnot]

/-- Base equation for `direachIterAux` at `t = 0`. -/
theorem direachIterAux_zero {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    (S : Fin a → Fin (2 ^ k)) :
    direachIterAux G S 0 = Matrix.of fun i u ↦ decide (G.Adj (S i) u) := rfl

/-- Step equation for `direachIterAux` at `t + 1`. -/
theorem direachIterAux_succ {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    (S : Fin a → Fin (2 ^ k)) (t : ℕ) :
    direachIterAux G S (t + 1) = direachIterStep G t (direachIterAux G S t) := rfl

/-- Relation between `direachabilityIter` and `direachIterAux` at `2 ^ k`. -/
theorem direachabilityIter_eq_aux {k a : ℕ} (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    (S : Fin a → Fin (2 ^ k)) :
    direachabilityIter G S = direachIterAux G S (2 ^ k) := rfl

/-- Exact soundness and prefix-completeness invariant of `direachIterAux`. -/
theorem direachIterAux_invariant {k a : ℕ} {G : Digraph (Fin (2 ^ k))} [DecidableRel G.Adj]
    (hG : IsTopoOrdered G) (S : Fin a → Fin (2 ^ k)) :
    ∀ (t : ℕ), t ≤ 2 ^ k →
      let M := direachIterAux G S t
      (∀ i u, M i u = true → Reachable G (S i) u) ∧
      (∀ i u, G.Adj (S i) u → M i u = true) ∧
      (∀ i u, ∀ m : ℕ, m ≤ t → m < 2 ^ k → m ≤ u.val → u.val < m + lowBitPow m →
        ∀ w : Fin (2 ^ k), m - lowBitPow m ≤ w.val → w.val < m →
          Reachable G (S i) w → G.Adj w u → M i u = true) ∧
      (∀ i u, u.val < t → (M i u = true ↔ Reachable G (S i) u))
  | 0, _ => by
    refine ⟨fun i u h ↦ Reachable.single (by simpa [direachIterAux] using h),
      fun i u h ↦ by simp [direachIterAux, h],
      fun i u m hm _ _ _ w _ hwm _ _ ↦ by omega,
      fun i u hu ↦ by omega⟩
  | t + 1, ht => by
    obtain ⟨hSound, hDirect, hDyad, hFin⟩ := direachIterAux_invariant hG S t (by omega)
    set Mprev := direachIterAux G S t
    have hmono : ∀ i u, Mprev i u = true → direachIterStep G t Mprev i u = true := by
      intro i u h
      unfold direachIterStep
      split_ifs <;> simp [h]
    have hSound' : ∀ i u, direachIterStep G t Mprev i u = true → Reachable G (S i) u := by
      intro i u h
      unfold direachIterStep at h
      split_ifs at h with hlt
      · simp only [Matrix.of_apply, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact hSound i u h1
        · split_ifs at h2 with hu
          · simp only [decide_eq_true_eq] at h2
            obtain ⟨w, _, _, hMw, hadj⟩ := h2
            exact Reachable.tail (hSound i w hMw) hadj
      · exact hSound i u h
    have hFint : ∀ i (u : Fin (2 ^ k)), u.val = t →
        (Mprev i u = true ↔ Reachable G (S i) u) := by
      intro i u hut
      refine ⟨hSound i u, fun hr ↦ ?_⟩
      rw [reachable_iff_adj_or_exists_reachable_adj] at hr
      rcases hr with hadj | ⟨w, hrw, hadj⟩
      · exact hDirect i u hadj
      · have hwu : w.val < u.val := hG w u hadj
        obtain ⟨m, hwm, hmu, hlo, hhi⟩ := exists_dyadic_split hwu
        exact hDyad i u m (by omega) (by omega) hmu hhi w hlo hwm hrw hadj
    have hDyad' : ∀ i u, ∀ m : ℕ, m ≤ t + 1 → m < 2 ^ k → m ≤ u.val → u.val < m + lowBitPow m →
        ∀ w : Fin (2 ^ k), m - lowBitPow m ≤ w.val → w.val < m →
          Reachable G (S i) w → G.Adj w u → direachIterStep G t Mprev i u = true := by
      intro i u m hm hmk hmu hhi w hlo hwm hrw hadj
      rcases lt_or_eq_of_le hm with hlt | rfl
      · exact hmono i u (hDyad i u m (by omega) hmk hmu hhi w hlo hwm hrw hadj)
      · unfold direachIterStep
        rw [ite_eq_left hmk]
        simp only [Matrix.of_apply, Bool.or_eq_true]
        right
        rw [ite_eq_left ⟨hmu, hhi⟩, decide_eq_true_eq]
        refine ⟨w, hlo, hwm, ?_, hadj⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hwm) with hwlt | hweq
        · exact (hFin i w hwlt).mpr hrw
        · exact (hFint i w hweq).mpr hrw
    refine ⟨hSound', fun i u h ↦ hmono i u (hDirect i u h), hDyad', fun i u hu ↦ ?_⟩
    refine ⟨hSound' i u, fun hr ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
    · exact hmono i u ((hFin i u hlt).mpr hr)
    · exact hmono i u ((hFint i u heq).mpr hr)

/-- Correctness of the flat iterative in-order `direachabilityIter` on any topologically ordered
DAG of size `2^k`. -/
theorem direachabilityIter_correct {k a : ℕ} {G : Digraph (Fin (2 ^ k))} [DecidableRel G.Adj]
    (hG : IsTopoOrdered G) (S : Fin a → Fin (2 ^ k)) (i : Fin a) (u : Fin (2 ^ k)) :
    direachabilityIter G S i u = true ↔ Reachable G (S i) u :=
  (direachIterAux_invariant hG S (2 ^ k) le_rfl).2.2.2 i u u.isLt

end Papers.arxiv_2606_25612
