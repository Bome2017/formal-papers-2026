module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2609_39890.StateTransfer

/-!
# Signed Dumbbell Graphs and Topological Quantum Switch Routing

General signed dumbbell graphs `D_{p, k, q}`, the even-cycle bridge topology `D_{2m, 0, 2n}` under
positive and negative bridge signs (`Σ₁` and `Σ₂`), Perfect State Transfer across the negative
bridge versus arrival-time scattering and global non-existence of Perfect State Transfer across an
all-positive bridge, and the resulting sign-controlled topological `QuantumRouter` switch
(`arXiv:2609.39890v1`, Section 5).

## Main declarations

- `Papers.arxiv_2609_39890.DumbbellVertex`,
  `Papers.arxiv_2609_39890.generalDumbbellGraph`,
  `Papers.arxiv_2609_39890.signedDumbbellGraph`: general dumbbell graph `D_{p, k, q}` joining
  `SimpleGraph.cycleGraph p` and `SimpleGraph.cycleGraph q` via `SimpleGraph.pathGraph k`.
- `Papers.arxiv_2609_39890.dumbbellEvenGraph`,
  `Papers.arxiv_2609_39890.dumbbellEvenIso`,
  `Papers.arxiv_2609_39890.dumbbellSigned`,
  `Papers.arxiv_2609_39890.dumbbellAllPos`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge`,
  `Papers.arxiv_2609_39890.dumbbellD406`: `Fin (2 * m + 2 * n)` labeling of `D_{2m, 0, 2n}`,
  graph isomorphism to `generalDumbbellGraph (2 * m) 0 (2 * n)`, and signed variants `Σ₁`, `Σ₂`.
- `Papers.arxiv_2609_39890.dumbbellNegBridge_szegedyWalk_pow_source`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_hasPST`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_hasPST_odd_mul`,
  `Papers.arxiv_2609_39890.dumbbellNegBridge_admitsPST`,
  `Papers.arxiv_2609_39890.dumbbellD406_hasPST_odd_mul`: Perfect State Transfer on `Σ₂`.

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 5:
- `Glued_Tree.tex:859–928` (Definition 4): `DumbbellVertex`,
  `generalDumbbellGraph`, `signedDumbbellGraph`, `dumbbellEvenGraph`, `dumbbellEvenIso`,
  `dumbbellSigned`, `dumbbellAllPos`, `dumbbellNegBridge`, `dumbbellD406`.
- `Glued_Tree.tex:1007–1088` (Theorem 1):
  `dumbbellNegBridge_szegedyWalk_pow_source`, `dumbbellNegBridge_hasPST`,
  `dumbbellNegBridge_hasPST_odd_mul`, `dumbbellNegBridge_admitsPST`.

## Formalization Notes

None in Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### General Signed Dumbbell Graph `D_{p, k, q}` -/

/-- Vertex type of the general dumbbell graph `D_{p, k, q}`: two disjoint cycles `Fin p` and `Fin q`
joined by `k` internal path vertices `Fin k`. -/
abbrev DumbbellVertex (p k q : ℕ) : Type := Fin p ⊕ Fin k ⊕ Fin q

/-- General dumbbell graph `D_{p, k, q}` obtained by joining `SimpleGraph.cycleGraph p` at `j₁` and
`SimpleGraph.cycleGraph q` at `j₂` via `k` internal path vertices (`P_{k+2}`, reducing to a single
bridge edge `(j₁, j₂)` when `k = 0`). -/
def generalDumbbellGraph (p k q : ℕ) (j₁ : Fin p) (j₂ : Fin q) :
    SimpleGraph (DumbbellVertex p k q) where
  Adj
    | .inl x, .inl y => (SimpleGraph.cycleGraph p).Adj x y
    | .inr (.inl x), .inr (.inl y) => (SimpleGraph.pathGraph k).Adj x y
    | .inr (.inr x), .inr (.inr y) => (SimpleGraph.cycleGraph q).Adj x y
    | .inl x, .inr (.inl y) => x = j₁ ∧ y.val = 0
    | .inr (.inl y), .inl x => x = j₁ ∧ y.val = 0
    | .inr (.inl x), .inr (.inr y) => x.val + 1 = k ∧ y = j₂
    | .inr (.inr y), .inr (.inl x) => x.val + 1 = k ∧ y = j₂
    | .inl x, .inr (.inr y) => k = 0 ∧ x = j₁ ∧ y = j₂
    | .inr (.inr y), .inl x => k = 0 ∧ x = j₁ ∧ y = j₂
  symm := ⟨fun u v h ↦ by
    rcases u with x | (x | x) <;> rcases v with y | (y | y)
    · exact (SimpleGraph.cycleGraph p).adj_symm h
    · exact h
    · exact h
    · exact h
    · exact (SimpleGraph.pathGraph k).adj_symm h
    · exact h
    · exact h
    · exact h
    · exact (SimpleGraph.cycleGraph q).adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | (x | x)
    · exact (SimpleGraph.cycleGraph p).loopless.irrefl x h
    · exact (SimpleGraph.pathGraph k).loopless.irrefl x h
    · exact (SimpleGraph.cycleGraph q).loopless.irrefl x h⟩

/-- Explicit adjacency characterization for `generalDumbbellGraph`. -/
theorem generalDumbbellGraph_adj_iff (p k q : ℕ) (j₁ : Fin p) (j₂ : Fin q)
    (u v : DumbbellVertex p k q) :
    (generalDumbbellGraph p k q j₁ j₂).Adj u v ↔
      match u, v with
      | .inl x, .inl y => (SimpleGraph.cycleGraph p).Adj x y
      | .inr (.inl x), .inr (.inl y) => (SimpleGraph.pathGraph k).Adj x y
      | .inr (.inr x), .inr (.inr y) => (SimpleGraph.cycleGraph q).Adj x y
      | .inl x, .inr (.inl y) => x = j₁ ∧ y.val = 0
      | .inr (.inl y), .inl x => x = j₁ ∧ y.val = 0
      | .inr (.inl x), .inr (.inr y) => x.val + 1 = k ∧ y = j₂
      | .inr (.inr y), .inr (.inl x) => x.val + 1 = k ∧ y = j₂
      | .inl x, .inr (.inr y) => k = 0 ∧ x = j₁ ∧ y = j₂
      | .inr (.inr y), .inl x => k = 0 ∧ x = j₁ ∧ y = j₂ := by
  rcases u with x | (x | x) <;> rcases v with y | (y | y) <;> rfl

/-- Decidable adjacency for `generalDumbbellGraph`. -/
instance instDecidableRelGeneralDumbbellGraphAdj (p k q : ℕ) (j₁ : Fin p) (j₂ : Fin q) :
    DecidableRel (generalDumbbellGraph p k q j₁ j₂).Adj := fun u v ↦ by
  rcases u with x | (x | x) <;> rcases v with y | (y | y) <;>
    refine @decidable_of_iff _ _ (generalDumbbellGraph_adj_iff p k q j₁ j₂ _ _).symm ?_
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · exact decidable_of_iff (x.val + 1 = y.val ∨ y.val + 1 = x.val)
      SimpleGraph.pathGraph_adj.symm
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance

/-- General signed dumbbell graph `Σ = (D_{p, k, q}, σ)` equipping `generalDumbbellGraph` with an
undirected edge-sign assignment `σ`. -/
def signedDumbbellGraph (p k q : ℕ) (j₁ : Fin p) (j₂ : Fin q)
    (σ : Sym2 (DumbbellVertex p k q) → Graph.Sign) :
    SignedSimpleGraph (DumbbellVertex p k q) where
  graph := generalDumbbellGraph p k q j₁ j₂
  sign := σ

theorem signedDumbbellGraph_def (p k q : ℕ) (j₁ : Fin p) (j₂ : Fin q)
    (σ : Sym2 (DumbbellVertex p k q) → Graph.Sign) :
    signedDumbbellGraph p k q j₁ j₂ σ = ⟨generalDumbbellGraph p k q j₁ j₂, σ⟩ := by rfl

/-! ### Even-Cycle Bridge Dumbbell Graph `D_{2m, 0, 2n}` on `Fin (2 * m + 2 * n)` -/

/-- Even-cycle dumbbell graph `D_{2m, 0, 2n}` on `Fin (2 * m + 2 * n)` with primary `2m`-cycle
`0, 1, ..., 2m - 1`, secondary `2n`-cycle `2m, ..., 2m + 2n - 1`, and bridge `(m, 2m)`. -/
def dumbbellEvenGraph (m n : ℕ) : SimpleGraph (Fin (2 * m + 2 * n)) where
  Adj u v :=
    if hu : u.val < 2 * m then
      if hv : v.val < 2 * m then
        (SimpleGraph.cycleGraph (2 * m)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        u.val = m ∧ v.val = 2 * m
    else
      if hv : v.val < 2 * m then
        u.val = 2 * m ∧ v.val = m
      else
        (SimpleGraph.cycleGraph (2 * n)).Adj
          ⟨u.val - 2 * m, by omega⟩ ⟨v.val - 2 * m, by omega⟩
  symm := ⟨fun u v h ↦ by
    split_ifs at h ⊢ with hu hv hv
    · exact (SimpleGraph.cycleGraph (2 * m)).adj_symm h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact (SimpleGraph.cycleGraph (2 * n)).adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    split_ifs at h with hu
    · exact (SimpleGraph.cycleGraph (2 * m)).loopless.irrefl _ h
    · exact (SimpleGraph.cycleGraph (2 * n)).loopless.irrefl _ h⟩

/-- Definitional adjacency unfolding for `dumbbellEvenGraph m n`. -/
theorem dumbbellEvenGraph_adj_def (m n : ℕ) (u v : Fin (2 * m + 2 * n)) :
    (dumbbellEvenGraph m n).Adj u v ↔
      if hu : u.val < 2 * m then
        if hv : v.val < 2 * m then
          (SimpleGraph.cycleGraph (2 * m)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else
          u.val = m ∧ v.val = 2 * m
      else
        if hv : v.val < 2 * m then
          u.val = 2 * m ∧ v.val = m
        else
          (SimpleGraph.cycleGraph (2 * n)).Adj
            ⟨u.val - 2 * m, by omega⟩ ⟨v.val - 2 * m, by omega⟩ := by rfl

/-- Decidable adjacency for `dumbbellEvenGraph m n`. -/
instance instDecidableRelDumbbellEvenGraphAdj (m n : ℕ) :
    DecidableRel (dumbbellEvenGraph m n).Adj := fun u v ↦
  decidable_of_iff _ (dumbbellEvenGraph_adj_def m n u v).symm

/-- Canonical vertex bijection between `Fin (2 * m + 2 * n)` and `DumbbellVertex (2 * m) 0 (2 * n)`.
-/
def dumbbellEvenEquiv (m n : ℕ) :
    Fin (2 * m + 2 * n) ≃ DumbbellVertex (2 * m) 0 (2 * n) where
  toFun u :=
    if hu : u.val < 2 * m then .inl ⟨u.val, hu⟩
    else .inr (.inr ⟨u.val - 2 * m, by omega⟩)
  invFun
    | .inl x => ⟨x.val, by omega⟩
    | .inr (.inl y) => y.elim0
    | .inr (.inr z) => ⟨2 * m + z.val, by omega⟩
  left_inv u := by
    by_cases hu : u.val < 2 * m
    · simp only [hu, ↓reduceDIte]
    · simp only [hu, ↓reduceDIte, Fin.ext_iff]; omega
  right_inv
    | .inl x => by simp [x.isLt]
    | .inr (.inl y) => y.elim0
    | .inr (.inr z) => by
      have hnot : ¬ (2 * m + z.val < 2 * m) := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega

/-- Explicit graph isomorphism between `dumbbellEvenGraph m n` and
`generalDumbbellGraph (2 * m) 0 (2 * n) ⟨m, _⟩ ⟨0, _⟩` for `2 ≤ m` and `2 ≤ n`. -/
def dumbbellEvenIso {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    dumbbellEvenGraph m n ≃g
      generalDumbbellGraph (2 * m) 0 (2 * n) ⟨m, by omega⟩ ⟨0, by omega⟩ where
  toEquiv := dumbbellEvenEquiv m n
  map_rel_iff' {u v} := by
    rw [generalDumbbellGraph_adj_iff, dumbbellEvenGraph_adj_def]
    unfold dumbbellEvenEquiv
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with hu hv hv
    · rfl
    · simp only [true_and, Fin.ext_iff]; omega
    · simp only [true_and, Fin.ext_iff]; omega
    · rfl

/-- Signed even-cycle dumbbell graph on `Fin (2 * m + 2 * n)` with positive cycle edges and bridge
`(m, 2m)` carrying sign `bridgeSign`. -/
def dumbbellSigned (m n : ℕ) (bridgeSign : Graph.Sign) :
    SignedSimpleGraph (Fin (2 * m + 2 * n)) where
  graph := dumbbellEvenGraph m n
  sign e := if Sym2.map Fin.val e = s(m, 2 * m) then bridgeSign else .pos

theorem dumbbellSigned_def (m n : ℕ) (bridgeSign : Graph.Sign) :
    dumbbellSigned m n bridgeSign =
      ⟨dumbbellEvenGraph m n,
        fun e ↦ if Sym2.map Fin.val e = s(m, 2 * m) then bridgeSign else .pos⟩ := by rfl

theorem dumbbellSigned_adj_iff (m n : ℕ) (bridgeSign : Graph.Sign)
    (u v : Fin (2 * m + 2 * n)) :
    (dumbbellSigned m n bridgeSign).graph.Adj u v ↔ (dumbbellEvenGraph m n).Adj u v := by rfl

/-- Decidable adjacency for `(dumbbellSigned m n bridgeSign).graph`. -/
instance instDecidableRelDumbbellSignedGraphAdj (m n : ℕ) (bridgeSign : Graph.Sign) :
    DecidableRel (dumbbellSigned m n bridgeSign).graph.Adj :=
  fun u v ↦ decidable_of_iff _ (dumbbellSigned_adj_iff m n bridgeSign u v).symm

@[simp]
theorem dumbbellSigned_neighborFinset (m n : ℕ) (c : Graph.Sign) (u : Fin (2 * m + 2 * n)) :
    (dumbbellSigned m n c).graph.neighborFinset u = (dumbbellEvenGraph m n).neighborFinset u := by
  ext v; simp [dumbbellSigned_adj_iff]

@[simp]
theorem dumbbellSigned_degree (m n : ℕ) (c : Graph.Sign) (u : Fin (2 * m + 2 * n)) :
    (dumbbellSigned m n c).graph.degree u = (dumbbellEvenGraph m n).degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    dumbbellSigned_neighborFinset]

@[simp]
theorem dumbbellSigned_sign_pair (m n : ℕ) (bridgeSign : Graph.Sign)
    (u v : Fin (2 * m + 2 * n)) :
    (dumbbellSigned m n bridgeSign).sign s(u, v) =
      if (u.val = m ∧ v.val = 2 * m) ∨ (u.val = 2 * m ∧ v.val = m) then bridgeSign else .pos := by
  change (if s(u.val, v.val) = s(m, 2 * m) then bridgeSign else .pos) = _
  simp only [Sym2.eq_iff]

/-- Directed arc constructor on `dumbbellSigned m n c` from adjacency in `dumbbellEvenGraph m n`. -/
abbrev dumbbellDart {m n : ℕ} (c : Graph.Sign) (u v : Fin (2 * m + 2 * n))
    (h : (dumbbellEvenGraph m n).Adj u v) : (dumbbellSigned m n c).graph.Dart :=
  ⟨(u, v), (dumbbellSigned_adj_iff m n c u v).mpr h⟩

/-- All-positive signed dumbbell graph `Σ₁` on `D_{2m, 0, 2n}`. -/
abbrev dumbbellAllPos (m n : ℕ) : SignedSimpleGraph (Fin (2 * m + 2 * n)) :=
  dumbbellSigned m n .pos

/-- Negative-bridge signed dumbbell graph `Σ₂` on `D_{2m, 0, 2n}`. -/
abbrev dumbbellNegBridge (m n : ℕ) : SignedSimpleGraph (Fin (2 * m + 2 * n)) :=
  dumbbellSigned m n .neg

/-- Concrete 10-vertex negative-bridge signed dumbbell graph `D_{4, 0, 6}` (`m = 2`, `n = 3`). -/
abbrev dumbbellD406 : SignedSimpleGraph (Fin 10) :=
  dumbbellNegBridge 2 3

private theorem cycleGraph_adj_iff_val {L : ℕ} (hL : 3 ≤ L) (a b : Fin L) :
    (SimpleGraph.cycleGraph L).Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = 0 ∧ b.val + 1 = L) ∨ (b.val = 0 ∧ a.val + 1 = L) := by
  rw [SimpleGraph.cycleGraph_adj']
  have ha := a.isLt
  have hb := b.isLt
  have hsub1 : (a - b).val = (L - b.val + a.val) % L := rfl
  have hsub2 : (b - a).val = (L - a.val + b.val) % L := rfl
  rw [hsub1, hsub2]
  have mod_eq_one : ∀ x y : ℕ, x < L → y < L →
      ((L - y + x) % L = 1 ↔ y + 1 = x ∨ (x = 0 ∧ y + 1 = L)) := by
    intro x y hx hy
    by_cases hxy : y ≤ x
    · have h1 : L - y + x = L + (x - y) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [mod_eq_one a.val b.val ha hb, mod_eq_one b.val a.val hb ha]
  tauto

/-- Value-level adjacency characterization for `dumbbellEvenGraph m n` when `2 ≤ m` and `2 ≤ n`. -/
theorem dumbbellEvenGraph_adj_iff_val {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (u v : Fin (2 * m + 2 * n)) :
    (dumbbellEvenGraph m n).Adj u v ↔
      (u.val < 2 * m ∧ v.val < 2 * m ∧
        (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 0 ∧ v.val + 1 = 2 * m) ∨ (v.val = 0 ∧ u.val + 1 = 2 * m))) ∨
      (u.val = m ∧ v.val = 2 * m) ∨
      (u.val = 2 * m ∧ v.val = m) ∨
      (2 * m ≤ u.val ∧ 2 * m ≤ v.val ∧
        (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
          (u.val = 2 * m ∧ v.val + 1 = 2 * m + 2 * n) ∨
          (v.val = 2 * m ∧ u.val + 1 = 2 * m + 2 * n))) := by
  rw [dumbbellEvenGraph_adj_def]
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  split_ifs with hu hv hv
  · rw [cycleGraph_adj_iff_val (by omega)]; dsimp only; omega
  · omega
  · omega
  · rw [cycleGraph_adj_iff_val (by omega)]; dsimp only; omega

/-! ### Degrees and Transition Probabilities on `Σ₁` and `Σ₂` -/

section DegreesAndArcProbs

variable {m n : ℕ}

private theorem neighborFinset_leftJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellEvenGraph m n).neighborFinset ⟨m, by omega⟩ =
      {⟨m - 1, by omega⟩, ⟨m + 1, by omega⟩, ⟨2 * m, by omega⟩} := by
  ext w
  have hw := w.isLt
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    dumbbellEvenGraph_adj_iff_val hm hn, true_and]
  omega

private theorem neighborFinset_rightJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellEvenGraph m n).neighborFinset ⟨2 * m, by omega⟩ =
      {⟨m, by omega⟩, ⟨2 * m + 1, by omega⟩, ⟨2 * m + 2 * n - 1, by omega⟩} := by
  ext w
  have hw := w.isLt
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    dumbbellEvenGraph_adj_iff_val hm hn, true_and]
  omega

/-- Every non-junction vertex `v` (`v.val ≠ m` and `v.val ≠ 2 * m`) in `dumbbellEvenGraph m n` has
degree `2`. -/
theorem dumbbellEvenGraph_degree_of_ne_junctions (hm : 2 ≤ m) (hn : 2 ≤ n)
    {v : Fin (2 * m + 2 * n)} (hvm : v.val ≠ m) (hv2m : v.val ≠ 2 * m) :
    (dumbbellEvenGraph m n).degree v = 2 := by
  rw [← (dumbbellEvenGraph m n).card_neighborFinset_eq_degree]
  have hv := v.isLt
  by_cases hlt : v.val < 2 * m
  · let a : Fin (2 * m + 2 * n) :=
      ⟨if v.val = 0 then 2 * m - 1 else v.val - 1, by split_ifs <;> omega⟩
    let b : Fin (2 * m + 2 * n) :=
      ⟨if v.val + 1 = 2 * m then 0 else v.val + 1, by split_ifs <;> omega⟩
    have hnb : (dumbbellEvenGraph m n).neighborFinset v = {a, b} := by
      ext w
      have hw := w.isLt
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, dumbbellEvenGraph_adj_iff_val hm hn, a, b]
      split_ifs <;> omega
    have hab : a ≠ b := by simp only [ne_eq, Fin.ext_iff, a, b]; split_ifs <;> omega
    rw [hnb, Finset.card_pair hab]
  · let a : Fin (2 * m + 2 * n) := ⟨v.val - 1, by omega⟩
    let b : Fin (2 * m + 2 * n) :=
      ⟨if v.val + 1 = 2 * m + 2 * n then 2 * m else v.val + 1, by split_ifs <;> omega⟩
    have hnb : (dumbbellEvenGraph m n).neighborFinset v = {a, b} := by
      ext w
      have hw := w.isLt
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, dumbbellEvenGraph_adj_iff_val hm hn, a, b]
      split_ifs <;> omega
    have hab : a ≠ b := by simp only [ne_eq, Fin.ext_iff, a, b]; split_ifs <;> omega
    rw [hnb, Finset.card_pair hab]

/-- Every outgoing arc from a non-junction vertex on `dumbbellSigned m n c` has transition
probability `1 / 2` at bias `α = 1 / 2`. -/
theorem dumbbellSigned_arcProb_of_ne_junctions (hm : 2 ≤ m) (hn : 2 ≤ n) (c : Graph.Sign)
    {e : (dumbbellSigned m n c).graph.Dart} (hem : e.fst.val ≠ m) (he2m : e.fst.val ≠ 2 * m) :
    (dumbbellSigned m n c).arcProb (1 / 2) e = 1 / 2 := by
  refine (dumbbellSigned m n c).arcProb_half_of_degree_eq_two ?_
  rw [dumbbellSigned_degree]
  exact dumbbellEvenGraph_degree_of_ne_junctions hm hn hem he2m

/-- The primary junction vertex `⟨m, _⟩` has degree `3` in `dumbbellEvenGraph m n`. -/
theorem dumbbellEvenGraph_degree_leftJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellEvenGraph m n).degree ⟨m, by omega⟩ = 3 := by
  rw [← (dumbbellEvenGraph m n).card_neighborFinset_eq_degree, neighborFinset_leftJunction hm hn]
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · simp only [ne_eq, Fin.ext_iff]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

/-- The secondary junction vertex `⟨2 * m, _⟩` has degree `3` in `dumbbellEvenGraph m n`. -/
theorem dumbbellEvenGraph_degree_rightJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellEvenGraph m n).degree ⟨2 * m, by omega⟩ = 3 := by
  rw [← (dumbbellEvenGraph m n).card_neighborFinset_eq_degree, neighborFinset_rightJunction hm hn]
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · simp only [ne_eq, Fin.ext_iff]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

/-- On `Σ₂ = dumbbellNegBridge m n`, junction `⟨m, _⟩` has `posOutDeg = 2` and `negOutDeg = 1`. -/
theorem dumbbellNegBridge_outDeg_leftJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).posOutDeg ⟨m, by omega⟩ = 2 ∧
      (dumbbellNegBridge m n).negOutDeg ⟨m, by omega⟩ = 1 := by
  have hp : (dumbbellNegBridge m n).posOutDeg ⟨m, by omega⟩ = 2 := by
    rw [(dumbbellNegBridge m n).posOutDeg_eq_card_filter]
    have hset :
        (Finset.univ.filter fun v : Fin (2 * m + 2 * n) ↦
          (dumbbellNegBridge m n).graph.Adj ⟨m, by omega⟩ v ∧
            (dumbbellNegBridge m n).sign s(⟨m, by omega⟩, v) = .pos) =
          {⟨m - 1, by omega⟩, ⟨m + 1, by omega⟩} := by
      ext v
      have hv := v.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, dumbbellSigned_sign_pair, dumbbellSigned_adj_iff,
        dumbbellEvenGraph_adj_iff_val hm hn]
      split_ifs <;> simp <;> omega
    rw [hset, Finset.card_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
  have hsum := (dumbbellNegBridge m n).posOutDeg_add_negOutDeg ⟨m, by omega⟩
  rw [dumbbellSigned_degree, dumbbellEvenGraph_degree_leftJunction hm hn] at hsum
  exact ⟨hp, by omega⟩

/-- On `Σ₂ = dumbbellNegBridge m n`, junction `⟨2 * m, _⟩` has `posOutDeg = 2` and `negOutDeg = 1`.
-/
theorem dumbbellNegBridge_outDeg_rightJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).posOutDeg ⟨2 * m, by omega⟩ = 2 ∧
      (dumbbellNegBridge m n).negOutDeg ⟨2 * m, by omega⟩ = 1 := by
  have hp : (dumbbellNegBridge m n).posOutDeg ⟨2 * m, by omega⟩ = 2 := by
    rw [(dumbbellNegBridge m n).posOutDeg_eq_card_filter]
    have hset :
        (Finset.univ.filter fun v : Fin (2 * m + 2 * n) ↦
          (dumbbellNegBridge m n).graph.Adj ⟨2 * m, by omega⟩ v ∧
            (dumbbellNegBridge m n).sign s(⟨2 * m, by omega⟩, v) = .pos) =
          {⟨2 * m + 1, by omega⟩, ⟨2 * m + 2 * n - 1, by omega⟩} := by
      ext v
      have hv := v.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, dumbbellSigned_sign_pair, dumbbellSigned_adj_iff,
        dumbbellEvenGraph_adj_iff_val hm hn]
      split_ifs <;> simp <;> omega
    rw [hset, Finset.card_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
  have hsum := (dumbbellNegBridge m n).posOutDeg_add_negOutDeg ⟨2 * m, by omega⟩
  rw [dumbbellSigned_degree, dumbbellEvenGraph_degree_rightJunction hm hn] at hsum
  exact ⟨hp, by omega⟩

/-- Outgoing transition probabilities at `⟨m, _⟩` on `Σ₂ = dumbbellNegBridge m n`: `1 / 4` on the
two cycle arcs and `1 / 2` on the bridge arc `(m, 2m)`. -/
theorem dumbbellNegBridge_arcProb_leftJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).arcProb (1 / 2)
        (dumbbellDart .neg ⟨m, by omega⟩ ⟨m - 1, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) = 1 / 4 ∧
      (dumbbellNegBridge m n).arcProb (1 / 2)
        (dumbbellDart .neg ⟨m, by omega⟩ ⟨m + 1, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) = 1 / 4 ∧
      (dumbbellNegBridge m n).arcProb (1 / 2)
        (dumbbellDart .neg ⟨m, by omega⟩ ⟨2 * m, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) = 1 / 2 := by
  rcases dumbbellNegBridge_outDeg_leftJunction hm hn with ⟨hp, hng⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [SignedSimpleGraph.arcProb_def]
    dsimp only [dumbbellDart]
    simp only [hp, hng, SignedSimpleGraph.dartSign_mk, dumbbellSigned_sign_pair, true_and, and_self,
      true_or]
    split_ifs <;> first | contradiction | omega | norm_num

/-- Outgoing transition probabilities at `⟨2 * m, _⟩` on `Σ₂ = dumbbellNegBridge m n`: `1 / 4` on
the two cycle arcs and `1 / 2` on the bridge arc `(2m, m)`. -/
theorem dumbbellNegBridge_arcProb_rightJunction (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).arcProb (1 / 2)
        (dumbbellDart .neg ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) = 1 / 4 ∧
      (dumbbellNegBridge m n).arcProb (1 / 2)
        (dumbbellDart .neg ⟨2 * m, by omega⟩ ⟨2 * m + 2 * n - 1, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) = 1 / 4 ∧
      (dumbbellNegBridge m n).arcProb (1 / 2)
        (dumbbellDart .neg ⟨2 * m, by omega⟩ ⟨m, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) = 1 / 2 := by
  rcases dumbbellNegBridge_outDeg_rightJunction hm hn with ⟨hp, hng⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [SignedSimpleGraph.arcProb_def]
    dsimp only [dumbbellDart]
    simp only [hp, hng, SignedSimpleGraph.dartSign_mk, dumbbellSigned_sign_pair, true_and, and_self,
      or_true]
    split_ifs <;> first | contradiction | omega | norm_num

/-- On `Σ₁ = dumbbellAllPos m n`, every vertex `u` has `negOutDeg u = 0` and
`posOutDeg u = degree u`. -/
theorem dumbbellAllPos_outDeg (u : Fin (2 * m + 2 * n)) :
    (dumbbellAllPos m n).posOutDeg u = (dumbbellEvenGraph m n).degree u ∧
      (dumbbellAllPos m n).negOutDeg u = 0 := by
  have hng : (dumbbellAllPos m n).negOutDeg u = 0 := by
    rw [(dumbbellAllPos m n).negOutDeg_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro v _
    have hs : (dumbbellAllPos m n).sign s(u, v) = .pos := by simp
    rw [hs]
    exact fun h ↦ Graph.Sign.pos_ne_neg h.2
  have hsum := (dumbbellAllPos m n).posOutDeg_add_negOutDeg u
  rw [dumbbellSigned_degree] at hsum
  exact ⟨by omega, hng⟩

/-- On `Σ₁ = dumbbellAllPos m n`, every outgoing arc from `⟨m, _⟩` or `⟨2 * m, _⟩` has transition
probability `1 / 3` and nonzero back-scattering amplitude at `α = 1 / 2`. -/
theorem dumbbellAllPos_arcProb_junction (hm : 2 ≤ m) (hn : 2 ≤ n)
    {e : (dumbbellAllPos m n).graph.Dart} (he : e.fst.val = m ∨ e.fst.val = 2 * m) :
    (dumbbellAllPos m n).arcProb (1 / 2) e = 1 / 3 ∧
      (dumbbellAllPos m n).szegedyWalk (1 / 2) e.symm e ≠ 0 := by
  rcases dumbbellAllPos_outDeg (m := m) (n := n) e.fst with ⟨hp, hng⟩
  have hdeg : (dumbbellEvenGraph m n).degree e.fst = 3 := by
    rcases he with hm_eq | h2m_eq
    · rw [show e.fst = ⟨m, by omega⟩ from Fin.ext hm_eq]
      exact dumbbellEvenGraph_degree_leftJunction hm hn
    · rw [show e.fst = ⟨2 * m, by omega⟩ from Fin.ext h2m_eq]
      exact dumbbellEvenGraph_degree_rightJunction hm hn
  have hprob : (dumbbellAllPos m n).arcProb (1 / 2) e = 1 / 3 := by
    rw [SignedSimpleGraph.arcProb_def, hng, hp, hdeg]
    norm_num
  refine ⟨hprob, fun hzero ↦ ?_⟩
  have hhalf :=
    ((dumbbellAllPos m n).arcProb_eq_half_iff_szegedyWalk_symm_eq_zero
      (by norm_num) (by norm_num) e).mpr hzero
  linarith

end DegreesAndArcProbs

/-! ### Perfect State Transfer on `Σ₂ = dumbbellNegBridge m n` -/

section PositivePST

private theorem vertexState_eq_of_neighborFinset_pair {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] {u a b : V} (hab : a ≠ b)
    (hnb : S.graph.neighborFinset u = {a, b}) (hua : S.graph.Adj u a) (hub : S.graph.Adj u b) :
    S.vertexState u =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Pi.single ⟨(u, a), hua⟩ 1 + Pi.single ⟨(u, b), hub⟩ 1) := by
  have hdeg : S.graph.degree u = 2 := by
    rw [← S.graph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hab]
  ext e
  rw [SignedSimpleGraph.vertexState_apply, S.card_outgoingDarts u, hdeg]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, Nat.cast_ofNat]
  by_cases he : e.fst = u
  · have hmem : e.snd ∈ S.graph.neighborFinset u :=
      (S.graph.mem_neighborFinset u _).mpr (he ▸ e.adj)
    rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hsa | hsb
    · have he1 : e = ⟨(u, a), hua⟩ := Dart.ext _ _ (Prod.ext he hsa)
      have hne : (⟨(u, a), hua⟩ : S.graph.Dart) ≠ ⟨(u, b), hub⟩ :=
        fun h ↦ hab (congrArg (fun d : S.graph.Dart ↦ d.snd) h)
      simp only [he1, hne, ↓reduceIte, add_zero, mul_one]
    · have he2 : e = ⟨(u, b), hub⟩ := Dart.ext _ _ (Prod.ext he hsb)
      have hne : (⟨(u, b), hub⟩ : S.graph.Dart) ≠ ⟨(u, a), hua⟩ :=
        fun h ↦ hab.symm (congrArg (fun d : S.graph.Dart ↦ d.snd) h)
      simp only [he2, hne, ↓reduceIte, zero_add, mul_one]
  · have he1 : e ≠ ⟨(u, a), hua⟩ := fun h ↦ he (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
    have he2 : e ≠ ⟨(u, b), hub⟩ := fun h ↦ he (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
    simp only [he, he1, he2, ↓reduceIte, add_zero, mul_zero]

private theorem szegedyWalk_mulVec_single_of_neighborFinset_triple {V : Type*} [Fintype V]
    [DecidableEq V] (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (α : ℝ)
    {v a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnb : S.graph.neighborFinset v = {a, b, c})
    (hva : S.graph.Adj v a) (hvb : S.graph.Adj v b) (hvc : S.graph.Adj v c)
    {e : S.graph.Dart} (hev : e.fst = v) :
    (S.szegedyWalk α).mulVec (Pi.single e 1) =
      S.szegedyWalk α ⟨(a, v), hva.symm⟩ e • Pi.single ⟨(a, v), hva.symm⟩ 1 +
        S.szegedyWalk α ⟨(b, v), hvb.symm⟩ e • Pi.single ⟨(b, v), hvb.symm⟩ 1 +
        S.szegedyWalk α ⟨(c, v), hvc.symm⟩ e • Pi.single ⟨(c, v), hvc.symm⟩ 1 := by
  let fa : S.graph.Dart := ⟨(a, v), hva.symm⟩
  let fb : S.graph.Dart := ⟨(b, v), hvb.symm⟩
  let fc : S.graph.Dart := ⟨(c, v), hvc.symm⟩
  ext g
  rw [Matrix.mulVec_single_one]
  change S.szegedyWalk α g e =
    (S.szegedyWalk α fa e • (Pi.single fa (1 : ℂ) : S.graph.Dart → ℂ) +
      S.szegedyWalk α fb e • (Pi.single fb (1 : ℂ) : S.graph.Dart → ℂ) +
      S.szegedyWalk α fc e • (Pi.single fc (1 : ℂ) : S.graph.Dart → ℂ)) g
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hgv : g.snd = v
  · have hmem : g.fst ∈ S.graph.neighborFinset v :=
      (S.graph.mem_neighborFinset v _).mpr (hgv ▸ g.adj.symm)
    rw [hnb, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hga | hgb | hgc
    · have hg : g = fa := Dart.ext _ _ (Prod.ext hga hgv)
      have hne_b : fa ≠ fb := fun h ↦ hab (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      have hne_c : fa ≠ fc := fun h ↦ hac (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      rw [hg]; simp only [hne_b, hne_c, ↓reduceIte, add_zero]
    · have hg : g = fb := Dart.ext _ _ (Prod.ext hgb hgv)
      have hne_a : fb ≠ fa := fun h ↦ hab.symm (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      have hne_c : fb ≠ fc := fun h ↦ hbc (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      rw [hg]; simp only [hne_a, hne_c, ↓reduceIte, zero_add, add_zero]
    · have hg : g = fc := Dart.ext _ _ (Prod.ext hgc hgv)
      have hne_a : fc ≠ fa := fun h ↦ hac.symm (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      have hne_b : fc ≠ fb := fun h ↦ hbc.symm (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      rw [hg]; simp only [hne_a, hne_b, ↓reduceIte, zero_add]
  · have hne_a : g ≠ fa := fun h ↦ hgv (congrArg (fun d : S.graph.Dart ↦ d.snd) h)
    have hne_b : g ≠ fb := fun h ↦ hgv (congrArg (fun d : S.graph.Dart ↦ d.snd) h)
    have hne_c : g ≠ fc := fun h ↦ hgv (congrArg (fun d : S.graph.Dart ↦ d.snd) h)
    have hsnd : ¬ (g.snd = e.fst) := hev ▸ hgv
    rw [S.szegedyWalk_apply]
    simp only [hsnd, hne_a, hne_b, hne_c, ↓reduceIte, add_zero]

private theorem szegedyWalk_apply_of_snd_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] (α : ℝ)
    {u v w : V} (huv : S.graph.Adj u v) (hvw : S.graph.Adj v w) :
    S.szegedyWalk α ⟨(u, v), huv⟩ ⟨(v, w), hvw⟩ =
      (2 : ℂ) * (Real.sqrt (S.arcProb α ⟨(v, w), hvw⟩) : ℂ) *
        (Real.sqrt (S.arcProb α ⟨(v, u), huv.symm⟩) : ℂ) -
        if w = u then 1 else 0 := by
  rw [S.szegedyWalk_apply]
  have hsymm : (⟨(u, v), huv⟩ : S.graph.Dart).symm = ⟨(v, u), huv.symm⟩ := rfl
  have heq : ((⟨(v, w), hvw⟩ : S.graph.Dart).symm = ⟨(u, v), huv⟩) ↔ w = u := by
    constructor
    · exact fun h ↦ congrArg (fun d : S.graph.Dart ↦ d.fst) h
    · rintro rfl; rfl
  simp only [hsymm, heq, ↓reduceIte]

/-- Step-by-step symmetric counter-propagating wavefront along the primary `2m`-cycle `C_{2m}` for
`1 ≤ k ≤ m` under arbitrary bridge sign `c`. -/
theorem dumbbellSigned_szegedyWalk_pow_leftCycle_step {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (((dumbbellSigned m n c).szegedyWalk (1 / 2)) ^ k).mulVec
        ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Pi.single
            (dumbbellDart c ⟨k, by omega⟩ ⟨k - 1, by omega⟩
              (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1 +
          Pi.single
            (dumbbellDart c ⟨2 * m - k, by omega⟩
              ⟨(2 * m - (k - 1)) % (2 * m),
                Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
              (by
                rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only
                by_cases hk_eq : k = 1
                · subst hk_eq; rw [Nat.sub_self, Nat.sub_zero, Nat.mod_self]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega)) 1) := by
  set S := dumbbellSigned m n c
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      rw [pow_one]
      have hnb0 : S.graph.neighborFinset ⟨0, by omega⟩ =
          {⟨1, by omega⟩, ⟨2 * m - 1, by omega⟩} := by
        ext w
        have hw := w.isLt
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, S, dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn, true_and]
        omega
      have hadj01 : S.graph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
      have hadj0last : S.graph.Adj ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ := by
        rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
      have hvs := vertexState_eq_of_neighborFinset_pair S
        (by simp only [ne_eq, Fin.ext_iff]; omega) hnb0 hadj01 hadj0last
      have hdeg0 : S.graph.degree ⟨0, by omega⟩ = 2 := by
        rw [dumbbellSigned_degree]
        exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
          (by dsimp; omega) (by dsimp; omega)
      rw [hvs, Matrix.mulVec_smul, Matrix.mulVec_add,
        S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg0 hadj0last hadj01
          (by simp only [ne_eq, Fin.ext_iff]; omega),
        S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg0 hadj01 hadj0last
          (by simp only [ne_eq, Fin.ext_iff]; omega)]
      congr 1
      refine (add_comm _ _).trans ?_
      congr 1
      apply congrArg (fun d ↦ Pi.single d (1 : ℂ))
      apply Dart.ext; ext <;> simp [Nat.mod_self]
    · have hj1 : 1 ≤ j := by omega
      have hjm : j < m := by omega
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih hj1 (by omega), Matrix.mulVec_smul,
        Matrix.mulVec_add]
      have hdeg1 : S.graph.degree ⟨j, by omega⟩ = 2 := by
        rw [dumbbellSigned_degree]
        exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨j, by omega⟩) hm hn
          (by dsimp; omega) (by dsimp; omega)
      have hdeg2 : S.graph.degree ⟨2 * m - j, by omega⟩ = 2 := by
        rw [dumbbellSigned_degree]
        exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m - j, by omega⟩) hm hn
          (by dsimp; omega) (by dsimp; omega)
      have hadj1_next : S.graph.Adj ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := by
        rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
      have hadj2_next : S.graph.Adj ⟨2 * m - j, by omega⟩ ⟨2 * m - (j + 1), by omega⟩ := by
        rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
      rw [S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg1 hadj1_next _
          (by simp only [ne_eq, Fin.ext_iff]; omega),
        S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg2 hadj2_next _ (by
          simp only [ne_eq, Fin.ext_iff]
          by_cases hj_eq : j = 1
          · subst hj_eq; rw [Nat.sub_self, Nat.sub_zero, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      congr 2
      congr 1
      apply Dart.ext
      ext <;> simp [Nat.mod_eq_of_lt (show 2 * m - j < 2 * m by omega)]

/-- After `m` steps from `|0⟩`, the two wavefronts arrive symmetrically at junction `m` along
`|(m, m - 1)⟩` and `|(m, m + 1)⟩` for any bridge sign `c`. -/
theorem dumbbellSigned_szegedyWalk_pow_leftCycle {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) :
    (((dumbbellSigned m n c).szegedyWalk (1 / 2)) ^ m).mulVec
        ((dumbbellSigned m n c).vertexState ⟨0, by omega⟩) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Pi.single
            (dumbbellDart c ⟨m, by omega⟩ ⟨m - 1, by omega⟩
              (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1 +
          Pi.single
            (dumbbellDart c ⟨m, by omega⟩ ⟨m + 1, by omega⟩
              (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1) := by
  rw [dumbbellSigned_szegedyWalk_pow_leftCycle_step hm hn c (by omega) le_rfl]
  congr 2; congr 1
  apply Dart.ext
  have h1 : 2 * m - m = m := by omega
  have h2 : (2 * m - (m - 1)) % (2 * m) = m + 1 := by
    rw [show 2 * m - (m - 1) = m + 1 by omega, Nat.mod_eq_of_lt (by omega)]
  ext <;> simp [h1, h2]

/-- At step `m + 1` on `Σ₂ = dumbbellNegBridge m n`, destructive cancellation on `C_{2m}` and
constructive interference into the negative bridge yield pure `|(2m, m)⟩`. -/
theorem dumbbellNegBridge_szegedyWalk_pow_bridge {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (((dumbbellNegBridge m n).szegedyWalk (1 / 2)) ^ (m + 1)).mulVec
        ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩) =
      Pi.single
        (dumbbellDart .neg ⟨2 * m, by omega⟩ ⟨m, by omega⟩
          (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1 := by
  set S := dumbbellNegBridge m n
  rw [pow_succ', ← Matrix.mulVec_mulVec, dumbbellSigned_szegedyWalk_pow_leftCycle hm hn .neg,
    Matrix.mulVec_smul, Matrix.mulVec_add]
  have hva : S.graph.Adj ⟨m, by omega⟩ ⟨m - 1, by omega⟩ := by
    rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
  have hvb : S.graph.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
    rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
  have hvc : S.graph.Adj ⟨m, by omega⟩ ⟨2 * m, by omega⟩ := by
    rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
  have hnb : S.graph.neighborFinset ⟨m, by omega⟩ =
      {⟨m - 1, by omega⟩, ⟨m + 1, by omega⟩, ⟨2 * m, by omega⟩} := by
    rw [dumbbellSigned_neighborFinset]
    exact neighborFinset_leftJunction hm hn
  rw [szegedyWalk_mulVec_single_of_neighborFinset_triple S (1 / 2)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega) hnb hva hvb hvc rfl,
    szegedyWalk_mulVec_single_of_neighborFinset_triple S (1 / 2)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega) hnb hva hvb hvc rfl]
  rcases dumbbellNegBridge_arcProb_leftJunction hm hn with ⟨hpa, hpb, hpc⟩
  change S.arcProb (1 / 2) ⟨(⟨m, by omega⟩, ⟨m - 1, by omega⟩), hva⟩ = 1 / 4 at hpa
  change S.arcProb (1 / 2) ⟨(⟨m, by omega⟩, ⟨m + 1, by omega⟩), hvb⟩ = 1 / 4 at hpb
  change S.arcProb (1 / 2) ⟨(⟨m, by omega⟩, ⟨2 * m, by omega⟩), hvc⟩ = 1 / 2 at hpc
  simp only [szegedyWalk_apply_of_snd_eq, Fin.ext_iff]
  have hne1 : ¬ (m - 1 = m + 1) := by omega
  have hne2 : ¬ (m - 1 = 2 * m) := by omega
  have hne3 : ¬ (m + 1 = m - 1) := by omega
  have hne4 : ¬ (m + 1 = 2 * m) := by omega
  have hsqrt4 : (Real.sqrt (1 / 4) : ℂ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsqrt2 : (Real.sqrt (1 / 2) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [one_div, Real.sqrt_inv]
  simp only [hne1, hne2, hne3, hne4, ↓reduceIte, hpa, hpb, hpc, hsqrt4, hsqrt2]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext d
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  let db : S.graph.Dart := ⟨(⟨2 * m, by omega⟩, ⟨m, by omega⟩), hvc.symm⟩
  set val : ℂ := (Pi.single db 1 : S.graph.Dart → ℂ) d
  change _ = val
  linear_combination (2 : ℂ) * val * hsq

/-- Reflection-free splitting of `|(2m, m)⟩` at junction `2m` on `Σ₂ = dumbbellNegBridge m n` into
the two branches of `C_{2n}`. -/
theorem dumbbellNegBridge_szegedyWalk_bridge_split {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((dumbbellNegBridge m n).szegedyWalk (1 / 2)).mulVec
        (Pi.single
          (dumbbellDart .neg ⟨2 * m, by omega⟩ ⟨m, by omega⟩
            (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Pi.single
            (dumbbellDart .neg ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
              (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1 +
          Pi.single
            (dumbbellDart .neg ⟨2 * m + 2 * n - 1, by omega⟩ ⟨2 * m, by omega⟩
              (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1) := by
  set S := dumbbellNegBridge m n
  have hva : S.graph.Adj ⟨2 * m, by omega⟩ ⟨m, by omega⟩ := by
    rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
  have hvb : S.graph.Adj ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩ := by
    rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
  have hvc : S.graph.Adj ⟨2 * m, by omega⟩ ⟨2 * m + 2 * n - 1, by omega⟩ := by
    rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
  have hnb : S.graph.neighborFinset ⟨2 * m, by omega⟩ =
      {⟨m, by omega⟩, ⟨2 * m + 1, by omega⟩, ⟨2 * m + 2 * n - 1, by omega⟩} := by
    rw [dumbbellSigned_neighborFinset]
    exact neighborFinset_rightJunction hm hn
  rw [szegedyWalk_mulVec_single_of_neighborFinset_triple S (1 / 2)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega) hnb hva hvb hvc rfl]
  rcases dumbbellNegBridge_arcProb_rightJunction hm hn with ⟨hpb, hpc, hpa⟩
  change S.arcProb (1 / 2) ⟨(⟨2 * m, by omega⟩, ⟨m, by omega⟩), hva⟩ = 1 / 2 at hpa
  change S.arcProb (1 / 2) ⟨(⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩), hvb⟩ = 1 / 4 at hpb
  change S.arcProb (1 / 2) ⟨(⟨2 * m, by omega⟩, ⟨2 * m + 2 * n - 1, by omega⟩), hvc⟩ = 1 / 4 at hpc
  simp only [szegedyWalk_apply_of_snd_eq, Fin.ext_iff]
  have hne1 : ¬ (m = 2 * m + 1) := by omega
  have hne2 : ¬ (m = 2 * m + 2 * n - 1) := by omega
  have hsqrt4 : (Real.sqrt (1 / 4) : ℂ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsqrt2 : (Real.sqrt (1 / 2) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [one_div, Real.sqrt_inv]
  have hsq2 : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) - 1 = 0 := by
    rw [mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [hne1, hne2, ↓reduceIte, hpa, hpb, hpc, hsqrt4, hsqrt2, hsq2, zero_smul, zero_add]
  ext d
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Symmetric counter-propagating wavefront propagation along the secondary `2n`-cycle `C_{2n}` for
`1 ≤ k ≤ n` under any bridge sign `c`. -/
theorem dumbbellSigned_szegedyWalk_pow_rightCycle_step {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (((dumbbellSigned m n c).szegedyWalk (1 / 2)) ^ (k - 1)).mulVec
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (Pi.single
              (dumbbellDart c ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
                (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1 +
            Pi.single
              (dumbbellDart c ⟨2 * m + 2 * n - 1, by omega⟩ ⟨2 * m, by omega⟩
                (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Pi.single
            (dumbbellDart c ⟨2 * m + k, by omega⟩ ⟨2 * m + (k - 1), by omega⟩
              (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1 +
          Pi.single
            (dumbbellDart c ⟨2 * m + (2 * n - k), by omega⟩
              ⟨2 * m + (2 * n - (k - 1)) % (2 * n), by
                have := Nat.mod_lt (2 * n - (k - 1)) (show 0 < 2 * n by omega); omega⟩
              (by
                rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only
                by_cases hk_eq : k = 1
                · subst hk_eq; rw [Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega)) 1) := by
  set S := dumbbellSigned m n c
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      change ((S.szegedyWalk (1 / 2)) ^ 0).mulVec _ = _
      rw [pow_zero, Matrix.one_mulVec]
      congr 2
      congr 1
      apply Dart.ext
      have heq : 2 * m + (2 * n - 1) = 2 * m + 2 * n - 1 := by omega
      ext <;> simp [Nat.mod_self, heq]
    · have hj1 : 1 ≤ j := by omega
      have hjn : j < n := by omega
      conv_lhs => rw [show j + 1 - 1 = (j - 1) + 1 by omega]
      rw [pow_succ', ← Matrix.mulVec_mulVec,
        ih hj1 (by omega), Matrix.mulVec_smul, Matrix.mulVec_add]
      have hdeg1 : S.graph.degree ⟨2 * m + j, by omega⟩ = 2 := by
        rw [dumbbellSigned_degree]
        exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + j, by omega⟩) hm hn
          (by dsimp; omega) (by dsimp; omega)
      have hdeg2 : S.graph.degree ⟨2 * m + (2 * n - j), by omega⟩ = 2 := by
        rw [dumbbellSigned_degree]
        exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + (2 * n - j), by omega⟩) hm hn
          (by dsimp; omega) (by dsimp; omega)
      have hadj1_next : S.graph.Adj ⟨2 * m + j, by omega⟩ ⟨2 * m + (j + 1), by omega⟩ := by
        rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
      have hadj2_next :
          S.graph.Adj ⟨2 * m + (2 * n - j), by omega⟩ ⟨2 * m + (2 * n - (j + 1)), by omega⟩ := by
        rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega
      rw [S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg1 hadj1_next _
          (by simp only [ne_eq, Fin.ext_iff]; omega),
        S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg2 hadj2_next _ (by
          simp only [ne_eq, Fin.ext_iff]
          by_cases hj_eq : j = 1
          · subst hj_eq; rw [Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      congr 2
      congr 1
      apply Dart.ext
      ext <;> simp [Nat.mod_eq_of_lt (show 2 * n - j < 2 * n by omega)]

/-- Refocusing of the secondary `2n`-cycle wavefront at the antipodal exit vertex `2m + n` after
`n - 1` steps under any bridge sign `c`. -/
theorem dumbbellSigned_szegedyWalk_pow_rightCycle {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Graph.Sign) :
    (((dumbbellSigned m n c).szegedyWalk (1 / 2)) ^ (n - 1)).mulVec
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (Pi.single
              (dumbbellDart c ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
                (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1 +
            Pi.single
              (dumbbellDart c ⟨2 * m + 2 * n - 1, by omega⟩ ⟨2 * m, by omega⟩
                (by rw [dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)) 1)) =
      (dumbbellSigned m n c).vertexState ⟨2 * m + n, by omega⟩ := by
  rw [dumbbellSigned_szegedyWalk_pow_rightCycle_step hm hn c (by omega) le_rfl]
  set S := dumbbellSigned m n c
  have hnb : S.graph.neighborFinset ⟨2 * m + n, by omega⟩ =
      {⟨2 * m + (n - 1), by omega⟩, ⟨2 * m + n + 1, by omega⟩} := by
    ext w
    have hw := w.isLt
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, S, dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]
    omega
  rw [vertexState_eq_of_neighborFinset_pair S
    (by simp only [ne_eq, Fin.ext_iff]; omega) hnb
    (by rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)
    (by rw [dumbbellSigned_adj_iff, dumbbellEvenGraph_adj_iff_val hm hn]; dsimp only; omega)]
  congr 2
  congr 1
  apply Dart.ext
  have h1 : 2 * m + (2 * n - n) = 2 * m + n := by omega
  have h2 : 2 * m + (2 * n - (n - 1)) % (2 * n) = 2 * m + n + 1 := by
    rw [show 2 * n - (n - 1) = n + 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
  ext <;> simp [h1, h2]

/-- Exact state transfer on `Σ₂ = dumbbellNegBridge m n` at arrival time `m + 1 + n`:
`(U_{1/2})^{m + 1 + n} |0⟩ = |2m + n⟩`. -/
theorem dumbbellNegBridge_szegedyWalk_pow_source {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (((dumbbellNegBridge m n).szegedyWalk (1 / 2)) ^ (m + 1 + n)).mulVec
        ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩) =
      (dumbbellNegBridge m n).vertexState ⟨2 * m + n, by omega⟩ := by
  rw [show m + 1 + n = (n - 1) + 1 + (m + 1) by omega, pow_add, ← Matrix.mulVec_mulVec,
    dumbbellNegBridge_szegedyWalk_pow_bridge hm hn, pow_succ, ← Matrix.mulVec_mulVec,
    dumbbellNegBridge_szegedyWalk_bridge_split hm hn,
    dumbbellSigned_szegedyWalk_pow_rightCycle hm hn .neg]

private theorem coinMatrix_half_mulVec_vertexState_of_degree_eq_two {V : Type*} [Fintype V]
    [DecidableEq V] (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] {u : V}
    (hdeg : S.graph.degree u = 2) :
    (S.coinMatrix (1 / 2)).mulVec (S.vertexState u) = S.vertexState u := by
  ext f
  rw [Matrix.mulVec, dotProduct]
  have hfilter :
      ∑ e : S.graph.Dart, S.coinMatrix (1 / 2) f e * S.vertexState u e =
        ∑ e ∈ S.outgoingDarts u, S.coinMatrix (1 / 2) f e * S.vertexState u e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    rw [S.mem_outgoingDarts_iff] at he
    simp [SignedSimpleGraph.vertexState_apply, he]
  rw [hfilter]
  by_cases hfu : f.fst = u
  · have hcard : (S.outgoingDarts u).card = 2 := by rw [S.card_outgoingDarts u, hdeg]
    have hfmem : f ∈ S.outgoingDarts u := (S.mem_outgoingDarts_iff).mpr hfu
    have hprob_f : S.arcProb (1 / 2) f = 1 / 2 := S.arcProb_half_of_degree_eq_two (hfu ▸ hdeg)
    have hterm : ∀ e ∈ S.outgoingDarts u,
        S.coinMatrix (1 / 2) f e * S.vertexState u e =
          ((1 : ℂ) - if f = e then 1 else 0) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      intro e he
      rw [S.mem_outgoingDarts_iff] at he
      have hprob_e : S.arcProb (1 / 2) e = 1 / 2 := S.arcProb_half_of_degree_eq_two (he ▸ hdeg)
      rw [S.coinMatrix_apply_eq, SignedSimpleGraph.vertexState_apply, hcard]
      simp only [hfu, he, ↓reduceIte, hprob_f, hprob_e, Nat.cast_ofNat]
      have hsq : (2 : ℂ) * (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = 1 := by
        rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [hsq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      hcard]
    have hsingle : ∑ x ∈ S.outgoingDarts u, (if f = x then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single f]
      · simp
      · intro b _ hbf; simp [hbf.symm]
      · intro hnot; exact False.elim (hnot hfmem)
    rw [hsingle, SignedSimpleGraph.vertexState_apply, hcard]
    simp only [hfu, ↓reduceIte, Nat.cast_ofNat]
    ring
  · rw [SignedSimpleGraph.vertexState_apply]
    simp only [hfu, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [S.mem_outgoingDarts_iff] at he
    have hne : ¬ (f.fst = e.fst) := he ▸ hfu
    rw [S.coinMatrix_apply_eq]
    simp only [hne, ↓reduceIte, zero_mul]

private theorem time_reversal_szegedyWalk_pow {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj] {u v : V} {t : ℕ}
    (hu : S.graph.degree u = 2) (hv : S.graph.degree v = 2)
    (hfwd : ((S.szegedyWalk (1 / 2)) ^ t).mulVec (S.vertexState u) = S.vertexState v) :
    ((S.szegedyWalk (1 / 2)) ^ t).mulVec (S.vertexState v) = S.vertexState u := by
  let C := S.coinMatrix (1 / 2)
  let Sh := S.shiftMatrix
  have hCC : C * C = 1 := S.coinMatrix_mul_self (by norm_num) (by norm_num)
  have hSS : Sh * Sh = 1 := S.shiftMatrix_mul_self
  have hinv1 : (C * Sh) * S.szegedyWalk (1 / 2) = 1 := by
    rw [S.szegedyWalk_def]
    calc (C * Sh) * (Sh * C) = C * (Sh * Sh) * C := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Sh, ← Matrix.mul_assoc]
      _ = C * C := by rw [hSS, Matrix.mul_one]
      _ = 1 := hCC
  have hinv_pow : ∀ r : ℕ, (C * Sh) ^ r * S.szegedyWalk (1 / 2) ^ r = 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ']
      calc (C * Sh) ^ r * (C * Sh) * (S.szegedyWalk (1 / 2) * S.szegedyWalk (1 / 2) ^ r)
          = (C * Sh) ^ r * ((C * Sh) * S.szegedyWalk (1 / 2)) * S.szegedyWalk (1 / 2) ^ r := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C * Sh), ← Matrix.mul_assoc]
        _ = 1 := by rw [hinv1, Matrix.mul_one, ih]
  have hconj_pow : ∀ r : ℕ, C * (C * Sh) ^ r = S.szegedyWalk (1 / 2) ^ r * C := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ]
      calc C * ((C * Sh) ^ r * (C * Sh))
          = (C * (C * Sh) ^ r) * (C * Sh) := (Matrix.mul_assoc _ _ _).symm
        _ = (S.szegedyWalk (1 / 2) ^ r * C) * (C * Sh) := by rw [ih]
        _ = S.szegedyWalk (1 / 2) ^ r * (C * C) * Sh := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, ← Matrix.mul_assoc]
        _ = S.szegedyWalk (1 / 2) ^ r * Sh * (C * C) := by rw [hCC, Matrix.mul_one, Matrix.mul_one]
        _ = S.szegedyWalk (1 / 2) ^ r * (Sh * C) * C := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = (S.szegedyWalk (1 / 2) ^ r * S.szegedyWalk (1 / 2)) * C := by
          dsimp only [C, Sh]
          rw [← S.szegedyWalk_def]
  have hback : ((C * Sh) ^ t).mulVec (S.vertexState v) = S.vertexState u := by
    rw [← hfwd, Matrix.mulVec_mulVec, hinv_pow t, Matrix.one_mulVec]
  calc ((S.szegedyWalk (1 / 2)) ^ t).mulVec (S.vertexState v)
      = ((S.szegedyWalk (1 / 2)) ^ t).mulVec (C.mulVec (S.vertexState v)) := by
          rw [coinMatrix_half_mulVec_vertexState_of_degree_eq_two S hv]
    _ = (C * (C * Sh) ^ t).mulVec (S.vertexState v) := by
          rw [Matrix.mulVec_mulVec, ← hconj_pow t]
    _ = C.mulVec (((C * Sh) ^ t).mulVec (S.vertexState v)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = S.vertexState u := by
          rw [hback, coinMatrix_half_mulVec_vertexState_of_degree_eq_two S hu]

/-- Converse state transfer on `Σ₂ = dumbbellNegBridge m n`:
`(U_{1/2})^{m + 1 + n} |2m + n⟩ = |0⟩`. -/
theorem dumbbellNegBridge_szegedyWalk_pow_target {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (((dumbbellNegBridge m n).szegedyWalk (1 / 2)) ^ (m + 1 + n)).mulVec
        ((dumbbellNegBridge m n).vertexState ⟨2 * m + n, by omega⟩) =
      (dumbbellNegBridge m n).vertexState ⟨0, by omega⟩ := by
  refine time_reversal_szegedyWalk_pow (dumbbellNegBridge m n) ?_ ?_
    (dumbbellNegBridge_szegedyWalk_pow_source hm hn)
  · rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  · rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)

/-- Full period `2 * (m + 1 + n)` return to `|0⟩` on `Σ₂ = dumbbellNegBridge m n`. -/
theorem dumbbellNegBridge_szegedyWalk_pow_two_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (((dumbbellNegBridge m n).szegedyWalk (1 / 2)) ^ (2 * (m + 1 + n))).mulVec
        ((dumbbellNegBridge m n).vertexState ⟨0, by omega⟩) =
      (dumbbellNegBridge m n).vertexState ⟨0, by omega⟩ := by
  rw [show 2 * (m + 1 + n) = (m + 1 + n) + (m + 1 + n) by ring, pow_add, ← Matrix.mulVec_mulVec,
    dumbbellNegBridge_szegedyWalk_pow_source hm hn,
    dumbbellNegBridge_szegedyWalk_pow_target hm hn]

/-- Perfect State Transfer on `Σ₂ = dumbbellNegBridge m n` from `0` to `2m + n` at arrival time
`m + 1 + n`. -/
theorem dumbbellNegBridge_hasPST {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).HasPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ (m + 1 + n) := by
  rw [SignedSimpleGraph.hasPST_iff]
  have hd0 : (dumbbellNegBridge m n).graph.degree ⟨0, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  have hdt : (dumbbellNegBridge m n).graph.degree ⟨2 * m + n, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  refine ⟨by omega, by omega, 1, norm_one, ?_⟩
  rw [one_smul]
  exact dumbbellNegBridge_szegedyWalk_pow_source hm hn

/-- Periodic Perfect State Transfer on `Σ₂ = dumbbellNegBridge m n` at every odd multiple
`(2 * k + 1) * (m + 1 + n)`. -/
theorem dumbbellNegBridge_hasPST_odd_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (dumbbellNegBridge m n).HasPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩
      ((2 * k + 1) * (m + 1 + n)) := by
  rw [SignedSimpleGraph.hasPST_iff]
  have hd0 : (dumbbellNegBridge m n).graph.degree ⟨0, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨0, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  have hdt : (dumbbellNegBridge m n).graph.degree ⟨2 * m + n, by omega⟩ = 2 := by
    rw [dumbbellSigned_degree]
    exact dumbbellEvenGraph_degree_of_ne_junctions (v := ⟨2 * m + n, by omega⟩) hm hn
      (by dsimp; omega) (by dsimp; omega)
  refine ⟨by omega, by omega, 1, norm_one, ?_⟩
  rw [one_smul]
  induction k with
  | zero =>
    simp only [Nat.mul_zero, zero_add, one_mul]
    exact dumbbellNegBridge_szegedyWalk_pow_source hm hn
  | succ j ih =>
    rw [show (2 * (j + 1) + 1) * (m + 1 + n) =
        (2 * j + 1) * (m + 1 + n) + 2 * (m + 1 + n) by ring,
      pow_add, ← Matrix.mulVec_mulVec, dumbbellNegBridge_szegedyWalk_pow_two_mul hm hn, ih]

/-- Existence of Perfect State Transfer on `Σ₂ = dumbbellNegBridge m n` between `0` and `2m + n` at
bias `α = 1 / 2`. -/
theorem dumbbellNegBridge_admitsPST {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dumbbellNegBridge m n).AdmitsPST (1 / 2) ⟨0, by omega⟩ ⟨2 * m + n, by omega⟩ := by
  rw [SignedSimpleGraph.admitsPST_iff]
  exact ⟨m + 1 + n, dumbbellNegBridge_hasPST hm hn⟩

/-- Concrete specialization to `dumbbellD406` (`D_{4, 0, 6}`, `m = 2`, `n = 3`): Perfect State
Transfer from vertex `0` to vertex `7` occurs at `6 * (2 * k + 1)` (`6, 18, 30, ...`). -/
theorem dumbbellD406_hasPST_odd_mul (k : ℕ) :
    dumbbellD406.HasPST (1 / 2) 0 7 (6 * (2 * k + 1)) := by
  have h := dumbbellNegBridge_hasPST_odd_mul (m := 2) (n := 3) (by omega) (by omega) k
  rw [show (2 * k + 1) * (2 + 1 + 3) = 6 * (2 * k + 1) by ring] at h
  exact h

end PositivePST

end Papers.arxiv_2609_39890
