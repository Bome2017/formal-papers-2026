module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzam Nosrati, Nicolás Borrajo, Antonio
   Fernández Anta, Vincenzo Mancuso, "Variational Approach for Uniform Quantum Permutation
   Generators", arXiv:2606.10230, https://arxiv.org/abs/2606.10230. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10230/README.md.
-/

public import Papers.arxiv_2606_10230.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith

/-!
# Linear Nearest-Neighbor Topology and Depth-`n` Reachability (`arXiv:2606.10230`)

Formalizes the linear-topology reachability theory of Section 5 and Appendix A of
Nosrati, Borrajo, Fernández Anta, and Mancuso,
*"Variational Approach for Uniform Quantum Permutation Generators"* (`arXiv:2606.10230`):

- Linear path interaction graph `pathGraph n` and adjacent transpositions `adjSwap n i`.
- Disjoint alternating adjacent-swap layers `oddAdjLayer n` (`E₁`) and `evenAdjLayer n` (`E₂`)
  (`main.tex:252-260`).
- Exact circle-folding formula `brickPrefix_apply` for the `c`-layer alternating brick-wall
  permutation, yielding `brickPrefix n n = revPerm n` (`w₀`).
- Elementary Coxeter exchange lemma (`exists_sublist_mul_adjSwap`) and subword property
  (`exists_sublist_of_listAdjPerm_eq_revPerm`).
- **Lemma 1** (`lemma_permutationI`, `main.tex:250-262, 389-400`):
  every `π ∈ S_n` belongs to `(E₁ · E₂)^{n/2}` for even `n`, and to `(E₁ · E₂)^{(n-1)/2} · E₁`
  for odd `n`.
- Appendix A Eq. (`eq: Uij decomposition`, `main.tex:408`): palindromic decomposition of any
  transposition `(i, j)` into `2(j - i) - 1` adjacent swaps, plus an explicit counterexample
  for `n = 3` showing `(E₁ · E₂)^1 ≠ S₃` (explaining why the trailing `· E₁` factor in
  Lemma 1 is essential for odd `n`).
- Nearest-neighbor lower bounds (`linear_size_ge_choose_two` and `linear_depth_ge_sub_one`):
  any adjacent-swap PCS circuit reaching `revPerm n` requires at least `n(n-1)/2` gates and
  (with disjoint matching layers) depth at least `n - 1`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_10230

open Finset

/-! ### Path graph, adjacent transpositions, and disjoint alternating layers `E₁`, `E₂` -/

/-- The `n`-vertex linear nearest-neighbor interaction graph (path graph `P_n`,
`main.tex:231`). -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

/-- Adjacency characterization of `pathGraph n`. -/
theorem pathGraph_adj_iff (n : ℕ) (i j : Fin n) :
    (pathGraph n).Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  rfl

/-- Adjacent transposition swapping indices `i` and `i + 1` in `Fin n`. -/
def adjSwap (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- Swap representation of `adjSwap n i`. -/
theorem adjSwap_eq (n : ℕ) (i : Fin (n - 1)) :
    adjSwap n i = Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- `adjSwap n i` is an involution. -/
@[simp] theorem adjSwap_mul_self (n : ℕ) (i : Fin (n - 1)) :
    adjSwap n i * adjSwap n i = 1 :=
  Equiv.swap_mul_self _ _

/-- Inverse of `adjSwap n i` is itself. -/
@[simp] theorem adjSwap_inv (n : ℕ) (i : Fin (n - 1)) :
    (adjSwap n i)⁻¹ = adjSwap n i :=
  Equiv.symm_swap _ _

/-- Action of `adjSwap n i` on an index `x : Fin n`. -/
theorem adjSwap_apply (n : ℕ) (i : Fin (n - 1)) (x : Fin n) :
    (adjSwap n i x).1 =
      if x.1 = i.1 then i.1 + 1 else if x.1 = i.1 + 1 then i.1 else x.1 := by
  unfold adjSwap
  by_cases h1 : x = ⟨i.1, by omega⟩
  · subst h1; simp
  · by_cases h2 : x = ⟨i.1 + 1, by omega⟩
    · subst h2
      simp
    · have hv1 : x.1 ≠ i.1 := fun h => h1 (Fin.ext h)
      have hv2 : x.1 ≠ i.1 + 1 := fun h => h2 (Fin.ext h)
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hv1, hv2]

/-- Distant adjacent transpositions (`|i - j| ≥ 2`) commute. -/
theorem adjSwap_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    adjSwap n i * adjSwap n j = adjSwap n j * adjSwap n i := by
  ext x
  simp only [Equiv.Perm.mul_apply, adjSwap_apply]
  rcases h with hij | hji <;> split_ifs <;> omega

/-- Braid relation for adjacent transpositions: `s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}`. -/
theorem adjSwap_braid {n : ℕ} (i : Fin (n - 1)) (hi : i.1 + 1 < n - 1) :
    adjSwap n i * adjSwap n ⟨i.1 + 1, hi⟩ * adjSwap n i =
      adjSwap n ⟨i.1 + 1, hi⟩ * adjSwap n i * adjSwap n ⟨i.1 + 1, hi⟩ := by
  ext x
  simp only [Equiv.Perm.mul_apply, adjSwap_apply]
  split_ifs <;> omega

/-- Ordered list of adjacent-swap indices `(0, 2, 4, …)` in the odd layer `E₁`
(`main.tex:254-256`). -/
def oddAdjIndices (n : ℕ) : List (Fin (n - 1)) :=
  (List.finRange (n / 2)).map fun j => ⟨2 * j.1, by omega⟩

/-- Ordered list of adjacent-swap indices `(1, 3, 5, …)` in the even layer `E₂`
(`main.tex:258-259`). -/
def evenAdjIndices (n : ℕ) : List (Fin (n - 1)) :=
  (List.finRange ((n - 1) / 2)).map fun j => ⟨2 * j.1 + 1, by omega⟩

/-- Ordered list of subsystem pairs for the odd layer `E₁` (`main.tex:254-256`). -/
def oddLayerGates (n : ℕ) : List (Fin n × Fin n) :=
  (oddAdjIndices n).map fun i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)

/-- Ordered list of subsystem pairs for the even layer `E₂` (`main.tex:258-259`). -/
def evenLayerGates (n : ℕ) : List (Fin n × Fin n) :=
  (evenAdjIndices n).map fun i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)

/-- Disjointness of `oddLayerGates n`. -/
theorem isDisjointLayer_oddLayerGates (n : ℕ) : IsDisjointLayer (oddLayerGates n) := by
  rw [isDisjointLayer_iff]
  unfold oddLayerGates oddAdjIndices
  rw [List.map_map, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (n / 2))
  intro a b _ _ hne
  have hv : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

/-- Disjointness of `evenLayerGates n`. -/
theorem isDisjointLayer_evenLayerGates (n : ℕ) : IsDisjointLayer (evenLayerGates n) := by
  rw [isDisjointLayer_iff]
  unfold evenLayerGates evenAdjIndices
  rw [List.map_map, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange ((n - 1) / 2))
  intro a b _ _ hne
  have hv : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

/-- Every gate in `oddLayerGates n` is an edge of `pathGraph n`. -/
theorem oddLayerGates_admissible (n : ℕ) :
    ∀ e ∈ oddLayerGates n, (pathGraph n).Adj e.1 e.2 := by
  intro e he
  simp only [oddLayerGates, List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  left
  rfl

/-- Every gate in `evenLayerGates n` is an edge of `pathGraph n`. -/
theorem evenLayerGates_admissible (n : ℕ) :
    ∀ e ∈ evenLayerGates n, (pathGraph n).Adj e.1 e.2 := by
  intro e he
  simp only [evenLayerGates, List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  left
  rfl

/-- The odd adjacent-swap layer `E₁` (`main.tex:254-256`). -/
def oddAdjLayer (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  layerPermSet (oddLayerGates n)

/-- The even adjacent-swap layer `E₂` (`main.tex:258-259`). -/
def evenAdjLayer (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  layerPermSet (evenLayerGates n)

/-- Product of a list of adjacent transpositions (leftmost factor applied last). -/
def listAdjPerm {n : ℕ} : List (Fin (n - 1)) → Equiv.Perm (Fin n)
  | [] => 1
  | i :: rest => adjSwap n i * listAdjPerm rest

/-- Empty adjacent-swap list gives identity. -/
@[simp] theorem listAdjPerm_nil {n : ℕ} :
    listAdjPerm ([] : List (Fin (n - 1))) = 1 := by
  rfl

/-- Cons step of `listAdjPerm`. -/
@[simp] theorem listAdjPerm_cons {n : ℕ} (i : Fin (n - 1)) (rest : List (Fin (n - 1))) :
    listAdjPerm (i :: rest) = adjSwap n i * listAdjPerm rest := by
  rfl

/-- `listAdjPerm` sends list concatenation to multiplication. -/
theorem listAdjPerm_append {n : ℕ} (L₁ L₂ : List (Fin (n - 1))) :
    listAdjPerm (L₁ ++ L₂) = listAdjPerm L₁ * listAdjPerm L₂ := by
  induction L₁ with
  | nil => simp [listAdjPerm]
  | cons i rest ih => simp [listAdjPerm, ih, mul_assoc]

/-- Any sublist of a list `L` of adjacent indices produces an element of `layerPermSet` of the
mapped gate list (reversing order since `evalGateList` applies head first). -/
private theorem listAdjPerm_mem_layerPermSet_of_sublist {n : ℕ}
    {L' L : List (Fin (n - 1))} (hsub : List.Sublist L' L)
    (hcomm : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → adjSwap n a * adjSwap n b = adjSwap n b * adjSwap n a) :
    listAdjPerm L' ∈ layerPermSet (L.map fun i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)) := by
  rw [mem_layerPermSet_iff]
  induction hsub with
  | slnil =>
    refine ⟨fun _ => false, ?_⟩
    exact evalGateList_nil _
  | cons_cons a h ih =>
    rename_i l₁ l₂
    have hcomm' : ∀ x ∈ l₂, ∀ y ∈ l₂, x ≠ y →
        adjSwap n x * adjSwap n y = adjSwap n y * adjSwap n x :=
      fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    obtain ⟨b, hb⟩ := ih hcomm'
    refine ⟨Fin.cons true b, ?_⟩
    change evalGateList
        ((⟨a.1, by omega⟩, ⟨a.1 + 1, by omega⟩) ::
          (l₂.map fun i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)))
        (Fin.cons true b) = _
    rw [evalGateList_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, ite_true]
    rw [hb]
    change listAdjPerm l₁ * adjSwap n a = listAdjPerm (a :: l₁)
    simp only [listAdjPerm]
    have hl1_sub : ∀ x ∈ l₁, x ∈ l₂ := fun x hx => h.subset hx
    clear h ih hb b
    induction l₁ with
    | nil => simp [listAdjPerm]
    | cons x xs ihxs =>
      simp only [listAdjPerm]
      have hxa : adjSwap n x * adjSwap n a = adjSwap n a * adjSwap n x := by
        by_cases heq : x = a
        · subst heq; rfl
        · exact hcomm x (List.mem_cons_of_mem a (hl1_sub x List.mem_cons_self))
            a List.mem_cons_self heq
      rw [mul_assoc, ihxs (fun y hy => hl1_sub y (List.mem_cons_of_mem x hy)),
        ← mul_assoc, hxa, mul_assoc]
  | cons a h ih =>
    rename_i l₁ l₂
    have hcomm' : ∀ x ∈ l₂, ∀ y ∈ l₂, x ≠ y →
        adjSwap n x * adjSwap n y = adjSwap n y * adjSwap n x :=
      fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    obtain ⟨b, hb⟩ := ih hcomm'
    refine ⟨Fin.cons false b, ?_⟩
    change evalGateList
        ((⟨a.1, by omega⟩, ⟨a.1 + 1, by omega⟩) ::
          (l₂.map fun i => (⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)))
        (Fin.cons false b) = _
    rw [evalGateList_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, mul_one]
    exact hb

/-- Every sublist of `oddAdjIndices n` evaluates into `oddAdjLayer n`. -/
theorem listAdjPerm_mem_oddAdjLayer_of_sublist {n : ℕ} {L' : List (Fin (n - 1))}
    (hsub : List.Sublist L' (oddAdjIndices n)) :
    listAdjPerm L' ∈ oddAdjLayer n := by
  refine listAdjPerm_mem_layerPermSet_of_sublist hsub ?_
  intro a ha b hb hne
  simp only [oddAdjIndices, List.mem_map] at ha hb
  rcases ha with ⟨ja, _, rfl⟩
  rcases hb with ⟨jb, _, rfl⟩
  have hv : ja.1 ≠ jb.1 := fun h => hne (Fin.ext (by dsimp; omega))
  exact adjSwap_comm (by dsimp; omega)

/-- Every sublist of `evenAdjIndices n` evaluates into `evenAdjLayer n`. -/
theorem listAdjPerm_mem_evenAdjLayer_of_sublist {n : ℕ} {L' : List (Fin (n - 1))}
    (hsub : List.Sublist L' (evenAdjIndices n)) :
    listAdjPerm L' ∈ evenAdjLayer n := by
  refine listAdjPerm_mem_layerPermSet_of_sublist hsub ?_
  intro a ha b hb hne
  simp only [evenAdjIndices, List.mem_map] at ha hb
  rcases ha with ⟨ja, _, rfl⟩
  rcases hb with ⟨jb, _, rfl⟩
  have hv : ja.1 ≠ jb.1 := fun h => hne (Fin.ext (by dsimp; omega))
  exact adjSwap_comm (by dsimp; omega)

/-- `oddAdjLayer n` matches the explicit disjoint-product description of Eq. (254–256). -/
theorem mem_oddAdjLayer_iff (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ oddAdjLayer n ↔
      ∃ W : Fin (n / 2) → Equiv.Perm (Fin n),
        (∀ j, W j = 1 ∨ W j = adjSwap n ⟨2 * j.1, by omega⟩) ∧
        σ = (List.finRange (n / 2)).foldr (fun j acc => acc * W j) 1 := by
  have heval : ∀ (l : List (Fin (n / 2))) (g : Fin (n / 2) → Bool),
      evalGateList
          (l.map fun j => ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
          (fun k => g (l.get ⟨k.1, by simpa using k.2⟩)) =
        l.foldr (fun j acc => acc * if g j then adjSwap n ⟨2 * j.1, by omega⟩ else 1) 1 := by
    intro l
    induction l with
    | nil => intro g; exact evalGateList_nil _
    | cons a rest ih =>
      intro g
      change evalGateList
          (((⟨2 * a.1, by omega⟩ : Fin n), (⟨2 * a.1 + 1, by omega⟩ : Fin n)) ::
            rest.map fun j => ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
          (fun k => g ((a :: rest).get ⟨k.1, by simpa using k.2⟩)) = _
      rw [evalGateList_cons, List.foldr_cons]
      have hih := ih g
      have htail :
          (fun k : Fin (rest.map fun j : Fin (n / 2) =>
              ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n))).length =>
            g ((a :: rest).get ⟨k.succ.1, by simpa using k.2⟩)) =
          (fun k => g (rest.get ⟨k.1, by simpa using k.2⟩)) := by
        funext k; rfl
      rw [htail, hih, adjSwap_eq]
      rfl
  have hgates : oddLayerGates n =
      (List.finRange (n / 2)).map fun j =>
        ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)) := by
    unfold oddLayerGates oddAdjIndices
    rw [List.map_map]
    rfl
  have hlen : (oddLayerGates n).length = n / 2 := by rw [hgates]; simp
  unfold oddAdjLayer
  rw [mem_layerPermSet_iff]
  constructor
  · rintro ⟨b, rfl⟩
    let g : Fin (n / 2) → Bool := fun j => b ⟨j.1, by rw [hlen]; exact j.2⟩
    refine ⟨fun j => if g j then adjSwap n ⟨2 * j.1, by omega⟩ else 1, ?_, ?_⟩
    · intro j; cases hgj : g j <;> simp [hgj]
    · have hlhs : evalGateList (oddLayerGates n) b =
          evalGateList
            ((List.finRange (n / 2)).map fun j =>
              ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
            (fun k => g ((List.finRange (n / 2)).get ⟨k.1, by simpa using k.2⟩)) := by
        have hstep : ∀ (L : List (Fin n × Fin n))
            (hL : L = (List.finRange (n / 2)).map fun j =>
              ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
            (f : Fin L.length → Bool),
            evalGateList L f =
              evalGateList
                ((List.finRange (n / 2)).map fun j =>
                  ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
                (fun k => f ⟨((List.finRange (n / 2)).get ⟨k.1, by simpa using k.2⟩).1,
                  lt_of_lt_of_eq ((List.finRange (n / 2)).get ⟨k.1, by simpa using k.2⟩).2
                    (by rw [hL, List.length_map, List.length_finRange])⟩) := by
          intro L hL f
          subst hL
          congr 1
          funext k
          congr 1
          apply Fin.ext
          simp [List.get_eq_getElem]
        exact hstep (oddLayerGates n) hgates b
      rw [hlhs, heval]
  · rintro ⟨W, hW, rfl⟩
    let g : Fin (n / 2) → Bool := fun j => decide (W j ≠ 1)
    let b : Fin (oddLayerGates n).length → Bool :=
      fun k => g ⟨k.1, by rw [← hlen]; exact k.2⟩
    refine ⟨b, ?_⟩
    have hW_eq : ∀ j : Fin (n / 2),
        (if g j then adjSwap n ⟨2 * j.1, by omega⟩ else 1) = W j := by
      intro j
      rcases hW j with h1 | h2
      · simp [g, h1]
      · by_cases hne : W j = 1
        · simp [g, hne]
        · simp [g, hne, h2.symm]
    have hlhs : evalGateList (oddLayerGates n) b =
        evalGateList
          ((List.finRange (n / 2)).map fun j =>
            ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
          (fun k => g ((List.finRange (n / 2)).get ⟨k.1, by simpa using k.2⟩)) := by
      have hstep : ∀ (L : List (Fin n × Fin n))
          (hL : L = (List.finRange (n / 2)).map fun j =>
            ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
          (hLl : L.length = n / 2),
          evalGateList L (fun k => g ⟨k.1, by rw [← hLl]; exact k.2⟩) =
            evalGateList
              ((List.finRange (n / 2)).map fun j =>
                ((⟨2 * j.1, by omega⟩ : Fin n), (⟨2 * j.1 + 1, by omega⟩ : Fin n)))
              (fun k => g ((List.finRange (n / 2)).get ⟨k.1, by simpa using k.2⟩)) := by
        intro L hL hLl
        subst hL
        congr 1
        funext k
        congr 1
        apply Fin.ext
        simp [List.get_eq_getElem]
      exact hstep (oddLayerGates n) hgates hlen
    rw [hlhs, heval]
    congr 1
    funext j acc
    rw [hW_eq j]

/-! ### Alternating brick-wall permutations and the circle-folding formula -/

/-- The reversal permutation `w₀ ∈ S_n` mapping `x ↦ n - 1 - x`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨n - 1 - x.1, by omega⟩
  invFun x := ⟨n - 1 - x.1, by omega⟩
  left_inv x := Fin.ext (by dsimp; omega)
  right_inv x := Fin.ext (by dsimp; omega)

/-- Value of `revPerm n`. -/
theorem revPerm_apply (n : ℕ) (x : Fin n) : (revPerm n x).1 = n - 1 - x.1 := by
  rfl

/-- `revPerm n` is an involution. -/
@[simp] theorem revPerm_inv (n : ℕ) : (revPerm n)⁻¹ = revPerm n := by
  rfl

/-- Full odd-layer permutation `e₁ = ∏_{j < n/2} adjSwap (2j)`. -/
def brickOddPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  listAdjPerm (oddAdjIndices n)

/-- Product representation of `brickOddPerm n`. -/
theorem brickOddPerm_eq (n : ℕ) :
    brickOddPerm n = listAdjPerm ((List.finRange (n / 2)).map fun j => ⟨2 * j.1, by omega⟩) := by
  rfl

/-- Full even-layer permutation `e₂ = ∏_{j < (n-1)/2} adjSwap (2j+1)`. -/
def brickEvenPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  listAdjPerm (evenAdjIndices n)

/-- Product representation of `brickEvenPerm n`. -/
theorem brickEvenPerm_eq (n : ℕ) :
    brickEvenPerm n =
      listAdjPerm ((List.finRange ((n - 1) / 2)).map fun j => ⟨2 * j.1 + 1, by omega⟩) := by
  rfl

/-- Closed-form action of `brickOddPerm n`. -/
theorem brickOddPerm_apply (n : ℕ) (x : Fin n) :
    (brickOddPerm n x).1 =
      if x.1 % 2 = 0 then (if x.1 + 1 < n then x.1 + 1 else x.1) else x.1 - 1 := by
  unfold brickOddPerm oddAdjIndices
  suffices h : ∀ (k : ℕ) (hk : k ≤ n / 2) (x : Fin n),
      (listAdjPerm ((List.finRange k).map fun j => (⟨2 * j.1, by omega⟩ : Fin (n - 1))) x).1 =
        if x.1 < 2 * k then (if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1) else x.1 by
    have hspec := h (n / 2) le_rfl x
    rw [hspec]
    split_ifs <;> omega
  intro k
  induction k with
  | zero => intro _ x; simp
  | succ k ih =>
    intro hk x
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, listAdjPerm_append,
      Equiv.Perm.mul_apply]
    have hmap : ((List.finRange k).map Fin.castSucc).map
        (fun j : Fin (k + 1) => (⟨2 * j.1, by omega⟩ : Fin (n - 1))) =
        (List.finRange k).map (fun j : Fin k => (⟨2 * j.1, by omega⟩ : Fin (n - 1))) := by
      rw [List.map_map]; rfl
    rw [hmap, ih (by omega)]
    simp only [listAdjPerm, mul_one, Fin.val_last, adjSwap_apply]
    split_ifs <;> omega

/-- Closed-form action of `brickEvenPerm n`. -/
theorem brickEvenPerm_apply (n : ℕ) (x : Fin n) :
    (brickEvenPerm n x).1 =
      if x.1 % 2 = 1 then (if x.1 + 1 < n then x.1 + 1 else x.1)
      else (if 0 < x.1 then x.1 - 1 else 0) := by
  unfold brickEvenPerm evenAdjIndices
  suffices h : ∀ (k : ℕ) (hk : k ≤ (n - 1) / 2) (x : Fin n),
      (listAdjPerm ((List.finRange k).map fun j => (⟨2 * j.1 + 1, by omega⟩ : Fin (n - 1))) x).1 =
        if 0 < x.1 ∧ x.1 < 2 * k + 1 then (if x.1 % 2 = 1 then x.1 + 1 else x.1 - 1)
        else x.1 by
    have hspec := h ((n - 1) / 2) le_rfl x
    rw [hspec]
    split_ifs <;> omega
  intro k
  induction k with
  | zero =>
    intro _ x
    simp only [List.finRange_zero, List.map_nil, listAdjPerm, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    intro hk x
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, listAdjPerm_append,
      Equiv.Perm.mul_apply]
    have hmap : ((List.finRange k).map Fin.castSucc).map
        (fun j : Fin (k + 1) => (⟨2 * j.1 + 1, by omega⟩ : Fin (n - 1))) =
        (List.finRange k).map (fun j : Fin k => (⟨2 * j.1 + 1, by omega⟩ : Fin (n - 1))) := by
      rw [List.map_map]; rfl
    rw [hmap, ih (by omega)]
    simp only [listAdjPerm, mul_one, Fin.val_last, adjSwap_apply]
    split_ifs <;> omega

/-- `brickOddPerm n` is an involution. -/
@[simp] theorem brickOddPerm_mul_self (n : ℕ) :
    brickOddPerm n * brickOddPerm n = 1 := by
  ext x
  have := x.2
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, brickOddPerm_apply]
  split_ifs <;> omega

/-- `brickEvenPerm n` is an involution. -/
@[simp] theorem brickEvenPerm_mul_self (n : ℕ) :
    brickEvenPerm n * brickEvenPerm n = 1 := by
  ext x
  have := x.2
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, brickEvenPerm_apply]
  set y := (brickEvenPerm n x).1
  have hy : y = if x.1 % 2 = 1 then (if x.1 + 1 < n then x.1 + 1 else x.1)
      else (if 0 < x.1 then x.1 - 1 else 0) := brickEvenPerm_apply n x
  split_ifs at hy ⊢ <;> omega

/-- Circle-folding map `ℤ/(2nℤ) → {0, …, n - 1}` sending `r < n` to `r` and `r ≥ n` to
`2n - 1 - r`. -/
def circleFold (n : ℕ) (j : ℕ) : ℕ :=
  let r := j % (2 * n)
  if r < n then r else 2 * n - 1 - r

/-- Explicit modular formula for `circleFold n j`. -/
theorem circleFold_eq (n j : ℕ) :
    circleFold n j = if j % (2 * n) < n then j % (2 * n) else 2 * n - 1 - j % (2 * n) := by
  rfl

/-- Alternating brick-wall prefix permutation after `c` layers (layer 0 = `e₁`, layer 1 = `e₂`,
… applied to wire positions). -/
def brickPrefix (n : ℕ) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | c + 1 => (if c % 2 = 0 then brickOddPerm n else brickEvenPerm n) * brickPrefix n c

/-- Base case `brickPrefix n 0 = 1`. -/
@[simp] theorem brickPrefix_zero (n : ℕ) : brickPrefix n 0 = 1 := by
  rfl

/-- Step equation for `brickPrefix n (c + 1)`. -/
@[simp] theorem brickPrefix_succ (n c : ℕ) :
    brickPrefix n (c + 1) =
      (if c % 2 = 0 then brickOddPerm n else brickEvenPerm n) * brickPrefix n c := by
  rfl

/-- Exact circle-folding formula for the wire position of element `x` after `c` brick-wall
layers (`c ≤ n`). -/
theorem brickPrefix_apply (n : ℕ) (c : ℕ) (hc : c ≤ n) (x : Fin n) :
    (brickPrefix n c x).1 =
      if x.1 % 2 = 0 then circleFold n (x.1 + c)
      else circleFold n (x.1 + 2 * n - c) := by
  induction c with
  | zero =>
    have hx := x.2
    have hmod1 : x.1 % (2 * n) = x.1 := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (x.1 + 2 * n) % (2 * n) = x.1 := by
      rw [Nat.add_mod_right, hmod1]
    simp only [brickPrefix, Equiv.Perm.one_apply, circleFold, add_zero, Nat.sub_zero,
      hmod1, hmod2]
    split_ifs <;> omega
  | succ c ih =>
    have hx := x.2
    simp only [brickPrefix, Equiv.Perm.mul_apply]
    by_cases hcp : c % 2 = 0
    · simp only [hcp, ↓reduceIte, brickOddPerm_apply, ih (by omega)]
      by_cases hxp : x.1 % 2 = 0
      · simp only [hxp, ↓reduceIte, circleFold,
          Nat.mod_eq_of_lt (show x.1 + c < 2 * n by omega),
          Nat.mod_eq_of_lt (show x.1 + (c + 1) < 2 * n by omega)]
        split_ifs <;> omega
      · simp only [hxp, ↓reduceIte, circleFold]
        by_cases hge : x.1 ≥ c
        · have hm1 : (x.1 + 2 * n - c) % (2 * n) = x.1 - c := by
            have heq : x.1 + 2 * n - c = (x.1 - c) + 2 * n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hgt : x.1 ≥ c + 1
          · have hm2 : (x.1 + 2 * n - (c + 1)) % (2 * n) = x.1 - (c + 1) := by
              have heq : x.1 + 2 * n - (c + 1) = (x.1 - (c + 1)) + 2 * n := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [hm1, hm2]
            split_ifs <;> omega
          · omega
        · have hm1 : (x.1 + 2 * n - c) % (2 * n) = x.1 + 2 * n - c :=
            Nat.mod_eq_of_lt (by omega)
          have hm2 : (x.1 + 2 * n - (c + 1)) % (2 * n) = x.1 + 2 * n - (c + 1) :=
            Nat.mod_eq_of_lt (by omega)
          simp only [hm1, hm2]
          split_ifs <;> omega
    · simp only [hcp, ↓reduceIte, brickEvenPerm_apply, ih (by omega)]
      by_cases hxp : x.1 % 2 = 0
      · simp only [hxp, ↓reduceIte, circleFold,
          Nat.mod_eq_of_lt (show x.1 + c < 2 * n by omega),
          Nat.mod_eq_of_lt (show x.1 + (c + 1) < 2 * n by omega)]
        split_ifs <;> omega
      · simp only [hxp, ↓reduceIte, circleFold]
        by_cases hge : x.1 ≥ c + 1
        · have hm1 : (x.1 + 2 * n - c) % (2 * n) = x.1 - c := by
            have heq : x.1 + 2 * n - c = (x.1 - c) + 2 * n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (x.1 + 2 * n - (c + 1)) % (2 * n) = x.1 - (c + 1) := by
            have heq : x.1 + 2 * n - (c + 1) = (x.1 - (c + 1)) + 2 * n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hm1, hm2]
          split_ifs <;> omega
        · by_cases heqxc : x.1 = c
          · have hm1 : (x.1 + 2 * n - c) % (2 * n) = 0 := by
              have heq : x.1 + 2 * n - c = 2 * n := by omega
              rw [heq, Nat.mod_self]
            have hm2 : (x.1 + 2 * n - (c + 1)) % (2 * n) = 2 * n - 1 := by
              have heq : x.1 + 2 * n - (c + 1) = 2 * n - 1 := by omega
              rw [heq, Nat.mod_eq_of_lt (by omega)]
            have h0lt : 0 < n := by omega
            have hnotlt : ¬ (2 * n - 1 < n) := by omega
            simp only [hm1, hm2, h0lt, hnotlt, ↓reduceIte, Nat.zero_mod, zero_ne_one, lt_irrefl]
            omega
          · have hm1 : (x.1 + 2 * n - c) % (2 * n) = x.1 + 2 * n - c :=
              Nat.mod_eq_of_lt (by omega)
            have hm2 : (x.1 + 2 * n - (c + 1)) % (2 * n) = x.1 + 2 * n - (c + 1) :=
              Nat.mod_eq_of_lt (by omega)
            simp only [hm1, hm2]
            split_ifs <;> omega

/-- After `n` alternating brick-wall layers, every element lands at its reversal `n - 1 - x`. -/
theorem brickPrefix_full_eq_revPerm (n : ℕ) : brickPrefix n n = revPerm n := by
  ext x
  rw [brickPrefix_apply n n le_rfl x, revPerm_apply]
  have hx := x.2
  have h1 : (x.1 + n) % (2 * n) = x.1 + n := Nat.mod_eq_of_lt (by omega)
  have h2 : (x.1 + 2 * n - n) % (2 * n) = x.1 + n := by
    have heq : x.1 + 2 * n - n = x.1 + n := by omega
    rw [heq, h1]
  simp only [circleFold, h1, h2]
  split_ifs <;> omega

/-! ### Elementary Coxeter exchange lemma, subword property, and Lemma 1 -/

/-- Inversion count of a permutation `π ∈ S_n`. -/
def invCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1).card

/-- Right-multiplying by `adjSwap n i` increases `invCount` by `1` whenever `π i < π (i + 1)`. -/
theorem invCount_mul_adjSwap {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (h : π ⟨i.1, by omega⟩ < π ⟨i.1 + 1, by omega⟩) :
    invCount (π * adjSwap n i) = invCount π + 1 := by
  unfold invCount
  let i₀ : Fin n := ⟨i.1, by omega⟩
  let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
  let S := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1
  let T := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ (π * adjSwap n i) p.2 < (π * adjSwap n i) p.1
  let f : Fin n × Fin n → Fin n × Fin n := fun p => (adjSwap n i p.1, adjSwap n i p.2)
  have hi0 : adjSwap n i i₀ = i₁ := by
    apply Fin.ext; rw [adjSwap_apply]; simp [i₀, i₁]
  have hi1 : adjSwap n i i₁ = i₀ := by
    apply Fin.ext; rw [adjSwap_apply]; simp [i₀, i₁]
  have hmem_pair : (i₀, i₁) ∈ T := by
    dsimp only [T]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by change i.1 < i.1 + 1; omega, ?_⟩
    simp only [Equiv.Perm.mul_apply, hi0, hi1]
    exact h
  have hcard : S.card = (T.erase (i₀, i₁)).card := by
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · intro p hp
      dsimp only [S] at hp
      rw [Finset.mem_filter] at hp
      dsimp only [T]
      rw [Finset.mem_erase, Finset.mem_filter]
      have hne_pair : f p ≠ (i₀, i₁) := by
        intro heq
        have h1 : adjSwap n i p.1 = i₀ := congrArg Prod.fst heq
        have h2 : adjSwap n i p.2 = i₁ := congrArg Prod.snd heq
        have hp1 : p.1 = i₁ := by
          have := congrArg (adjSwap n i) h1
          simp only [← Equiv.Perm.mul_apply, adjSwap_mul_self, Equiv.Perm.one_apply] at this
          rw [this, hi0]
        have hp2 : p.2 = i₀ := by
          have := congrArg (adjSwap n i) h2
          simp only [← Equiv.Perm.mul_apply, adjSwap_mul_self, Equiv.Perm.one_apply] at this
          rw [this, hi1]
        have hlt := hp.2.1
        rw [hp1, hp2] at hlt
        change i.1 + 1 < i.1 at hlt
        omega
      refine ⟨hne_pair, Finset.mem_univ _, ?_, ?_⟩
      · change (adjSwap n i p.1).1 < (adjSwap n i p.2).1
        have hp12 : p.1.1 < p.2.1 := hp.2.1
        have hnot_i : ¬ (p.1 = i₀ ∧ p.2 = i₁) := by
          rintro ⟨h1, h2⟩
          rw [h1, h2] at hp
          exact not_lt.mpr (le_of_lt h) hp.2.2
        rw [adjSwap_apply, adjSwap_apply]
        by_cases ha : p.1.1 = i.1 <;> by_cases hb : p.2.1 = i.1 + 1
        · exact absurd ⟨Fin.ext ha, Fin.ext hb⟩ hnot_i
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega
      · have hcancel : ∀ x, adjSwap n i (adjSwap n i x) = x := fun x => by
          rw [← Equiv.Perm.mul_apply, adjSwap_mul_self, Equiv.Perm.one_apply]
        simp only [f, Equiv.Perm.mul_apply, hcancel]
        exact hp.2.2
    · intro p _ q _ hpq
      have h1 := congrArg (adjSwap n i) (congrArg Prod.fst hpq)
      have h2 := congrArg (adjSwap n i) (congrArg Prod.snd hpq)
      simp only [f, ← Equiv.Perm.mul_apply, adjSwap_mul_self, Equiv.Perm.one_apply] at h1 h2
      exact Prod.ext h1 h2
    · intro q hq
      dsimp only [T] at hq
      rw [Finset.mem_erase, Finset.mem_filter] at hq
      refine ⟨f q, ?_, ?_⟩
      · dsimp only [S]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, hq.2.2.2⟩
        change (adjSwap n i q.1).1 < (adjSwap n i q.2).1
        have hq12 : q.1.1 < q.2.1 := hq.2.2.1
        have hne_i : ¬ (q.1 = i₀ ∧ q.2 = i₁) := fun ⟨h1, h2⟩ => hq.1 (Prod.ext h1 h2)
        rw [adjSwap_apply, adjSwap_apply]
        by_cases ha : q.1.1 = i.1 <;> by_cases hb : q.2.1 = i.1 + 1
        · exact absurd ⟨Fin.ext ha, Fin.ext hb⟩ hne_i
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega
      · apply Prod.ext <;>
          simp only [f, ← Equiv.Perm.mul_apply, adjSwap_mul_self, Equiv.Perm.one_apply]
  rw [Finset.card_erase_of_mem hmem_pair] at hcard
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨(i₀, i₁), hmem_pair⟩
  change T.card = S.card + 1
  omega

/-- Every permutation has inversion count at most `n * n`. -/
theorem invCount_le (n : ℕ) (π : Equiv.Perm (Fin n)) : invCount π ≤ n * n := by
  calc
    invCount π ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp

/-- A permutation with no adjacent ascent equals `revPerm n`. -/
theorem eq_revPerm_of_no_ascent {n : ℕ} (π : Equiv.Perm (Fin n))
    (hdec : ∀ i : Fin (n - 1), π ⟨i.1 + 1, by omega⟩ < π ⟨i.1, by omega⟩) :
    π = revPerm n := by
  have hanti : ∀ a b : Fin n, a.1 < b.1 → (π b).1 < (π a).1 := by
    intro a b hab
    obtain ⟨k, hk⟩ : ∃ k, b.1 = a.1 + k + 1 := ⟨b.1 - a.1 - 1, by omega⟩
    induction k generalizing b with
    | zero =>
      have hi : a.1 < n - 1 := by omega
      have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hb]
      exact hdec ⟨a.1, hi⟩
    | succ k ih =>
      let m : Fin n := ⟨a.1 + k + 1, by omega⟩
      have hm1 : (π m).1 < (π a).1 := ih m (by dsimp [m]; omega) rfl
      have hm2 : (π b).1 < (π m).1 := by
        have hb : b = ⟨m.1 + 1, by dsimp [m]; omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [hb]
        exact hdec ⟨m.1, by dsimp [m]; omega⟩
      omega
  have hle : ∀ x : Fin n, (π x).1 ≤ n - 1 - x.1 := by
    intro x
    have hx := x.2
    have hge : ∀ k : ℕ, k ≤ x.1 → (π ⟨x.1 - k, by omega⟩).1 ≥ (π x).1 + k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep := hanti ⟨x.1 - (k + 1), by omega⟩ ⟨x.1 - k, by omega⟩ (by dsimp; omega)
        have hprev := ih (by omega)
        omega
    have h0 := hge x.1 le_rfl
    have hlt := (π ⟨0, by omega⟩).2
    omega
  have hge : ∀ x : Fin n, n - 1 - x.1 ≤ (π x).1 := by
    intro x
    have hx := x.2
    have hdown : ∀ (k : ℕ) (hk : x.1 + k < n), (π x).1 ≥ (π ⟨x.1 + k, hk⟩).1 + k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep := hanti ⟨x.1 + k, by omega⟩ ⟨x.1 + (k + 1), by omega⟩ (by dsimp; omega)
        have hprev := ih (by omega)
        omega
    have hlast := hdown (n - 1 - x.1) (by omega)
    omega
  ext x
  rw [revPerm_apply]
  have h1 := hle x
  have h2 := hge x
  omega

/-- **Elementary Exchange Lemma**: if a list `L` of adjacent transpositions evaluates to `w`
with a descent `w (a + 1) < w a`, then deleting one entry from `L` yields `w * adjSwap n a`. -/
theorem exists_sublist_mul_adjSwap {n : ℕ} (L : List (Fin (n - 1))) (a : Fin (n - 1))
    (hdesc : listAdjPerm L ⟨a.1 + 1, by omega⟩ < listAdjPerm L ⟨a.1, by omega⟩) :
    ∃ L' : List (Fin (n - 1)),
      List.Sublist L' L ∧ listAdjPerm L' = listAdjPerm L * adjSwap n a := by
  induction L with
  | nil =>
    simp only [listAdjPerm, Equiv.Perm.one_apply] at hdesc
    change a.1 + 1 < a.1 at hdesc
    omega
  | cons i rest ih =>
    let u := listAdjPerm rest
    have hw : listAdjPerm (i :: rest) = adjSwap n i * u := rfl
    have hne : u ⟨a.1 + 1, by omega⟩ ≠ u ⟨a.1, by omega⟩ := by
      intro heq
      have := u.injective heq
      have := congrArg Fin.val this
      dsimp at this
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨rest', hsub, hperm⟩ := ih hlt
      exact ⟨i :: rest', List.Sublist.cons_cons i hsub, by simp [listAdjPerm, hperm, mul_assoc]⟩
    · have hdesc' : (adjSwap n i (u ⟨a.1 + 1, by omega⟩)).1 <
          (adjSwap n i (u ⟨a.1, by omega⟩)).1 := hdesc
      have hgt' : (u ⟨a.1, by omega⟩).1 < (u ⟨a.1 + 1, by omega⟩).1 := hgt
      rw [adjSwap_apply, adjSwap_apply] at hdesc'
      have hua : (u ⟨a.1, by omega⟩).1 = i.1 := by split_ifs at hdesc' <;> omega
      have hua1 : (u ⟨a.1 + 1, by omega⟩).1 = i.1 + 1 := by split_ifs at hdesc' <;> omega
      have hcomm : adjSwap n i * u = u * adjSwap n a := by
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hx0 : x = ⟨a.1, by omega⟩
        · rw [hx0]
          have h1 : (adjSwap n a ⟨a.1, by omega⟩) = ⟨a.1 + 1, by omega⟩ := by
            apply Fin.ext; rw [adjSwap_apply]; simp
          rw [h1, adjSwap_apply, hua, hua1]
          simp
        · by_cases hx1 : x = ⟨a.1 + 1, by omega⟩
          · rw [hx1]
            have h1 : (adjSwap n a ⟨a.1 + 1, by omega⟩) = ⟨a.1, by omega⟩ := by
              apply Fin.ext; rw [adjSwap_apply]; simp
            rw [h1, adjSwap_apply, hua1, hua]
            simp
          · have h1 : adjSwap n a x = x := by
              apply Fin.ext; rw [adjSwap_apply]
              have hv0 : x.1 ≠ a.1 := fun h => hx0 (Fin.ext h)
              have hv1 : x.1 ≠ a.1 + 1 := fun h => hx1 (Fin.ext h)
              simp [hv0, hv1]
            have hux0 : (u x).1 ≠ i.1 := fun h =>
              hx0 (u.injective (Fin.ext (h.trans hua.symm)))
            have hux1 : (u x).1 ≠ i.1 + 1 := fun h =>
              hx1 (u.injective (Fin.ext (h.trans hua1.symm)))
            rw [h1, adjSwap_apply]
            simp [hux0, hux1]
      refine ⟨rest, List.Sublist.cons i (List.Sublist.refl rest), ?_⟩
      change u = adjSwap n i * u * adjSwap n a
      rw [hcomm, mul_assoc, adjSwap_mul_self, mul_one]

/-- **Subword Property for `w₀`**: if a list `L` of adjacent transpositions evaluates to
`revPerm n`, then EVERY permutation `π ∈ S_n` is realized by some sublist `L' <+ L`. -/
theorem exists_sublist_of_listAdjPerm_eq_revPerm {n : ℕ} (L : List (Fin (n - 1)))
    (hL : listAdjPerm L = revPerm n) (π : Equiv.Perm (Fin n)) :
    ∃ L' : List (Fin (n - 1)), List.Sublist L' L ∧ listAdjPerm L' = π := by
  suffices ∀ d : ℕ, ∀ σ : Equiv.Perm (Fin n), n * n - invCount σ ≤ d →
      ∃ L' : List (Fin (n - 1)), List.Sublist L' L ∧ listAdjPerm L' = σ by
    exact this (n * n) π (Nat.sub_le _ _)
  intro d
  induction d with
  | zero =>
    intro σ hd
    by_cases hasc : ∃ i : Fin (n - 1), σ ⟨i.1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩
    · rcases hasc with ⟨i, hi⟩
      have hinc := invCount_mul_adjSwap σ i hi
      have hle := invCount_le n (σ * adjSwap n i)
      omega
    · push Not at hasc
      have hdec : ∀ i : Fin (n - 1), σ ⟨i.1 + 1, by omega⟩ < σ ⟨i.1, by omega⟩ := by
        intro i
        have hne : σ ⟨i.1 + 1, by omega⟩ ≠ σ ⟨i.1, by omega⟩ := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        exact lt_of_le_of_ne (hasc i) hne
      exact ⟨L, List.Sublist.refl L, hL.trans (eq_revPerm_of_no_ascent σ hdec).symm⟩
  | succ d ih =>
    intro σ hd
    by_cases hasc : ∃ i : Fin (n - 1), σ ⟨i.1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩
    · rcases hasc with ⟨i, hi⟩
      have hinc := invCount_mul_adjSwap σ i hi
      have hle := invCount_le n (σ * adjSwap n i)
      obtain ⟨L₁, hsub₁, hperm₁⟩ := ih (σ * adjSwap n i) (by omega)
      have hdesc : listAdjPerm L₁ ⟨i.1 + 1, by omega⟩ < listAdjPerm L₁ ⟨i.1, by omega⟩ := by
        rw [hperm₁]
        simp only [Equiv.Perm.mul_apply]
        have hi0 : adjSwap n i ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext; rw [adjSwap_apply]; simp
        have hi1 : adjSwap n i ⟨i.1 + 1, by omega⟩ = ⟨i.1, by omega⟩ := by
          apply Fin.ext; rw [adjSwap_apply]; simp
        rw [hi0, hi1]
        exact hi
      obtain ⟨L₂, hsub₂, hperm₂⟩ := exists_sublist_mul_adjSwap L₁ i hdesc
      refine ⟨L₂, hsub₂.trans hsub₁, ?_⟩
      rw [hperm₂, hperm₁, mul_assoc, adjSwap_mul_self, mul_one]
    · push Not at hasc
      have hdec : ∀ i : Fin (n - 1), σ ⟨i.1 + 1, by omega⟩ < σ ⟨i.1, by omega⟩ := by
        intro i
        have hne : σ ⟨i.1 + 1, by omega⟩ ≠ σ ⟨i.1, by omega⟩ := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        exact lt_of_le_of_ne (hasc i) hne
      exact ⟨L, List.Sublist.refl L, hL.trans (eq_revPerm_of_no_ascent σ hdec).symm⟩

/-- Alternating list of `k` pairs of `(oddAdjIndices n ++ evenAdjIndices n)`. -/
def oddEvenPairList (n : ℕ) : ℕ → List (Fin (n - 1))
  | 0 => []
  | k + 1 => oddEvenPairList n k ++ (oddAdjIndices n ++ evenAdjIndices n)

/-- Every sublist of `oddEvenPairList n k` evaluates into `(E₁ · E₂)^k`. -/
private theorem listAdjPerm_mem_setProdPow_of_sublist {n : ℕ} (k : ℕ)
    {L' : List (Fin (n - 1))} (hsub : List.Sublist L' (oddEvenPairList n k)) :
    listAdjPerm L' ∈ setProdPow (setProduct (oddAdjLayer n) (evenAdjLayer n)) k := by
  induction k generalizing L' with
  | zero =>
    have heq : L' = [] := List.sublist_nil.mp hsub
    subst heq
    simp [listAdjPerm, setProdPow_zero]
  | succ k ih =>
    simp only [oddEvenPairList] at hsub
    obtain ⟨L₁, L₂, rfl, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hsub
    obtain ⟨A, B, rfl, hsubA, hsubB⟩ := List.sublist_append_iff.mp hsub₂
    rw [listAdjPerm_append, listAdjPerm_append, setProdPow_succ, mem_setProduct_iff]
    exact ⟨listAdjPerm L₁, ih hsub₁, listAdjPerm A * listAdjPerm B,
      (mem_setProduct_iff).mpr
        ⟨listAdjPerm A, listAdjPerm_mem_oddAdjLayer_of_sublist hsubA,
         listAdjPerm B, listAdjPerm_mem_evenAdjLayer_of_sublist hsubB, rfl⟩, rfl⟩

/-- `listAdjPerm (oddEvenPairList n k)` equals `(brickPrefix n (2 * k))⁻¹`. -/
private theorem listAdjPerm_oddEvenPairList_eq_inv_brickPrefix (n k : ℕ) :
    listAdjPerm (oddEvenPairList n k) = (brickPrefix n (2 * k))⁻¹ := by
  induction k with
  | zero => simp [oddEvenPairList, brickPrefix]
  | succ k ih =>
    have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [oddEvenPairList, listAdjPerm_append, listAdjPerm_append, ih, h2k]
    simp only [brickPrefix, show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega,
      ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, mul_inv_rev]
    have ho : (brickOddPerm n)⁻¹ = brickOddPerm n := by
      rw [inv_eq_iff_mul_eq_one, brickOddPerm_mul_self]
    have he : (brickEvenPerm n)⁻¹ = brickEvenPerm n := by
      rw [inv_eq_iff_mul_eq_one, brickEvenPerm_mul_self]
    rw [ho, he, mul_assoc]
    rfl

/-- **Lemma 1 (even case)** (`\label{lemma:permutationI}`, `main.tex:250-262, 389-400`):
for even `n`, every permutation `π ∈ S_n` belongs to `(E₁ · E₂)^{n / 2}`. -/
theorem lemma_permutationI_even {n : ℕ} (heven : Even n) (π : Equiv.Perm (Fin n)) :
    π ∈ setProdPow (setProduct (oddAdjLayer n) (evenAdjLayer n)) (n / 2) := by
  have h2 : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
  have hfull : listAdjPerm (oddEvenPairList n (n / 2)) = revPerm n := by
    rw [listAdjPerm_oddEvenPairList_eq_inv_brickPrefix, h2, brickPrefix_full_eq_revPerm,
      revPerm_inv]
  obtain ⟨L', hsub, hperm⟩ := exists_sublist_of_listAdjPerm_eq_revPerm _ hfull π
  rw [← hperm]
  exact listAdjPerm_mem_setProdPow_of_sublist (n / 2) hsub

/-- **Lemma 1 (odd case)** (`\label{lemma:permutationI}`, `main.tex:250-262, 389-400`):
for odd `n`, every permutation `π ∈ S_n` belongs to `(E₁ · E₂)^{(n - 1) / 2} · E₁`. -/
theorem lemma_permutationI_odd {n : ℕ} (hodd : Odd n) (π : Equiv.Perm (Fin n)) :
    π ∈ setProduct
      (setProdPow (setProduct (oddAdjLayer n) (evenAdjLayer n)) ((n - 1) / 2))
      (oddAdjLayer n) := by
  let k := (n - 1) / 2
  have h2k1 : 2 * k + 1 = n := by rcases hodd with ⟨m, rfl⟩; omega
  have hfull : listAdjPerm (oddEvenPairList n k ++ oddAdjIndices n) = revPerm n := by
    rw [listAdjPerm_append, listAdjPerm_oddEvenPairList_eq_inv_brickPrefix]
    have ho : (brickOddPerm n)⁻¹ = brickOddPerm n := by
      rw [inv_eq_iff_mul_eq_one, brickOddPerm_mul_self]
    have hb : brickPrefix n n = brickOddPerm n * brickPrefix n (2 * k) := by
      rw [← h2k1]
      simp [brickPrefix, show (2 * k) % 2 = 0 by omega]
    have hinv : (brickPrefix n n)⁻¹ = (brickPrefix n (2 * k))⁻¹ * brickOddPerm n := by
      rw [hb, mul_inv_rev, ho]
    change (brickPrefix n (2 * k))⁻¹ * brickOddPerm n = _
    rw [← hinv, brickPrefix_full_eq_revPerm, revPerm_inv]
  obtain ⟨L', hsub, hperm⟩ := exists_sublist_of_listAdjPerm_eq_revPerm _ hfull π
  obtain ⟨L₁, L₂, rfl, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hsub
  rw [← hperm, listAdjPerm_append, mem_setProduct_iff]
  exact ⟨listAdjPerm L₁, listAdjPerm_mem_setProdPow_of_sublist k hsub₁,
    listAdjPerm L₂, listAdjPerm_mem_oddAdjLayer_of_sublist hsub₂, rfl⟩

/-- **Lemma 1 (combined)** (`\label{lemma:permutationI}`, `main.tex:250-262, 389-400`). -/
theorem lemma_permutationI (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (Even n → π ∈ setProdPow (setProduct (oddAdjLayer n) (evenAdjLayer n)) (n / 2)) ∧
    (Odd n → π ∈ setProduct
      (setProdPow (setProduct (oddAdjLayer n) (evenAdjLayer n)) ((n - 1) / 2))
      (oddAdjLayer n)) :=
  ⟨fun h => lemma_permutationI_even h π, fun h => lemma_permutationI_odd h π⟩

/-! ### Appendix A Eq. (408): Palindromic decomposition of transpositions and `n = 3` sharpness -/

/-- Ascending list of adjacent swap indices `[i, i + 1, …, j - 1]` for `i ≤ j < n`. -/
def ascAdjList (n : ℕ) : (i j : ℕ) → j < n → List (Fin (n - 1))
  | i, j, hj =>
    if h : i < j then ⟨i, by omega⟩ :: ascAdjList n (i + 1) j hj
    else []
termination_by i j _ => j - i

/-- Palindromic adjacent-swap decomposition `[i, …, j - 1, j - 2, …, i]` of length
`2 (j - i) - 1` (`\label{eq: Uij decomposition}`, `main.tex:408-410`). -/
def palindromicSwapList (n : ℕ) (i j : ℕ) (hij : i < j) (hj : j < n) : List (Fin (n - 1)) :=
  ascAdjList n i j hj ++ (ascAdjList n i (j - 1) (by omega)).reverse

/-- Length of `ascAdjList n i j hj` is `j - i`. -/
theorem length_ascAdjList (n i j : ℕ) (hj : j < n) :
    (ascAdjList n i j hj).length = j - i := by
  unfold ascAdjList
  split_ifs with h
  · simp only [List.length_cons]
    have ih := length_ascAdjList n (i + 1) j hj
    omega
  · simp; omega
termination_by j - i

/-- The palindromic decomposition of `(i, j)` uses exactly `2(j - i) - 1` adjacent swaps
(`main.tex:410`). -/
theorem length_palindromicSwapList (n i j : ℕ) (hij : i < j) (hj : j < n) :
    (palindromicSwapList n i j hij hj).length = 2 * (j - i) - 1 := by
  unfold palindromicSwapList
  rw [List.length_append, List.length_reverse, length_ascAdjList, length_ascAdjList]
  omega

/-- **Appendix A Eq. (408)** (`\label{eq: Uij decomposition}`, `main.tex:408`):
any transposition `(i, j)` (`i < j`) equals the palindromic product
`s_i · s_{i+1} · ⋯ · s_{j-1} · s_{j-2} · ⋯ · s_i`. -/
theorem swap_eq_palindromic_adjSwaps (n i j : ℕ) (hij : i < j) (hj : j < n) :
    listAdjPerm (palindromicSwapList n i j hij hj) =
      Equiv.swap ⟨i, by omega⟩ ⟨j, hj⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  induction d generalizing i j with
  | zero =>
    have hji : j = i + 1 := by omega
    subst hji
    have h1 : ascAdjList n i (i + 1) hj = [⟨i, by omega⟩] := by
      unfold ascAdjList
      simp only [show i < i + 1 by omega, ↓reduceDIte]
      congr 1
      unfold ascAdjList
      simp only [show ¬ i + 1 < i + 1 by omega, ↓reduceDIte]
    have h2 : ascAdjList n i ((i + 1) - 1) (by omega) = [] := by
      unfold ascAdjList
      simp only [show ¬ i < i + 1 - 1 by omega, ↓reduceDIte]
    unfold palindromicSwapList
    rw [h1, h2]
    simp [listAdjPerm, adjSwap]
  | succ d ih =>
    have h1 : ascAdjList n i j hj = ⟨i, by omega⟩ :: ascAdjList n (i + 1) j hj := by
      conv_lhs => unfold ascAdjList
      simp only [show i < j by omega, ↓reduceDIte]
    have h2 : ascAdjList n i (j - 1) (by omega) =
        ⟨i, by omega⟩ :: ascAdjList n (i + 1) (j - 1) (by omega) := by
      conv_lhs => unfold ascAdjList
      simp only [show i < j - 1 by omega, ↓reduceDIte]
    have hpal : palindromicSwapList n i j hij hj =
        ⟨i, by omega⟩ :: (palindromicSwapList n (i + 1) j (by omega) hj ++ [⟨i, by omega⟩]) := by
      simp only [palindromicSwapList, h1, h2, List.reverse_cons, List.cons_append,
        List.append_assoc]
    rw [hpal, listAdjPerm_cons, listAdjPerm_append,
      ih (i + 1) j (by omega) hj (by omega)]
    simp only [listAdjPerm_cons, listAdjPerm_nil, mul_one]
    have hconj : adjSwap n ⟨i, by omega⟩ *
        (Equiv.swap (⟨i + 1, by omega⟩ : Fin n) ⟨j, hj⟩ * adjSwap n ⟨i, by omega⟩) =
        Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨j, hj⟩ := by
      rw [← mul_assoc]
      have ha1 : adjSwap n ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ := by
        apply Fin.ext; rw [adjSwap_apply]; simp
      have ha2 : adjSwap n ⟨i, by omega⟩ ⟨j, hj⟩ = ⟨j, hj⟩ := by
        apply Fin.ext; rw [adjSwap_apply]
        have h1' : j ≠ i := by omega
        have h2' : j ≠ i + 1 := by omega
        simp [h1', h2']
      rw [← adjSwap_inv n ⟨i, by omega⟩]
      ext x
      simp only [Equiv.Perm.mul_apply, adjSwap_inv]
      by_cases hxi : x = ⟨i, by omega⟩
      · subst hxi
        have ha0 : adjSwap n ⟨i, by omega⟩ ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
          apply Fin.ext; rw [adjSwap_apply]; simp
        rw [ha0, Equiv.swap_apply_left, ha2, Equiv.swap_apply_left]
      · by_cases hxj : x = ⟨j, hj⟩
        · subst hxj
          rw [ha2, Equiv.swap_apply_right, ha1, Equiv.swap_apply_right]
        · by_cases hxi1 : x = ⟨i + 1, by omega⟩
          · subst hxi1
            have hne1 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : (⟨i, by omega⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have ha0 : adjSwap n ⟨i, by omega⟩ ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
              apply Fin.ext; rw [adjSwap_apply]; simp
            rw [ha1, Equiv.swap_apply_of_ne_of_ne hne1 hne2, ha0,
              Equiv.swap_apply_of_ne_of_ne hxi hxj]
          · have hax : adjSwap n ⟨i, by omega⟩ x = x := by
              apply Fin.ext; rw [adjSwap_apply]
              have hv1 : x.1 ≠ i := fun h => hxi (Fin.ext h)
              have hv2 : x.1 ≠ i + 1 := fun h => hxi1 (Fin.ext h)
              simp [hv1, hv2]
            rw [hax, Equiv.swap_apply_of_ne_of_ne hxi1 hxj, hax,
              Equiv.swap_apply_of_ne_of_ne hxi hxj]
    exact hconj

/-- Sharpness witness for odd `n = 3`: `(E₁ · E₂)^1` has cardinality at most `4` and does NOT
contain the reversal permutation `(0, 2) ∈ S₃`, showing that the trailing `· E₁` factor in
Lemma 1 (`main.tex:261`) is essential (whereas the Appendix prose summary at `main.tex:417`
omits it). -/
theorem odd_three_needs_trailing_layer :
    revPerm 3 ∉ setProdPow (setProduct (oddAdjLayer 3) (evenAdjLayer 3)) 1 := by
  simp only [setProdPow_succ, setProdPow_zero, setProduct_singleton_one_left, mem_setProduct_iff,
    not_exists, not_and]
  intro a ha b hb heq
  rw [oddAdjLayer, mem_layerPermSet_iff] at ha
  rw [evenAdjLayer, mem_layerPermSet_iff] at hb
  have hodd3 : oddLayerGates 3 = [(0, 1)] := by decide
  have heven3 : evenLayerGates 3 = [(1, 2)] := by decide
  have hsingle : ∀ (L : List (Fin 3 × Fin 3)) (p : Fin 3 × Fin 3), L = [p] →
      ∀ f : Fin L.length → Bool, evalGateList L f = 1 ∨ evalGateList L f = Equiv.swap p.1 p.2 := by
    rintro _ p rfl f
    simp only [evalGateList_cons, evalGateList_nil, one_mul]
    cases f 0 <;> simp
  rcases ha with ⟨ba, rfl⟩
  rcases hb with ⟨bb, rfl⟩
  rcases hsingle _ _ hodd3 ba with h1 | h1 <;> rcases hsingle _ _ heven3 bb with h2 | h2 <;>
    rw [h1, h2] at heq <;>
    have h0 := congrArg (fun π : Equiv.Perm (Fin 3) => (π 0).1) heq <;>
    exact absurd h0 (by decide)

/-! ### Nearest-neighbor circuit size and depth lower bounds -/

/-- Any single adjacent swap changes `invCount` by at most `1`. -/
theorem invCount_mul_adjSwap_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    invCount (π * adjSwap n i) ≤ invCount π + 1 := by
  have hne : π ⟨i.1, by omega⟩ ≠ π ⟨i.1 + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact le_of_eq (invCount_mul_adjSwap π i hlt)
  · have hlt' : (π * adjSwap n i) ⟨i.1, by omega⟩ < (π * adjSwap n i) ⟨i.1 + 1, by omega⟩ := by
      simp only [Equiv.Perm.mul_apply]
      have hi0 : adjSwap n i ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
        apply Fin.ext; rw [adjSwap_apply]; simp
      have hi1 : adjSwap n i ⟨i.1 + 1, by omega⟩ = ⟨i.1, by omega⟩ := by
        apply Fin.ext; rw [adjSwap_apply]; simp
      rw [hi0, hi1]
      exact hgt
    have hback := invCount_mul_adjSwap (π * adjSwap n i) i hlt'
    rw [mul_assoc, adjSwap_mul_self, mul_one] at hback
    omega

/-- Left-multiplying by an adjacent swap increases `invCount` by at most `1`. -/
theorem invCount_adjSwap_mul_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    invCount (adjSwap n i * π) ≤ invCount π + 1 := by
  have hinv : ∀ σ : Equiv.Perm (Fin n), invCount σ⁻¹ = invCount σ := by
    intro σ
    unfold invCount
    refine Finset.card_bij (fun p _ => (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2, by simpa using hp.1⟩
    · intro p _ q _ hpq
      have h1 := σ⁻¹.injective (congrArg Prod.fst hpq)
      have h2 := σ⁻¹.injective (congrArg Prod.snd hpq)
      exact Prod.ext h2 h1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(σ q.2, σ q.1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq.2, by simpa using hq.1⟩
  have h := invCount_mul_adjSwap_le π⁻¹ i
  rw [hinv π] at h
  rw [← hinv (adjSwap n i * π), mul_inv_rev, adjSwap_inv]
  exact h

/-- `invCount (revPerm n) = n * (n - 1) / 2`. -/
theorem invCount_revPerm (n : ℕ) : invCount (revPerm n) = n * (n - 1) / 2 := by
  unfold invCount
  have hfilt : (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ revPerm n p.2 < revPerm n p.1) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, revPerm_apply]
    exact and_iff_left_of_imp (fun h => by have := b.2; omega)
  rw [hfilt]
  have hbi : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card * 2 = n * (n - 1) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hsym : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p _ q _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; exact ⟨(q.2, q.1), by simpa using hq, rfl⟩
    have hunion : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
        Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_iff_lt_or_gt]
    have hne_card : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card + n = n * n := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 ≠ p.2)
      have heq_card : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 ≠ p.2).card = n := by
        have : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 ≠ p.2) =
            Finset.univ.image (fun i : Fin n => (i, i)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_univ, Fintype.card_fin]
      rw [heq_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
      exact hpart
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hsym] at hsum
    have hmul : n * n = n * (n - 1) + n := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    omega
  omega

/-- Every gate list admissible on `pathGraph n` can only reach permutations with inversion count
at most `gates.length`. -/
theorem invCount_evalGateList_le {n : ℕ} (gates : List (Fin n × Fin n))
    (hadm : ∀ e ∈ gates, (pathGraph n).Adj e.1 e.2) (b : Fin gates.length → Bool) :
    invCount (evalGateList gates b) ≤ gates.length := by
  induction gates with
  | nil =>
    simp only [evalGateList_nil, List.length_nil]
    have h0 : invCount (1 : Equiv.Perm (Fin n)) = 0 := by
      unfold invCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      exact lt_asymm h.1 h.2
    omega
  | cons e rest ih =>
    simp only [evalGateList_cons, List.length_cons]
    have hrest := ih (fun x hx => hadm x (List.mem_cons_of_mem e hx)) (fun i => b i.succ)
    cases hb : b 0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      omega
    · simp only [↓reduceIte]
      have he : (pathGraph n).Adj e.1 e.2 := hadm e List.mem_cons_self
      rcases he with h1 | h2
      · have hsw : Equiv.swap e.1 e.2 = adjSwap n ⟨e.1.1, by have := e.2.2; omega⟩ := by
          unfold adjSwap
          congr 1; exact Fin.ext h1.symm
        rw [hsw]
        exact (invCount_mul_adjSwap_le _ _).trans (by omega)
      · have hsw : Equiv.swap e.1 e.2 = adjSwap n ⟨e.2.1, by have := e.1.2; omega⟩ := by
          rw [Equiv.swap_comm]
          unfold adjSwap
          congr 1; exact Fin.ext h2.symm
        rw [hsw]
        exact (invCount_mul_adjSwap_le _ _).trans (by omega)

/-- **Nearest-neighbor size lower bound**: any PCS circuit on `pathGraph n` whose reachable set
contains `revPerm n` (in particular, any universal or uniform linear generator) has size at least
`n * (n - 1) / 2`. -/
theorem linear_size_ge_choose_two {n : ℕ} (C : PCSCircuit n)
    (hadm : C.AdmissibleOn (pathGraph n)) (hrev : revPerm n ∈ C.reachablePerms) :
    n * (n - 1) / 2 ≤ C.size := by
  rw [C.reachablePerms_eq_layerPermSet_allGates, mem_layerPermSet_iff] at hrev
  rcases hrev with ⟨b, hb⟩
  rw [C.admissibleOn_iff] at hadm
  have hadm_all : ∀ e ∈ C.allGates, (pathGraph n).Adj e.1 e.2 := by
    intro e he
    rw [C.mem_allGates_iff] at he
    rcases he with ⟨L, hL, heL⟩
    exact hadm L hL e heL
  have hle := invCount_evalGateList_le C.allGates hadm_all b
  rw [hb, invCount_revPerm, C.length_allGates] at hle
  exact hle

/-- A disjoint matching layer on `Fin n` (with non-self edges) contains at most `n / 2` gates. -/
theorem length_le_half_of_isDisjointLayer {n : ℕ} (L : List (Fin n × Fin n))
    (hdisj : IsDisjointLayer L) (hne : ∀ e ∈ L, e.1 ≠ e.2) :
    2 * L.length ≤ n := by
  rw [isDisjointLayer_iff] at hdisj
  have hnodup : (L.flatMap fun e => [e.1, e.2]).Nodup := by
    induction L with
    | nil => simp
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hpair := List.pairwise_cons.mp hdisj
      have hrest_nodup := ih hpair.2 (fun x hx => hne x (List.mem_cons_of_mem e hx))
      have he_ne : e.1 ≠ e.2 := hne e List.mem_cons_self
      refine ⟨?_, ?_, hrest_nodup⟩
      · simp only [List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
        exact ⟨he_ne, fun x hx => ⟨(hpair.1 x hx).1, (hpair.1 x hx).2.1, List.not_mem_nil⟩⟩
      · simp only [List.mem_flatMap, not_exists, not_and, List.mem_cons, not_or]
        exact fun x hx => ⟨(hpair.1 x hx).2.2.1, (hpair.1 x hx).2.2.2, List.not_mem_nil⟩
  have hlen : (L.flatMap fun e => [e.1, e.2]).length = 2 * L.length := by
    induction L with
    | nil => simp
    | cons e rest ih => simp; omega
  have hle : (L.flatMap fun e => [e.1, e.2]).length ≤ Fintype.card (Fin n) := by
    simpa [List.toFinset_card_of_nodup hnodup] using
      Finset.card_le_univ (L.flatMap fun e => [e.1, e.2]).toFinset
  rw [hlen, Fintype.card_fin] at hle
  exact hle

/-- **Nearest-neighbor depth lower bound**: any disjoint-layer PCS circuit on `pathGraph n`
(`n ≥ 2`) whose reachable set contains `revPerm n` has depth at least `n - 1`. -/
theorem linear_depth_ge_sub_one {n : ℕ} (hn : 2 ≤ n) (C : PCSCircuit n)
    (hadm : C.AdmissibleOn (pathGraph n)) (hdisj : C.HasDisjointLayers)
    (hrev : revPerm n ∈ C.reachablePerms) :
    n - 1 ≤ C.depth := by
  have hsize := linear_size_ge_choose_two C hadm hrev
  rw [C.admissibleOn_iff] at hadm
  rw [C.hasDisjointLayers_iff] at hdisj
  have hbound : C.size ≤ C.depth * (n / 2) := by
    rw [C.size_eq, C.depth_eq]
    have hlayers : ∀ L ∈ C.layers, L.length ≤ n / 2 := by
      intro L hL
      have h2 := length_le_half_of_isDisjointLayer L (hdisj L hL)
        (fun e he => (pathGraph n).ne_of_adj (hadm L hL e he))
      omega
    generalize hls : C.layers = ls at hlayers ⊢
    clear hls hadm hdisj hrev hsize
    induction ls with
    | nil => simp
    | cons L rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hL := hlayers L List.mem_cons_self
      have hrest := ih (fun x hx => hlayers x (List.mem_cons_of_mem L hx))
      omega
  have h2 : n * (n - 1) ≤ 2 * (C.depth * (n / 2)) + 1 := by omega
  have hdiv : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h3 : n * (n - 1) ≤ C.depth * n + 1 := by
    have : 2 * (C.depth * (n / 2)) = C.depth * (2 * (n / 2)) := by ring
    nlinarith
  by_contra hlt
  push Not at hlt
  have hle : C.depth ≤ n - 2 := by omega
  have h4 : C.depth * n ≤ (n - 2) * n := Nat.mul_le_mul_right n hle
  have h5 : (n - 2) * n + 1 < n * (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        nlinarith
  omega

end Papers.arxiv_2606_10230
