module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Borrill, "Circumventing the FLP
   Impossibility Result with Open Atomic Ethernet", arXiv:2602.20444,
   https://arxiv.org/abs/2602.20444. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Octavalent Mesh, Kirchhoff's Matrix-Tree Theorem, and Local Fault Healing (`arXiv:2602.20444`, §6)

This module formalizes the fabric-level claims in Section 6 (`main.tex:428–437`) of Paul Borrill's
*"Circumventing the FLP Impossibility Result with Open Atomic Ethernet"* (`arXiv:2602.20444`):

* **Octavalent Mesh & Torus (`octavalentMesh`, `octavalentTorus`):**
  * On the planar `n × n` octavalent mesh (`Fin n × Fin n` with 8-neighbor Chebyshev adjacency),
    every interior cell has exact degree `8` (`octavalentMesh_interior_degree_eq_eight`).
  * On the toroidal `n × n` octavalent mesh (`ZMod n × ZMod n`) with `3 ≤ n`, **every** cell has
    exact degree `8` (`octavalentTorus_degree_eq_eight`).
* **Kirchhoff's Matrix-Tree Theorem (`octavalentMesh_kirchhoff_matrix_tree`, `main.tex:430`):**
  reusing `Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence` and
  `Digraph.natCard_isInArborescence_eq_of_balanced` from `CslibFrontier`, the reduced Laplacian
  determinant counts the spanning in-arborescences rooted at any node `r`, identically for all `r`.
* **Super-Exponential Spanning Tree Growth (`octavalentMesh_spanningTree_card_ge`,
  `octavalentMesh_spanningTrees_superexponential`, `main.tex:430`):**
  for every `n ≥ 1` and every root `r`, the `n × n` octavalent mesh has at least
  `3 ^ ((n - 1) ^ 2)` distinct spanning in-arborescences rooted at `r`, which grows
  super-exponentially in `n` (`∀ B C, ∃ N, ∀ n ≥ N, C * B ^ n < Nat.card ...`).
* **Local Atomic Single-Link Fault Healing (`octavalentMesh_local_atomic_healing`,
  `main.tex:428, 432`):**
  for every `n ≥ 2` and every root `r : Fin n × Fin n`, there exist a primary spanning tree
  `primaryParent n r` and a pre-allocated local alternate link `altParent n hn r` such that for
  **every** non-root cell `v ≠ r`, updating **only** `v`'s single local parent pointer to
  `altParent n hn r v` (leaving every other cell untouched — zero global control-plane
  reconvergence) yields a valid spanning in-arborescence inside `octavalentMesh n` bypassing the
  failed link `(v, primaryParent n r v)`.

All proofs use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_20444

open Digraph

/-! ### Octavalent Mesh and Octavalent Torus Graphs (`main.tex:428`) -/

/-- The planar `n × n` **octavalent mesh** (King's graph on `Fin n × Fin n`): two distinct cells
`(i₁, j₁)` and `(i₂, j₂)` are linked iff they differ by at most `1` in each coordinate, giving
each interior cell `8` neighbors (`main.tex:428`). -/
@[expose]
def octavalentMesh (n : ℕ) : Digraph (Fin n × Fin n) where
  Adj u v :=
    u ≠ v ∧
    u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1 ∧
    u.2.val ≤ v.2.val + 1 ∧ v.2.val ≤ u.2.val + 1

/-- Decidability of adjacency in `octavalentMesh n`. -/
instance instDecidableRelOctavalentMesh (n : ℕ) : DecidableRel (octavalentMesh n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Adjacency in `octavalentMesh n` is symmetric. -/
theorem octavalentMesh_symm (n : ℕ) (u v : Fin n × Fin n) :
    (octavalentMesh n).Adj u v ↔ (octavalentMesh n).Adj v u := by
  simp only [octavalentMesh]
  exact ⟨fun ⟨hne, h1, h2, h3, h4⟩ ↦ ⟨hne.symm, h2, h1, h4, h3⟩,
    fun ⟨hne, h1, h2, h3, h4⟩ ↦ ⟨hne.symm, h2, h1, h4, h3⟩⟩

/-- `octavalentMesh n` is balanced (out-degree equals in-degree at every cell). -/
theorem octavalentMesh_balanced (n : ℕ) (v : Fin n × Fin n) :
    (Finset.univ.filter fun w ↦ (octavalentMesh n).Adj v w).card =
      (Finset.univ.filter fun u ↦ (octavalentMesh n).Adj u v).card := by
  congr 1
  ext u
  simp [octavalentMesh_symm]

/-- Every interior cell `(i, j)` (`0 < i < n - 1` and `0 < j < n - 1`) of `octavalentMesh n` has
exactly `8` neighbors (`main.tex:428`). -/
theorem octavalentMesh_interior_degree_eq_eight {n : ℕ} (v : Fin n × Fin n)
    (hi0 : 0 < v.1.val) (hi1 : v.1.val + 1 < n)
    (hj0 : 0 < v.2.val) (hj1 : v.2.val + 1 < n) :
    (Finset.univ.filter fun w ↦ (octavalentMesh n).Adj v w).card = 8 := by
  let offSet : Finset (Fin 3 × Fin 3) := Finset.univ.erase (1, 1)
  have hoffCard : offSet.card = 8 := by
    have hmem : ((1 : Fin 3), (1 : Fin 3)) ∈ (Finset.univ : Finset (Fin 3 × Fin 3)) :=
      Finset.mem_univ _
    simp [offSet, Finset.card_erase_of_mem hmem]
  let f : (Fin 3 × Fin 3) → Fin n × Fin n := fun d ↦
    (⟨v.1.val + d.1.val - 1, by omega⟩, ⟨v.2.val + d.2.val - 1, by omega⟩)
  have himg : offSet.image f = Finset.univ.filter fun w ↦ (octavalentMesh n).Adj v w := by
    ext w
    rw [Finset.mem_image, Finset.mem_filter]
    simp only [offSet, Finset.mem_erase, Finset.mem_univ, true_and, and_true, octavalentMesh]
    constructor
    · rintro ⟨d, hne, rfl⟩
      refine ⟨?_, by simp [f]; omega, by simp [f]; omega, by simp [f]; omega, by simp [f]; omega⟩
      intro heq
      apply hne
      have h1 : v.1.val = v.1.val + d.1.val - 1 := congrArg (fun p ↦ p.1.val) heq
      have h2 : v.2.val = v.2.val + d.2.val - 1 := congrArg (fun p ↦ p.2.val) heq
      exact Prod.ext (Fin.ext (by change d.1.val = 1; omega))
        (Fin.ext (by change d.2.val = 1; omega))
    · rintro ⟨hne, h1, h2, h3, h4⟩
      have hd1 : w.1.val + 1 - v.1.val < 3 := by omega
      have hd2 : w.2.val + 1 - v.2.val < 3 := by omega
      refine ⟨(⟨w.1.val + 1 - v.1.val, hd1⟩, ⟨w.2.val + 1 - v.2.val, hd2⟩), ?_, ?_⟩
      · intro heq
        apply hne
        have ha : w.1.val + 1 - v.1.val = 1 := congrArg (fun p ↦ p.1.val) heq
        have hb : w.2.val + 1 - v.2.val = 1 := congrArg (fun p ↦ p.2.val) heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · exact Prod.ext (Fin.ext (by simp [f]; omega)) (Fin.ext (by simp [f]; omega))
  rw [← himg, Finset.card_image_of_injOn, hoffCard]
  intro d₁ _ d₂ _ heq
  have h1 : v.1.val + d₁.1.val - 1 = v.1.val + d₂.1.val - 1 := congrArg (fun p ↦ p.1.val) heq
  have h2 : v.2.val + d₁.2.val - 1 = v.2.val + d₂.2.val - 1 := congrArg (fun p ↦ p.2.val) heq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The toroidal `n × n` **octavalent mesh** (`ZMod n × ZMod n` with wrap-around 8-neighbor
connectivity), in which every cell has degree `8` when `3 ≤ n`. -/
@[expose]
def octavalentTorus (n : ℕ) : Digraph (ZMod n × ZMod n) where
  Adj u v :=
    u ≠ v ∧
    (v.1 - u.1 = -1 ∨ v.1 - u.1 = 0 ∨ v.1 - u.1 = 1) ∧
    (v.2 - u.2 = -1 ∨ v.2 - u.2 = 0 ∨ v.2 - u.2 = 1)

/-- Decidability of adjacency in `octavalentTorus n`. -/
instance instDecidableRelOctavalentTorus (n : ℕ) : DecidableRel (octavalentTorus n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- On the toroidal `n × n` octavalent mesh (`3 ≤ n`), **every** cell has exact degree `8`
(`main.tex:428`). -/
theorem octavalentTorus_degree_eq_eight {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (u : ZMod n × ZMod n) :
    (Finset.univ.filter fun v ↦ (octavalentTorus n).Adj u v).card = 8 := by
  have h01 : (0 : ZMod n) ≠ 1 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < n)] at hval
    omega
  have h0m1 : (0 : ZMod n) ≠ -1 := by
    intro h
    exact h01 (by simpa using congrArg Neg.neg h)
  have hm11 : (-1 : ZMod n) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      have := congrArg (fun x : ZMod n ↦ x + 1) h
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using this.symm
    have hval := congrArg ZMod.val h2
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < n)] at hval
    omega
  let stepSet : Finset (ZMod n) := {-1, 0, 1}
  have hstepCard : stepSet.card = 3 := by
    have h1 : (-1 : ZMod n) ∉ ({0, 1} : Finset (ZMod n)) := by
      simp [h0m1.symm, hm11]
    have h2 : (0 : ZMod n) ∉ ({1} : Finset (ZMod n)) := by
      simp [h01]
    simp [stepSet, h1, h2]
  let diffSet : Finset (ZMod n × ZMod n) := (stepSet ×ˢ stepSet).erase (0, 0)
  have hdiffCard : diffSet.card = 8 := by
    have hmem : ((0 : ZMod n), (0 : ZMod n)) ∈ stepSet ×ˢ stepSet := by
      simp [stepSet]
    rw [Finset.card_erase_of_mem hmem, Finset.card_product, hstepCard]
  let f : (ZMod n × ZMod n) → ZMod n × ZMod n := fun d ↦ (u.1 + d.1, u.2 + d.2)
  have himg : diffSet.image f = Finset.univ.filter fun v ↦ (octavalentTorus n).Adj u v := by
    ext v
    rw [Finset.mem_image, Finset.mem_filter]
    simp only [diffSet, stepSet, Finset.mem_erase, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, true_and, octavalentTorus]
    constructor
    · rintro ⟨d, ⟨hne, h1, h2⟩, rfl⟩
      refine ⟨?_, by simpa [f] using h1, by simpa [f] using h2⟩
      intro heq
      apply hne
      have ha : d.1 = 0 := by
        have := congrArg (fun p : ZMod n × ZMod n ↦ p.1 - u.1) heq
        simpa [f] using this.symm
      have hb : d.2 = 0 := by
        have := congrArg (fun p : ZMod n × ZMod n ↦ p.2 - u.2) heq
        simpa [f] using this.symm
      exact Prod.ext ha hb
    · rintro ⟨hne, h1, h2⟩
      refine ⟨(v.1 - u.1, v.2 - u.2), ⟨?_, h1, h2⟩, by simp [f]⟩
      intro heq
      apply hne
      have ha : u.1 = v.1 := (sub_eq_zero.mp (congrArg Prod.fst heq)).symm
      have hb : u.2 = v.2 := (sub_eq_zero.mp (congrArg Prod.snd heq)).symm
      exact Prod.ext ha hb
  rw [← himg, Finset.card_image_of_injOn, hdiffCard]
  intro d₁ _ d₂ _ heq
  have ha : d₁.1 = d₂.1 := add_left_cancel (congrArg Prod.fst heq)
  have hb : d₁.2 = d₂.2 := add_left_cancel (congrArg Prod.snd heq)
  exact Prod.ext ha hb

/-! ### Kirchhoff's Matrix-Tree Theorem and Super-Exponential Spanning Trees (`main.tex:430`) -/

/-- **Kirchhoff's Matrix-Tree Theorem for the `n × n` Octavalent Mesh** (`main.tex:430`):
for any `n : ℕ`, commutative ring `R`, and root cell `r`, the determinant of the reduced
Laplacian of `octavalentMesh n` equals the exact number of spanning in-arborescences rooted at `r`.
Directly invokes `Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence`. -/
theorem octavalentMesh_kirchhoff_matrix_tree (R : Type*) [CommRing R] (n : ℕ)
    (r : Fin n × Fin n) :
    (((octavalentMesh n).adjMatrix R).laplacian.submatrix
      (Subtype.val : {v : Fin n × Fin n // v ≠ r} → Fin n × Fin n) Subtype.val).det =
      Nat.card {T : Digraph (Fin n × Fin n) // T ≤ octavalentMesh n ∧ T.IsInArborescence r} :=
  Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence R (octavalentMesh n) r

/-- **Root-independence of spanning tree count:** because `octavalentMesh n` is balanced, every
node `r` is the root of the exact same number of spanning trees (`main.tex:428, 430`). -/
theorem octavalentMesh_spanningTree_card_root_independent (n : ℕ) (u v : Fin n × Fin n) :
    Nat.card {T : Digraph (Fin n × Fin n) // T ≤ octavalentMesh n ∧ T.IsInArborescence u} =
      Nat.card {T : Digraph (Fin n × Fin n) // T ≤ octavalentMesh n ∧ T.IsInArborescence v} :=
  Digraph.natCard_isInArborescence_eq_of_balanced (octavalentMesh n) (octavalentMesh_balanced n) u v

private def choiceParent (n : ℕ) (choice : Fin (n - 1) × Fin (n - 1) → Fin 3)
    (v : Fin n × Fin n) : Fin n × Fin n :=
  if hi : 0 < v.1.val then
    if hj : 0 < v.2.val then
      match choice (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩) with
      | ⟨0, _⟩ => (⟨v.1.val - 1, by omega⟩, v.2)
      | ⟨1, _⟩ => (v.1, ⟨v.2.val - 1, by omega⟩)
      | ⟨2, _⟩ => (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)
    else
      (⟨v.1.val - 1, by omega⟩, v.2)
  else if hj : 0 < v.2.val then
    (v.1, ⟨v.2.val - 1, by omega⟩)
  else
    v

private theorem choiceParent_adj_and_measure {n : ℕ} (hn : 1 ≤ n)
    (choice : Fin (n - 1) × Fin (n - 1) → Fin 3) (v : Fin n × Fin n)
    (hv : v ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)) :
    (octavalentMesh n).Adj v (choiceParent n choice v) ∧
      (choiceParent n choice v).1.val + (choiceParent n choice v).2.val < v.1.val + v.2.val := by
  have hpos : 0 < v.1.val ∨ 0 < v.2.val := by
    by_contra! hzero
    apply hv
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  unfold choiceParent
  by_cases hi : 0 < v.1.val
  · by_cases hj : 0 < v.2.val
    · simp only [hi, hj, ↓reduceDIte]
      rcases hch : choice (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩) with ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        refine ⟨⟨fun heq ↦ ?_, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
        have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        dsimp only at h1
        omega
      | 1, _ =>
        refine ⟨⟨fun heq ↦ ?_, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
        have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
        dsimp only at h2
        omega
      | 2, _ =>
        refine ⟨⟨fun heq ↦ ?_, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
        have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        dsimp only at h1
        omega
    · simp only [hi, hj, ↓reduceDIte, octavalentMesh]
      refine ⟨⟨fun heq ↦ ?_, by omega, by omega, by omega, by omega⟩, by omega⟩
      have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
      dsimp only at h1
      omega
  · have hj : 0 < v.2.val := hpos.resolve_left hi
    simp only [hi, hj, ↓reduceDIte, octavalentMesh]
    refine ⟨⟨fun heq ↦ ?_, by omega, by omega, by omega, by omega⟩, by omega⟩
    have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
    dsimp only at h2
    omega

private theorem choiceParent_reaches_origin {n : ℕ} (hn : 1 ≤ n)
    (choice : Fin (n - 1) × Fin (n - 1) → Fin 3) (v : Fin n × Fin n) :
    ∃ k, (choiceParent n choice)^[k] v = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  let r₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  suffices h : ∀ m (u : Fin n × Fin n), u.1.val + u.2.val ≤ m →
      ∃ k, (choiceParent n choice)^[k] u = r₀ from h (v.1.val + v.2.val) v le_rfl
  intro m
  induction m with
  | zero =>
    intro u hu
    refine ⟨0, ?_⟩
    rw [Function.iterate_zero_apply]
    exact Prod.ext (Fin.ext (by dsimp only [r₀]; omega)) (Fin.ext (by dsimp only [r₀]; omega))
  | succ m ih =>
    intro u hu
    by_cases hur : u = r₀
    · exact ⟨0, hur⟩
    · have hlt := (choiceParent_adj_and_measure hn choice u hur).2
      obtain ⟨k, hk⟩ := ih (choiceParent n choice u) (by omega)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- **Explicit Exponential-in-Area Lower Bound (`main.tex:430`):** for every `n ≥ 1` and every
root cell `r : Fin n × Fin n`, the `n × n` octavalent mesh contains at least `3 ^ ((n - 1) ^ 2)`
distinct spanning in-arborescences rooted at `r`. -/
theorem octavalentMesh_spanningTree_card_ge {n : ℕ} (hn : 1 ≤ n) (r : Fin n × Fin n) :
    3 ^ ((n - 1) ^ 2) ≤
      Nat.card {T : Digraph (Fin n × Fin n) // T ≤ octavalentMesh n ∧ T.IsInArborescence r} := by
  let r₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  rw [octavalentMesh_spanningTree_card_root_independent n r r₀]
  let f : (Fin (n - 1) × Fin (n - 1) → Fin 3) →
      {T : Digraph (Fin n × Fin n) // T ≤ octavalentMesh n ∧ T.IsInArborescence r₀} :=
    fun choice ↦
      ⟨parentDigraph r₀ (choiceParent n choice),
        fun u v huv ↦ by
          obtain ⟨hu, rfl⟩ := huv
          exact (choiceParent_adj_and_measure hn choice u hu).1,
        isInArborescence_parentDigraph_iff.mpr (choiceParent_reaches_origin hn choice)⟩
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hdig : parentDigraph r₀ (choiceParent n c₁) = parentDigraph r₀ (choiceParent n c₂) :=
      congrArg Subtype.val heq
    funext p
    have hp1 : p.1.val + 1 < n := by omega
    have hp2 : p.2.val + 1 < n := by omega
    let v : Fin n × Fin n := (⟨p.1.val + 1, hp1⟩, ⟨p.2.val + 1, hp2⟩)
    have hvr : v ≠ r₀ := by
      intro h
      have h1 := congrArg (fun q : Fin n × Fin n ↦ q.1.val) h
      dsimp only [v, r₀] at h1
      omega
    have hadj : (parentDigraph r₀ (choiceParent n c₂)).Adj v (choiceParent n c₁ v) := by
      rw [← hdig]
      exact ⟨hvr, rfl⟩
    have hpeq : choiceParent n c₁ v = choiceParent n c₂ v := hadj.2.symm
    have hp_eq : (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩) = p :=
      Prod.ext (Fin.ext (by simp [v])) (Fin.ext (by simp [v]))
    have hi : 0 < v.1.val := by simp [v]
    have hj : 0 < v.2.val := by simp [v]
    simp only [choiceParent, hi, hj, ↓reduceDIte, hp_eq] at hpeq
    rcases h1 : c₁ p with ⟨a, ha⟩
    rcases h2 : c₂ p with ⟨b, hb⟩
    rw [h1, h2] at hpeq
    match a, ha, b, hb with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 2, _, 2, _ => rfl
    | 0, _, 1, _ =>
      have := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hpeq
      dsimp only [v] at this; omega
    | 0, _, 2, _ =>
      have := congrArg (fun q : Fin n × Fin n ↦ q.2.val) hpeq
      dsimp only [v] at this; omega
    | 1, _, 0, _ =>
      have := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hpeq
      dsimp only [v] at this; omega
    | 1, _, 2, _ =>
      have := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hpeq
      dsimp only [v] at this; omega
    | 2, _, 0, _ =>
      have := congrArg (fun q : Fin n × Fin n ↦ q.2.val) hpeq
      dsimp only [v] at this; omega
    | 2, _, 1, _ =>
      have := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hpeq
      dsimp only [v] at this; omega
  have hle := Nat.card_le_card_of_injective f hinj
  have hdom : Nat.card (Fin (n - 1) × Fin (n - 1) → Fin 3) = 3 ^ ((n - 1) ^ 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, sq]
  exact hdom ▸ hle

private theorem lt_three_pow (m : ℕ) : m < 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

/-- **Super-Exponential Growth of Spanning Trees (`main.tex:430`):** for every base `B : ℕ` and
constant `C : ℕ`, there exists `N` such that for all `n ≥ N` and every root `r`, the number of
spanning trees of the `n × n` octavalent mesh strictly exceeds `C * B ^ n`. -/
theorem octavalentMesh_spanningTrees_superexponential (B C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin n × Fin n,
      C * B ^ n <
        Nat.card {T : Digraph (Fin n × Fin n) // T ≤ octavalentMesh n ∧ T.IsInArborescence r} := by
  refine ⟨C + B + 4, fun n hn r ↦ ?_⟩
  have hC : C < 3 ^ C := lt_three_pow C
  have hB : B ≤ 3 ^ B := le_of_lt (lt_three_pow B)
  have hBn : B ^ n ≤ (3 ^ B) ^ n := Nat.pow_le_pow_left hB n
  have hpow_pos : 0 < (3 ^ B) ^ n := Nat.pow_pos (Nat.pow_pos (by decide))
  have hmul : C * B ^ n < 3 ^ (C + B * n) := by
    calc
      C * B ^ n ≤ C * (3 ^ B) ^ n := Nat.mul_le_mul_left C hBn
      _ < 3 ^ C * (3 ^ B) ^ n := Nat.mul_lt_mul_of_pos_right hC hpow_pos
      _ = 3 ^ C * 3 ^ (B * n) := by rw [← pow_mul]
      _ = 3 ^ (C + B * n) := (pow_add 3 C (B * n)).symm
  have hexp : C + B * n ≤ (n - 1) ^ 2 := by
    have h1 : C + B + 3 ≤ n - 1 := by omega
    have h2 : n ≤ (n - 1) + 1 := by omega
    have h3 : (C + B + 3) * (n - 1) ≤ (n - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) h1
    rw [sq]
    have h4 : B * n ≤ B * (n - 1) + B := by
      calc
        B * n ≤ B * ((n - 1) + 1) := Nat.mul_le_mul_left B h2
        _ = B * (n - 1) + B := by rw [mul_add, mul_one]
    have h5 : C + B + 3 ≤ 3 * (n - 1) + C * (n - 1) := by
      have hn3 : 3 ≤ n - 1 := by omega
      have hC1 : C ≤ C * (n - 1) := Nat.le_mul_of_pos_right C (by omega)
      have hB1 : B ≤ 3 * (n - 1) := by omega
      omega
    have h6 : C + B * n ≤ (C + B + 3) * (n - 1) := by
      rw [add_mul, add_mul]
      omega
    exact le_trans h6 h3
  exact lt_of_lt_of_le hmul
    (le_trans (Nat.pow_le_pow_right (by decide) hexp)
      (octavalentMesh_spanningTree_card_ge (by omega) r))

/-! ### Local Atomic Single-Link Fault Healing (`main.tex:428, 432`) -/

/-- Move coordinate `x` by one step toward target coordinate `rx`. -/
@[expose]
def stepToward (x rx : ℕ) : ℕ :=
  if x < rx then x + 1 else if rx < x then x - 1 else x

/-- Move coordinate `x < n` (`2 ≤ n`) by one step sideways within `{0, …, n - 1}`. -/
@[expose]
def stepAside (n x : ℕ) : ℕ :=
  if x + 1 < n then x + 1 else x - 1

/-- `stepToward` preserves strict upper bounds `< n`. -/
theorem stepToward_lt {n x rx : ℕ} (hx : x < n) (hrx : rx < n) :
    stepToward x rx < n := by
  unfold stepToward
  split_ifs <;> omega

/-- `stepAside` preserves strict upper bounds `< n` whenever `2 ≤ n`. -/
theorem stepAside_lt {n x : ℕ} (hn : 2 ≤ n) (hx : x < n) :
    stepAside n x < n := by
  unfold stepAside
  split_ifs <;> omega

private theorem stepAside_ne {n x : ℕ} (hn : 2 ≤ n) (hx : x < n) :
    stepAside n x ≠ x := by
  unfold stepAside
  split_ifs <;> omega

private theorem stepToward_stepAside {n rx : ℕ} (hn : 2 ≤ n) (hrx : rx < n) :
    stepToward (stepAside n rx) rx = rx := by
  unfold stepToward stepAside
  split_ifs <;> omega

private theorem stepToward_dist_le (x rx : ℕ) :
    x ≤ stepToward x rx + 1 ∧ stepToward x rx ≤ x + 1 := by
  unfold stepToward
  split_ifs <;> omega

private theorem stepAside_dist_le {n x : ℕ} (hn : 2 ≤ n) (hx : x < n) :
    x ≤ stepAside n x + 1 ∧ stepAside n x ≤ x + 1 := by
  unfold stepAside
  split_ifs <;> omega

private theorem stepToward_ne {x rx : ℕ} (h : x ≠ rx) : stepToward x rx ≠ x := by
  unfold stepToward
  split_ifs <;> omega

private theorem stepToward_diff_lt {x rx : ℕ} (h : x ≠ rx) :
    (stepToward x rx - rx) + (rx - stepToward x rx) < (x - rx) + (rx - x) := by
  unfold stepToward
  split_ifs <;> omega

private theorem stepToward_diff_le (x rx : ℕ) :
    (stepToward x rx - rx) + (rx - stepToward x rx) ≤ (x - rx) + (rx - x) := by
  unfold stepToward
  split_ifs <;> omega

/-- Primary per-node spanning-tree parent function toward root `r` in `octavalentMesh n`
(`main.tex:428`): moves each coordinate by at most `1` toward `r`. -/
@[expose]
def primaryParent (n : ℕ) (r v : Fin n × Fin n) : Fin n × Fin n :=
  (⟨stepToward v.1.val r.1.val, stepToward_lt v.1.isLt r.1.isLt⟩,
    ⟨stepToward v.2.val r.2.val, stepToward_lt v.2.isLt r.2.isLt⟩)

/-- Pre-allocated local alternate parent function toward root `r` in `octavalentMesh n`
(`2 ≤ n`, `main.tex:432`): uses an adjacent link distinct from `primaryParent n r v` so that a
single child cell `v` can heal atomically without touching any other node's parent pointer. -/
@[expose]
def altParent (n : ℕ) (hn : 2 ≤ n) (r v : Fin n × Fin n) : Fin n × Fin n :=
  if v.1 ≠ r.1 ∧ v.2 ≠ r.2 then
    (⟨stepToward v.1.val r.1.val, stepToward_lt v.1.isLt r.1.isLt⟩, v.2)
  else if v.1 ≠ r.1 then
    (⟨stepToward v.1.val r.1.val, stepToward_lt v.1.isLt r.1.isLt⟩,
      ⟨stepAside n v.2.val, stepAside_lt hn v.2.isLt⟩)
  else if v.2 ≠ r.2 then
    (⟨stepAside n v.1.val, stepAside_lt hn v.1.isLt⟩,
      ⟨stepToward v.2.val r.2.val, stepToward_lt v.2.isLt r.2.isLt⟩)
  else
    r

private def l1Dist {n : ℕ} (r u : Fin n × Fin n) : ℕ :=
  (u.1.val - r.1.val) + (r.1.val - u.1.val) + (u.2.val - r.2.val) + (r.2.val - u.2.val)

private theorem primaryParent_adj_and_dist {n : ℕ} (r u : Fin n × Fin n) (hu : u ≠ r) :
    (octavalentMesh n).Adj u (primaryParent n r u) ∧
      l1Dist r (primaryParent n r u) < l1Dist r u := by
  have hne : u.1.val ≠ r.1.val ∨ u.2.val ≠ r.2.val := by
    by_contra! heq
    exact hu (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
  have hd1 := stepToward_dist_le u.1.val r.1.val
  have hd2 := stepToward_dist_le u.2.val r.2.val
  refine ⟨⟨fun h ↦ ?_, hd1.1, hd1.2, hd2.1, hd2.2⟩, ?_⟩
  · have h1 : u.1.val = stepToward u.1.val r.1.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
    have h2 : u.2.val = stepToward u.2.val r.2.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
    rcases hne with hne1 | hne2
    · exact stepToward_ne hne1 h1.symm
    · exact stepToward_ne hne2 h2.symm
  · simp only [l1Dist, primaryParent]
    rcases hne with hne1 | hne2
    · have ha := stepToward_diff_lt hne1
      have hb := stepToward_diff_le u.2.val r.2.val
      omega
    · have ha := stepToward_diff_le u.1.val r.1.val
      have hb := stepToward_diff_lt hne2
      omega

private theorem primaryParent_reaches_root {n : ℕ} (r u : Fin n × Fin n) :
    ∃ k, (primaryParent n r)^[k] u = r := by
  suffices h : ∀ m (x : Fin n × Fin n), l1Dist r x ≤ m → ∃ k, (primaryParent n r)^[k] x = r from
    h (l1Dist r u) u le_rfl
  intro m
  induction m with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    rw [Function.iterate_zero_apply]
    simp only [l1Dist] at hx
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  | succ m ih =>
    intro x hx
    by_cases hxr : x = r
    · exact ⟨0, hxr⟩
    · have hlt := (primaryParent_adj_and_dist r x hxr).2
      obtain ⟨k, hk⟩ := ih (primaryParent n r x) (by omega)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private theorem primaryParent_fix_root {n : ℕ} (r : Fin n × Fin n) :
    primaryParent n r r = r := by
  apply Prod.ext <;> apply Fin.ext <;> simp [primaryParent, stepToward]

private theorem primaryParent_dist_le_iterate {n : ℕ} (r x : Fin n × Fin n) (k : ℕ) :
    l1Dist r ((primaryParent n r)^[k] x) ≤ l1Dist r x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hr : (primaryParent n r)^[k] x = r
    · rw [hr, primaryParent_fix_root]
      rw [hr] at ih
      exact ih
    · exact le_trans (le_of_lt (primaryParent_adj_and_dist r _ hr).2) ih

private theorem altParent_props {n : ℕ} (hn : 2 ≤ n) (r v : Fin n × Fin n) (hv : v ≠ r) :
    let w := altParent n hn r v
    (octavalentMesh n).Adj v w ∧
    w ≠ primaryParent n r v ∧
    w ≠ v ∧
    l1Dist r (primaryParent n r w) < l1Dist r v := by
  by_cases h1 : v.1 ≠ r.1
  · by_cases h2 : v.2 ≠ r.2
    · have h1v : v.1.val ≠ r.1.val := fun h ↦ h1 (Fin.ext h)
      have h2v : v.2.val ≠ r.2.val := fun h ↦ h2 (Fin.ext h)
      have hw_eq : altParent n hn r v =
          (⟨stepToward v.1.val r.1.val, stepToward_lt v.1.isLt r.1.isLt⟩, v.2) := by
        simp [altParent, h1, h2]
      have hd1 := stepToward_dist_le v.1.val r.1.val
      have hlt_w : l1Dist r (altParent n hn r v) < l1Dist r v := by
        rw [hw_eq]
        simp only [l1Dist]
        have ha := stepToward_diff_lt h1v
        omega
      have hlt_pw : l1Dist r (primaryParent n r (altParent n hn r v)) < l1Dist r v :=
        lt_of_le_of_lt (primaryParent_dist_le_iterate r (altParent n hn r v) 1) hlt_w
      refine ⟨?_, ?_, ?_, hlt_pw⟩
      · rw [hw_eq]
        refine ⟨fun h ↦ stepToward_ne h1v
          (congrArg (fun p : Fin n × Fin n ↦ p.1.val) h).symm,
          hd1.1, hd1.2, Nat.le_succ _, Nat.le_succ _⟩
      · intro heq
        rw [hw_eq] at heq
        have hb : v.2.val = stepToward v.2.val r.2.val :=
          congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
        exact stepToward_ne h2v hb.symm
      · intro heq
        rw [hw_eq] at heq
        exact stepToward_ne h1v (congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq)
    · push Not at h2
      have h1v : v.1.val ≠ r.1.val := fun h ↦ h1 (Fin.ext h)
      have h2v : v.2.val = r.2.val := congrArg Fin.val h2
      have haside_ne : stepAside n v.2.val ≠ v.2.val := stepAside_ne hn v.2.isLt
      have hback : stepToward (stepAside n v.2.val) r.2.val = r.2.val := by
        rw [h2v]
        exact stepToward_stepAside hn r.2.isLt
      have hd1 := stepToward_dist_le v.1.val r.1.val
      have hd2 := stepAside_dist_le hn v.2.isLt
      have hw_eq : altParent n hn r v =
          (⟨stepToward v.1.val r.1.val, stepToward_lt v.1.isLt r.1.isLt⟩,
            ⟨stepAside n v.2.val, stepAside_lt hn v.2.isLt⟩) := by
        simp [altParent, h1, h2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hw_eq]
        refine ⟨fun h ↦ haside_ne (congrArg (fun p : Fin n × Fin n ↦ p.2.val) h).symm,
          hd1.1, hd1.2, hd2.1, hd2.2⟩
      · intro heq
        rw [hw_eq] at heq
        have hb : stepAside n v.2.val = stepToward v.2.val r.2.val :=
          congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
        have htr : stepToward v.2.val r.2.val = v.2.val := by simp [stepToward, h2v]
        exact haside_ne (hb.trans htr)
      · intro heq
        rw [hw_eq] at heq
        exact haside_ne (congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq)
      · rw [hw_eq]
        simp only [primaryParent, l1Dist]
        rw [hback, h2v]
        have ha1 := stepToward_diff_lt h1v
        have ha2 := stepToward_diff_le (stepToward v.1.val r.1.val) r.1.val
        omega
  · push Not at h1
    have h2 : v.2 ≠ r.2 := fun h2eq ↦ hv (Prod.ext h1 h2eq)
    have h1v : v.1.val = r.1.val := congrArg Fin.val h1
    have h2v : v.2.val ≠ r.2.val := fun h ↦ h2 (Fin.ext h)
    have haside_ne : stepAside n v.1.val ≠ v.1.val := stepAside_ne hn v.1.isLt
    have hback : stepToward (stepAside n v.1.val) r.1.val = r.1.val := by
      rw [h1v]
      exact stepToward_stepAside hn r.1.isLt
    have hd1 := stepAside_dist_le hn v.1.isLt
    have hd2 := stepToward_dist_le v.2.val r.2.val
    have hw_eq : altParent n hn r v =
        (⟨stepAside n v.1.val, stepAside_lt hn v.1.isLt⟩,
          ⟨stepToward v.2.val r.2.val, stepToward_lt v.2.isLt r.2.isLt⟩) := by
      simp [altParent, h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw_eq]
      refine ⟨fun h ↦ haside_ne (congrArg (fun p : Fin n × Fin n ↦ p.1.val) h).symm,
        hd1.1, hd1.2, hd2.1, hd2.2⟩
    · intro heq
      rw [hw_eq] at heq
      have ha : stepAside n v.1.val = stepToward v.1.val r.1.val :=
        congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
      have htr : stepToward v.1.val r.1.val = v.1.val := by simp [stepToward, h1v]
      exact haside_ne (ha.trans htr)
    · intro heq
      rw [hw_eq] at heq
      exact haside_ne (congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq)
    · rw [hw_eq]
      simp only [primaryParent, l1Dist]
      rw [hback, h1v]
      have hb1 := stepToward_diff_lt h2v
      have hb2 := stepToward_diff_le (stepToward v.2.val r.2.val) r.2.val
      omega

private theorem healed_reaches_of_never_visits {α : Type*} [DecidableEq α]
    (p : α → α) (v w r : α) (u : α) {k : ℕ}
    (hk : p^[k] u = r) (havoid : ∀ j < k, p^[j] u ≠ v) :
    (Function.update p v w)^[k] u = r := by
  induction k generalizing u with
  | zero => exact hk
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk ⊢
    have hu_ne : u ≠ v := havoid 0 (Nat.zero_lt_succ k)
    rw [Function.update_of_ne hu_ne]
    exact ih (p u) hk fun j hj ↦ by
      simpa only [Function.iterate_succ_apply] using havoid (j + 1) (Nat.succ_lt_succ hj)

/-- **Local Atomic Single-Link Fault Healing (`main.tex:428, 432`):**
for every `n ≥ 2` and every root cell `r : Fin n × Fin n`:
1. `parentDigraph r (primaryParent n r)` is a valid spanning in-arborescence of
   `octavalentMesh n` rooted at `r`.
2. For **every** non-root cell `v ≠ r`, updating **solely** `v`'s local parent pointer to the
   pre-allocated alternate neighbor `altParent n hn r v` (touching zero other cells!) yields a
   valid spanning in-arborescence of `octavalentMesh n` rooted at `r` that completely bypasses
   the failed primary link `(v, primaryParent n r v)`. -/
theorem octavalentMesh_local_atomic_healing {n : ℕ} (hn : 2 ≤ n) (r : Fin n × Fin n) :
    (parentDigraph r (primaryParent n r) ≤ octavalentMesh n ∧
      (parentDigraph r (primaryParent n r)).IsInArborescence r) ∧
    ∀ v : Fin n × Fin n, v ≠ r →
      let healed := Function.update (primaryParent n r) v (altParent n hn r v)
      (octavalentMesh n).Adj v (altParent n hn r v) ∧
      altParent n hn r v ≠ primaryParent n r v ∧
      parentDigraph r healed ≤ octavalentMesh n ∧
      (parentDigraph r healed).IsInArborescence r ∧
      ¬ (parentDigraph r healed).Adj v (primaryParent n r v) := by
  refine ⟨⟨?_, isInArborescence_parentDigraph_iff.mpr (primaryParent_reaches_root r)⟩, ?_⟩
  · intro u w huw
    obtain ⟨hur, rfl⟩ := huw
    exact (primaryParent_adj_and_dist r u hur).1
  · intro v hv
    let w := altParent n hn r v
    let healed := Function.update (primaryParent n r) v w
    obtain ⟨hw_adj, hw_ne_prim, hw_ne_v, hpw_lt⟩ := altParent_props hn r v hv
    have hw_reaches : ∃ k, healed^[k] w = r := by
      obtain ⟨k, hk⟩ := primaryParent_reaches_root r w
      refine ⟨k, healed_reaches_of_never_visits (primaryParent n r) v w r w hk ?_⟩
      intro j _
      cases j with
      | zero => exact hw_ne_v
      | succ j =>
        intro heq
        have hdist : l1Dist r ((primaryParent n r)^[j + 1] w) < l1Dist r v := by
          rw [Function.iterate_succ_apply]
          exact lt_of_le_of_lt (primaryParent_dist_le_iterate r (primaryParent n r w) j) hpw_lt
        rw [heq] at hdist
        exact Nat.lt_irrefl _ hdist
    have hv_reaches : ∃ k, healed^[k] v = r := by
      obtain ⟨k, hk⟩ := hw_reaches
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hhv : healed v = w := Function.update_self v w (primaryParent n r)
      rw [hhv]
      exact hk
    have hall_reaches : ∀ u, ∃ k, healed^[k] u = r := by
      intro u
      obtain ⟨m, hm⟩ := primaryParent_reaches_root r u
      classical
      by_cases hhit : ∃ j < m, (primaryParent n r)^[j] u = v
      · let j₀ := Nat.find hhit
        have hj₀_spec : j₀ < m ∧ (primaryParent n r)^[j₀] u = v := Nat.find_spec hhit
        have hj₀_min : ∀ j < j₀, (primaryParent n r)^[j] u ≠ v := by
          intro j hj heq
          exact Nat.find_min hhit hj ⟨lt_trans hj hj₀_spec.1, heq⟩
        have hreach_v : healed^[j₀] u = v :=
          healed_reaches_of_never_visits (primaryParent n r) v w v u hj₀_spec.2 hj₀_min
        obtain ⟨kv, hkv⟩ := hv_reaches
        exact ⟨kv + j₀, by rw [Function.iterate_add_apply, hreach_v, hkv]⟩
      · push Not at hhit
        exact ⟨m, healed_reaches_of_never_visits (primaryParent n r) v w r u hm hhit⟩
    refine ⟨hw_adj, hw_ne_prim, ?_, isInArborescence_parentDigraph_iff.mpr hall_reaches, ?_⟩
    · intro x y hxy
      obtain ⟨hxr, rfl⟩ := hxy
      rcases eq_or_ne x v with rfl | hxv
      · simpa [healed, Function.update_self] using hw_adj
      · simpa [healed, Function.update_of_ne hxv] using (primaryParent_adj_and_dist r x hxr).1
    · intro hadj
      have heq : w = primaryParent n r v := by
        simpa [healed, Function.update_self] using hadj.2
      exact hw_ne_prim heq

/-! ### Unconditional Non-Degenerate Witness (`n = 3`, Center Degree `8`, `81` Spanning Trees) -/

/-- Unconditional non-degenerate `3 × 3` octavalent mesh witness: the center cell `(1, 1)` has
exact degree `8`, every root has at least `3 ^ 4 = 81` spanning trees counted by Kirchhoff's
reduced Laplacian determinant, and every non-root cell heals locally from a primary link failure. -/
theorem octavalentMesh_witness_three :
    (Finset.univ.filter fun w ↦ (octavalentMesh 3).Adj (1, 1) w).card = 8 ∧
    81 ≤ Nat.card {T : Digraph (Fin 3 × Fin 3) // T ≤ octavalentMesh 3 ∧
      T.IsInArborescence (1, 1)} ∧
    (∀ u : ZMod 3 × ZMod 3,
      (Finset.univ.filter fun v ↦ (octavalentTorus 3).Adj u v).card = 8) ∧
    (parentDigraph ((1 : Fin 3), (1 : Fin 3))
      (Function.update (primaryParent 3 (1, 1)) (0, 0)
        (altParent 3 (by omega) (1, 1) (0, 0)))).IsInArborescence (1, 1) := by
  refine ⟨octavalentMesh_interior_degree_eq_eight (n := 3) (1, 1)
      (by decide) (by decide) (by decide) (by decide),
    octavalentMesh_spanningTree_card_ge (n := 3) (by omega) (1, 1),
    fun u ↦ octavalentTorus_degree_eq_eight (n := 3) (by omega) u, ?_⟩
  exact ((octavalentMesh_local_atomic_healing (n := 3) (by omega) (1, 1)).2 (0, 0)
    (by decide)).2.2.2.1

end Papers.arxiv_2602_20444
