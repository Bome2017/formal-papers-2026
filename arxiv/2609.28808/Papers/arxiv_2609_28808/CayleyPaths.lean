module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2609_28808.CyclicInventory

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Directed Cayley Hamiltonian Paths and the BHR Folding Projection

This module connects the cyclic Latin-Eulerian directed difference inventory $D_n(\mathbf{m})$ to
directed Hamiltonian paths in the complete Cayley digraph on $\mathbb{Z}_n$, and relates its
support under the Buratti-Horak-Rosa (BHR) folding projection to undirected cyclic chord-length
profiles of Hamiltonian paths in the complete Cayley graph on $\mathbb{Z}_n$.

## Main declarations

- **Complete directed Cayley digraph and Hamiltonian-path bijection**:
  `Papers.arxiv_2609_28808.completeCayleyDigraph`,
  `Papers.arxiv_2609_28808.completeCayleyDigraph_adj`,
  `Papers.arxiv_2609_28808.completeCayleyDigraph_adj_iff_toAdd_sub_ne_zero`,
  `Papers.arxiv_2609_28808.isDirectedPath_completeCayleyDigraph_iff`,
  `Papers.arxiv_2609_28808.isDirectedPath_completeCayleyDigraph_length_eq_iff`,
  `Papers.arxiv_2609_28808.cayleyPathProfile`,
  `Papers.arxiv_2609_28808.permEquivCayleyHamiltonianPath`,
  `Papers.arxiv_2609_28808.cayleyPathProfile_permEquivCayleyHamiltonianPath`,
  `Papers.arxiv_2609_28808.directedInventory_eq_card_cayleyHamiltonianPaths`,
  `Papers.arxiv_2609_28808.sum_eq_pred_of_directedInventory_pos`.
- **Cyclic chord length, BHR folding projection, and undirected Hamiltonian paths**:
  `Papers.arxiv_2609_28808.cyclicChordLength`,
  `Papers.arxiv_2609_28808.cyclicChordLength_mk_eq_min_sub`,
  `Papers.arxiv_2609_28808.foldingProj`,
  `Papers.arxiv_2609_28808.foldingProj_of_lt`,
  `Papers.arxiv_2609_28808.foldingProj_of_eq`,
  `Papers.arxiv_2609_28808.sum_foldingProj`,
  `Papers.arxiv_2609_28808.completeCayleyGraph`,
  `Papers.arxiv_2609_28808.completeCayleyGraph_eq_top`,
  `Papers.arxiv_2609_28808.completeCayleyGraph_adj`,
  `Papers.arxiv_2609_28808.undirectedWalkProfile`,
  `Papers.arxiv_2609_28808.mem_image_foldingProj_directedInventorySupport_iff`,
  `Papers.arxiv_2609_28808.exists_directedInventory_pos_foldingProj_eq_iff`.

## Source correspondence

`CLEN.tex`, Section 4 (lines 353–390):
- `\label{Cay}` (lines 356–368): `Papers.arxiv_2609_28808.completeCayleyDigraph`,
  `Papers.arxiv_2609_28808.cayleyPathProfile`,
  `Papers.arxiv_2609_28808.permEquivCayleyHamiltonianPath`,
  `Papers.arxiv_2609_28808.cayleyPathProfile_permEquivCayleyHamiltonianPath`,
  `Papers.arxiv_2609_28808.directedInventory_eq_card_cayleyHamiltonianPaths`,
  `Papers.arxiv_2609_28808.sum_eq_pred_of_directedInventory_pos`.
- Eqs. `(5)`–`(7)` and `\label{BHR}` (lines 375–390):
  `Papers.arxiv_2609_28808.cyclicChordLength`, `Papers.arxiv_2609_28808.foldingProj`,
  `Papers.arxiv_2609_28808.sum_foldingProj`, `Papers.arxiv_2609_28808.completeCayleyGraph`,
  `Papers.arxiv_2609_28808.undirectedWalkProfile`,
  `Papers.arxiv_2609_28808.mem_image_foldingProj_directedInventorySupport_iff`,
  `Papers.arxiv_2609_28808.exists_directedInventory_pos_foldingProj_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare
open scoped Papers.arxiv_2609_28808

/-! ### Complete directed Cayley digraph and Hamiltonian paths -/

section CayleyDigraph

/-- The complete loopless directed Cayley digraph $\mathrm{Cay}(\mathbb{Z}_n, \mathbb{Z}_n \setminus
\{0\})$ on `Multiplicative (ZMod n)` with connection set `{1}ᶜ`. -/
def completeCayleyDigraph (n : ℕ) : Digraph (Multiplicative (ZMod n)) :=
  Digraph.cayley (Multiplicative (ZMod n)) ({1}ᶜ)

/-- Definitional unfolding of `completeCayleyDigraph`. -/
lemma completeCayleyDigraph_def (n : ℕ) :
    completeCayleyDigraph n = Digraph.cayley (Multiplicative (ZMod n)) ({1}ᶜ) := by rfl

/-- Two vertices in `completeCayleyDigraph n` are joined by a directed arc if and only if they are
distinct. -/
@[simp, grind =]
theorem completeCayleyDigraph_adj {n : ℕ} (x y : Multiplicative (ZMod n)) :
    (completeCayleyDigraph n).Adj x y ↔ x ≠ y := by
  rw [completeCayleyDigraph_def, Digraph.cayley_adj, Set.mem_compl_singleton_iff, ne_eq,
    inv_mul_eq_one, ← ne_eq, ne_comm]

/-- Adjacency in `completeCayleyDigraph n` expressed additively in `ZMod n` as nonzero directed
difference `toAdd y - toAdd x ≠ 0`. -/
theorem completeCayleyDigraph_adj_iff_toAdd_sub_ne_zero {n : ℕ}
    (x y : Multiplicative (ZMod n)) :
    (completeCayleyDigraph n).Adj x y ↔
      Multiplicative.toAdd y - Multiplicative.toAdd x ≠ 0 := by
  rw [completeCayleyDigraph_adj, ne_eq, ← Multiplicative.toAdd.injective.eq_iff, eq_comm,
    ← sub_eq_zero]

private lemma isChain_ne_of_nodup {α : Type*} :
    ∀ {L : List α}, L.Nodup → L.IsChain (· ≠ ·)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | x :: y :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    exact List.IsChain.cons_cons (fun hxy ↦ hx (hxy ▸ List.mem_cons_self))
      (isChain_ne_of_nodup hnd')

/-- A vertex list `P` is a directed path in `completeCayleyDigraph n` if and only if it is nonempty
and duplicate-free. -/
theorem isDirectedPath_completeCayleyDigraph_iff {n : ℕ} {P : List (Multiplicative (ZMod n))} :
    (completeCayleyDigraph n).IsDirectedPath P ↔ P ≠ [] ∧ P.Nodup := by
  rw [Digraph.isDirectedPath_iff]
  refine ⟨fun ⟨hne, hnd, _⟩ ↦ ⟨hne, hnd⟩, fun ⟨hne, hnd⟩ ↦ ⟨hne, hnd, ?_⟩⟩
  exact (isChain_ne_of_nodup hnd).imp fun _ _ h ↦ (completeCayleyDigraph_adj _ _).mpr h

/-- For `2 ≤ n`, a directed path `P` in `completeCayleyDigraph n` has length `n` if and only if it
visits every vertex of `Multiplicative (ZMod n)`. -/
theorem isDirectedPath_completeCayleyDigraph_length_eq_iff {n : ℕ} (hn : 2 ≤ n)
    {P : List (Multiplicative (ZMod n))} :
    ((completeCayleyDigraph n).IsDirectedPath P ∧ P.length = n) ↔
      ((completeCayleyDigraph n).IsDirectedPath P ∧ ∀ x : Multiplicative (ZMod n), x ∈ P) := by
  have : NeZero n := ⟨by omega⟩
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  refine and_congr_right fun hP ↦ ?_
  classical
  constructor
  · intro hlen x
    have hcard_tf : P.toFinset.card = Fintype.card (Multiplicative (ZMod n)) := by
      rw [List.toFinset_card_of_nodup hP.nodup, hlen, hcard]
    have huniv : P.toFinset = Finset.univ := Finset.eq_univ_of_card P.toFinset hcard_tf
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
  · intro hall
    have huniv : P.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
      List.mem_toFinset.mpr (hall x)
    rw [← List.toFinset_card_of_nodup hP.nodup, huniv, Finset.card_univ, hcard]

/-- The directed arc-difference multiplicity profile of a vertex list `P` in
`Multiplicative (ZMod n)`, counting consecutive pairs `(P[j], P[j + 1])` whose modular difference
`(toAdd P[j + 1] - toAdd P[j]).val` equals `d.val + 1`. -/
def cayleyPathProfile {n : ℕ} (P : List (Multiplicative (ZMod n))) (d : Fin (n - 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (P.length - 1) ↦
    (Multiplicative.toAdd (P[j.val + 1]'(by omega)) -
      Multiplicative.toAdd (P[j.val]'(by omega))).val = d.val + 1).card

/-- Definitional unfolding of `cayleyPathProfile`. -/
lemma cayleyPathProfile_def {n : ℕ} (P : List (Multiplicative (ZMod n))) (d : Fin (n - 1)) :
    cayleyPathProfile P d =
      (Finset.univ.filter fun j : Fin (P.length - 1) ↦
        (Multiplicative.toAdd (P[j.val + 1]'(by omega)) -
          Multiplicative.toAdd (P[j.val]'(by omega))).val = d.val + 1).card := by rfl

/-- Canonical bijection (`2 ≤ n`) between permutations `π : Equiv.Perm (Fin n)` and directed
Hamiltonian paths of length `n` in `completeCayleyDigraph n`, sending `π` to the vertex list
`[π(0), ..., π(n - 1)]` in `Multiplicative (ZMod n)`. -/
noncomputable def permEquivCayleyHamiltonianPath {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm (Fin n) ≃
      {P : List (Multiplicative (ZMod n)) //
        (completeCayleyDigraph n).IsDirectedPath P ∧ P.length = n} :=
  have : NeZero n := ⟨by omega⟩
  { toFun := fun π ↦
      ⟨List.ofFn fun i : Fin n ↦ Multiplicative.ofAdd ((π i).val : ZMod n),
       isDirectedPath_completeCayleyDigraph_iff.mpr
         ⟨by intro h; have hl := congrArg List.length h; simp at hl; omega,
          by
            refine List.nodup_ofFn.mpr fun i j hij ↦ ?_
            have hz : ((π i).val : ZMod n) = ((π j).val : ZMod n) :=
              Multiplicative.ofAdd.injective hij
            have hv : (π i).val = (π j).val := by
              simpa [Nat.mod_eq_of_lt (π i).isLt, Nat.mod_eq_of_lt (π j).isLt] using
                congrArg ZMod.val hz
            exact π.injective (Fin.ext hv)⟩,
       List.length_ofFn⟩
    invFun := fun ⟨P, hP, hlen⟩ ↦
      Equiv.ofBijective
        (fun i : Fin n ↦ ⟨(Multiplicative.toAdd (P[i.val]'(by omega))).val, ZMod.val_lt _⟩)
        (Finite.injective_iff_bijective.mp fun i j hij ↦ by
          have hv : (Multiplicative.toAdd (P[i.val]'(by omega))).val =
              (Multiplicative.toAdd (P[j.val]'(by omega))).val := congrArg Fin.val hij
          have hadd : Multiplicative.toAdd (P[i.val]'(by omega)) =
              Multiplicative.toAdd (P[j.val]'(by omega)) := by
            rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd _), hv, ZMod.natCast_zmod_val]
          have hpeq : P[i.val]'(by omega) = P[j.val]'(by omega) :=
            Multiplicative.toAdd.injective hadd
          exact Fin.ext (hP.nodup.getElem_inj_iff.mp hpeq))
    left_inv := fun π ↦ by ext i; simp [Equiv.ofBijective_apply, Nat.mod_eq_of_lt (π i).isLt]
    right_inv := fun ⟨P, hP, hlen⟩ ↦ Subtype.ext <| List.ext_getElem (by simp [hlen])
      fun _ _ _ ↦ by simp [Equiv.ofBijective_apply] }

/-- Underlying vertex list of `permEquivCayleyHamiltonianPath hn π`. -/
@[simp]
lemma permEquivCayleyHamiltonianPath_apply_val {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    (permEquivCayleyHamiltonianPath hn π).val =
      List.ofFn fun i : Fin n ↦ Multiplicative.ofAdd ((π i).val : ZMod n) := by rfl

/-- Under `permEquivCayleyHamiltonianPath`, the arc-difference multiplicity profile
`cayleyPathProfile` of the directed Hamiltonian path coincides with `cyclicDiffProfile π`. -/
theorem cayleyPathProfile_permEquivCayleyHamiltonianPath {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    cayleyPathProfile (permEquivCayleyHamiltonianPath hn π).val = cyclicDiffProfile π := by
  have : NeZero n := ⟨by omega⟩
  ext d
  rw [permEquivCayleyHamiltonianPath_apply_val, cayleyPathProfile_def, cyclicDiffProfile_def]
  set P := List.ofFn fun i : Fin n ↦ Multiplicative.ofAdd ((π i).val : ZMod n)
  have hlen : P.length - 1 = n - 1 := by simp [P]
  have hstep : ∀ k : Fin (n - 1),
      (Multiplicative.toAdd (P[k.val + 1]'(by omega)) -
        Multiplicative.toAdd (P[k.val]'(by omega))).val = cyclicDiff π k := fun k ↦ by
    have hp₀ : P[k.val]'(by omega) =
        Multiplicative.ofAdd ((π ⟨k.val, by omega⟩).val : ZMod n) := by simp [P]
    have hp₁ : P[k.val + 1]'(by omega) =
        Multiplicative.ofAdd ((π ⟨k.val + 1, by omega⟩).val : ZMod n) := by simp [P]
    rw [hp₀, hp₁, toAdd_ofAdd, toAdd_ofAdd, ← cast_cyclicDiff_zmod π k,
      ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt (cyclicDiff_le_pred π k) (by omega))]
  refine Finset.card_bij (fun (j : Fin (P.length - 1)) _ ↦ Fin.cast hlen j)
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ Fin.cast_injective hlen hEq) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, (hstep (Fin.cast hlen j)).symm.trans hj.2⟩
  · refine ⟨Fin.cast hlen.symm k, ?_, by ext; simp⟩
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, (hstep k).trans hk.2⟩

/-- For `2 ≤ n`, `directedInventory n m` equals the exact number of directed Hamiltonian paths in
`completeCayleyDigraph n` whose directed arc-difference multiplicity profile is `m`. -/
theorem directedInventory_eq_card_cayleyHamiltonianPaths {n : ℕ} (hn : 2 ≤ n)
    (m : Fin (n - 1) → ℕ) :
    directedInventory n m =
      Nat.card {P : List (Multiplicative (ZMod n)) //
        (completeCayleyDigraph n).IsDirectedPath P ∧ P.length = n ∧ cayleyPathProfile P = m} := by
  rw [directedInventory_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦
        ⟨(permEquivCayleyHamiltonianPath hn π).val,
         (permEquivCayleyHamiltonianPath hn π).property.1,
         (permEquivCayleyHamiltonianPath hn π).property.2,
         (cayleyPathProfile_permEquivCayleyHamiltonianPath hn π).trans hπ⟩
      invFun := fun ⟨P, hP, hlen, hm⟩ ↦
        ⟨(permEquivCayleyHamiltonianPath hn).symm ⟨P, hP, hlen⟩, by
          rw [← cayleyPathProfile_permEquivCayleyHamiltonianPath hn]; simpa using hm⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext ((permEquivCayleyHamiltonianPath hn).symm_apply_apply π)
      right_inv := fun ⟨P, hP, hlen, _⟩ ↦ by
        apply Subtype.ext; dsimp
        exact congrArg Subtype.val
          ((permEquivCayleyHamiltonianPath hn).apply_symm_apply ⟨P, hP, hlen⟩) }

/-- Every realizable directed difference profile `m` (`0 < directedInventory n m`) has total
multiplicity `∑ d, m d = n - 1`. -/
theorem sum_eq_pred_of_directedInventory_pos {n : ℕ} {m : Fin (n - 1) → ℕ}
    (hm : 0 < directedInventory n m) : ∑ d, m d = n - 1 := by
  by_contra hne
  exact absurd (directedInventory_eq_zero_of_sum_ne hne) (Nat.ne_of_gt hm)

end CayleyDigraph

/-! ### Folding projection and undirected cyclic Hamiltonian paths -/

section FoldingBHR

/-- Symmetric cyclic chord length $\ell(a, b) = \min\{[b - a]_n, [a - b]_n\}$ on unordered pairs in
`ZMod n`. -/
def cyclicChordLength {n : ℕ} : Sym2 (ZMod n) → ℕ :=
  Sym2.lift ⟨fun a b ↦ min (b - a).val (a - b).val, fun a b ↦ min_comm (b - a).val (a - b).val⟩

/-- Definitional unfolding of `cyclicChordLength`. -/
lemma cyclicChordLength_def {n : ℕ} :
    (cyclicChordLength (n := n)) =
      Sym2.lift
        ⟨fun a b ↦ min (b - a).val (a - b).val,
          fun a b ↦ min_comm (b - a).val (a - b).val⟩ := by rfl

/-- Evaluating `cyclicChordLength` on `s(a, b)` gives `min (b - a).val (a - b).val`. -/
@[simp, grind =]
theorem cyclicChordLength_mk {n : ℕ} (a b : ZMod n) :
    cyclicChordLength s(a, b) = min (b - a).val (a - b).val := by rfl

/-- For distinct residues `a ≠ b` in `ZMod n` (`[NeZero n]`), `cyclicChordLength s(a, b)` equals
`min δ (n - δ)` where `δ = (b - a).val`. -/
theorem cyclicChordLength_mk_eq_min_sub {n : ℕ} [NeZero n] {a b : ZMod n} (hne : a ≠ b) :
    cyclicChordLength s(a, b) = min (b - a).val (n - (b - a).val) := by
  rw [cyclicChordLength_mk]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hab : (a - b).val = n - (b - a).val := by
    rw [show a - b = -(b - a) by ring, ZMod.neg_val, ite_eq_right hba]
  rw [hab]

/-- The Buratti-Horak-Rosa folding projection $\rho(\mathbf{m}) = (t_1, \dots, t_{\lfloor n/2
\rfloor})$ collapsing opposite directed differences `r + 1` and `n - (r + 1)` into undirected chord
lengths on `Fin (n / 2)`. -/
@[expose] def foldingProj {n : ℕ} (m : Fin (n - 1) → ℕ) (r : Fin (n / 2)) : ℕ :=
  if 2 * (r.val + 1) = n then m ⟨r.val, by omega⟩
  else m ⟨r.val, by omega⟩ + m ⟨n - 2 - r.val, by omega⟩

/-- Definitional unfolding of `foldingProj`. -/
lemma foldingProj_def {n : ℕ} (m : Fin (n - 1) → ℕ) (r : Fin (n / 2)) :
    foldingProj m r =
      if 2 * (r.val + 1) = n then m ⟨r.val, by omega⟩
      else m ⟨r.val, by omega⟩ + m ⟨n - 2 - r.val, by omega⟩ := by rfl

/-- Below the antipodal midpoint (`2 * (r.val + 1) < n`), `foldingProj` sums the multiplicities of
complementary directed differences `r + 1` and `n - (r + 1)`. -/
theorem foldingProj_of_lt {n : ℕ} (m : Fin (n - 1) → ℕ) {r : Fin (n / 2)}
    (hr : 2 * (r.val + 1) < n) :
    foldingProj m r = m ⟨r.val, by omega⟩ + m ⟨n - 2 - r.val, by omega⟩ := by
  rw [foldingProj_def, ite_eq_right (by omega)]

/-- At the antipodal midpoint (`2 * (r.val + 1) = n` for even `n`), `foldingProj` retains the
single antipodal multiplicity `m_{n/2}`. -/
theorem foldingProj_of_eq {n : ℕ} (m : Fin (n - 1) → ℕ) {r : Fin (n / 2)}
    (hr : 2 * (r.val + 1) = n) :
    foldingProj m r = m ⟨r.val, by omega⟩ := by
  rw [foldingProj_def, ite_eq_left hr]

private def diffToChord {n : ℕ} (d : Fin (n - 1)) : Fin (n / 2) :=
  ⟨min (d.val + 1) (n - 1 - d.val) - 1, by omega⟩

private lemma filter_diffToChord_eq {n : ℕ} (r : Fin (n / 2)) :
    (Finset.univ.filter fun d : Fin (n - 1) ↦ diffToChord d = r) =
      if 2 * (r.val + 1) = n then {⟨r.val, by omega⟩}
      else {⟨r.val, by omega⟩, ⟨n - 2 - r.val, by omega⟩} := by
  ext d
  have hd : d.val < n - 1 := d.isLt
  have hr : r.val < n / 2 := r.isLt
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ d)]
  have hiff : diffToChord d = r ↔ d.val = r.val ∨ d.val = n - 2 - r.val := by
    rw [Fin.ext_iff]; dsimp [diffToChord]; omega
  rw [hiff]
  split_ifs with heq
  · rw [Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
  · rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]

private lemma foldingProj_eq_sum_filter {n : ℕ} (m : Fin (n - 1) → ℕ) (r : Fin (n / 2)) :
    foldingProj m r =
      ∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) ↦ diffToChord d = r), m d := by
  rw [foldingProj_def, filter_diffToChord_eq]
  split_ifs with heq
  · simp
  · have hne : (⟨r.val, by omega⟩ : Fin (n - 1)) ≠ ⟨n - 2 - r.val, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; have := r.isLt; omega
    rw [Finset.sum_pair hne]

/-- Total-multiplicity preservation of the folding projection:
`∑ r, foldingProj m r = ∑ d, m d`. -/
theorem sum_foldingProj {n : ℕ} (m : Fin (n - 1) → ℕ) :
    ∑ r : Fin (n / 2), foldingProj m r = ∑ d : Fin (n - 1), m d := by
  simp_rw [foldingProj_eq_sum_filter]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) m

/-- The complete undirected Cayley graph on `ZMod n` with generator set `{0}ᶜ`. -/
def completeCayleyGraph (n : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.addCayley ({0}ᶜ : Set (ZMod n))

/-- Definitional unfolding of `completeCayleyGraph`. -/
lemma completeCayleyGraph_def (n : ℕ) :
    completeCayleyGraph n = SimpleGraph.addCayley ({0}ᶜ : Set (ZMod n)) := by rfl

/-- `completeCayleyGraph n` is the complete simple graph `⊤` on `ZMod n`. -/
@[simp]
theorem completeCayleyGraph_eq_top (n : ℕ) : completeCayleyGraph n = ⊤ :=
  SimpleGraph.addCayley_compl_singleton_zero

/-- Two vertices in `completeCayleyGraph n` are adjacent if and only if they are distinct. -/
@[grind =]
theorem completeCayleyGraph_adj {n : ℕ} (u v : ZMod n) :
    (completeCayleyGraph n).Adj u v ↔ u ≠ v := by
  simp

/-- The undirected edge-length multiplicity profile of a walk `p` in `completeCayleyGraph n`,
counting edges `e` along `p` with `cyclicChordLength e = r.val + 1`. -/
def undirectedWalkProfile {n : ℕ} {a b : ZMod n} (p : (completeCayleyGraph n).Walk a b)
    (r : Fin (n / 2)) : ℕ :=
  (p.edges.filter fun e ↦ cyclicChordLength e = r.val + 1).length

/-- Definitional unfolding of `undirectedWalkProfile`. -/
lemma undirectedWalkProfile_def {n : ℕ} {a b : ZMod n} (p : (completeCayleyGraph n).Walk a b)
    (r : Fin (n / 2)) :
    undirectedWalkProfile p r =
      (p.edges.filter fun e ↦ cyclicChordLength e = r.val + 1).length := by rfl

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    (L : List V) → (hL : L ≠ []) → L.IsChain G.Adj → G.Walk (L.head hL) (L.getLast hL)
  | [_], _, _ => SimpleGraph.Walk.nil
  | _ :: y :: xs, _, hchain =>
    SimpleGraph.Walk.cons (List.isChain_cons_cons.mp hchain).1
      (walkOfChain (y :: xs) (List.cons_ne_nil y xs) (List.isChain_cons_cons.mp hchain).2)

private lemma support_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hchain : L.IsChain G.Adj),
      (walkOfChain L hL hchain).support = L
  | [_], _, _ => by rfl
  | x :: y :: xs, _, hchain =>
    congrArg (x :: ·)
      (support_walkOfChain (y :: xs) (List.cons_ne_nil y xs)
        (List.isChain_cons_cons.mp hchain).2)

private lemma length_filter_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (pred : α → Bool) :
    ((List.ofFn f).filter pred).length =
      (Finset.univ.filter fun j : Fin m ↦ pred (f j) = true).card := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.filter_cons, Finset.card_filter, Fin.sum_univ_succ]
    cases h0 : pred (f 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [← Finset.card_filter]
      exact ih (fun i ↦ f i.succ)
    · simp only [↓reduceIte, List.length_cons]
      rw [← Finset.card_filter, ih (fun i ↦ f i.succ), Nat.add_comm]

private lemma zipWith_sym2_ofFn_tail {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.zipWith (s(·, ·)) (List.ofFn f) (List.ofFn f).tail =
      List.ofFn fun j : Fin (n - 1) ↦
        s(f ⟨j.val, by omega⟩, f ⟨j.val + 1, by omega⟩) := by
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro j hj₁ hj₂
    simp only [List.length_ofFn] at hj₂
    rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, List.getElem_tail,
      List.getElem_ofFn]

private lemma undirectedWalkProfile_eq_foldingProj_of_support {n : ℕ} [NeZero n] {a b : ZMod n}
    (p : (completeCayleyGraph n).Walk a b) (π : Equiv.Perm (Fin n))
    (hsupp : p.support = List.ofFn fun i : Fin n ↦ ((π i).val : ZMod n)) :
    undirectedWalkProfile p = foldingProj (cyclicDiffProfile π) := by
  ext r
  rw [undirectedWalkProfile_def, SimpleGraph.Walk.edges_eq_zipWith_support, hsupp,
    zipWith_sym2_ofFn_tail, length_filter_ofFn]
  simp only [decide_eq_true_eq]
  have hchord : ∀ j : Fin (n - 1),
      cyclicChordLength s(((π ⟨j.val, by omega⟩).val : ZMod n),
        ((π ⟨j.val + 1, by omega⟩).val : ZMod n)) =
        min (cyclicDiff π j) (n - cyclicDiff π j) := fun j ↦ by
    have hn2 : 2 ≤ n := by have := j.isLt; omega
    have hne : (((π ⟨j.val, by omega⟩).val : ZMod n)) ≠
        ((π ⟨j.val + 1, by omega⟩).val : ZMod n) := by
      intro hEq
      have hv : (π ⟨j.val, by omega⟩).val = (π ⟨j.val + 1, by omega⟩).val := by
        simpa [Nat.mod_eq_of_lt (π _).isLt] using congrArg ZMod.val hEq
      have hj := congrArg Fin.val (π.injective (Fin.ext hv))
      dsimp at hj
      omega
    rw [cyclicChordLength_mk_eq_min_sub hne, ← cast_cyclicDiff_zmod π j,
      ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt (cyclicDiff_le_pred π j) (by omega))]
  simp_rw [hchord]
  rw [foldingProj_eq_sum_filter]
  simp_rw [cyclicDiffProfile_def]
  have hbi :
      ∑ d ∈ Finset.univ.filter (fun d : Fin (n - 1) ↦ diffToChord d = r),
        (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = d.val + 1).card =
      ((Finset.univ.filter (fun d : Fin (n - 1) ↦ diffToChord d = r)).biUnion
        fun d ↦ Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = d.val + 1).card := by
    refine (Finset.card_biUnion fun (d₁ : Fin (n - 1)) _ (d₂ : Fin (n - 1)) _ hne ↦ ?_).symm
    refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    have hEq : d₁.val + 1 = d₂.val + 1 :=
      (Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2
    exact hne (Fin.ext (by omega))
  rw [hbi]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  have h1 := one_le_cyclicDiff π j
  have h2 := cyclicDiff_le_pred π j
  constructor
  · intro hmin
    refine ⟨⟨cyclicDiff π j - 1, by omega⟩, ?_, by dsimp; omega⟩
    rw [Fin.ext_iff]; dsimp [diffToChord]; omega
  · rintro ⟨d, hd, hdj⟩
    rw [Fin.ext_iff] at hd; dsimp [diffToChord] at hd
    have := d.isLt; have := r.isLt; omega

/-- The image of `directedInventorySupport n` (`1 ≤ n`) under the folding projection `foldingProj`
coincides with the set of undirected edge-length profiles realized by Hamiltonian paths in
`completeCayleyGraph n`. -/
theorem mem_image_foldingProj_directedInventorySupport_iff {n : ℕ} (hn : 1 ≤ n)
    (t : Fin (n / 2) → ℕ) :
    t ∈ (directedInventorySupport n).image foldingProj ↔
      ∃ (a b : ZMod n) (p : (completeCayleyGraph n).Walk a b),
        p.IsHamiltonian ∧ undirectedWalkProfile p = t := by
  have : NeZero n := ⟨by omega⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [directedInventorySupport_def, Finset.mem_image] at hm
    rcases hm with ⟨π, _, rfl⟩
    let L : List (ZMod n) := List.ofFn fun i : Fin n ↦ ((π i).val : ZMod n)
    have hLne : L ≠ [] := fun hnil ↦ by
      have hl := congrArg List.length hnil; simp [L] at hl; omega
    have hLnd : L.Nodup := List.nodup_ofFn.mpr fun i j hij ↦ π.injective <| Fin.ext <| by
      simpa [Nat.mod_eq_of_lt (π _).isLt] using congrArg ZMod.val hij
    have hchain : L.IsChain (completeCayleyGraph n).Adj :=
      (isChain_ne_of_nodup hLnd).imp fun _ _ h ↦ (completeCayleyGraph_adj _ _).mpr h
    let p := walkOfChain L hLne hchain
    have hsupp : p.support = L := support_walkOfChain L hLne hchain
    have hpath : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rwa [hsupp])
    have hham : p.IsHamiltonian := hpath.isHamiltonian_of_mem fun z ↦ by
      rw [hsupp, List.mem_ofFn]; exact ⟨π.symm ⟨z.val, ZMod.val_lt z⟩, by simp⟩
    exact ⟨L.head hLne, L.getLast hLne, p, hham,
      undirectedWalkProfile_eq_foldingProj_of_support p π hsupp⟩
  · rintro ⟨a, b, p, hp, rfl⟩
    have hlen : p.support.length = n := hp.length_support.trans (ZMod.card n)
    have hnd : p.support.Nodup := hp.isPath.support_nodup
    let π : Equiv.Perm (Fin n) :=
      Equiv.ofBijective
        (fun i : Fin n ↦ ⟨(p.support[i.val]'(by omega)).val, ZMod.val_lt _⟩)
        (Finite.injective_iff_bijective.mp fun i j hij ↦ by
          have hv : (p.support[i.val]'(by omega)).val = (p.support[j.val]'(by omega)).val :=
            congrArg Fin.val hij
          have hpeq : p.support[i.val]'(by omega) = p.support[j.val]'(by omega) := by
            rw [← ZMod.natCast_zmod_val (p.support[i.val]'(by omega)), hv, ZMod.natCast_zmod_val]
          exact Fin.ext (hnd.getElem_inj_iff.mp hpeq))
    have hsupp : p.support = List.ofFn fun i : Fin n ↦ ((π i).val : ZMod n) :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [π, Equiv.ofBijective_apply]
    exact ⟨cyclicDiffProfile π,
      directedInventorySupport_def n ▸ Finset.mem_image_of_mem _ (Finset.mem_univ π),
      (undirectedWalkProfile_eq_foldingProj_of_support p π hsupp).symm⟩

/-- Existential support form of the BHR folding equivalence (`1 ≤ n`): an undirected profile `t` is
the `foldingProj` of some realizable directed profile `m` (`0 < directedInventory n m`) if and only
if `t` is the `undirectedWalkProfile` of a Hamiltonian path in `completeCayleyGraph n`. -/
theorem exists_directedInventory_pos_foldingProj_eq_iff {n : ℕ} (hn : 1 ≤ n)
    (t : Fin (n / 2) → ℕ) :
    (∃ m : Fin (n - 1) → ℕ, 0 < directedInventory n m ∧ foldingProj m = t) ↔
      ∃ (a b : ZMod n) (p : (completeCayleyGraph n).Walk a b),
        p.IsHamiltonian ∧ undirectedWalkProfile p = t := by
  rw [← mem_image_foldingProj_directedInventorySupport_iff hn t, Finset.mem_image]
  simp_rw [mem_directedInventorySupport_iff]

end FoldingBHR

end Papers.arxiv_2609_28808
