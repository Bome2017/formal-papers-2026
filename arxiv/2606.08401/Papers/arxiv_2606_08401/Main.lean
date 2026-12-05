module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongtang Shi, "A cubic
   refinement of Jackson's Chvátal--Erdős condition for Hamilton cycles in digraphs",
   arXiv:2606.08401, https://arxiv.org/abs/2606.08401. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.SymmetricConnectivity
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2606_08401.Defs
public import TauCeti.Combinatorics.Network.Connectivity.Basic

import PaperLib.Combinatorics.Digraph.Fragment
import PaperLib.Combinatorics.Digraph.JacksonLinking
import PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Papers.arxiv_2606_08401.Contraction
import Papers.arxiv_2606_08401.Decomposition

/-!
# Main Cubic Directed Chvátal–Erdős Bound

This module completes the formalization of Jiangdong Ai and Yongtang Shi, *A cubic refinement of
Jackson's Chvátal–Erdős condition for Hamilton cycles in digraphs* (`arXiv:2606.08401`):

- `lemma_2_1_jackson_linking`: the sharp symmetric-cover linking lemma (recalled from
  `Digraph.hasDirectedHamiltonCycle_of_symmetric_cover`, requiring `2 ≤ m` and `ℕ`-truncated
  coefficients `m - 2 - i` in condition (iv), matching Jackson 1987 Lemma 5).
- `theorem_1_1_hamiltonian`: every finite loopless `(2 * a ^ 3 + 2)`-vertex-strong digraph `D`
  with `1 ≤ a` and `D.alphaTwo ≤ a` has a directed Hamilton cycle.
- `theorem_1_1_threshold` and `theorem_1_1_f2_le`: `IsHamiltonConnectivityThreshold a`
  `(2 * a ^ 3 + 2)` and `f2 a ≤ 2 * a ^ 3 + 2` for every `1 ≤ a`.
- `witness_theorem_1_1_a1` and `witness_theorem_1_1_a2_noncomplete`: unconditional non-degenerate
  witnesses inhabiting all hypotheses of `theorem_1_1_hamiltonian` for `a = 1` and `a = 2` (the
  latter not complete symmetric).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2606_08401

open Finset

section LinkingRecall

/-- Jackson's linking lemma for symmetric digraph covers (sharp form requiring `2 ≤ m` and
`ℕ`-truncated coefficients `m - 2 - i` in the global connectivity bound): if a finite loopless
digraph `D` is partitioned into `m ≥ 2` nonempty pieces `P_0, ..., P_{m-1}` carrying loopless
symmetric subdigraphs `H_i ≤ D[P_i]` ordered nonincreasingly by `α₂(H_i)` with singleton pieces
for `i ≥ t`, each `H_i` is complete symmetric or has vertex-strong connectivity strictly above
`(2 * m - 3) * α₂(H_i)`, and `D` has vertex-strong connectivity strictly above
`2 * ∑_{i < t} ((m - 2 - i) * α₂(H_i) + 1) + (m - t)`, then `D` has a directed Hamilton cycle. -/
theorem lemma_2_1_jackson_linking
    {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless)
    {m t : ℕ} (hm : 2 ≤ m) (ht : t ≤ m)
    (P : Fin m → Finset V)
    (hP_nonempty : ∀ i, (P i).Nonempty)
    (hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hP_cover : ∀ v : V, ∃ i, v ∈ P i)
    (H : ∀ i : Fin m, Digraph (P i))
    (hH_loop : ∀ i, (H i).IsLoopless)
    (hH_symm : ∀ i, (H i).IsSymmetric)
    (hH_le : ∀ i, H i ≤ D.induce (P i : Set V))
    (h_anti : Antitone fun i : Fin m ↦ (H i).alphaTwo)
    (h_sing : ∀ i : Fin m, t ≤ i.val → (P i).card = 1)
    (h_conn : ∀ i : Fin m,
      (H i).toSimpleGraphStrict = ⊤ ∨
        (((2 * m - 3) * (H i).alphaTwo : ℕ) : ℕ∞) <
          TauCeti.vertexStrongConnectivity (H i).AdjHom)
    (h_Dconn :
      ((2 * ∑ i : Fin t,
          ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt ht⟩).alphaTwo + 1) +
          (m - t) : ℕ) : ℕ∞) <
        TauCeti.vertexStrongConnectivity D.AdjHom) :
    D.HasDirectedHamiltonCycle :=
  Digraph.hasDirectedHamiltonCycle_of_symmetric_cover hloop hm ht P hP_nonempty hP_disj hP_cover
    H hH_loop hH_symm hH_le h_anti h_sing h_conn h_Dconn

end LinkingRecall

section MainHelpers

private theorem vertexStrongConnectivity_eq_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    TauCeti.vertexStrongConnectivity D.AdjHom = TauCeti.vertexStrongConnectivity E.AdjHom := by
  by_cases hV : Nonempty V
  · have hW : Nonempty W := ⟨φ hV.some⟩
    have hiff : ∀ k : ℕ, (k : ℕ∞) ≤ TauCeti.vertexStrongConnectivity D.AdjHom ↔
        (k : ℕ∞) ≤ TauCeti.vertexStrongConnectivity E.AdjHom := fun k ↦ by
      rw [← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity,
        ← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity]
      exact φ.isVertexStrong_congr
    refine le_antisymm ?_ ?_
    · cases h : TauCeti.vertexStrongConnectivity D.AdjHom with
      | top =>
        by_contra hlt
        push Not at hlt
        cases hE : TauCeti.vertexStrongConnectivity E.AdjHom with
        | top => rw [hE] at hlt; exact lt_irrefl _ hlt
        | coe n =>
          have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ TauCeti.vertexStrongConnectivity D.AdjHom := by
            simp [h]
          have h2 := (hiff (n + 1)).mp h1
          rw [hE, Nat.cast_le] at h2
          omega
      | coe n => exact (hiff n).mp (by rw [h])
    · cases h : TauCeti.vertexStrongConnectivity E.AdjHom with
      | top =>
        by_contra hlt
        push Not at hlt
        cases hD : TauCeti.vertexStrongConnectivity D.AdjHom with
        | top => rw [hD] at hlt; exact lt_irrefl _ hlt
        | coe n =>
          have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ TauCeti.vertexStrongConnectivity E.AdjHom := by
            simp [h]
          have h2 := (hiff (n + 1)).mpr h1
          rw [hD, Nat.cast_le] at h2
          omega
      | coe n => exact (hiff n).mpr (by rw [h])
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty W := ⟨fun w ↦ ‹IsEmpty V›.false (φ.symm w)⟩
    rw [TauCeti.vertexStrongConnectivity_eq_zero_of_subsingleton,
      TauCeti.vertexStrongConnectivity_eq_zero_of_subsingleton]

private theorem alphaTwo_eq_one_of_subsingleton {V : Type*} [Finite V] [Nonempty V] [Subsingleton V]
    (D : Digraph V) : D.alphaTwo = 1 := by
  have := Fintype.ofFinite V
  refine le_antisymm ?_ (Digraph.alphaTwo_pos D)
  rw [Digraph.alphaTwo_def]
  obtain ⟨I, hI⟩ := D.toSimpleGraphStrict.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  exact (Finset.card_le_univ I).trans (Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton V›)

private theorem toSimpleGraphStrict_eq_top_of_subsingleton {V : Type*} [Subsingleton V]
    (D : Digraph V) : D.toSimpleGraphStrict = ⊤ := by
  ext u v
  simp [Subsingleton.elim u v]

private def liftPiece {V : Type*} (S A : Finset V) (hA : Disjoint A S) (q : ℕ) :
    Finset (ContractVertex V S q) :=
  A.attach.map
    ⟨fun x ↦ Sum.inl ⟨x.1, Finset.disjoint_left.mp hA x.2⟩,
      fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ by
        simp only [Sum.inl.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext h⟩

private theorem mem_liftPiece {V : Type*} {S A : Finset V} (hA : Disjoint A S) {q : ℕ}
    {z : ContractVertex V S q} :
    z ∈ liftPiece S A hA q ↔
      ∃ v, ∃ hv : v ∈ A, z = Sum.inl ⟨v, Finset.disjoint_left.mp hA hv⟩ := by
  simp only [liftPiece, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

private def liftPieceEquiv {V : Type*} (S A : Finset V) (hA : Disjoint A S) (q : ℕ) :
    (liftPiece S A hA q : Set (ContractVertex V S q)) ≃ (A : Set V) where
  toFun z :=
    match h : z.1 with
    | Sum.inl u =>
      ⟨u.1, by
        rcases (mem_liftPiece hA).mp z.2 with ⟨v, hv, hzv⟩
        rw [h] at hzv
        exact (congrArg Subtype.val (Sum.inl.inj hzv)) ▸ hv⟩
    | Sum.inr j =>
      absurd h (by
        rcases (mem_liftPiece hA).mp z.2 with ⟨v, hv, hzv⟩
        rw [hzv]
        exact Sum.inl_ne_inr)
  invFun x :=
    ⟨Sum.inl ⟨x.1, Finset.disjoint_left.mp hA x.2⟩,
      (mem_liftPiece hA).mpr ⟨x.1, x.2, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨z, hz⟩
    rcases (mem_liftPiece hA).mp hz with ⟨v, hv, rfl⟩
    rfl
  right_inv x := rfl

private def liftPieceIso {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    (S A : Finset V) (hA : Disjoint A S) {q : ℕ} (s r : Fin q → V) :
    (((contractDigraph D S s r).induce
      (liftPiece S A hA q : Set (ContractVertex V S q))).toSimpleGraphStrict.toDigraph).Iso
      (D.toSimpleGraphStrict.induce (A : Set V)).toDigraph where
  toEquiv := liftPieceEquiv S A hA q
  map_rel_iff' := by
    intro x y
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rcases (mem_liftPiece hA).mp hx with ⟨u, hu, rfl⟩
    rcases (mem_liftPiece hA).mp hy with ⟨v, hv, rfl⟩
    simp only [liftPieceEquiv, Equiv.coe_fn_mk, SimpleGraph.toDigraph_adj,
      SimpleGraph.induce_adj, Digraph.toSimpleGraphStrict, Digraph.induce_adj,
      contractDigraph_adj_inl_inl_of_isLoopless hloop]
    constructor
    · rintro ⟨hne, h1, h2⟩
      exact ⟨fun h ↦ hne (congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val h))), h1, h2⟩
    · rintro ⟨hne, h1, h2⟩
      exact ⟨fun huv ↦ hne (Subtype.ext (congrArg Sum.inl (Subtype.ext huv))), h1, h2⟩

private theorem toSimpleGraphStrict_eq_top_iff_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.toSimpleGraphStrict = ⊤ ↔ E.toSimpleGraphStrict = ⊤ := by
  let ψ := φ.toSimpleGraphStrict
  constructor
  · intro hD
    ext x y
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
    set a := ψ.symm x
    set b := ψ.symm y
    have hab : a ≠ b := fun h ↦ hxy (ψ.symm.injective h)
    have h1 : D.toSimpleGraphStrict.Adj a b := by
      rw [hD]
      exact hab
    simpa [a, b] using ψ.map_adj_iff.mpr h1
  · intro hE
    ext x y
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
    set a := ψ x
    set b := ψ y
    have hab : a ≠ b := fun h ↦ hxy (ψ.injective h)
    have h1 : E.toSimpleGraphStrict.Adj a b := by
      rw [hE]
      exact hab
    exact ψ.map_adj_iff.mp h1

private theorem cond_iii_arith {a t m νi : ℕ}
    (ht2 : 2 ≤ t) (ht_a : t ≤ a) (hm2 : 2 ≤ m) (hm : m ≤ t + a) (hν : νi + t ≤ a + 1) :
    (2 * m - 3) * νi ≤ 2 * a ^ 2 - a - 1 := by
  have ha0 : a ≤ 2 * a ^ 2 := by nlinarith
  have ha1 : 1 ≤ 2 * a ^ 2 - a := by
    have : a + 1 ≤ 2 * a ^ 2 := by nlinarith
    omega
  have hm3 : 3 ≤ 2 * m := by omega
  zify [hm3, ha0, ha1]
  have h1 : (2 * (m : ℤ) - 3) * (νi : ℤ) ≤ (2 * (a : ℤ) + 2 * t - 3) * ((a : ℤ) - t + 1) := by
    nlinarith
  have h2 : (2 * (a : ℤ) + 2 * t - 3) * ((a : ℤ) - t + 1) =
      2 * (a : ℤ) ^ 2 - a - 1 - (2 * (t : ℤ) - 1) * ((t : ℤ) - 2) := by ring
  nlinarith

private theorem sum_fin_val_mul_two (t : ℕ) : 2 * ∑ i : Fin t, i.val = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem cond_iv_arith {a t q : ℕ} {ν : Fin t → ℕ}
    (ht2 : 2 ≤ t) (ht_a : t ≤ a) (hq : q ≤ a)
    (hν_pos : ∀ i : Fin t, 1 ≤ ν i) (hν_sum : (∑ i : Fin t, ν i) ≤ a) :
    2 * (∑ i : Fin t, ((t + q - 2 - i.val) * ν i + 1)) + q + (t - 1) * (2 * a ^ 2 - a - 1) <
      2 * a ^ 3 + 2 := by
  have hterm : ∀ i : Fin t,
      (t + q - 2 - i.val) * ν i ≤ (t + a - 2 - i.val) + (t + a - 2) * (ν i - 1) := by
    intro i
    have hcoeff : t + q - 2 - i.val ≤ t + a - 2 - i.val :=
      Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.add_le_add_left hq t) 2) i.val
    have h1 : (t + q - 2 - i.val) * ν i ≤ (t + a - 2 - i.val) * ν i :=
      Nat.mul_le_mul_right _ hcoeff
    have hνi : ν i = 1 + (ν i - 1) := by have := hν_pos i; omega
    calc (t + q - 2 - i.val) * ν i ≤ (t + a - 2 - i.val) * ν i := h1
      _ = (t + a - 2 - i.val) * (1 + (ν i - 1)) := by conv_lhs => rw [hνi]
      _ = (t + a - 2 - i.val) + (t + a - 2 - i.val) * (ν i - 1) := by rw [mul_add, mul_one]
      _ ≤ (t + a - 2 - i.val) + (t + a - 2) * (ν i - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  have hsum_le :
      (∑ i : Fin t, (t + q - 2 - i.val) * ν i) ≤
        (∑ i : Fin t, (t + a - 2 - i.val)) + (t + a - 2) * (∑ i : Fin t, (ν i - 1)) := by
    calc (∑ i : Fin t, (t + q - 2 - i.val) * ν i)
        ≤ ∑ i : Fin t, ((t + a - 2 - i.val) + (t + a - 2) * (ν i - 1)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin t, (t + a - 2 - i.val)) + (t + a - 2) * (∑ i : Fin t, (ν i - 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_sub : (∑ i : Fin t, (ν i - 1)) + t = ∑ i : Fin t, ν i := by
    calc (∑ i : Fin t, (ν i - 1)) + t
        = (∑ i : Fin t, (ν i - 1)) + ∑ _ : Fin t, 1 := by simp
      _ = ∑ i : Fin t, ((ν i - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin t, ν i := Finset.sum_congr rfl fun i _ ↦ by have := hν_pos i; omega
  have hsum_excess : (∑ i : Fin t, (ν i - 1)) ≤ a - t := by omega
  have hsum_lin :
      (∑ i : Fin t, (t + a - 2 - i.val)) + (∑ i : Fin t, i.val) = t * (t + a - 2) := by
    calc (∑ i : Fin t, (t + a - 2 - i.val)) + (∑ i : Fin t, i.val)
        = ∑ i : Fin t, ((t + a - 2 - i.val) + i.val) := (Finset.sum_add_distrib).symm
      _ = ∑ _ : Fin t, (t + a - 2) := Finset.sum_congr rfl fun i _ ↦ by
          have hi : i.val < t := i.isLt
          omega
      _ = t * (t + a - 2) := by simp
  have hsum_lin2 : 2 * (∑ i : Fin t, (t + a - 2 - i.val)) + t * (t - 1) = 2 * t * (t + a - 2) := by
    have h1 := congrArg (2 * ·) hsum_lin
    rw [mul_add, sum_fin_val_mul_two t] at h1
    linarith
  have hadd1 :
      ∑ i : Fin t, ((t + q - 2 - i.val) * ν i + 1) =
        (∑ i : Fin t, (t + q - 2 - i.val) * ν i) + t := by
    rw [Finset.sum_add_distrib]
    simp
  have hbound :
      2 * (∑ i : Fin t, ((t + q - 2 - i.val) * ν i + 1)) + q ≤
        2 * (∑ i : Fin t, (t + a - 2 - i.val)) + 2 * (t + a - 2) * (a - t) + 2 * t + a := by
    rw [hadd1]
    have hmul : (t + a - 2) * (∑ i : Fin t, (ν i - 1)) ≤ (t + a - 2) * (a - t) :=
      Nat.mul_le_mul_left _ hsum_excess
    linarith
  have ha0 : a ≤ 2 * a ^ 2 := by nlinarith
  have ha1 : 1 ≤ 2 * a ^ 2 - a := by
    have : a + 1 ≤ 2 * a ^ 2 := by nlinarith
    omega
  have hta2 : 2 ≤ t + a := by omega
  have ht1 : 1 ≤ t := by omega
  set Slin : ℕ := ∑ i : Fin t, (t + a - 2 - i.val)
  zify [ha0, ha1, hta2, ht1, ht_a] at hsum_lin2 hbound ⊢
  have hkey :
      (2 * (a : ℤ) ^ 3 + 2) -
        ((t - 1) * (2 * (a : ℤ) ^ 2 - a - 1) +
          (2 * (a : ℤ) ^ 2 + 2 * a * t - 3 * a - t ^ 2 + 3 * t)) =
        ((a : ℤ) - t) * (2 * (a : ℤ) ^ 2 + 2 - t) + 1 := by ring
  nlinarith

private theorem hamiltonian_of_single_piece {V : Type*} [Fintype V] {D : Digraph V} {a : ℕ}
    (ha : 1 ≤ a) (hcard : 3 ≤ Fintype.card V) (hα : D.alphaTwo ≤ a)
    {P0 : Finset V} (hP0 : P0 = Finset.univ)
    (hgood : D.toSimpleGraphStrict.induce (P0 : Set V) = ⊤ ∨
      ((2 * a ^ 2 - a - 1 : ℕ) : ℕ∞) <
        TauCeti.vertexStrongConnectivity
          (D.toSimpleGraphStrict.induce (P0 : Set V)).toDigraph.AdjHom) :
    D.HasDirectedHamiltonCycle := by
  classical
  have htop_ham : D.toSimpleGraphStrict = ⊤ → D.HasDirectedHamiltonCycle := by
    intro htop
    have hle : (⊤ : Digraph V).loopless ≤ D := by
      rw [← SimpleGraph.toDigraph_top_eq_loopless_top, ← htop]
      exact Digraph.toDigraph_le_iff.mpr le_rfl
    exact (Digraph.hasDirectedHamiltonCycle_top_loopless (by omega)).mono hle
  rcases hgood with htop_ind | hconn_ind
  · apply htop_ham
    ext u v
    simp only [SimpleGraph.top_adj]
    constructor
    · exact fun h ↦ h.ne
    · intro huv
      have hu : u ∈ (P0 : Set V) := by rw [hP0]; exact Finset.mem_univ u
      have hv : v ∈ (P0 : Set V) := by rw [hP0]; exact Finset.mem_univ v
      have hadj : (D.toSimpleGraphStrict.induce (P0 : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        rw [htop_ind]; exact fun h ↦ huv (congrArg Subtype.val h)
      exact hadj
  · by_cases ha1 : a = 1
    · subst ha1
      exact htop_ham (Digraph.toSimpleGraphStrict_eq_top_of_alphaTwo_le_one hα)
    · have ha2 : 2 ≤ a := by omega
      have hB_ge : a ≤ 2 * a ^ 2 - a - 1 := by
        have h0 : a ≤ 2 * a ^ 2 := by nlinarith
        have h1 : 1 ≤ 2 * a ^ 2 - a := by
          have : a + 1 ≤ 2 * a ^ 2 := by nlinarith
          omega
        zify [h0, h1]
        nlinarith
      let φ : ((D.toSimpleGraphStrict.induce (P0 : Set V)).toDigraph).Iso
          D.toSimpleGraphStrict.toDigraph :=
        { toEquiv :=
            { toFun := Subtype.val
              invFun := fun v ↦ ⟨v, by rw [hP0]; exact Finset.mem_univ v⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := by intro _ _; rfl }
      have hconn_full : ((2 * a ^ 2 - a - 1 : ℕ) : ℕ∞) <
          D.toSimpleGraphStrict.vertexConnectivity := by
        rw [← SimpleGraph.vertexStrongConnectivity_toDigraph,
          ← vertexStrongConnectivity_eq_of_iso φ]
        exact hconn_ind
      have hα_le_κ : (D.toSimpleGraphStrict.indepNum : ℕ∞) ≤
          D.toSimpleGraphStrict.vertexConnectivity := by
        rw [← Digraph.alphaTwo_def]
        exact le_trans (Nat.cast_le.mpr (hα.trans hB_ge)) hconn_full.le
      have hGham : D.toSimpleGraphStrict.IsHamiltonian :=
        SimpleGraph.isHamiltonian_of_indepNum_le_vertexConnectivity hcard hα_le_κ
      exact (hGham.hasDirectedHamiltonCycle_toDigraph hcard).mono
        (Digraph.toDigraph_le_iff.mpr le_rfl)

end MainHelpers

section MainTheorem

/-- Cubic directed Chvátal–Erdős theorem: for every integer `a ≥ 1`, every finite loopless
`(2 * a ^ 3 + 2)`-vertex-strong digraph `D` with `D.alphaTwo ≤ a` has a directed Hamilton cycle. -/
theorem theorem_1_1_hamiltonian {V : Type*} [Fintype V] {D : Digraph V} {a : ℕ}
    (ha : 1 ≤ a) (hloop : D.IsLoopless)
    (hconn : TauCeti.IsVertexStrong D.AdjHom (2 * a ^ 3 + 2))
    (hα : D.alphaTwo ≤ a) :
    D.HasDirectedHamiltonCycle := by
  classical
  let K : ℕ := 2 * a ^ 3 + 2
  let B : ℕ := 2 * a ^ 2 - a - 1
  have hK_lt_card : K < Fintype.card V := by
    have h1 := (Digraph.isVertexStrong_iff_directedPath.mp hconn).1
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at h1
    exact h1
  have hcard3 : 3 ≤ Fintype.card V := by
    have hK4 : 4 ≤ K := by
      have : 1 ≤ a ^ 3 := one_le_pow₀ ha
      dsimp only [K]; omega
    omega
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, t, P, hP_ne, hP_pw, hP_disj, hcov, ht_ge1, ht_le_a, hsum_α, hS_card, hgood⟩ :=
    exists_decomposition_two_cycle_graph (D := D) (a := a) (B := B) hα
  have ht1 : 1 ≤ t := ht_ge1 hVne
  by_cases ht_eq1 : t = 1
  · subst ht_eq1
    have hS_empty : S = ∅ := by
      rw [← Finset.card_eq_zero]
      have : S.card ≤ (1 - 1) * B := hS_card
      omega
    have hP0_univ : P 0 = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      rcases hcov v with hvS | ⟨i, hvi⟩
      · exact absurd hvS (by simp [hS_empty])
      · simpa [Fin.eq_zero i] using hvi
    exact hamiltonian_of_single_piece ha hcard3 hα hP0_univ (hgood 0)
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨q, Pcov, s, r, hq_le_α, _, hcovS, hend⟩ :=
      exists_pathCoverOn_of_gallaiMilgram D hloop S
    have hq_le_a : q ≤ a := hq_le_α.trans hα
    let Dstar : Digraph (ContractVertex V S q) := contractDigraph D S s r
    have hDstar_loop : Dstar.IsLoopless := isLoopless_contractDigraph D S s r
    have hDstar_strong : TauCeti.IsVertexStrong Dstar.AdjHom (K - S.card) :=
      isVertexStrong_contractDigraph hcovS hend hconn
    let π : Equiv.Perm (Fin t) :=
      Tuple.sortDesc (fun i : Fin t ↦ (D.induce (P i : Set V)).alphaTwo)
    let P' : Fin t → Finset V := fun i ↦ P (π i)
    let ν : Fin t → ℕ := fun i ↦ (D.induce (P' i : Set V)).alphaTwo
    have hν_anti : Antitone ν :=
      Tuple.antitone_sortDesc (fun i : Fin t ↦ (D.induce (P i : Set V)).alphaTwo)
    have hP'_ne : ∀ i : Fin t, (P' i).Nonempty := fun i ↦ hP_ne (π i)
    have hP'_disj : ∀ i : Fin t, Disjoint (P' i) S := fun i ↦ hP_disj (π i)
    have hP'_pw : Pairwise fun i j ↦ Disjoint (P' i) (P' j) := fun i j hij ↦
      hP_pw (fun h ↦ hij (π.injective h))
    have hν_pos : ∀ i : Fin t, 1 ≤ ν i := fun i ↦ by
      obtain ⟨v, hv⟩ := hP'_ne i
      have : Nonempty {x : V // x ∈ (P' i : Set V)} := ⟨⟨v, hv⟩⟩
      exact Digraph.alphaTwo_pos (D.induce (P' i : Set V))
    have hν_sum : (∑ i : Fin t, ν i) ≤ a := by
      have heq : (∑ i : Fin t, ν i) = ∑ i : Fin t, (D.induce (P i : Set V)).alphaTwo :=
        Equiv.sum_comp π (fun i : Fin t ↦ (D.induce (P i : Set V)).alphaTwo)
      rw [heq]
      exact hsum_α
    let m : ℕ := t + q
    have hm2 : 2 ≤ m := by omega
    have htm : t ≤ m := by omega
    have hm_le : m ≤ t + a := by omega
    let Q : Fin m → Finset (ContractVertex V S q) := fun i ↦
      if hi : i.val < t then
        liftPiece S (P' ⟨i.val, hi⟩) (hP'_disj ⟨i.val, hi⟩) q
      else
        {Sum.inr ⟨i.val - t, by omega⟩}
    let H : ∀ i : Fin m, Digraph (Q i) := fun i ↦
      (Dstar.induce (Q i : Set (ContractVertex V S q))).toSimpleGraphStrict.toDigraph
    have hQ_ne : ∀ i : Fin m, (Q i).Nonempty := by
      intro i
      by_cases hi : i.val < t
      · simp only [Q, hi, ↓reduceDIte]
        obtain ⟨v, hv⟩ := hP'_ne ⟨i.val, hi⟩
        exact ⟨Sum.inl ⟨v, Finset.disjoint_left.mp (hP'_disj ⟨i.val, hi⟩) hv⟩,
          (mem_liftPiece _).mpr ⟨v, hv, rfl⟩⟩
      · simp only [Q, hi, ↓reduceDIte]
        exact Finset.singleton_nonempty _
    have hQ_disj : Pairwise fun i j ↦ Disjoint (Q i) (Q j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro z hzi hzj
      by_cases hi : i.val < t <;> by_cases hj : j.val < t
      · simp only [Q, hi, ↓reduceDIte] at hzi
        simp only [Q, hj, ↓reduceDIte] at hzj
        rcases (mem_liftPiece _).mp hzi with ⟨u, hu, rfl⟩
        rcases (mem_liftPiece _).mp hzj with ⟨v, hv, huv⟩
        have hvu : v = u := (congrArg Subtype.val (Sum.inl.inj huv)).symm
        have hne_idx : (⟨i.val, hi⟩ : Fin t) ≠ ⟨j.val, hj⟩ :=
          fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
        exact Finset.disjoint_left.mp (hP'_pw hne_idx) hu (hvu ▸ hv)
      · simp only [Q, hi, ↓reduceDIte] at hzi
        simp only [Q, hj, ↓reduceDIte, Finset.mem_singleton] at hzj
        rcases (mem_liftPiece _).mp hzi with ⟨u, _, hzu⟩
        rw [hzj] at hzu
        exact Sum.inl_ne_inr hzu.symm
      · simp only [Q, hi, ↓reduceDIte, Finset.mem_singleton] at hzi
        simp only [Q, hj, ↓reduceDIte] at hzj
        rcases (mem_liftPiece _).mp hzj with ⟨v, _, hzv⟩
        rw [hzi] at hzv
        exact Sum.inl_ne_inr hzv.symm
      · simp only [Q, hi, ↓reduceDIte, Finset.mem_singleton] at hzi
        simp only [Q, hj, ↓reduceDIte, Finset.mem_singleton] at hzj
        have heq := Sum.inr.inj (hzi.symm.trans hzj)
        have hval : i.val - t = j.val - t := congrArg Fin.val heq
        exact hij (Fin.ext (by omega))
    have hQ_cover : ∀ z : ContractVertex V S q, ∃ i : Fin m, z ∈ Q i := by
      rintro (⟨v, hvS⟩ | j)
      · rcases hcov v with hmemS | ⟨k, hvk⟩
        · exact absurd hmemS hvS
        · let idx : Fin t := π.symm k
          have hvidx : v ∈ P' idx := by simp only [P', idx, Equiv.apply_symm_apply]; exact hvk
          refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt htm⟩, ?_⟩
          simp only [Q, idx.isLt, ↓reduceDIte]
          exact (mem_liftPiece _).mpr ⟨v, hvidx, rfl⟩
      · refine ⟨⟨t + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (t + j.val < t) := by omega
        simp only [Q, hnot, ↓reduceDIte, Finset.mem_singleton]
        congr 1
        exact Fin.ext (by dsimp; omega)
    have hH_iso_lt : ∀ (i : Fin m) (hi : i.val < t),
        (H i).Iso (D.toSimpleGraphStrict.induce (P' ⟨i.val, hi⟩ : Set V)).toDigraph := by
      intro i hi
      have hQi : Q i = liftPiece S (P' ⟨i.val, hi⟩) (hP'_disj ⟨i.val, hi⟩) q := by
        simp only [Q, hi, ↓reduceDIte]
      dsimp only [H, Dstar]
      rw [hQi]
      exact liftPieceIso hloop S (P' ⟨i.val, hi⟩) (hP'_disj ⟨i.val, hi⟩) s r
    have hH_alpha_lt : ∀ (i : Fin m) (hi : i.val < t), (H i).alphaTwo = ν ⟨i.val, hi⟩ := by
      intro i hi
      rw [(hH_iso_lt i hi).alphaTwo_eq, Digraph.alphaTwo_toDigraph, ← Digraph.alphaTwo_induce]
    have hH_alpha_ge : ∀ (i : Fin m), t ≤ i.val → (H i).alphaTwo = 1 := by
      intro i hi
      have hnot : ¬ i.val < t := by omega
      have hQi : Q i = {Sum.inr ⟨i.val - t, by omega⟩} := by
        simp only [Q, hnot, ↓reduceDIte]
      have hsub : Subsingleton (Q i : Set (ContractVertex V S q)) := by
        constructor
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Finset.mem_coe, hQi, Finset.mem_singleton] at ha hb
        exact Subtype.ext (ha.trans hb.symm)
      have hne : Nonempty (Q i : Set (ContractVertex V S q)) := by
        obtain ⟨z, hz⟩ := hQ_ne i
        exact ⟨⟨z, hz⟩⟩
      exact alphaTwo_eq_one_of_subsingleton (H i)
    have hH_anti : Antitone fun i : Fin m ↦ (H i).alphaTwo := by
      intro i j hij
      dsimp only
      by_cases hj : j.val < t
      · have hi : i.val < t := lt_of_le_of_lt hij hj
        rw [hH_alpha_lt i hi, hH_alpha_lt j hj]
        exact hν_anti (show (⟨i.val, hi⟩ : Fin t) ≤ ⟨j.val, hj⟩ from hij)
      · rw [hH_alpha_ge j (by omega)]
        obtain ⟨z, hz⟩ := hQ_ne i
        have : Nonempty (Q i : Set (ContractVertex V S q)) := ⟨⟨z, hz⟩⟩
        exact Digraph.alphaTwo_pos (H i)
    have hH_sing : ∀ i : Fin m, t ≤ i.val → (Q i).card = 1 := by
      intro i hi
      have hnot : ¬ i.val < t := by omega
      simp [Q, hnot]
    have hH_conn : ∀ i : Fin m,
        (H i).toSimpleGraphStrict = ⊤ ∨
          (((2 * m - 3) * (H i).alphaTwo : ℕ) : ℕ∞) <
            TauCeti.vertexStrongConnectivity (H i).AdjHom := by
      intro i
      by_cases hi : i.val < t
      · let idx : Fin t := ⟨i.val, hi⟩
        have hφ := hH_iso_lt i hi
        rcases hgood (π idx) with htop | hκ
        · left
          rw [toSimpleGraphStrict_eq_top_iff_of_iso hφ, SimpleGraph.toSimpleGraphStrict_toDigraph]
          exact htop
        · right
          rw [hH_alpha_lt i hi, vertexStrongConnectivity_eq_of_iso hφ]
          have hν_le : ν idx + t ≤ a + 1 := by
            have h1 : ν idx + ∑ k ∈ Finset.univ.erase idx, 1 ≤ ∑ k : Fin t, ν k := by
              rw [← Finset.add_sum_erase Finset.univ ν (Finset.mem_univ idx)]
              exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ hν_pos k) _
            have h2 : ∑ _ ∈ Finset.univ.erase idx, 1 = t - 1 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ idx)]
            omega
          have hmul_le : (2 * m - 3) * ν idx ≤ B :=
            cond_iii_arith ht2 ht_le_a hm2 hm_le hν_le
          exact lt_of_le_of_lt (Nat.cast_le.mpr hmul_le) hκ
      · left
        have hQi : Q i = {Sum.inr ⟨i.val - t, by omega⟩} := by
          simp only [Q, hi, ↓reduceDIte]
        have hsub : Subsingleton (Q i : Set (ContractVertex V S q)) := by
          constructor
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          simp only [Finset.mem_coe, hQi, Finset.mem_singleton] at ha hb
          exact Subtype.ext (ha.trans hb.symm)
        exact toSimpleGraphStrict_eq_top_of_subsingleton (H i)
    have hDstar_ne : Nonempty (ContractVertex V S q) := by
      obtain ⟨z, _⟩ := hQ_ne ⟨0, by omega⟩
      exact ⟨z⟩
    have hDstar_conn :
        ((2 * ∑ i : Fin t,
            ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt htm⟩).alphaTwo + 1) +
            (m - t) : ℕ) : ℕ∞) <
          TauCeti.vertexStrongConnectivity Dstar.AdjHom := by
      have hκ_ge : ((K - S.card : ℕ) : ℕ∞) ≤ TauCeti.vertexStrongConnectivity Dstar.AdjHom :=
        (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity (K - S.card)).mp hDstar_strong
      refine lt_of_lt_of_le ?_ hκ_ge
      rw [Nat.cast_lt]
      have hsum_eq :
          (∑ i : Fin t,
              ((m - 2 - i.val) * (H ⟨i.val, lt_of_lt_of_le i.isLt htm⟩).alphaTwo + 1)) =
            ∑ i : Fin t, ((t + q - 2 - i.val) * ν i + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hH_alpha_lt ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ i.isLt]
      rw [hsum_eq]
      have hmt : m - t = q := by omega
      rw [hmt]
      have harith := cond_iv_arith ht2 ht_le_a hq_le_a hν_pos hν_sum
      dsimp only [K, B] at hS_card ⊢
      omega
    have hDstar_ham : Dstar.HasDirectedHamiltonCycle :=
      lemma_2_1_jackson_linking hDstar_loop hm2 htm Q hQ_ne hQ_disj hQ_cover H
        (fun i ↦ SimpleGraph.isLoopless_toDigraph _)
        (fun i ↦ SimpleGraph.isSymmetric_toDigraph _)
        (fun i ↦ Digraph.toDigraph_le_iff.mpr le_rfl)
        hH_anti hH_sing hH_conn hDstar_conn
    exact hasDirectedHamiltonCycle_of_contractDigraph hcovS hend hDstar_ham

/-- For every integer `a ≥ 1`, `2 * a ^ 3 + 2` is a Hamiltonicity connectivity threshold for
digraphs with `alphaTwo ≤ a`. -/
theorem theorem_1_1_threshold {a : ℕ} (ha : 1 ≤ a) :
    IsHamiltonConnectivityThreshold a (2 * a ^ 3 + 2) :=
  isHamiltonConnectivityThreshold_iff.mpr fun _ hloop hconn hα ↦
    theorem_1_1_hamiltonian ha hloop hconn hα

/-- Main polynomial bound on `f2`: for every integer `a ≥ 1`, `f2 a ≤ 2 * a ^ 3 + 2`. -/
theorem theorem_1_1_f2_le {a : ℕ} (ha : 1 ≤ a) :
    f2 a ≤ 2 * a ^ 3 + 2 :=
  f2_le_of_isHamiltonConnectivityThreshold (theorem_1_1_threshold ha)

end MainTheorem

section NonVacuityWitnesses

/-- Unconditional non-vacuity witness for `theorem_1_1_hamiltonian` at `a = 1`: the complete
loopless digraph on `Fin 5` is loopless, `4`-vertex-strong, satisfies `alphaTwo ≤ 1`, and has a
directed Hamilton cycle. -/
theorem witness_theorem_1_1_a1 :
    ((⊤ : Digraph (Fin 5)).loopless).IsLoopless ∧
    TauCeti.IsVertexStrong ((⊤ : Digraph (Fin 5)).loopless).AdjHom (2 * 1 ^ 3 + 2) ∧
    ((⊤ : Digraph (Fin 5)).loopless).alphaTwo ≤ 1 ∧
    ((⊤ : Digraph (Fin 5)).loopless).HasDirectedHamiltonCycle := by
  have hloop : ((⊤ : Digraph (Fin 5)).loopless).IsLoopless := Digraph.isLoopless_loopless _
  have hconn : TauCeti.IsVertexStrong ((⊤ : Digraph (Fin 5)).loopless).AdjHom (2 * 1 ^ 3 + 2) := by
    rw [Digraph.isVertexStrong_iff_directedPath]
    refine ⟨?_, ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    · intro X _ s hs t ht
      by_cases hst : s = t
      · subst hst
        refine ⟨[s], ?_, by simp [hs]⟩
        rw [Digraph.isDirectedPathFromTo_iff]
        exact ⟨Digraph.isDirectedPath_singleton _ s, rfl, rfl⟩
      · refine ⟨[s, t], ?_, ?_⟩
        · rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
          refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
          · simp [hst]
          · simp [Digraph.loopless_adj, hst]
        · intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> assumption
  have hα : ((⊤ : Digraph (Fin 5)).loopless).alphaTwo ≤ 1 := by
    rw [← SimpleGraph.toDigraph_top_eq_loopless_top, Digraph.alphaTwo_toDigraph]
    obtain ⟨I, hI⟩ := (⊤ : SimpleGraph (Fin 5)).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    exact hI.isIndepSet hx hy hxy hxy
  exact ⟨hloop, hconn, hα, theorem_1_1_hamiltonian (a := 1) le_rfl hloop hconn hα⟩

/-- Unconditional non-complete non-vacuity witness for `theorem_1_1_hamiltonian` at `a = 2`: the
bidirected complete graph `K_20` minus the edge `{0, 1}` is not complete symmetric, is loopless,
is `18`-vertex-strong, has `alphaTwo = 2`, and has a directed Hamilton cycle. -/
theorem witness_theorem_1_1_a2_noncomplete :
    let G : SimpleGraph (Fin 20) := (⊤ : SimpleGraph (Fin 20)).deleteEdges {s(0, 1)}
    let D : Digraph (Fin 20) := G.toDigraph
    D.toSimpleGraphStrict ≠ ⊤ ∧
    D.IsLoopless ∧
    TauCeti.IsVertexStrong D.AdjHom (2 * 2 ^ 3 + 2) ∧
    D.alphaTwo = 2 ∧
    D.HasDirectedHamiltonCycle := by
  intro G D
  have hnot_top : D.toSimpleGraphStrict ≠ ⊤ := by
    intro htop
    rw [SimpleGraph.toSimpleGraphStrict_toDigraph] at htop
    have hadj : G.Adj 0 1 := by rw [htop]; decide
    have hnot : ¬ G.Adj 0 1 := by
      simp [G, SimpleGraph.deleteEdges_adj]
    exact hnot hadj
  have hloop : D.IsLoopless := SimpleGraph.isLoopless_toDigraph G
  have hconn : TauCeti.IsVertexStrong D.AdjHom (2 * 2 ^ 3 + 2) := by
    rw [Digraph.isVertexStrong_iff_directedPath]
    refine ⟨?_, ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    · intro X hX u hu v hv
      by_cases huv : u = v
      · subst huv
        refine ⟨[u], ?_, by simp [hu]⟩
        rw [Digraph.isDirectedPathFromTo_iff]
        exact ⟨Digraph.isDirectedPath_singleton _ u, rfl, rfl⟩
      · by_cases hadj : G.Adj u v
        · refine ⟨[u, v], ?_, ?_⟩
          · rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
            refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
            · simp [huv]
            · simp [D, SimpleGraph.toDigraph_adj, hadj]
          · intro w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> assumption
        · have hcard_lt : (X ∪ ({u, v} : Finset (Fin 20))).card < Fintype.card (Fin 20) := by
            have h1 : (X ∪ ({u, v} : Finset (Fin 20))).card ≤ X.card + ({u, v} : Finset _).card :=
              Finset.card_union_le _ _
            have h2 : ({u, v} : Finset (Fin 20)).card ≤ 2 := Finset.card_le_two
            rw [Fintype.card_fin]
            omega
          have hne_compl : (Finset.univ \ (X ∪ {u, v})).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : (Finset.univ : Finset (Fin 20)) ⊆ X ∪ {u, v} :=
              Finset.sdiff_eq_empty_iff_subset.mp hemp
            have := Finset.card_le_card hsub
            rw [Finset.card_univ] at this
            omega
          obtain ⟨w, hw⟩ := hne_compl
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          obtain ⟨hwX, hwu, hwv⟩ := hw
          have hpair : s(u, v) = s((0 : Fin 20), 1) := by
            simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
              not_and, not_not] at hadj
            exact hadj huv
          have hw01 : w ≠ 0 ∧ w ≠ 1 := by
            have hmem0 : (0 : Fin 20) ∈ s(u, v) := by rw [hpair]; simp
            have hmem1 : (1 : Fin 20) ∈ s(u, v) := by rw [hpair]; simp
            rw [Sym2.mem_iff] at hmem0 hmem1
            constructor <;> intro h <;> subst h
            · rcases hmem0 with h0 | h0
              · exact hwu h0
              · exact hwv h0
            · rcases hmem1 with h1 | h1
              · exact hwu h1
              · exact hwv h1
          have hadj_uw : G.Adj u w := by
            simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
            refine ⟨Ne.symm hwu, fun h ↦ ?_⟩
            have hmem : w ∈ s((0 : Fin 20), 1) := h ▸ (Sym2.mem_iff.mpr (Or.inr rfl))
            rw [Sym2.mem_iff] at hmem
            rcases hmem with rfl | rfl
            · exact hw01.1 rfl
            · exact hw01.2 rfl
          have hadj_wv : G.Adj w v := by
            simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
            refine ⟨hwv, fun h ↦ ?_⟩
            have hmem : w ∈ s((0 : Fin 20), 1) := h ▸ (Sym2.mem_iff.mpr (Or.inl rfl))
            rw [Sym2.mem_iff] at hmem
            rcases hmem with rfl | rfl
            · exact hw01.1 rfl
            · exact hw01.2 rfl
          refine ⟨[u, w, v], ?_, ?_⟩
          · rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
            refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
            · simp [Ne.symm hwu, huv, hwv]
            · simp [D, SimpleGraph.toDigraph_adj, hadj_uw, hadj_wv]
          · intro z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
  have hα : D.alphaTwo = 2 := by
    rw [Digraph.alphaTwo_toDigraph]
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      rw [← hI.card_eq]
      by_cases hle1 : I.card ≤ 1
      · omega
      · have hsub : I ⊆ ({0, 1} : Finset (Fin 20)) := by
          intro x hx
          have hex : ∃ y ∈ I, y ≠ x := by
            have hgt : 1 < I.card := by omega
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
            by_cases hax : a = x
            · exact ⟨b, hb, fun h ↦ hab (hax.trans h.symm)⟩
            · exact ⟨a, ha, hax⟩
          obtain ⟨y, hy, hyx⟩ := hex
          have hnot : ¬ G.Adj x y := hI.isIndepSet hx hy (Ne.symm hyx)
          simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
            not_and, not_not] at hnot
          have hpair : s(x, y) = s((0 : Fin 20), 1) := hnot (Ne.symm hyx)
          have hmem : x ∈ s((0 : Fin 20), 1) := hpair ▸ (Sym2.mem_iff.mpr (Or.inl rfl))
          rw [Sym2.mem_iff] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hmem
        exact (Finset.card_le_card hsub).trans (by decide)
    · have hindep : G.IsIndepSet (({(0 : Fin 20), 1} : Finset (Fin 20)) : Set (Fin 20)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
          not_and, not_not]
        intro _
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hxy rfl).elim
      have hcard2 : ({(0 : Fin 20), 1} : Finset (Fin 20)).card = 2 := by decide
      rw [← hcard2]
      exact hindep.card_le_indepNum
  have hham : D.HasDirectedHamiltonCycle :=
    theorem_1_1_hamiltonian (a := 2) (by decide) hloop hconn (le_of_eq hα)
  exact ⟨hnot_top, hloop, hconn, hα, hham⟩

end NonVacuityWitnesses

end Papers.arxiv_2606_08401
