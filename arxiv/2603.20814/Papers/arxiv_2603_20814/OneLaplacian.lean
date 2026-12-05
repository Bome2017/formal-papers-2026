module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wankai He, Chengjie Yu, "Faber-Krahn
   inequalities for first Dirichlet eigenvalues of combinatorial $p$-Laplacian on graphs with
   boundary", arXiv:2603.20814, https://arxiv.org/abs/2603.20814. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.DirichletPLaplacian
public import PaperLib.Combinatorics.SpectralGraph.DirichletPSpectrum
public import Papers.arxiv_2603_20814.Tadpole
public import Papers.arxiv_2603_20814.TadpoleSpectrum

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Faber-Krahn Inequalities for the Combinatorial `1`-Laplacian (`p = 1`)

This module formalizes the `p = 1` Faber-Krahn inequalities and rigidity characterizations from
`arXiv:2603.20814` using standard Lean axioms:

1. `thm_FK_1_counterexample` (boundary-nonemptiness erratum witness): the cycle graph
   `cycleGraph n` (`n ≥ 4`) is connected with `n` edges and empty Dirichlet boundary, giving
   `dirichletPEigenvalue 1 = 0 < 1 / (n - 1)` when the boundary-nonemptiness hypothesis is omitted
   from `Theorem \ref{thm-FK-1}`.
2. `thm_FK_1` (sharp repaired `Theorem \ref{thm-FK-1}`): for a finite connected graph `G` with
   nonempty Dirichlet boundary and `n ≥ 4` edges, `1 / (n - 1) ≤ G.dirichletPEigenvalue 1`, with
   equality if and only if `G` is isomorphic to `tadpoleGraph n i` for some `3 ≤ i < n`.
3. `thm_FK_1_vertices`: for a finite connected graph `G` with nonempty Dirichlet boundary on
   `n ≥ 4` vertices, `1 / (n - 1) ≤ G.dirichletPEigenvalue 1`, with equality if and only if
   `G.dirichletBoundary.card = 1`.
-/

public section

namespace Papers.arxiv_2603_20814

open SimpleGraph

/-! ### 1. Cycle Graph Counterexample (`p = 1`) -/

section CycleCounterexample

private lemma cycleGraph_degree_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma cycleGraph_card_edgeFinset {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  have hsum := (cycleGraph n).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin n, (cycleGraph n).degree v = 2 * n := by
    calc ∑ v : Fin n, (cycleGraph n).degree v
        = ∑ _v : Fin n, 2 := Finset.sum_congr rfl fun v _ ↦ cycleGraph_degree_two hn v
      _ = 2 * n := by simp [mul_comm]
  omega

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has first unweighted Dirichlet `1`-eigenvalue
equal to `0`. -/
theorem dirichletPEigenvalue_one_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).dirichletPEigenvalue 1 = 0 := by
  classical
  have hInt_univ : (cycleGraph n).dirichletInterior = Finset.univ := by
    ext v
    simp only [mem_dirichletInterior_iff, isPendant_iff, Finset.mem_univ, iff_true]
    have hdeg := cycleGraph_degree_two hn v
    omega
  have hcut0 : (cycleGraph n).edgeCutCount Finset.univ = 0 := by
    rw [edgeCutCount_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hmem
    simp at hmem
  have hle : (cycleGraph n).dirichletCheeger ≤ 0 := by
    have h := (cycleGraph n).dirichletCheeger_le (U := Finset.univ)
      (by
        rw [Finset.univ_nonempty_iff]
        exact ⟨⟨0, by omega⟩⟩)
      (by rw [hInt_univ])
    simpa [hcut0] using h
  have hge : 0 ≤ (cycleGraph n).dirichletCheeger := (cycleGraph n).dirichletCheeger_nonneg
  rw [dirichletPEigenvalue_one_eq_dirichletCheeger]
  exact le_antisymm hle hge

/-- **Boundary-nonemptiness counterexample for un-repaired `Theorem \ref{thm-FK-1}`**: without
the nonempty-boundary hypothesis `G.dirichletBoundary.Nonempty`, `cycleGraph n` (`n ≥ 4`) is
connected and has `n` edges, yet satisfies `(cycleGraph n).dirichletPEigenvalue 1 < 1 / (n - 1)`.
-/
theorem thm_FK_1_counterexample {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).Connected ∧ (cycleGraph n).edgeFinset.card = n ∧
      (cycleGraph n).dirichletPEigenvalue 1 < 1 / ((n : ℝ) - 1) := by
  refine ⟨connected_cycleGraph_of_ge_three (by omega), cycleGraph_card_edgeFinset (by omega), ?_⟩
  rw [dirichletPEigenvalue_one_cycleGraph (by omega)]
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact one_div_pos.mpr hpos

end CycleCounterexample

/-! ### 2. Structural Boundary, Interior, and Cut-Count Helpers -/

section StructuralHelpers

private lemma eq_or_eq_of_forall_degree_one_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hall : ∀ v : V, G.degree v = 1) {b u : V} (hbu : G.Adj b u) :
    ∀ w : V, w = b ∨ w = u := by
  have hb_sing : G.neighborFinset b = {u} :=
    (isPendant_iff.mpr (hall b)).neighborFinset_eq_singleton hbu
  have hu_sing : G.neighborFinset u = {b} :=
    (isPendant_iff.mpr (hall u)).neighborFinset_eq_singleton hbu.symm
  intro w
  obtain ⟨p⟩ := hConn b w
  suffices ∀ {y z : V} (q : G.Walk y z), (y = b ∨ y = u) → (z = b ∨ z = u) from
    this p (Or.inl rfl)
  intro y z q
  induction q with
  | nil => exact id
  | @cons a x _ hax _ ih =>
    intro ha
    apply ih
    rcases ha with rfl | rfl
    · right
      have hx : x ∈ G.neighborFinset a := (mem_neighborFinset G a x).mpr hax
      simpa [hb_sing] using hx
    · left
      have hx : x ∈ G.neighborFinset a := (mem_neighborFinset G a x).mpr hax
      simpa [hu_sing] using hx

private lemma dirichletInterior_nonempty_of_three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hB : G.dirichletBoundary.Nonempty) (h3 : 3 ≤ Fintype.card V) :
    G.dirichletInterior.Nonempty := by
  classical
  by_contra hInt
  rw [Finset.not_nonempty_iff_eq_empty] at hInt
  have hall : ∀ v : V, G.degree v = 1 := fun v ↦ by
    have hvI : v ∉ G.dirichletInterior := by simp [hInt]
    rw [mem_dirichletInterior_iff, not_not, isPendant_iff] at hvI
    exact hvI
  obtain ⟨b, hb⟩ := hB
  obtain ⟨u, hbu, _⟩ := (mem_dirichletBoundary_iff.mp hb).existsUnique_adj
  have hsub : (Finset.univ : Finset V) ⊆ {b, u} := fun w _ ↦ by
    simp [eq_or_eq_of_forall_degree_one_of_connected hConn hall hbu w]
  have hle : Fintype.card V ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private lemma three_le_card_of_four_le_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : 4 ≤ G.edgeFinset.card) :
    3 ≤ Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ _v : V, (Fintype.card V - 1) ≥ 2 * G.edgeFinset.card := by
    calc 2 * G.edgeFinset.card
        = ∑ v : V, G.degree v := hsum.symm
      _ ≤ ∑ _v : V, (Fintype.card V - 1) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hlt := G.degree_lt_card_verts v
          omega
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  by_contra hlt
  have hmul : Fintype.card V * (Fintype.card V - 1) ≤ 2 := by
    rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
      h | h | h <;> rw [h] <;> norm_num
  omega

private lemma one_le_edgeCutCount_of_subset_interior {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hB : G.dirichletBoundary.Nonempty) {U : Finset V} (hUne : U.Nonempty)
    (hUsub : U ⊆ G.dirichletInterior) :
    1 ≤ G.edgeCutCount U := by
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨b, hb⟩ := hB
  have hb_not : b ∉ U := fun hbU ↦
    Finset.disjoint_left.mp (disjoint_dirichletBoundary_dirichletInterior G) hb (hUsub hbU)
  obtain ⟨w⟩ := hConn u b
  have hstep : ∀ {x y : V} (q : G.Walk x y), x ∈ U → y ∉ U →
      ∃ a b' : V, a ∈ U ∧ b' ∉ U ∧ G.Adj a b' := by
    intro x y q
    induction q with
    | nil => exact fun hx hy ↦ False.elim (hy hx)
    | @cons x a y hxa q' ih =>
      intro hx hy
      by_cases ha : a ∈ U
      · exact ih ha hy
      · exact ⟨x, a, hx, ha, hxa⟩
  obtain ⟨a, b', ha, hb', hadj⟩ := hstep w hu hb_not
  rw [G.edgeCutCount_eq_card_filter, Finset.one_le_card]
  exact ⟨(a, b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb', hadj⟩⟩

private lemma edgeCutCount_dirichletInterior_le_one_of_card_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hB : G.dirichletBoundary.card = 1) :
    G.edgeCutCount G.dirichletInterior ≤ 1 := by
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hB
  have hb_pend : G.IsPendant b := mem_dirichletBoundary_iff.mp (by rw [hb_eq]; simp)
  obtain ⟨u, hbu, huniq⟩ := hb_pend.existsUnique_adj
  rw [G.edgeCutCount_eq_card_filter]
  have hsub : (Finset.univ.filter fun p : V × V ↦
      p.1 ∈ G.dirichletInterior ∧ p.2 ∉ G.dirichletInterior ∧ G.Adj p.1 p.2) ⊆ {(u, b)} := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hyB : y ∈ G.dirichletBoundary := by
      have h2 := hp.2.1
      rw [mem_dirichletInterior_iff, not_not, ← mem_dirichletBoundary_iff] at h2
      exact h2
    rw [hb_eq, Finset.mem_singleton] at hyB
    subst hyB
    have hx : x = u := huniq x hp.2.2.symm
    simp [hx]
  exact (Finset.card_le_card hsub).trans (by simp)

end StructuralHelpers

/-! ### 3. Vertex-Count Sharp Faber-Krahn Inequality (`p = 1`) -/

section VertexEquality

/-- **Vertex-count Faber-Krahn inequality and rigidity for `p = 1`**: for a finite connected graph
`G` with nonempty Dirichlet boundary on `n ≥ 4` vertices,
`1 / (n - 1) ≤ G.dirichletPEigenvalue 1`, and equality holds if and only if `G` has a unique
boundary vertex (`G.dirichletBoundary.card = 1`).
-/
theorem thm_FK_1_vertices {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcard : Fintype.card V = n) :
    1 / ((n : ℝ) - 1) ≤ G.dirichletPEigenvalue 1 ∧
      (G.dirichletPEigenvalue 1 = 1 / ((n : ℝ) - 1) ↔ G.dirichletBoundary.card = 1) := by
  classical
  have hInt : G.dirichletInterior.Nonempty :=
    dirichletInterior_nonempty_of_three_le_card hConn hB (by omega)
  have hpart := card_dirichletBoundary_add_card_dirichletInterior G
  rw [hcard] at hpart
  have hB_pos : 1 ≤ G.dirichletBoundary.card := Finset.card_pos.mpr hB
  have hInt_le : G.dirichletInterior.card ≤ n - 1 := by omega
  have hlb : 1 / ((n : ℝ) - 1) ≤ G.dirichletPEigenvalue 1 := by
    rw [G.dirichletPEigenvalue_one_eq_dirichletCheeger]
    refine G.le_dirichletCheeger hInt fun U hUne hUsub ↦ ?_
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
    have hU_le_nat : U.card ≤ n - 1 := (Finset.card_le_card hUsub).trans hInt_le
    have hU_le : (U.card : ℝ) ≤ (n : ℝ) - 1 := by
      have : (U.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hU_le_nat
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hcut_ge : (1 : ℝ) ≤ (G.edgeCutCount U : ℝ) := by
      exact_mod_cast one_le_edgeCutCount_of_subset_interior hConn hB hUne hUsub
    exact div_le_div₀ (Nat.cast_nonneg _) hcut_ge hU_pos hU_le
  refine ⟨hlb, ?_⟩
  constructor
  · intro heq
    rw [G.dirichletPEigenvalue_one_eq_dirichletCheeger] at heq
    obtain ⟨U, hUne, hUsub, hUmin⟩ := G.exists_dirichletCheeger_minimizer hInt
    rw [heq] at hUmin
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcut_ge : (1 : ℝ) ≤ (G.edgeCutCount U : ℝ) := by
      exact_mod_cast one_le_edgeCutCount_of_subset_interior hConn hB hUne hUsub
    have hinv : (1 : ℝ) / (U.card : ℝ) ≤ 1 / ((n : ℝ) - 1) := by
      calc (1 : ℝ) / (U.card : ℝ)
          ≤ (G.edgeCutCount U : ℝ) / (U.card : ℝ) := div_le_div_of_nonneg_right hcut_ge hU_pos.le
        _ = 1 / ((n : ℝ) - 1) := hUmin.symm
    have hle_real : (n : ℝ) - 1 ≤ (U.card : ℝ) :=
      (one_div_le_one_div hU_pos hn1_pos).mp hinv
    have hle_nat : n - 1 ≤ U.card := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega)] at hle_real
      exact_mod_cast hle_real
    have hcard_le := Finset.card_le_card hUsub
    omega
  · intro hB1
    have hInt_card : G.dirichletInterior.card = n - 1 := by omega
    have hcut_le : (G.edgeCutCount G.dirichletInterior : ℝ) ≤ 1 := by
      exact_mod_cast edgeCutCount_dirichletInterior_le_one_of_card_eq_one hB1
    have hub : G.dirichletPEigenvalue 1 ≤ 1 / ((n : ℝ) - 1) := by
      rw [G.dirichletPEigenvalue_one_eq_dirichletCheeger]
      calc G.dirichletCheeger
          ≤ (G.edgeCutCount G.dirichletInterior : ℝ) / (G.dirichletInterior.card : ℝ) :=
            G.dirichletCheeger_le hInt (Finset.Subset.refl _)
        _ ≤ 1 / ((n : ℝ) - 1) := by
            rw [hInt_card, Nat.cast_sub (by omega), Nat.cast_one]
            exact div_le_div_of_nonneg_right hcut_le (by
              have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith)
    exact le_antisymm hub hlb

end VertexEquality

/-! ### 4. Tadpole Reconstruction and Edge-Count Sharp Faber-Krahn Theorem (`p = 1`) -/

section EdgeEquality

private def pathGraphCongr {a b : ℕ} (h : a = b) : pathGraph a ≃g pathGraph b where
  toEquiv := finCongr h
  map_rel_iff' := by
    subst h
    intro u v
    rfl

private def cycleRotIso (i : ℕ) [NeZero i] (c : Fin i) : cycleGraph i ≃g cycleGraph i where
  toEquiv :=
    { toFun := fun x ↦ x + c
      invFun := fun x ↦ x - c
      left_inv := fun x ↦ add_sub_cancel_right x c
      right_inv := fun x ↦ sub_add_cancel x c }
  map_rel_iff' := by
    intro u v
    change (cycleGraph i).Adj (u + c) (v + c) ↔ (cycleGraph i).Adj u v
    rw [cycleGraph_adj', cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private lemma cycleGraph_adj_iff_nat {i : ℕ} (hi : 3 ≤ i) (a b : Fin i) :
    (cycleGraph i).Adj a b ↔
      (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∨
        ((a.1 = 0 ∧ b.1 = i - 1) ∨ (b.1 = 0 ∧ a.1 = i - 1)) := by
  have : NeZero i := ⟨by omega⟩
  have h1 : (1 : Fin i).1 = 1 := by
    rw [Fin.val_one' i, Nat.mod_eq_of_lt (by omega)]
  have hsub : ∀ x y : Fin i, (x - y).1 = 1 ↔ (y.1 + 1 = x.1 ∨ (x.1 = 0 ∧ y.1 = i - 1)) := by
    intro x y
    have hxy : (x - y).1 = 1 ↔ x = 1 + y := by
      rw [← sub_eq_iff_eq_add, Fin.ext_iff, h1]
    rw [hxy, Fin.ext_iff, Fin.val_add, h1]
    by_cases hy : y.1 = i - 1
    · have hmod : (1 + y.1) % i = 0 := by
        rw [show 1 + y.1 = i by omega, Nat.mod_self]
      rw [hmod]
      omega
    · have hmod : (1 + y.1) % i = y.1 + 1 := by
        rw [Nat.mod_eq_of_lt (show 1 + y.1 < i by have := y.2; omega)]
        omega
      rw [hmod]
      omega
  rw [cycleGraph_adj', hsub a b, hsub b a]
  tauto

private lemma forall_deg_two_of_sum_eq_two_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {I : Finset V} (h2 : ∀ x ∈ I, 2 ≤ G.degree x)
    (hsum : ∑ x ∈ I, G.degree x = 2 * I.card) :
    ∀ x ∈ I, G.degree x = 2 := by
  have hzero : ∑ x ∈ I, (G.degree x - 2) = 0 := by
    have hsplit : (∑ x ∈ I, (G.degree x - 2)) + ∑ _x ∈ I, 2 = ∑ x ∈ I, G.degree x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have := h2 x hx
      omega
    simp only [Finset.sum_const, smul_eq_mul] at hsplit
    omega
  intro x hx
  have hterm : G.degree x - 2 = 0 := (Finset.sum_eq_zero_iff.mp hzero) x hx
  have := h2 x hx
  omega

private lemma unique_deg_three_of_sum_eq_two_mul_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (h2 : ∀ x ∈ I, 2 ≤ G.degree x) (hsum : ∑ x ∈ I, G.degree x = 2 * I.card + 1) :
    ∃ m ∈ I, G.degree m = 3 ∧ ∀ x ∈ I, x ≠ m → G.degree x = 2 := by
  classical
  have hone : ∑ x ∈ I, (G.degree x - 2) = 1 := by
    have hsplit : (∑ x ∈ I, (G.degree x - 2)) + ∑ _x ∈ I, 2 = ∑ x ∈ I, G.degree x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have := h2 x hx
      omega
    simp only [Finset.sum_const, smul_eq_mul] at hsplit
    omega
  have hne0 : ∃ m ∈ I, G.degree m - 2 ≠ 0 := by
    by_contra h
    push Not at h
    have hz := Finset.sum_eq_zero h
    omega
  obtain ⟨m, hmI, hm_ne⟩ := hne0
  have hsplit := Finset.add_sum_erase I (fun x ↦ G.degree x - 2) hmI
  rw [hone] at hsplit
  have hm3 : G.degree m = 3 := by
    have := h2 m hmI
    omega
  have hrest0 : ∑ x ∈ I.erase m, (G.degree x - 2) = 0 := by omega
  refine ⟨m, hmI, hm3, fun x hx hxm ↦ ?_⟩
  have hterm : G.degree x - 2 = 0 :=
    (Finset.sum_eq_zero_iff.mp hrest0) x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
  have := h2 x hx
  omega

private lemma walk_isPath_getVert_inj {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) {j k : ℕ} (hj : j ≤ w.length) (hk : k ≤ w.length)
    (heq : w.getVert j = w.getVert k) : j = k := by
  have hlen : w.support.length = w.length + 1 := w.length_support
  have hj' : j < w.support.length := by omega
  have hk' : k < w.support.length := by omega
  have hget : w.support[j]'hj' = w.support[k]'hk' := by
    rw [w.support_getElem_eq_getVert, w.support_getElem_eq_getVert, heq]
  exact (List.Nodup.getElem_inj_iff hw.support_nodup).mp hget

private lemma walk_left_exit {V : Type*} {G : SimpleGraph V} {u v m : V} (T : Set V)
    (w : G.Walk u v) (hu : u ∉ T)
    (hadj_exit : ∀ a b, a ∉ T → b ∈ T → G.Adj a b → a = m) :
    ∀ k ≤ w.length, w.getVert k ∈ T → ∃ j < k, w.getVert j = m
  | 0, _, h0 => False.elim (hu (by simpa using h0))
  | k + 1, hk, hk1 => by
    by_cases hkT : w.getVert k ∈ T
    · obtain ⟨j, hj, hjm⟩ := walk_left_exit T w hu hadj_exit k (by omega) hkT
      exact ⟨j, by omega, hjm⟩
    · exact ⟨k, Nat.lt_succ_self k,
        hadj_exit (w.getVert k) (w.getVert (k + 1)) hkT hk1 (w.adj_getVert_succ (by omega))⟩

private lemma walk_right_exit {V : Type*} {G : SimpleGraph V} {u v m : V} (T : Set V)
    (w : G.Walk u v) (hv : v ∉ T)
    (hadj_exit : ∀ a b, a ∉ T → b ∈ T → G.Adj a b → a = m) :
    ∀ d k : ℕ, k + d = w.length → w.getVert k ∈ T → ∃ j, k < j ∧ j ≤ w.length ∧ w.getVert j = m
  | 0, k, hkd, hkT => by
    have hkl : k = w.length := by omega
    subst hkl
    exact False.elim (hv (by simpa using hkT))
  | d + 1, k, hkd, hkT => by
    by_cases hk1 : w.getVert (k + 1) ∈ T
    · obtain ⟨j, hj1, hj2, hjm⟩ :=
        walk_right_exit T w hv hadj_exit d (k + 1) (by omega) hk1
      exact ⟨j, by omega, hj2, hjm⟩
    · exact ⟨k + 1, Nat.lt_succ_self k, by omega,
        hadj_exit (w.getVert (k + 1)) (w.getVert k) hk1 hkT (w.adj_getVert_succ (by omega)).symm⟩

private lemma iso_tadpole_of_unique_pendant_and_deg_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    {n : ℕ} (hV : Fintype.card V = n) {b m : V} (hbm : b ≠ m)
    (hb : G.degree b = 1) (hm : G.degree m = 3)
    (hother : ∀ x : V, x ≠ b → x ≠ m → G.degree x = 2) :
    ∃ i : ℕ, 3 ≤ i ∧ i < n ∧ Nonempty (G ≃g tadpoleGraph n i) := by
  classical
  let p := (hConn b m).some.toPath
  let w : G.Walk b m := p.1
  have hw : w.IsPath := p.2
  let L : ℕ := w.length
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    have hbm' : b = m := by
      calc b = w.getVert 0 := (w.getVert_zero).symm
        _ = w.getVert L := by rw [hL0]
        _ = m := w.getVert_length
    exact hbm hbm'
  have hnb0 : G.neighborFinset (w.getVert 0) = {w.getVert 1} := by
    rw [w.getVert_zero]
    exact (isPendant_iff.mpr hb).neighborFinset_eq_singleton
      (by simpa [w.getVert_zero] using w.adj_getVert_succ (i := 0) (by omega))
  have hnb_mid : ∀ k : ℕ, 0 < k → k < L →
      G.neighborFinset (w.getVert k) = {w.getVert (k - 1), w.getVert (k + 1)} := by
    intro k hk0 hkL
    have hk_neb : w.getVert k ≠ b := fun h ↦ by
      have := walk_isPath_getVert_inj hw (by omega) (Nat.zero_le L) (h.trans w.getVert_zero.symm)
      omega
    have hk_nem : w.getVert k ≠ m := fun h ↦ by
      have := walk_isPath_getVert_inj hw (by omega) le_rfl (h.trans w.getVert_length.symm)
      omega
    have hk_deg : G.degree (w.getVert k) = 2 := hother (w.getVert k) hk_neb hk_nem
    have hne : w.getVert (k - 1) ≠ w.getVert (k + 1) := fun h ↦ by
      have := walk_isPath_getVert_inj hw (by omega) (by omega) h
      omega
    have hadj1 : G.Adj (w.getVert k) (w.getVert (k - 1)) := by
      have h' := w.adj_getVert_succ (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at h'
      exact h'.symm
    have hadj2 : G.Adj (w.getVert k) (w.getVert (k + 1)) := w.adj_getVert_succ (i := k) hkL
    have hsub : {w.getVert (k - 1), w.getVert (k + 1)} ⊆ G.neighborFinset (w.getVert k) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset G _ _).mpr hadj1
      · exact (mem_neighborFinset G _ _).mpr hadj2
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [card_neighborFinset_eq_degree, hk_deg, Finset.card_pair hne])).symm
  let T : Finset V := (Finset.range L).image w.getVert
  let S : Finset V := Tᶜ
  have hT_card : T.card = L := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range L
    · intro j hj k hk heq
      rw [Finset.coe_range, Set.mem_Iio] at hj hk
      exact walk_isPath_getVert_inj hw (by omega) (by omega) heq
  have hS_card : S.card + L = n := by
    rw [← hT_card, Finset.card_compl, hV]
    have hT_le : T.card ≤ n := by rw [← hV]; exact Finset.card_le_univ T
    omega
  have hmS : m ∈ S := by
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨k, hk, hkm⟩
    rw [Finset.mem_range] at hk
    have := walk_isPath_getVert_inj hw (by omega) le_rfl (hkm.trans w.getVert_length.symm)
    omega
  have hbT : b ∈ T := by
    rw [Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr hL_pos, w.getVert_zero⟩
  have hadj_TS : ∀ k < L, ∀ y ∈ S, G.Adj (w.getVert k) y ↔ k = L - 1 ∧ y = m := by
    intro k hkL y hyS
    constructor
    · intro hadj
      have hy_notT : y ∉ T := Finset.mem_compl.mp hyS
      have hmem_nb : y ∈ G.neighborFinset (w.getVert k) := (mem_neighborFinset G _ _).mpr hadj
      by_cases hk0 : k = 0
      · subst hk0
        rw [hnb0, Finset.mem_singleton] at hmem_nb
        have h1L : 1 = L := by
          by_contra hne
          apply hy_notT
          rw [hmem_nb, Finset.mem_image]
          exact ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
        refine ⟨by omega, ?_⟩
        rw [hmem_nb, h1L, w.getVert_length]
      · rw [hnb_mid k (by omega) hkL, Finset.mem_insert, Finset.mem_singleton] at hmem_nb
        rcases hmem_nb with hprev | hnext
        · exfalso
          apply hy_notT
          rw [hprev, Finset.mem_image]
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · have hk1L : k + 1 = L := by
            by_contra hne
            apply hy_notT
            rw [hnext, Finset.mem_image]
            exact ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
          refine ⟨by omega, ?_⟩
          rw [hnext, hk1L, w.getVert_length]
    · rintro ⟨rfl, rfl⟩
      have hL1 : L - 1 + 1 = L := by omega
      have h := w.adj_getVert_succ (i := L - 1) (by omega)
      rwa [hL1, w.getVert_length] at h
  have hadj_TT : ∀ k₁ < L, ∀ k₂ < L,
      G.Adj (w.getVert k₁) (w.getVert k₂) ↔ k₁ + 1 = k₂ ∨ k₂ + 1 = k₁ := by
    intro k₁ hk1 k₂ hk2
    constructor
    · intro hadj
      have hmem_nb : w.getVert k₂ ∈ G.neighborFinset (w.getVert k₁) :=
        (mem_neighborFinset G _ _).mpr hadj
      by_cases hk0 : k₁ = 0
      · subst hk0
        rw [hnb0, Finset.mem_singleton] at hmem_nb
        have := walk_isPath_getVert_inj hw (by omega) (by omega) hmem_nb
        omega
      · rw [hnb_mid k₁ (by omega) hk1, Finset.mem_insert, Finset.mem_singleton] at hmem_nb
        rcases hmem_nb with hprev | hnext
        · have := walk_isPath_getVert_inj hw (by omega) (by omega) hprev
          omega
        · have := walk_isPath_getVert_inj hw (by omega) (by omega) hnext
          omega
    · rintro (h | h)
      · subst h; exact w.adj_getVert_succ hk1
      · subst h; exact (w.adj_getVert_succ hk2).symm
  let H : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hH_conn : H.Connected := by
    have : Nonempty (S : Set V) := ⟨⟨m, hmS⟩⟩
    refine Connected.mk fun u v ↦ ?_
    let q := (hConn u.1 v.1).some.toPath
    have hu_notT : u.1 ∉ (T : Set V) := Finset.mem_compl.mp u.2
    have hv_notT : v.1 ∉ (T : Set V) := Finset.mem_compl.mp v.2
    have hexit : ∀ a b : V, a ∉ (T : Set V) → b ∈ (T : Set V) → G.Adj a b → a = m := by
      intro a b haT hbT hab
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hbT
      rw [Finset.mem_range] at hk
      have haS : a ∈ S := Finset.mem_compl.mpr haT
      exact ((hadj_TS k hk a haS).mp hab.symm).2
    have hq_mem : ∀ z ∈ q.1.support, z ∈ (S : Set V) := by
      intro z hz
      by_contra hzS
      have hzT : z ∈ (T : Set V) := by simpa [S] using hzS
      obtain ⟨k, hkz, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      rw [← hkz] at hzT
      obtain ⟨j₁, hj₁, hj₁m⟩ := walk_left_exit (T : Set V) q.1 hu_notT hexit k hklen hzT
      obtain ⟨j₂, hj₂, hj₂len, hj₂m⟩ :=
        walk_right_exit (T : Set V) q.1 hv_notT hexit (q.1.length - k) k (by omega) hzT
      have heq := walk_isPath_getVert_inj q.2 (by omega) hj₂len (hj₁m.trans hj₂m.symm)
      omega
    exact ⟨q.1.induce (S : Set V) hq_mem⟩
  have hH_reg : H.IsRegularOfDegree 2 := by
    intro y
    let emb : (S : Set V) ↪ V := Function.Embedding.subtype _
    have himg : (H.neighborFinset y).map emb =
        if y.1 = m then (G.neighborFinset m).erase (w.getVert (L - 1))
        else G.neighborFinset y.1 := by
      split_ifs with hym
      · have hym' : y = ⟨m, hmS⟩ := Subtype.ext hym
        subst hym'
        ext z
        simp only [Finset.mem_map, emb, mem_neighborFinset, Finset.mem_erase, Subtype.exists]
        constructor
        · rintro ⟨z', hz'S, hHadj, rfl⟩
          refine ⟨fun hz_eq ↦ ?_, hHadj⟩
          have hz_eq' : z' = w.getVert (L - 1) := hz_eq
          have hz_inT : w.getVert (L - 1) ∈ T :=
            Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
          exact Finset.mem_compl.mp hz'S (hz_eq' ▸ hz_inT)
        · rintro ⟨hz_ne, hGadj⟩
          have hzS : z ∈ S := by
            by_contra hzS
            have hzT : z ∈ T := by simpa [S] using hzS
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzT
            rw [Finset.mem_range] at hk
            have hkL : k = L - 1 := ((hadj_TS k hk m hmS).mp hGadj.symm).1
            exact hz_ne (by subst hkL; rfl)
          exact ⟨z, hzS, hGadj, rfl⟩
      · ext z
        simp only [Finset.mem_map, emb, mem_neighborFinset, Subtype.exists]
        constructor
        · rintro ⟨z', _, hHadj, rfl⟩
          exact hHadj
        · intro hGadj
          have hzS : z ∈ S := by
            by_contra hzS
            have hzT : z ∈ T := by simpa [S] using hzS
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzT
            rw [Finset.mem_range] at hk
            exact hym ((hadj_TS k hk y.1 y.2).mp hGadj.symm).2
          exact ⟨z, hzS, hGadj, rfl⟩
    have hdeg_eq : H.degree y = ((H.neighborFinset y).map emb).card := by
      rw [Finset.card_map, card_neighborFinset_eq_degree]
    rw [hdeg_eq, himg]
    split_ifs with hym
    · rw [Finset.card_erase_of_mem ((mem_neighborFinset G m _).mpr
          ((hadj_TS (L - 1) (by omega) m hmS).mpr ⟨rfl, rfl⟩).symm),
        card_neighborFinset_eq_degree, hm]
    · have hyb : y.1 ≠ b := fun h ↦ Finset.mem_compl.mp y.2 (h ▸ hbT)
      rw [card_neighborFinset_eq_degree, hother y.1 hyb hym]
  let i : ℕ := Fintype.card (S : Set V)
  have hi_eq : i = S.card := Fintype.card_coe S
  have hin : i < n := by omega
  obtain ⟨hi3, ⟨φ⟩⟩ :=
    nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hH_conn hH_reg
  have : NeZero i := ⟨by omega⟩
  let c : Fin i := ⟨i - 1, by omega⟩ - φ ⟨m, hmS⟩
  let ψ : H ≃g cycleGraph i := φ.trans (cycleRotIso i c)
  have hψm : ψ ⟨m, hmS⟩ = ⟨i - 1, by omega⟩ := by
    change (cycleRotIso i c) (φ ⟨m, hmS⟩) = ⟨i - 1, by omega⟩
    change φ ⟨m, hmS⟩ + c = ⟨i - 1, by omega⟩
    dsimp only [c]
    rw [add_comm, sub_add_cancel]
  have hψm_iff : ∀ y : (S : Set V), (ψ y).1 = i - 1 ↔ y.1 = m := fun y ↦ by
    have h1 : (ψ y).1 = i - 1 ↔ ψ y = ⟨i - 1, by omega⟩ := by
      rw [Fin.ext_iff]
    rw [h1, ← hψm, ψ.apply_eq_iff_eq, Subtype.ext_iff]
  let f : Fin n → V := fun x ↦
    if hx : x.1 < i then (ψ.symm ⟨x.1, hx⟩).1 else w.getVert (n - 1 - x.1)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x.1 < i <;> by_cases hy : y.1 < i
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have heq := ψ.symm.injective (Subtype.ext hxy)
      exact Fin.ext (Fin.mk.inj heq)
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exfalso
      apply Finset.mem_compl.mp (ψ.symm ⟨x.1, hx⟩).2
      rw [hxy]
      exact Finset.mem_image.mpr ⟨n - 1 - y.1, Finset.mem_range.mpr (by omega), rfl⟩
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      exfalso
      apply Finset.mem_compl.mp (ψ.symm ⟨y.1, hy⟩).2
      rw [← hxy]
      exact Finset.mem_image.mpr ⟨n - 1 - x.1, Finset.mem_range.mpr (by omega), rfl⟩
    · simp only [f, hx, hy, ↓reduceDIte] at hxy
      have heq := walk_isPath_getVert_inj hw (by omega) (by omega) hxy
      exact Fin.ext (by omega)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hV]⟩
  have hmap : ∀ x y : Fin n, (tadpoleGraph n i).Adj x y ↔ G.Adj (f x) (f y) := by
    intro x y
    by_cases hx : x.1 < i <;> by_cases hy : y.1 < i
    · simp only [f, hx, hy, ↓reduceDIte]
      have hH_iff : G.Adj (ψ.symm ⟨x.1, hx⟩).1 (ψ.symm ⟨y.1, hy⟩).1 ↔
          (cycleGraph i).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        change H.Adj (ψ.symm ⟨x.1, hx⟩) (ψ.symm ⟨y.1, hy⟩) ↔ _
        exact ψ.symm.map_rel_iff
      rw [hH_iff, cycleGraph_adj_iff_nat hi3, tadpoleGraph_adj]
      dsimp only
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨hi3, hin, h⟩
    · simp only [f, hx, hy, ↓reduceDIte]
      rw [G.adj_comm, hadj_TS (n - 1 - y.1) (by omega) _ (ψ.symm ⟨x.1, hx⟩).2]
      have hx_iff : (ψ.symm ⟨x.1, hx⟩).1 = m ↔ x.1 = i - 1 := by
        have h := hψm_iff (ψ.symm ⟨x.1, hx⟩)
        simpa [ψ.apply_symm_apply] using h.symm
      rw [hx_iff, tadpoleGraph_adj]
      omega
    · simp only [f, hx, hy, ↓reduceDIte]
      rw [hadj_TS (n - 1 - x.1) (by omega) _ (ψ.symm ⟨y.1, hy⟩).2]
      have hy_iff : (ψ.symm ⟨y.1, hy⟩).1 = m ↔ y.1 = i - 1 := by
        have h := hψm_iff (ψ.symm ⟨y.1, hy⟩)
        simpa [ψ.apply_symm_apply] using h.symm
      rw [hy_iff, tadpoleGraph_adj]
      omega
    · simp only [f, hx, hy, ↓reduceDIte]
      rw [hadj_TT (n - 1 - x.1) (by omega) (n - 1 - y.1) (by omega), tadpoleGraph_adj]
      omega
  let iso : tadpoleGraph n i ≃g G :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := by
        intro x y
        exact (hmap x y).symm }
  exact ⟨i, hi3, hin, ⟨iso.symm⟩⟩

/-- **Sharp repaired `Theorem \ref{thm-FK-1}`**: for any finite connected graph `G` with nonempty
Dirichlet boundary and `n ≥ 4` edges, `1 / (n - 1) ≤ G.dirichletPEigenvalue 1`, and equality
holds if and only if `G` is isomorphic to `tadpoleGraph n i` for some `3 ≤ i < n`. -/
theorem thm_FK_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcard : G.edgeFinset.card = n) :
    1 / ((n : ℝ) - 1) ≤ G.dirichletPEigenvalue 1 ∧
      (G.dirichletPEigenvalue 1 = 1 / ((n : ℝ) - 1) ↔
        ∃ i : ℕ, 3 ≤ i ∧ i < n ∧ Nonempty (G ≃g tadpoleGraph n i)) := by
  classical
  have hV3 : 3 ≤ Fintype.card V := three_le_card_of_four_le_edgeFinset (G := G) (by omega)
  have hInt : G.dirichletInterior.Nonempty :=
    dirichletInterior_nonempty_of_three_le_card hConn hB hV3
  have hdeg_ge : ∀ x ∈ G.dirichletInterior, 2 ≤ G.degree x := fun x hx ↦
    G.two_le_degree_of_mem_dirichletInterior hConn (by omega) hx
  have hdeg_sum := G.two_mul_card_edgeFinset_sub_boundary
  rw [hcard] at hdeg_sum
  have hB_pos : 1 ≤ G.dirichletBoundary.card := Finset.card_pos.mpr hB
  have hsum_U_le : ∀ {U : Finset V}, U ⊆ G.dirichletInterior → 2 * U.card ≤ 2 * n - 1 := by
    intro U hUsub
    calc 2 * U.card
        = ∑ _x ∈ U, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ U, G.degree x := Finset.sum_le_sum fun x hx ↦ hdeg_ge x (hUsub hx)
      _ ≤ ∑ x ∈ G.dirichletInterior, G.degree x :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ ↦ Nat.zero_le _
      _ = 2 * n - G.dirichletBoundary.card := hdeg_sum
      _ ≤ 2 * n - 1 := Nat.sub_le_sub_left hB_pos (2 * n)
  have hlb : 1 / ((n : ℝ) - 1) ≤ G.dirichletPEigenvalue 1 := by
    rw [G.dirichletPEigenvalue_one_eq_dirichletCheeger]
    refine G.le_dirichletCheeger hInt fun U hUne hUsub ↦ ?_
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
    have hU_le_nat : U.card ≤ n - 1 := by
      have := hsum_U_le hUsub
      omega
    have hU_le : (U.card : ℝ) ≤ (n : ℝ) - 1 := by
      have : (U.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hU_le_nat
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hcut_ge : (1 : ℝ) ≤ (G.edgeCutCount U : ℝ) := by
      exact_mod_cast one_le_edgeCutCount_of_subset_interior hConn hB hUne hUsub
    exact div_le_div₀ (Nat.cast_nonneg _) hcut_ge hU_pos hU_le
  refine ⟨hlb, ?_⟩
  constructor
  · intro heq
    rw [G.dirichletPEigenvalue_one_eq_dirichletCheeger] at heq
    obtain ⟨U, hUne, hUsub, hUmin⟩ := G.exists_dirichletCheeger_minimizer hInt
    rw [heq] at hUmin
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hcut_ge : (1 : ℝ) ≤ (G.edgeCutCount U : ℝ) := by
      exact_mod_cast one_le_edgeCutCount_of_subset_interior hConn hB hUne hUsub
    have hinv : (1 : ℝ) / (U.card : ℝ) ≤ 1 / ((n : ℝ) - 1) := by
      calc (1 : ℝ) / (U.card : ℝ)
          ≤ (G.edgeCutCount U : ℝ) / (U.card : ℝ) := div_le_div_of_nonneg_right hcut_ge hU_pos.le
        _ = 1 / ((n : ℝ) - 1) := hUmin.symm
    have hle_real : (n : ℝ) - 1 ≤ (U.card : ℝ) :=
      (one_div_le_one_div hU_pos hn1_pos).mp hinv
    have hU_ge_nat : n - 1 ≤ U.card := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega)] at hle_real
      exact_mod_cast hle_real
    have hU_le_nat : U.card ≤ n - 1 := by
      have := hsum_U_le hUsub
      omega
    have hU_card : U.card = n - 1 := le_antisymm hU_le_nat hU_ge_nat
    have hInt_le_nat : G.dirichletInterior.card ≤ n - 1 := by
      have := hsum_U_le (Finset.Subset.refl G.dirichletInterior)
      omega
    have hInt_card : G.dirichletInterior.card = n - 1 :=
      le_antisymm hInt_le_nat (hU_card ▸ Finset.card_le_card hUsub)
    have hB_le : G.dirichletBoundary.card ≤ 2 := by
      have h2Int : 2 * G.dirichletInterior.card ≤ 2 * n - G.dirichletBoundary.card := by
        calc 2 * G.dirichletInterior.card
            = ∑ _x ∈ G.dirichletInterior, 2 := by simp [mul_comm]
          _ ≤ ∑ x ∈ G.dirichletInterior, G.degree x :=
              Finset.sum_le_sum fun x hx ↦ hdeg_ge x hx
          _ = 2 * n - G.dirichletBoundary.card := hdeg_sum
      omega
    have hB_cases : G.dirichletBoundary.card = 1 ∨ G.dirichletBoundary.card = 2 := by omega
    rcases hB_cases with hB1 | hB2
    · have hV : Fintype.card V = n := by
        have hpart := card_dirichletBoundary_add_card_dirichletInterior G
        omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hB1
      have hb_deg : G.degree b = 1 :=
        isPendant_iff.mp (mem_dirichletBoundary_iff.mp (by rw [hb_eq]; simp))
      have hInt_sum :
          ∑ x ∈ G.dirichletInterior, G.degree x = 2 * G.dirichletInterior.card + 1 := by
        omega
      obtain ⟨m, hmI, hm_deg, hother_int⟩ :=
        unique_deg_three_of_sum_eq_two_mul_add_one hdeg_ge hInt_sum
      have hbm : b ≠ m := fun h ↦ by
        rw [h] at hb_deg
        omega
      have hother : ∀ x : V, x ≠ b → x ≠ m → G.degree x = 2 := by
        intro x hxb hxm
        have hxI : x ∈ G.dirichletInterior := by
          rw [mem_dirichletInterior_iff, ← mem_dirichletBoundary_iff, hb_eq, Finset.mem_singleton]
          exact hxb
        exact hother_int x hxI hxm
      exact iso_tadpole_of_unique_pendant_and_deg_three hConn hV hbm hb_deg hm_deg hother
    · exfalso
      have hV : Fintype.card V = n + 1 := by
        have hpart := card_dirichletBoundary_add_card_dirichletInterior G
        omega
      have hE_nat : Nat.card G.edgeSet = G.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card]
        calc Fintype.card G.edgeSet
            = Fintype.card G.edgeFinset :=
              Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ G.mem_edgeFinset.symm)
          _ = G.edgeFinset.card := Fintype.card_coe G.edgeFinset
      have hV_nat : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
      have htree : G.IsTree := by
        rw [isTree_iff_connected_and_card, hE_nat, hV_nat, hcard, hV]
        exact ⟨hConn, rfl⟩
      have hInt_sum : ∑ x ∈ G.dirichletInterior, G.degree x = 2 * G.dirichletInterior.card := by
        omega
      have hall_int := forall_deg_two_of_sum_eq_two_mul hdeg_ge hInt_sum
      have hdeg_le2 : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
        by_cases hxB : x ∈ G.dirichletBoundary
        · have hx1 : G.degree x = 1 := isPendant_iff.mp (mem_dirichletBoundary_iff.mp hxB)
          omega
        · have hxI : x ∈ G.dirichletInterior := by
            rw [mem_dirichletInterior_iff]; rwa [mem_dirichletBoundary_iff] at hxB
          rw [hall_int x hxI]
      obtain ⟨e⟩ := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg_le2
      let e' : G ≃g pathGraph (n + 1) := e.trans (pathGraphCongr hV)
      have hP : G.dirichletPEigenvalue 1 = 2 / ((n : ℝ) - 1) := by
        rw [e'.dirichletPEigenvalue_eq 1, dirichletPEigenvalue_one_eq_dirichletCheeger,
          dirichletCheeger_pathGraph (by omega)]
      rw [G.dirichletPEigenvalue_one_eq_dirichletCheeger] at hP
      rw [heq] at hP
      have hdiff : (2 : ℝ) / ((n : ℝ) - 1) = 1 / ((n : ℝ) - 1) := hP.symm
      have hne0 : ((n : ℝ) - 1) ≠ 0 := hn1_pos.ne'
      have hmul : (2 : ℝ) = 1 := by
        calc (2 : ℝ) = ((2 : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) - 1) := by field_simp [hne0]
          _ = ((1 : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) - 1) := by rw [hdiff]
          _ = 1 := by field_simp [hne0]
      linarith
  · rintro ⟨i, hi3, hin, ⟨e⟩⟩
    rw [e.dirichletPEigenvalue_eq 1, dirichletPEigenvalue_one_eq_dirichletCheeger,
      dirichletCheeger_tadpoleGraph hi3 hin]

end EdgeEquality

end Papers.arxiv_2603_20814
