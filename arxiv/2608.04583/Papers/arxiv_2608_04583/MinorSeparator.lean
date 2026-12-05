module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2608_04583.Separator

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alon–Seymour–Thomas Minor-Free Balanced Separator Theorem

This module proves the $K_h$-minor-free $(2/3)$-balanced separator theorem of Alon, Seymour, and
Thomas (1990) unconditionally under standard Lean axioms (`thm:minor-separator`,
`main.tex:661-663`): every $K_h$-minor-free finite graph on $n$ vertices admits a
$(2/3)$-balanced separator of size at most $2 h^{3/2} \sqrt{n}$, and the hereditary class of
$K_h$-minor-free graphs is $(2/3, n \mapsto \lfloor 2 h^{3/2} \sqrt{n} \rfloor)$-balanced-separable.

## Main definitions

* `Papers.arxiv_2608_04583.minorFreeSepBound`: the separator size bound
  `n ↦ ⌊2 * h * √h * √n⌋₊`.

## Main results

* `Papers.arxiv_2608_04583.exists_alphaSeparator_of_not_isMinor_completeGraph`:
  Alon–Seymour–Thomas separator theorem (`thm:minor-separator`, `main.tex:661-663`).
* `Papers.arxiv_2608_04583.isAlphaBalancedSeparable_of_not_isMinor_completeGraph`:
  hereditary `(2/3, minorFreeSepBound h)`-balanced-separability of every $K_h$-minor-free graph.
* `Papers.arxiv_2608_04583.isClassAlphaBalancedSeparable_minorFree`:
  class-level `(2/3, minorFreeSepBound h)`-balanced-separability for the class of
  $K_h$-minor-free graphs.
-/

public section

namespace Papers.arxiv_2608_04583

open scoped BigOperators
open SimpleGraph

/-! ### 1. Distance, Connectivity, and Cardinality Helpers -/

section DistanceHelpers

variable {V : Type*}

/-- Minimum walk distance in `G.induce C` from `v : C` to a nonempty subset `N ⊆ C`. -/
private noncomputable def distToSet [Finite V] (G : SimpleGraph V) (C N : Set V)
    (hNsub : N ⊆ C) (hNne : N.Nonempty) (v : C) : ℕ := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let Nsub : Finset C := Finset.univ.filter (fun u : C ↦ u.1 ∈ N)
  have hNsub_ne : Nsub.Nonempty := by
    obtain ⟨u, hu⟩ := hNne
    exact ⟨⟨u, hNsub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  exact (Nsub.image (fun u : C ↦ (G.induce C).dist v u)).min' (hNsub_ne.image _)

private lemma exists_walk_length_eq_distToSet [Finite V] {G : SimpleGraph V} {C N : Set V}
    (hconn : (G.induce C).Connected) (hNsub : N ⊆ C) (hNne : N.Nonempty) (v : C) :
    ∃ (u : C), u.1 ∈ N ∧ ∃ p : (G.induce C).Walk v u,
      p.length = distToSet G C N hNsub hNne v := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let Nsub : Finset C := Finset.univ.filter (fun u : C ↦ u.1 ∈ N)
  have hNsub_ne : Nsub.Nonempty := by
    obtain ⟨u, hu⟩ := hNne
    exact ⟨⟨u, hNsub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hmem : distToSet G C N hNsub hNne v ∈
      Nsub.image (fun u : C ↦ (G.induce C).dist v u) := by
    unfold distToSet
    exact Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨u, hu, hdist⟩
  have huN : u.1 ∈ N := (Finset.mem_filter.mp hu).2
  obtain ⟨p, hp⟩ := (hconn.preconnected v u).exists_walk_length_eq_dist
  exact ⟨u, huN, p, hp.trans hdist⟩

private lemma distToSet_le_walk_length [Finite V] {G : SimpleGraph V} {C N : Set V}
    (hNsub : N ⊆ C) (hNne : N.Nonempty) {v u : C} (hu : u.1 ∈ N) (p : (G.induce C).Walk v u) :
    distToSet G C N hNsub hNne v ≤ p.length := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let Nsub : Finset C := Finset.univ.filter (fun w : C ↦ w.1 ∈ N)
  have hu_mem : u ∈ Nsub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  have h1 : distToSet G C N hNsub hNne v ≤ (G.induce C).dist v u := by
    unfold distToSet
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu_mem)
  exact h1.trans (SimpleGraph.dist_le p)

private lemma distToSet_eq_zero_of_mem [Finite V] {G : SimpleGraph V} {C N : Set V}
    (hNsub : N ⊆ C) (hNne : N.Nonempty) {v : C} (hv : v.1 ∈ N) :
    distToSet G C N hNsub hNne v = 0 :=
  Nat.eq_zero_of_le_zero (distToSet_le_walk_length hNsub hNne hv SimpleGraph.Walk.nil)

private lemma distToSet_le_of_adj [Finite V] {G : SimpleGraph V} {C N : Set V}
    (hconn : (G.induce C).Connected) (hNsub : N ⊆ C) (hNne : N.Nonempty)
    {v w : C} (hadj : (G.induce C).Adj v w) :
    distToSet G C N hNsub hNne v ≤ distToSet G C N hNsub hNne w + 1 := by
  obtain ⟨u, huN, p, hp⟩ := exists_walk_length_eq_distToSet hconn hNsub hNne w
  have hle := distToSet_le_walk_length hNsub hNne huN (SimpleGraph.Walk.cons hadj p)
  simpa [hp] using hle

private lemma distToSet_le_of_mem_shortest_walk [Finite V] {G : SimpleGraph V} {C N : Set V}
    (hNsub : N ⊆ C) (hNne : N.Nonempty) {v u : C} (hu : u.1 ∈ N) (p : (G.induce C).Walk v u)
    (hp : p.length = distToSet G C N hNsub hNne v) {w : C} (hw : w ∈ p.support) :
    distToSet G C N hNsub hNne w ≤ distToSet G C N hNsub hNne v := by
  classical
  have hdrop : (p.dropUntil w hw).length ≤ p.length := by
    have hsplit := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hw)
    rw [SimpleGraph.Walk.length_append] at hsplit
    omega
  exact (distToSet_le_walk_length hNsub hNne hu (p.dropUntil w hw)).trans (hdrop.trans hp.le)

private lemma reachable_induce_of_walk_subset {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hsub : ∀ x ∈ p.support, x ∈ S) :
    (G.induce S).Reachable ⟨a, hsub a p.start_mem_support⟩ ⟨b, hsub b p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj q ih =>
    have hx : x ∈ S := hsub x (by simp)
    have hq : ∀ w ∈ q.support, w ∈ S := fun w hw ↦ hsub w (by simp [hw])
    have hy : y ∈ S := hq y q.start_mem_support
    have hstep : (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
    exact hstep.reachable.trans (ih hq)

private lemma connected_union_of_forall_reachable {G : SimpleGraph V} {U W : Set V}
    (hU : (G.induce U).Connected)
    (hreach : ∀ w (hw : w ∈ W), ∃ u, ∃ (hu : u ∈ U),
      (G.induce (U ∪ W)).Reachable ⟨w, Or.inr hw⟩ ⟨u, Or.inl hu⟩) :
    (G.induce (U ∪ W)).Connected := by
  obtain ⟨⟨u₀, hu₀⟩⟩ := hU.nonempty
  have hto : ∀ x : (U ∪ W : Set V),
      (G.induce (U ∪ W)).Reachable x ⟨u₀, Or.inl hu₀⟩ := by
    rintro ⟨x, hx | hx⟩
    · exact (hU.preconnected ⟨x, hx⟩ ⟨u₀, hu₀⟩).map (G.induceHomOfLE Set.subset_union_left).toHom
    · obtain ⟨u, hu, hwu⟩ := hreach x hx
      have huu0 : (G.induce (U ∪ W)).Reachable ⟨u, Or.inl hu⟩ ⟨u₀, Or.inl hu₀⟩ :=
        (hU.preconnected ⟨u, hu⟩ ⟨u₀, hu₀⟩).map (G.induceHomOfLE Set.subset_union_left).toHom
      exact hwu.trans huu0
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y ↦ (hto x).trans (hto y).symm, ⟨⟨u₀, Or.inl hu₀⟩⟩⟩

private lemma ncard_iUnion_fin_le {α : Type*} [Finite α] {r : ℕ} (f : Fin r → Set α) :
    (⋃ i : Fin r, f i).ncard ≤ ∑ i : Fin r, (f i).ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have h1 : (⋃ i : Fin r, f i) = ((Finset.univ : Finset (Fin r)).biUnion
      (fun i ↦ (f i).toFinset) : Set α) := by
    ext x; simp
  rw [h1, Set.ncard_coe_finset]
  calc
    ((Finset.univ : Finset (Fin r)).biUnion (fun i ↦ (f i).toFinset)).card
      ≤ ∑ i : Fin r, (f i).toFinset.card := Finset.card_biUnion_le
    _ = ∑ i : Fin r, (f i).ncard :=
      Finset.sum_congr rfl (fun i _ ↦ (Set.ncard_eq_toFinset_card' _).symm)

private lemma ncard_le_two_thirds_of_subset_compl [Finite V] {B C : Set V}
    (hsub : B ⊆ Cᶜ) (hC : (2 / 3 : ℝ) * (Nat.card V : ℝ) < (C.ncard : ℝ)) :
    (B.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
  have h1 : B.ncard ≤ Cᶜ.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_add_ncard_compl C (Set.toFinite _)
  have h3 : (B.ncard : ℝ) + (C.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast (by omega :
    B.ncard + C.ncard ≤ Nat.card V)
  linarith

private lemma nat_div_q_add_one_le_sqrt {h n q : ℕ} (hh : 2 ≤ h)
    (hq_gt : Real.sqrt ((n : ℝ) / (h : ℝ)) < (q : ℝ) + 1) :
    (n : ℝ) / ((q : ℝ) + 1) ≤ Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hsq_pos]
  have hmul : Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) / (h : ℝ)) = (n : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    have hsh : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
    calc
      Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) / Real.sqrt (h : ℝ))
        = (Real.sqrt (h : ℝ) / Real.sqrt (h : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            ring
      _ = (n : ℝ) := by rw [div_self hsh, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  calc
    (n : ℝ) = Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) / (h : ℝ)) := hmul.symm
    _ ≤ Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) * ((q : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hq_gt.le (by positivity)

private lemma mul_q_le_sqrt {h n q : ℕ} (hh : 2 ≤ h)
    (hq_le : (q : ℝ) ≤ Real.sqrt ((n : ℝ) / (h : ℝ))) :
    (h : ℝ) * (q : ℝ) ≤ Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  calc
    (h : ℝ) * (q : ℝ) ≤ (h : ℝ) * Real.sqrt ((n : ℝ) / (h : ℝ)) :=
      mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg h)
    _ = Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      have hsh : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
      have hhh : (h : ℝ) = Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg h)).symm
      calc
        (h : ℝ) * (Real.sqrt (n : ℝ) / Real.sqrt (h : ℝ))
          = (Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ)) * (Real.sqrt (n : ℝ) / Real.sqrt (h : ℝ)) := by
              rw [← hhh]
        _ = (Real.sqrt (h : ℝ) / Real.sqrt (h : ℝ)) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := by
              ring
        _ = Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by rw [div_self hsh, one_mul]

end DistanceHelpers

/-! ### 2. Alon–Seymour–Thomas State and Modular Transition Lemmas -/

section AlonSeymourThomas

/-- Separator bound `n ↦ ⌊2 * h * √h * √n⌋₊` for $K_h$-minor-free graphs (`thm:minor-separator`,
`main.tex:661-663`). -/
noncomputable def minorFreeSepBound (h : ℕ) (n : ℕ) : ℕ :=
  ⌊2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)⌋₊

/-- Upper bound `(minorFreeSepBound h n : ℝ) ≤ 2 * h * √h * √n`. -/
theorem minorFreeSepBound_le (h n : ℕ) :
    (minorFreeSepBound h n : ℝ) ≤ 2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by
  exact Nat.floor_le (by positivity)

/-- The Alon–Seymour–Thomas partial clique-minor haven state on a finite $K_h$-minor-free graph. -/
private structure ASTState {V : Type*} (G : SimpleGraph V) (h n q : ℕ) where
  A : Set V
  B : Set V
  C : Set V
  X : Set V
  r : ℕ
  M : Fin r → Set V
  hr : r < h
  disj_AB : Disjoint A B
  disj_AC : Disjoint A C
  disj_BC : Disjoint B C
  cover : A ∪ B ∪ C = Set.univ
  no_BC : ∀ ⦃u v : V⦄, u ∈ B → v ∈ C → ¬ G.Adj u v
  hB_card : (B.ncard : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ)
  hX_sub : X ⊆ A
  hM_sub : ∀ i : Fin r, M i ⊆ A ∪ B
  hM_ne : ∀ i : Fin r, (M i).Nonempty
  hM_conn : ∀ i : Fin r, (G.induce (M i)).Connected
  hM_disj : Pairwise (fun i j : Fin r ↦ Disjoint (M i) (M j))
  hM_adj : ∀ ⦃i j : Fin r⦄, i ≠ j → ∃ x ∈ M i, ∃ y ∈ M j, G.Adj x y
  hXM_disj : ∀ i : Fin r, Disjoint X (M i)
  hA_cover : A ⊆ X ∪ ⋃ i : Fin r, M i
  hMA_card : ∀ i : Fin r, ((M i ∩ A).ncard : ℝ) ≤ Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)
  hX_card : (X.ncard : ℝ) ≤ ((h : ℝ) / ((q : ℝ) + 1)) * (B.ncard : ℝ)

/-- Potential function `3|C| + |A| + r` that strictly decreases on every transition. -/
private noncomputable def ASTState.measure {V : Type*} {G : SimpleGraph V} {h n q : ℕ}
    (st : ASTState G h n q) : ℕ :=
  3 * st.C.ncard + st.A.ncard + st.r

private lemma ASTState.A_ncard_le {V : Type*} [Finite V] {G : SimpleGraph V} {h n q : ℕ}
    (st : ASTState G h n q) (hq_gt : Real.sqrt ((n : ℝ) / (h : ℝ)) < (q : ℝ) + 1) (hh : 2 ≤ h) :
    (st.A.ncard : ℝ) ≤
      ((2 / 3 : ℝ) * (h : ℝ) + ((h : ℝ) - 1)) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := by
  have hn_div := nat_div_q_add_one_le_sqrt hh hq_gt
  have hA_sub : st.A ⊆ st.X ∪ ⋃ i : Fin st.r, (st.M i ∩ st.A) := by
    intro x hx
    rcases st.hA_cover hx with hxX | hxM
    · exact Or.inl hxX
    · rcases Set.mem_iUnion.mp hxM with ⟨i, hi⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hx⟩)
  have hA_le_nat : st.A.ncard ≤ st.X.ncard + ∑ i : Fin st.r, (st.M i ∩ st.A).ncard := by
    calc
      st.A.ncard ≤ (st.X ∪ ⋃ i : Fin st.r, (st.M i ∩ st.A)).ncard :=
        Set.ncard_le_ncard hA_sub (Set.toFinite _)
      _ ≤ st.X.ncard + (⋃ i : Fin st.r, (st.M i ∩ st.A)).ncard := Set.ncard_union_le _ _
      _ ≤ st.X.ncard + ∑ i : Fin st.r, (st.M i ∩ st.A).ncard :=
        Nat.add_le_add_left (ncard_iUnion_fin_le _) _
  have hA_le_r : (st.A.ncard : ℝ) ≤
      (st.X.ncard : ℝ) + ∑ i : Fin st.r, ((st.M i ∩ st.A).ncard : ℝ) := by
    exact_mod_cast hA_le_nat
  have hX_bound : (st.X.ncard : ℝ) ≤
      (2 / 3 : ℝ) * (h : ℝ) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := by
    calc
      (st.X.ncard : ℝ) ≤ ((h : ℝ) / ((q : ℝ) + 1)) * (st.B.ncard : ℝ) := st.hX_card
      _ ≤ ((h : ℝ) / ((q : ℝ) + 1)) * ((2 / 3 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left st.hB_card (by positivity)
      _ = (2 / 3 : ℝ) * (h : ℝ) * ((n : ℝ) / ((q : ℝ) + 1)) := by ring
      _ ≤ (2 / 3 : ℝ) * (h : ℝ) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_div (by positivity)
  have hM_bound : ∑ i : Fin st.r, ((st.M i ∩ st.A).ncard : ℝ) ≤
      ((h : ℝ) - 1) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := by
    have hr_le : (st.r : ℝ) ≤ (h : ℝ) - 1 := by
      have : (st.r : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast st.hr
      linarith
    calc
      ∑ i : Fin st.r, ((st.M i ∩ st.A).ncard : ℝ)
        ≤ ∑ _i : Fin st.r, (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum (fun i _ ↦ st.hMA_card i)
      _ = (st.r : ℝ) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((h : ℝ) - 1) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
  linarith

private lemma isAlphaSeparator_two_thirds_of_state_parts {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B C : Set V}
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Set.univ)
    (hnoBC : ∀ ⦃u v : V⦄, u ∈ B → v ∈ C → ¬ G.Adj u v)
    (hB : (B.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ))
    (hC : ∀ comp : (G.induce C).ConnectedComponent,
      ((Subtype.val '' comp.supp : Set V).ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ)) :
    IsAlphaSeparator G (2 / 3) A := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ((G.induce C).ConnectedComponent) := Fintype.ofFinite _
  let ι := Option ((G.induce C).ConnectedComponent)
  let part : ι → Set V
    | none => B
    | some comp => Subtype.val '' comp.supp
  have hpart_disj : Pairwise (fun i j : ι ↦ Disjoint (part i) (part j)) := by
    rintro (⟨⟩ | c₁) (⟨⟩ | c₂) hne
    · exact (hne rfl).elim
    · exact hdBC.mono_right (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    · exact hdBC.symm.mono_left (by rintro _ ⟨x, _, rfl⟩; exact x.2)
    · have hcne : c₁ ≠ c₂ := fun h ↦ hne (congrArg some h)
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx1, rfl⟩ ⟨y, hy2, hxy⟩
      have hxy' : x = y := Subtype.ext hxy.symm
      subst hxy'
      exact hcne (((c₁.mem_supp_iff x).mp hx1).symm.trans ((c₂.mem_supp_iff x).mp hy2))
  have hpart_union : (⋃ i : ι, part i) = Aᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨⟩ | comp, hx⟩
      · exact Set.disjoint_right.mp hdAB hx
      · rcases hx with ⟨y, _, rfl⟩
        exact Set.disjoint_right.mp hdAC y.2
    · intro hxA
      have hxU : x ∈ A ∪ B ∪ C := by rw [hcov]; trivial
      rcases hxU with (hxA' | hxB) | hxC
      · exact (hxA hxA').elim
      · exact ⟨none, hxB⟩
      · exact ⟨some ((G.induce C).connectedComponentMk ⟨x, hxC⟩),
          ⟨⟨x, hxC⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩⟩
  have hpart_no : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ part i → v ∈ part j → ¬ G.Adj u v := by
    rintro (⟨⟩ | c₁) (⟨⟩ | c₂) hne u v hu hv hadj
    · exact hne rfl
    · rcases hv with ⟨y, _, rfl⟩; exact hnoBC hu y.2 hadj
    · rcases hu with ⟨x, _, rfl⟩; exact hnoBC hv x.2 hadj.symm
    · have hcne : c₁ ≠ c₂ := fun h ↦ hne (congrArg some h)
      rcases hu with ⟨x, hx1, rfl⟩
      rcases hv with ⟨y, hy2, rfl⟩
      have hreach : (G.induce C).Reachable x y := SimpleGraph.Adj.reachable hadj
      have h1 : (G.induce C).connectedComponentMk x = c₁ := (c₁.mem_supp_iff x).mp hx1
      have h2 : (G.induce C).connectedComponentMk y = c₂ := (c₂.mem_supp_iff y).mp hy2
      exact hcne (h1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans h2))
  have hpart_size : ∀ i : ι, ((part i).ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
    rintro (⟨⟩ | c); exacts [hB, hC c]
  exact isAlphaSeparator_two_thirds_of_parts_le part hpart_disj hpart_union hpart_no hpart_size

/-- Transition 1: shrink `st.C` to a strict heavy connected component `C₀ ⊊ st.C`. -/
private lemma ast_step_shrinkC {V : Type*} [Finite V] {G : SimpleGraph V} {h q : ℕ}
    (st : ASTState G h (Nat.card V) q) (comp₀ : (G.induce st.C).ConnectedComponent)
    (hcomp₀ : (2 / 3 : ℝ) * (Nat.card V : ℝ) < ((Subtype.val '' comp₀.supp : Set V).ncard : ℝ))
    (hne : (Subtype.val '' comp₀.supp : Set V) ≠ st.C) :
    ∃ st' : ASTState G h (Nat.card V) q, st'.measure < st.measure := by
  let C₀ : Set V := Subtype.val '' comp₀.supp
  have hC₀_sub : C₀ ⊆ st.C := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hC₀_lt : C₀.ncard < st.C.ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hC₀_sub, hne⟩) (Set.toFinite _)
  let B' : Set V := st.B ∪ (st.C \ C₀)
  have hB'_card : (B'.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
    refine ncard_le_two_thirds_of_subset_compl ?_ hcomp₀
    rintro x (hxB | ⟨_, hxC₀⟩)
    · exact Set.disjoint_left.mp (st.disj_BC.mono_right hC₀_sub) hxB
    · exact hxC₀
  refine ⟨{
    A := st.A, B := B', C := C₀, X := st.X, r := st.r, M := st.M, hr := st.hr
    disj_AB := st.disj_AB.union_right (st.disj_AC.mono_right Set.sdiff_subset)
    disj_AC := st.disj_AC.mono_right hC₀_sub
    disj_BC := (st.disj_BC.mono_right hC₀_sub).union_left disjoint_sdiff_self_left
    cover := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true, B']
      have hxU : x ∈ st.A ∪ st.B ∪ st.C := by rw [st.cover]; trivial
      rcases hxU with (hxA | hxB) | hxC
      · exact Or.inl (Or.inl hxA)
      · exact Or.inl (Or.inr (Or.inl hxB))
      · by_cases hxC₀ : x ∈ C₀
        · exact Or.inr hxC₀
        · exact Or.inl (Or.inr (Or.inr ⟨hxC, hxC₀⟩))
    no_BC := by
      rintro u v (huB | ⟨huC, huC₀⟩) ⟨y, hy, rfl⟩ hadj
      · exact st.no_BC huB y.2 hadj
      · have hreach : (G.induce st.C).Reachable ⟨u, huC⟩ y := SimpleGraph.Adj.reachable hadj
        have hy_eq : (G.induce st.C).connectedComponentMk y = comp₀ := (comp₀.mem_supp_iff y).mp hy
        have hu_mem : ⟨u, huC⟩ ∈ comp₀.supp :=
          (comp₀.mem_supp_iff _).mpr ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hy_eq)
        exact huC₀ ⟨⟨u, huC⟩, hu_mem, rfl⟩
    hB_card := hB'_card, hX_sub := st.hX_sub
    hM_sub := fun i ↦ (st.hM_sub i).trans (Set.union_subset_union_right st.A Set.subset_union_left)
    hM_ne := st.hM_ne, hM_conn := st.hM_conn, hM_disj := st.hM_disj, hM_adj := st.hM_adj
    hXM_disj := st.hXM_disj, hA_cover := st.hA_cover, hMA_card := st.hMA_card
    hX_card := st.hX_card.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _)))
      (by positivity)) }, ?_⟩
  dsimp only [ASTState.measure]
  omega

/-- Transition 2: drop a branch set `M i₀` that has no edges to `st.C`. -/
private lemma ast_step_dropM {V : Type*} [Finite V] {G : SimpleGraph V} {h q : ℕ}
    (st : ASTState G h (Nat.card V) q) (hC_gt : (2 / 3 : ℝ) * (Nat.card V : ℝ) < (st.C.ncard : ℝ))
    (i₀ : Fin st.r) (hi₀_no : ∀ ⦃u v : V⦄, u ∈ st.M i₀ → v ∈ st.C → ¬ G.Adj u v) :
    ∃ st' : ASTState G h (Nat.card V) q, st'.measure < st.measure := by
  have hr_pos : 0 < st.r := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hhr : st.r < h := st.hr
  let r' := st.r - 1
  have hr'_eq : r' + 1 = st.r := Nat.sub_add_cancel hr_pos
  let emb : Fin r' ↪ Fin st.r :=
    ⟨fun j ↦ (finCongr hr'_eq) (Fin.succAbove (finCongr hr'_eq.symm i₀) j),
     fun a b hab ↦ Fin.succAbove_right_injective (p := finCongr hr'_eq.symm i₀)
       ((finCongr hr'_eq).injective hab)⟩
  have hemb_ne : ∀ j : Fin r', emb j ≠ i₀ := fun j hj ↦ by
    have h1 : Fin.succAbove (finCongr hr'_eq.symm i₀) j = finCongr hr'_eq.symm i₀ := by
      apply (finCongr hr'_eq).injective; simpa [emb] using hj
    exact Fin.succAbove_ne _ _ h1
  have hemb_range : ∀ i : Fin st.r, i ≠ i₀ → ∃ j : Fin r', emb j = i := by
    intro i hi
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ((finCongr hr'_eq.symm).injective.ne hi)
    refine ⟨j, ?_⟩
    change (finCongr hr'_eq) (Fin.succAbove (finCongr hr'_eq.symm i₀) j) = i
    rw [hj]
    exact Fin.ext rfl
  let D : Set V := st.M i₀ ∩ st.A
  let A' : Set V := st.A \ D
  let B' : Set V := st.B ∪ D
  have hB'_card : (B'.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
    refine ncard_le_two_thirds_of_subset_compl ?_ hC_gt
    rintro x (hxB | hxD)
    · exact Set.disjoint_left.mp st.disj_BC hxB
    · exact Set.disjoint_left.mp st.disj_AC hxD.2
  refine ⟨{
    A := A', B := B', C := st.C, X := st.X, r := r', M := fun j ↦ st.M (emb j), hr := by omega
    disj_AB := by
      rw [Set.disjoint_left]
      rintro x ⟨hxA, hxD⟩ (hxB | hxD')
      · exact Set.disjoint_left.mp st.disj_AB hxA hxB
      · exact hxD hxD'
    disj_AC := st.disj_AC.mono_left Set.sdiff_subset
    disj_BC := st.disj_BC.union_left (st.disj_AC.mono_left Set.inter_subset_right)
    cover := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true, A', B', D, Set.mem_sdiff, Set.mem_inter_iff]
      have hxU : x ∈ st.A ∪ st.B ∪ st.C := by rw [st.cover]; trivial
      rcases hxU with (hxA | hxB) | hxC
      · by_cases hxM : x ∈ st.M i₀
        · exact Or.inl (Or.inr (Or.inr ⟨hxM, hxA⟩))
        · exact Or.inl (Or.inl ⟨hxA, fun h ↦ hxM h.1⟩)
      · exact Or.inl (Or.inr (Or.inl hxB))
      · exact Or.inr hxC
    no_BC := by
      rintro u v (huB | huD) hvC hadj
      · exact st.no_BC huB hvC hadj
      · exact hi₀_no huD.1 hvC hadj
    hB_card := hB'_card
    hX_sub := fun x hxX ↦ ⟨st.hX_sub hxX, fun hxD ↦ Set.disjoint_left.mp (st.hXM_disj i₀) hxX hxD.1⟩
    hM_sub := fun j x hxM ↦ by
      rcases st.hM_sub (emb j) hxM with hxA | hxB
      · exact Or.inl ⟨hxA, fun hxD ↦ Set.disjoint_left.mp (st.hM_disj (hemb_ne j)) hxM hxD.1⟩
      · exact Or.inr (Or.inl hxB)
    hM_ne := fun j ↦ st.hM_ne (emb j), hM_conn := fun j ↦ st.hM_conn (emb j)
    hM_disj := fun j₁ j₂ hne ↦ st.hM_disj (emb.injective.ne hne)
    hM_adj := fun j₁ j₂ hne ↦ st.hM_adj (emb.injective.ne hne)
    hXM_disj := fun j ↦ st.hXM_disj (emb j)
    hA_cover := by
      rintro x ⟨hxA, hxD⟩
      rcases st.hA_cover hxA with hxX | hxM
      · exact Or.inl hxX
      · rcases Set.mem_iUnion.mp hxM with ⟨i, hi⟩
        obtain ⟨j, rfl⟩ := hemb_range i (fun hEq ↦ hxD ⟨hEq ▸ hi, hxA⟩)
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, hi⟩)
    hMA_card := fun j ↦ (Nat.cast_le.mpr (Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ Set.sdiff_subset) (Set.toFinite _))).trans (st.hMA_card _)
    hX_card := st.hX_card.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _)))
      (by positivity)) }, ?_⟩
  have hA'_le : A'.ncard ≤ st.A.ncard := Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
  dsimp only [ASTState.measure]
  omega

/-- Transition 3 (Case 1): absorb a connected branch set `P ⊆ st.C` hitting every `st.M i`. -/
private lemma ast_step_addP {V : Type*} [Finite V] {G : SimpleGraph V} {h q : ℕ}
    (st : ASTState G h (Nat.card V) q)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin h)) G)
    {P : Set V} (hP_sub : P ⊆ st.C) (hP_ne : P.Nonempty) (hP_conn : (G.induce P).Connected)
    (hP_adj : ∀ i : Fin st.r, ∃ x ∈ st.M i, ∃ y ∈ P, G.Adj x y)
    (hP_card : (P.ncard : ℝ) ≤ Real.sqrt (h : ℝ) * Real.sqrt (Nat.card V : ℝ)) :
    ∃ st' : ASTState G h (Nat.card V) q, st'.measure < st.measure := by
  classical
  have hP_disj_AB : Disjoint (st.A ∪ st.B) P :=
    (st.disj_AC.union_left st.disj_BC).mono_right hP_sub
  have hhr : st.r < h := st.hr
  by_cases hr_full : st.r + 1 = h
  · exfalso
    apply hfree
    let B : Fin h → Set V := fun k ↦ if hk : k.1 < st.r then st.M ⟨k.1, hk⟩ else P
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp only [B]; split_ifs with hk; exacts [st.hM_ne _, hP_ne]
    · intro k; dsimp only [B]
      by_cases hk : k.1 < st.r
      · rw [dite_eq_left hk]; exact st.hM_conn _
      · rw [dite_eq_right hk]; exact hP_conn
    · intro k₁ k₂ hne; dsimp only [B]; split_ifs with h1 h2 h2
      · exact st.hM_disj (fun hEq ↦ hne (Fin.ext (by simpa using congrArg Fin.val hEq)))
      · exact hP_disj_AB.mono_left (st.hM_sub _)
      · exact (hP_disj_AB.mono_left (st.hM_sub _)).symm
      · exact (hne (Fin.ext (by omega))).elim
    · intro k₁ k₂ hne; dsimp only [B]; split_ifs with h1 h2 h2
      · exact st.hM_adj (fun hEq ↦ hne (Fin.ext (by simpa using congrArg Fin.val hEq)))
      · exact hP_adj ⟨k₁.1, h1⟩
      · obtain ⟨x, hx, y, hy, hadj⟩ := hP_adj ⟨k₂.1, h2⟩
        exact ⟨y, hy, x, hx, hadj.symm⟩
      · exact (hne (Fin.ext (by omega))).elim
  · let M' : Fin (st.r + 1) → Set V := fun k ↦ if hk : k.1 < st.r then st.M ⟨k.1, hk⟩ else P
    refine ⟨{
      A := st.A ∪ P, B := st.B, C := st.C \ P, X := st.X, r := st.r + 1, M := M', hr := by omega
      disj_AB := st.disj_AB.union_left (st.disj_BC.symm.mono_left hP_sub)
      disj_AC := (st.disj_AC.mono_right Set.sdiff_subset).union_left disjoint_sdiff_self_right
      disj_BC := st.disj_BC.mono_right Set.sdiff_subset
      cover := by
        ext x
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true]
        have hxU : x ∈ st.A ∪ st.B ∪ st.C := by rw [st.cover]; trivial
        rcases hxU with (hxA | hxB) | hxC
        · exact Or.inl (Or.inl (Or.inl hxA))
        · exact Or.inl (Or.inr hxB)
        · by_cases hxP : x ∈ P
          · exact Or.inl (Or.inl (Or.inr hxP))
          · exact Or.inr ⟨hxC, hxP⟩
      no_BC := fun u v hu hv ↦ st.no_BC hu hv.1
      hB_card := st.hB_card, hX_sub := st.hX_sub.trans Set.subset_union_left
      hM_sub := fun k ↦ by
        dsimp only [M']; split_ifs with hk
        · exact (st.hM_sub _).trans (Set.union_subset_union_left st.B Set.subset_union_left)
        · exact Set.subset_union_right.trans Set.subset_union_left
      hM_ne := fun k ↦ by dsimp only [M']; split_ifs with hk; exacts [st.hM_ne _, hP_ne]
      hM_conn := fun k ↦ by
        dsimp only [M']
        by_cases hk : k.1 < st.r
        · rw [dite_eq_left hk]; exact st.hM_conn _
        · rw [dite_eq_right hk]; exact hP_conn
      hM_disj := fun k₁ k₂ hne ↦ by
        dsimp only [M']; split_ifs with h1 h2 h2
        · exact st.hM_disj (fun hEq ↦ hne (Fin.ext (by simpa using congrArg Fin.val hEq)))
        · exact hP_disj_AB.mono_left (st.hM_sub _)
        · exact (hP_disj_AB.mono_left (st.hM_sub _)).symm
        · exact (hne (Fin.ext (by omega))).elim
      hM_adj := fun k₁ k₂ hne ↦ by
        dsimp only [M']; split_ifs with h1 h2 h2
        · exact st.hM_adj (fun hEq ↦ hne (Fin.ext (by simpa using congrArg Fin.val hEq)))
        · exact hP_adj ⟨k₁.1, h1⟩
        · obtain ⟨x, hx, y, hy, hadj⟩ := hP_adj ⟨k₂.1, h2⟩
          exact ⟨y, hy, x, hx, hadj.symm⟩
        · exact (hne (Fin.ext (by omega))).elim
      hXM_disj := fun k ↦ by
        dsimp only [M']; split_ifs with hk
        · exact st.hXM_disj _
        · exact hP_disj_AB.mono_left (st.hX_sub.trans Set.subset_union_left)
      hA_cover := by
        rintro x (hxA | hxP)
        · rcases st.hA_cover hxA with hxX | hxM
          · exact Or.inl hxX
          · rcases Set.mem_iUnion.mp hxM with ⟨i, hi⟩
            exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [M', i.2, hi]⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨st.r, Nat.lt_succ_self st.r⟩, by simp [M', hxP]⟩)
      hMA_card := fun k ↦ by
        dsimp only [M']; split_ifs with hk
        · have heq : st.M ⟨k.1, hk⟩ ∩ (st.A ∪ P) = st.M ⟨k.1, hk⟩ ∩ st.A := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_union]
            exact ⟨fun ⟨hxM, hx⟩ ↦ ⟨hxM, hx.resolve_right (fun hxP ↦
              Set.disjoint_left.mp hP_disj_AB (st.hM_sub _ hxM) hxP)⟩,
              fun ⟨hxM, hxA⟩ ↦ ⟨hxM, Or.inl hxA⟩⟩
          rw [heq]; exact st.hMA_card _
        · rw [Set.inter_eq_left.mpr Set.subset_union_right]; exact hP_card
      hX_card := st.hX_card }, ?_⟩
    have hP_pos : 1 ≤ P.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hP_ne
    have hC'_card : (st.C \ P).ncard = st.C.ncard - P.ncard :=
      Set.ncard_sdiff hP_sub (Set.toFinite _)
    have hP_le_C : P.ncard ≤ st.C.ncard := Set.ncard_le_ncard hP_sub (Set.toFinite _)
    have hA'_card : (st.A ∪ P).ncard ≤ st.A.ncard + P.ncard := Set.ncard_union_le _ _
    dsimp only [ASTState.measure]
    omega

/-- Transition 4 (Case 2A): heavy component `C'` lies on the inner side `I`, so add `LStar` to `X`
and move `O` (inside `(C \ LStar) \ C'`) into `B`. -/
private lemma ast_step_case2A {V : Type*} [Finite V] {G : SimpleGraph V} {h q : ℕ}
    (st : ASTState G h (Nat.card V) q) {LStar O C' : Set V}
    (hL_sub : LStar ⊆ st.C) (hO_sub : O ⊆ st.C) (hC'_sub : C' ⊆ st.C \ LStar)
    (hO_sub_rest : O ⊆ (st.C \ LStar) \ C')
    (hno : ∀ ⦃u v : V⦄, u ∈ (st.C \ LStar) \ C' → v ∈ C' → ¬ G.Adj u v)
    (hC'_gt : (2 / 3 : ℝ) * (Nat.card V : ℝ) < (C'.ncard : ℝ))
    (hL_le_O : (LStar.ncard : ℝ) ≤ ((h : ℝ) / ((q : ℝ) + 1)) * (O.ncard : ℝ))
    (hO_pos : 1 ≤ O.ncard) :
    ∃ st' : ASTState G h (Nat.card V) q, st'.measure < st.measure := by
  let CL : Set V := st.C \ LStar
  let A' : Set V := st.A ∪ LStar
  let B' : Set V := st.B ∪ (CL \ C')
  have hC'_sub_C : C' ⊆ st.C := hC'_sub.trans Set.sdiff_subset
  have hB'_card : (B'.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
    refine ncard_le_two_thirds_of_subset_compl ?_ hC'_gt
    rintro x (hxB | ⟨_, hxC'⟩)
    · exact Set.disjoint_left.mp (st.disj_BC.mono_right hC'_sub_C) hxB
    · exact hxC'
  have hL_disj_AB : Disjoint (st.A ∪ st.B) LStar :=
    (st.disj_AC.union_left st.disj_BC).mono_right hL_sub
  refine ⟨{
    A := A', B := B', C := C', X := st.X ∪ LStar, r := st.r, M := st.M, hr := st.hr
    disj_AB := by
      rw [Set.disjoint_left]
      rintro x (hxA | hxL) (hxB | ⟨hxCL, _⟩)
      · exact Set.disjoint_left.mp st.disj_AB hxA hxB
      · exact Set.disjoint_left.mp st.disj_AC hxA hxCL.1
      · exact Set.disjoint_left.mp st.disj_BC hxB (hL_sub hxL)
      · exact hxCL.2 hxL
    disj_AC := (st.disj_AC.mono_right hC'_sub_C).union_left
      (disjoint_sdiff_self_right.mono_right hC'_sub)
    disj_BC := (st.disj_BC.mono_right hC'_sub_C).union_left disjoint_sdiff_self_left
    cover := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true, A', B', CL]
      have hxU : x ∈ st.A ∪ st.B ∪ st.C := by rw [st.cover]; trivial
      rcases hxU with (hxA | hxB) | hxC
      · exact Or.inl (Or.inl (Or.inl hxA))
      · exact Or.inl (Or.inr (Or.inl hxB))
      · by_cases hxL : x ∈ LStar
        · exact Or.inl (Or.inl (Or.inr hxL))
        · by_cases hxC' : x ∈ C'
          · exact Or.inr hxC'
          · exact Or.inl (Or.inr (Or.inr ⟨⟨hxC, hxL⟩, hxC'⟩))
    no_BC := by
      rintro u v (huB | huCL) hvC' hadj
      · exact st.no_BC huB (hC'_sub_C hvC') hadj
      · exact hno huCL hvC' hadj
    hB_card := hB'_card, hX_sub := Set.union_subset_union_left LStar st.hX_sub
    hM_sub := fun i ↦ (st.hM_sub i).trans
      (Set.union_subset_union Set.subset_union_left Set.subset_union_left)
    hM_ne := st.hM_ne, hM_conn := st.hM_conn, hM_disj := st.hM_disj, hM_adj := st.hM_adj
    hXM_disj := fun i ↦ (st.hXM_disj i).union_left (hL_disj_AB.symm.mono_right (st.hM_sub i))
    hA_cover := by
      rintro x (hxA | hxL)
      · rcases st.hA_cover hxA with hxX | hxM
        · exact Or.inl (Or.inl hxX)
        · exact Or.inr hxM
      · exact Or.inl (Or.inr hxL)
    hMA_card := fun i ↦ by
      have heq : st.M i ∩ A' = st.M i ∩ st.A := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union, A']
        exact ⟨fun ⟨hxM, hx⟩ ↦ ⟨hxM, hx.resolve_right (fun hxL ↦
          Set.disjoint_left.mp hL_disj_AB (st.hM_sub i hxM) hxL)⟩,
          fun ⟨hxM, hxA⟩ ↦ ⟨hxM, Or.inl hxA⟩⟩
      rw [heq]; exact st.hMA_card i
    hX_card := by
      have hBO_disj : Disjoint st.B O := st.disj_BC.mono_right hO_sub
      have hBO_sub : st.B ∪ O ⊆ B' := Set.union_subset_union_right st.B hO_sub_rest
      have hBO_card : st.B.ncard + O.ncard ≤ B'.ncard := by
        rw [← Set.ncard_union_eq hBO_disj (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard hBO_sub (Set.toFinite _)
      have hX_add : ((st.X ∪ LStar).ncard : ℝ) ≤ (st.X.ncard : ℝ) + (LStar.ncard : ℝ) := by
        exact_mod_cast Set.ncard_union_le st.X LStar
      have hBO_r : (st.B.ncard : ℝ) + (O.ncard : ℝ) ≤ (B'.ncard : ℝ) := by exact_mod_cast hBO_card
      calc
        ((st.X ∪ LStar).ncard : ℝ) ≤ (st.X.ncard : ℝ) + (LStar.ncard : ℝ) := hX_add
        _ ≤ ((h : ℝ) / ((q : ℝ) + 1)) * (st.B.ncard : ℝ) +
              ((h : ℝ) / ((q : ℝ) + 1)) * (O.ncard : ℝ) := add_le_add st.hX_card hL_le_O
        _ = ((h : ℝ) / ((q : ℝ) + 1)) * ((st.B.ncard : ℝ) + (O.ncard : ℝ)) := by ring
        _ ≤ ((h : ℝ) / ((q : ℝ) + 1)) * (B'.ncard : ℝ) :=
            mul_le_mul_of_nonneg_left hBO_r (by positivity) }, ?_⟩
  have hd1 : Disjoint C' LStar := disjoint_sdiff_self_left.mono_left hC'_sub
  have hd2 : Disjoint (C' ∪ LStar) O := by
    rw [Set.disjoint_left]
    rintro x (hxC' | hxL) hxO
    · exact (hO_sub_rest hxO).2 hxC'
    · exact (hO_sub_rest hxO).1.2 hxL
  have hC'_L_O : C'.ncard + LStar.ncard + O.ncard ≤ st.C.ncard := by
    have hcard := Set.ncard_le_ncard
      (Set.union_subset (Set.union_subset hC'_sub_C hL_sub) hO_sub) (Set.toFinite _)
    rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)] at hcard
    exact hcard
  have hA'_card : A'.ncard ≤ st.A.ncard + LStar.ncard := Set.ncard_union_le _ _
  dsimp only [ASTState.measure]
  omega

/-- Transition 5 (Case 2B): heavy component `C'` lies on the outer side `O`, so expand `M iStar`
to `M iStar ∪ I ∪ LStar` and move `(M iStar ∩ A) ∪ I ∪ (O \ C')` into `B`. -/
private lemma ast_step_case2B {V : Type*} [Finite V] {G : SimpleGraph V} {h q : ℕ}
    (st : ASTState G h (Nat.card V) q) (iStar : Fin st.r) {I LStar O C' : Set V}
    (hI_sub : I ⊆ st.C) (hL_sub : LStar ⊆ st.C) (hO_sub : O ⊆ st.C)
    (hdIL : Disjoint I LStar) (hdIO : Disjoint I O) (hdLO : Disjoint LStar O)
    (hcovC : I ∪ LStar ∪ O = st.C) (hC'_sub_O : C' ⊆ O)
    (hno_IO : ∀ ⦃u v : V⦄, u ∈ I → v ∈ O → ¬ G.Adj u v)
    (hno_MO : ∀ ⦃u v : V⦄, u ∈ st.M iStar → v ∈ O → ¬ G.Adj u v)
    (hno_OC' : ∀ ⦃u v : V⦄, u ∈ O \ C' → v ∈ C' → ¬ G.Adj u v)
    (hC'_gt : (2 / 3 : ℝ) * (Nat.card V : ℝ) < (C'.ncard : ℝ))
    (hL_sqrt : (LStar.ncard : ℝ) ≤ Real.sqrt (h : ℝ) * Real.sqrt (Nat.card V : ℝ))
    (hM'_conn : (G.induce (st.M iStar ∪ (I ∪ LStar))).Connected)
    (hIL_pos : 1 ≤ (I ∪ LStar).ncard) :
    ∃ st' : ASTState G h (Nat.card V) q, st'.measure < st.measure := by
  classical
  let D : Set V := st.M iStar ∩ st.A
  let A' : Set V := (st.A \ D) ∪ LStar
  let B' : Set V := st.B ∪ D ∪ I ∪ (O \ C')
  let M' : Fin st.r → Set V := fun j ↦ if j = iStar then st.M iStar ∪ (I ∪ LStar) else st.M j
  have hIL_sub_C : I ∪ LStar ⊆ st.C := Set.union_subset hI_sub hL_sub
  have hC'_sub_C : C' ⊆ st.C := hC'_sub_O.trans hO_sub
  have hIL_disj_AB : Disjoint (st.A ∪ st.B) (I ∪ LStar) :=
    (st.disj_AC.union_left st.disj_BC).mono_right hIL_sub_C
  have hB'_card : (B'.ncard : ℝ) ≤ (2 / 3 : ℝ) * (Nat.card V : ℝ) := by
    refine ncard_le_two_thirds_of_subset_compl ?_ hC'_gt
    rintro x (((hxB | hxD) | hxI) | hxOC)
    · exact Set.disjoint_left.mp (st.disj_BC.mono_right hC'_sub_C) hxB
    · exact Set.disjoint_left.mp (st.disj_AC.mono_right hC'_sub_C) hxD.2
    · exact Set.disjoint_left.mp (hdIO.mono_right hC'_sub_O) hxI
    · exact hxOC.2
  refine ⟨{
    A := A', B := B', C := C', X := st.X, r := st.r, M := M', hr := st.hr
    disj_AB := by
      rw [Set.disjoint_left]
      rintro x (⟨hxA, hxD⟩ | hxL) (((hxB | hxD') | hxI) | hxOC)
      · exact Set.disjoint_left.mp st.disj_AB hxA hxB
      · exact hxD hxD'
      · exact Set.disjoint_left.mp st.disj_AC hxA (hI_sub hxI)
      · exact Set.disjoint_left.mp st.disj_AC hxA (hO_sub hxOC.1)
      · exact Set.disjoint_left.mp st.disj_BC hxB (hL_sub hxL)
      · exact Set.disjoint_left.mp st.disj_AC hxD'.2 (hL_sub hxL)
      · exact Set.disjoint_right.mp hdIL hxL hxI
      · exact Set.disjoint_left.mp hdLO hxL hxOC.1
    disj_AC := by
      rw [Set.disjoint_left]
      rintro x (⟨hxA, _⟩ | hxL) hxC'
      · exact Set.disjoint_left.mp st.disj_AC hxA (hC'_sub_C hxC')
      · exact Set.disjoint_left.mp hdLO hxL (hC'_sub_O hxC')
    disj_BC := by
      rw [Set.disjoint_left]
      rintro x (((hxB | hxD) | hxI) | hxOC) hxC'
      · exact Set.disjoint_left.mp st.disj_BC hxB (hC'_sub_C hxC')
      · exact Set.disjoint_left.mp st.disj_AC hxD.2 (hC'_sub_C hxC')
      · exact Set.disjoint_left.mp hdIO hxI (hC'_sub_O hxC')
      · exact hxOC.2 hxC'
    cover := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, iff_true, A', B', D]
      have hxU : x ∈ st.A ∪ st.B ∪ st.C := by rw [st.cover]; trivial
      rcases hxU with (hxA | hxB) | hxC
      · by_cases hxM : x ∈ st.M iStar
        · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨hxM, hxA⟩))))
        · exact Or.inl (Or.inl (Or.inl ⟨hxA, fun h ↦ hxM h.1⟩))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hxB))))
      · rw [← hcovC] at hxC
        rcases hxC with (hxI | hxL) | hxO
        · exact Or.inl (Or.inr (Or.inl (Or.inr hxI)))
        · exact Or.inl (Or.inl (Or.inr hxL))
        · by_cases hxC' : x ∈ C'
          · exact Or.inr hxC'
          · exact Or.inl (Or.inr (Or.inr ⟨hxO, hxC'⟩))
    no_BC := by
      rintro u v (((huB | huD) | huI) | huOC) hvC' hadj
      · exact st.no_BC huB (hC'_sub_C hvC') hadj
      · exact hno_MO huD.1 (hC'_sub_O hvC') hadj
      · exact hno_IO huI (hC'_sub_O hvC') hadj
      · exact hno_OC' huOC hvC' hadj
    hB_card := hB'_card
    hX_sub := fun x hxX ↦ Or.inl ⟨st.hX_sub hxX,
      fun hxD ↦ Set.disjoint_left.mp (st.hXM_disj iStar) hxX hxD.1⟩
    hM_sub := fun j x hx ↦ by
      dsimp only [M'] at hx
      split_ifs at hx with hj
      · rcases hx with hxM | (hxI | hxL)
        · rcases st.hM_sub iStar hxM with hxA | hxB
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨hxM, hxA⟩)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl hxB)))
        · exact Or.inr (Or.inl (Or.inr hxI))
        · exact Or.inl (Or.inr hxL)
      · rcases st.hM_sub j hx with hxA | hxB
        · exact Or.inl (Or.inl ⟨hxA, fun hxD ↦ Set.disjoint_left.mp (st.hM_disj hj) hx hxD.1⟩)
        · exact Or.inr (Or.inl (Or.inl (Or.inl hxB)))
    hM_ne := fun j ↦ by
      dsimp only [M']; split_ifs with hj
      · exact (st.hM_ne iStar).mono Set.subset_union_left
      · exact st.hM_ne j
    hM_conn := fun j ↦ by
      dsimp only [M']
      by_cases hj : j = iStar
      · rw [ite_eq_left hj]; exact hM'_conn
      · rw [ite_eq_right hj]; exact st.hM_conn j
    hM_disj := fun j₁ j₂ hne ↦ by
      dsimp only [M']; split_ifs with h1 h2 h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact (st.hM_disj (h1 ▸ hne)).union_left (hIL_disj_AB.symm.mono_right (st.hM_sub j₂))
      · exact ((st.hM_disj (h2 ▸ hne.symm)).union_left
          (hIL_disj_AB.symm.mono_right (st.hM_sub j₁))).symm
      · exact st.hM_disj hne
    hM_adj := fun j₁ j₂ hne ↦ by
      dsimp only [M']; split_ifs with h1 h2 h2
      · exact (hne (h1.trans h2.symm)).elim
      · obtain ⟨x, hx, y, hy, hadj⟩ := st.hM_adj (h1 ▸ hne); exact ⟨x, Or.inl hx, y, hy, hadj⟩
      · obtain ⟨x, hx, y, hy, hadj⟩ := st.hM_adj (h2 ▸ hne); exact ⟨x, hx, y, Or.inl hy, hadj⟩
      · exact st.hM_adj hne
    hXM_disj := fun j ↦ by
      dsimp only [M']; split_ifs with hj
      · exact (st.hXM_disj iStar).union_right
          (hIL_disj_AB.mono_left (st.hX_sub.trans Set.subset_union_left))
      · exact st.hXM_disj j
    hA_cover := by
      rintro x (⟨hxA, hxD⟩ | hxL)
      · rcases st.hA_cover hxA with hxX | hxM
        · exact Or.inl hxX
        · rcases Set.mem_iUnion.mp hxM with ⟨j, hj⟩
          have hne : j ≠ iStar := fun hEq ↦ hxD ⟨hEq ▸ hj, hxA⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, by simp [M', hne, hj]⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨iStar, by simp [M', hxL]⟩)
    hMA_card := fun j ↦ by
      dsimp only [M']; split_ifs with hj
      · have heq : (st.M iStar ∪ (I ∪ LStar)) ∩ A' = LStar := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_union, A', D, Set.mem_sdiff]
          constructor
          · rintro ⟨hxM | (hxI | hxL), ⟨hxA, hxD⟩ | hxL'⟩
            · exact (hxD ⟨hxM, hxA⟩).elim
            · exact hxL'
            · exact (Set.disjoint_left.mp st.disj_AC hxA (hI_sub hxI)).elim
            · exact hxL'
            · exact (Set.disjoint_left.mp st.disj_AC hxA (hL_sub hxL)).elim
            · exact hxL'
          · intro hxL; exact ⟨Or.inr (Or.inr hxL), Or.inr hxL⟩
        rw [heq]; exact hL_sqrt
      · have hsub : st.M j ∩ A' ⊆ st.M j ∩ st.A := by
          rintro x ⟨hxM, ⟨hxA, _⟩ | hxL⟩
          · exact ⟨hxM, hxA⟩
          · exact (Set.disjoint_left.mp hIL_disj_AB (st.hM_sub j hxM) (Or.inr hxL)).elim
        exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))).trans (st.hMA_card j)
    hX_card := st.hX_card.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Set.ncard_le_ncard
        (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
        (Set.toFinite _)))
      (by positivity)) }, ?_⟩
  have hdisj_C'_IL : Disjoint C' (I ∪ LStar) :=
    (hdIO.symm.union_right hdLO.symm).mono_left hC'_sub_O
  have hIL_eq : (I ∪ LStar).ncard = I.ncard + LStar.ncard :=
    Set.ncard_union_eq hdIL (Set.toFinite _) (Set.toFinite _)
  have hC'_IL_le : C'.ncard + (I.ncard + LStar.ncard) ≤ st.C.ncard := by
    rw [← hIL_eq, ← Set.ncard_union_eq hdisj_C'_IL (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hC'_sub_C hIL_sub_C) (Set.toFinite _)
  have hA'_card : A'.ncard ≤ st.A.ncard + LStar.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right
      (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)) _)
  dsimp only [ASTState.measure]
  omega

/-- One-step dispatcher: from any `ASTState`, either return a valid `(2/3)`-separator of size
`≤ 2 h^{3/2} √n` or produce a strictly smaller `ASTState`. -/
private lemma ast_step_or_done {V : Type*} [Finite V] {G : SimpleGraph V} {h q : ℕ}
    (hh : 2 ≤ h) (hq_ge : 1 ≤ q)
    (hq_le : (q : ℝ) ≤ Real.sqrt ((Nat.card V : ℝ) / (h : ℝ)))
    (hq_gt : Real.sqrt ((Nat.card V : ℝ) / (h : ℝ)) < (q : ℝ) + 1)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin h)) G)
    (st : ASTState G h (Nat.card V) q) :
    (∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧
      (S.ncard : ℝ) ≤ 2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (Nat.card V : ℝ)) ∨
    (∃ st' : ASTState G h (Nat.card V) q, st'.measure < st.measure) := by
  classical
  let n := Nat.card V
  have hhq_le := mul_q_le_sqrt hh hq_le
  have hn_div := nat_div_q_add_one_le_sqrt hh hq_gt
  have hsq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  by_cases hall : ∀ comp : (G.induce st.C).ConnectedComponent,
      ((Subtype.val '' comp.supp : Set V).ncard : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ)
  · left
    refine ⟨st.A, isAlphaSeparator_two_thirds_of_state_parts
      st.disj_AB st.disj_AC st.disj_BC st.cover st.no_BC st.hB_card hall, ?_⟩
    have hA := st.A_ncard_le hq_gt hh
    have hc : (2 / 3 : ℝ) * (h : ℝ) + ((h : ℝ) - 1) ≤ 2 * (h : ℝ) := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    calc
      (st.A.ncard : ℝ) ≤ ((2 / 3 : ℝ) * (h : ℝ) + ((h : ℝ) - 1)) *
          (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := hA
      _ ≤ (2 * (h : ℝ)) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by ring
  · push Not at hall
    obtain ⟨comp₀, hcomp₀⟩ := hall
    by_cases hCeq : (Subtype.val '' comp₀.supp : Set V) = st.C
    · have hC_conn : (G.induce st.C).Connected := by
        obtain ⟨x₀, _⟩ := comp₀.nonempty_supp
        rw [SimpleGraph.connected_iff]
        refine ⟨fun x y ↦ ?_, ⟨x₀⟩⟩
        have hx : x.1 ∈ Subtype.val '' comp₀.supp := by rw [hCeq]; exact x.2
        have hy : y.1 ∈ Subtype.val '' comp₀.supp := by rw [hCeq]; exact y.2
        rcases hx with ⟨x', hx', hxx'⟩
        rcases hy with ⟨y', hy', hyy'⟩
        have hxx : x' = x := Subtype.ext hxx'
        have hyy : y' = y := Subtype.ext hyy'
        subst hxx; subst hyy
        exact SimpleGraph.ConnectedComponent.eq.mp
          (((comp₀.mem_supp_iff x').mp hx').trans ((comp₀.mem_supp_iff y').mp hy').symm)
      have hC_gt : (2 / 3 : ℝ) * (n : ℝ) < (st.C.ncard : ℝ) := by rwa [← hCeq]
      have hC_ne : st.C.Nonempty := by
        have hpos : 0 < st.C.ncard := by
          have : (0 : ℝ) < (st.C.ncard : ℝ) := lt_of_le_of_lt (by positivity) hC_gt
          exact_mod_cast this
        exact (Set.ncard_pos (Set.toFinite _)).mp hpos
      let N : Fin st.r → Set V := fun i ↦ {v ∈ st.C | ∃ u ∈ st.M i, G.Adj u v}
      by_cases hdrop : ∃ i₀ : Fin st.r, ¬ (N i₀).Nonempty
      · obtain ⟨i₀, hi₀_empty⟩ := hdrop
        exact Or.inr (ast_step_dropM st hC_gt i₀
          fun u v hu hv hadj ↦ hi₀_empty ⟨v, hv, u, hu, hadj⟩)
      · push Not at hdrop
        have hNsub : ∀ i : Fin st.r, N i ⊆ st.C := fun _ _ hx ↦ hx.1
        let distI : Fin st.r → st.C → ℕ := fun i v ↦ distToSet G st.C (N i) (hNsub i) (hdrop i) v
        by_cases hclose : ∃ v : st.C, ∀ i : Fin st.r, distI i v ≤ q
        · right
          obtain ⟨v₀, hv₀⟩ := hclose
          have hwalk_ex : ∀ i : Fin st.r, ∃ (u : st.C) (p : (G.induce st.C).Walk v₀ u),
              u.1 ∈ N i ∧ p.length ≤ q := fun i ↦ by
            obtain ⟨u, huN, p, hp⟩ := exists_walk_length_eq_distToSet hC_conn (hNsub i) (hdrop i) v₀
            exact ⟨u, p, huN, hp.le.trans (hv₀ i)⟩
          let uW : Fin st.r → st.C := fun i ↦ (hwalk_ex i).choose
          let pW : ∀ i : Fin st.r, (G.induce st.C).Walk v₀ (uW i) :=
            fun i ↦ (hwalk_ex i).choose_spec.choose
          have huW_mem : ∀ i : Fin st.r, (uW i).1 ∈ N i :=
            fun i ↦ (hwalk_ex i).choose_spec.choose_spec.1
          have hpW_len : ∀ i : Fin st.r, (pW i).length ≤ q :=
            fun i ↦ (hwalk_ex i).choose_spec.choose_spec.2
          let P : Set V := {v₀.1} ∪ ⋃ i : Fin st.r, Subtype.val '' {x : st.C | x ∈ (pW i).support}
          have hP_sub : P ⊆ st.C := by
            rintro x (rfl | hx); · exact v₀.2
            · rcases Set.mem_iUnion.mp hx with ⟨_, ⟨y, _, rfl⟩⟩; exact y.2
          have hP_conn : (G.induce P).Connected := by
            rw [SimpleGraph.connected_iff]
            refine ⟨?_, ⟨⟨v₀.1, Or.inl rfl⟩⟩⟩
            have hto : ∀ x : P, (G.induce P).Reachable ⟨v₀.1, Or.inl rfl⟩ x := by
              rintro ⟨x, rfl | hx⟩
              · exact SimpleGraph.Reachable.refl _
              · rcases Set.mem_iUnion.mp hx with ⟨i, ⟨y, hy, rfl⟩⟩
                let ι : G.induce st.C →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
                have hsub : ∀ z ∈ (((pW i).takeUntil y hy).map ι).support, z ∈ P := by
                  intro z hz
                  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
                  rcases hz with ⟨w, hw, rfl⟩
                  refine Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨w, ?_, rfl⟩⟩)
                  exact SimpleGraph.Walk.support_takeUntil_subset_support (pW i) hy hw
                exact reachable_induce_of_walk_subset (((pW i).takeUntil y hy).map ι) hsub
            exact fun x y ↦ (hto x).symm.trans (hto y)
          have hP_adj : ∀ i : Fin st.r, ∃ x ∈ st.M i, ∃ y ∈ P, G.Adj x y := fun i ↦ by
            obtain ⟨_, x, hxM, hxy⟩ := huW_mem i
            exact ⟨x, hxM, (uW i).1,
              Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨uW i, (pW i).end_mem_support, rfl⟩⟩), hxy⟩
          have hP_card : (P.ncard : ℝ) ≤ Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by
            have hP_tail : P ⊆ {v₀.1} ∪
                ⋃ i : Fin st.r, Subtype.val '' {x : st.C | x ∈ (pW i).support.tail} := by
              rintro x (hx0 | hx); · exact Or.inl hx0
              · rcases Set.mem_iUnion.mp hx with ⟨i, ⟨y, hy, rfl⟩⟩
                cases hsupp : (pW i).support with
                | nil => exact absurd hsupp (SimpleGraph.Walk.support_ne_nil _)
                | cons hd tl =>
                  have hhd : hd = v₀ := by
                    simpa [hsupp] using SimpleGraph.Walk.head_support (pW i)
                  change y ∈ (pW i).support at hy
                  rw [hsupp, List.mem_cons] at hy
                  rcases hy with rfl | hytl
                  · exact Or.inl (congrArg Subtype.val hhd)
                  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨y, by rw [hsupp]; exact hytl, rfl⟩⟩)
            have htail_card : ∀ i : Fin st.r,
                (Subtype.val '' {x : st.C | x ∈ (pW i).support.tail}).ncard ≤ q := fun i ↦ by
              calc
                (Subtype.val '' {x : st.C | x ∈ (pW i).support.tail}).ncard
                  ≤ ({x : st.C | x ∈ (pW i).support.tail}).ncard :=
                    Set.ncard_image_le (Set.toFinite _)
                _ = ((pW i).support.tail.toFinset : Set st.C).ncard := by congr 1; ext x; simp
                _ = (pW i).support.tail.toFinset.card := Set.ncard_coe_finset _
                _ ≤ (pW i).support.tail.length := List.toFinset_card_le _
                _ = (pW i).length := by
                    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
                _ ≤ q := hpW_len i
            have hP_nat : P.ncard ≤ 1 + st.r * q := by
              calc
                P.ncard ≤ ({v₀.1} ∪ ⋃ i : Fin st.r,
                    Subtype.val '' {x : st.C | x ∈ (pW i).support.tail}).ncard :=
                  Set.ncard_le_ncard hP_tail (Set.toFinite _)
                _ ≤ ({v₀.1} : Set V).ncard + (⋃ i : Fin st.r,
                    Subtype.val '' {x : st.C | x ∈ (pW i).support.tail}).ncard :=
                  Set.ncard_union_le _ _
                _ ≤ 1 + ∑ i : Fin st.r,
                    (Subtype.val '' {x : st.C | x ∈ (pW i).support.tail}).ncard := by
                  rw [Set.ncard_singleton]; exact Nat.add_le_add_left (ncard_iUnion_fin_le _) 1
                _ ≤ 1 + ∑ _i : Fin st.r, q :=
                  Nat.add_le_add_left (Finset.sum_le_sum (fun i _ ↦ htail_card i)) 1
                _ = 1 + st.r * q := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have h1 : 1 + st.r * q ≤ h * q := by
              calc 1 + st.r * q ≤ q + st.r * q := by omega
                _ = (st.r + 1) * q := by ring
                _ ≤ h * q := Nat.mul_le_mul_right q st.hr
            exact (by exact_mod_cast (hP_nat.trans h1) : (P.ncard : ℝ) ≤ (h : ℝ) * (q : ℝ)).trans
              hhq_le
          exact ast_step_addP st hfree hP_sub ⟨v₀.1, Or.inl rfl⟩ hP_conn hP_adj hP_card
        · -- CASE 2: `∀ v : st.C, ∃ i : Fin st.r, q < distI i v`.
          push Not at hclose
          have hr_pos : 0 < st.r := by
            obtain ⟨v₀, hv₀⟩ := hC_ne
            obtain ⟨i, _⟩ := hclose ⟨v₀, hv₀⟩
            exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
          let Bq : Fin st.r → Set V := fun i ↦ {x ∈ st.C | ∃ hx : x ∈ st.C, distI i ⟨x, hx⟩ ≤ q}
          let Oq : Fin st.r → Set V := fun i ↦ st.C \ Bq i
          have hsum_Oq : st.C.ncard ≤ ∑ i : Fin st.r, (Oq i).ncard := by
            refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (ncard_iUnion_fin_le Oq)
            intro x hx
            obtain ⟨i, hi⟩ := hclose ⟨x, hx⟩
            exact Set.mem_iUnion.mpr ⟨i, hx, by rintro ⟨_, _, hle⟩; omega⟩
          have hex_i : ∃ i : Fin st.r, st.C.ncard ≤ st.r * (Oq i).ncard := by
            by_contra hall_lt; push Not at hall_lt
            have hsum_lt : ∑ i : Fin st.r, st.r * (Oq i).ncard < ∑ _i : Fin st.r, st.C.ncard :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩ (fun i _ ↦ hall_lt i)
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul] at hsum_lt
            have := Nat.mul_le_mul_left st.r hsum_Oq; omega
          obtain ⟨iStar, hiStar⟩ := hex_i
          let L : Fin (q + 1) → Set V := fun d ↦
            {x ∈ st.C | ∃ hx : x ∈ st.C, distI iStar ⟨x, hx⟩ = d.1}
          have hL_sum : ∑ d : Fin (q + 1), (L d).ncard = (Bq iStar).ncard := by
            let _ : Fintype V := Fintype.ofFinite V
            have hcoe : (Bq iStar).toFinset =
                (Finset.univ : Finset (Fin (q + 1))).biUnion (fun d ↦ (L d).toFinset) := by
              ext x; simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
                L, Bq, Set.mem_ofPred_eq]
              exact ⟨fun ⟨hx, _, hle⟩ ↦ ⟨⟨distI iStar ⟨x, hx⟩, Nat.lt_succ_of_le hle⟩, hx, hx, rfl⟩,
                fun ⟨d, hx, _, hEq⟩ ↦ ⟨hx, hx, hEq.le.trans (Nat.lt_succ_iff.mp d.2)⟩⟩
            rw [Set.ncard_eq_toFinset_card', hcoe, Finset.card_biUnion]
            · exact Finset.sum_congr rfl (fun d _ ↦ Set.ncard_eq_toFinset_card' _)
            · intro d₁ _ d₂ _ hne
              refine Set.disjoint_toFinset.mpr (Set.disjoint_left.mpr ?_)
              rintro x ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hne (Fin.ext (h1.symm.trans h2))
          have hex_d : ∃ d : Fin (q + 1), (q + 1) * (L d).ncard ≤ (Bq iStar).ncard := by
            by_contra hall_gt; push Not at hall_gt
            have hsum_gt : ∑ _d : Fin (q + 1), (Bq iStar).ncard <
                ∑ d : Fin (q + 1), (q + 1) * (L d).ncard :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.succ_pos q⟩, Finset.mem_univ _⟩
                (fun d _ ↦ hall_gt d)
            rw [← Finset.mul_sum, hL_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul] at hsum_gt
            omega
          obtain ⟨dStar, hdStar⟩ := hex_d
          let LStar : Set V := L dStar
          let I : Set V := {x ∈ st.C | ∃ hx : x ∈ st.C, distI iStar ⟨x, hx⟩ < dStar.1}
          let O : Set V := {x ∈ st.C | ∃ hx : x ∈ st.C, dStar.1 < distI iStar ⟨x, hx⟩}
          have hL_sub : LStar ⊆ st.C := fun _ hx ↦ hx.1
          have hI_sub : I ⊆ st.C := fun _ hx ↦ hx.1
          have hO_sub : O ⊆ st.C := fun _ hx ↦ hx.1
          have hdIL : Disjoint I LStar :=
            Set.disjoint_left.mpr (by rintro _ ⟨_, _, h1⟩ ⟨_, _, h2⟩; omega)
          have hdIO : Disjoint I O :=
            Set.disjoint_left.mpr (by rintro _ ⟨_, _, h1⟩ ⟨_, _, h2⟩; omega)
          have hdLO : Disjoint LStar O :=
            Set.disjoint_left.mpr (by rintro _ ⟨_, _, h1⟩ ⟨_, _, h2⟩; omega)
          have hcovC : I ∪ LStar ∪ O = st.C := by
            ext x; simp only [Set.mem_union, I, LStar, L, O, Set.mem_ofPred_eq]
            constructor
            · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
            · intro hx
              rcases lt_trichotomy (distI iStar ⟨x, hx⟩) dStar.1 with hlt | hEq | hgt
              · exact Or.inl (Or.inl ⟨hx, hx, hlt⟩)
              · exact Or.inl (Or.inr ⟨hx, hx, hEq⟩)
              · exact Or.inr ⟨hx, hx, hgt⟩
          have hOq_sub_O : Oq iStar ⊆ O := by
            rintro x ⟨hxC, hxBq⟩
            refine ⟨hxC, hxC, ?_⟩
            have hgt : q < distI iStar ⟨x, hxC⟩ := by
              by_contra hle; exact hxBq ⟨hxC, hxC, Nat.le_of_not_lt hle⟩
            have := Nat.lt_succ_iff.mp dStar.2; omega
          have hBq_le_C : (Bq iStar).ncard ≤ st.C.ncard :=
            Set.ncard_le_ncard (fun _ hx ↦ hx.1) (Set.toFinite _)
          have hC_le_n : st.C.ncard ≤ n := by
            simpa [Set.ncard_univ, n] using
              Set.ncard_le_ncard (Set.subset_univ st.C) (Set.toFinite _)
          have hL_sqrt : (LStar.ncard : ℝ) ≤ Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by
            have h1 : ((q : ℝ) + 1) * (LStar.ncard : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hdStar.trans (hBq_le_C.trans hC_le_n)
            exact ((le_div_iff₀ hsq_pos).mpr (by linarith)).trans hn_div
          have hL_le_O : (LStar.ncard : ℝ) ≤ ((h : ℝ) / ((q : ℝ) + 1)) * (O.ncard : ℝ) := by
            have hnat : (q + 1) * LStar.ncard ≤ h * O.ncard :=
              hdStar.trans (hBq_le_C.trans (hiStar.trans
                (Nat.mul_le_mul st.hr.le (Set.ncard_le_ncard hOq_sub_O (Set.toFinite _)))))
            have hr' : ((q : ℝ) + 1) * (LStar.ncard : ℝ) ≤ (h : ℝ) * (O.ncard : ℝ) := by
              exact_mod_cast hnat
            rw [div_mul_eq_mul_div, le_div_iff₀ hsq_pos]; linarith
          have hno_IO : ∀ ⦃u v : V⦄, u ∈ I → v ∈ O → ¬ G.Adj u v := by
            rintro u v ⟨huC, _, hu_lt⟩ ⟨hvC, _, hv_gt⟩ hadj
            have hstep := distToSet_le_of_adj hC_conn (hNsub iStar) (hdrop iStar)
              (v := ⟨v, hvC⟩) (w := ⟨u, huC⟩) hadj.symm
            dsimp only [distI] at hu_lt hv_gt
            omega
          have hno_MO : ∀ ⦃u v : V⦄, u ∈ st.M iStar → v ∈ O → ¬ G.Adj u v := by
            rintro u v huM ⟨hvC, _, hv_gt⟩ hadj
            have h0 := distToSet_eq_zero_of_mem (G := G) (hNsub iStar) (hdrop iStar)
              (v := ⟨v, hvC⟩) ⟨hvC, u, huM, hadj⟩
            dsimp only [distI] at hv_gt
            omega
          let CL : Set V := st.C \ LStar
          by_cases hall' : ∀ comp : (G.induce CL).ConnectedComponent,
              ((Subtype.val '' comp.supp : Set V).ncard : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ)
          · left
            refine ⟨st.A ∪ LStar, isAlphaSeparator_two_thirds_of_state_parts
              (st.disj_AB.union_left (st.disj_BC.symm.mono_left hL_sub))
              ((st.disj_AC.mono_right Set.sdiff_subset).union_left disjoint_sdiff_self_right)
              (st.disj_BC.mono_right Set.sdiff_subset)
              (by
                ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true]
                have hxU : x ∈ st.A ∪ st.B ∪ st.C := by rw [st.cover]; trivial
                rcases hxU with (hxA | hxB) | hxC
                · exact Or.inl (Or.inl (Or.inl hxA))
                · exact Or.inl (Or.inr hxB)
                · by_cases hxL : x ∈ LStar
                  · exact Or.inl (Or.inl (Or.inr hxL))
                  · exact Or.inr ⟨hxC, hxL⟩)
              (fun u v hu hv ↦ st.no_BC hu hv.1) st.hB_card hall', ?_⟩
            have hAL : ((st.A ∪ LStar).ncard : ℝ) ≤ (st.A.ncard : ℝ) + (LStar.ncard : ℝ) := by
              exact_mod_cast Set.ncard_union_le st.A LStar
            have hA := st.A_ncard_le hq_gt hh
            have hc : (2 / 3 : ℝ) * (h : ℝ) + ((h : ℝ) - 1) + 1 ≤ 2 * (h : ℝ) := by
              have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
              linarith
            calc
              ((st.A ∪ LStar).ncard : ℝ) ≤ (st.A.ncard : ℝ) + (LStar.ncard : ℝ) := hAL
              _ ≤ ((2 / 3 : ℝ) * (h : ℝ) + ((h : ℝ) - 1) + 1) *
                    (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := by linarith
              _ ≤ (2 * (h : ℝ)) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) :=
                    mul_le_mul_of_nonneg_right hc (by positivity)
              _ = 2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by ring
          · right
            push Not at hall'
            obtain ⟨comp', hcomp'⟩ := hall'
            let C' : Set V := Subtype.val '' comp'.supp
            have hC'_sub_CL : C' ⊆ CL := by rintro _ ⟨x, _, rfl⟩; exact x.2
            have hno_CL_C' : ∀ ⦃u v : V⦄, u ∈ CL \ C' → v ∈ C' → ¬ G.Adj u v := by
              rintro u v ⟨huCL, huC'⟩ ⟨y, hy, rfl⟩ hadj
              have hreach : (G.induce CL).Reachable ⟨u, huCL⟩ y := SimpleGraph.Adj.reachable hadj
              have hu_mem : ⟨u, huCL⟩ ∈ comp'.supp := (comp'.mem_supp_iff _).mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans
                  ((comp'.mem_supp_iff y).mp hy))
              exact huC' ⟨⟨u, huCL⟩, hu_mem, rfl⟩
            have hC'_dich : C' ⊆ I ∨ C' ⊆ O := by
              obtain ⟨⟨x₀, hx₀CL⟩, hx₀⟩ := comp'.nonempty_supp
              have hx₀_ne : distI iStar ⟨x₀, hx₀CL.1⟩ ≠ dStar.1 := fun hEq ↦
                hx₀CL.2 ⟨hx₀CL.1, hx₀CL.1, hEq⟩
              have hsame : ∀ (Ps : Set V), (∀ ⦃u v : V⦄, u ∈ Ps → v ∈ CL \ Ps → ¬ G.Adj u v) →
                  x₀ ∈ Ps → C' ⊆ Ps := fun Ps hno hx₀P ↦ by
                rintro _ ⟨y, hy, rfl⟩
                obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
                  (((comp'.mem_supp_iff _).mp hx₀).trans ((comp'.mem_supp_iff _).mp hy).symm)
                have hwalk : ∀ {a b : CL}, (G.induce CL).Walk a b → a.1 ∈ Ps → b.1 ∈ Ps := by
                  intro a b q; induction q with
                  | nil => exact id
                  | @cons u w _ huw _ ihq =>
                    intro huP; apply ihq; by_contra hwP; exact hno huP ⟨w.2, hwP⟩ huw
                exact hwalk p hx₀P
              rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
              · left
                refine hsame I (fun u v huI ⟨hvCL, hvI⟩ hadj ↦ ?_) ⟨hx₀CL.1, hx₀CL.1, hlt⟩
                have hvO : v ∈ O := by
                  refine ⟨hvCL.1, hvCL.1, ?_⟩
                  have hne : distI iStar ⟨v, hvCL.1⟩ ≠ dStar.1 := fun hEq ↦
                    hvCL.2 ⟨hvCL.1, hvCL.1, hEq⟩
                  have hnl : ¬ distI iStar ⟨v, hvCL.1⟩ < dStar.1 := fun h ↦ hvI ⟨hvCL.1, hvCL.1, h⟩
                  omega
                exact hno_IO huI hvO hadj
              · right
                refine hsame O (fun u v huO ⟨hvCL, hvO⟩ hadj ↦ ?_) ⟨hx₀CL.1, hx₀CL.1, hgt⟩
                have hvI : v ∈ I := by
                  refine ⟨hvCL.1, hvCL.1, ?_⟩
                  have hne : distI iStar ⟨v, hvCL.1⟩ ≠ dStar.1 := fun hEq ↦
                    hvCL.2 ⟨hvCL.1, hvCL.1, hEq⟩
                  have hng : ¬ dStar.1 < distI iStar ⟨v, hvCL.1⟩ := fun h ↦ hvO ⟨hvCL.1, hvCL.1, h⟩
                  omega
                exact hno_IO hvI huO hadj.symm
            rcases hC'_dich with hC'_I | hC'_O
            · have hO_sub_rest : O ⊆ CL \ C' := fun x hxO ↦
                ⟨⟨hO_sub hxO, Set.disjoint_right.mp hdLO hxO⟩,
                 fun hxC' ↦ Set.disjoint_left.mp hdIO (hC'_I hxC') hxO⟩
              have hO_pos : 1 ≤ O.ncard := by
                have hOq_pos : 1 ≤ (Oq iStar).ncard := by
                  have hCpos : 1 ≤ st.C.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hC_ne
                  by_contra h0
                  have hEq0 : (Oq iStar).ncard = 0 := by omega
                  rw [hEq0, mul_zero] at hiStar; omega
                exact hOq_pos.trans (Set.ncard_le_ncard hOq_sub_O (Set.toFinite _))
              exact ast_step_case2A st hL_sub hO_sub hC'_sub_CL hO_sub_rest hno_CL_C' hcomp'
                hL_le_O hO_pos
            · have hM'_conn : (G.induce (st.M iStar ∪ (I ∪ LStar))).Connected := by
                refine connected_union_of_forall_reachable (st.hM_conn iStar) (fun w hw ↦ ?_)
                have hwC : w ∈ st.C := (Set.union_subset hI_sub hL_sub) hw
                have hw_le : distI iStar ⟨w, hwC⟩ ≤ dStar.1 := by
                  rcases hw with ⟨_, _, hlt⟩ | ⟨_, _, hEq⟩ <;> omega
                obtain ⟨u, huN, p, hp⟩ :=
                  exists_walk_length_eq_distToSet hC_conn (hNsub iStar) (hdrop iStar) ⟨w, hwC⟩
                have ⟨_, x, hxM, hxu⟩ := huN
                let ι : G.induce st.C →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
                have hsupp : ∀ z ∈ (p.map ι).support, z ∈ st.M iStar ∪ (I ∪ LStar) := by
                  intro z hz
                  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
                  rcases hz with ⟨y, hy, rfl⟩
                  have hyle := (distToSet_le_of_mem_shortest_walk (hNsub iStar) (hdrop iStar)
                    huN p hp hy).trans hw_le
                  rcases lt_or_eq_of_le hyle with hlt | hEq
                  · exact Or.inr (Or.inl ⟨y.2, y.2, hlt⟩)
                  · exact Or.inr (Or.inr ⟨y.2, y.2, hEq⟩)
                have hwu := reachable_induce_of_walk_subset (p.map ι) hsupp
                have hux : (G.induce (st.M iStar ∪ (I ∪ LStar))).Adj
                    ⟨u.1, hsupp u.1 (p.map ι).end_mem_support⟩ ⟨x, Or.inl hxM⟩ := hxu.symm
                exact ⟨x, hxM, hwu.trans hux.reachable⟩
              have hIL_pos : 1 ≤ (I ∪ LStar).ncard := by
                have hNpos : 1 ≤ (N iStar).ncard :=
                  (Set.ncard_pos (Set.toFinite _)).mpr (hdrop iStar)
                refine hNpos.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
                intro x hxN
                have h0 : distI iStar ⟨x, hxN.1⟩ = 0 :=
                  distToSet_eq_zero_of_mem (G := G) (hNsub iStar) (hdrop iStar)
                    (v := ⟨x, hxN.1⟩) hxN
                rcases Nat.eq_zero_or_pos dStar.1 with h0' | hpos'
                · exact Or.inr ⟨hxN.1, hxN.1, h0.trans h0'.symm⟩
                · exact Or.inl ⟨hxN.1, hxN.1, h0.symm ▸ hpos'⟩
              have hno_OC' : ∀ ⦃u v : V⦄, u ∈ O \ C' → v ∈ C' → ¬ G.Adj u v := fun u v hu hv ↦
                hno_CL_C' ⟨⟨hO_sub hu.1, Set.disjoint_right.mp hdLO hu.1⟩, hu.2⟩ hv
              exact ast_step_case2B st iStar hI_sub hL_sub hO_sub hdIL hdIO hdLO hcovC hC'_O
                hno_IO hno_MO hno_OC' hcomp' hL_sqrt hM'_conn hIL_pos
    · exact Or.inr (ast_step_shrinkC st comp₀ hcomp₀ hCeq)

/-- Strong induction driver wrapping `ast_step_or_done`. -/
private lemma ast_descent {V : Type*} [Finite V] {G : SimpleGraph V} {h q : ℕ}
    (hh : 2 ≤ h) (hq_ge : 1 ≤ q)
    (hq_le : (q : ℝ) ≤ Real.sqrt ((Nat.card V : ℝ) / (h : ℝ)))
    (hq_gt : Real.sqrt ((Nat.card V : ℝ) / (h : ℝ)) < (q : ℝ) + 1)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin h)) G) :
    ∀ (m : ℕ) (st : ASTState G h (Nat.card V) q), st.measure ≤ m →
      ∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧
        (S.ncard : ℝ) ≤ 2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro st hm
    rcases ast_step_or_done hh hq_ge hq_le hq_gt hfree st with hdone | ⟨st', hlt⟩
    · exact hdone
    · exact ih st'.measure (lt_of_lt_of_le hlt hm) st' le_rfl

/-- **Alon–Seymour–Thomas Minor-Free Separator Theorem** (`thm:minor-separator`,
`main.tex:661-663`): every finite $K_h$-minor-free graph `G` on `n` vertices admits a
`(2/3)`-balanced separator `S` of cardinality at most `2 * h^{3/2} * √n`. -/
theorem exists_alphaSeparator_of_not_isMinor_completeGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {h : ℕ}
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin h)) G) :
    ∃ S : Set V, IsAlphaSeparator G (2 / 3) S ∧
      (S.ncard : ℝ) ≤ 2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
  let n := Nat.card V
  rcases h with _ | _ | h'
  · exfalso
    exact hfree ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0⟩
  · by_cases hne : Nonempty V
    · exfalso
      obtain ⟨v₀⟩ := hne
      exact hfree (SimpleGraph.IsMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ v₀)
        (fun a b _ ↦ Fin.ext (by omega)) (fun a b hab ↦ (hab (Fin.ext (by omega))).elim))
    · have _ : IsEmpty V := not_nonempty_iff.mp hne
      refine ⟨Set.univ, isAlphaSeparator_univ G (by norm_num), ?_⟩
      have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty V›)
      rw [Set.ncard_univ, hcard0]
      simp
  · set h := h' + 2
    have hh : 2 ≤ h := Nat.le_add_left 2 h'
    by_cases hnh : n < h
    · refine ⟨Set.univ, isAlphaSeparator_univ G (by norm_num), ?_⟩
      rw [Set.ncard_univ]
      have hle_h : (n : ℝ) ≤ (h : ℝ) := by exact_mod_cast hnh.le
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (h : ℝ) := Real.sqrt_le_sqrt hle_h
      have h1 : (1 : ℝ) ≤ 2 * (h : ℝ) := by
        have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      calc
        (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
        _ = 1 * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) := (one_mul _).symm
        _ ≤ (2 * (h : ℝ)) * (Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * (h : ℝ) * Real.sqrt (h : ℝ) * Real.sqrt (n : ℝ) := by ring
    · have hge : h ≤ n := Nat.le_of_not_lt hnh
      let q : ℕ := ⌊Real.sqrt ((n : ℝ) / (h : ℝ))⌋₊
      have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / (h : ℝ) := by
        rw [one_le_div hh_pos]; exact_mod_cast hge
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (h : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hratio_ge1
      have hq_ge : 1 ≤ q := Nat.le_floor (by simpa using hsqrt_ge1)
      have hq_le : (q : ℝ) ≤ Real.sqrt ((n : ℝ) / (h : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
      have hq_gt : Real.sqrt ((n : ℝ) / (h : ℝ)) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      let st₀ : ASTState G h n q :=
        { A := ∅, B := ∅, C := Set.univ, X := ∅, r := 0, M := fun i ↦ i.elim0, hr := by omega
          disj_AB := Set.disjoint_empty _, disj_AC := Set.empty_disjoint _
          disj_BC := Set.empty_disjoint _, cover := by simp, no_BC := fun _ _ hu ↦ hu.elim
          hB_card := by simp [mul_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) (Nat.cast_nonneg n)]
          hX_sub := Set.Subset.refl _, hM_sub := fun i ↦ i.elim0, hM_ne := fun i ↦ i.elim0
          hM_conn := fun i ↦ i.elim0, hM_disj := fun i ↦ i.elim0, hM_adj := fun i ↦ i.elim0
          hXM_disj := fun i ↦ i.elim0, hA_cover := Set.empty_subset _
          hMA_card := fun i ↦ i.elim0, hX_card := by simp }
      exact ast_descent hh hq_ge hq_le hq_gt hfree st₀.measure st₀ le_rfl

/-- **Theorem `thm:minor-separator` (hereditary graph form)** (`main.tex:661-663`): every finite
$K_h$-minor-free graph `G` is `(2/3, minorFreeSepBound h)`-balanced-separable. -/
theorem isAlphaBalancedSeparable_of_not_isMinor_completeGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {h : ℕ}
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin h)) G) :
    IsAlphaBalancedSeparable G (2 / 3) (minorFreeSepBound h) := by
  refine isAlphaBalancedSeparable_of_forall (fun X ↦ ?_)
  have hfreeX : ¬ SimpleGraph.IsMinor (completeGraph (Fin h)) (G.induce X) := fun hmin ↦
    hfree (hmin.trans
      (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h)))
  obtain ⟨S, hS, hScard⟩ := exists_alphaSeparator_of_not_isMinor_completeGraph hfreeX
  exact ⟨S, hS, Nat.le_floor hScard⟩

/-- **Theorem `thm:minor-separator` (class form)** (`main.tex:661-663`): for every `h : ℕ`, the
class of finite $K_h$-minor-free graphs is `(2/3, minorFreeSepBound h)`-balanced-separable. -/
theorem isClassAlphaBalancedSeparable_minorFree (h : ℕ) :
    IsClassAlphaBalancedSeparable
      (fun {X : Type} (G : SimpleGraph X) ↦
        Finite X ∧ ¬ SimpleGraph.IsMinor (completeGraph (Fin h)) G)
      (2 / 3) (minorFreeSepBound h) := by
  refine isClassAlphaBalancedSeparable_of_hereditary (isHereditaryClass_of_forall ?_) ?_
  · intro X G ⟨hfin, hfree⟩ U
    exact ⟨inferInstance, fun hmin ↦ hfree (hmin.trans
      (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h)))⟩
  · intro X G ⟨hfin, hfree⟩
    obtain ⟨S, hS, hScard⟩ := exists_alphaSeparator_of_not_isMinor_completeGraph hfree
    exact ⟨S, hS, Nat.le_floor hScard⟩

end AlonSeymourThomas

end Papers.arxiv_2608_04583
