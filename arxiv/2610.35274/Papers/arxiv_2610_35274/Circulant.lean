module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elie Feinsilber, "Regular Graphs Without
   Isomorphic Bisections", arXiv:2610.35274, https://arxiv.org/abs/2610.35274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Triangle-Free Connected Circulants and Induced Matchings

This module formalizes the circulant graph construction (`lem:circulant`), the even- and
odd-degree circulant jump sets, and the greedy induced matching bound used in the proof of
`thm:main` in Elie Feinsilber's *Regular Graphs Without Isomorphic Bisections*
(`arXiv:2610.35274`).

## Main declarations

* `Papers.«arxiv-2610.35274».circulantMiddleInterval`: the middle-third jump set `I_m` in
  `ZMod m`, with sum-freeness and negation invariance.
* `Papers.«arxiv-2610.35274».circulantGraph_cliqueFree_three`,
  `Papers.«arxiv-2610.35274».circulantGraph_connected_of_consecutive`,
  `Papers.«arxiv-2610.35274».circulantGraph_isRegularOfDegree`: triangle-freeness, connectivity,
  and regularity (`lem:circulant`), plus `two_mul_card_edgeFinset_of_isRegularOfDegree` and
  `card_edgeFinset_circulantGraph`.
* `Papers.«arxiv-2610.35274».evenCirculantFinset` and
  `Papers.«arxiv-2610.35274».oddCirculantFinset`: the explicit `d`-element circulant jump sets for
  even `d ≥ 6` (`m ≥ 3d + 7`) and odd `d ≥ 7` (`m ≥ 2d(d - 1)` even).
* `Papers.«arxiv-2610.35274».exists_inducedMatching_of_isRegularOfDegree` and
  `Papers.«arxiv-2610.35274».oddCirculant_exists_inducedMatching`: greedy induced matching of size
  `(d - 1) / 2` in `d`-regular graphs and in the odd-degree circulant graph.

## Source correspondence

Corresponds to `main.tex`:
* Circulant setup and `lem:circulant` (L162-177).
* Even and odd circulant jump sets and greedy induced matching in `thm:main` (L209-227).
-/

public section

namespace Papers.arxiv_2610_35274

open SimpleGraph
open scoped Pointwise

section MiddleInterval

/-- The middle-third residue set `I_m` in `ZMod m`, consisting of residues represented by integers
`x` satisfying `m < 3 * x < 2 * m`. -/
def circulantMiddleInterval (m : ℕ) : Set (ZMod m) :=
  {s : ZMod m | ∃ x : ℤ, (m : ℤ) < 3 * x ∧ 3 * x < 2 * (m : ℤ) ∧ (x : ZMod m) = s}

/-- Definitional expansion of `circulantMiddleInterval`. -/
theorem circulantMiddleInterval_def (m : ℕ) :
    circulantMiddleInterval m =
      {s : ZMod m | ∃ x : ℤ, (m : ℤ) < 3 * x ∧ 3 * x < 2 * (m : ℤ) ∧ (x : ZMod m) = s} := by
  ext s
  rfl

/-- Membership characterization for `circulantMiddleInterval`. -/
@[simp, grind =]
theorem mem_circulantMiddleInterval_iff (m : ℕ) (s : ZMod m) :
    s ∈ circulantMiddleInterval m ↔
      ∃ x : ℤ, (m : ℤ) < 3 * x ∧ 3 * x < 2 * (m : ℤ) ∧ (x : ZMod m) = s :=
  Iff.rfl

/-- For `m ≥ 3`, `0` does not lie in `circulantMiddleInterval m`. -/
theorem zero_notMem_circulantMiddleInterval {m : ℕ} (hm : 3 ≤ m) :
    (0 : ZMod m) ∉ circulantMiddleInterval m := by
  rintro ⟨x, hx1, hx2, hx0⟩
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x m).mp hx0
  have hm0 : (0 : ℤ) < m := by omega
  have hk_pos : 0 < k := by nlinarith
  nlinarith

/-- `circulantMiddleInterval m` is closed under negation. -/
theorem neg_mem_circulantMiddleInterval {m : ℕ} {s : ZMod m}
    (hs : s ∈ circulantMiddleInterval m) :
    -s ∈ circulantMiddleInterval m := by
  obtain ⟨x, hx1, hx2, rfl⟩ := hs
  refine ⟨(m : ℤ) - x, by omega, by omega, ?_⟩
  push_cast
  simp

/-- `circulantMiddleInterval m` is sum-free modulo `m` when `m ≥ 3`. -/
theorem add_notMem_circulantMiddleInterval {m : ℕ} (hm : 3 ≤ m) {s₁ s₂ : ZMod m}
    (hs₁ : s₁ ∈ circulantMiddleInterval m) (hs₂ : s₂ ∈ circulantMiddleInterval m) :
    s₁ + s₂ ∉ circulantMiddleInterval m := by
  rintro ⟨x₃, hx₃_lo, hx₃_hi, hsum⟩
  obtain ⟨x₁, hx₁_lo, hx₁_hi, rfl⟩ := hs₁
  obtain ⟨x₂, hx₂_lo, hx₂_hi, rfl⟩ := hs₂
  have hzero : ((x₁ + x₂ - x₃ : ℤ) : ZMod m) = 0 := by
    push_cast
    rw [hsum, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x₁ + x₂ - x₃) m).mp hzero
  have hm0 : (0 : ℤ) < m := by omega
  have hlo : (0 : ℤ) < 3 * ((m : ℤ) * k) := by rw [← hk]; omega
  have hhi : 3 * ((m : ℤ) * k) < 3 * (m : ℤ) := by rw [← hk]; omega
  have hk_pos : 0 < k := by nlinarith
  nlinarith

/-- No three elements of `circulantMiddleInterval m` sum to `0` modulo `m` when `m ≥ 3`. -/
theorem sum_three_ne_zero_of_mem_circulantMiddleInterval {m : ℕ} (hm : 3 ≤ m)
    {s₁ s₂ s₃ : ZMod m} (hs₁ : s₁ ∈ circulantMiddleInterval m)
    (hs₂ : s₂ ∈ circulantMiddleInterval m) (hs₃ : s₃ ∈ circulantMiddleInterval m) :
    s₁ + s₂ + s₃ ≠ 0 := by
  intro hsum
  have hmem : s₁ + s₂ ∈ circulantMiddleInterval m := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact neg_mem_circulantMiddleInterval hs₃
  exact add_notMem_circulantMiddleInterval hm hs₁ hs₂ hmem

end MiddleInterval

section CirculantLemma

private theorem mem_of_circulantGraph_adj {m : ℕ} {S : Set (ZMod m)} (hneg : -S = S)
    {u v : ZMod m} (hadj : (circulantGraph S).Adj u v) : v - u ∈ S := by
  rw [circulantGraph_adj] at hadj
  rcases hadj.2 with h | h
  · have hmem : -(u - v) ∈ -S := Set.neg_mem_neg.mpr h
    rw [hneg, neg_sub] at hmem
    exact hmem
  · exact h

/-- A circulant graph over `ZMod m` (`m ≥ 3`) with symmetric jump set `S ⊆ I_m` is
triangle-free. -/
theorem circulantGraph_cliqueFree_three {m : ℕ} (hm : 3 ≤ m) {S : Set (ZMod m)}
    (hneg : -S = S) (hsub : S ⊆ circulantMiddleInterval m) :
    (circulantGraph S).CliqueFree 3 := by
  intro t ht
  rw [is3Clique_iff] at ht
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := ht
  have hs₁ : y - x ∈ S := mem_of_circulantGraph_adj hneg hxy
  have hs₂ : z - y ∈ S := mem_of_circulantGraph_adj hneg hyz
  have hs₃ : x - z ∈ S := mem_of_circulantGraph_adj hneg hxz.symm
  have hsum : (y - x) + (z - y) + (x - z) = 0 := by
    rw [add_comm (y - x), sub_add_sub_cancel, sub_add_sub_cancel, sub_self]
  exact sum_three_ne_zero_of_mem_circulantMiddleInterval hm
    (hsub hs₁) (hsub hs₂) (hsub hs₃) hsum

/-- A circulant graph over `ZMod m` (`m ≥ 3`) with jump set `S ⊆ I_m` containing two consecutive
integers modulo `m` is connected. -/
theorem circulantGraph_connected_of_consecutive {m : ℕ} (hm : 3 ≤ m) {S : Set (ZMod m)}
    (hsub : S ⊆ circulantMiddleInterval m) {a : ℤ} (ha : (a : ZMod m) ∈ S)
    (ha1 : ((a + 1 : ℤ) : ZMod m) ∈ S) :
    (circulantGraph S).Connected := by
  have ha_ne : (a : ZMod m) ≠ 0 := by
    intro h0
    exact zero_notMem_circulantMiddleInterval hm (h0 ▸ hsub ha)
  have ha1_ne : ((a + 1 : ℤ) : ZMod m) ≠ 0 := by
    intro h0
    exact zero_notMem_circulantMiddleInterval hm (h0 ▸ hsub ha1)
  have hstep : ∀ x : ZMod m, (circulantGraph S).Reachable x (x + 1) := by
    intro x
    have h1 : (circulantGraph S).Adj x (x + ((a + 1 : ℤ) : ZMod m)) := by
      rw [circulantGraph_adj]
      refine ⟨fun h ↦ ha1_ne ?_, Or.inr ?_⟩
      · simpa using sub_eq_zero.mpr h.symm
      · simpa using ha1
    have h2 : (circulantGraph S).Adj (x + ((a + 1 : ℤ) : ZMod m)) (x + 1) := by
      rw [circulantGraph_adj]
      refine ⟨fun h ↦ ha_ne ?_, Or.inl ?_⟩
      · have hsub0 : (x + ((a + 1 : ℤ) : ZMod m)) - (x + 1) = 0 := sub_eq_zero.mpr h
        push_cast at hsub0
        simpa [add_assoc, add_comm, add_left_comm] using hsub0
      · push_cast
        simpa [add_assoc, add_comm, add_left_comm] using ha
    exact h1.reachable.trans h2.reachable
  have hreach_nat : ∀ k : ℕ, (circulantGraph S).Reachable 0 (k : ZMod m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ih.trans (hstep (k : ZMod m))
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun y ↦ ?_⟩
  have : NeZero m := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val y]
  exact hreach_nat y.val

/-- A circulant graph over `ZMod m` (`m ≠ 0`) with symmetric jump finset `S` excluding `0` is
`S.card`-regular. -/
theorem circulantGraph_isRegularOfDegree {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hzero : (0 : ZMod m) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    [DecidableRel (circulantGraph (S : Set (ZMod m))).Adj] :
    (circulantGraph (S : Set (ZMod m))).IsRegularOfDegree S.card := by
  intro v
  let G := circulantGraph (S : Set (ZMod m))
  have hnf : G.neighborFinset v = S.image (v + ·) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_image]
    simp only [G, circulantGraph_adj, Finset.mem_coe]
    constructor
    · rintro ⟨_, hmem | hmem⟩
      · refine ⟨w - v, ?_, add_sub_cancel v w⟩
        have h' := hneg (v - w) hmem
        rwa [neg_sub] at h'
      · exact ⟨w - v, hmem, add_sub_cancel v w⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨fun h ↦ hzero ?_, Or.inr (by simpa using hs)⟩
      have hs0 : s = 0 := by simpa using h.symm
      rwa [← hs0]
  rw [← card_neighborFinset_eq_degree, hnf,
    Finset.card_image_of_injective _ (add_right_injective v)]

/-- Handshaking identity for finite `d`-regular graphs: `2 * |E(G)| = d * |V(G)|`. -/
theorem two_mul_card_edgeFinset_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = d * Fintype.card V := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simp [hreg.degree_eq, mul_comm]

/-- Edge-count identity `2 * |E(C_m(S))| = |S| * m` for a symmetric zero-free jump finset `S`. -/
theorem two_mul_card_edgeFinset_circulantGraph {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hzero : (0 : ZMod m) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    [DecidableRel (circulantGraph (S : Set (ZMod m))).Adj] :
    2 * (circulantGraph (S : Set (ZMod m))).edgeFinset.card = S.card * m := by
  rw [two_mul_card_edgeFinset_of_isRegularOfDegree
    (circulantGraph_isRegularOfDegree S hzero hneg), ZMod.card]

/-- Edge count `|E(C_m(S))| = |S| * m / 2` for a symmetric zero-free jump finset `S`. -/
theorem card_edgeFinset_circulantGraph {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hzero : (0 : ZMod m) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    [DecidableRel (circulantGraph (S : Set (ZMod m))).Adj] :
    (circulantGraph (S : Set (ZMod m))).edgeFinset.card = S.card * m / 2 := by
  have h := two_mul_card_edgeFinset_circulantGraph S hzero hneg
  omega

end CirculantLemma

section IntervalHelpers

private theorem mem_Icc_bounds {m r k : ℕ} (hr : 3 * (2 * r) + 7 ≤ m)
    (hk : k ∈ Finset.Icc (m / 3 + 1) (m / 3 + r)) :
    m < 3 * k ∧ 3 * k < 2 * m ∧ 2 * k < m ∧ 0 < k ∧ k < m := by
  rw [Finset.mem_Icc] at hk
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem cast_injOn_Icc {m r : ℕ} (hr : 3 * (2 * r) + 7 ≤ m) :
    Set.InjOn (fun k : ℕ ↦ (k : ZMod m)) (Finset.Icc (m / 3 + 1) (m / 3 + r)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have h1 := (mem_Icc_bounds hr hk₁).2.2.2.2
  have h2 := (mem_Icc_bounds hr hk₂).2.2.2.2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  exact heq

private theorem neg_cast_injOn_Icc {m r : ℕ} (hr : 3 * (2 * r) + 7 ≤ m) :
    Set.InjOn (fun k : ℕ ↦ -(k : ZMod m)) (Finset.Icc (m / 3 + 1) (m / 3 + r)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  exact cast_injOn_Icc hr hk₁ hk₂ (neg_inj.mp heq)

private theorem disjoint_image_neg_Icc {m r : ℕ} (hr : 3 * (2 * r) + 7 ≤ m) :
    Disjoint ((Finset.Icc (m / 3 + 1) (m / 3 + r)).image (fun k : ℕ ↦ (k : ZMod m)))
      ((Finset.Icc (m / 3 + 1) (m / 3 + r)).image (fun k : ℕ ↦ -(k : ZMod m))) := by
  rw [Finset.disjoint_left]
  rintro x hx₁ hx₂
  rw [Finset.mem_image] at hx₁ hx₂
  obtain ⟨k₁, hk₁, rfl⟩ := hx₁
  obtain ⟨k₂, hk₂, hk_eq⟩ := hx₂
  have hb₁ := mem_Icc_bounds hr hk₁
  have hb₂ := mem_Icc_bounds hr hk₂
  have hzero : ((k₁ + k₂ : ℕ) : ZMod m) = 0 := by
    push_cast
    rw [← hk_eq, neg_add_cancel]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (k₁ + k₂) m).mp hzero
  have hsum_pos : 0 < k₁ + k₂ := by omega
  have hsum_lt : k₁ + k₂ < m := by omega
  rcases q with _ | q
  · omega
  · have : m * (q + 1) ≥ m := Nat.le_mul_of_pos_right m (Nat.succ_pos q)
    omega

private theorem card_union_neg_Icc {m r : ℕ} (hr : 3 * (2 * r) + 7 ≤ m) :
    ((Finset.Icc (m / 3 + 1) (m / 3 + r)).image (fun k : ℕ ↦ (k : ZMod m)) ∪
      (Finset.Icc (m / 3 + 1) (m / 3 + r)).image (fun k : ℕ ↦ -(k : ZMod m))).card = 2 * r := by
  rw [Finset.card_union_of_disjoint (disjoint_image_neg_Icc hr),
    Finset.card_image_of_injOn (cast_injOn_Icc hr),
    Finset.card_image_of_injOn (neg_cast_injOn_Icc hr),
    Nat.card_Icc]
  omega

private theorem union_neg_Icc_subset {m r : ℕ} (hr : 3 * (2 * r) + 7 ≤ m) :
    (((Finset.Icc (m / 3 + 1) (m / 3 + r)).image (fun k : ℕ ↦ (k : ZMod m)) ∪
      (Finset.Icc (m / 3 + 1) (m / 3 + r)).image (fun k : ℕ ↦ -(k : ZMod m)) : Finset (ZMod m)) :
      Set (ZMod m)) ⊆ circulantMiddleInterval m := by
  intro s hs
  rw [Finset.mem_coe, Finset.mem_union] at hs
  rcases hs with hs | hs
  · rw [Finset.mem_image] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    have hb := mem_Icc_bounds hr hk
    exact ⟨(k : ℤ), by exact_mod_cast hb.1, by exact_mod_cast hb.2.1, Int.cast_natCast k⟩
  · rw [Finset.mem_image] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    have hb := mem_Icc_bounds hr hk
    refine neg_mem_circulantMiddleInterval
      ⟨(k : ℤ), by exact_mod_cast hb.1, by exact_mod_cast hb.2.1, Int.cast_natCast k⟩

end IntervalHelpers

section EvenCirculant

/-- The jump finset `J ∪ (-J)` in `ZMod m` for even `d ≥ 6`, where
`J = {m / 3 + 1, ..., m / 3 + d / 2}`. -/
def evenCirculantFinset (m d : ℕ) : Finset (ZMod m) :=
  (Finset.Icc (m / 3 + 1) (m / 3 + d / 2)).image (fun k : ℕ ↦ (k : ZMod m)) ∪
    (Finset.Icc (m / 3 + 1) (m / 3 + d / 2)).image (fun k : ℕ ↦ -(k : ZMod m))

/-- Definitional expansion of `evenCirculantFinset`. -/
theorem evenCirculantFinset_def (m d : ℕ) :
    evenCirculantFinset m d =
      (Finset.Icc (m / 3 + 1) (m / 3 + d / 2)).image (fun k : ℕ ↦ (k : ZMod m)) ∪
        (Finset.Icc (m / 3 + 1) (m / 3 + d / 2)).image (fun k : ℕ ↦ -(k : ZMod m)) := by
  ext s
  rfl

/-- Membership characterization for `evenCirculantFinset`. -/
@[simp]
theorem mem_evenCirculantFinset_iff (m d : ℕ) (s : ZMod m) :
    s ∈ evenCirculantFinset m d ↔
      ∃ k ∈ Finset.Icc (m / 3 + 1) (m / 3 + d / 2), (k : ZMod m) = s ∨ -(k : ZMod m) = s := by
  simp only [evenCirculantFinset, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
  · rintro ⟨k, hk, h | h⟩
    · exact Or.inl ⟨k, hk, h⟩
    · exact Or.inr ⟨k, hk, h⟩

/-- For `3 * d + 7 ≤ m`, `evenCirculantFinset m d` is contained in `circulantMiddleInterval m`. -/
theorem evenCirculantFinset_subset {m d : ℕ} (hm : 3 * d + 7 ≤ m) :
    (evenCirculantFinset m d : Set (ZMod m)) ⊆ circulantMiddleInterval m :=
  union_neg_Icc_subset (by omega)

/-- `evenCirculantFinset m d` is closed under negation. -/
theorem evenCirculantFinset_neg (m d : ℕ) :
    -(evenCirculantFinset m d : Set (ZMod m)) = (evenCirculantFinset m d : Set (ZMod m)) := by
  ext s
  simp only [Set.mem_neg, Finset.mem_coe, mem_evenCirculantFinset_iff]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · refine ⟨k, hk, Or.inr ?_⟩
      simpa using congrArg Neg.neg h
    · refine ⟨k, hk, Or.inl ?_⟩
      simpa using congrArg Neg.neg h
  · rintro ⟨k, hk, h | h⟩
    · refine ⟨k, hk, Or.inr ?_⟩
      rw [h]
    · refine ⟨k, hk, Or.inl ?_⟩
      rw [← h, neg_neg]

/-- For `Even d` and `3 * d + 7 ≤ m`, `evenCirculantFinset m d` has cardinality `d`. -/
theorem evenCirculantFinset_card {m d : ℕ} (he : Even d) (hm : 3 * d + 7 ≤ m) :
    (evenCirculantFinset m d).card = d := by
  have h := card_union_neg_Icc (m := m) (r := d / 2) (by omega)
  have hd2 : 2 * (d / 2) = d := by
    obtain ⟨t, rfl⟩ := he
    omega
  simpa [evenCirculantFinset_def, hd2] using h

/-- For `Even d` and `3 * d + 7 ≤ m`, the even circulant graph is `d`-regular. -/
theorem evenCirculant_isRegularOfDegree {m d : ℕ} [NeZero m] (he : Even d)
    (hm : 3 * d + 7 ≤ m)
    [DecidableRel (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).Adj] :
    (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).IsRegularOfDegree d := by
  have hzero : (0 : ZMod m) ∉ evenCirculantFinset m d := by
    intro h0
    exact zero_notMem_circulantMiddleInterval (by omega)
      (evenCirculantFinset_subset hm h0)
  have hneg : ∀ x ∈ evenCirculantFinset m d, -x ∈ evenCirculantFinset m d := by
    intro x hx
    have : -x ∈ -(evenCirculantFinset m d : Set (ZMod m)) := by simpa using hx
    rw [evenCirculantFinset_neg] at this
    exact this
  intro v
  exact (circulantGraph_isRegularOfDegree (evenCirculantFinset m d) hzero hneg v).trans
    (evenCirculantFinset_card he hm)

/-- For `3 * d + 7 ≤ m`, the even circulant graph is triangle-free. -/
theorem evenCirculant_cliqueFree_three {m d : ℕ} (hm : 3 * d + 7 ≤ m) :
    (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).CliqueFree 3 :=
  circulantGraph_cliqueFree_three (by omega) (evenCirculantFinset_neg m d)
    (evenCirculantFinset_subset hm)

/-- For `6 ≤ d` and `3 * d + 7 ≤ m`, the even circulant graph is connected. -/
theorem evenCirculant_connected {m d : ℕ} (hd : 6 ≤ d) (hm : 3 * d + 7 ≤ m) :
    (circulantGraph (evenCirculantFinset m d : Set (ZMod m))).Connected := by
  refine circulantGraph_connected_of_consecutive (by omega) (evenCirculantFinset_subset hm)
    (a := ((m / 3 + 1 : ℕ) : ℤ)) ?_ ?_
  · rw [Finset.mem_coe, mem_evenCirculantFinset_iff]
    exact ⟨m / 3 + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl (Int.cast_natCast _).symm⟩
  · rw [Finset.mem_coe, mem_evenCirculantFinset_iff]
    have hsucc : (((m / 3 + 1 : ℕ) : ℤ) + 1) = ((m / 3 + 2 : ℕ) : ℤ) := by omega
    refine ⟨m / 3 + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ?_⟩
    rw [hsucc, Int.cast_natCast]

end EvenCirculant

section OddCirculant

/-- The jump finset `{m / 2} ∪ J ∪ (-J)` in `ZMod m` for odd `d ≥ 7` and even `m`, where
`J = {m / 3 + 1, ..., m / 3 + (d - 1) / 2}`. -/
def oddCirculantFinset (m d : ℕ) : Finset (ZMod m) :=
  insert ((m / 2 : ℕ) : ZMod m)
    ((Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2)).image (fun k : ℕ ↦ (k : ZMod m)) ∪
      (Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2)).image (fun k : ℕ ↦ -(k : ZMod m)))

/-- Definitional expansion of `oddCirculantFinset`. -/
theorem oddCirculantFinset_def (m d : ℕ) :
    oddCirculantFinset m d =
      insert ((m / 2 : ℕ) : ZMod m)
        ((Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2)).image (fun k : ℕ ↦ (k : ZMod m)) ∪
          (Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2)).image (fun k : ℕ ↦ -(k : ZMod m))) := by
  ext s
  rfl

/-- Membership characterization for `oddCirculantFinset`. -/
@[simp]
theorem mem_oddCirculantFinset_iff (m d : ℕ) (s : ZMod m) :
    s ∈ oddCirculantFinset m d ↔
      s = ((m / 2 : ℕ) : ZMod m) ∨
        ∃ k ∈ Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2),
          (k : ZMod m) = s ∨ -(k : ZMod m) = s := by
  simp only [oddCirculantFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk, Or.inl rfl⟩
    · exact Or.inr ⟨k, hk, Or.inr rfl⟩
  · rintro (rfl | ⟨k, hk, h | h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k, hk, h⟩)
    · exact Or.inr (Or.inr ⟨k, hk, h⟩)

private theorem odd_bound_linear {m d : ℕ} (hd : 7 ≤ d) (hm : 2 * d * (d - 1) ≤ m) :
    3 * (2 * ((d - 1) / 2)) + 7 ≤ m := by
  have hmul : 12 * d ≤ m := by
    have : 12 ≤ 2 * (d - 1) := by omega
    calc
      12 * d = d * 12 := Nat.mul_comm 12 d
      _ ≤ d * (2 * (d - 1)) := Nat.mul_le_mul_left d this
      _ = 2 * d * (d - 1) := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      _ ≤ m := hm
  omega

private theorem neg_half_eq_half {m : ℕ} (hm_even : Even m) :
    -((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m) := by
  obtain ⟨k, rfl⟩ := hm_even
  have hk : (k + k) / 2 = k := by omega
  rw [hk, neg_eq_iff_add_eq_zero]
  norm_cast
  exact ZMod.natCast_self (k + k)

/-- When `7 ≤ d`, `Even m`, and `2 * d * (d - 1) ≤ m`, `oddCirculantFinset m d` is contained in
`circulantMiddleInterval m`. -/
theorem oddCirculantFinset_subset {m d : ℕ} (hd : 7 ≤ d) (hm_even : Even m)
    (hm : 2 * d * (d - 1) ≤ m) :
    (oddCirculantFinset m d : Set (ZMod m)) ⊆ circulantMiddleInterval m := by
  have hr := odd_bound_linear hd hm
  intro s hs
  rw [Finset.mem_coe, mem_oddCirculantFinset_iff] at hs
  rcases hs with rfl | ⟨k, hk, h | h⟩
  · obtain ⟨t, rfl⟩ := hm_even
    have ht : 1 ≤ t := by omega
    refine ⟨((t + t) / 2 : ℕ), ?_, ?_, Int.cast_natCast _⟩
    · omega
    · omega
  · have hb := mem_Icc_bounds hr hk
    rw [← h]
    exact ⟨(k : ℤ), by exact_mod_cast hb.1, by exact_mod_cast hb.2.1, Int.cast_natCast k⟩
  · have hb := mem_Icc_bounds hr hk
    rw [← h]
    refine neg_mem_circulantMiddleInterval
      ⟨(k : ℤ), by exact_mod_cast hb.1, by exact_mod_cast hb.2.1, Int.cast_natCast k⟩

/-- For `Even m`, `oddCirculantFinset m d` is closed under negation. -/
theorem oddCirculantFinset_neg {m d : ℕ} (hm_even : Even m) :
    -(oddCirculantFinset m d : Set (ZMod m)) = (oddCirculantFinset m d : Set (ZMod m)) := by
  ext s
  simp only [Set.mem_neg, Finset.mem_coe, mem_oddCirculantFinset_iff]
  have hhalf := neg_half_eq_half hm_even
  constructor
  · rintro (h | ⟨k, hk, h | h⟩)
    · left
      have h' := congrArg Neg.neg h
      rw [neg_neg, hhalf] at h'
      exact h'
    · right
      refine ⟨k, hk, Or.inr ?_⟩
      simpa using congrArg Neg.neg h
    · right
      refine ⟨k, hk, Or.inl ?_⟩
      simpa using congrArg Neg.neg h
  · rintro (rfl | ⟨k, hk, h | h⟩)
    · left
      exact hhalf
    · right
      refine ⟨k, hk, Or.inr ?_⟩
      rw [h]
    · right
      refine ⟨k, hk, Or.inl ?_⟩
      rw [← h, neg_neg]

/-- For `7 ≤ d`, `Odd d`, `Even m`, and `2 * d * (d - 1) ≤ m`, `oddCirculantFinset m d` has
cardinality `d`. -/
theorem oddCirculantFinset_card {m d : ℕ} (hd : 7 ≤ d) (ho : Odd d) (hm_even : Even m)
    (hm : 2 * d * (d - 1) ≤ m) :
    (oddCirculantFinset m d).card = d := by
  have hr := odd_bound_linear hd hm
  have hnotMem :
      ((m / 2 : ℕ) : ZMod m) ∉
        (Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2)).image (fun k : ℕ ↦ (k : ZMod m)) ∪
          (Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2)).image (fun k : ℕ ↦ -(k : ZMod m)) := by
    intro hmem
    rw [Finset.mem_union] at hmem
    have hlt_half : ∀ k ∈ Finset.Icc (m / 3 + 1) (m / 3 + (d - 1) / 2), k < m / 2 := by
      intro k hk
      have hb := (mem_Icc_bounds hr hk).2.2.1
      obtain ⟨t, rfl⟩ := hm_even
      omega
    have hm_half_lt : m / 2 < m := by omega
    rcases hmem with hmem | hmem
    · rw [Finset.mem_image] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      have hkm : k < m := (mem_Icc_bounds hr hk).2.2.2.2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hkm, Nat.mod_eq_of_lt hm_half_lt] at heq
      exact absurd heq (hlt_half k hk).ne
    · rw [Finset.mem_image] at hmem
      obtain ⟨k, hk, heq⟩ := hmem
      have heq' : (k : ZMod m) = ((m / 2 : ℕ) : ZMod m) := by
        have := congrArg Neg.neg heq
        rw [neg_neg, neg_half_eq_half hm_even] at this
        exact this
      have hkm : k < m := (mem_Icc_bounds hr hk).2.2.2.2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hkm, Nat.mod_eq_of_lt hm_half_lt] at heq'
      exact absurd heq' (hlt_half k hk).ne
  rw [oddCirculantFinset_def, Finset.card_insert_of_notMem hnotMem, card_union_neg_Icc hr]
  obtain ⟨t, rfl⟩ := ho
  omega

/-- For `7 ≤ d`, `Odd d`, `Even m`, and `2 * d * (d - 1) ≤ m`, the odd circulant graph is
`d`-regular. -/
theorem oddCirculant_isRegularOfDegree {m d : ℕ} [NeZero m] (hd : 7 ≤ d) (ho : Odd d)
    (hm_even : Even m) (hm : 2 * d * (d - 1) ≤ m)
    [DecidableRel (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj] :
    (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).IsRegularOfDegree d := by
  have hr := odd_bound_linear hd hm
  have hzero : (0 : ZMod m) ∉ oddCirculantFinset m d := by
    intro h0
    exact zero_notMem_circulantMiddleInterval (by omega)
      (oddCirculantFinset_subset hd hm_even hm h0)
  have hneg : ∀ x ∈ oddCirculantFinset m d, -x ∈ oddCirculantFinset m d := by
    intro x hx
    have : -x ∈ -(oddCirculantFinset m d : Set (ZMod m)) := by simpa using hx
    rw [oddCirculantFinset_neg hm_even] at this
    exact this
  intro v
  exact (circulantGraph_isRegularOfDegree (oddCirculantFinset m d) hzero hneg v).trans
    (oddCirculantFinset_card hd ho hm_even hm)

/-- For `7 ≤ d`, `Even m`, and `2 * d * (d - 1) ≤ m`, the odd circulant graph is triangle-free. -/
theorem oddCirculant_cliqueFree_three {m d : ℕ} (hd : 7 ≤ d) (hm_even : Even m)
    (hm : 2 * d * (d - 1) ≤ m) :
    (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).CliqueFree 3 := by
  have hr := odd_bound_linear hd hm
  exact circulantGraph_cliqueFree_three (by omega) (oddCirculantFinset_neg hm_even)
    (oddCirculantFinset_subset hd hm_even hm)

/-- For `7 ≤ d`, `Even m`, and `2 * d * (d - 1) ≤ m`, the odd circulant graph is connected. -/
theorem oddCirculant_connected {m d : ℕ} (hd : 7 ≤ d) (hm_even : Even m)
    (hm : 2 * d * (d - 1) ≤ m) :
    (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Connected := by
  have hr := odd_bound_linear hd hm
  refine circulantGraph_connected_of_consecutive (by omega)
    (oddCirculantFinset_subset hd hm_even hm) (a := ((m / 3 + 1 : ℕ) : ℤ)) ?_ ?_
  · rw [Finset.mem_coe, mem_oddCirculantFinset_iff]
    exact Or.inr ⟨m / 3 + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      Or.inl (Int.cast_natCast _).symm⟩
  · rw [Finset.mem_coe, mem_oddCirculantFinset_iff]
    have hsucc : (((m / 3 + 1 : ℕ) : ℤ) + 1) = ((m / 3 + 2 : ℕ) : ℤ) := by omega
    refine Or.inr ⟨m / 3 + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl ?_⟩
    rw [hsucc, Int.cast_natCast]

end OddCirculant

section InducedMatching

private noncomputable def edgeConflicts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : Finset (Sym2 V) :=
  (e.toFinset.biUnion fun v ↦ G.neighborFinset v).biUnion fun w ↦ G.incidenceFinset w

private theorem card_edgeConflicts_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (edgeConflicts G e).card ≤ 2 * d ^ 2 := by
  have hnb : (e.toFinset.biUnion fun v ↦ G.neighborFinset v).card ≤ 2 * d := by
    calc
      (e.toFinset.biUnion fun v ↦ G.neighborFinset v).card
          ≤ ∑ v ∈ e.toFinset, (G.neighborFinset v).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ e.toFinset, d := Finset.sum_congr rfl fun v _ ↦ by
          rw [card_neighborFinset_eq_degree, hreg.degree_eq v]
      _ = e.toFinset.card * d := Finset.sum_const_nat fun _ _ ↦ rfl
      _ ≤ 2 * d := Nat.mul_le_mul_right d (G.card_toFinset_mem_edgeFinset ⟨e, he⟩).le
  calc
    (edgeConflicts G e).card
        ≤ ∑ w ∈ e.toFinset.biUnion fun v ↦ G.neighborFinset v, (G.incidenceFinset w).card :=
          Finset.card_biUnion_le
    _ = ∑ _ ∈ e.toFinset.biUnion fun v ↦ G.neighborFinset v, d :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [card_incidenceFinset_eq_degree, hreg.degree_eq w]
    _ = (e.toFinset.biUnion fun v ↦ G.neighborFinset v).card * d :=
        Finset.sum_const_nat fun _ _ ↦ rfl
    _ ≤ (2 * d) * d := Nat.mul_le_mul_right d hnb
    _ = 2 * d ^ 2 := by rw [Nat.mul_assoc, ← Nat.pow_two]

private theorem mem_edgeConflicts_of_conflict {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ G.edgeFinset) (he₂ : e₂ ∈ G.edgeFinset)
    {u v : V} (hu : u ∈ e₁) (hv : v ∈ e₂) (hbad : u = v ∨ G.Adj u v) :
    e₂ ∈ edgeConflicts G e₁ := by
  rw [edgeConflicts, Finset.mem_biUnion]
  refine ⟨v, Finset.mem_biUnion.mpr ?_, ?_⟩
  · rcases hbad with rfl | hadj
    · obtain ⟨x, y, rfl, hxy⟩ : ∃ x y : V, e₁ = s(x, y) ∧ G.Adj x y := by
        obtain ⟨x, y⟩ := e₁
        exact ⟨x, y, rfl, mem_edgeFinset.mp he₁⟩
      simp only [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨y, Sym2.mem_toFinset.mpr (by simp), (mem_neighborFinset _ _ _).mpr hxy.symm⟩
      · exact ⟨x, Sym2.mem_toFinset.mpr (by simp), (mem_neighborFinset _ _ _).mpr hxy⟩
    · exact ⟨u, Sym2.mem_toFinset.mpr hu, (mem_neighborFinset _ _ _).mpr hadj⟩
  · rw [incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨he₂, hv⟩

private theorem mem_edgeConflicts_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e ∈ edgeConflicts G e := by
  obtain ⟨u, v⟩ := e
  exact mem_edgeConflicts_of_conflict he he (Sym2.mem_mk_left u v)
    (Sym2.mem_mk_left u v) (Or.inl rfl)

/-- Every `d`-regular finite simple graph (`d ≥ 1`) with at least `2 * d ^ 2 * s` edges
contains an induced matching of size `s`. -/
theorem exists_inducedMatching_of_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d s : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hedges : 2 * d ^ 2 * s ≤ G.edgeFinset.card) :
    ∃ M : Finset (Sym2 V), M.card = s ∧ (∀ e ∈ M, e ∈ G.edgeFinset) ∧
      ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂, u ≠ v ∧ ¬ G.Adj u v := by
  classical
  suffices h : ∀ k : ℕ, k ≤ s →
      ∃ M : Finset (Sym2 V), M.card = k ∧ (∀ e ∈ M, e ∈ G.edgeFinset) ∧
        ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂, u ≠ v ∧ ¬ G.Adj u v from
    h s le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, rfl, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim,
      fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩
  | succ k ih =>
    intro hks
    obtain ⟨M, hcard, hsub, hind⟩ := ih (Nat.le_of_succ_le hks)
    let bad : Finset (Sym2 V) := M.biUnion (edgeConflicts G)
    have hbad_card : bad.card ≤ 2 * d ^ 2 * k := by
      calc
        bad.card ≤ ∑ e ∈ M, (edgeConflicts G e).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ M, (2 * d ^ 2) :=
            Finset.sum_le_sum fun e he ↦ card_edgeConflicts_le hreg (hsub e he)
        _ = M.card * (2 * d ^ 2) := Finset.sum_const_nat fun _ _ ↦ rfl
        _ = 2 * d ^ 2 * k := by rw [hcard, mul_comm]
    have hd_pos : 0 < 2 * d ^ 2 := by nlinarith
    have hlt : bad.card < G.edgeFinset.card := by
      calc
        bad.card ≤ 2 * d ^ 2 * k := hbad_card
        _ < 2 * d ^ 2 * (k + 1) := by nlinarith
        _ ≤ 2 * d ^ 2 * s := Nat.mul_le_mul_left (2 * d ^ 2) hks
        _ ≤ G.edgeFinset.card := hedges
    have hdiff : (G.edgeFinset \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [Finset.sdiff_eq_empty_iff_subset] at hempty
      exact (Finset.card_le_card hempty).not_gt hlt
    obtain ⟨e, he⟩ := hdiff
    rw [Finset.mem_sdiff] at he
    obtain ⟨heG, he_notBad⟩ := he
    have he_notM : e ∉ M := fun hmem ↦
      he_notBad (Finset.mem_biUnion.mpr ⟨e, hmem, mem_edgeConflicts_self heG⟩)
    refine ⟨insert e M, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem he_notM, hcard]
    · intro e' he'
      rw [Finset.mem_insert] at he'
      rcases he' with rfl | he'
      · exact heG
      · exact hsub e' he'
    · intro e₁ he₁ e₂ he₂ hne u hu v hv
      rw [Finset.mem_insert] at he₁ he₂
      rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
      · exact absurd rfl hne
      · by_contra hcon
        rw [not_and_or, not_ne_iff, not_not] at hcon
        have hbad_mem : e₁ ∈ edgeConflicts G e₂ :=
          mem_edgeConflicts_of_conflict (hsub e₂ he₂) heG hv hu
            (hcon.imp eq_comm.mp fun hadj ↦ hadj.symm)
        exact he_notBad (Finset.mem_biUnion.mpr ⟨e₂, he₂, hbad_mem⟩)
      · by_contra hcon
        rw [not_and_or, not_ne_iff, not_not] at hcon
        have hbad_mem : e₂ ∈ edgeConflicts G e₁ :=
          mem_edgeConflicts_of_conflict (hsub e₁ he₁) heG hu hv hcon
        exact he_notBad (Finset.mem_biUnion.mpr ⟨e₁, he₁, hbad_mem⟩)
      · exact hind e₁ he₁ e₂ he₂ hne u hu v hv

/-- For `7 ≤ d`, `Odd d`, `Even m`, and `2 * d * (d - 1) ≤ m`, the odd circulant graph contains
an induced matching of size `(d - 1) / 2`. -/
theorem oddCirculant_exists_inducedMatching {m d : ℕ} [NeZero m] (hd : 7 ≤ d) (ho : Odd d)
    (hm_even : Even m) (hm : 2 * d * (d - 1) ≤ m)
    [DecidableRel (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj] :
    ∃ M : Finset (Sym2 (ZMod m)),
      M.card = (d - 1) / 2 ∧
      (∀ e ∈ M, e ∈ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset) ∧
      ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u ∈ e₁, ∀ v ∈ e₂,
        u ≠ v ∧ ¬ (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).Adj u v := by
  have hreg := oddCirculant_isRegularOfDegree hd ho hm_even hm
  have hcard : 2 * (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset.card =
      d * m := by
    rw [two_mul_card_edgeFinset_of_isRegularOfDegree hreg, ZMod.card]
  have hd_sub : 2 * ((d - 1) / 2) = d - 1 := by
    obtain ⟨t, rfl⟩ := ho
    omega
  have hedges :
      2 * d ^ 2 * ((d - 1) / 2) ≤
        (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset.card := by
    have h2 :
        2 * (2 * d ^ 2 * ((d - 1) / 2)) ≤
          2 * (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset.card := by
      calc
        2 * (2 * d ^ 2 * ((d - 1) / 2)) = 2 * d ^ 2 * (2 * ((d - 1) / 2)) :=
            Nat.mul_left_comm 2 (2 * d ^ 2) ((d - 1) / 2)
        _ = 2 * d ^ 2 * (d - 1) := by rw [hd_sub]
        _ = d * (2 * d * (d - 1)) := by
            rw [Nat.pow_two, ← Nat.mul_assoc, Nat.mul_comm (2 * d) d, Nat.mul_assoc]
        _ ≤ d * m := Nat.mul_le_mul_left d hm
        _ = 2 * (circulantGraph (oddCirculantFinset m d : Set (ZMod m))).edgeFinset.card :=
          hcard.symm
    omega
  exact exists_inducedMatching_of_isRegularOfDegree (by omega) hreg hedges

end InducedMatching

end Papers.arxiv_2610_35274
