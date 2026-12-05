module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.MaxDegreeTools
public import Papers.arxiv_2602_09585.MaxDegreeBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local Degree Lower Bounds and Erratum Counterexamples

This module formalizes the four local degree lower bounds (`CycPen`, `Deg4Above`, `Deg3to3deg2`,
`Deg3toDeg3`) and associated helper lemmas from Section 3.1 of Aryan Sanghi, Anubhav Dhar, and
Sudeshna Kolay, *"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line
Graphs"* (`arXiv:2602.09585v1`), in Lean with standard Lean axioms, together with counterexamples
for literal oversights in `Comp1`, `Deg3to3deg2`, and `Deg3toDeg3`.

## Main declarations

- **Helper bounds & `CP_n` / `G_4` calculations**: `dgc_six_of_tri3_max5`,
  `lineGraph_dgc_six_of_two_delta_edges`, `cpGraph_degrees`, `dgc_cpGraph`, `g4Graph_degrees`.
- **Local degree lower bounds (`CycPen`, `Deg4Above`, `Deg3to3deg2`, `Deg3toDeg3`)**:
  `lemma_cyc_pen`, `lemma_cyc_pen_of_not_isAcyclic`, `lemma_deg4_above`,
  `lemma_deg3_to_3deg2`, `lemma_deg3_to_deg3`.
- **Erratum counterexamples**: `counterexample_comp1_literal`,
  `counterexample_deg3_to_3deg2_literal`, `counterexample_deg3_to_deg3_literal`.

## Source correspondence

- `Maximum_degree.tex` (`\label{CycPen}` through `\label{Deg3toDeg3}`, lines 136–177, plus the
  counterexample to literal `\label{Comp1}` from lines 81–89).

## Formalization Notes

- `counterexample_comp1_literal` refutes `x ≤ y` in `Comp1` on `(cpGraph 4, g1Graph)`.
- `lemma_deg3_to_3deg2` proves `≥` rather than literal `=`, refuted on `K_4` by
  `counterexample_deg3_to_3deg2_literal`.
- `lemma_deg3_to_deg3` adds adjacency `G.Adj v₁ v₂`, refuted on `g4Graph` by
  `counterexample_deg3_to_deg3_literal`.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 1. Local Degree Lower Bounds and Erratum Counterexamples -/

section LocalDegreeLowerBounds

universe u

variable {V : Type u}

private lemma two_zpow_ne_zero : (2 : ℚ) ≠ 0 := by norm_num

private lemma one_le_deg_of_adj {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    {u v : W} (huv : H.Adj u v) : 1 ≤ H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩

private lemma walk_exists_exit_bound {U : Type*} {G : SimpleGraph U} (S : Finset U)
    {x y : U} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ f ∉ S, ∃ g ∈ S, G.Adj g f := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b _ hab _ ih => exact if hb : b ∈ S then ih hb hy else ⟨b, hb, a, hx, hab⟩

private lemma sym2_fin_ne {n : ℕ} {a b c d : Fin n} (hs : s(a, b) = s(c, d))
    (h : ¬ ((a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1))) : False :=
  h (by rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)

private lemma cast_zpow_add_two_of_ge1 {m d k : ℕ} (hk1 : 1 ≤ k)
    (h : ((d : ℤ) - 2) * (2 : ℤ) ^ (k - 1) + 2 ≤ (m : ℤ)) (hd3 : d = 3) :
    8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ (m : ℚ) := by
  subst hd3
  have hz : (2 : ℤ) ^ (k - 1) + 2 ≤ (m : ℤ) := by norm_num at h; exact h
  have hq : (2 : ℚ) ^ (k - 1) + 2 ≤ (m : ℚ) := by
    have hle : (((2 : ℤ) ^ (k - 1) + 2 : ℤ) : ℚ) ≤ (m : ℚ) := Int.cast_le.mpr hz
    push_cast at hle; exact hle
  have hpow : (8 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 4) = (2 : ℚ) ^ (k - 1) := by
    rw [← zpow_natCast 2 (k - 1), Int.ofNat_sub hk1]
    have h8 : (8 : ℚ) = (2 : ℚ) ^ (3 : ℤ) := by norm_num
    rw [h8, ← zpow_add₀ two_zpow_ne_zero]; congr 1; omega
  linarith

private lemma cast_zpow_add_two_of_ge2 {m d k : ℕ} (hk2 : 2 ≤ k)
    (h : ((d : ℤ) - 2) * (2 : ℤ) ^ (k - 2) + 2 ≤ (m : ℤ)) (hd4 : d = 4) :
    8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ (m : ℚ) := by
  subst hd4
  have hz : 2 * (2 : ℤ) ^ (k - 2) + 2 ≤ (m : ℤ) := by norm_num at h; exact h
  have hq : 2 * (2 : ℚ) ^ (k - 2) + 2 ≤ (m : ℚ) := by
    have hle : ((2 * (2 : ℤ) ^ (k - 2) + 2 : ℤ) : ℚ) ≤ (m : ℚ) := Int.cast_le.mpr hz
    push_cast at hle; exact hle
  have hpow : (8 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 4) = 2 * (2 : ℚ) ^ (k - 2) := by
    rw [← zpow_natCast 2 (k - 2), Int.ofNat_sub hk2]
    have h8 : (8 : ℚ) = (2 : ℚ) ^ (3 : ℤ) := by norm_num
    rw [h8, mul_comm (2 : ℚ), ← zpow_add₀ two_zpow_ne_zero,
      ← zpow_add_one₀ two_zpow_ne_zero]; congr 1; omega
  linarith

/-- If `L^3(G)` has a `Δ`-triangle of degree `5`, then `dgc G = 6` and
`Δ(L^k(G)) = 6 * 2^{k - 4} + 2` for all `k ≥ 3`. -/
theorem dgc_six_of_tri3_max5 {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hnpath : ¬ IsPathGraph G)
    (htri3 : HasDeltaTriangle (iterLineGraph G 3))
    (hmax3 : (iterLineGraph G 3).maxDegree = 5) :
    dgc G = 6 ∧
      ∀ k : ℕ, k ≥ 3 → ((iterLineGraph G k).maxDegree : ℚ) = 6 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  have hk_eq : ∀ k : ℕ, k ≥ 3 → ((iterLineGraph G k).maxDegree : ℚ) =
      6 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := fun k hk ↦ by
    have hdf := observation_direct_formula htri3 hk
    rw [hmax3] at hdf
    have hq : ((iterLineGraph G k).maxDegree : ℚ) = 3 * (2 : ℚ) ^ (k - 3) + 2 := by
      have hle : ((iterLineGraph G k).maxDegree : ℚ) =
          ((3 * (2 : ℤ) ^ (k - 3) + 2 : ℤ) : ℚ) :=
        congrArg Int.cast (by norm_num at hdf; exact hdf)
      push_cast at hle; exact hle
    have hpow : (6 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 4) = 3 * (2 : ℚ) ^ (k - 3) := by
      rw [← zpow_natCast 2 (k - 3), Int.ofNat_sub hk]
      have h6 : (6 : ℚ) = 3 * (2 : ℚ) ^ (1 : ℤ) := by norm_num
      rw [h6, mul_assoc, ← zpow_add₀ two_zpow_ne_zero]; congr 2; omega
    linarith
  exact ⟨dgc_eq_of_eventually hconn hnpath hk_eq, hk_eq⟩

/-- When `L(G)` has `Δ(L(G)) = 3` realized by two adjacent vertices `e₁, e₂`, all other vertices
of degree `2`, and at least three `(Δ, Δ - 1)` edges, `dgc G = 6`. -/
theorem lineGraph_dgc_six_of_two_delta_edges {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (e₁ e₂ : G.edgeSet) (hne12 : e₁ ≠ e₂)
    (hadj12 : G.lineGraph.Adj e₁ e₂)
    (hdeg : ∀ e : G.edgeSet, G.lineGraph.degree e = if e = e₁ ∨ e = e₂ then 3 else 2)
    (f₁ f₂ f₃ : G.edgeSet) (h1_not : f₁ ≠ e₁ ∧ f₁ ≠ e₂) (h2_not : f₂ ≠ e₁ ∧ f₂ ≠ e₂)
    (h3_not : f₃ ≠ e₁ ∧ f₃ ≠ e₂) (a₁ a₂ a₃ : G.edgeSet) (ha1 : a₁ = e₁ ∨ a₁ = e₂)
    (ha2 : a₂ = e₁ ∨ a₂ = e₂) (ha3 : a₃ = e₁ ∨ a₃ = e₂)
    (hadj1 : G.lineGraph.Adj a₁ f₁) (hadj2 : G.lineGraph.Adj a₂ f₂) (hadj3 : G.lineGraph.Adj a₃ f₃)
    (hs12 : s(a₁, f₁) ≠ s(a₂, f₂)) (hs13 : s(a₁, f₁) ≠ s(a₃, f₃))
    (hs23 : s(a₂, f₂) ≠ s(a₃, f₃)) :
    dgc G = 6 ∧ (iterLineGraph G 2).maxDegree = 4 ∧
      ∀ k : ℕ, k ≥ 3 → ((iterLineGraph G k).maxDegree : ℚ) = 6 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  have hmaxL : G.lineGraph.maxDegree = 3 :=
    le_antisymm (G.lineGraph.maxDegree_le_of_forall_degree_le 3 fun e ↦ by
      rw [hdeg]; split_ifs <;> omega)
      (by have h := G.lineGraph.degree_le_maxDegree e₁
          rw [hdeg, ite_eq_left_iff.mpr fun h ↦ (h (.inl rfl)).elim] at h; exact h)
  have he_delta : ∀ e : G.edgeSet, IsDeltaVertex G.lineGraph e ↔ e = e₁ ∨ e = e₂ := fun e ↦ by
    rw [isDeltaVertex_def, hmaxL, hdeg]; split_ifs with h <;> simp [h]
  let isoL : SimpleGraph.pathGraph 2 ≃g G.lineGraph.induce {e | IsDeltaVertex G.lineGraph e} :=
    { toFun := fun
        | 0 => ⟨e₁, (he_delta e₁).mpr (.inl rfl)⟩
        | 1 => ⟨e₂, (he_delta e₂).mpr (.inr rfl)⟩
      invFun := fun e ↦ if e.1 = e₁ then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne12.symm]
      right_inv := fun ⟨e, he⟩ ↦ by rcases (he_delta e).mp he with rfl | rfl <;> simp [hne12.symm]
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj, hadj12, hadj12.symm] }
  have hpred : ∀ e : G.edgeSet, e ≠ e₁ ∧ e ≠ e₂ → IsDeltaPredVertex G.lineGraph e :=
    fun e ⟨h1, h2⟩ ↦ by rw [isDeltaPredVertex_def, hmaxL, hdeg, ite_eq_right_iff.mpr (by tauto)]
  let DPE := {e : G.lineGraph.edgeSet //
    ∃ u v : G.edgeSet, (e : Sym2 G.edgeSet) = s(u, v) ∧
      IsDeltaVertex G.lineGraph u ∧ IsDeltaPredVertex G.lineGraph v}
  let mkD : Fin 3 → DPE
    | 0 => ⟨⟨s(a₁, f₁), hadj1⟩, ⟨a₁, f₁, rfl, (he_delta a₁).mpr ha1, hpred f₁ h1_not⟩⟩
    | 1 => ⟨⟨s(a₂, f₂), hadj2⟩, ⟨a₂, f₂, rfl, (he_delta a₂).mpr ha2, hpred f₂ h2_not⟩⟩
    | 2 => ⟨⟨s(a₃, f₃), hadj3⟩, ⟨a₃, f₃, rfl, (he_delta a₃).mpr ha3, hpred f₃ h3_not⟩⟩
  have hmkD_inj : Function.Injective mkD := fun i j hij ↦ by
    have hv := congrArg (fun x : DPE ↦ (x.1 : Sym2 G.edgeSet)) hij
    fin_cases i <;> fin_cases j <;> simp only [mkD] at hv <;>
      first | rfl | exact (hs12 hv).elim | exact (hs13 hv).elim | exact (hs23 hv).elim |
        exact (hs12 hv.symm).elim | exact (hs13 hv.symm).elim | exact (hs23 hv.symm).elim
  have hedges3 : 3 ≤ deltaToPredEdgeCount G.lineGraph := by
    rw [deltaToPredEdgeCount_def]
    calc 3 = Nat.card (Fin 3) := by simp
      _ ≤ Nat.card DPE := Nat.card_le_card_of_injective mkD hmkD_inj
  obtain ⟨_, hL_le, htri_L2, hmax_L2⟩ := lemma_long_delta_path (by omega) ⟨isoL.symm⟩ hedges3
  have hmax2 : (iterLineGraph G 2).maxDegree = 4 := by
    have h1 := (hL_le 1 le_rfl).1
    rw [(iterLineGraphLineGraphIso G 1).maxDegree_eq, h1, hmaxL]; norm_num
  have hiso3 : iterLineGraph G 3 ≃g iterLineGraph G.lineGraph 2 := iterLineGraphLineGraphIso G 2
  have hmax3 : (iterLineGraph G 3).maxDegree = 5 := by
    rw [hiso3.maxDegree_eq, hmax_L2, hmaxL]; norm_num
  obtain ⟨hdgc, hk_eq⟩ := dgc_six_of_tri3_max5 (isProlific_iff.mp hprof).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hprof).2.1)
    ((iso_hasDeltaTriangle_iff hiso3).mpr htri_L2) hmax3
  exact ⟨hdgc, hmax2, hk_eq⟩

/-- Vertex degrees in `cpGraph n` for `n ≥ 4`. -/
theorem cpGraph_degrees {n : ℕ} (hn : 4 ≤ n) :
    (cpGraph n).degree ⟨0, by omega⟩ = 3 ∧ (cpGraph n).degree ⟨n - 1, by omega⟩ = 1 ∧
      ∀ i : Fin n, 1 ≤ i.1 → i.1 ≤ n - 2 → (cpGraph n).degree i = 2 := by
  have h0 : (cpGraph n).neighborFinset ⟨0, by omega⟩ =
      {⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext x; simp only [SimpleGraph.mem_neighborFinset, cpGraph_adj, hn, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor <;> intro hx <;> omega
  have hp : (cpGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨0, by omega⟩} := by
    ext x; simp only [SimpleGraph.mem_neighborFinset, cpGraph_adj, hn, true_and,
      Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
    · intro hx; right; right; exact ⟨hx, trivial⟩
  have hmid : ∀ i : Fin n, 1 ≤ i.1 → i.1 ≤ n - 2 → (cpGraph n).degree i = 2 := fun i hi1 hi2 ↦ by
    have hs : (cpGraph n).neighborFinset i =
        {⟨i.1 - 1, by omega⟩, ⟨if i.1 = n - 2 then 0 else i.1 + 1, by split_ifs <;> omega⟩} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, cpGraph_adj, hn, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      split_ifs with h <;> (constructor <;> intro hx <;> omega)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hs, Finset.card_pair]
    intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega
  refine ⟨?_, ?_, hmid⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, h0, Finset.card_insert_of_notMem,
      Finset.card_pair]
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp [Fin.ext_iff]; omega
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, hp, Finset.card_singleton]

/-- Prolificness and exact `dgc = 6` formula for `cpGraph n` (`n ≥ 4`). -/
theorem dgc_cpGraph {n : ℕ} (hn : 4 ≤ n) :
    IsProlific (cpGraph n) ∧ dgc (cpGraph n) = 6 ∧
      (iterLineGraph (cpGraph n) 2).maxDegree = 4 ∧
      ∀ k : ℕ, k ≥ 3 → ((iterLineGraph (cpGraph n) k).maxDegree : ℚ) =
        6 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  have hconn := cpGraph_connected hn
  obtain ⟨hd0, hdp, hdmid⟩ := cpGraph_degrees hn
  let G := cpGraph n
  have hmaxG : G.maxDegree = 3 := le_antisymm (G.maxDegree_le_of_forall_degree_le 3 fun v ↦ by
    by_cases hv0 : v.1 = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0, hd0]
    · by_cases hvp : v.1 = n - 1
      · rw [show v = ⟨n - 1, by omega⟩ from Fin.ext hvp, hdp]; omega
      · rw [hdmid v (by omega) (by omega)]; omega) (hd0 ▸ G.degree_le_maxDegree _)
  have ha01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp [G, cpGraph_adj, hn]; omega
  have ha0e : G.Adj ⟨0, by omega⟩ ⟨n - 2, by omega⟩ := by
    simp [G, cpGraph_adj, hn, show 0 < n - 1 by omega, show n - 2 < n - 1 by omega]
  have ha0p : G.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by simp [G, cpGraph_adj, hn]
  have ha12 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    simp [G, cpGraph_adj, hn]; omega
  have hedge4 : 4 ≤ G.edgeFinset.card := by
    let S4 : Finset (Sym2 (Fin n)) :=
      {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨0, by omega⟩, ⟨n - 1, by omega⟩),
       s(⟨0, by omega⟩, ⟨n - 2, by omega⟩), s(⟨1, by omega⟩, ⟨2, by omega⟩)}
    have hSsub : S4 ⊆ G.edgeFinset := fun x hx ↦ by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact SimpleGraph.mem_edgeFinset.mpr ‹_›
    have hScard : S4.card = 4 := by
      simp only [S4]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;> repeat' constructor
      all_goals exact fun h ↦ sym2_fin_ne h (by dsimp; omega)
    exact hScard ▸ Finset.card_le_card hSsub
  have hprof : IsProlific G := ⟨hconn, hmaxG ▸ le_rfl, hedge4⟩
  let e1 : G.edgeSet := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ha01⟩
  let e2 : G.edgeSet := ⟨s(⟨0, by omega⟩, ⟨n - 2, by omega⟩), ha0e⟩
  let ep : G.edgeSet := ⟨s(⟨0, by omega⟩, ⟨n - 1, by omega⟩), ha0p⟩
  let e12 : G.edgeSet := ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), ha12⟩
  have hne_fn : ∀ {x y : Fin n} (hxy : ¬((x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0)))
      (hxy2 : ¬((x.1 = 0 ∧ y.1 = n - 2) ∨ (x.1 = n - 2 ∧ y.1 = 0))) (h : G.Adj x y),
      ⟨s(x, y), h⟩ ≠ e1 ∧ ⟨s(x, y), h⟩ ≠ e2 := fun h1 h2 _ ↦
    ⟨fun h ↦ sym2_fin_ne (congrArg Subtype.val h) h1,
     fun h ↦ sym2_fin_ne (congrArg Subtype.val h) h2⟩
  have he_deg : ∀ e : G.edgeSet, G.lineGraph.degree e = if e = e1 ∨ e = e2 then 3 else 2 := by
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    have hn2 : n - 2 < n := by omega
    have hn1 : n - 1 < n := by omega
    intro ⟨f, hf⟩
    induction f using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
      have hadj := (cpGraph_adj.mp hab).2
      rw [degree_lineGraph_edge hab]
      by_cases ha0 : a.1 = 0
      · have hb0 : b.1 ≠ 0 := fun h ↦ hab.ne (Fin.ext (ha0.trans h.symm))
        rcases (show b.1 = 1 ∨ b.1 = n - 2 ∨ b.1 = n - 1 by
          rcases hadj with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega) with hb1 | hb2 | hbp
        · obtain rfl : a = ⟨0, h0⟩ := Fin.ext ha0
          obtain rfl : b = ⟨1, h1⟩ := Fin.ext hb1
          have heq : (⟨s(⟨0, h0⟩, ⟨1, h1⟩), hab⟩ : G.edgeSet) = e1 := rfl
          rw [heq, ite_eq_left_iff.mpr fun h ↦ (h (.inl rfl)).elim, hd0,
            hdmid _ (by omega) (by omega)]
        · obtain rfl : a = ⟨0, h0⟩ := Fin.ext ha0
          obtain rfl : b = ⟨n - 2, hn2⟩ := Fin.ext hb2
          have heq : (⟨s(⟨0, h0⟩, ⟨n - 2, hn2⟩), hab⟩ : G.edgeSet) = e2 := rfl
          rw [heq, ite_eq_left_iff.mpr fun h ↦ (h (.inr rfl)).elim, hd0,
            hdmid _ (by omega) (by omega)]
        · obtain rfl : a = ⟨0, h0⟩ := Fin.ext ha0
          obtain rfl : b = ⟨n - 1, hn1⟩ := Fin.ext hbp
          rw [ite_eq_right_iff.mpr fun h ↦ by
              have := hne_fn (by dsimp; omega) (by dsimp; omega) hab; tauto, hd0, hdp]
      · by_cases hb0 : b.1 = 0
        · rcases (show a.1 = 1 ∨ a.1 = n - 2 ∨ a.1 = n - 1 by
            rcases hadj with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega) with ha1 | ha2 | hap
          · obtain rfl : b = ⟨0, h0⟩ := Fin.ext hb0
            obtain rfl : a = ⟨1, h1⟩ := Fin.ext ha1
            have heq : (⟨s(⟨1, h1⟩, ⟨0, h0⟩), hab⟩ : G.edgeSet) = e1 :=
              Subtype.ext Sym2.eq_swap
            rw [heq, ite_eq_left_iff.mpr fun h ↦ (h (.inl rfl)).elim, hd0,
              hdmid _ (by omega) (by omega)]
          · obtain rfl : b = ⟨0, h0⟩ := Fin.ext hb0
            obtain rfl : a = ⟨n - 2, hn2⟩ := Fin.ext ha2
            have heq : (⟨s(⟨n - 2, hn2⟩, ⟨0, h0⟩), hab⟩ : G.edgeSet) = e2 :=
              Subtype.ext Sym2.eq_swap
            rw [heq, ite_eq_left_iff.mpr fun h ↦ (h (.inr rfl)).elim, hd0,
              hdmid _ (by omega) (by omega)]
          · obtain rfl : b = ⟨0, h0⟩ := Fin.ext hb0
            obtain rfl : a = ⟨n - 1, hn1⟩ := Fin.ext hap
            rw [ite_eq_right_iff.mpr fun h ↦ by
                have := hne_fn (by dsimp; omega) (by dsimp; omega) hab; tauto, hd0, hdp]
        · have hm : 1 ≤ a.1 ∧ a.1 ≤ n - 2 ∧ 1 ≤ b.1 ∧ b.1 ≤ n - 2 := by
            rcases hadj with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          rw [ite_eq_right_iff.mpr fun h ↦ by have := hne_fn (by omega) (by omega) hab; tauto,
            hdmid a hm.1 hm.2.1, hdmid b hm.2.2.1 hm.2.2.2]
  have he12_ne : e1 ≠ e2 := fun h ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp; omega)
  have hep_not : ep ≠ e1 ∧ ep ≠ e2 := hne_fn (by dsimp; omega) (by dsimp; omega) ha0p
  have he12_not : e12 ≠ e1 ∧ e12 ≠ e2 := hne_fn (by dsimp; omega) (by dsimp; omega) ha12
  have h12_adj : G.lineGraph.Adj e1 e2 := lineGraph_adj_iff_exists.mpr
    ⟨he12_ne, ⟨0, by omega⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have h1p_adj : G.lineGraph.Adj e1 ep := lineGraph_adj_iff_exists.mpr
    ⟨hep_not.1.symm, ⟨0, by omega⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have h2p_adj : G.lineGraph.Adj e2 ep := lineGraph_adj_iff_exists.mpr
    ⟨hep_not.2.symm, ⟨0, by omega⟩, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have h1_12_adj : G.lineGraph.Adj e1 e12 := lineGraph_adj_iff_exists.mpr
    ⟨he12_not.1.symm, ⟨1, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  obtain ⟨hdgc, hmax2, hk_eq⟩ := lineGraph_dgc_six_of_two_delta_edges hprof e1 e2 he12_ne h12_adj
    he_deg ep ep e12 hep_not hep_not he12_not e1 e2 e1 (.inl rfl) (.inr rfl) (.inl rfl)
    h1p_adj h2p_adj h1_12_adj
    (fun hs ↦ (Sym2.eq_iff.mp hs).elim (fun ⟨h, _⟩ ↦ he12_ne h) (fun ⟨h, _⟩ ↦ hep_not.1 h.symm))
    (fun hs ↦ (Sym2.eq_iff.mp hs).elim
      (fun ⟨_, h⟩ ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [ep, e12]; omega))
      (fun ⟨h, _⟩ ↦ he12_not.1 h.symm))
    (fun hs ↦ (Sym2.eq_iff.mp hs).elim (fun ⟨h, _⟩ ↦ he12_ne h.symm)
      (fun ⟨h, _⟩ ↦ he12_not.2 h.symm))
  exact ⟨hprof, hdgc, hmax2, hk_eq⟩

/-- Explicit isomorphism `CP_4 ≃g L(G_1)`. -/
def cpGraph_four_iso_lineGraph_g1Graph : cpGraph 4 ≃g g1Graph.lineGraph :=
  let e01 : g1Graph.edgeSet := ⟨s(0, 1), by simp [g1Graph_adj]⟩
  let e02 : g1Graph.edgeSet := ⟨s(0, 2), by simp [g1Graph_adj]⟩
  let e03 : g1Graph.edgeSet := ⟨s(0, 3), by simp [g1Graph_adj]⟩
  let e14 : g1Graph.edgeSet := ⟨s(1, 4), by simp [g1Graph_adj]⟩
  { toFun := fun | 0 => e01 | 1 => e02 | 2 => e03 | 3 => e14
    invFun := fun ⟨f, _⟩ ↦
      if f = s(0, 1) then 0 else if f = s(0, 2) then 1 else if f = s(0, 3) then 2 else 3
    left_inv := fun i ↦ by fin_cases i <;> decide
    right_inv := fun ⟨f, hf⟩ ↦ by
      induction f using Sym2.ind with | _ a b =>
        have hab : g1Graph.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
        fin_cases a <;> fin_cases b <;> dsimp only at * <;>
          first
          | exact absurd hab (by decide)
          | (apply Subtype.ext; dsimp only [e01, e02, e03, e14]
             simp only [Sym2.eq_iff, Fin.isValue]; norm_num)
    map_rel_iff' := fun {a b} ↦ by
      simp only [SimpleGraph.lineGraph_adj_iff_exists]
      fin_cases a <;> fin_cases b <;> simp [cpGraph_adj, e01, e02, e03, e14] }

/-- **Erratum counterexample for literal `IterContainedLe` (`x ≤ y`)**:
`CP_4 ≤_{0,1} G_1` (`0 ≤ 1` and `CP_4 ⊑ L^1(G_1)`), yet `¬ MaxDegLeFrom (cpGraph 4) g1Graph 0`
and `dgc g1Graph = 3 < 6 = dgc (cpGraph 4)`. -/
theorem counterexample_comp1_literal :
    IsProlific (cpGraph 4) ∧ IsProlific g1Graph ∧
      IterContainedLe (cpGraph 4) g1Graph 0 1 ∧
      ¬ MaxDegLeFrom (cpGraph 4) g1Graph 0 ∧
      dgc g1Graph < dgc (cpGraph 4) := by
  obtain ⟨hp_cp, hdgc_cp, hmax2_cp, hk_cp⟩ := dgc_cpGraph (by omega : 4 ≤ 4)
  have hsub : iterLineGraph (cpGraph 4) 0 ⊑ iterLineGraph g1Graph 1 :=
    (iterLineGraphZeroIso _).isContained.trans
      (cpGraph_four_iso_lineGraph_g1Graph.isContained.trans
        (iterLineGraphSuccIso g1Graph 0).symm.isContained)
  have hnot : ¬ MaxDegLeFrom (cpGraph 4) g1Graph 0 := by
    intro hm
    have h3 := hm 3 (by omega)
    have hq := hk_cp 3 le_rfl
    have hpow : (2 : ℚ) ^ (((3 : ℕ) : ℤ) - 4) = 1 / 2 := by norm_num
    rw [hpow] at hq
    have hdeg_cp : (iterLineGraph (cpGraph 4) 3).maxDegree = 5 := by
      exact_mod_cast (by linarith : ((iterLineGraph (cpGraph 4) 3).maxDegree : ℚ) = 5)
    have hiso3 : iterLineGraph g1Graph 3 ≃g iterLineGraph (cpGraph 4) 2 :=
      (iterLineGraphLineGraphIso g1Graph 2).trans
        (isoIterLineGraph cpGraph_four_iso_lineGraph_g1Graph.symm 2)
    have hdeg_g1 : (iterLineGraph g1Graph 3).maxDegree = 4 := by rw [hiso3.maxDegree_eq, hmax2_cp]
    omega
  have hk_g1 : ∀ k : ℕ, k ≥ 4 → ((iterLineGraph g1Graph k).maxDegree : ℚ) =
      3 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hiso_k : iterLineGraph g1Graph (m + 4) ≃g iterLineGraph (cpGraph 4) (m + 3) := by
      rw [show m + 4 = (m + 3) + 1 by omega]
      exact (iterLineGraphLineGraphIso g1Graph (m + 3)).trans
        (isoIterLineGraph cpGraph_four_iso_lineGraph_g1Graph.symm (m + 3))
    rw [hiso_k.maxDegree_eq, hk_cp (m + 3) (by omega)]
    have hexp : ((m + 3 : ℕ) : ℤ) - 4 = (((m + 4 : ℕ) : ℤ) - 4) - 1 := by omega
    rw [hexp, zpow_sub₀ two_zpow_ne_zero, zpow_one]; ring
  have hdgc_g1 : dgc g1Graph = 3 := dgc_eq_of_eventually
    ((isProlific_iff.mp isProlific_g1Graph).1)
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp isProlific_g1Graph).2.1) hk_g1
  refine ⟨hp_cp, isProlific_g1Graph, ⟨by omega, hsub⟩, hnot, by rw [hdgc_g1, hdgc_cp]; norm_num⟩

/-- **Lemma `CycPen`**: every prolific graph `G` containing a cycle `cycleGraph m ⊑ G` (`m ≥ 3`)
satisfies `6 * 2^{k - 4} + 2 ≤ Δ(L^k(G))` for all `k ≥ 3`, and hence `6 ≤ dgc G`. -/
theorem lemma_cyc_pen {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hprof : IsProlific G) {m : ℕ} (hm : 3 ≤ m) (hcyc : SimpleGraph.cycleGraph m ⊑ G) :
    (∀ k : ℕ, k ≥ 3 → 6 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ)) ∧
      6 ≤ dgc G := by
  classical
  obtain ⟨f⟩ := hcyc; have hf_inj : Function.Injective f := f.injective
  have : NeZero m := ⟨by omega⟩
  have hcyc_adj : ∀ i : Fin m,
      G.Adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := fun i ↦ by
    apply f.toHom.map_adj; rw [SimpleGraph.cycleGraph_adj']; right
    have hsub : ((⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) - i).1 = 1 := by
      rw [Fin.val_sub]; dsimp only; by_cases hi1 : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi1, show m - i.1 + (i.1 + 1) = m + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < m)]
      · have him : i.1 = m - 1 := by have := i.2; omega
        rw [him, show m - 1 + 1 = m by omega, Nat.mod_self, add_zero,
          show m - (m - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < m)]
    exact hsub
  have hstep_mod : ∀ (a : Fin m) (t : ℕ),
      G.Adj (f ⟨(a.1 + t) % m, Nat.mod_lt _ (by omega)⟩)
        (f ⟨(a.1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩) := fun a t ↦ by
    have h := hcyc_adj ⟨(a.1 + t) % m, Nat.mod_lt _ (by omega)⟩
    have hmod : ((a.1 + t) % m + 1) % m = (a.1 + (t + 1)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf
    rwa [show (⟨((a.1 + t) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
      ⟨(a.1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod] at h
  have hrot_inj : ∀ (a : Fin m) {n' : ℕ} (off : Fin n' → ℕ), (∀ i, off i < m) →
      Function.Injective off →
      Function.Injective fun i ↦ f ⟨(a.1 + off i) % m, Nat.mod_lt _ (by omega)⟩ :=
    fun a {n'} off hlt hinj i j hij ↦ by
      have hfin := Fin.val_eq_of_eq (hf_inj hij); dsimp at hfin
      have ha_lt : a.1 < m := a.2
      have hmod : ∀ t : ℕ, t < m → ((a.1 + t) % m + (m - a.1)) % m = t := fun t ht ↦ by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a.1 + t + (m - a.1) = m + t by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
      have h1 := congrArg (fun t ↦ (t + (m - a.1)) % m) hfin
      rw [hmod (off i) (hlt i), hmod (off j) (hlt j)] at h1; exact hinj h1
  have hcp_exists : ∃ n' ≥ 4, cpGraph n' ⊑ G := by
    by_cases hext : ∃ (a : Fin m) (w : V), G.Adj (f a) w ∧ ∀ x : Fin m, f x ≠ w
    · obtain ⟨a, w, haw, hw_out⟩ := hext
      let g : Fin (m + 1) → V := fun i ↦
        if hi : i.1 < m then f ⟨(a.1 + i.1) % m, Nat.mod_lt _ (by omega)⟩ else w
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [g, hi, hj, ↓reduceDIte] at hij
          have hfin : (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ :=
            hrot_inj a Fin.val Fin.isLt (fun _ _ h ↦ Fin.ext h) hij
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfin)
        · simp only [g, hi, hj, ↓reduceDIte] at hij; exact (hw_out _ hij).elim
        · simp only [g, hi, hj, ↓reduceDIte] at hij; exact (hw_out _ hij.symm).elim
        · exact Fin.ext (by omega)
      have hg_adj : ∀ {u v : Fin (m + 1)}, (cpGraph (m + 1)).Adj u v → G.Adj (g u) (g v) := by
        intro u v huv
        have hstep := fun {x y : Fin (m + 1)} (hx : x.1 < m) (hy : y.1 < m)
            (hxy : x.1 + 1 = y.1 ∨ (x.1 = m - 1 ∧ y.1 = 0)) ↦ by
          have hadj := hstep_mod a x.1
          have hmod : (a.1 + (x.1 + 1)) % m = (a.1 + y.1) % m := by
            rcases hxy with h1 | ⟨hx1, hy0⟩
            · rw [h1]
            · rw [hx1, hy0, show a.1 + (m - 1 + 1) = a.1 + m by omega, Nat.add_mod_right, add_zero]
          rwa [show (⟨(a.1 + (x.1 + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(a.1 + y.1) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod] at hadj
        rcases (cpGraph_adj.mp huv).2 with ⟨hu, hv, h⟩ | ⟨hu0, hvm⟩ | ⟨hv0, hum⟩
        · have hu' : u.1 < m := by omega
          have hv' : v.1 < m := by omega
          simp only [g, hu', hv', ↓reduceDIte]
          rcases h with h1 | h1 | ⟨hu0, hvm⟩ | ⟨hv0, hum⟩
          · exact hstep hu' hv' (.inl h1)
          · exact (hstep hv' hu' (.inl h1)).symm
          · exact (hstep hv' hu' (.inr ⟨by omega, hu0⟩)).symm
          · exact hstep hu' hv' (.inr ⟨by omega, hv0⟩)
        · have hmn : ¬ m < m := Nat.lt_irrefl m
          simp only [g, show u.1 < m by omega, hmn, ↓reduceDIte, show v.1 = m by omega]
          rwa [show (⟨(a.1 + u.1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a from
            Fin.ext (by simp [hu0, Nat.mod_eq_of_lt a.2])]
        · have hmn : ¬ m < m := Nat.lt_irrefl m
          simp only [g, show v.1 < m by omega, hmn, ↓reduceDIte, show u.1 = m by omega]
          have hfa : a = ⟨(a.1 + v.1) % m, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simp [hv0, Nat.mod_eq_of_lt a.2])
          exact (hfa ▸ haw).symm
      exact ⟨m + 1, by omega, ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩⟩
    · push Not at hext
      have hmax3 := (isProlific_iff.mp hprof).2.1
      have : Nonempty V := (isProlific_iff.mp hprof).1.nonempty
      obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
      have hv0_in : ∃ a : Fin m, f a = v₀ := by
        by_contra hnot
        let S : Finset V := Finset.univ.image f
        have hv_not : v₀ ∉ S := by simpa [S] using hnot
        obtain ⟨w, hw_not, g, hg_in, hgw⟩ := walk_exists_exit_bound S
          ((isProlific_iff.mp hprof).1 (f 0) v₀).some
          (Finset.mem_image_of_mem f (Finset.mem_univ 0)) hv_not
        obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hg_in
        obtain ⟨x, hx⟩ := hext a w (ha_eq ▸ hgw)
        exact hw_not (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      obtain ⟨a, rfl⟩ := hv0_in
      have hdeg3 : 3 ≤ G.degree (f a) := by omega
      let prev : Fin m := ⟨(a.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      let next : Fin m := ⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hpos : 0 < (G.neighborFinset (f a) \ {f prev, f next}).card := by
        rw [Finset.card_sdiff_of_subset, SimpleGraph.card_neighborFinset_eq_degree]
        · have := Finset.card_le_two (a := f prev) (b := f next); omega
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl
          · have h := (hcyc_adj prev).symm
            have hm' : (prev.1 + 1) % m = a.1 := by
              dsimp [prev]; by_cases ha0 : a.1 = 0
              · simp [ha0, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega]
              · rw [show a.1 + m - 1 = m + (a.1 - 1) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega : a.1 - 1 < m), show a.1 - 1 + 1 = a.1 by omega,
                  Nat.mod_eq_of_lt a.2]
            rwa [show (⟨(prev.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a from
              Fin.ext hm'] at h
          · exact hcyc_adj a
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hw
      obtain ⟨haw, hw_prev, hw_next⟩ := hw
      obtain ⟨b, rfl⟩ := hext a w haw
      let k := (b.1 + m - a.1) % m
      have hadd_b : (k + a.1) % m = b.1 := by
        dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.1 + m - a.1 + a.1 = m + b.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt b.2]
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt2; rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt a.2] at hadd_b
          exact haw.ne (congrArg f (Fin.ext hadd_b))
        · rw [hk1, add_comm] at hadd_b
          exact hw_next (congrArg f (Fin.ext hadd_b.symm))
      have hk_le : k ≤ m - 2 := by
        by_contra hgt
        have hk_last : k = m - 1 := by have := Nat.mod_lt (b.1 + m - a.1) (by omega : 0 < m); omega
        rw [hk_last] at hadd_b
        exact hw_prev (congrArg f (Fin.ext (by
          dsimp [prev]; rw [← hadd_b]; congr 1; omega)))
      let n' := m - k + 2
      let off : Fin n' → ℕ := fun i ↦ if i.1 = 0 then 0 else if i.1 = n' - 1 then 1 else k + i.1 - 1
      have hoff_lt : ∀ i, off i < m := fun i ↦ by dsimp [off]; split_ifs <;> omega
      have hoff_inj : Function.Injective off := fun i j h ↦ by
        dsimp [off] at h; split_ifs at h <;> exact Fin.ext (by omega)
      let g : Fin n' → V := fun i ↦ f ⟨(a.1 + off i) % m, Nat.mod_lt _ (by omega)⟩
      have hg_inj : Function.Injective g := hrot_inj a off hoff_lt hoff_inj
      have hg_eq : ∀ (x : Fin n') (t : ℕ), off x = t →
          g x = f ⟨(a.1 + t) % m, Nat.mod_lt _ (by omega)⟩ := fun x t ht ↦ by simp only [g, ht]
      have h0b : G.Adj (f ⟨(a.1 + 0) % m, Nat.mod_lt _ (by omega)⟩)
          (f ⟨(a.1 + k) % m, Nat.mod_lt _ (by omega)⟩) := by
        have ha_eq : (⟨(a.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a :=
          Fin.ext (by simp [Nat.mod_eq_of_lt a.2])
        have hb_eq : (⟨(a.1 + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = b := by
          rw [add_comm] at hadd_b; exact Fin.ext hadd_b
        rwa [ha_eq, hb_eq]
      have hg_adj : ∀ {u v : Fin n'}, (cpGraph n').Adj u v → G.Adj (g u) (g v) := fun {u v} huv ↦ by
        have hadj_step : ∀ x y : Fin n', x.1 < n' - 1 → y.1 < n' - 1 → x.1 + 1 = y.1 →
            G.Adj (g x) (g y) := fun x y hx hy hxy ↦ by
          by_cases hx0 : x.1 = 0
          · rw [hg_eq x 0 (by dsimp [off]; simp [hx0]),
              hg_eq y k (by dsimp [off]; split_ifs <;> omega)]
            exact h0b
          · rw [hg_eq x (k + x.1 - 1) (by dsimp [off]; split_ifs <;> omega),
              hg_eq y (k + x.1 - 1 + 1) (by dsimp [off]; split_ifs <;> omega)]
            exact hstep_mod a (k + x.1 - 1)
        have hadj_close : ∀ x y : Fin n', x.1 = 0 → y.1 = n' - 2 → G.Adj (g x) (g y) :=
          fun x y hx hy ↦ by
            have h := (hstep_mod a (m - 1)).symm
            have hmod : (a.1 + (m - 1 + 1)) % m = (a.1 + 0) % m := by
              rw [show m - 1 + 1 = m by omega, Nat.add_mod_right, add_zero]
            rw [hg_eq x 0 (by dsimp [off]; simp [hx]),
              hg_eq y (m - 1) (by dsimp [off]; split_ifs <;> omega),
              show (⟨(a.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨(a.1 + (m - 1 + 1)) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod.symm]
            exact h
        rcases (cpGraph_adj.mp huv).2 with ⟨hu, hv, h⟩ | ⟨hu0, hvp⟩ | ⟨hv0, hup⟩
        · rcases h with h1 | h1 | ⟨hu0, hv2⟩ | ⟨hv0, hu2⟩
          · exact hadj_step u v hu hv h1
          · exact (hadj_step v u hv hu h1).symm
          · exact hadj_close u v hu0 hv2
          · exact (hadj_close v u hv0 hu2).symm
        · rw [hg_eq u 0 (by dsimp [off]; simp [hu0]),
            hg_eq v 1 (by dsimp [off]; split_ifs <;> omega)]
          exact hstep_mod a 0
        · rw [hg_eq v 0 (by dsimp [off]; simp [hv0]),
            hg_eq u 1 (by dsimp [off]; split_ifs <;> omega)]
          exact (hstep_mod a 0).symm
      exact ⟨n', by omega, ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩⟩
  obtain ⟨n', hn', hcp⟩ := hcp_exists
  obtain ⟨hp_cp, hdgc_cp, _, hk_cp⟩ := dgc_cpGraph hn'
  have hcomp : MaxDegLeFrom (cpGraph n') G 0 :=
    lemma_comp1 hp_cp hprof ⟨le_rfl, (iterLineGraphZeroIso _).isContained.trans
      (hcp.trans (iterLineGraphZeroIso _).symm.isContained)⟩
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [← hk_cp k hk]; exact Nat.cast_le.mpr (hcomp k (by omega))
  · rw [← hdgc_cp]; exact observation_r2_to_dgc hp_cp hprof ⟨le_rfl,
      (iterLineGraphZeroIso _).isContained.trans
        (hcp.trans (iterLineGraphZeroIso _).symm.isContained)⟩

/-- Acyclic-failure corollary of `lemma_cyc_pen`: any prolific graph containing a cycle
(`¬ G.IsAcyclic`) satisfies `6 * 2^{k - 4} + 2 ≤ Δ(L^k(G))` for all `k ≥ 3` and `6 ≤ dgc G`. -/
theorem lemma_cyc_pen_of_not_isAcyclic {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hprof : IsProlific G) (hnot : ¬ G.IsAcyclic) :
    (∀ k : ℕ, k ≥ 3 → 6 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ)) ∧
      6 ≤ dgc G := by
  obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
  exact lemma_cyc_pen hprof hc.three_le_length
    ((SimpleGraph.cycleGraph_isContained_iff (lt_of_lt_of_le (by omega) hc.three_le_length)).mpr
      ⟨u, c, hc, rfl⟩)

private lemma adj_of_star_edges {U : Type*} {H : SimpleGraph U} {v x y : U} (hxy : x ≠ y)
    (hx : H.Adj v x) (hy : H.Adj v y) :
    H.lineGraph.Adj ⟨s(v, x), hx⟩ ⟨s(v, y), hy⟩ :=
  lineGraph_adj_iff_exists.mpr ⟨fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxy h2
    · exact hy.ne h1, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

private lemma lineGraph_tri_ge3_bound {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e₁ e₂ e₃ : G.edgeSet} (h12 : G.lineGraph.Adj e₁ e₂)
    (h23 : G.lineGraph.Adj e₂ e₃) (h31 : G.lineGraph.Adj e₃ e₁)
    (hd1 : 3 ≤ G.lineGraph.degree e₁) (hd2 : 3 ≤ G.lineGraph.degree e₂)
    (hd3 : 3 ≤ G.lineGraph.degree e₃) {k : ℕ} (hk : 1 ≤ k) :
    8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htri := (lemma_delta_or_more_triangle (G := G.lineGraph) (k := 0)
    h12 h23 h31 hd1 hd2 hd3 (by omega : 0 ≤ m)).2
  rw [(iterLineGraphLineGraphIso G m).maxDegree_eq]
  rw [Nat.sub_zero, show m = (m + 1) - 1 by omega] at htri
  exact cast_zpow_add_two_of_ge1 hk htri rfl

/-- **Lemma `Deg4Above`**: if `G` is prolific and `4 ≤ G.maxDegree`, then
`8 * 2^{k - 4} + 2 ≤ Δ(L^k(G))` for all `k ≥ 1`, and `8 ≤ dgc G`. -/
theorem lemma_deg4_above {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hprof : IsProlific G) (hdeg4 : 4 ≤ G.maxDegree) :
    (∀ k : ℕ, k ≥ 1 → 8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ)) ∧
      8 ≤ dgc G := by
  classical
  have : Nonempty V := (isProlific_iff.mp hprof).1.nonempty
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have h4 : 4 ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← hv]; exact hdeg4
  obtain ⟨S, hSsub, hScard⟩ :=
    Finset.exists_subset_card_eq (by omega : 3 ≤ (G.neighborFinset v).card)
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hva : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp (hSsub (by simp [hSeq]))
  have hvb : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).mp (hSsub (by simp [hSeq]))
  have hvc : G.Adj v c := (SimpleGraph.mem_neighborFinset G v c).mp (hSsub (by simp [hSeq]))
  have hdeg_ge3 : ∀ {x : V} (hx : G.Adj v x), 3 ≤ G.lineGraph.degree ⟨s(v, x), hx⟩ :=
    fun {x} hx ↦ by rw [degree_lineGraph_edge hx]; have := one_le_deg_of_adj hx.symm; omega
  have hbound : ∀ k : ℕ, k ≥ 1 →
      8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ) := fun k hk ↦
    lineGraph_tri_ge3_bound (adj_of_star_edges hab_ne hva hvb)
      (adj_of_star_edges hbc_ne hvb hvc) (adj_of_star_edges hac_ne.symm hvc hva)
      (hdeg_ge3 hva) (hdeg_ge3 hvb) (hdeg_ge3 hvc) hk
  exact ⟨hbound, dgc_ge_of_eventually_ge (isProlific_iff.mp hprof).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hprof).2.1) hbound⟩

/-- **Lemma `Deg3to3deg2`** (repaired `=` → `≥`): if `G` is prolific and contains a vertex `v` of
degree `≥ 3` adjacent to three distinct vertices `v₁, v₂, v₃` of degree `≥ 2`, then
`8 * 2^{k - 4} + 2 ≤ Δ(L^k(G))` for all `k ≥ 1`, and `8 ≤ dgc G`. -/
theorem lemma_deg3_to_3deg2 {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hprof : IsProlific G)
    (h3 : ∃ v v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      G.Adj v v₁ ∧ G.Adj v v₂ ∧ G.Adj v v₃ ∧
      3 ≤ G.degree v ∧ 2 ≤ G.degree v₁ ∧ 2 ≤ G.degree v₂ ∧ 2 ≤ G.degree v₃) :
    (∀ k : ℕ, k ≥ 1 → 8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ)) ∧
      8 ≤ dgc G := by
  obtain ⟨v, v₁, v₂, v₃, h12, h13, h23, hv1, hv2, hv3, hdv, hd1, hd2, hd3⟩ := h3
  have hdeg_ge3 : ∀ {x : V} (hx : G.Adj v x), 2 ≤ G.degree x →
      3 ≤ G.lineGraph.degree ⟨s(v, x), hx⟩ := fun {x} hx hdx ↦ by
    rw [degree_lineGraph_edge hx]; omega
  have hbound : ∀ k : ℕ, k ≥ 1 →
      8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ) := fun k hk ↦
    lineGraph_tri_ge3_bound (adj_of_star_edges h12 hv1 hv2)
      (adj_of_star_edges h23 hv2 hv3) (adj_of_star_edges h13.symm hv3 hv1)
      (hdeg_ge3 hv1 hd1) (hdeg_ge3 hv2 hd2) (hdeg_ge3 hv3 hd3) hk
  exact ⟨hbound, dgc_ge_of_eventually_ge (isProlific_iff.mp hprof).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hprof).2.1) hbound⟩

/-- **Erratum counterexample for literal `=` in `Deg3to3deg2`**: `K_4 = (⊤ : SimpleGraph (Fin 4))`
is prolific and satisfies the hypotheses of `Deg3to3deg2`, yet
`Δ(L^1(K_4)) = 4 ≠ 3 = 8 * 2^{-3} + 2`. -/
theorem counterexample_deg3_to_3deg2_literal :
    IsProlific (⊤ : SimpleGraph (Fin 4)) ∧
      (∃ v v₁ v₂ v₃ : Fin 4, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        (⊤ : SimpleGraph (Fin 4)).Adj v v₁ ∧ (⊤ : SimpleGraph (Fin 4)).Adj v v₂ ∧
        (⊤ : SimpleGraph (Fin 4)).Adj v v₃ ∧
        3 ≤ (⊤ : SimpleGraph (Fin 4)).degree v ∧ 2 ≤ (⊤ : SimpleGraph (Fin 4)).degree v₁ ∧
        2 ≤ (⊤ : SimpleGraph (Fin 4)).degree v₂ ∧ 2 ≤ (⊤ : SimpleGraph (Fin 4)).degree v₃) ∧
      ((iterLineGraph (⊤ : SimpleGraph (Fin 4)) 1).maxDegree : ℚ) ≠
        8 * (2 : ℚ) ^ ((1 : ℤ) - 4) + 2 := by
  have hmax : (iterLineGraph (⊤ : SimpleGraph (Fin 4)) 1).maxDegree = 4 := by decide
  refine ⟨⟨SimpleGraph.connected_top, by decide, by decide⟩, ⟨0, 1, 2, 3, by decide⟩, ?_⟩
  rw [hmax]; norm_num

/-- **Lemma `Deg3toDeg3`** (repaired with `G.Adj v₁ v₂`): if `G` is prolific and contains two
adjacent vertices `v₁, v₂` of degree at least `3`, then `8 * 2^{k - 4} + 2 ≤ Δ(L^k(G))` for all
`k ≥ 2`, and `8 ≤ dgc G`. -/
theorem lemma_deg3_to_deg3 {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hprof : IsProlific G)
    (hadj3 : ∃ v₁ v₂ : V, G.Adj v₁ v₂ ∧ 3 ≤ G.degree v₁ ∧ 3 ≤ G.degree v₂) :
    (∀ k : ℕ, k ≥ 2 → 8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ)) ∧
      8 ≤ dgc G := by
  classical
  obtain ⟨v₁, v₂, h12, hd1, hd2⟩ := hadj3
  have hsub1 : 2 ≤ (G.neighborFinset v₁ \ {v₂}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((SimpleGraph.mem_neighborFinset G v₁ v₂).mpr h12)), Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hsub2 : 2 ≤ (G.neighborFinset v₂ \ {v₁}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((SimpleGraph.mem_neighborFinset G v₂ v₁).mpr h12.symm)), Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨S₁, hS1, hC1⟩ := Finset.exists_subset_card_eq hsub1
  obtain ⟨S₂, hS2, hC2⟩ := Finset.exists_subset_card_eq hsub2
  obtain ⟨u₁, u₂, hu12, hS1eq⟩ := Finset.card_eq_two.mp hC1
  obtain ⟨u₃, u₄, _, hS2eq⟩ := Finset.card_eq_two.mp hC2
  have hu1_mem := Finset.mem_sdiff.mp (hS1 (show u₁ ∈ S₁ by simp [hS1eq]))
  have hu2_mem := Finset.mem_sdiff.mp (hS1 (show u₂ ∈ S₁ by simp [hS1eq]))
  have hu3_mem := Finset.mem_sdiff.mp (hS2 (show u₃ ∈ S₂ by simp [hS2eq]))
  have hv1u1 : G.Adj v₁ u₁ := (SimpleGraph.mem_neighborFinset G v₁ u₁).mp hu1_mem.1
  have hv1u2 : G.Adj v₁ u₂ := (SimpleGraph.mem_neighborFinset G v₁ u₂).mp hu2_mem.1
  have hv2u3 : G.Adj v₂ u₃ := (SimpleGraph.mem_neighborFinset G v₂ u₃).mp hu3_mem.1
  have hu1_ne2 : u₁ ≠ v₂ := Finset.notMem_singleton.mp hu1_mem.2
  have hu2_ne2 : u₂ ≠ v₂ := Finset.notMem_singleton.mp hu2_mem.2
  have hu3_ne1 : u₃ ≠ v₁ := Finset.notMem_singleton.mp hu3_mem.2
  let e : G.edgeSet := ⟨s(v₁, v₂), h12⟩; let e₁ : G.edgeSet := ⟨s(v₁, u₁), hv1u1⟩
  let e₂ : G.edgeSet := ⟨s(v₁, u₂), hv1u2⟩; let e₃ : G.edgeSet := ⟨s(v₂, u₃), hv2u3⟩
  have hne_1 : e ≠ e₁ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun ⟨_, ha⟩ ↦ hu1_ne2 ha.symm) (fun ⟨_, ha⟩ ↦ h12.ne ha.symm)
  have hne_2 : e ≠ e₂ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun ⟨_, ha⟩ ↦ hu2_ne2 ha.symm) (fun ⟨_, ha⟩ ↦ h12.ne ha.symm)
  have hne_3 : e ≠ e₃ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun ⟨ha, _⟩ ↦ h12.ne ha) (fun ⟨ha, _⟩ ↦ hu3_ne1 ha.symm)
  have hne_12 : e₁ ≠ e₂ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun ⟨_, ha⟩ ↦ hu12 ha) (fun ⟨_, ha⟩ ↦ hv1u1.ne ha.symm)
  have hne_13 : e₁ ≠ e₃ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun ⟨ha, _⟩ ↦ h12.ne ha) (fun ⟨_, ha⟩ ↦ hu1_ne2 ha)
  have hne_23 : e₂ ≠ e₃ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun ⟨ha, _⟩ ↦ h12.ne ha) (fun ⟨_, ha⟩ ↦ hu2_ne2 ha)
  have hadj_1 : G.lineGraph.Adj e e₁ :=
    lineGraph_adj_iff_exists.mpr ⟨hne_1, v₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hadj_2 : G.lineGraph.Adj e e₂ :=
    lineGraph_adj_iff_exists.mpr ⟨hne_2, v₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hadj_3 : G.lineGraph.Adj e e₃ :=
    lineGraph_adj_iff_exists.mpr ⟨hne_3, v₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have hdege : 4 ≤ G.lineGraph.degree e := by rw [degree_lineGraph_edge h12]; omega
  have hdeg_L : ∀ {u v : V} (hdu : 3 ≤ G.degree u) (huv : G.Adj u v),
      2 ≤ G.lineGraph.degree ⟨s(u, v), huv⟩ := fun {u v} hdu huv ↦ by
    rw [degree_lineGraph_edge huv]; have hv := one_le_deg_of_adj huv.symm; omega
  have hdeg_s : ∀ {x : G.edgeSet} (hx : G.lineGraph.Adj e x), 2 ≤ G.lineGraph.degree x →
      4 ≤ G.lineGraph.lineGraph.degree ⟨s(e, x), hx⟩ := fun {x} hx hdx ↦ by
    rw [degree_lineGraph_edge hx]; omega
  have hbound : ∀ k : ℕ, k ≥ 2 →
      8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 ≤ ((iterLineGraph G k).maxDegree : ℚ) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have htri := (lemma_delta_or_more_triangle (G := G.lineGraph) (k := 1)
      (adj_of_star_edges hne_12 hadj_1 hadj_2) (adj_of_star_edges hne_23 hadj_2 hadj_3)
      (adj_of_star_edges hne_13.symm hadj_3 hadj_1) (hdeg_s hadj_1 (hdeg_L hd1 hv1u1))
      (hdeg_s hadj_2 (hdeg_L hd1 hv1u2)) (hdeg_s hadj_3 (hdeg_L hd2 hv2u3))
      (by omega : 1 ≤ m + 1)).2
    rw [(iterLineGraphLineGraphIso G (m + 1)).maxDegree_eq]
    rw [show (m + 1 : ℕ) - 1 = (m + 2) - 2 by omega] at htri
    exact cast_zpow_add_two_of_ge2 hk htri rfl
  exact ⟨hbound, dgc_ge_of_eventually_ge (isProlific_iff.mp hprof).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hprof).2.1) hbound⟩

/-- Vertex degrees in `g4Graph`. -/
theorem g4Graph_degrees :
    g4Graph.degree 0 = 2 ∧ g4Graph.degree 1 = 3 ∧ g4Graph.degree 2 = 3 ∧
      g4Graph.degree 3 = 1 ∧ g4Graph.degree 4 = 1 ∧ g4Graph.degree 5 = 1 ∧
      g4Graph.degree 6 = 1 := by
  have hdeg : ∀ (v : Fin 7) (S : Finset (Fin 7)),
      (∀ w : Fin 7, g4Graph.Adj v w ↔ w ∈ S) → g4Graph.degree v = S.card := fun v S hS ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; rw [SimpleGraph.mem_neighborFinset, hS w]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdeg 0 {1, 2} (by decide)]; decide
  · rw [hdeg 1 {0, 3, 4} (by decide)]; decide
  · rw [hdeg 2 {0, 5, 6} (by decide)]; decide
  · rw [hdeg 3 {1} (by decide)]; decide
  · rw [hdeg 4 {1} (by decide)]; decide
  · rw [hdeg 5 {2} (by decide)]; decide
  · rw [hdeg 6 {2} (by decide)]; decide

/-- Exact degree growth constant `dgc g4Graph = 6` and asymptotic formula for `k ≥ 3`. -/
theorem g4Graph_dgc :
    dgc g4Graph = 6 ∧ (iterLineGraph g4Graph 2).maxDegree = 4 ∧
      ∀ k : ℕ, k ≥ 3 → ((iterLineGraph g4Graph k).maxDegree : ℚ) =
        6 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  have hdeg := g4Graph_degrees
  let e01 : g4Graph.edgeSet := ⟨s(0, 1), by simp [g4Graph_adj]⟩
  let e02 : g4Graph.edgeSet := ⟨s(0, 2), by simp [g4Graph_adj]⟩
  let e13 : g4Graph.edgeSet := ⟨s(1, 3), by simp [g4Graph_adj]⟩
  let e14 : g4Graph.edgeSet := ⟨s(1, 4), by simp [g4Graph_adj]⟩
  let e25 : g4Graph.edgeSet := ⟨s(2, 5), by simp [g4Graph_adj]⟩
  have hne_fn : ∀ {x y : Fin 7} (h1 : ¬((x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0)))
      (h2 : ¬((x.1 = 0 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 0))) (h : g4Graph.Adj x y),
      ⟨s(x, y), h⟩ ≠ e01 ∧ ⟨s(x, y), h⟩ ≠ e02 := fun h1 h2 _ ↦
    ⟨fun h ↦ sym2_fin_ne (congrArg Subtype.val h) h1,
     fun h ↦ sym2_fin_ne (congrArg Subtype.val h) h2⟩
  have he_deg : ∀ e : g4Graph.edgeSet, g4Graph.lineGraph.degree e =
      if e = e01 ∨ e = e02 then 3 else 2 := fun ⟨f, hf⟩ ↦ by
    induction f using Sym2.ind with | _ a b =>
      have hab : g4Graph.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
      rw [degree_lineGraph_edge hab]
      rcases g4Graph_adj.mp hab with
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · rw [ite_eq_left (.inl (Subtype.ext rfl)), hdeg.1, hdeg.2.1]
      · rw [ite_eq_left (.inr (Subtype.ext rfl)), hdeg.1, hdeg.2.2.1]
      · rw [ite_eq_left (.inl (Subtype.ext Sym2.eq_swap)), hdeg.2.1, hdeg.1]
      · rw [ite_eq_left (.inr (Subtype.ext Sym2.eq_swap)), hdeg.2.2.1, hdeg.1]
      all_goals
        rw [ite_eq_right_iff.mpr fun h ↦ by
          have := hne_fn (by decide) (by decide) hab; tauto]
        simp only [hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2.1, hdeg.2.2.2.2.1,
          hdeg.2.2.2.2.2.1, hdeg.2.2.2.2.2.2]
  have h12_ne : e01 ≠ e02 := fun h ↦
    sym2_fin_ne (congrArg Subtype.val h) (by dsimp [e01, e02]; omega)
  have hnot_13 := hne_fn (by dsimp; omega) (by dsimp; omega)
    (by simp [g4Graph_adj] : g4Graph.Adj 1 3)
  have hnot_14 := hne_fn (by dsimp; omega) (by dsimp; omega)
    (by simp [g4Graph_adj] : g4Graph.Adj 1 4)
  have hnot_25 := hne_fn (by dsimp; omega) (by dsimp; omega)
    (by simp [g4Graph_adj] : g4Graph.Adj 2 5)
  have h12_adj : g4Graph.lineGraph.Adj e01 e02 := lineGraph_adj_iff_exists.mpr
    ⟨h12_ne, 0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have h13_adj : g4Graph.lineGraph.Adj e01 e13 := lineGraph_adj_iff_exists.mpr
    ⟨hnot_13.1.symm, 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have h14_adj : g4Graph.lineGraph.Adj e01 e14 := lineGraph_adj_iff_exists.mpr
    ⟨hnot_14.1.symm, 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have h25_adj : g4Graph.lineGraph.Adj e02 e25 := lineGraph_adj_iff_exists.mpr
    ⟨hnot_25.2.symm, 2, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  exact lineGraph_dgc_six_of_two_delta_edges isProlific_g4Graph e01 e02
    h12_ne h12_adj he_deg e13 e14 e25 hnot_13 hnot_14 hnot_25 e01 e01 e02 (.inl rfl) (.inl rfl)
    (.inr rfl) h13_adj h14_adj h25_adj
    (fun hs ↦ (Sym2.eq_iff.mp hs).elim
      (fun ⟨_, h⟩ ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [e13, e14]; omega))
      (fun ⟨h, _⟩ ↦ hnot_14.1 h.symm))
    (fun hs ↦ (Sym2.eq_iff.mp hs).elim (fun ⟨h, _⟩ ↦ h12_ne h)
      (fun ⟨h, _⟩ ↦ hnot_25.1 h.symm))
    (fun hs ↦ (Sym2.eq_iff.mp hs).elim (fun ⟨h, _⟩ ↦ h12_ne h)
      (fun ⟨h, _⟩ ↦ hnot_25.1 h.symm))

/-- **Erratum counterexample for literal `Deg3toDeg3` omitting adjacency**: `g4Graph` is prolific
and has two distinct vertices `1, 2` of degree `3`, yet `dgc g4Graph = 6 < 8` (and
`Δ(L^3(g4Graph)) = 5 < 6`). -/
theorem counterexample_deg3_to_deg3_literal :
    IsProlific g4Graph ∧ g4Graph.degree 1 = 3 ∧ g4Graph.degree 2 = 3 ∧ (1 : Fin 7) ≠ 2 ∧
      (iterLineGraph g4Graph 3).maxDegree < 6 ∧ dgc g4Graph < 8 := by
  obtain ⟨hdgc_g4, _, hk_g4⟩ := g4Graph_dgc
  have hdeg := g4Graph_degrees
  have hmax3 : (iterLineGraph g4Graph 3).maxDegree = 5 := by
    have hq := hk_g4 3 le_rfl
    have hpow : (2 : ℚ) ^ (((3 : ℕ) : ℤ) - 4) = 1 / 2 := by norm_num
    rw [hpow] at hq
    exact_mod_cast (by linarith : ((iterLineGraph g4Graph 3).maxDegree : ℚ) = 5)
  refine ⟨isProlific_g4Graph, hdeg.2.1, hdeg.2.2.1, by simp, by omega, by rw [hdgc_g4]; norm_num⟩

end LocalDegreeLowerBounds

end Papers.arxiv_2602_09585
