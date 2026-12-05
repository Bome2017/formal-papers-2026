module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing Tuples, Walks, and Connectors in Dirac Graphs

Common-neighbor lower bounds, four-vertex absorbing tuple predicates, unabsorbed and absorbed
gadget walks, tuple counting, and disjoint connector extraction for Section 2.2 of
`arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type conditions* by
Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Dirac common-neighbor bounds**:
  `Papers.arxiv_2602_23801.two_mul_card_le_ncard_neighborSet_inter_of_dirac`,
  `Papers.arxiv_2602_23801.two_mul_card_le_card_neighborFinset_inter`.
- **Absorber tuples & counting**: `Papers.arxiv_2602_23801.IsAbsorberTuple`,
  `Papers.arxiv_2602_23801.mkTuple4`, `Papers.arxiv_2602_23801.isAbsorberTuple_mkTuple4`,
  `Papers.arxiv_2602_23801.card_absorberTuples_ge`.
- **Absorbing walks & connectors**: `Papers.arxiv_2602_23801.unabsorbedWalk`,
  `Papers.arxiv_2602_23801.unabsorbedWalk_spec`, `Papers.arxiv_2602_23801.absorbedWalk`,
  `Papers.arxiv_2602_23801.absorbedWalk_spec`,
  `Papers.arxiv_2602_23801.exists_distinct_connectors`.

## Source correspondence

- Section 2.2 (`\label{lem:absorber}` preliminaries):
  `two_mul_card_le_ncard_neighborSet_inter_of_dirac`, `IsAbsorberTuple`,
  `card_absorberTuples_ge`, `unabsorbedWalk`, `absorbedWalk`, `exists_distinct_connectors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph Finset

/-! ### 1. Common-Neighbor Lower Bound in Dirac Graphs -/

/-- In any finite graph `G` in which every vertex has degree at least `(1 / 2 + ε) * |V|`, every
pair of vertices `x, y` has at least `2 * ε * |V|` common neighbors. -/
theorem two_mul_card_le_ncard_neighborSet_inter_of_dirac {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hdeg : ∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) (x y : V) :
    2 * ε * (Fintype.card V : ℝ) ≤ ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) := by
  have hSum := Set.ncard_union_add_ncard_inter (G.neighborSet x) (G.neighborSet y)
    (Set.toFinite _) (Set.toFinite _)
  rw [G.ncard_neighborSet x, G.ncard_neighborSet y] at hSum
  have hUnion : (G.neighborSet x ∪ G.neighborSet y).ncard ≤ Fintype.card V :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hSumR : ((G.neighborSet x ∪ G.neighborSet y).ncard : ℝ) +
      ((G.neighborSet x ∩ G.neighborSet y).ncard : ℝ) = (G.degree x : ℝ) + (G.degree y : ℝ) := by
    exact_mod_cast hSum
  have hUnionR : ((G.neighborSet x ∪ G.neighborSet y).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hUnion
  linarith [hdeg x, hdeg y]

/-- `Finset`-cardinality form of `two_mul_card_le_ncard_neighborSet_inter_of_dirac`. -/
theorem two_mul_card_le_card_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hdeg : ∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) (x y : V) :
    2 * ε * (Fintype.card V : ℝ) ≤ ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) := by
  have hSetEq : G.neighborSet x ∩ G.neighborSet y =
      ↑(G.neighborFinset x ∩ G.neighborFinset y) := by
    ext z; simp
  have hEq : (G.neighborSet x ∩ G.neighborSet y).ncard =
      (G.neighborFinset x ∩ G.neighborFinset y).card := by
    rw [hSetEq, Set.ncard_coe_finset]
  rw [← hEq]
  exact two_mul_card_le_ncard_neighborSet_inter_of_dirac G hdeg x y

/-! ### 2. Absorber Tuples and Counting -/

/-- A `4`-tuple `t : Fin 4 → V` is an *absorbing tuple* for `v : V` in `G` if its entries are
pairwise distinct and disjoint from `v`, `t 0 — t 1 — t 2 — t 3` is a path in `G`, and `v` can be
absorbed between `t 0` and `t 2` via `t 0 — v — t 2 — t 1 — t 3`. -/
def IsAbsorberTuple {V : Type*} (G : SimpleGraph V) (v : V) (t : Fin 4 → V) : Prop :=
  Function.Injective t ∧ (∀ i : Fin 4, t i ≠ v) ∧
    G.Adj (t 0) (t 1) ∧ G.Adj (t 1) (t 2) ∧ G.Adj (t 2) (t 3) ∧
    G.Adj (t 0) v ∧ G.Adj v (t 2) ∧ G.Adj (t 1) (t 3)

lemma isAbsorberTuple_def {V : Type*} (G : SimpleGraph V) (v : V) (t : Fin 4 → V) :
    IsAbsorberTuple G v t = (Function.Injective t ∧ (∀ i : Fin 4, t i ≠ v) ∧
      G.Adj (t 0) (t 1) ∧ G.Adj (t 1) (t 2) ∧ G.Adj (t 2) (t 3) ∧
      G.Adj (t 0) v ∧ G.Adj v (t 2) ∧ G.Adj (t 1) (t 3)) := (rfl)

@[simp, grind =]
theorem isAbsorberTuple_iff {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V} :
    IsAbsorberTuple G v t ↔ Function.Injective t ∧ (∀ i : Fin 4, t i ≠ v) ∧
      G.Adj (t 0) (t 1) ∧ G.Adj (t 1) (t 2) ∧ G.Adj (t 2) (t 3) ∧
      G.Adj (t 0) v ∧ G.Adj v (t 2) ∧ G.Adj (t 1) (t 3) := Iff.rfl

theorem IsAbsorberTuple.injective {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : Function.Injective t := h.1

theorem IsAbsorberTuple.ne_vertex {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) (i : Fin 4) : t i ≠ v := h.2.1 i

theorem IsAbsorberTuple.adj_zero_one {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : G.Adj (t 0) (t 1) := h.2.2.1

theorem IsAbsorberTuple.adj_one_two {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : G.Adj (t 1) (t 2) := h.2.2.2.1

theorem IsAbsorberTuple.adj_two_three {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : G.Adj (t 2) (t 3) := h.2.2.2.2.1

theorem IsAbsorberTuple.adj_zero_vertex {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : G.Adj (t 0) v := h.2.2.2.2.2.1

theorem IsAbsorberTuple.adj_vertex_two {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : G.Adj v (t 2) := h.2.2.2.2.2.2.1

theorem IsAbsorberTuple.adj_one_three {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : G.Adj (t 1) (t 3) := h.2.2.2.2.2.2.2

/-- Constructs a `4`-tuple `Fin 4 → V` from four vertices `t₀, t₁, t₂, t₃`. -/
def mkTuple4 {V : Type*} (t₀ t₁ t₂ t₃ : V) : Fin 4 → V
  | 0 => t₀
  | 1 => t₁
  | 2 => t₂
  | 3 => t₃

lemma mkTuple4_def {V : Type*} (t₀ t₁ t₂ t₃ : V) :
    mkTuple4 t₀ t₁ t₂ t₃ = fun i : Fin 4 ↦
      match i with
      | 0 => t₀
      | 1 => t₁
      | 2 => t₂
      | 3 => t₃ := (rfl)

@[simp]
theorem mkTuple4_zero {V : Type*} (t₀ t₁ t₂ t₃ : V) : mkTuple4 t₀ t₁ t₂ t₃ 0 = t₀ := (rfl)

@[simp]
theorem mkTuple4_one {V : Type*} (t₀ t₁ t₂ t₃ : V) : mkTuple4 t₀ t₁ t₂ t₃ 1 = t₁ := (rfl)

@[simp]
theorem mkTuple4_two {V : Type*} (t₀ t₁ t₂ t₃ : V) : mkTuple4 t₀ t₁ t₂ t₃ 2 = t₂ := (rfl)

@[simp]
theorem mkTuple4_three {V : Type*} (t₀ t₁ t₂ t₃ : V) : mkTuple4 t₀ t₁ t₂ t₃ 3 = t₃ := (rfl)

private lemma mkTuple4_inj {V : Type*} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : V}
    (h : mkTuple4 a₀ a₁ a₂ a₃ = mkTuple4 b₀ b₁ b₂ b₃) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

/-- Sufficient adjacency and distinctness conditions for `mkTuple4 t₀ t₁ t₂ t₃` to be an
absorbing tuple for `v` in `G`. -/
theorem isAbsorberTuple_mkTuple4 {V : Type*} (G : SimpleGraph V) {v t₀ t₁ t₂ t₃ : V}
    (hv0 : G.Adj v t₀) (h01 : G.Adj t₀ t₁) (h1v : t₁ ≠ v)
    (hv2 : G.Adj v t₂) (h12 : G.Adj t₁ t₂) (h20 : t₂ ≠ t₀)
    (h13 : G.Adj t₁ t₃) (h23 : G.Adj t₂ t₃) (h3v : t₃ ≠ v) (h30 : t₃ ≠ t₀) :
    IsAbsorberTuple G v (mkTuple4 t₀ t₁ t₂ t₃) := by
  have h0v : t₀ ≠ v := (G.ne_of_adj hv0).symm
  have h2v : t₂ ≠ v := (G.ne_of_adj hv2).symm
  have h01_ne : t₀ ≠ t₁ := G.ne_of_adj h01
  have h12_ne : t₁ ≠ t₂ := G.ne_of_adj h12
  have h13_ne : t₁ ≠ t₃ := G.ne_of_adj h13
  have h23_ne : t₂ ≠ t₃ := G.ne_of_adj h23
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, h01, h12, h23, hv0.symm, hv2, h13⟩
  · fin_cases i <;> fin_cases j <;> simp only [mkTuple4] at hij ⊢
    all_goals first | exact absurd hij h01_ne | exact absurd hij h20.symm |
      exact absurd hij h30.symm | exact absurd hij h01_ne.symm | exact absurd hij h12_ne |
      exact absurd hij h13_ne | exact absurd hij h20 | exact absurd hij h12_ne.symm |
      exact absurd hij h23_ne | exact absurd hij h30 | exact absurd hij h13_ne.symm |
      exact absurd hij h23_ne.symm
  · fin_cases i <;> simp only [mkTuple4]
    exacts [h0v, h1v, h2v, h3v]

private lemma card_erase_ge_sub_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    (#s : ℝ) - 1 ≤ (#(s.erase a) : ℝ) := by
  by_cases ha : a ∈ s
  · have h := card_erase_add_one ha
    have hR : (#(s.erase a) : ℝ) + 1 = (#s : ℝ) := by exact_mod_cast h
    linarith
  · rw [erase_eq_of_notMem ha]; linarith

/-- Every vertex `v` in a Dirac graph with minimum degree `(1 / 2 + ε) * |V|` (`2 ≤ ε * |V|`)
admits at least `(ε ^ 2 / 4) * |V| ^ 4` absorbing `4`-tuples. -/
theorem card_absorberTuples_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hdeg : ∀ u : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ))
    (hn : 2 ≤ ε * (Fintype.card V : ℝ)) (v : V)
    (Good : Finset (Fin 4 → V)) (hGood : ∀ t, t ∈ Good ↔ IsAbsorberTuple G v t) :
    (ε ^ 2 / 4) * (Fintype.card V : ℝ) ^ 4 ≤ (Good.card : ℝ) := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let S₀ : Finset V := G.neighborFinset v
  let S₁ (t₀ : V) : Finset V := (G.neighborFinset t₀).erase v
  let S₂ (t₀ t₁ : V) : Finset V := (G.neighborFinset v ∩ G.neighborFinset t₁).erase t₀
  let S₃ (t₀ t₁ t₂ : V) : Finset V :=
    ((G.neighborFinset t₁ ∩ G.neighborFinset t₂).erase v).erase t₀
  let sig₄ := S₀.sigma fun t₀ ↦ (S₁ t₀).sigma fun t₁ ↦ (S₂ t₀ t₁).sigma fun t₂ ↦ S₃ t₀ t₁ t₂
  have hSub : sig₄.image (fun p ↦ mkTuple4 p.1 p.2.1 p.2.2.1 p.2.2.2) ⊆ Good := by
    intro t ht
    obtain ⟨⟨t₀, t₁, t₂, t₃⟩, hp, rfl⟩ := mem_image.mp ht
    simp only [sig₄, S₀, S₁, S₂, S₃, mem_sigma, mem_erase, mem_inter, mem_neighborFinset] at hp
    exact (hGood _).mpr (isAbsorberTuple_mkTuple4 G hp.1 hp.2.1.2 hp.2.1.1
      hp.2.2.1.2.1 hp.2.2.1.2.2 hp.2.2.1.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 hp.2.2.2.2.1 hp.2.2.2.1)
  have hInj : Set.InjOn (fun p : (t₀ : V) × (_ : V) × (_ : V) × V ↦
      mkTuple4 p.1 p.2.1 p.2.2.1 p.2.2.2) sig₄ := by
    rintro ⟨a₀, a₁, a₂, a₃⟩ _ ⟨b₀, b₁, b₂, b₃⟩ _ hEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := mkTuple4_inj hEq; rfl
  have hCard_le : (#sig₄ : ℝ) ≤ (#Good : ℝ) := by
    exact_mod_cast (card_image_of_injOn hInj).symm.trans_le (card_le_card hSub)
  have hS₃ (t₀ t₁ t₂ : V) : ε * n ≤ (#(S₃ t₀ t₁ t₂) : ℝ) := by
    have hc := two_mul_card_le_card_neighborFinset_inter G hdeg t₁ t₂
    have he1 := card_erase_ge_sub_one (G.neighborFinset t₁ ∩ G.neighborFinset t₂) v
    have he2 := card_erase_ge_sub_one ((G.neighborFinset t₁ ∩ G.neighborFinset t₂).erase v) t₀
    dsimp only [S₃, n] at *; linarith
  have hS₂ (t₀ t₁ : V) : (ε * n) * (ε * n) ≤
      ((∑ x ∈ S₂ t₀ t₁, #(S₃ t₀ t₁ x) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have hc := two_mul_card_le_card_neighborFinset_inter G hdeg v t₁
    have he := card_erase_ge_sub_one (G.neighborFinset v ∩ G.neighborFinset t₁) t₀
    have hge : ε * n ≤ (#(S₂ t₀ t₁) : ℝ) := by dsimp only [S₂, n] at *; linarith
    refine (mul_le_mul_of_nonneg_right hge (by positivity)).trans ?_
    exact (by rw [sum_const, nsmul_eq_mul] : _ = ∑ _x ∈ S₂ t₀ t₁, _).trans_le
      (sum_le_sum fun x _ ↦ hS₃ t₀ t₁ x)
  have hS₁ (t₀ : V) : (1 / 2 * n) * ((ε * n) * (ε * n)) ≤
      ((∑ t₁ ∈ S₁ t₀, ∑ t₂ ∈ S₂ t₀ t₁, #(S₃ t₀ t₁ t₂) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have he := card_erase_ge_sub_one (G.neighborFinset t₀) v
    have hd₀ := hdeg t₀
    rw [← card_neighborFinset_eq_degree] at hd₀
    have hge : 1 / 2 * n ≤ (#(S₁ t₀) : ℝ) := by dsimp only [S₁, n] at *; linarith
    refine (mul_le_mul_of_nonneg_right hge (by positivity)).trans ?_
    exact (by rw [sum_const, nsmul_eq_mul] : _ = ∑ _x ∈ S₁ t₀, _).trans_le
      (sum_le_sum fun t₁ _ ↦ hS₂ t₀ t₁)
  have hS₀ : (ε ^ 2 / 4) * n ^ 4 ≤ (#sig₄ : ℝ) := by
    simp only [sig₄, card_sigma, Nat.cast_sum]
    have hd_v := hdeg v
    rw [← card_neighborFinset_eq_degree] at hd_v
    have hge : 1 / 2 * n ≤ (#S₀ : ℝ) := by dsimp only [S₀, n] at *; nlinarith
    have hAlg : (ε ^ 2 / 4) * n ^ 4 = (1 / 2 * n) * ((1 / 2 * n) * ((ε * n) * (ε * n))) := by ring
    rw [hAlg]
    refine (mul_le_mul_of_nonneg_right hge (by positivity)).trans ?_
    exact (by rw [sum_const, nsmul_eq_mul] : _ = ∑ _x ∈ S₀, _).trans_le
      (sum_le_sum fun t₀ _ ↦ by simpa only [Nat.cast_sum] using hS₁ t₀)
  exact hS₀.trans hCard_le

/-! ### 3. Unabsorbed and Absorbed Walks, and Connectors -/

/-- The `3`-edge unabsorbed walk `t 0 — t 1 — t 2 — t 3` on a `4`-tuple `t`. -/
def unabsorbedWalk {V : Type*} {G : SimpleGraph V} {t : Fin 4 → V}
    (h01 : G.Adj (t 0) (t 1)) (h12 : G.Adj (t 1) (t 2)) (h23 : G.Adj (t 2) (t 3)) :
    G.Walk (t 0) (t 3) :=
  Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))

lemma unabsorbedWalk_def {V : Type*} {G : SimpleGraph V} {t : Fin 4 → V}
    (h01 : G.Adj (t 0) (t 1)) (h12 : G.Adj (t 1) (t 2)) (h23 : G.Adj (t 2) (t 3)) :
    unabsorbedWalk h01 h12 h23 = Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)) := (rfl)

/-- When `t` is injective, `unabsorbedWalk` is a simple path whose support is `Set.range t`. -/
theorem unabsorbedWalk_spec {V : Type*} {G : SimpleGraph V} {t : Fin 4 → V}
    (hinj : Function.Injective t)
    (h01 : G.Adj (t 0) (t 1)) (h12 : G.Adj (t 1) (t 2)) (h23 : G.Adj (t 2) (t 3)) :
    (unabsorbedWalk h01 h12 h23).IsPath ∧
      {x : V | x ∈ (unabsorbedWalk h01 h12 h23).support} = Set.range t := by
  have hne : ∀ (i j : Fin 4), i ≠ j → t i ≠ t j := fun _ _ h ↦ hinj.ne h
  refine ⟨(Walk.isPath_def _).mpr ?_, ?_⟩
  · have hsup : (unabsorbedWalk h01 h12 h23).support = [t 0, t 1, t 2, t 3] := rfl
    rw [hsup, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩
    · simp only [List.mem_singleton]
      exact hne 2 3 (by decide)
  · ext x
    have hsup : (unabsorbedWalk h01 h12 h23).support = [t 0, t 1, t 2, t 3] := rfl
    simp only [Set.mem_ofPred_eq, hsup, List.mem_cons, List.not_mem_nil, or_false, Set.mem_range]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · subst hi; fin_cases i <;> simp

/-- The `4`-edge absorbed walk `t 0 — v — t 2 — t 1 — t 3` inserting `v` into an absorbing
`4`-tuple `t`. -/
def absorbedWalk {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) : G.Walk (t 0) (t 3) :=
  Walk.cons h.adj_zero_vertex (Walk.cons h.adj_vertex_two
    (Walk.cons h.adj_one_two.symm (Walk.cons h.adj_one_three Walk.nil)))

lemma absorbedWalk_def {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) :
    absorbedWalk h = Walk.cons h.adj_zero_vertex (Walk.cons h.adj_vertex_two
      (Walk.cons h.adj_one_two.symm (Walk.cons h.adj_one_three Walk.nil))) := (rfl)

/-- For any absorbing tuple `t` for `v`, `absorbedWalk h` is a simple path whose support is
`Set.range t ∪ {v}`. -/
theorem absorbedWalk_spec {V : Type*} {G : SimpleGraph V} {v : V} {t : Fin 4 → V}
    (h : IsAbsorberTuple G v t) :
    (absorbedWalk h).IsPath ∧
      {x : V | x ∈ (absorbedWalk h).support} = Set.range t ∪ {v} := by
  have hne : ∀ (i j : Fin 4), i ≠ j → t i ≠ t j := fun _ _ hij ↦ h.injective.ne hij
  have hnv := h.ne_vertex
  refine ⟨(Walk.isPath_def _).mpr ?_, ?_⟩
  · have hsup : (absorbedWalk h).support = [t 0, v, t 2, t 1, t 3] := rfl
    rw [hsup, List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hnv 0, hne 0 2 (by decide), hne 0 1 (by decide), hne 0 3 (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(hnv 2).symm, (hnv 1).symm, (hnv 3).symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hne 2 1 (by decide), hne 2 3 (by decide)⟩
    · simp only [List.mem_singleton]
      exact hne 1 3 (by decide)
  · ext x
    have hsup : (absorbedWalk h).support = [t 0, v, t 2, t 1, t 3] := rfl
    simp only [Set.mem_ofPred_eq, hsup, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [.inl ⟨0, rfl⟩, .inr rfl, .inl ⟨2, rfl⟩, .inl ⟨1, rfl⟩, .inl ⟨3, rfl⟩]
    · rintro (⟨i, rfl⟩ | rfl)
      · fin_cases i <;> simp
      · simp

private lemma card_biUnion_fin4_le {ι V : Type*} [DecidableEq V] (s : Finset ι)
    (f : ι → Fin 4 → V) : #(s.biUnion fun i ↦ univ.image (f i)) ≤ 4 * #s := by
  have h1 : #(s.biUnion fun i ↦ univ.image (f i)) ≤ ∑ i ∈ s, 4 :=
    card_biUnion_le.trans (sum_le_sum fun i _ ↦
      (card_image_le (f := f i) (s := univ)).trans_eq (by simp))
  simpa [Nat.mul_comm] using h1

/-- Greedily selects `r - 1` pairwise distinct connector vertices disjoint from `r` given
`4`-tuples `A_tup` in a Dirac graph with `5 * r ≤ 2 * ε * |V|`. -/
theorem exists_distinct_connectors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hdeg : ∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    {r : ℕ} (A_tup : Fin r → Fin 4 → V)
    (h5r : 5 * (r : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ)) :
    ∃ z : Fin (r - 1) → V,
      Function.Injective z ∧
      (∀ (t : Fin (r - 1)) (j : Fin r) (i : Fin 4), z t ≠ A_tup j i) ∧
      ∀ t : Fin (r - 1),
        G.Adj (A_tup ⟨t.val, by omega⟩ 3) (z t) ∧
        G.Adj (z t) (A_tup ⟨t.val + 1, by omega⟩ 0) := by
  classical
  let B : Finset V := univ.biUnion fun j : Fin r ↦ univ.image (A_tup j)
  have hB_card : #B ≤ 4 * r := by simpa [B] using card_biUnion_fin4_le univ A_tup
  suffices hrec : ∀ q : ℕ, (hq : q ≤ r - 1) →
      ∃ z : Fin q → V, Function.Injective z ∧ (∀ t : Fin q, z t ∉ B) ∧
        ∀ t : Fin q, G.Adj (A_tup ⟨t.val, by omega⟩ 3) (z t) ∧
          G.Adj (z t) (A_tup ⟨t.val + 1, by omega⟩ 0) by
    obtain ⟨z, hinj, hzB, hadj⟩ := hrec (r - 1) le_rfl
    refine ⟨z, hinj, fun t j i hEq ↦ hzB t ?_, hadj⟩
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_image.mpr ⟨i, mem_univ _, hEq.symm⟩⟩
  intro q hq
  induction q with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ q ih =>
    obtain ⟨z, hinj, hzB, hadj⟩ := ih (Nat.le_of_succ_le hq)
    let F : Finset V := B ∪ univ.image z
    have hF_card : #F < 5 * r := by
      have h1 : #F ≤ #B + #(univ.image z) := card_union_le _ _
      have h2 : #(univ.image z) ≤ q :=
        (card_image_le (f := z) (s := univ)).trans_eq (by simp)
      omega
    let CN := G.neighborFinset (A_tup ⟨q, by omega⟩ 3) ∩
      G.neighborFinset (A_tup ⟨q + 1, by omega⟩ 0)
    have hCN : (#F : ℝ) < (#CN : ℝ) := by
      have h1 : (#F : ℝ) < 5 * (r : ℝ) := by exact_mod_cast hF_card
      exact h1.trans_le (h5r.trans (two_mul_card_le_card_neighborFinset_inter G hdeg _ _))
    obtain ⟨w, hwCN, hwF⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hCN)
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hwCN
    rw [mem_union, not_or] at hwF
    refine ⟨Fin.snoc z w, ?_, Fin.lastCases (by simpa using hwF.1) fun i ↦ by simpa using hzB i,
      Fin.lastCases (by simpa using ⟨hwCN.1, hwCN.2.symm⟩) fun i ↦ by simpa using hadj i⟩
    intro a b hab
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hinj hab)
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd (mem_image.mpr ⟨i, mem_univ _, hab⟩) hwF.2
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd (mem_image.mpr ⟨j, mem_univ _, hab.symm⟩) hwF.2
    · rfl

end Papers.arxiv_2602_23801
