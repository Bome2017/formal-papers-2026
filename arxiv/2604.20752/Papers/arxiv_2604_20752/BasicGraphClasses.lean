module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2604_20752.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Majority C-Coloring of Basic Graph Classes

This module formalizes exact evaluations of the majority $C$-chromatic number
$\overline{\chi}_{\geqslant}(G)$ on standard graph classes (`obs:simple_graph_classes` (i)–(v))
from Csilla Bujtás, Magda Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska,
*"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- `majorityCChromaticNum_top`, `majorityCChromaticNum_completeGraph_fin`:
  $\overline{\chi}_{\geqslant}(K_n) = 1$ for $n \ge 1$.
- `majorityCChromaticNum_cycleGraph`, `majorityCChromaticNum_pathGraph`,
  `majorityCChromaticNum_pathGraph_of_le_two`:
  $\overline{\chi}_{\geqslant}(C_n) = \lfloor n / 2 \rfloor$ ($n \ge 3$) and
  $\overline{\chi}_{\geqslant}(P_n) = \lfloor n / 2 \rfloor$ ($n \ge 3$),
  with $1$ for $1 \le n \le 2$.
- `majorityCChromaticNum_starGraph_gen`, `majorityCChromaticNum_starGraph`,
  `subdividedStar`, `majorityCChromaticNum_subdividedStar`:
  $\overline{\chi}_{\geqslant}(S_n) = 1$ and
  $\overline{\chi}_{\geqslant}(S(S_n)) = \lfloor n / 2 \rfloor + 1$.
- `majorityCChromaticNum_wheelGraph`:
  $\overline{\chi}_{\geqslant}(W_n) = 1$ for $n \ge 3$.
- `majorityCChromaticNum_completeBipartiteGraph`:
  $\overline{\chi}_{\geqslant}(K_{m,n}) = 2$ if $m, n$ are both even, and $1$ otherwise.

## Source correspondence

Corresponds to Section 2, Observation `obs:simple_graph_classes` (i)–(v) (lines 347–363) of
`arXiv:2604.20752`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Observation `obs:simple_graph_classes` (i)–(v) -/

/-- For every nonempty finite vertex type `V`, the complete graph has majority $C$-chromatic
number `1`. -/
theorem majorityCChromaticNum_top {V : Type*} [Fintype V] [Nonempty V] :
    majorityCChromaticNum (⊤ : SimpleGraph V) = 1 := by
  classical
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    by_contra hk
    have hk2 : 2 ≤ k := by omega
    obtain ⟨v₀, hv₀, h0⟩ := hφ.card_colorClass_ge ⟨0, by omega⟩
    obtain ⟨v₁, hv₁, h1⟩ := hφ.card_colorClass_ge ⟨1, by omega⟩
    let c₀ : Fin k := ⟨0, by omega⟩
    let c₁ : Fin k := ⟨1, by omega⟩
    have hdisj : Disjoint (Finset.univ.filter fun u : V ↦ φ u = c₀)
        (Finset.univ.filter fun u : V ↦ φ u = c₁) := by
      rw [Finset.disjoint_left]
      intro u hu0 hu1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0 hu1
      have heq : c₀ = c₁ := hu0.symm.trans hu1
      simp [c₀, c₁, Fin.ext_iff] at heq
    have hsum : #(Finset.univ.filter fun u : V ↦ φ u = c₀) +
        #(Finset.univ.filter fun u : V ↦ φ u = c₁) ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hdeg0 : (⊤ : SimpleGraph V).degree v₀ = Fintype.card V - 1 :=
      SimpleGraph.complete_graph_degree v₀
    have hdeg1 : (⊤ : SimpleGraph V).degree v₁ = Fintype.card V - 1 :=
      SimpleGraph.complete_graph_degree v₁
    rw [hdeg0] at h0
    rw [hdeg1] at h1
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    change (Fintype.card V - 1 + 1) / 2 + 1 ≤ #(Finset.univ.filter fun u : V ↦ φ u = c₀) at h0
    change (Fintype.card V - 1 + 1) / 2 + 1 ≤ #(Finset.univ.filter fun u : V ↦ φ u = c₁) at h1
    omega
  · exact one_le_majorityCChromaticNum (⊤ : SimpleGraph V)

/-- Specialization of `majorityCChromaticNum_top` to `Fin n` for `1 ≤ n`. -/
theorem majorityCChromaticNum_completeGraph_fin {n : ℕ} (hn : 1 ≤ n) :
    majorityCChromaticNum (⊤ : SimpleGraph (Fin n)) = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact majorityCChromaticNum_top

/-- For `n ≥ 3`, the cycle graph $C_n$ satisfies `majorityCChromaticNum (cycleGraph n) = n / 2`. -/
theorem majorityCChromaticNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    majorityCChromaticNum (cycleGraph n) = n / 2 := by
  have _ : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hpair : ∀ c : Fin k, 2 ≤ #{u : Fin n | φ u = c} := fun c ↦ by
      obtain ⟨v, _, hv⟩ := hφ.card_colorClass_ge c
      have hdeg : (cycleGraph n).degree v = 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        exact cycleGraph_degree_three_le
      rw [hdeg] at hv
      omega
    have hsum : ∑ c : Fin k, #{u : Fin n | φ u = c} = n := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      simp
    have hle : 2 * k ≤ n := by
      calc 2 * k
          = ∑ _c : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ c : Fin k, #{u : Fin n | φ u = c} := Finset.sum_le_sum fun c _ ↦ hpair c
        _ = n := hsum
    omega
  · have hpos : 0 < n / 2 := by omega
    let φ : Fin n → Fin (n / 2) := fun i ↦
      ⟨min (i.val / 2) (n / 2 - 1), by omega⟩
    have hsurj : Function.Surjective φ := fun c ↦ by
      refine ⟨⟨2 * c.val, by omega⟩, ?_⟩
      ext
      dsimp [φ]
      simp only [Nat.mul_div_right _ (by decide : 0 < 2)]
      exact min_eq_left (by omega)
    have hmaj : IsMajorityCColoring (cycleGraph n) φ := by
      rw [isMajorityCColoring_iff_card]
      intro v
      have hdeg : (cycleGraph n).degree v = 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        exact cycleGraph_degree_three_le
      rw [hdeg]
      suffices ∃ u : Fin n, (cycleGraph n).Adj v u ∧ φ u = φ v by
        obtain ⟨u, hu_adj, hu_col⟩ := this
        have hmem : u ∈ {w ∈ (cycleGraph n).neighborFinset v | φ w = φ v} :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hu_adj, hu_col⟩
        have hpos_card : 1 ≤ #{w ∈ (cycleGraph n).neighborFinset v | φ w = φ v} :=
          Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      by_cases hv_last : 2 * (n / 2) ≤ v.val
      · have hv_nz : v ≠ 0 := fun h0 ↦ by
          have hv0 : v.val = 0 := congrArg Fin.val h0
          omega
        have h1 : (cycleGraph n).Adj (v - 1) v := by
          simpa [sub_add_cancel] using TauCeti.cycleGraph_adj_add_one hn (v - 1)
        refine ⟨v - 1, h1.symm, ?_⟩
        have hvm : (v - 1).val = v.val - 1 := Fin.val_sub_one_of_ne_zero hv_nz
        apply Fin.ext
        dsimp [φ]
        rw [hvm]
        omega
      · by_cases heven : v.val % 2 = 0
        · refine ⟨v + 1, TauCeti.cycleGraph_adj_add_one hn v, ?_⟩
          have hv1 : v.val + 1 < n := by omega
          have hadd : (v + 1).val = v.val + 1 := by
            rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
              Nat.mod_eq_of_lt hv1]
          apply Fin.ext
          dsimp [φ]
          rw [hadd]
          omega
        · have hv_nz : v ≠ 0 := fun h0 ↦ by
            have hv0 : v.val = 0 := congrArg Fin.val h0
            omega
          have h1 : (cycleGraph n).Adj (v - 1) v := by
            simpa [sub_add_cancel] using TauCeti.cycleGraph_adj_add_one hn (v - 1)
          refine ⟨v - 1, h1.symm, ?_⟩
          have hsub : (v - 1).val = v.val - 1 := Fin.val_sub_one_of_ne_zero hv_nz
          apply Fin.ext
          dsimp [φ]
          rw [hsub]
          omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

/-- For `n ≥ 3`, the path graph $P_n$ satisfies `majorityCChromaticNum (pathGraph n) = n / 2`. -/
theorem majorityCChromaticNum_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    majorityCChromaticNum (pathGraph n) = n / 2 := by
  have _ : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hpair : ∀ c : Fin k, 2 ≤ #{u : Fin n | φ u = c} := fun c ↦ by
      obtain ⟨v, _, hv⟩ := hφ.card_colorClass_ge c
      have hdeg_pos : 0 < (pathGraph n).degree v := by
        rw [SimpleGraph.degree_pos_iff_exists_adj]
        by_cases hv0 : v.val = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          rw [SimpleGraph.pathGraph_adj]
          exact Or.inl (by simp [hv0])
        · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          rw [SimpleGraph.pathGraph_adj]
          exact Or.inr (by simp; omega)
      omega
    have hsum : ∑ c : Fin k, #{u : Fin n | φ u = c} = n := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      simp
    have hle : 2 * k ≤ n := by
      calc 2 * k
          = ∑ _c : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ c : Fin k, #{u : Fin n | φ u = c} := Finset.sum_le_sum fun c _ ↦ hpair c
        _ = n := hsum
    omega
  · let φ : Fin n → Fin (n / 2) := fun i ↦
      ⟨min (i.val / 2) (n / 2 - 1), by omega⟩
    have hsurj : Function.Surjective φ := fun c ↦ by
      refine ⟨⟨2 * c.val, by omega⟩, ?_⟩
      ext
      dsimp [φ]
      simp only [Nat.mul_div_right _ (by decide : 0 < 2)]
      exact min_eq_left (by omega)
    have hmaj : IsMajorityCColoring (pathGraph n) φ := by
      rw [isMajorityCColoring_iff_card]
      intro v
      have hdeg_le : (pathGraph n).degree v ≤ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        let P : Finset (Fin n) :=
          (if hv0 : 0 < v.val then {⟨v.val - 1, by omega⟩} else ∅) ∪
            (if hvn : v.val + 1 < n then {⟨v.val + 1, hvn⟩} else ∅)
        have hsub : (pathGraph n).neighborFinset v ⊆ P := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hu
          rcases hu with h1 | h1
          · have hvn : v.val + 1 < n := by omega
            refine Finset.mem_union_right _ ?_
            simp only [dite_eq_left hvn, Finset.mem_singleton]
            exact Fin.ext h1.symm
          · have hv0 : 0 < v.val := by omega
            refine Finset.mem_union_left _ ?_
            simp only [dite_eq_left hv0, Finset.mem_singleton]
            exact Fin.ext (by simp; omega)
        have hP : #P ≤ 2 := by
          refine (Finset.card_union_le _ _).trans ?_
          split_ifs <;> simp
        exact (Finset.card_le_card hsub).trans hP
      suffices ∃ u : Fin n, (pathGraph n).Adj v u ∧ φ u = φ v by
        obtain ⟨u, hu_adj, hu_col⟩ := this
        have hmem : u ∈ {w ∈ (pathGraph n).neighborFinset v | φ w = φ v} :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hu_adj, hu_col⟩
        have hpos_card : 1 ≤ #{w ∈ (pathGraph n).neighborFinset v | φ w = φ v} :=
          Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      by_cases hv_last : 2 * (n / 2) ≤ v.val
      · have hv_pos : 0 < v.val := by omega
        let u : Fin n := ⟨v.val - 1, by omega⟩
        refine ⟨u, (SimpleGraph.pathGraph_adj).mpr (Or.inr (by dsimp [u]; omega)), ?_⟩
        apply Fin.ext
        dsimp [φ, u]
        omega
      · by_cases heven : v.val % 2 = 0
        · have hv_lt : v.val + 1 < n := by omega
          let u : Fin n := ⟨v.val + 1, hv_lt⟩
          refine ⟨u, (SimpleGraph.pathGraph_adj).mpr (Or.inl rfl), ?_⟩
          apply Fin.ext
          dsimp [φ, u]
          omega
        · have hv_pos : 0 < v.val := by omega
          let u : Fin n := ⟨v.val - 1, by omega⟩
          refine ⟨u, (SimpleGraph.pathGraph_adj).mpr (Or.inr (by dsimp [u]; omega)), ?_⟩
          apply Fin.ext
          dsimp [φ, u]
          omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

/-- For `1 ≤ n ≤ 2`, the path graph $P_n$ has majority $C$-chromatic number `1`. -/
theorem majorityCChromaticNum_pathGraph_of_le_two {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    majorityCChromaticNum (pathGraph n) = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  apply le_antisymm
  · rcases eq_or_lt_of_le hn2 with rfl | hlt
    · rw [SimpleGraph.pathGraph_two_eq_top]
      exact majorityCChromaticNum_top.le
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      simpa using majorityCChromaticNum_le_card (pathGraph 1)
  · exact one_le_majorityCChromaticNum (pathGraph n)

/-- For every finite vertex type `V` and center `r : V`, the star graph centered at `r`
has majority $C$-chromatic number `1`. -/
theorem majorityCChromaticNum_starGraph_gen {V : Type*} [Fintype V] (r : V) :
    majorityCChromaticNum (starGraph r) = 1 := by
  classical
  have : Nonempty V := ⟨r⟩
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hconst : ∀ v : V, φ v = φ r := fun v ↦ by
      by_cases hvr : v = r
      · rw [hvr]
      · have hadj : (starGraph r).Adj v r := SimpleGraph.starGraph_center_adj' (Ne.symm hvr)
        have hdeg : (starGraph r).degree v = 1 := SimpleGraph.degree_starGraph_of_ne_center hvr
        exact obs_basic_leaf hφ.2 hdeg hadj
    by_contra hk
    have hk2 : 2 ≤ k := by omega
    let c₀ : Fin k := ⟨0, by omega⟩
    let c₁ : Fin k := ⟨1, by omega⟩
    obtain ⟨v₀, hv₀⟩ := hφ.1 c₀
    obtain ⟨v₁, hv₁⟩ := hφ.1 c₁
    have h01 : c₀ = c₁ := by rw [← hv₀, hconst v₀, ← hconst v₁, hv₁]
    simp [c₀, c₁, Fin.ext_iff] at h01
  · exact one_le_majorityCChromaticNum (starGraph r)

/-- For every `n : ℕ`, the star graph on `Option (Fin n)` centered at `none` (which has `n + 1`
vertices and `n` leaves) has majority $C$-chromatic number `1`. -/
theorem majorityCChromaticNum_starGraph (n : ℕ) :
    majorityCChromaticNum (starGraph (none : Option (Fin n))) = 1 :=
  majorityCChromaticNum_starGraph_gen none

/-- The subdivided star graph $S(S_n)$ on `Option (Fin n × Bool)` with root `none`, where each arm
`i : Fin n` consists of a subdivision vertex `some (i, false)` adjacent to `none` and to the leaf
`some (i, true)`. -/
def subdividedStar (n : ℕ) : SimpleGraph (Option (Fin n × Bool)) where
  Adj u v :=
    match u, v with
    | none, some (_, false) => True
    | some (_, false), none => True
    | some (i, false), some (j, true) => i = j
    | some (i, true), some (j, false) => i = j
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨i, _ | _⟩ <;> rcases v with _ | ⟨j, _ | _⟩ <;>
      simp_all⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | ⟨i, _ | _⟩ <;> simp_all⟩

/-- Definitional expansion of `subdividedStar`. -/
theorem subdividedStar_def (n : ℕ) :
    subdividedStar n =
      { Adj := fun u v ↦
          match u, v with
          | none, some (_, false) => True
          | some (_, false), none => True
          | some (i, false), some (j, true) => i = j
          | some (i, true), some (j, false) => i = j
          | _, _ => False
        symm := ⟨fun u v h ↦ by
          rcases u with _ | ⟨i, _ | _⟩ <;> rcases v with _ | ⟨j, _ | _⟩ <;>
            simp_all⟩
        loopless := ⟨fun u h ↦ by
          rcases u with _ | ⟨i, _ | _⟩ <;> simp_all⟩ } :=
  rfl

/-- Adjacency characterization of `subdividedStar`. -/
@[simp, grind =]
theorem subdividedStar_adj {n : ℕ} {u v : Option (Fin n × Bool)} :
    (subdividedStar n).Adj u v ↔
      match u, v with
      | none, some (_, false) => True
      | some (_, false), none => True
      | some (i, false), some (j, true) => i = j
      | some (i, true), some (j, false) => i = j
      | _, _ => False :=
  Iff.rfl

/-- Decidable adjacency for `subdividedStar`. -/
instance instDecidableRelSubdividedStarAdj (n : ℕ) : DecidableRel (subdividedStar n).Adj
  | none, none => isFalse id
  | none, some (_, false) => isTrue trivial
  | none, some (_, true) => isFalse id
  | some (_, false), none => isTrue trivial
  | some (_, true), none => isFalse id
  | some (i, false), some (j, true) => inferInstanceAs (Decidable (i = j))
  | some (i, true), some (j, false) => inferInstanceAs (Decidable (i = j))
  | some (_, false), some (_, false) => isFalse id
  | some (_, true), some (_, true) => isFalse id

private lemma neighborFinset_subdividedStar_none (n : ℕ) :
    (subdividedStar n).neighborFinset none =
      Finset.univ.image (fun i : Fin n ↦ some (i, false)) := by
  ext u
  rcases u with _ | ⟨i, _ | _⟩ <;> simp

private lemma degree_subdividedStar_none (n : ℕ) :
    (subdividedStar n).degree none = n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_subdividedStar_none,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).1),
    Finset.card_univ, Fintype.card_fin]

private lemma degree_subdividedStar_leaf {n : ℕ} (i : Fin n) :
    (subdividedStar n).degree (some (i, true)) = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨some (i, false), by simp, fun w hw ↦ ?_⟩
  rcases w with _ | ⟨j, _ | _⟩
  · simp at hw
  · simp only [subdividedStar_adj] at hw
    rw [hw]
  · simp at hw

private lemma neighborFinset_subdividedStar_mid {n : ℕ} (i : Fin n) :
    (subdividedStar n).neighborFinset (some (i, false)) = {none, some (i, true)} := by
  ext w
  rcases w with _ | ⟨j, _ | _⟩ <;> simp [Option.some.injEq, Prod.ext_iff, eq_comm]

/-- For every `n : ℕ`, the subdivided star `subdividedStar n` satisfies
`majorityCChromaticNum (subdividedStar n) = n / 2 + 1`. -/
theorem majorityCChromaticNum_subdividedStar (n : ℕ) :
    majorityCChromaticNum (subdividedStar n) = n / 2 + 1 := by
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hleaf : ∀ i : Fin n, φ (some (i, true)) = φ (some (i, false)) := fun i ↦
      obs_basic_leaf hφ.2 (degree_subdividedStar_leaf i) (by simp)
    have hcenter := isMajorityCColoring_iff_compl_le.mp hφ.2 none
    rw [neighborFinset_subdividedStar_none] at hcenter
    let diffArms : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ φ (some (i, false)) ≠ φ none
    let sameArms : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n ↦ φ (some (i, false)) = φ none
    have hdiff_card : #diffArms =
        #{u ∈ (Finset.univ.image (fun i : Fin n ↦ some (i, false))) | φ u ≠ φ none} := by
      refine Finset.card_bij (fun i _ ↦ some (i, false)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
          (Finset.mem_filter.mp hi).2⟩
      · intro i j _ _ hij
        exact (Prod.ext_iff.mp (Option.some.inj hij)).1
      · intro u hu
        obtain ⟨hu_img, hu_col⟩ := Finset.mem_filter.mp hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu_img
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu_col⟩, rfl⟩
    have hsame_card : #sameArms =
        #{u ∈ (Finset.univ.image (fun i : Fin n ↦ some (i, false))) | φ u = φ none} := by
      refine Finset.card_bij (fun i _ ↦ some (i, false)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
          (Finset.mem_filter.mp hi).2⟩
      · intro i j _ _ hij
        exact (Prod.ext_iff.mp (Option.some.inj hij)).1
      · intro u hu
        obtain ⟨hu_img, hu_col⟩ := Finset.mem_filter.mp hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu_img
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu_col⟩, rfl⟩
    have hsum : #sameArms + #diffArms = n := by
      simpa [sameArms, diffArms, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i : Fin n ↦ φ (some (i, false)) = φ none)
    have hdiff_le : #diffArms ≤ n / 2 := by
      rw [← hdiff_card, ← hsame_card] at hcenter
      omega
    have himg : (Finset.univ : Finset (Fin k)) ⊆
        insert (φ none) (diffArms.image (fun i ↦ φ (some (i, false)))) := by
      intro c _
      obtain ⟨v, rfl⟩ := hφ.1 c
      rcases v with _ | ⟨i, _ | _⟩
      · exact Finset.mem_insert_self _ _
      · by_cases hEq : φ (some (i, false)) = φ none
        · rw [hEq]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩, rfl⟩)
      · rw [hleaf i]
        by_cases hEq : φ (some (i, false)) = φ none
        · rw [hEq]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩, rfl⟩)
    calc k
        = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
      _ ≤ #(insert (φ none) (diffArms.image (fun i ↦ φ (some (i, false))))) :=
          Finset.card_le_card himg
      _ ≤ #(diffArms.image (fun i ↦ φ (some (i, false)))) + 1 := Finset.card_insert_le _ _
      _ ≤ #diffArms + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ n / 2 + 1 := Nat.add_le_add_right hdiff_le 1
  · let φ : Option (Fin n × Bool) → Fin (n / 2 + 1) := fun v ↦
      match v with
      | none => 0
      | some (i, _) =>
        if h : i.val < n / 2 then ⟨i.val + 1, by omega⟩ else 0
    have hsurj : Function.Surjective φ := fun c ↦ by
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨none, rfl⟩
      · have hpos : 0 < c.val := Nat.pos_of_ne_zero (fun h ↦ hc0 (Fin.ext h))
        refine ⟨some (⟨c.val - 1, by omega⟩, false), ?_⟩
        dsimp [φ]
        have hlt : c.val - 1 < n / 2 := by omega
        rw [dite_eq_left hlt]
        apply Fin.ext
        change (c.val - 1) + 1 = c.val
        omega
    have hmaj : IsMajorityCColoring (subdividedStar n) φ := by
      rw [isMajorityCColoring_iff_card]
      rintro (_ | ⟨i, _ | _⟩)
      · rw [degree_subdividedStar_none, neighborFinset_subdividedStar_none]
        have hsame_sub :
            (Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val)).image
                (fun i : Fin n ↦ some (i, false)) ⊆
              {u ∈ Finset.univ.image (fun i : Fin n ↦ some (i, false)) | φ u = φ none} := by
          intro u hu
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          have hi_ge : n / 2 ≤ i.val := (Finset.mem_filter.mp hi).2
          have hnot : ¬ i.val < n / 2 := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), by
            simp [φ, hnot]⟩
        have hcard_ge : n - n / 2 ≤
            #{u ∈ Finset.univ.image (fun i : Fin n ↦ some (i, false)) | φ u = φ none} := by
          calc n - n / 2
              = #(Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val)) := by
                have hcompl :
                    Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2) ∪
                      Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val) = Finset.univ := by
                  ext i
                  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                    iff_true]
                  exact lt_or_ge i.val (n / 2)
                have hdisj : Disjoint
                    (Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2))
                    (Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val)) := by
                  rw [Finset.disjoint_left]
                  intro i h1 h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  omega
                have hlt_card :
                    #(Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)) = n / 2 := by
                  have hbij : #(Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)) =
                      #(Finset.univ : Finset (Fin (n / 2))) := by
                    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
                    · intro i₁ i₂ _ _ h
                      exact Fin.ext (Fin.mk.inj h)
                    · intro j _
                      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
                        Fin.ext rfl⟩
                  rw [hbij, Finset.card_fin]
                have hsum := Finset.card_union_of_disjoint hdisj
                rw [hcompl, Finset.card_fin, hlt_card] at hsum
                omega
            _ = #((Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val)).image
                  (fun i : Fin n ↦ some (i, false))) := by
                rw [Finset.card_image_of_injective _
                  (fun _ _ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).1)]
            _ ≤ #{u ∈ Finset.univ.image (fun i : Fin n ↦ some (i, false)) | φ u = φ none} :=
                Finset.card_le_card hsame_sub
        omega
      · rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_subdividedStar_mid i]
        have hne : (none : Option (Fin n × Bool)) ≠ some (i, true) := by simp
        rw [Finset.card_pair hne]
        have hmem : some (i, true) ∈
            {u ∈ ({none, some (i, true)} : Finset (Option (Fin n × Bool))) |
              φ u = φ (some (i, false))} := by
          simp [φ]
        have hpos : 1 ≤
            #{u ∈ ({none, some (i, true)} : Finset (Option (Fin n × Bool))) |
              φ u = φ (some (i, false))} :=
          Finset.card_pos.mpr ⟨some (i, true), hmem⟩
        omega
      · rw [degree_subdividedStar_leaf i]
        have hmem : some (i, false) ∈
            {u ∈ (subdividedStar n).neighborFinset (some (i, true)) |
              φ u = φ (some (i, true))} :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (by simp), rfl⟩
        have hpos : 1 ≤
            #{u ∈ (subdividedStar n).neighborFinset (some (i, true)) |
              φ u = φ (some (i, true))} :=
          Finset.card_pos.mpr ⟨some (i, false), hmem⟩
        omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

/-- For every `n ≥ 3`, the wheel graph `wheelGraph n` has majority $C$-chromatic number `1`. -/
theorem majorityCChromaticNum_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    majorityCChromaticNum (wheelGraph n) = 1 := by
  have _ : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    by_contra hk
    have hk2 : 2 ≤ k := by omega
    have hex_rim : ∃ i : Fin n, φ (some i) ≠ φ none := by
      by_contra hnone
      push Not at hnone
      have hconst : ∀ v : Option (Fin n), φ v = φ none := by
        rintro (_ | i)
        · rfl
        · exact hnone i
      let c₀ : Fin k := ⟨0, by omega⟩
      let c₁ : Fin k := ⟨1, by omega⟩
      obtain ⟨v₀, hv₀⟩ := hφ.1 c₀
      obtain ⟨v₁, hv₁⟩ := hφ.1 c₁
      have h01 : c₀ = c₁ := by rw [← hv₀, hconst v₀, ← hconst v₁, hv₁]
      simp [c₀, c₁, Fin.ext_iff] at h01
    obtain ⟨i₀, hi₀⟩ := hex_rim
    have hrim_step : ∀ i : Fin n, φ (some i) ≠ φ none → φ (some (i + 1)) = φ (some i) := by
      intro i hi
      have hmaj := isMajorityCColoring_iff_card.mp hφ.2 (some i)
      have hdeg_rim : (wheelGraph n).degree (some i) = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : (wheelGraph n).neighborFinset (some i) =
            {none, some (i - 1), some (i + 1)} := by
          ext w
          rcases w with _ | j
          · simp
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.wheelGraph_adj,
              Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Option.some.injEq, false_or]
            have hnb := SimpleGraph.cycleGraph_neighborSet (n := m + 1) (v := i)
            have hmem : j ∈ (cycleGraph (m + 3)).neighborSet i ↔ (cycleGraph (m + 3)).Adj i j :=
              Iff.rfl
            rw [← hmem, hnb]
            simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
        have h1 : (none : Option (Fin n)) ≠ some (i - 1) := by simp
        have h2 : (none : Option (Fin n)) ≠ some (i + 1) := by simp
        have h3 : some (i - 1) ≠ some (i + 1) := by
          intro h
          have hfin := Option.some.inj h
          have hadd2 : i + 1 = i - 1 := hfin.symm
          have h11 : (1 : Fin n) + 1 = 0 := by
            have hsub := congrArg (fun x ↦ x - (i - 1)) hadd2
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub
          have hval := congrArg Fin.val h11
          have h1val : (1 : Fin n).val = 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
          rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
          omega
        rw [hset, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
      rw [hdeg_rim] at hmaj
      have hcard_ge : 2 ≤ #{u ∈ (wheelGraph n).neighborFinset (some i) | φ u = φ (some i)} := by
        omega
      have hsub : {u ∈ (wheelGraph n).neighborFinset (some i) | φ u = φ (some i)} ⊆
          {some (i - 1), some (i + 1)} := by
        intro u hu
        obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hu
        rw [SimpleGraph.mem_neighborFinset] at hadj
        rcases u with _ | j
        · exact absurd hcol hi.symm
        · rw [SimpleGraph.wheelGraph_adj] at hadj
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hprev
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · have hj : j = i - 1 := by
              calc j = j + 1 - 1 := by simp
                _ = i - 1 := by rw [hprev]
            rw [hj]
            exact Finset.mem_insert_self _ _
      have hcard_pair : #{some (i - 1), some (i + 1)} ≤ 2 := Finset.card_le_two
      have heq_set : {u ∈ (wheelGraph n).neighborFinset (some i) | φ u = φ (some i)} =
          {some (i - 1), some (i + 1)} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem : some (i + 1) ∈ {u ∈ (wheelGraph n).neighborFinset (some i) |
          φ u = φ (some i)} := by
        rw [heq_set]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.mem_filter.mp hmem).2
    have hrim_all : ∀ d : ℕ, φ (some (i₀ + Fin.ofNat n d)) = φ (some i₀) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hne : φ (some (i₀ + Fin.ofNat n d)) ≠ φ none := ih ▸ hi₀
        have hstep := hrim_step (i₀ + Fin.ofNat n d) hne
        have hfin : i₀ + Fin.ofNat n (d + 1) = i₀ + Fin.ofNat n d + 1 := by
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.add_assoc, Nat.add_mod_mod, Nat.mod_add_mod]
        rw [hfin, hstep, ih]
    have hconst_rim : ∀ j : Fin n, φ (some j) = φ (some i₀) := fun j ↦ by
      have hj := hrim_all (j - i₀).val
      have hfin : i₀ + Fin.ofNat n (j - i₀).val = j := by
        have hof : Fin.ofNat n (j - i₀).val = j - i₀ := by ext; simp
        rw [hof, add_sub_cancel]
      rwa [hfin] at hj
    have hcenter := isMajorityCColoring_iff_card.mp hφ.2 none
    have hdeg_none : (wheelGraph n).degree none = n := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : (wheelGraph n).neighborFinset none =
          Finset.univ.image (some : Fin n → Option (Fin n)) := by
        ext w
        cases w <;> simp
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h),
        Finset.card_univ, Fintype.card_fin]
    have hzero : {u ∈ (wheelGraph n).neighborFinset none | φ u = φ none} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hu
      rcases u with _ | j
      · simp at hadj
      · exact hi₀ (hconst_rim j ▸ hcol)
    rw [hdeg_none, hzero, Finset.card_empty] at hcenter
    omega
  · exact one_le_majorityCChromaticNum (wheelGraph n)

/-- For `m ≥ 1` and `n ≥ 1`, the complete bipartite graph `completeBipartiteGraph (Fin m) (Fin n)`
has majority $C$-chromatic number `2` if both `m` and `n` are even, and `1` otherwise. -/
theorem majorityCChromaticNum_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    majorityCChromaticNum (completeBipartiteGraph (Fin m) (Fin n)) =
      if Even m ∧ Even n then 2 else 1 := by
  classical
  have _ : Nonempty (Fin m ⊕ Fin n) := ⟨.inl ⟨0, hm⟩⟩
  have hclass_ge : ∀ {k : ℕ} {φ : Fin m ⊕ Fin n → Fin k}, IsMajorityCKColoring
      (completeBipartiteGraph (Fin m) (Fin n)) k φ → ∀ c : Fin k,
      (m + 1) / 2 ≤ #{i : Fin m | φ (.inl i) = c} ∧
        (n + 1) / 2 ≤ #{j : Fin n | φ (.inr j) = c} := by
    intro k φ hφ c
    obtain ⟨v, hv⟩ := hφ.1 c
    have hL_of_inr : ∀ j₀ : Fin n, φ (.inr j₀) = c →
        (m + 1) / 2 ≤ #{i : Fin m | φ (.inl i) = c} := fun j₀ hj₀ ↦ by
      have hmaj := isMajorityCColoring_iff_card.mp hφ.2 (.inr j₀)
      have hdeg : (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr j₀) = m := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j₀) =
            Finset.univ.image Sum.inl := by
          ext x
          cases x <;> simp
        rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
          Fintype.card_fin]
      have hcard :
          #{x ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j₀) |
              φ x = φ (.inr j₀)} =
            #{i : Fin m | φ (.inl i) = c} := by
        rw [← hj₀]
        refine Finset.card_bij (fun x _ ↦ match x with | .inl i => i | .inr _ => ⟨0, hm⟩)
          ?_ ?_ ?_
        · rintro (a | b) hx
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp hx).2⟩
          · simp at hx
        · rintro (a₁ | b₁) hx₁ (a₂ | b₂) hx₂ heq
          · exact congrArg Sum.inl heq
          · simp at hx₂
          · simp at hx₁
          · simp at hx₁
        · intro a ha
          exact ⟨.inl a, Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp ha).2⟩, rfl⟩
      rw [hdeg, hcard] at hmaj
      omega
    have hR_of_inl : ∀ i₀ : Fin m, φ (.inl i₀) = c →
        (n + 1) / 2 ≤ #{j : Fin n | φ (.inr j) = c} := fun i₀ hi₀ ↦ by
      have hmaj := isMajorityCColoring_iff_card.mp hφ.2 (.inl i₀)
      have hdeg : (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl i₀) = n := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hset : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i₀) =
            Finset.univ.image Sum.inr := by
          ext x
          cases x <;> simp
        rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          Fintype.card_fin]
      have hcard :
          #{x ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i₀) |
              φ x = φ (.inl i₀)} =
            #{j : Fin n | φ (.inr j) = c} := by
        rw [← hi₀]
        refine Finset.card_bij (fun x _ ↦ match x with | .inl _ => ⟨0, hn⟩ | .inr j => j)
          ?_ ?_ ?_
        · rintro (a | b) hx
          · simp at hx
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hx).2⟩
        · rintro (a₁ | b₁) hx₁ (a₂ | b₂) hx₂ heq
          · simp at hx₁
          · simp at hx₁
          · simp at hx₂
          · exact congrArg Sum.inr heq
        · intro b hb
          exact ⟨.inr b, Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hb).2⟩, rfl⟩
      rw [hdeg, hcard] at hmaj
      omega
    rcases v with i | j
    · have hR := hR_of_inl i hv
      have hposR : 0 < #{j : Fin n | φ (.inr j) = c} := by omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hposR
      exact ⟨hL_of_inr j₀ (Finset.mem_filter.mp hj₀).2, hR⟩
    · have hL := hL_of_inr j hv
      have hposL : 0 < #{i : Fin m | φ (.inl i) = c} := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hposL
      exact ⟨hL, hR_of_inl i₀ (Finset.mem_filter.mp hi₀).2⟩
  split_ifs with heven
  · obtain ⟨⟨m', hm'⟩, ⟨n', hn'⟩⟩ := heven
    apply le_antisymm
    · rw [majorityCChromaticNum_le_iff]
      intro k φ hφ
      have hsumL : ∑ c : Fin k, #{i : Fin m | φ (.inl i) = c} = m := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun i ↦ φ (.inl i)) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        simp
      have hkL : k * ((m + 1) / 2) ≤ m := by
        calc k * ((m + 1) / 2)
            = ∑ _c : Fin k, ((m + 1) / 2) := by simp
          _ ≤ ∑ c : Fin k, #{i : Fin m | φ (.inl i) = c} :=
              Finset.sum_le_sum fun c _ ↦ (hclass_ge hφ c).1
          _ = m := hsumL
      have hm_div : (m + 1) / 2 = m' := by omega
      have h2m' : m = 2 * m' := by omega
      rw [hm_div, h2m'] at hkL
      have hm'_pos : 0 < m' := by omega
      nlinarith
    · let φ : Fin m ⊕ Fin n → Fin 2 := Sum.elim
        (fun i : Fin m ↦ if i.val < m' then 0 else 1)
        (fun j : Fin n ↦ if j.val < n' then 0 else 1)
      have hsurj : Function.Surjective φ := fun c ↦ by
        fin_cases c
        · exact ⟨.inl ⟨0, hm⟩, by simp [φ, show 0 < m' by omega]⟩
        · exact ⟨.inl ⟨m', by omega⟩, by simp [φ]⟩
      have hmaj : IsMajorityCColoring (completeBipartiteGraph (Fin m) (Fin n)) φ := by
        rw [isMajorityCColoring_iff_card]
        rintro (i | j)
        · have hdeg : (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl i) = n := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hset : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i) =
                Finset.univ.image Sum.inr := by
              ext x; cases x <;> simp
            rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
              Fintype.card_fin]
          rw [hdeg]
          by_cases hi : i.val < m'
          · have hsub :
                (Finset.univ.filter (fun j : Fin n ↦ j.val < n')).image Sum.inr ⊆
                  {x ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i) |
                    φ x = φ (.inl i)} := by
              intro x hx
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
              have hjlt : j.val < n' := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨by simp, by simp [φ, hi, hjlt]⟩
            have hlt_card : #(Finset.univ.filter (fun j : Fin n ↦ j.val < n')) = n' := by
              have hbij : #(Finset.univ.filter (fun j : Fin n ↦ j.val < n')) =
                  #(Finset.univ : Finset (Fin n')) := by
                refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
              rw [hbij, Finset.card_fin]
            have hge := (Finset.card_le_card hsub).trans_eq'
              (by rw [Finset.card_image_of_injective _ Sum.inr_injective, hlt_card])
            omega
          · have hsub :
                (Finset.univ.filter (fun j : Fin n ↦ n' ≤ j.val)).image Sum.inr ⊆
                  {x ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i) |
                    φ x = φ (.inl i)} := by
              intro x hx
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
              have hjge : n' ≤ j.val := (Finset.mem_filter.mp hj).2
              have hjnot : ¬ j.val < n' := by omega
              exact Finset.mem_filter.mpr ⟨by simp, by simp [φ, hi, hjnot]⟩
            have hge_card : #(Finset.univ.filter (fun j : Fin n ↦ n' ≤ j.val)) = n' := by
              have hbij : #(Finset.univ.filter (fun j : Fin n ↦ n' ≤ j.val)) =
                  #(Finset.univ : Finset (Fin n')) := by
                refine Finset.card_bij
                  (fun j hj ↦ ⟨j.val - n', by have := (Finset.mem_filter.mp hj).2; omega⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext (by
                    have h1 := (Finset.mem_filter.mp hj₁).2
                    have h2 := (Finset.mem_filter.mp hj₂).2
                    have hv := Fin.mk.inj h
                    omega))
                  (fun k _ ↦ ⟨⟨k.val + n', by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
              rw [hbij, Finset.card_fin]
            have hge := (Finset.card_le_card hsub).trans_eq'
              (by rw [Finset.card_image_of_injective _ Sum.inr_injective, hge_card])
            omega
        · have hdeg : (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr j) = m := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hset : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j) =
                Finset.univ.image Sum.inl := by
              ext x; cases x <;> simp
            rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
              Fintype.card_fin]
          rw [hdeg]
          by_cases hj : j.val < n'
          · have hsub :
                (Finset.univ.filter (fun i : Fin m ↦ i.val < m')).image Sum.inl ⊆
                  {x ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j) |
                    φ x = φ (.inr j)} := by
              intro x hx
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
              have hilt : i.val < m' := (Finset.mem_filter.mp hi).2
              exact Finset.mem_filter.mpr ⟨by simp, by simp [φ, hj, hilt]⟩
            have hlt_card : #(Finset.univ.filter (fun i : Fin m ↦ i.val < m')) = m' := by
              have hbij : #(Finset.univ.filter (fun i : Fin m ↦ i.val < m')) =
                  #(Finset.univ : Finset (Fin m')) := by
                refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
              rw [hbij, Finset.card_fin]
            have hge := (Finset.card_le_card hsub).trans_eq'
              (by rw [Finset.card_image_of_injective _ Sum.inl_injective, hlt_card])
            omega
          · have hsub :
                (Finset.univ.filter (fun i : Fin m ↦ m' ≤ i.val)).image Sum.inl ⊆
                  {x ∈ (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j) |
                    φ x = φ (.inr j)} := by
              intro x hx
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
              have hige : m' ≤ i.val := (Finset.mem_filter.mp hi).2
              have hinot : ¬ i.val < m' := by omega
              exact Finset.mem_filter.mpr ⟨by simp, by simp [φ, hj, hinot]⟩
            have hge_card : #(Finset.univ.filter (fun i : Fin m ↦ m' ≤ i.val)) = m' := by
              have hbij : #(Finset.univ.filter (fun i : Fin m ↦ m' ≤ i.val)) =
                  #(Finset.univ : Finset (Fin m')) := by
                refine Finset.card_bij
                  (fun i hi ↦ ⟨i.val - m', by have := (Finset.mem_filter.mp hi).2; omega⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
                    have h1 := (Finset.mem_filter.mp hi₁).2
                    have h2 := (Finset.mem_filter.mp hi₂).2
                    have hv := Fin.mk.inj h
                    omega))
                  (fun k _ ↦ ⟨⟨k.val + m', by omega⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
              rw [hbij, Finset.card_fin]
            have hge := (Finset.card_le_card hsub).trans_eq'
              (by rw [Finset.card_image_of_injective _ Sum.inl_injective, hge_card])
            omega
      exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩
  · apply le_antisymm
    · rw [majorityCChromaticNum_le_iff]
      intro k φ hφ
      by_contra hk
      have hk2 : 2 ≤ k := by omega
      have hnot : ¬ Even m ∨ ¬ Even n := not_and_or.mp heven
      rcases hnot with hm_odd | hn_odd
      · have hsumL : ∑ c : Fin k, #{i : Fin m | φ (.inl i) = c} = m := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := fun i ↦ φ (.inl i)) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          simp
        have hkL : k * ((m + 1) / 2) ≤ m := by
          calc k * ((m + 1) / 2)
              = ∑ _c : Fin k, ((m + 1) / 2) := by simp
            _ ≤ ∑ c : Fin k, #{i : Fin m | φ (.inl i) = c} :=
                Finset.sum_le_sum fun c _ ↦ (hclass_ge hφ c).1
            _ = m := hsumL
        have h2le : 2 * ((m + 1) / 2) ≤ m := (Nat.mul_le_mul_right ((m + 1) / 2) hk2).trans hkL
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hm_odd
        omega
      · have hsumR : ∑ c : Fin k, #{j : Fin n | φ (.inr j) = c} = n := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := fun j ↦ φ (.inr j)) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          simp
        have hkR : k * ((n + 1) / 2) ≤ n := by
          calc k * ((n + 1) / 2)
              = ∑ _c : Fin k, ((n + 1) / 2) := by simp
            _ ≤ ∑ c : Fin k, #{j : Fin n | φ (.inr j) = c} :=
                Finset.sum_le_sum fun c _ ↦ (hclass_ge hφ c).2
            _ = n := hsumR
        have h2le : 2 * ((n + 1) / 2) ≤ n := (Nat.mul_le_mul_right ((n + 1) / 2) hk2).trans hkR
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hn_odd
        omega
    · exact one_le_majorityCChromaticNum (completeBipartiteGraph (Fin m) (Fin n))

end Papers.arxiv_2604_20752
