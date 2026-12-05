module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2608_24740.BipartiteRegularity
public import Papers.arxiv_2608_24740.TriadPartitions
public import TauCeti.Combinatorics.Hypergraph.PairColor.SeededRegularization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.BigOperators
import Mathlib.Order.Iterate
import Mathlib.Order.Partition.Equipartition
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Regularity.Partition.Equitabilise
import TauCeti.Order.Partition.Finpartition

/-!
# Multicolour Graph Regularity and Step 2 Fine Partition Refinement

This module formalizes the multicolour Szemerédi regularity lemma (`szrlBound`,
`multicolor_graph_regularity`) and the Step 2 simultaneous graph-regularization refinement
(`oldParent`, `fineSubindex`, `inducedFinePartition`, `crossParentEdgeFamily`, `reg2Pairs`,
`step2_refinement`) for `arXiv:2608.24740v1`
(`sparse-removal.tex`), proved under standard Lean axioms.

## Main declarations

- **Multicolour graph regularity**: `szrlBound`, `szrlBound_def`, `szrlBound_pos`,
  `lt_szrlBound_self`, `irregularQuadruples`, and `multicolor_graph_regularity`.
- **Step 2 refinement and induced fine partition**: `oldParent`, `fineSubindex`,
  `bipartiteCrossGraph`, `inducedFinePartition`, `crossParentEdgeFamily`, `reg2Pairs`,
  `isPairPartition_inducedFinePartition`, `step2_refinement_core`, and `step2_refinement`.

## Source correspondence

- Section 6 (`sparse-removal.tex`, lines 1815–1888):
  - Theorem 6.6: `szrlBound`, `multicolor_graph_regularity`.
  - Fact 6.7: `step2_refinement_core`, `step2_refinement`.
  - Induced fine partition $\mathcal{R}$ and regular pair set $\mathrm{reg}_2(\mathcal{R})$
    (lines 1860–1888): `oldParent`, `fineSubindex`, `inducedFinePartition`,
    `crossParentEdgeFamily`, `reg2Pairs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset

/-! ### 1. Multicolour Graph Regularity -/

section MulticolorRegularity

/-- Upper bound `SZRL(ε, h, t)` on the total number of non-exceptional vertex classes in the
multicolour graph regularity lemma. -/
noncomputable def szrlBound (ε : ℝ) (h t : ℕ) : ℕ :=
  t * (TauCeti.equitablePairColorRegularityBound (ε / (4 * (2 ^ h : ℝ))) t) ^ 2 + 1

/-- Explicit formula for `szrlBound ε h t`. -/
theorem szrlBound_def (ε : ℝ) (h t : ℕ) :
    szrlBound ε h t =
      t * (TauCeti.equitablePairColorRegularityBound (ε / (4 * (2 ^ h : ℝ))) t) ^ 2 + 1 := by
  rfl

/-- `szrlBound ε h t` is strictly positive for all parameters. -/
theorem szrlBound_pos (ε : ℝ) (h t : ℕ) : 0 < szrlBound ε h t := by
  rw [szrlBound_def]
  exact Nat.succ_pos _

private theorem one_le_equitablePairColorRegularityBound {ε₀ : ℝ} (hε₀ : 0 < ε₀) (t : ℕ) :
    1 ≤ TauCeti.equitablePairColorRegularityBound ε₀ t := by
  rw [TauCeti.equitablePairColorRegularityBound_def]
  have hid : id ≤ fun k : ℕ ↦ ⌈8 / ε₀ ^ 5⌉₊ * (k * 4 ^ k ^ 2) :=
    TauCeti.le_ceil_mul_mul_four_pow_sq hε₀
  have h1 : 1 ≤ max t 1 := le_max_right t 1
  exact h1.trans (Function.monotone_iterate_of_id_le hid (Nat.zero_le _) (max t 1))

/-- For `0 < ε`, `t` is strictly smaller than `szrlBound ε h t`. -/
theorem lt_szrlBound_self {ε : ℝ} (hε : 0 < ε) (h t : ℕ) : t < szrlBound ε h t := by
  rw [szrlBound_def]
  have hε₀ : 0 < ε / (4 * (2 ^ h : ℝ)) := by positivity
  have hK : 1 ≤ TauCeti.equitablePairColorRegularityBound (ε / (4 * (2 ^ h : ℝ))) t :=
    one_le_equitablePairColorRegularityBound hε₀ t
  have hK2 : 1 ≤ (TauCeti.equitablePairColorRegularityBound (ε / (4 * (2 ^ h : ℝ))) t) ^ 2 := by
    nlinarith
  have htK : t ≤ t * (TauCeti.equitablePairColorRegularityBound (ε / (4 * (2 ^ h : ℝ))) t) ^ 2 :=
    Nat.le_mul_of_pos_right t hK2
  omega

private theorem isBipartiteEpsRegular_empty {V : Type*} (G : SimpleGraph V) (ε : ℝ) :
    IsBipartiteEpsRegular G ∅ ∅ ε := by
  refine isBipartiteEpsRegular_iff.mpr ⟨0, le_rfl, zero_le_one, ?_⟩
  rw [isBipartiteRegular_iff]
  intro X' hX' Y' hY'
  rw [subset_empty.mp hX', subset_empty.mp hY']
  simp

private theorem isBipartiteEpsRegular_singleton {V : Type*} (G : SimpleGraph V) (x y : V)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsBipartiteEpsRegular G {x} {y} ε := by
  classical
  let d : ℝ := if G.Adj x y then 1 else 0
  have hd0 : 0 ≤ d := by dsimp [d]; split_ifs <;> norm_num
  have hd1 : d ≤ 1 := by dsimp [d]; split_ifs <;> norm_num
  refine isBipartiteEpsRegular_iff.mpr ⟨d, hd0, hd1, isBipartiteRegular_iff.mpr ?_⟩
  intro X' hX' Y' hY'
  rcases subset_singleton_iff.mp hX' with rfl | rfl
  · simp [hε]
  rcases subset_singleton_iff.mp hY' with rfl | rfl
  · simp [hε]
  rw [bipEdgeCount_singleton_left]
  by_cases hadj : G.Adj x y
  · have hfilt : ({y} : Finset V).filter (G.Adj x) = {y} := by
      ext z
      simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact hadj
    simp only [hfilt, card_singleton, Nat.cast_one, d, hadj, ↓reduceIte, mul_one, sub_self,
      abs_zero]
    exact hε
  · have hfilt : ({y} : Finset V).filter (G.Adj x) = ∅ := by
      ext z
      simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl
      exact hadj
    simp only [hfilt, card_empty, Nat.cast_zero, card_singleton, Nat.cast_one, d, hadj,
      ↓reduceIte, mul_one, sub_self, abs_zero]
    exact hε

private theorem isBipartiteEpsRegular_of_subset_equipart {V : Type*} {G : SimpleGraph V}
    {A₁ A₂ W₁ W₂ : Finset V} {q : ℕ} {ε₁ ε : ℝ}
    (hε₁ : 0 ≤ ε₁) (h4 : 4 * ε₁ ≤ ε) (hq : 1 ≤ q)
    (hW₁ : W₁ ⊆ A₁) (hW₂ : W₂ ⊆ A₂) (hcW₁ : #W₁ = q) (hcW₂ : #W₂ = q)
    (hcA₁ : #A₁ ≤ q + 1) (hcA₂ : #A₂ ≤ q + 1)
    (hreg : IsBipartiteEpsRegular G A₁ A₂ ε₁) :
    IsBipartiteEpsRegular G W₁ W₂ ε := by
  rcases isBipartiteEpsRegular_iff.mp hreg with ⟨d, hd0, hd1, hregd⟩
  refine isBipartiteEpsRegular_iff.mpr ⟨d, hd0, hd1, isBipartiteRegular_iff.mpr ?_⟩
  intro X' hX' Y' hY'
  have hbase := isBipartiteRegular_iff.mp hregd X' (hX'.trans hW₁) Y' (hY'.trans hW₂)
  have hA₁_le : (#A₁ : ℝ) ≤ 2 * (#W₁ : ℝ) := by exact_mod_cast (by omega : #A₁ ≤ 2 * #W₁)
  have hA₂_le : (#A₂ : ℝ) ≤ 2 * (#W₂ : ℝ) := by exact_mod_cast (by omega : #A₂ ≤ 2 * #W₂)
  have hW₁0 : (0 : ℝ) ≤ (#W₁ : ℝ) := Nat.cast_nonneg _
  have hW₂0 : (0 : ℝ) ≤ (#W₂ : ℝ) := Nat.cast_nonneg _
  have hmul : (#A₁ : ℝ) * (#A₂ : ℝ) ≤ 4 * ((#W₁ : ℝ) * (#W₂ : ℝ)) := by nlinarith
  calc
    |(bipEdgeCount G X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)|
      ≤ ε₁ * (#A₁ : ℝ) * (#A₂ : ℝ) := hbase
    _ = ε₁ * ((#A₁ : ℝ) * (#A₂ : ℝ)) := by ring
    _ ≤ ε₁ * (4 * ((#W₁ : ℝ) * (#W₂ : ℝ))) := mul_le_mul_of_nonneg_left hmul hε₁
    _ = (4 * ε₁) * ((#W₁ : ℝ) * (#W₂ : ℝ)) := by ring
    _ ≤ ε * ((#W₁ : ℝ) * (#W₂ : ℝ)) := mul_le_mul_of_nonneg_right h4 (mul_nonneg hW₁0 hW₂0)
    _ = ε * (#W₁ : ℝ) * (#W₂ : ℝ) := by ring

private def graphTupleColorSystem {V : Type*} {h : ℕ} (G : Fin h → SimpleGraph V)
    [∀ r, DecidableRel (G r).Adj] (s : Finset V) :
    TauCeti.PairColorSystem (Fin h → Bool) {v : V // v ∈ s} where
  color p := fun r ↦ decide ((G r).Adj p.1.1.1 p.1.2.1)
  rev := id
  rev_involutive _ := rfl
  color_rev p := by
    funext r
    simp only [Prod.fst_swap, Prod.snd_swap, id_eq, decide_eq_decide]
    exact (G r).adj_comm p.1.2.1 p.1.1.1

private theorem isBipartiteEpsRegular_map_of_isRegularPair {V : Type*} {h : ℕ}
    (G : Fin h → SimpleGraph V) [∀ r, DecidableRel (G r).Adj] (s : Finset V)
    {X Y : Finset {v : V // v ∈ s}} (hXY : Disjoint X Y)
    {ε_c : ℝ} (hε_c : 0 ≤ ε_c)
    (hreg : (graphTupleColorSystem G s).IsRegularPair ε_c X Y) (r : Fin h) :
    IsBipartiteEpsRegular (G r)
      (X.map (Function.Embedding.subtype (· ∈ s)))
      (Y.map (Function.Embedding.subtype (· ∈ s)))
      ((2 ^ h : ℝ) * ε_c) := by
  classical
  let emb : {v : V // v ∈ s} ↪ V := Function.Embedding.subtype (· ∈ s)
  let S := graphTupleColorSystem G s
  let Cr : Finset (Fin h → Bool) := Finset.univ.filter fun c ↦ c r = true
  let d : ℝ := ∑ c ∈ Cr, (TauCeti.pairColorDensity S c X Y : ℝ)
  have hd0 : 0 ≤ d := sum_nonneg fun c _ ↦ by
    exact_mod_cast TauCeti.pairColorDensity_nonneg S c X Y
  have hd1 : d ≤ 1 := by
    have hle_univ : d ≤ ∑ c : Fin h → Bool, (TauCeti.pairColorDensity S c X Y : ℝ) :=
      sum_le_univ_sum_of_nonneg fun c ↦ by
        exact_mod_cast TauCeti.pairColorDensity_nonneg S c X Y
    have huniv_le : ∑ c : Fin h → Bool, (TauCeti.pairColorDensity S c X Y : ℝ) ≤ 1 := by
      rw [← Rat.cast_sum]
      exact_mod_cast TauCeti.sum_pairColorDensity_le_one S X Y
    exact hle_univ.trans huniv_le
  refine isBipartiteEpsRegular_iff.mpr ⟨d, hd0, hd1, isBipartiteRegular_iff.mpr ?_⟩
  intro X' hX' Y' hY'
  let X₀ : Finset {v : V // v ∈ s} := X.filter fun u ↦ u.1 ∈ X'
  let Y₀ : Finset {v : V // v ∈ s} := Y.filter fun u ↦ u.1 ∈ Y'
  have hX₀ : X₀ ⊆ X := filter_subset _ X
  have hY₀ : Y₀ ⊆ Y := filter_subset _ Y
  have hX₀_map : X₀.map emb = X' := by
    ext v
    simp only [X₀, mem_map, mem_filter]
    constructor
    · rintro ⟨u, ⟨_, huX'⟩, hEq⟩
      change u.1 = v at hEq
      exact hEq ▸ huX'
    · intro hvX'
      rcases mem_map.mp (hX' hvX') with ⟨u, huX, hEq⟩
      change u.1 = v at hEq
      exact ⟨u, ⟨huX, hEq.symm ▸ hvX'⟩, hEq⟩
  have hY₀_map : Y₀.map emb = Y' := by
    ext v
    simp only [Y₀, mem_map, mem_filter]
    constructor
    · rintro ⟨u, ⟨_, huY'⟩, hEq⟩
      change u.1 = v at hEq
      exact hEq ▸ huY'
    · intro hvY'
      rcases mem_map.mp (hY' hvY') with ⟨u, huY, hEq⟩
      change u.1 = v at hEq
      exact ⟨u, ⟨huY, hEq.symm ▸ hvY'⟩, hEq⟩
  have hcard_bip :
      bipEdgeCount (G r) X' Y' =
        ∑ c ∈ Cr, #{p ∈ X₀ ×ˢ Y₀ | S.colorOfPair p.1 p.2 = some c} := by
    rw [← hX₀_map, ← hY₀_map, bipEdgeCount_def]
    have hmap_eq :
        #(((X₀.map emb) ×ˢ (Y₀.map emb)).filter fun p ↦ (G r).Adj p.1 p.2) =
          #((X₀ ×ˢ Y₀).filter fun p ↦ (G r).Adj p.1.1 p.2.1) := by
      symm
      refine card_bij (fun q _ ↦ (emb q.1, emb q.2)) (fun q hq ↦ ?_)
        (fun q₁ _ q₂ _ hEq ↦ ?_) (fun p hp ↦ ?_)
      · rcases mem_filter.mp hq with ⟨hq_prod, hadj⟩
        rcases mem_product.mp hq_prod with ⟨hq1, hq2⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_map_of_mem emb hq1, mem_map_of_mem emb hq2⟩,
          hadj⟩
      · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact Prod.ext (emb.injective h1) (emb.injective h2)
      · rcases mem_filter.mp hp with ⟨hp_prod, hadj⟩
        rcases mem_product.mp hp_prod with ⟨hp1, hp2⟩
        rcases mem_map.mp hp1 with ⟨u1, hu1, hu1_eq⟩
        rcases mem_map.mp hp2 with ⟨u2, hu2, hu2_eq⟩
        refine ⟨(u1, u2), mem_filter.mpr ⟨mem_product.mpr ⟨hu1, hu2⟩, ?_⟩,
          Prod.ext hu1_eq hu2_eq⟩
        change (G r).Adj (emb u1) (emb u2)
        rw [hu1_eq, hu2_eq]
        exact hadj
    rw [hmap_eq]
    have hbiUnion :
        (X₀ ×ˢ Y₀).filter (fun p ↦ (G r).Adj p.1.1 p.2.1) =
          Cr.biUnion fun c ↦ (X₀ ×ˢ Y₀).filter fun p ↦ S.colorOfPair p.1 p.2 = some c := by
      ext p
      simp only [mem_filter, mem_biUnion, Cr]
      constructor
      · rintro ⟨hp_prod, hadj⟩
        have hne : p.1 ≠ p.2 := by
          intro heq
          exact disjoint_left.mp hXY (hX₀ (mem_product.mp hp_prod).1)
            (heq ▸ hY₀ (mem_product.mp hp_prod).2)
        let c₀ : Fin h → Bool := S.color ⟨p, hne⟩
        refine ⟨c₀, ⟨mem_univ c₀, ?_⟩, hp_prod, S.colorOfPair_of_ne hne⟩
        simp only [c₀, S, graphTupleColorSystem, decide_eq_true_eq]
        exact hadj
      · rintro ⟨c, ⟨_, hcr⟩, hp_prod, hcol⟩
        rcases (S.colorOfPair_eq_some_iff p.1 p.2 c).mp hcol with ⟨_, rfl⟩
        simp only [S, graphTupleColorSystem, decide_eq_true_eq] at hcr
        exact ⟨hp_prod, hcr⟩
    rw [hbiUnion, card_biUnion]
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro p hp₁ hp₂
    exact hne (Option.some.inj ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2))
  have hCr_card : (#Cr : ℝ) ≤ (2 ^ h : ℝ) := by
    have hle : #Cr ≤ #(Finset.univ : Finset (Fin h → Bool)) := card_filter_le _ _
    have huniv : #(Finset.univ : Finset (Fin h → Bool)) = 2 ^ h := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hle.trans_eq huniv
  have hdiff :
      (bipEdgeCount (G r) X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ) =
        ∑ c ∈ Cr, ((#{p ∈ X₀ ×ˢ Y₀ | S.colorOfPair p.1 p.2 = some c} : ℝ) -
          (TauCeti.pairColorDensity S c X Y : ℝ) * (#X₀ : ℝ) * (#Y₀ : ℝ)) := by
    rw [hcard_bip, ← hX₀_map, ← hY₀_map, card_map, card_map, Nat.cast_sum]
    dsimp [d]
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
  rw [hdiff, card_map, card_map]
  calc
    |∑ c ∈ Cr, ((#{p ∈ X₀ ×ˢ Y₀ | S.colorOfPair p.1 p.2 = some c} : ℝ) -
        (TauCeti.pairColorDensity S c X Y : ℝ) * (#X₀ : ℝ) * (#Y₀ : ℝ))|
      ≤ ∑ c ∈ Cr, |(#{p ∈ X₀ ×ˢ Y₀ | S.colorOfPair p.1 p.2 = some c} : ℝ) -
          (TauCeti.pairColorDensity S c X Y : ℝ) * (#X₀ : ℝ) * (#Y₀ : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Cr, ε_c * (#X : ℝ) * (#Y : ℝ) :=
        sum_le_sum fun c _ ↦ hreg.abs_card_filter_colorOfPair_sub_le hXY hX₀ hY₀
    _ = (#Cr : ℝ) * (ε_c * (#X : ℝ) * (#Y : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ h : ℝ) * (ε_c * (#X : ℝ) * (#Y : ℝ)) :=
        mul_le_mul_of_nonneg_right hCr_card (by positivity)
    _ = (2 ^ h : ℝ) * ε_c * (#X : ℝ) * (#Y : ℝ) := by ring

private theorem exists_seeded_equipartition_iterate {κ U : Type*} [Fintype κ] [Fintype U]
    [DecidableEq U] (S : TauCeti.PairColorSystem κ U)
    (P₀ : Finpartition (univ : Finset U)) (hP₀ : P₀.IsEquipartition)
    {ε_c : ℝ} (hε_c : 0 < ε_c) (j : ℕ)
    (hsize : (fun k ↦ ⌈8 / ε_c ^ 5⌉₊ * (k * 4 ^ k ^ 2))^[j] #P₀.parts ≤ Fintype.card U) :
    ∃ (t' : ℕ) (P : Finpartition (univ : Finset U)),
      1 ≤ t' ∧ P ≤ P₀ ∧ P.IsEquipartition ∧ #P.parts = #P₀.parts * t' ∧
      #P.parts ≤ (fun k ↦ ⌈8 / ε_c ^ 5⌉₊ * (k * 4 ^ k ^ 2))^[j] #P₀.parts ∧
      (∑ AB ∈ S.irregularPairs ε_c P, (#AB.1 * #AB.2 : ℝ) ≤ ε_c * (Fintype.card U : ℝ) ^ 2 ∨
        (j : ℝ) * (ε_c ^ 5 / 2) ≤ S.energy P) := by
  let g : ℕ → ℕ := fun k ↦ ⌈8 / ε_c ^ 5⌉₊ * (k * 4 ^ k ^ 2)
  have hg : Monotone g := TauCeti.monotone_ceil_mul_mul_four_pow_sq ε_c
  have hid : id ≤ g := TauCeti.le_ceil_mul_mul_four_pow_sq hε_c
  induction j with
  | zero =>
    refine ⟨1, P₀, le_rfl, le_rfl, hP₀, (Nat.mul_one _).symm, le_rfl, Or.inr ?_⟩
    simpa using S.energy_nonneg P₀
  | succ j ih =>
    have hstep : g^[j] #P₀.parts ≤ g^[j + 1] #P₀.parts :=
      Function.monotone_iterate_of_id_le hid j.le_succ _
    obtain ⟨t', P, ht', hPP₀, hP, hmul, hcard, hgood⟩ := ih (hstep.trans hsize)
    by_cases hreg :
        ∑ AB ∈ S.irregularPairs ε_c P, (#AB.1 * #AB.2 : ℝ) ≤ ε_c * (Fintype.card U : ℝ) ^ 2
    · exact ⟨t', P, ht', hPP₀, hP, hmul, hcard.trans hstep, Or.inl hreg⟩
    have hgP : g #P.parts ≤ g^[j + 1] #P₀.parts := by
      rw [Function.iterate_succ_apply']
      exact hg hcard
    let a : ℕ := ⌈8 / ε_c ^ 5⌉₊ * 4 ^ #P.parts ^ 2
    have ha_pos : 0 < a := by
      dsimp [a]
      positivity
    have haP : a * #P.parts = g #P.parts := by
      dsimp [a, g]
      ring
    have hT : 8 * (#P.parts * 4 ^ #P.parts ^ 2 : ℕ) ≤ ε_c ^ 5 * (a * #P.parts : ℕ) := by
      have hc : (8 : ℝ) ≤ ε_c ^ 5 * (⌈8 / ε_c ^ 5⌉₊ : ℝ) :=
        (div_le_iff₀' (by positivity)).mp (Nat.le_ceil _)
      rw [haP]
      dsimp [g]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hc
        (by positivity : (0 : ℝ) ≤ (#P.parts : ℝ) * 4 ^ #P.parts ^ 2)]
    obtain ⟨Q, hQP, hQ, hQcard, hE⟩ :=
      S.exists_refining_equipartition_energy_add_lt P hP hε_c (not_le.mp hreg) ha_pos.ne' hT
        (haP ▸ hgP.trans hsize)
    refine ⟨a * t', Q, Nat.mul_pos ha_pos ht', hQP.trans hPP₀, hQ, ?_,
      (hQcard.trans haP).le.trans hgP, Or.inr ?_⟩
    · rw [hQcard, hmul]
      ring
    · have hjE := hgood.resolve_left hreg
      push_cast
      linarith

private theorem exists_seeded_equipartition_mul_parts {κ U : Type*} [Finite κ] [Fintype U]
    [DecidableEq U] (S : TauCeti.PairColorSystem κ U)
    (P₀ : Finpartition (univ : Finset U)) (hP₀ : P₀.IsEquipartition)
    {ε_c : ℝ} (hε_c : 0 < ε_c)
    (hsize : TauCeti.equitablePairColorRegularityBound ε_c #P₀.parts ≤ Fintype.card U) :
    ∃ (t' : ℕ) (P : Finpartition (univ : Finset U)),
      1 ≤ t' ∧ P ≤ P₀ ∧ P.IsEquipartition ∧ #P.parts = #P₀.parts * t' ∧
      #P.parts ≤ TauCeti.equitablePairColorRegularityBound ε_c #P₀.parts ∧
      ∑ AB ∈ S.irregularPairs ε_c P, (#AB.1 * #AB.2 : ℝ) ≤ ε_c * (Fintype.card U : ℝ) ^ 2 := by
  let _ := Fintype.ofFinite κ
  have hbound :
      (fun k ↦ ⌈8 / ε_c ^ 5⌉₊ * (k * 4 ^ k ^ 2))^[⌊2 / ε_c ^ 5⌋₊ + 1] #P₀.parts ≤
        TauCeti.equitablePairColorRegularityBound ε_c #P₀.parts := by
    rw [TauCeti.equitablePairColorRegularityBound_def]
    exact (TauCeti.monotone_ceil_mul_mul_four_pow_sq ε_c).iterate _ (le_max_left _ _)
  obtain ⟨t', P, ht', hPP₀, hP, hmul, hcard, hgood⟩ :=
    exists_seeded_equipartition_iterate S P₀ hP₀ hε_c (⌊2 / ε_c ^ 5⌋₊ + 1) (hbound.trans hsize)
  refine ⟨t', P, ht', hPP₀, hP, hmul, hcard.trans hbound, hgood.resolve_right fun hE ↦ ?_⟩
  have hN : 2 / ε_c ^ 5 < ((⌊2 / ε_c ^ 5⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at hN
  linarith [S.energy_le_one P]

/-- Set of ordered quadruples `(i₁, i₂, j₁, j₂)` with `i₁ ≠ i₂` for which at least one graph `G r`
fails to be `ε`-regular between `W i₁ j₁` and `W i₂ j₂`. -/
noncomputable def irregularQuadruples {V : Type*} {h t t' : ℕ}
    (G : Fin h → SimpleGraph V) (W : Fin t → Fin t' → Finset V) (ε : ℝ) :
    Finset (Fin t × Fin t × Fin t' × Fin t') := by
  classical
  exact Finset.univ.filter fun p ↦
    p.1 ≠ p.2.1 ∧
      ¬ ∀ r : Fin h, IsBipartiteEpsRegular (G r) (W p.1 p.2.2.1) (W p.2.1 p.2.2.2) ε

/-- Membership characterization for `irregularQuadruples G W ε`. -/
@[simp] theorem mem_irregularQuadruples_iff {V : Type*} {h t t' : ℕ}
    {G : Fin h → SimpleGraph V} {W : Fin t → Fin t' → Finset V} {ε : ℝ}
    {p : Fin t × Fin t × Fin t' × Fin t'} :
    p ∈ irregularQuadruples G W ε ↔
      p.1 ≠ p.2.1 ∧
        ¬ ∀ r : Fin h, IsBipartiteEpsRegular (G r) (W p.1 p.2.2.1) (W p.2.1 p.2.2.2) ε := by
  classical
  simp [irregularQuadruples]

private theorem multicolor_graph_regularity_large {V : Type*} [Finite V] [DecidableEq V]
    {h t m K_max : ℕ} {ε ε_c : ℝ} (ht : 1 ≤ t) (hε_c : 0 < ε_c)
    (h4ε_2h : 4 * ((2 ^ h : ℝ) * ε_c) ≤ ε) (h4ε_c : 4 * ε_c ≤ ε)
    (G : Fin h → SimpleGraph V) (V₀ : Finset V) (part : Fin t → Finset V)
    (hdisj₀ : ∀ i : Fin t, Disjoint V₀ (part i))
    (hdisj : Pairwise fun i j : Fin t ↦ Disjoint (part i) (part j))
    (hcov : ∀ v : V, v ∈ V₀ ∨ ∃ i : Fin t, v ∈ part i)
    (hcard_part : ∀ i : Fin t, #(part i) = m)
    (hK_def : TauCeti.equitablePairColorRegularityBound ε_c t = K_max)
    (hm_large : K_max ^ 2 ≤ m) :
    ∃ (t' : ℕ) (W₀ : Finset V) (W : Fin t → Fin t' → Finset V),
      1 ≤ t' ∧
      t * t' ≤ K_max ∧
      (∀ i j, Disjoint W₀ (W i j)) ∧
      (∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) → Disjoint (W i₁ j₁) (W i₂ j₂)) ∧
      (∀ v : V, v ∈ W₀ ∨ ∃ i j, v ∈ W i j) ∧
      (∀ i j, W i j ⊆ part i) ∧
      (∀ i, part i ⊆ W₀ ∪ Finset.univ.biUnion (W i)) ∧
      (∀ i₁ j₁ i₂ j₂, #(W i₁ j₁) = #(W i₂ j₂)) ∧
      V₀ ⊆ W₀ ∧
      #(W₀ \ V₀) ≤ t * t' ∧
      (#(irregularQuadruples G W ε) : ℝ) ≤ ε * ((t * t' : ℕ) : ℝ) ^ 2 := by
  classical
  let _ := Fintype.ofFinite V
  have hm_pos : 1 ≤ m := by
    have hK1 : 1 ≤ K_max := hK_def ▸ one_le_equitablePairColorRegularityBound hε_c t
    have hK2 : 1 ≤ K_max ^ 2 := by nlinarith
    exact hK2.trans hm_large
  let s : Finset V := Finset.univ.biUnion part
  let U := {v : V // v ∈ s}
  let emb : U ↪ V := Function.Embedding.subtype (· ∈ s)
  let partU : Fin t → Finset U := fun i ↦ (univ : Finset U).filter fun u ↦ u.1 ∈ part i
  have hmap_partU : ∀ i : Fin t, (partU i).map emb = part i := by
    intro i
    ext v
    simp only [partU, emb, mem_map, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hvi, hEq⟩ ↦ hEq ▸ hvi,
      fun hvi ↦ ⟨⟨v, mem_biUnion.mpr ⟨i, mem_univ i, hvi⟩⟩, hvi, rfl⟩⟩
  have hcard_partU : ∀ i : Fin t, #(partU i) = m := fun i ↦ by
    rw [← card_map emb, hmap_partU i, hcard_part i]
  have hdisj_partU : Pairwise fun i j : Fin t ↦ Disjoint (partU i) (partU j) := by
    intro i j hij
    rw [disjoint_left]
    intro u hui huj
    exact disjoint_left.mp (hdisj hij) (mem_filter.mp hui).2 (mem_filter.mp huj).2
  have hinj_partU : Function.Injective partU := by
    intro i j hij_eq
    by_contra hij
    rcases card_pos.mp (by rw [hcard_partU i]; omega) with ⟨u, hui⟩
    exact disjoint_left.mp (hdisj_partU hij) hui (hij_eq ▸ hui)
  let parts₀ : Finset (Finset U) := Finset.univ.image partU
  have hdisj_parts₀ : (parts₀ : Set (Finset U)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases mem_image.mp hA with ⟨i, _, rfl⟩
    rcases mem_image.mp hB with ⟨j, _, rfl⟩
    exact hdisj_partU fun hij ↦ hAB (congrArg partU hij)
  have hsup_parts₀ : parts₀.sup id = (univ : Finset U) := by
    ext u
    simp only [sup_eq_biUnion, id_eq, mem_biUnion, parts₀, mem_image, mem_univ, true_and,
      iff_true]
    rcases mem_biUnion.mp u.2 with ⟨i, _, hui⟩
    exact ⟨partU i, ⟨i, rfl⟩, mem_filter.mpr ⟨mem_univ u, hui⟩⟩
  have hbot_parts₀ : (∅ : Finset U) ∉ parts₀ := by
    rw [mem_image]
    rintro ⟨i, _, hi⟩
    have hc := hcard_partU i
    rw [hi, card_empty] at hc
    omega
  let P₀ : Finpartition (univ : Finset U) :=
    { parts := parts₀
      supIndep := hdisj_parts₀.supIndep
      sup_parts := hsup_parts₀
      bot_notMem := hbot_parts₀ }
  have hcard_P₀ : #P₀.parts = t := by
    change #(Finset.univ.image partU) = t
    rw [card_image_of_injective _ hinj_partU, card_univ, Fintype.card_fin]
  have hP₀_equi : P₀.IsEquipartition := by
    rw [Finpartition.IsEquipartition, Set.equitableOn_iff_exists_eq_eq_add_one]
    refine ⟨m, fun A hA ↦ Or.inl ?_⟩
    rcases mem_image.mp hA with ⟨i, _, rfl⟩
    exact hcard_partU i
  have hcard_U : Fintype.card U = t * m := by
    rw [Fintype.card_coe]
    change #(Finset.univ.biUnion part) = t * m
    rw [card_biUnion fun i _ j _ hij ↦ hdisj hij]
    simp [hcard_part]
  have hsize_U :
      TauCeti.equitablePairColorRegularityBound ε_c #P₀.parts ≤ Fintype.card U := by
    rw [hcard_P₀, hK_def, hcard_U]
    have hK_le_m : K_max ≤ m := (by nlinarith : K_max ≤ K_max ^ 2).trans hm_large
    exact hK_le_m.trans (Nat.le_mul_of_pos_left m ht)
  obtain ⟨S, hS_def⟩ : ∃ S : TauCeti.PairColorSystem (Fin h → Bool) U,
      S = graphTupleColorSystem G s := ⟨graphTupleColorSystem G s, rfl⟩
  obtain ⟨t', P, ht', hPP₀, hP_equi, hP_parts_eq, hP_parts_le, hirreg_sum⟩ :=
    exists_seeded_equipartition_mul_parts S P₀ hP₀_equi hε_c hsize_U
  rw [hcard_P₀] at hP_parts_eq
  rw [hcard_P₀, hK_def, hP_parts_eq] at hP_parts_le
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = m / t' := ⟨m / t', rfl⟩
  have ht'_le_K : t' ≤ K_max := by
    have : 1 * t' ≤ t * t' := Nat.mul_le_mul_right t' ht
    omega
  have ht'_le_q : t' ≤ q := by
    rw [hq_def, Nat.le_div_iff_mul_le ht']
    exact (by nlinarith : t' * t' ≤ K_max ^ 2).trans hm_large
  have hq_pos : 1 ≤ q := ht'.trans ht'_le_q
  have havg_eq : #(univ : Finset U) / #P.parts = q := by
    rw [card_univ, hcard_U, hP_parts_eq, Nat.mul_div_mul_left m t' ht, hq_def]
  have hB_bounds : ∀ B ∈ P.parts, q ≤ #B ∧ #B ≤ q + 1 := by
    intro B hB
    have h1 := hP_equi.average_le_card_part hB
    have h2 := hP_equi.card_part_le_average_add_one hB
    rw [havg_eq] at h1 h2
    exact ⟨h1, h2⟩
  let fib : Fin t → Finset (Finset U) := fun i ↦ P.parts.filter (· ⊆ partU i)
  have hfib_biUnion : ∀ i : Fin t, (fib i).biUnion id = partU i := fun i ↦
    Finpartition.biUnion_filter_subset_eq_of_le hPP₀ (mem_image_of_mem partU (mem_univ i))
  have hcard_fib : ∀ i : Fin t, #(fib i) = t' := by
    intro i
    have hsum_m : ∑ B ∈ fib i, #B = m := by
      have hdisj_fib : (fib i : Set (Finset U)).PairwiseDisjoint id :=
        P.disjoint.subset (coe_subset.mpr (filter_subset _ P.parts))
      have hbi := card_biUnion hdisj_fib
      rw [hfib_biUnion i, hcard_partU i] at hbi
      exact hbi.symm
    have hlow : #(fib i) * q ≤ m := by
      calc
        #(fib i) * q = ∑ _B ∈ fib i, q := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ B ∈ fib i, #B := sum_le_sum fun B hB ↦ (hB_bounds B (mem_filter.mp hB).1).1
        _ = m := hsum_m
    have hhigh : m ≤ #(fib i) * (q + 1) := by
      calc
        m = ∑ B ∈ fib i, #B := hsum_m.symm
        _ ≤ ∑ _B ∈ fib i, (q + 1) :=
            sum_le_sum fun B hB ↦ (hB_bounds B (mem_filter.mp hB).1).2
        _ = #(fib i) * (q + 1) := by rw [sum_const, smul_eq_mul]
    let rem : ℕ := m % t'
    have hm_div : t' * q + rem = m := by
      rw [hq_def]; dsimp [rem]; linarith [Nat.div_add_mod m t']
    have hrem_lt : rem < t' := Nat.mod_lt m ht'
    have hlowZ : ((#(fib i) : ℤ) * (q : ℤ)) ≤ (t' : ℤ) * (q : ℤ) + (rem : ℤ) := by
      exact_mod_cast hlow.trans_eq hm_div.symm
    have hhighZ : (t' : ℤ) * (q : ℤ) + (rem : ℤ) ≤ ((#(fib i) : ℤ) * ((q : ℤ) + 1)) := by
      exact_mod_cast hm_div.trans_le hhigh
    have hrem0Z : (0 : ℤ) ≤ (rem : ℤ) := Nat.cast_nonneg _
    have hremZ : (rem : ℤ) < (t' : ℤ) := by exact_mod_cast hrem_lt
    have ht'qZ : (t' : ℤ) ≤ (q : ℤ) := by exact_mod_cast ht'_le_q
    exact_mod_cast (by nlinarith : (#(fib i) : ℤ) = (t' : ℤ))
  obtain ⟨Ucell, hUcell_mem_parts, hUcell_sub_partU, hUcell_inj, hUcell_cover⟩ :
      ∃ Ucell : Fin t → Fin t' → Finset U,
        (∀ i j, Ucell i j ∈ P.parts) ∧
        (∀ i j, Ucell i j ⊆ partU i) ∧
        (∀ {i₁ i₂ : Fin t} {j₁ j₂ : Fin t'}, Ucell i₁ j₁ = Ucell i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
        (∀ i : Fin t, Finset.univ.biUnion (Ucell i) = partU i) := by
    let eFib : ∀ i : Fin t, ↥(fib i) ≃ Fin t' := fun i ↦
      (fib i).equivFin.trans (finCongr (hcard_fib i))
    let Uc : Fin t → Fin t' → Finset U := fun i j ↦ ((eFib i).symm j).1
    refine ⟨Uc, fun i j ↦ (mem_filter.mp ((eFib i).symm j).2).1,
      fun i j ↦ (mem_filter.mp ((eFib i).symm j).2).2, ?_, ?_⟩
    · intro i₁ i₂ j₁ j₂ hEq
      rcases P.nonempty_of_mem_parts (mem_filter.mp ((eFib i₁).symm j₁).2).1 with ⟨u, hu⟩
      have hi : i₁ = i₂ := by
        by_contra hne_i
        have hu2 : u ∈ Uc i₂ j₂ := hEq ▸ hu
        exact disjoint_left.mp (hdisj_partU hne_i)
          ((mem_filter.mp ((eFib i₁).symm j₁).2).2 hu)
          ((mem_filter.mp ((eFib i₂).symm j₂).2).2 hu2)
      subst hi
      exact ⟨rfl, (eFib i₁).symm.injective (Subtype.ext hEq)⟩
    · intro i
      rw [← hfib_biUnion i]
      ext u
      simp only [mem_biUnion, mem_univ, true_and, id_eq]
      exact ⟨fun ⟨j, hu⟩ ↦ ⟨Uc i j, ((eFib i).symm j).2, hu⟩,
        fun ⟨B, hB, huB⟩ ↦ ⟨eFib i ⟨B, hB⟩, by simpa [Uc] using huB⟩⟩
  let Acell : Fin t → Fin t' → Finset V := fun i j ↦ (Ucell i j).map emb
  have hAcell_sub_part : ∀ i j, Acell i j ⊆ part i := fun i j ↦ by
    rw [← hmap_partU i]
    exact map_subset_map.mpr (hUcell_sub_partU i j)
  have hAcell_bounds : ∀ i j, q ≤ #(Acell i j) ∧ #(Acell i j) ≤ q + 1 := fun i j ↦ by
    rw [card_map]
    exact hB_bounds (Ucell i j) (hUcell_mem_parts i j)
  have hAcell_disj : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
      Disjoint (Acell i₁ j₁) (Acell i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hne
    have hneU : Ucell i₁ j₁ ≠ Ucell i₂ j₂ := fun hEq ↦
      hne (Prod.ext (hUcell_inj hEq).1 (hUcell_inj hEq).2)
    have hdisjU := P.disjoint (hUcell_mem_parts i₁ j₁) (hUcell_mem_parts i₂ j₂) hneU
    rw [disjoint_left]
    intro v hv1 hv2
    rcases mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
    rcases mem_map.mp hv2 with ⟨u2, hu2, heq⟩
    have hu_eq : u2 = u1 := emb.injective heq
    subst hu_eq
    exact disjoint_left.mp hdisjU hu1 hu2
  have hAcell_cover : ∀ i : Fin t, Finset.univ.biUnion (Acell i) = part i := by
    intro i
    ext v
    simp only [Acell, mem_biUnion, mem_univ, true_and, mem_map]
    rw [← hmap_partU i, ← hUcell_cover i]
    simp only [mem_map, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨j, u, hu, hEq⟩ ↦ ⟨u, ⟨j, hu⟩, hEq⟩,
      fun ⟨u, ⟨j, hu⟩, hEq⟩ ↦ ⟨j, u, hu, hEq⟩⟩
  obtain ⟨W, hW_sub_Acell, hW_card⟩ :
      ∃ W : Fin t → Fin t' → Finset V,
        (∀ i j, W i j ⊆ Acell i j) ∧ (∀ i j, #(W i j) = q) := by
    have hexW : ∀ i j, ∃ W' : Finset V, W' ⊆ Acell i j ∧ #W' = q := fun i j ↦
      exists_subset_card_eq (hAcell_bounds i j).1
    exact ⟨fun i j ↦ (hexW i j).choose, fun i j ↦ (hexW i j).choose_spec.1,
      fun i j ↦ (hexW i j).choose_spec.2⟩
  let remSet : Fin t → Fin t' → Finset V := fun i j ↦ Acell i j \ W i j
  have hremSet_card : ∀ i j, #(remSet i j) ≤ 1 := by
    intro i j
    dsimp [remSet]
    rw [card_sdiff_of_subset (hW_sub_Acell i j), hW_card i j]
    have := (hAcell_bounds i j).2
    omega
  let W₀ : Finset V :=
    V₀ ∪ Finset.univ.biUnion fun i : Fin t ↦ Finset.univ.biUnion (remSet i)
  refine ⟨t', W₀, W, ht', hP_parts_le, ?_, ?_, ?_, ?_, ?_, ?_, subset_union_left, ?_, ?_⟩
  · intro i j
    rw [disjoint_union_left]
    refine ⟨(hdisj₀ i).mono_right ((hW_sub_Acell i j).trans (hAcell_sub_part i j)), ?_⟩
    rw [disjoint_biUnion_left]
    intro i' _
    rw [disjoint_biUnion_left]
    intro j' _
    by_cases heq_ij : (i', j') = (i, j)
    · rcases Prod.mk.inj heq_ij with ⟨rfl, rfl⟩
      exact sdiff_disjoint
    · exact (hAcell_disj i' j' i j heq_ij).mono sdiff_subset (hW_sub_Acell i j)
  · intro i₁ j₁ i₂ j₂ hne
    exact (hAcell_disj i₁ j₁ i₂ j₂ hne).mono (hW_sub_Acell i₁ j₁) (hW_sub_Acell i₂ j₂)
  · intro v
    rcases hcov v with hv | ⟨i, hvi⟩
    · exact Or.inl (mem_union_left _ hv)
    · rw [← hAcell_cover i, mem_biUnion] at hvi
      rcases hvi with ⟨j, _, hvA⟩
      by_cases hvW : v ∈ W i j
      · exact Or.inr ⟨i, j, hvW⟩
      · exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i,
          mem_biUnion.mpr ⟨j, mem_univ j, mem_sdiff.mpr ⟨hvA, hvW⟩⟩⟩))
  · intro i j
    exact (hW_sub_Acell i j).trans (hAcell_sub_part i j)
  · intro i v hvi
    rw [← hAcell_cover i, mem_biUnion] at hvi
    rcases hvi with ⟨j, _, hvA⟩
    by_cases hvW : v ∈ W i j
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, hvW⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i,
        mem_biUnion.mpr ⟨j, mem_univ j, mem_sdiff.mpr ⟨hvA, hvW⟩⟩⟩))
  · intro i₁ j₁ i₂ j₂
    rw [hW_card i₁ j₁, hW_card i₂ j₂]
  · have hsub_sdiff :
        W₀ \ V₀ ⊆ Finset.univ.biUnion fun i : Fin t ↦ Finset.univ.biUnion (remSet i) := by
      intro v hv
      rcases mem_sdiff.mp hv with ⟨hvW₀, hvV₀⟩
      rcases mem_union.mp hvW₀ with hv0 | hvrem
      · exact absurd hv0 hvV₀
      · exact hvrem
    calc
      #(W₀ \ V₀)
        ≤ #(Finset.univ.biUnion fun i : Fin t ↦ Finset.univ.biUnion (remSet i)) :=
          card_le_card hsub_sdiff
      _ ≤ ∑ i : Fin t, #(Finset.univ.biUnion (remSet i)) := card_biUnion_le
      _ ≤ ∑ i : Fin t, ∑ j : Fin t', #(remSet i j) :=
          sum_le_sum fun _ _ ↦ card_biUnion_le
      _ ≤ ∑ _i : Fin t, ∑ _j : Fin t', 1 :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hremSet_card i j
      _ = t * t' := by simp
  · have hbad_le_irreg : #(irregularQuadruples G W ε) ≤ #(S.irregularPairs ε_c P) := by
      refine card_le_card_of_injOn
        (fun p ↦ (Ucell p.1 p.2.2.1, Ucell p.2.1 p.2.2.2)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ hEq ↦ ?_)
      · rw [mem_coe] at hp ⊢
        rcases mem_irregularQuadruples_iff.mp hp with ⟨hi12, hnotreg⟩
        rw [S.mem_irregularPairs]
        refine ⟨hUcell_mem_parts p.1 p.2.2.1, hUcell_mem_parts p.2.1 p.2.2.2,
          fun hEq ↦ hi12 (hUcell_inj hEq).1, fun hSreg ↦ hnotreg fun r ↦ ?_⟩
        rw [hS_def] at hSreg
        have hdisjU : Disjoint (Ucell p.1 p.2.2.1) (Ucell p.2.1 p.2.2.2) :=
          (hdisj_partU hi12).mono (hUcell_sub_partU p.1 p.2.2.1)
            (hUcell_sub_partU p.2.1 p.2.2.2)
        have hAreg := isBipartiteEpsRegular_map_of_isRegularPair G s hdisjU hε_c.le hSreg r
        exact isBipartiteEpsRegular_of_subset_equipart (by positivity) h4ε_2h hq_pos
          (hW_sub_Acell p.1 p.2.2.1) (hW_sub_Acell p.2.1 p.2.2.2)
          (hW_card p.1 p.2.2.1) (hW_card p.2.1 p.2.2.2)
          (hAcell_bounds p.1 p.2.2.1).2 (hAcell_bounds p.2.1 p.2.2.2).2 hAreg
      · dsimp only at hEq
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        rcases hUcell_inj h1 with ⟨hi1, hj1⟩
        rcases hUcell_inj h2 with ⟨hi2, hj2⟩
        exact Prod.ext hi1 (Prod.ext hi2 (Prod.ext hj1 hj2))
    have hq_sq_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      positivity
    have hirreg_card_mul :
        (#(S.irregularPairs ε_c P) : ℝ) * (q : ℝ) ^ 2 ≤
          ∑ AB ∈ S.irregularPairs ε_c P, (#AB.1 * #AB.2 : ℝ) := by
      calc
        (#(S.irregularPairs ε_c P) : ℝ) * (q : ℝ) ^ 2
          = ∑ _AB ∈ S.irregularPairs ε_c P, (q : ℝ) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ AB ∈ S.irregularPairs ε_c P, (#AB.1 * #AB.2 : ℝ) := by
            refine sum_le_sum fun AB hAB ↦ ?_
            rcases S.mem_irregularPairs.mp hAB with ⟨hA, hB, _, _⟩
            have hAq : (q : ℝ) ≤ (#AB.1 : ℝ) := by exact_mod_cast (hB_bounds AB.1 hA).1
            have hBq : (q : ℝ) ≤ (#AB.2 : ℝ) := by exact_mod_cast (hB_bounds AB.2 hB).1
            have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
            rw [sq]
            exact mul_le_mul hAq hBq hq0 (hq0.trans hAq)
    have hU_le : (Fintype.card U : ℝ) ≤ 2 * ((t * t' : ℕ) : ℝ) * (q : ℝ) := by
      have hm_lt : m < t' * (q + 1) := by
        rw [hq_def]
        linarith [Nat.mod_lt m ht', Nat.div_add_mod m t']
      have hm_le : m ≤ 2 * t' * q := by
        have : t' * (q + 1) ≤ t' * (2 * q) := Nat.mul_le_mul_left t' (by omega)
        linarith
      have htm_le : t * m ≤ 2 * (t * t') * q := by
        calc
          t * m ≤ t * (2 * t' * q) := Nat.mul_le_mul_left t hm_le
          _ = 2 * (t * t') * q := by ring
      rw [hcard_U]
      exact_mod_cast htm_le
    have hU_sq_le :
        (Fintype.card U : ℝ) ^ 2 ≤ 4 * ((t * t' : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card U)]
    have hirreg_le : (#(S.irregularPairs ε_c P) : ℝ) ≤ ε * ((t * t' : ℕ) : ℝ) ^ 2 := by
      have hchain :
          (#(S.irregularPairs ε_c P) : ℝ) * (q : ℝ) ^ 2 ≤
            (4 * ε_c * ((t * t' : ℕ) : ℝ) ^ 2) * (q : ℝ) ^ 2 := by
        nlinarith [hirreg_card_mul, hirreg_sum, mul_le_mul_of_nonneg_left hU_sq_le hε_c.le]
      have h1 : (#(S.irregularPairs ε_c P) : ℝ) ≤ 4 * ε_c * ((t * t' : ℕ) : ℝ) ^ 2 :=
        le_of_mul_le_mul_right hchain hq_sq_pos
      exact h1.trans (mul_le_mul_of_nonneg_right h4ε_c (sq_nonneg _))
    exact (Nat.cast_le.mpr hbad_le_irreg).trans hirreg_le

/-- Multicolour Szemerédi regularity lemma refining an equipartitioned vertex family
`V = V₀ ⊔ V₁ ⊔ ⋯ ⊔ V_t` simultaneously for `h` graphs `G : Fin h → SimpleGraph V`. -/
theorem multicolor_graph_regularity {V : Type*} [Finite V] [DecidableEq V]
    {h t : ℕ} {ε : ℝ} (hh : 1 ≤ h) (ht : 1 ≤ t) (hε : 0 < ε)
    (G : Fin h → SimpleGraph V) (V₀ : Finset V) (part : Fin t → Finset V)
    (hdisj₀ : ∀ i : Fin t, Disjoint V₀ (part i))
    (hdisj : Pairwise fun i j : Fin t ↦ Disjoint (part i) (part j))
    (hcov : ∀ v : V, v ∈ V₀ ∨ ∃ i : Fin t, v ∈ part i)
    (heq : ∀ i j : Fin t, #(part i) = #(part j)) :
    ∃ (t' : ℕ) (W₀ : Finset V) (W : Fin t → Fin t' → Finset V),
      1 ≤ t' ∧
      t * t' < szrlBound ε h t ∧
      (∀ i j, Disjoint W₀ (W i j)) ∧
      (∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) → Disjoint (W i₁ j₁) (W i₂ j₂)) ∧
      (∀ v : V, v ∈ W₀ ∨ ∃ i j, v ∈ W i j) ∧
      (∀ i j, W i j ⊆ part i) ∧
      (∀ i, part i ⊆ W₀ ∪ Finset.univ.biUnion (W i)) ∧
      (∀ i₁ j₁ i₂ j₂, #(W i₁ j₁) = #(W i₂ j₂)) ∧
      V₀ ⊆ W₀ ∧
      #(W₀ \ V₀) ≤ t * t' ∧
      (#(irregularQuadruples G W ε) : ℝ) ≤ ε * ((t * t' : ℕ) : ℝ) ^ 2 := by
  classical
  let i₀ : Fin t := ⟨0, ht⟩
  let m : ℕ := #(part i₀)
  have hcard_part : ∀ i : Fin t, #(part i) = m := fun i ↦ heq i i₀
  let ε_c : ℝ := ε / (4 * (2 ^ h : ℝ))
  have h2h : (2 : ℝ) ≤ (2 ^ h : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hh : 2 ^ 1 ≤ 2 ^ h)
  have hε_c : 0 < ε_c := by dsimp [ε_c]; positivity
  obtain ⟨K_max, hK_def⟩ : ∃ K_max : ℕ,
      TauCeti.equitablePairColorRegularityBound ε_c t = K_max := ⟨_, rfl⟩
  by_cases hm0 : m = 0
  · have hpart_empty : ∀ i : Fin t, part i = ∅ := fun i ↦
      card_eq_zero.mp ((hcard_part i).trans hm0)
    refine ⟨1, V₀, fun _ _ ↦ ∅, le_rfl, ?_, fun _ _ ↦ disjoint_empty_right V₀,
      fun _ _ _ _ _ ↦ disjoint_empty_right ∅, ?_, ?_, ?_, fun _ _ _ _ ↦ rfl, Subset.rfl, by simp,
      ?_⟩
    · rw [Nat.mul_one]
      exact lt_szrlBound_self hε h t
    · intro v
      rcases hcov v with hv | ⟨i, hvi⟩
      · exact Or.inl hv
      · rw [hpart_empty i] at hvi
        exact absurd hvi (notMem_empty v)
    · intro i _
      rw [hpart_empty i]
    · intro i
      rw [hpart_empty i]
      exact empty_subset _
    · have hfilt_empty : irregularQuadruples G (fun _ : Fin t ↦ fun _ : Fin 1 ↦ (∅ : Finset V))
          ε = ∅ := by
        ext p
        simp only [mem_irregularQuadruples_iff, notMem_empty, iff_false, not_and, not_not]
        exact fun _ r ↦ isBipartiteEpsRegular_empty (G r) ε
      rw [hfilt_empty, card_empty, Nat.cast_zero]
      positivity
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    by_cases hm_small : m < K_max ^ 2
    · let ePart : ∀ i : Fin t, ↥(part i) ≃ Fin m := fun i ↦
        (part i).equivFin.trans (finCongr (hcard_part i))
      let W : Fin t → Fin m → Finset V := fun i j ↦ {((ePart i).symm j).1}
      refine ⟨m, V₀, W, hm_pos, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ ↦ by simp [W], Subset.rfl,
        by simp, ?_⟩
      · rw [szrlBound_def]
        change t * m < t * (TauCeti.equitablePairColorRegularityBound ε_c t) ^ 2 + 1
        rw [hK_def]
        have htm : t * m < t * K_max ^ 2 := Nat.mul_lt_mul_of_pos_left hm_small ht
        omega
      · intro i j
        rw [disjoint_singleton_right]
        exact fun hv ↦ disjoint_left.mp (hdisj₀ i) hv ((ePart i).symm j).2
      · intro i₁ j₁ i₂ j₂ hne
        simp only [W, disjoint_singleton]
        intro hval
        apply hne
        by_cases hi : i₁ = i₂
        · subst hi
          exact Prod.ext rfl ((ePart i₁).symm.injective (Subtype.ext hval))
        · exfalso
          exact disjoint_left.mp (hdisj hi) ((ePart i₁).symm j₁).2
            (hval ▸ ((ePart i₂).symm j₂).2)
      · intro v
        rcases hcov v with hv | ⟨i, hvi⟩
        · exact Or.inl hv
        · exact Or.inr ⟨i, ePart i ⟨v, hvi⟩, by simp [W]⟩
      · intro i j
        rw [singleton_subset_iff]
        exact ((ePart i).symm j).2
      · intro i v hvi
        exact mem_union_right V₀ (mem_biUnion.mpr ⟨ePart i ⟨v, hvi⟩, mem_univ _, by simp [W]⟩)
      · have hfilt_empty : irregularQuadruples G W ε = ∅ := by
          ext p
          simp only [mem_irregularQuadruples_iff, notMem_empty, iff_false, not_and, not_not]
          exact fun _ r ↦ isBipartiteEpsRegular_singleton (G r) _ _ hε.le
        rw [hfilt_empty, card_empty, Nat.cast_zero]
        positivity
    · have hm_large : K_max ^ 2 ≤ m := not_lt.mp hm_small
      have h4ε_2h : 4 * ((2 ^ h : ℝ) * ε_c) ≤ ε := by
        dsimp [ε_c]
        have hpos : (0 : ℝ) < (2 ^ h : ℝ) := by positivity
        field_simp
        exact le_rfl
      have h4ε_c : 4 * ε_c ≤ ε :=
        (by nlinarith [hε_c.le, h2h] : 4 * ε_c ≤ 4 * ((2 ^ h : ℝ) * ε_c)).trans h4ε_2h
      obtain ⟨t', W₀, W, ht', hle_K, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        multicolor_graph_regularity_large ht hε_c h4ε_2h h4ε_c G V₀ part hdisj₀ hdisj hcov
          hcard_part hK_def hm_large
      refine ⟨t', W₀, W, ht', ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rw [szrlBound_def]
      change t * t' < t * (TauCeti.equitablePairColorRegularityBound ε_c t) ^ 2 + 1
      rw [hK_def]
      have hK_le_tK2 : K_max ≤ t * K_max ^ 2 :=
        (by nlinarith : K_max ≤ K_max ^ 2).trans (Nat.le_mul_of_pos_left _ ht)
      have hle : t * t' ≤ t * K_max ^ 2 := hle_K.trans hK_le_tK2
      omega

end MulticolorRegularity

/-! ### 2. Step 2 Fine Partition Refinement and Regular Pair Set -/

section Step2Refinement

/-- Old-parent class index `π(idx) : Fin t` of a flattened fine class `idx : Fin (t * t')`. -/
def oldParent {t t' : ℕ} (idx : Fin (t * t')) : Fin t :=
  (finProdFinEquiv.symm idx).1

/-- Explicit formula for `oldParent idx`. -/
theorem oldParent_def {t t' : ℕ} (idx : Fin (t * t')) :
    oldParent idx = (finProdFinEquiv.symm idx).1 := by
  rfl

/-- Sub-index in `Fin t'` of a flattened fine class `idx : Fin (t * t')`. -/
def fineSubindex {t t' : ℕ} (idx : Fin (t * t')) : Fin t' :=
  (finProdFinEquiv.symm idx).2

/-- Explicit formula for `fineSubindex idx`. -/
theorem fineSubindex_def {t t' : ℕ} (idx : Fin (t * t')) :
    fineSubindex idx = (finProdFinEquiv.symm idx).2 := by
  rfl

/-- `oldParent` recovers the first coordinate under `finProdFinEquiv`. -/
@[simp] theorem oldParent_finProdFinEquiv {t t' : ℕ} (i : Fin t) (j : Fin t') :
    oldParent (finProdFinEquiv (i, j)) = i := by
  simp [oldParent_def]

/-- `fineSubindex` recovers the second coordinate under `finProdFinEquiv`. -/
@[simp] theorem fineSubindex_finProdFinEquiv {t t' : ℕ} (i : Fin t) (j : Fin t') :
    fineSubindex (finProdFinEquiv (i, j)) = j := by
  simp [fineSubindex_def]

/-- Flattening `(oldParent idx, fineSubindex idx)` recovers `idx`. -/
@[simp] theorem finProdFinEquiv_oldParent_fineSubindex {t t' : ℕ} (idx : Fin (t * t')) :
    finProdFinEquiv (oldParent idx, fineSubindex idx) = idx := by
  rw [oldParent_def, fineSubindex_def, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Two fine indices with equal `oldParent` and `fineSubindex` are equal. -/
theorem eq_of_oldParent_eq_of_fineSubindex_eq {t t' : ℕ} {u v : Fin (t * t')}
    (h₁ : oldParent u = oldParent v) (h₂ : fineSubindex u = fineSubindex v) :
    u = v := by
  rw [← finProdFinEquiv_oldParent_fineSubindex u, ← finProdFinEquiv_oldParent_fineSubindex v,
    h₁, h₂]

/-- Fine indices with distinct old parents are distinct. -/
theorem ne_of_oldParent_ne {t t' : ℕ} {u v : Fin (t * t')} (h : oldParent u ≠ oldParent v) :
    u ≠ v := fun huv ↦ h (congrArg oldParent huv)

/-- Complete bipartite graph `K[X, Y]` consisting of all edges with one endpoint in `X`, one
endpoint in `Y`, and distinct endpoints. -/
def bipartiteCrossGraph {V : Type*} (X Y : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `bipartiteCrossGraph X Y`. -/
@[simp] theorem bipartiteCrossGraph_adj {V : Type*} {X Y : Finset V} {x y : V} :
    (bipartiteCrossGraph X Y).Adj x y ↔
      x ≠ y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X)) := by
  rfl

/-- Symmetry of `bipartiteCrossGraph` in the two vertex sets. -/
theorem bipartiteCrossGraph_comm {V : Type*} (X Y : Finset V) :
    bipartiteCrossGraph X Y = bipartiteCrossGraph Y X := by
  ext x y
  simp [bipartiteCrossGraph_adj, or_comm]

/-- Induced `(t * t', ℓ')` fine partition `R` obtained from a `(t, ℓ')`-partition `Q` and a
refined vertex partition `(W₀, W)`: cross-parent pairs restrict `Q.pairGraph`, while same-parent
distinct fine pairs place `K[W_u, W_v]` in color `⟨0, hℓ'⟩` and `⊥` elsewhere. -/
def inducedFinePartition {V : Type*} {t t' ℓ' : ℕ} (Q : VertexPairPartition V t ℓ')
    (hℓ' : 1 ≤ ℓ') (W₀ : Finset V) (W : Fin t → Fin t' → Finset V) :
    VertexPairPartition V (t * t') ℓ' where
  V₀ := W₀
  part idx := W (oldParent idx) (fineSubindex idx)
  pairGraph u v α :=
    if u = v then ⊥
    else if oldParent u = oldParent v then
      if α = ⟨0, hℓ'⟩ then
        bipartiteCrossGraph (W (oldParent u) (fineSubindex u)) (W (oldParent v) (fineSubindex v))
      else ⊥
    else
      Q.pairGraph (oldParent u) (oldParent v) α ⊓
        bipartiteCrossGraph (W (oldParent u) (fineSubindex u)) (W (oldParent v) (fineSubindex v))

/-- Exceptional set of `inducedFinePartition`. -/
@[simp] theorem inducedFinePartition_V₀ {V : Type*} {t t' ℓ' : ℕ}
    (Q : VertexPairPartition V t ℓ') (hℓ' : 1 ≤ ℓ') (W₀ : Finset V)
    (W : Fin t → Fin t' → Finset V) :
    (inducedFinePartition Q hℓ' W₀ W).V₀ = W₀ := by
  rfl

/-- Vertex class `part idx` of `inducedFinePartition`. -/
@[simp] theorem inducedFinePartition_part {V : Type*} {t t' ℓ' : ℕ}
    (Q : VertexPairPartition V t ℓ') (hℓ' : 1 ≤ ℓ') (W₀ : Finset V)
    (W : Fin t → Fin t' → Finset V) (idx : Fin (t * t')) :
    (inducedFinePartition Q hℓ' W₀ W).part idx = W (oldParent idx) (fineSubindex idx) := by
  rfl

/-- Diagonal pair graph of `inducedFinePartition` is `⊥`. -/
@[simp] theorem inducedFinePartition_pairGraph_self {V : Type*} {t t' ℓ' : ℕ}
    (Q : VertexPairPartition V t ℓ') (hℓ' : 1 ≤ ℓ') (W₀ : Finset V)
    (W : Fin t → Fin t' → Finset V) (u : Fin (t * t')) (α : Fin ℓ') :
    (inducedFinePartition Q hℓ' W₀ W).pairGraph u u α = ⊥ := by
  simp [inducedFinePartition]

/-- Cross-parent pair graph of `inducedFinePartition`. -/
theorem inducedFinePartition_pairGraph_of_oldParent_ne {V : Type*} {t t' ℓ' : ℕ}
    (Q : VertexPairPartition V t ℓ') (hℓ' : 1 ≤ ℓ') (W₀ : Finset V)
    (W : Fin t → Fin t' → Finset V) {u v : Fin (t * t')} (huv : oldParent u ≠ oldParent v)
    (α : Fin ℓ') :
    (inducedFinePartition Q hℓ' W₀ W).pairGraph u v α =
      Q.pairGraph (oldParent u) (oldParent v) α ⊓
        bipartiteCrossGraph (W (oldParent u) (fineSubindex u))
          (W (oldParent v) (fineSubindex v)) := by
  have hne : u ≠ v := ne_of_oldParent_ne huv
  simp [inducedFinePartition, hne, huv]

/-- Same-parent distinct-class pair graph of `inducedFinePartition`. -/
theorem inducedFinePartition_pairGraph_of_oldParent_eq {V : Type*} {t t' ℓ' : ℕ}
    (Q : VertexPairPartition V t ℓ') (hℓ' : 1 ≤ ℓ') (W₀ : Finset V)
    (W : Fin t → Fin t' → Finset V) {u v : Fin (t * t')} (hne : u ≠ v)
    (hpar : oldParent u = oldParent v) (α : Fin ℓ') :
    (inducedFinePartition Q hℓ' W₀ W).pairGraph u v α =
      if α = ⟨0, hℓ'⟩ then
        bipartiteCrossGraph (W (oldParent u) (fineSubindex u))
          (W (oldParent v) (fineSubindex v))
      else ⊥ := by
  simp [inducedFinePartition, hne, hpar]

/-- Cross-parent edge family `{E(R^{uv}_α) : oldParent u ≠ oldParent v, α ∈ [ℓ']}`. -/
def crossParentEdgeFamily {V : Type*} {t t' ℓ' : ℕ}
    (R : VertexPairPartition V (t * t') ℓ') : Set (Set (Sym2 V)) :=
  {E | ∃ (u v : Fin (t * t')) (α : Fin ℓ'),
    oldParent u ≠ oldParent v ∧ E = (R.pairGraph u v α).edgeSet}

/-- Membership characterization for `crossParentEdgeFamily R`. -/
@[simp] theorem mem_crossParentEdgeFamily_iff {V : Type*} {t t' ℓ' : ℕ}
    {R : VertexPairPartition V (t * t') ℓ'} {E : Set (Sym2 V)} :
    E ∈ crossParentEdgeFamily R ↔
      ∃ (u v : Fin (t * t')) (α : Fin ℓ'),
        oldParent u ≠ oldParent v ∧ E = (R.pairGraph u v α).edgeSet := by
  rfl

/-- Set `reg₂(R)` of ordered cross-parent fine class pairs `(u, v)` whose induced bipartite graphs
`R.pairGraph u v α` are `ε'`-regular for all `α : Fin ℓ'`. -/
noncomputable def reg2Pairs {V : Type*} {t t' ℓ' : ℕ}
    (R : VertexPairPartition V (t * t') ℓ') (ε' : ℝ) :
    Finset (Fin (t * t') × Fin (t * t')) := by
  classical
  exact Finset.univ.filter fun uv ↦
    oldParent uv.1 ≠ oldParent uv.2 ∧
      ∀ α : Fin ℓ',
        IsBipartiteEpsRegular (R.pairGraph uv.1 uv.2 α) (R.part uv.1) (R.part uv.2) ε'

/-- Membership characterization for `reg2Pairs R ε'`. -/
@[simp] theorem mem_reg2Pairs_iff {V : Type*} {t t' ℓ' : ℕ}
    {R : VertexPairPartition V (t * t') ℓ'} {ε' : ℝ}
    {uv : Fin (t * t') × Fin (t * t')} :
    uv ∈ reg2Pairs R ε' ↔
      oldParent uv.1 ≠ oldParent uv.2 ∧
        ∀ α : Fin ℓ',
          IsBipartiteEpsRegular (R.pairGraph uv.1 uv.2 α) (R.part uv.1) (R.part uv.2) ε' := by
  classical
  simp [reg2Pairs]

/-- Tuple membership characterization for `reg2Pairs R ε'`. -/
theorem mk_mem_reg2Pairs_iff {V : Type*} {t t' ℓ' : ℕ}
    {R : VertexPairPartition V (t * t') ℓ'} {ε' : ℝ}
    {u v : Fin (t * t')} :
    (u, v) ∈ reg2Pairs R ε' ↔
      oldParent u ≠ oldParent v ∧
        ∀ α : Fin ℓ', IsBipartiteEpsRegular (R.pairGraph u v α) (R.part u) (R.part v) ε' :=
  mem_reg2Pairs_iff

/-- Every pair `(u, v) ∈ reg2Pairs R ε'` consists of distinct fine indices `u ≠ v`. -/
theorem ne_of_mem_reg2Pairs {V : Type*} {t t' ℓ' : ℕ}
    {R : VertexPairPartition V (t * t') ℓ'} {ε' : ℝ}
    {uv : Fin (t * t') × Fin (t * t')} (h : uv ∈ reg2Pairs R ε') :
    uv.1 ≠ uv.2 :=
  ne_of_oldParent_ne (mem_reg2Pairs_iff.mp h).1

/-- Symmetry of `reg2Pairs` whenever `R.pairGraph` is symmetric in the two class indices. -/
theorem swap_mem_reg2Pairs_iff {V : Type*} {t t' ℓ' : ℕ}
    {R : VertexPairPartition V (t * t') ℓ'} {ε' : ℝ}
    (hsym : ∀ (u v : Fin (t * t')) (α : Fin ℓ'), R.pairGraph u v α = R.pairGraph v u α)
    (u v : Fin (t * t')) :
    (v, u) ∈ reg2Pairs R ε' ↔ (u, v) ∈ reg2Pairs R ε' := by
  simp only [mk_mem_reg2Pairs_iff]
  refine ⟨fun ⟨hne, hreg⟩ ↦ ⟨hne.symm, fun α ↦ ?_⟩, fun ⟨hne, hreg⟩ ↦ ⟨hne.symm, fun α ↦ ?_⟩⟩
  · rw [hsym u v α]
    exact (hreg α).symm
  · rw [hsym v u α]
    exact (hreg α).symm

/-- `inducedFinePartition Q hℓ' W₀ W` is a `(τ₁, t * t', ℓ')`-partition whenever `(W₀, W)` is an
equitable vertex refinement of `(Q.V₀, Q.part)` with `0 < τ₁` and `#W₀ ≤ τ₁ * |V|`. -/
theorem isPairPartition_inducedFinePartition {V : Type*} [Fintype V] {t t' ℓ' : ℕ} {τ τ₁ : ℝ}
    {Q : VertexPairPartition V t ℓ'} (hQ : IsPairPartition τ Q) (hℓ' : 1 ≤ ℓ')
    (ht' : 1 ≤ t') {W₀ : Finset V} {W : Fin t → Fin t' → Finset V}
    (hdisjW₀ : ∀ i j, Disjoint W₀ (W i j))
    (hdisjW : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) → Disjoint (W i₁ j₁) (W i₂ j₂))
    (hcovW : ∀ x : V, x ∈ W₀ ∨ ∃ i j, x ∈ W i j)
    (hsubW : ∀ i j, W i j ⊆ Q.part i)
    (heqW : ∀ i₁ j₁ i₂ j₂, #(W i₁ j₁) = #(W i₂ j₂))
    (hτ₁ : 0 < τ₁)
    (hW₀_le : (#W₀ : ℝ) ≤ τ₁ * (Fintype.card V : ℝ)) :
    IsPairPartition τ₁ (inducedFinePartition Q hℓ' W₀ W) := by
  rcases isPairPartition_iff.mp hQ with
    ⟨_, ht, _, _, _, _, _, _, hQsym, _, hQdisj, hQcov⟩
  let R := inducedFinePartition Q hℓ' W₀ W
  refine isPairPartition_iff.mpr ⟨hτ₁, Nat.mul_pos ht ht', hℓ', ?_, ?_, ?_, hW₀_le, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro idx
    exact hdisjW₀ (oldParent idx) (fineSubindex idx)
  · intro u v huv
    refine hdisjW (oldParent u) (fineSubindex u) (oldParent v) (fineSubindex v) fun hEq ↦ huv ?_
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact eq_of_oldParent_eq_of_fineSubindex_eq h1 h2
  · intro x
    rcases hcovW x with hx0 | ⟨i, j, hxW⟩
    · exact Or.inl hx0
    · refine Or.inr ⟨finProdFinEquiv (i, j), ?_⟩
      simpa [R, inducedFinePartition] using hxW
  · intro u v
    exact heqW (oldParent u) (fineSubindex u) (oldParent v) (fineSubindex v)
  · intro u v α
    by_cases huv : u = v
    · subst huv
      rfl
    · by_cases hpar : oldParent u = oldParent v
      · rw [inducedFinePartition_pairGraph_of_oldParent_eq Q hℓ' W₀ W huv hpar α,
          inducedFinePartition_pairGraph_of_oldParent_eq Q hℓ' W₀ W (Ne.symm huv) hpar.symm α]
        split_ifs
        · exact bipartiteCrossGraph_comm _ _
        · rfl
      · rw [inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W hpar α,
          inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W (Ne.symm hpar) α,
          hQsym (oldParent u) (oldParent v) α, bipartiteCrossGraph_comm]
  · intro u v huv α x y hadj
    by_cases hpar : oldParent u = oldParent v
    · rw [inducedFinePartition_pairGraph_of_oldParent_eq Q hℓ' W₀ W huv hpar α] at hadj
      split_ifs at hadj
      · exact hadj.2
      · exact False.elim hadj
    · rw [inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W hpar α] at hadj
      exact hadj.2.2
  · intro u v huv α β hαβ
    by_cases hpar : oldParent u = oldParent v
    · rw [inducedFinePartition_pairGraph_of_oldParent_eq Q hℓ' W₀ W huv hpar α,
        inducedFinePartition_pairGraph_of_oldParent_eq Q hℓ' W₀ W huv hpar β]
      by_cases hα0 : α = ⟨0, hℓ'⟩
      · have hβ0 : β ≠ ⟨0, hℓ'⟩ := fun hβ ↦ hαβ (hα0.trans hβ.symm)
        simp [hα0, hβ0]
      · simp [hα0]
    · rw [inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W hpar α,
        inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W hpar β]
      exact (hQdisj (oldParent u) (oldParent v) hpar hαβ).mono inf_le_left inf_le_left
  · intro u v huv x hx y hy
    have hdisj_uv : Disjoint (R.part u) (R.part v) := by
      refine hdisjW (oldParent u) (fineSubindex u) (oldParent v) (fineSubindex v) fun hEq ↦ huv ?_
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact eq_of_oldParent_eq_of_fineSubindex_eq h1 h2
    have hxy_ne : x ≠ y := fun heq ↦ disjoint_left.mp hdisj_uv hx (heq ▸ hy)
    by_cases hpar : oldParent u = oldParent v
    · refine ⟨⟨0, hℓ'⟩, ?_⟩
      rw [inducedFinePartition_pairGraph_of_oldParent_eq Q hℓ' W₀ W huv hpar ⟨0, hℓ'⟩]
      simp only [↓reduceIte, bipartiteCrossGraph_adj]
      exact ⟨hxy_ne, Or.inl ⟨hx, hy⟩⟩
    · rcases hQcov (oldParent u) (oldParent v) hpar x
        (hsubW (oldParent u) (fineSubindex u) hx) y
        (hsubW (oldParent v) (fineSubindex v) hy) with ⟨α, hα⟩
      refine ⟨α, ?_⟩
      rw [inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W hpar α, SimpleGraph.inf_adj,
        bipartiteCrossGraph_adj]
      exact ⟨hα, hxy_ne, Or.inl ⟨hx, hy⟩⟩

private theorem card_lt_pairs_fin (t : ℕ) :
    #((Finset.univ : Finset (Fin t × Fin t)).filter fun p ↦ p.1 < p.2) = t.choose 2 := by
  have hcard : #((Finset.univ : Finset (Fin t)).powersetCard 2) = t.choose 2 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hcard]
  refine card_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    (fun s hs ↦ ?_)
  · have hlt : p.1 < p.2 := (mem_filter.mp hp).2
    rw [mem_powersetCard]
    exact ⟨subset_univ _, card_pair hlt.ne⟩
  · have hlt₁ : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
    have hlt₂ : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
    have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) := hEq ▸ mem_insert_self p₁.1 {p₁.2}
    have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin t)) :=
      hEq ▸ mem_insert_of_mem (mem_singleton_self p₁.2)
    have hp₁_mem : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin t)) :=
      hEq.symm ▸ mem_insert_self p₂.1 {p₂.2}
    rcases mem_insert.mp hm₁ with h1 | h1
    · rcases mem_insert.mp hm₂ with h2 | h2
      · exfalso
        exact hlt₁.ne (h1.trans h2.symm)
      · exact Prod.ext h1 (mem_singleton.mp h2)
    · have h1' := mem_singleton.mp h1
      rcases mem_insert.mp hp₁_mem with h3 | h3
      · exfalso
        omega
      · have h3' := mem_singleton.mp h3
        exfalso
        omega
  · rcases card_eq_two.mp (mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
    · refine ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, ?_⟩
      rw [pair_comm]

private theorem isBipartiteEpsRegular_inducedFinePartition_iff {V : Type*} {t t' ℓ' : ℕ}
    (Q : VertexPairPartition V t ℓ') (hℓ' : 1 ≤ ℓ') (W₀ : Finset V)
    (W : Fin t → Fin t' → Finset V) {u v : Fin (t * t')} (huv : oldParent u ≠ oldParent v)
    (α : Fin ℓ') (ε' : ℝ) :
    IsBipartiteEpsRegular ((inducedFinePartition Q hℓ' W₀ W).pairGraph u v α)
        ((inducedFinePartition Q hℓ' W₀ W).part u)
        ((inducedFinePartition Q hℓ' W₀ W).part v) ε' ↔
      IsBipartiteEpsRegular (Q.pairGraph (oldParent u) (oldParent v) α)
        (W (oldParent u) (fineSubindex u))
        (W (oldParent v) (fineSubindex v)) ε' := by
  classical
  have hcount_eq :
      ∀ X' ⊆ W (oldParent u) (fineSubindex u), ∀ Y' ⊆ W (oldParent v) (fineSubindex v),
        bipEdgeCount ((inducedFinePartition Q hℓ' W₀ W).pairGraph u v α) X' Y' =
          bipEdgeCount (Q.pairGraph (oldParent u) (oldParent v) α) X' Y' := by
    intro X' hX' Y' hY'
    rw [inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W huv α, bipEdgeCount_def,
      bipEdgeCount_def]
    congr 1
    ext p
    simp only [mem_filter, mem_product, SimpleGraph.inf_adj, bipartiteCrossGraph_adj]
    exact ⟨fun ⟨hp, hadj, _⟩ ↦ ⟨hp, hadj⟩, fun ⟨⟨hx, hy⟩, hadj⟩ ↦
      ⟨⟨hx, hy⟩, hadj, (Q.pairGraph (oldParent u) (oldParent v) α).ne_of_adj hadj,
        Or.inl ⟨hX' hx, hY' hy⟩⟩⟩
  simp only [isBipartiteEpsRegular_iff, isBipartiteRegular_iff, inducedFinePartition_part]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun X' hX' ↦ forall₂_congr fun Y' hY' ↦ ?_
  rw [hcount_eq X' hX' Y' hY']

/-- Core Step 2 graph-regularization refinement of a `(τ, t, ℓ')`-partition `Q`, prior to bounding
the exceptional set `W₀` against `δ / 2 ^ ℓ * |V|`. -/
theorem step2_refinement_core {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ' : ℕ} {τ ε' : ℝ}
    {Q : VertexPairPartition V t ℓ'} (hQ : IsPairPartition τ Q) (hε' : 0 < ε') :
    ∃ (t' : ℕ) (W₀ : Finset V) (W : Fin t → Fin t' → Finset V),
      let R := inducedFinePartition Q (isPairPartition_iff.mp hQ).2.2.1 W₀ W
      1 ≤ t' ∧
      t * t' < szrlBound ε' (t.choose 2 * ℓ') t ∧
      (∀ i j, Disjoint W₀ (W i j)) ∧
      (∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) → Disjoint (W i₁ j₁) (W i₂ j₂)) ∧
      (∀ x : V, x ∈ W₀ ∨ ∃ i j, x ∈ W i j) ∧
      (∀ i j, W i j ⊆ Q.part i) ∧
      (∀ i, Q.part i ⊆ W₀ ∪ Finset.univ.biUnion (W i)) ∧
      (∀ i₁ j₁ i₂ j₂, #(W i₁ j₁) = #(W i₂ j₂)) ∧
      Q.V₀ ⊆ W₀ ∧
      #(W₀ \ Q.V₀) ≤ t * t' ∧
      (∀ u v : Fin (t * t'), oldParent u ≠ oldParent v → ∀ α : Fin ℓ',
        R.pairGraph u v α ≤ Q.pairGraph (oldParent u) (oldParent v) α) ∧
      (∀ u v : Fin (t * t'), oldParent u ≠ oldParent v → ∀ α : Fin ℓ',
        ∀ x ∈ R.part u, ∀ y ∈ R.part v,
          (R.pairGraph u v α).Adj x y ↔
            (Q.pairGraph (oldParent u) (oldParent v) α).Adj x y) ∧
      IsFinerThan (crossParentEdgeFamily R) Q.pairEdgeFamily ∧
      (#(Finset.univ.filter fun uv : Fin (t * t') × Fin (t * t') ↦
          oldParent uv.1 ≠ oldParent uv.2 ∧ uv ∉ reg2Pairs R ε') : ℝ) ≤
        ε' * ((t * t' : ℕ) : ℝ) ^ 2 := by
  classical
  rcases isPairPartition_iff.mp hQ with
    ⟨_, ht, hℓ', hQdisj₀, hQdisj, hQcovV, _, hQeq, hQsym, _, _, _⟩
  by_cases ht2 : 2 ≤ t
  · -- Main case `2 ≤ t`: `1 ≤ t.choose 2 * ℓ'`
    have hchoose_pos : 1 ≤ t.choose 2 := by
      have h2le : (2 : ℕ).choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 ht2
      simpa using h2le
    let h : ℕ := t.choose 2 * ℓ'
    have hh : 1 ≤ h := Nat.mul_pos hchoose_pos hℓ'
    let ltPairs : Finset (Fin t × Fin t) :=
      (Finset.univ : Finset (Fin t × Fin t)).filter fun p ↦ p.1 < p.2
    let idxSet : Finset ((Fin t × Fin t) × Fin ℓ') := ltPairs ×ˢ (Finset.univ : Finset (Fin ℓ'))
    have hcard_idxSet : #idxSet = h := by
      dsimp [idxSet, h]
      rw [card_product, card_lt_pairs_fin t, card_univ, Fintype.card_fin]
    let eIdx : Fin h ≃ ↥idxSet := (idxSet.equivFin.trans (finCongr hcard_idxSet)).symm
    let G : Fin h → SimpleGraph V := fun r ↦
      Q.pairGraph (eIdx r).1.1.1 (eIdx r).1.1.2 (eIdx r).1.2
    obtain ⟨t', W₀, W, ht', hbound, hdisjW₀, hdisjW, hcovW, hsubW, hpart_cov, heqW, hV₀W₀,
      hsdiff_le, hirreg⟩ :=
      multicolor_graph_regularity hh ht hε' G Q.V₀ Q.part hQdisj₀ hQdisj hQcovV hQeq
    let R := inducedFinePartition Q hℓ' W₀ W
    refine ⟨t', W₀, W, ht', hbound, hdisjW₀, hdisjW, hcovW, hsubW, hpart_cov, heqW, hV₀W₀,
      hsdiff_le, ?_, ?_, ?_, ?_⟩
    · intro u v huv α
      change R.pairGraph u v α ≤ Q.pairGraph (oldParent u) (oldParent v) α
      rw [inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W huv α]
      exact inf_le_left
    · intro u v huv α x hx y hy
      change (R.pairGraph u v α).Adj x y ↔ (Q.pairGraph (oldParent u) (oldParent v) α).Adj x y
      rw [inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W huv α, SimpleGraph.inf_adj,
        bipartiteCrossGraph_adj]
      exact ⟨fun h ↦ h.1, fun hadj ↦
        ⟨hadj, (Q.pairGraph (oldParent u) (oldParent v) α).ne_of_adj hadj, Or.inl ⟨hx, hy⟩⟩⟩
    · rw [isFinerThan_iff]
      rintro E ⟨u, v, α, huv, rfl⟩
      refine ⟨(Q.pairGraph (oldParent u) (oldParent v) α).edgeSet,
        VertexPairPartition.mem_pairEdgeFamily_iff.mpr
          ⟨oldParent u, oldParent v, α, huv, rfl⟩, ?_⟩
      rw [SimpleGraph.edgeSet_subset_edgeSet,
        inducedFinePartition_pairGraph_of_oldParent_ne Q hℓ' W₀ W huv α]
      exact inf_le_left
    · let badUV := Finset.univ.filter fun uv : Fin (t * t') × Fin (t * t') ↦
        oldParent uv.1 ≠ oldParent uv.2 ∧ uv ∉ reg2Pairs R ε'
      have hcard_le : #badUV ≤ #(irregularQuadruples G W ε') := by
        refine card_le_card_of_injOn
          (fun uv ↦ (oldParent uv.1, oldParent uv.2, fineSubindex uv.1, fineSubindex uv.2))
          (fun uv huv_mem ↦ ?_) (fun uv₁ _ uv₂ _ hEq ↦ ?_)
        · rw [mem_coe] at huv_mem ⊢
          rcases mem_filter.mp huv_mem with ⟨_, hpar_ne, hnot_reg2⟩
          refine mem_irregularQuadruples_iff.mpr ⟨hpar_ne, fun hall ↦ hnot_reg2 ?_⟩
          refine mem_reg2Pairs_iff.mpr ⟨hpar_ne, fun α ↦ ?_⟩
          rw [isBipartiteEpsRegular_inducedFinePartition_iff Q hℓ' W₀ W hpar_ne α ε']
          rcases lt_or_gt_of_ne hpar_ne with hlt | hgt
          · let x : ↥idxSet := ⟨((oldParent uv.1, oldParent uv.2), α),
              mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩, mem_univ α⟩⟩
            have hr := hall (eIdx.symm x)
            have hGr : G (eIdx.symm x) = Q.pairGraph (oldParent uv.1) (oldParent uv.2) α := by
              simp [G, x]
            rwa [hGr] at hr
          · let x : ↥idxSet := ⟨((oldParent uv.2, oldParent uv.1), α),
              mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hgt⟩, mem_univ α⟩⟩
            have hr := hall (eIdx.symm x)
            have hGr : G (eIdx.symm x) = Q.pairGraph (oldParent uv.1) (oldParent uv.2) α := by
              simp only [G, Equiv.apply_symm_apply, x]
              exact hQsym (oldParent uv.2) (oldParent uv.1) α
            rwa [hGr] at hr
        · dsimp only at hEq
          rcases Prod.mk.inj hEq with ⟨h1, hEq'⟩
          rcases Prod.mk.inj hEq' with ⟨h2, hEq''⟩
          rcases Prod.mk.inj hEq'' with ⟨h3, h4⟩
          exact Prod.ext (eq_of_oldParent_eq_of_fineSubindex_eq h1 h3)
            (eq_of_oldParent_eq_of_fineSubindex_eq h2 h4)
      exact (Nat.cast_le.mpr hcard_le).trans hirreg
  · -- Degenerate case `t = 1`
    have ht1 : t = 1 := by omega
    let W : Fin t → Fin 1 → Finset V := fun i _ ↦ Q.part i
    let R := inducedFinePartition Q hℓ' Q.V₀ W
    refine ⟨1, Q.V₀, W, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Subset.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_one]
      exact lt_szrlBound_self hε' (t.choose 2 * ℓ') t
    · intro i _
      exact hQdisj₀ i
    · intro i₁ j₁ i₂ j₂ hne
      have hj : j₁ = j₂ := Subsingleton.elim j₁ j₂
      have hi : i₁ ≠ i₂ := fun hi ↦ hne (Prod.ext hi hj)
      exact hQdisj hi
    · intro x
      rcases hQcovV x with hx0 | ⟨i, hxi⟩
      · exact Or.inl hx0
      · exact Or.inr ⟨i, 0, hxi⟩
    · intro _ _
      exact Subset.rfl
    · intro i x hxi
      exact mem_union_right _ (mem_biUnion.mpr ⟨0, mem_univ 0, hxi⟩)
    · intro i₁ _ i₂ _
      exact hQeq i₁ i₂
    · simp
    · intro u v huv
      exfalso
      apply huv
      omega
    · intro u v huv
      exfalso
      apply huv
      omega
    · rw [isFinerThan_iff]
      rintro E ⟨u, v, _, huv, _⟩
      exfalso
      apply huv
      omega
    · have hfilt_empty :
          (Finset.univ.filter fun uv : Fin (t * 1) × Fin (t * 1) ↦
            oldParent uv.1 ≠ oldParent uv.2 ∧ uv ∉ reg2Pairs R ε') = ∅ := by
        ext uv
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro huv
        exfalso
        apply huv
        omega
      rw [hfilt_empty, card_empty, Nat.cast_zero]
      positivity

/-- Step 2 simultaneous graph-regularization refinement producing the `(τ + δ / 2 ^ ℓ, t * t', ℓ')`
fine partition `R` and regular pair set `reg2Pairs R ε'` when
`szrlBound ε' (t.choose 2 * ℓ') t ≤ (δ / 2 ^ ℓ) * |V|`. -/
theorem step2_refinement {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ' ℓ : ℕ} {τ δ ε' : ℝ}
    {Q : VertexPairPartition V t ℓ'} (hQ : IsPairPartition τ Q)
    (hε' : 0 < ε') (hδ : 0 ≤ δ)
    (hN : (szrlBound ε' (t.choose 2 * ℓ') t : ℝ) ≤
      (δ / (2 : ℝ) ^ ℓ) * (Fintype.card V : ℝ)) :
    ∃ (t' : ℕ) (W₀ : Finset V) (W : Fin t → Fin t' → Finset V)
      (R : VertexPairPartition V (t * t') ℓ'),
      1 ≤ t' ∧
      t * t' < szrlBound ε' (t.choose 2 * ℓ') t ∧
      R.V₀ = W₀ ∧
      (∀ idx : Fin (t * t'), R.part idx = W (oldParent idx) (fineSubindex idx)) ∧
      (∀ i : Fin t, ∀ j : Fin t', W i j ⊆ Q.part i) ∧
      (∀ u : Fin (t * t'), R.part u ⊆ Q.part (oldParent u)) ∧
      (∀ i : Fin t, Q.part i ⊆ W₀ ∪ Finset.univ.biUnion (W i)) ∧
      Q.V₀ ⊆ W₀ ∧
      #(W₀ \ Q.V₀) ≤ t * t' ∧
      (#W₀ : ℝ) ≤ (τ + δ / (2 : ℝ) ^ ℓ) * (Fintype.card V : ℝ) ∧
      IsPairPartition (τ + δ / (2 : ℝ) ^ ℓ) R ∧
      (∀ u v : Fin (t * t'), oldParent u ≠ oldParent v → ∀ α : Fin ℓ',
        R.pairGraph u v α ≤ Q.pairGraph (oldParent u) (oldParent v) α) ∧
      (∀ u v : Fin (t * t'), oldParent u ≠ oldParent v → ∀ α : Fin ℓ',
        ∀ x ∈ R.part u, ∀ y ∈ R.part v,
          (R.pairGraph u v α).Adj x y ↔
            (Q.pairGraph (oldParent u) (oldParent v) α).Adj x y) ∧
      IsFinerThan (crossParentEdgeFamily R) Q.pairEdgeFamily ∧
      (#(Finset.univ.filter fun uv : Fin (t * t') × Fin (t * t') ↦
          oldParent uv.1 ≠ oldParent uv.2 ∧ uv ∉ reg2Pairs R ε') : ℝ) ≤
        ε' * ((t * t' : ℕ) : ℝ) ^ 2 := by
  obtain ⟨t', W₀, W, ht', hbound, hdisjW₀, hdisjW, hcovW, hsubW, hpart_cov, heqW, hV₀W₀,
    hsdiff_le, hpair_le, hpair_adj, hfiner, hirreg⟩ := step2_refinement_core hQ hε'
  let hℓ' := (isPairPartition_iff.mp hQ).2.2.1
  let R := inducedFinePartition Q hℓ' W₀ W
  have hτ_pos : 0 < τ := (isPairPartition_iff.mp hQ).1
  have hV₀_le : (#Q.V₀ : ℝ) ≤ τ * (Fintype.card V : ℝ) :=
    (isPairPartition_iff.mp hQ).2.2.2.2.2.2.1
  have hτ₁_pos : 0 < τ + δ / (2 : ℝ) ^ ℓ := by
    have : 0 ≤ δ / (2 : ℝ) ^ ℓ := by positivity
    linarith
  have hW₀_eq : #(W₀ \ Q.V₀) + #Q.V₀ = #W₀ := card_sdiff_add_card_eq_card hV₀W₀
  have hW₀_le : (#W₀ : ℝ) ≤ (τ + δ / (2 : ℝ) ^ ℓ) * (Fintype.card V : ℝ) := by
    have hnat : #W₀ ≤ #Q.V₀ + t * t' := by omega
    have hcast : (#W₀ : ℝ) ≤ (#Q.V₀ : ℝ) + ((t * t' : ℕ) : ℝ) := by exact_mod_cast hnat
    have ht1_le : ((t * t' : ℕ) : ℝ) ≤ (szrlBound ε' (t.choose 2 * ℓ') t : ℝ) := by
      exact_mod_cast hbound.le
    linarith
  have hR_part : IsPairPartition (τ + δ / (2 : ℝ) ^ ℓ) R :=
    isPairPartition_inducedFinePartition hQ hℓ' ht' hdisjW₀ hdisjW hcovW hsubW heqW hτ₁_pos hW₀_le
  refine ⟨t', W₀, W, R, ht', hbound, rfl, fun _ ↦ rfl, hsubW,
    fun u ↦ hsubW (oldParent u) (fineSubindex u), hpart_cov, hV₀W₀, hsdiff_le, hW₀_le, hR_part,
    hpair_le, hpair_adj, hfiner, hirreg⟩

end Step2Refinement

end Papers.arxiv_2608_24740
