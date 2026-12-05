module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SecureDomination
public import Papers.arxiv_2610_28222.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Terminal-Clique Invariants and Local Security Inequalities

This file defines the Section 2 terminal-clique invariants for a vertex subset
$D \subseteq V(S_k^{m+1})$ and establishes the local necessary and sufficient conditions for
secure domination, together with the half-order lower bound on $\gamma_s(G)$.

## Main declarations

- **Section 2 invariants**: `cliqueCount`, `freeCliques`, `adjFreeCount`, `outUnselectedSet`,
  `outUnselectedCount`, `cliqueCapacity`, `minOccBridgeSet`, `minOccBridgeCount`, `cliqueExcess`,
  `totalExcess`, together with `_def` and `@[simp]` membership APIs.
- **Partition and counting lemmas**: `sum_cliqueCount_eq_card`,
  `sum_cliqueCount_sdiff_freeCliques`, `outUnselectedCount_le_cliqueCount`,
  `adjFreeCount_le_outUnselectedCount_of_isDominatingSet`.
- **Necessary conditions**: `lem_empty`, `lem_minocc`, `lem_minmin`, `lem_capacity`, `lem_excess`.
- **Sufficient conditions and half-order bound**: `prop_suff_high`, `prop_suff_low`, `lem_half`.

## Source correspondence

`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`, Section 2):
- Section 2 invariants (`s_u`, `\mathcal{E}`, `e_u`, `b_u`, `c_u`, `t_u`, `x_u`, `\Delta`):
  `cliqueCount`, `freeCliques`, `adjFreeCount`, `outUnselectedSet`, `outUnselectedCount`,
  `cliqueCapacity`, `minOccBridgeSet`, `minOccBridgeCount`, `cliqueExcess`, `totalExcess`.
- `\label{lem:empty}`: `lem_empty`.
- `\label{lem:minocc}`: `lem_minocc`.
- `\label{lem:minmin}`: `lem_minmin`.
- `\label{lem:capacity}`: `lem_capacity`.
- `\label{lem:excess}`: `lem_excess`.
- `\label{prop:suff-high}`: `prop_suff_high`.
- `\label{prop:suff-low}`: `prop_suff_low`.
- `\label{lem:half}`: `lem_half`.


All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Section 2 Invariants and Membership API -/

/-- Number $s_u = |D \cap Q_u|$ of selected vertices in the terminal clique `Q_u`. -/
def cliqueCount (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) : ℕ :=
  (D ∩ terminalClique k m u).card

theorem cliqueCount_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) :
    cliqueCount k m D u = (D ∩ terminalClique k m u).card := by
  unfold cliqueCount; rfl

theorem cliqueCount_le_k (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) :
    cliqueCount k m D u ≤ k := by
  rw [cliqueCount_def]
  exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (terminalClique_card k m u)

/-- Set $\mathcal{E}$ of indices `u` whose terminal clique `Q_u` is disjoint from `D`. -/
def freeCliques (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) : Finset (Fin m → Fin k) :=
  Finset.univ.filter fun u ↦ cliqueCount k m D u = 0

theorem freeCliques_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) :
    freeCliques k m D = Finset.univ.filter fun u ↦ cliqueCount k m D u = 0 := by
  unfold freeCliques; rfl

@[simp]
theorem mem_freeCliques (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) :
    u ∈ freeCliques k m D ↔ cliqueCount k m D u = 0 := by
  simp [freeCliques]

theorem not_mem_of_mem_freeCliques {k m : ℕ} {D : Finset (Fin (m + 1) → Fin k)}
    {u : Fin m → Fin k} (hu : u ∈ freeCliques k m D) {x : Fin (m + 1) → Fin k}
    (hx : x ∈ terminalClique k m u) : x ∉ D := by
  rw [mem_freeCliques, cliqueCount_def, Finset.card_eq_zero] at hu
  intro hxD
  have hmem : x ∈ D ∩ terminalClique k m u := Finset.mem_inter.mpr ⟨hxD, hx⟩
  rw [hu] at hmem
  exact Finset.notMem_empty x hmem

theorem exists_mem_inter_of_not_mem_freeCliques {k m : ℕ} {D : Finset (Fin (m + 1) → Fin k)}
    {u : Fin m → Fin k} (hu : u ∉ freeCliques k m D) :
    (D ∩ terminalClique k m u).Nonempty := by
  rw [mem_freeCliques, cliqueCount_def, Finset.card_eq_zero] at hu
  exact Finset.nonempty_iff_ne_empty.mpr hu

/-- Number $e_u = |N_H(u) \cap \mathcal{E}|$ of $D$-free terminal cliques adjacent to `Q_u`. -/
def adjFreeCount (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) : ℕ :=
  ((sierpinskiGraph k m).neighborFinset u ∩ freeCliques k m D).card

theorem adjFreeCount_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) :
    adjFreeCount k m D u =
      ((sierpinskiGraph k m).neighborFinset u ∩ freeCliques k m D).card := by
  unfold adjFreeCount; rfl

/-- Set $B_u$ of vertices in $D \cap Q_u$ whose unique outside neighbor is not in `D`. -/
noncomputable def outUnselectedSet (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) : Finset (Fin (m + 1) → Fin k) := by
  classical
  exact (D ∩ terminalClique k m u).filter fun x ↦
    ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D

theorem outUnselectedSet_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k)
    [DecidablePred fun x ↦ ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D] :
    outUnselectedSet k m D u =
      (D ∩ terminalClique k m u).filter fun x ↦
        ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D := by
  classical
  ext x
  simp [outUnselectedSet]

@[simp]
theorem mem_outUnselectedSet (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) (x : Fin (m + 1) → Fin k) :
    x ∈ outUnselectedSet k m D u ↔
      x ∈ D ∧ x ∈ terminalClique k m u ∧
        ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D := by
  classical
  simp [outUnselectedSet, and_assoc]

/-- Cardinality $b_u = |B_u|$ of selected vertices in `Q_u` with unselected outside neighbor. -/
noncomputable def outUnselectedCount (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) : ℕ :=
  (outUnselectedSet k m D u).card

theorem outUnselectedCount_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) :
    outUnselectedCount k m D u = (outUnselectedSet k m D u).card := by
  unfold outUnselectedCount; rfl

/-- Capacity $c_u = 2 s_u - k - b_u$ of the terminal clique `Q_u`. -/
noncomputable def cliqueCapacity (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) : ℤ :=
  2 * (cliqueCount k m D u : ℤ) - (k : ℤ) - (outUnselectedCount k m D u : ℤ)

theorem cliqueCapacity_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) :
    cliqueCapacity k m D u =
      2 * (cliqueCount k m D u : ℤ) - (k : ℤ) - (outUnselectedCount k m D u : ℤ) := by
  unfold cliqueCapacity; rfl

/-- Neighbors `v` of `u` in $S_k^m$ with $s_v = r$ and both bridging endpoints in `D`. -/
noncomputable def minOccBridgeSet (k m r : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) : Finset (Fin m → Fin k) :=
  let N := (sierpinskiGraph k m).neighborFinset u
  by classical
  exact N.filter fun v ↦
    cliqueCount k m D v = r ∧
      ∃ huv : (sierpinskiGraph k m).Adj u v,
        bridgeEndpoint huv ∈ D ∧ bridgeEndpoint huv.symm ∈ D

theorem minOccBridgeSet_def (k m r : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k)
    [DecidablePred fun v ↦ cliqueCount k m D v = r ∧
      ∃ huv : (sierpinskiGraph k m).Adj u v,
        bridgeEndpoint huv ∈ D ∧ bridgeEndpoint huv.symm ∈ D] :
    minOccBridgeSet k m r D u =
      ((sierpinskiGraph k m).neighborFinset u).filter fun v ↦
        cliqueCount k m D v = r ∧
          ∃ huv : (sierpinskiGraph k m).Adj u v,
            bridgeEndpoint huv ∈ D ∧ bridgeEndpoint huv.symm ∈ D := by
  classical
  ext v
  simp only [minOccBridgeSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

@[simp]
theorem mem_minOccBridgeSet (k m r : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u v : Fin m → Fin k) :
    v ∈ minOccBridgeSet k m r D u ↔
      cliqueCount k m D v = r ∧
        ∃ huv : (sierpinskiGraph k m).Adj u v,
          bridgeEndpoint huv ∈ D ∧ bridgeEndpoint huv.symm ∈ D := by
  classical
  simp only [minOccBridgeSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨_, hr, hbr⟩ ↦ ⟨hr, hbr⟩, fun ⟨hr, huv, hbr⟩ ↦ ⟨huv, hr, huv, hbr⟩⟩

/-- Count $t_u$ of neighbors `v` of `u` with $s_v = r$ and both bridging endpoints in `D`. -/
noncomputable def minOccBridgeCount (k m r : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) : ℕ :=
  (minOccBridgeSet k m r D u).card

theorem minOccBridgeCount_def (k m r : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) :
    minOccBridgeCount k m r D u = (minOccBridgeSet k m r D u).card := by
  unfold minOccBridgeCount; rfl

/-- Excess $x_u = 2 s_u - k - e_u$ of the terminal clique `Q_u`. -/
def cliqueExcess (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) : ℤ :=
  2 * (cliqueCount k m D u : ℤ) - (k : ℤ) - (adjFreeCount k m D u : ℤ)

theorem cliqueExcess_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) (u : Fin m → Fin k) :
    cliqueExcess k m D u =
      2 * (cliqueCount k m D u : ℤ) - (k : ℤ) - (adjFreeCount k m D u : ℤ) := by
  unfold cliqueExcess; rfl

/-- Total excess $\Delta = 2 |D| - k^{m+1}$ of `D` in $S_k^{m+1}$. -/
def totalExcess (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) : ℤ :=
  2 * (D.card : ℤ) - (k : ℤ) ^ (m + 1)

theorem totalExcess_def (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) :
    totalExcess k m D = 2 * (D.card : ℤ) - (k : ℤ) ^ (m + 1) := by
  unfold totalExcess; rfl

/-! ### 2. Partition and Counting Lemmas -/

/-- Summing `cliqueCount k m D u` over all terminal cliques gives `D.card`. -/
theorem sum_cliqueCount_eq_card (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) :
    ∑ u : Fin m → Fin k, cliqueCount k m D u = D.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.init) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [cliqueCount_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, mem_terminalClique_iff]

/-- Summing `cliqueCount k m D u` over non-$D$-free terminal cliques gives `D.card`. -/
theorem sum_cliqueCount_sdiff_freeCliques (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k)) :
    ∑ u ∈ Finset.univ \ freeCliques k m D, cliqueCount k m D u = D.card := by
  have hpart := Finset.sum_sdiff (f := fun u ↦ cliqueCount k m D u)
    (Finset.subset_univ (freeCliques k m D))
  have hzero : ∑ u ∈ freeCliques k m D, cliqueCount k m D u = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    exact (mem_freeCliques k m D u).mp hu
  rw [hzero, add_zero] at hpart
  exact hpart.trans (sum_cliqueCount_eq_card k m D)

theorem outUnselectedCount_le_cliqueCount (k m : ℕ) (D : Finset (Fin (m + 1) → Fin k))
    (u : Fin m → Fin k) :
    outUnselectedCount k m D u ≤ cliqueCount k m D u := by
  rw [outUnselectedCount_def, cliqueCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [mem_outUnselectedSet] at hx
  exact Finset.mem_inter.mpr ⟨hx.1, hx.2.1⟩

private theorem bridgeEndpoint_mem_of_adj_freeClique {k m : ℕ}
    {D : Finset (Fin (m + 1) → Fin k)}
    (hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)))
    {u v : Fin m → Fin k} (hv : v ∈ freeCliques k m D)
    (huv : (sierpinskiGraph k m).Adj u v) :
    bridgeEndpoint huv ∈ D := by
  set y := bridgeEndpoint huv.symm
  have hyQ : y ∈ terminalClique k m v := bridgeEndpoint_mem huv.symm
  have hyD : y ∉ D := not_mem_of_mem_freeCliques hv hyQ
  obtain ⟨z, hzD, hyz⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom y hyD
  have hzQ : z ∉ terminalClique k m v :=
    fun hzmem ↦ not_mem_of_mem_freeCliques hv hzmem (Finset.mem_coe.mp hzD)
  have hxQ : bridgeEndpoint huv ∉ terminalClique k m v := by
    rw [mem_terminalClique_iff, init_bridgeEndpoint]
    exact huv.ne
  have hinit_y : Fin.init y = v := init_bridgeEndpoint huv.symm
  have hxeq : bridgeEndpoint huv = z :=
    adj_not_mem_terminalClique_unique (by simpa [hinit_y] using hxQ)
      (bridgeEndpoint_adj_swap huv).symm (by simpa [hinit_y] using hzQ) hyz
  exact hxeq ▸ Finset.mem_coe.mp hzD

private theorem bridgeEndpoint_mem_outUnselectedSet_of_adj_freeClique {k m : ℕ}
    {D : Finset (Fin (m + 1) → Fin k)}
    (hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)))
    {u v : Fin m → Fin k} (hv : v ∈ freeCliques k m D)
    (huv : (sierpinskiGraph k m).Adj u v) :
    bridgeEndpoint huv ∈ outUnselectedSet k m D u := by
  have hxD : bridgeEndpoint huv ∈ D := bridgeEndpoint_mem_of_adj_freeClique hdom hv huv
  have hxQ : bridgeEndpoint huv ∈ terminalClique k m u := bridgeEndpoint_mem huv
  have hyQ : bridgeEndpoint huv.symm ∉ terminalClique k m (Fin.init (bridgeEndpoint huv)) := by
    rw [init_bridgeEndpoint, mem_terminalClique_iff, init_bridgeEndpoint]
    exact huv.ne'
  have hx_nonext : ¬ IsExtremeVertex k (m + 1) (bridgeEndpoint huv) :=
    (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique _).mpr
      ⟨bridgeEndpoint huv.symm, hyQ, bridgeEndpoint_adj_swap huv⟩
  have hout : outNeighbor hx_nonext = bridgeEndpoint huv.symm :=
    (eq_outNeighbor_of_adj hx_nonext hyQ (bridgeEndpoint_adj_swap huv)).symm
  have houtD : outNeighbor hx_nonext ∉ D := by
    rw [hout]
    exact not_mem_of_mem_freeCliques hv (bridgeEndpoint_mem huv.symm)
  exact (mem_outUnselectedSet k m D u (bridgeEndpoint huv)).mpr
    ⟨hxD, hxQ, hx_nonext, houtD⟩

theorem adjFreeCount_le_outUnselectedCount_of_isDominatingSet {k m : ℕ}
    {D : Finset (Fin (m + 1) → Fin k)}
    (hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)))
    (u : Fin m → Fin k) :
    adjFreeCount k m D u ≤ outUnselectedCount k m D u := by
  classical
  by_cases hk : 0 < k
  · rw [adjFreeCount_def, outUnselectedCount_def]
    let f : (Fin m → Fin k) → (Fin (m + 1) → Fin k) := fun v ↦
      if huv : (sierpinskiGraph k m).Adj u v then bridgeEndpoint huv else fun _ ↦ ⟨0, hk⟩
    have hf_eq : ∀ {v} (huv : (sierpinskiGraph k m).Adj u v), f v = bridgeEndpoint huv :=
      fun huv ↦ dite_eq_left huv
    have hmaps : ∀ v ∈ (sierpinskiGraph k m).neighborFinset u ∩ freeCliques k m D,
        f v ∈ outUnselectedSet k m D u := by
      intro v hv
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
      rw [hf_eq hv.1]
      exact bridgeEndpoint_mem_outUnselectedSet_of_adj_freeClique hdom hv.2 hv.1
    have hinj : Set.InjOn f
        (((sierpinskiGraph k m).neighborFinset u ∩ freeCliques k m D : Finset _) : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
      rw [hf_eq hv₁.1, hf_eq hv₂.1] at heq
      exact bridgeEndpoint_inj_right hv₁.1 hv₂.1 heq
    exact Finset.card_le_card_of_injOn f hmaps hinj
  · have hempty : (sierpinskiGraph k m).neighborFinset u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [SimpleGraph.mem_neighborFinset, sierpinskiGraph_adj_iff] at hv
      obtain ⟨h, -⟩ := hv
      exact absurd (Fin.pos (u h)) hk
    rw [adjFreeCount_def, hempty, Finset.empty_inter, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 3. Local Necessary Conditions -/

/-- Lemma `lem:empty`: properties of $D$-free terminal cliques when `D` is dominating. -/
theorem lem_empty {k m : ℕ} (hm : 1 ≤ m) {D : Finset (Fin (m + 1) → Fin k)}
    (hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k))) :
    (sierpinskiGraph k m).IsIndepSet (freeCliques k m D : Set (Fin m → Fin k)) ∧
      (∀ u ∈ freeCliques k m D, ¬ IsExtremeVertex k m u) ∧
      (∀ {u v : Fin m → Fin k}, v ∈ freeCliques k m D →
        ∀ huv : (sierpinskiGraph k m).Adj u v, bridgeEndpoint huv ∈ D) ∧
      ∑ u ∈ Finset.univ \ freeCliques k m D, adjFreeCount k m D u =
        k * (freeCliques k m D).card := by
  have hind : (sierpinskiGraph k m).IsIndepSet (freeCliques k m D : Set (Fin m → Fin k)) := by
    intro u hu v hv _ huv
    have hmemD := bridgeEndpoint_mem_of_adj_freeClique hdom (Finset.mem_coe.mp hv) huv
    exact not_mem_of_mem_freeCliques (Finset.mem_coe.mp hu) (bridgeEndpoint_mem huv) hmemD
  have hnonext : ∀ u ∈ freeCliques k m D, ¬ IsExtremeVertex k m u := by
    intro u hu hex
    obtain ⟨i, rfl⟩ := (isExtremeVertex_iff k m u).mp hex
    set x := extremeVertex k (m + 1) i
    have hxQ : x ∈ terminalClique k m (extremeVertex k m i) := by
      rw [mem_terminalClique_iff, init_extremeVertex]
    have hxD : x ∉ D := not_mem_of_mem_freeCliques hu hxQ
    obtain ⟨y, hyD, hxy⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom x hxD
    have hyQ : y ∈ terminalClique k m (extremeVertex k m i) :=
      eq_extremeVertex_init_of_adj_extremeVertex hxy
    exact not_mem_of_mem_freeCliques hu hyQ (Finset.mem_coe.mp hyD)
  have hbr : ∀ {u v : Fin m → Fin k}, v ∈ freeCliques k m D →
      ∀ huv : (sierpinskiGraph k m).Adj u v, bridgeEndpoint huv ∈ D :=
    fun hv huv ↦ bridgeEndpoint_mem_of_adj_freeClique hdom hv huv
  refine ⟨hind, hnonext, hbr, ?_⟩
  have hleft : ∑ u ∈ Finset.univ \ freeCliques k m D, adjFreeCount k m D u =
      ∑ u ∈ Finset.univ \ freeCliques k m D, ∑ v ∈ freeCliques k m D,
        if (sierpinskiGraph k m).Adj u v then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [adjFreeCount_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [SimpleGraph.mem_neighborFinset]
  rw [hleft, Finset.sum_comm]
  have hright : ∀ v ∈ freeCliques k m D,
      (∑ u ∈ Finset.univ \ freeCliques k m D,
        if (sierpinskiGraph k m).Adj u v then 1 else 0) = k := by
    intro v hv
    have hsub : (sierpinskiGraph k m).neighborFinset v ⊆ Finset.univ \ freeCliques k m D := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ u, fun hu_free ↦ ?_⟩
      exact hind (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hu_free) hu.ne hu
    have hfilt : (Finset.univ \ freeCliques k m D).filter
        (fun u ↦ (sierpinskiGraph k m).Adj u v) = (sierpinskiGraph k m).neighborFinset v := by
      ext u
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨_, huv⟩ ↦ huv.symm, fun hvu ↦ ⟨hsub ((SimpleGraph.mem_neighborFinset _ _ _).mpr
        hvu), hvu.symm⟩⟩
    rw [← Finset.card_filter, hfilt, SimpleGraph.card_neighborFinset_eq_degree,
      degree_of_not_isExtremeVertex hm (hnonext v hv)]
  rw [Finset.sum_congr rfl hright, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem card_closedNeighbor_of_mem_terminalClique {k m : ℕ}
    {D : Finset (Fin (m + 1) → Fin k)} {u : Fin m → Fin k}
    (hsec : (sierpinskiGraph k (m + 1)).IsSecureSet (D : Set (Fin (m + 1) → Fin k)))
    {x : Fin (m + 1) → Fin k} (hxD : x ∈ D) (hxQ : x ∈ terminalClique k m u) :
    (k : ℤ) - (cliqueCount k m D u : ℤ) ≤
      (cliqueCount k m D u : ℤ) +
        (if ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∈ D then 1 else 0) -
        (if ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D then 1 else 0) := by
  classical
  set G := sierpinskiGraph k (m + 1)
  have hcond := ((G.isSecureSet_coe_iff_finsetClosedNeighborFinset D).mp hsec).2
    {x} (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hxD)
  have hinit : Fin.init x = u := (mem_terminalClique_iff k m u x).mp hxQ
  have hsubQ : terminalClique k m u ⊆ G.finsetClosedNeighborFinset {x} := by
    intro y hy
    rw [G.mem_finsetClosedNeighborFinset]
    by_cases hyx : y = x
    · exact Or.inl (Finset.mem_singleton.mpr hyx)
    · exact Or.inr ⟨x, Finset.mem_singleton_self x,
        terminalClique_isClique k m u hxQ hy (Ne.symm hyx)⟩
  have hle_k : cliqueCount k m D u ≤ k := cliqueCount_le_k k m D u
  have hQsdiff : (terminalClique k m u \ D).card = k - cliqueCount k m D u := by
    have hsum := Finset.card_sdiff_add_card_inter (terminalClique k m u) D
    rw [terminalClique_card, Finset.inter_comm, ← cliqueCount_def] at hsum
    omega
  by_cases hex : IsExtremeVertex k (m + 1) x
  · have hN_eq : G.finsetClosedNeighborFinset {x} = terminalClique k m u := by
      refine Finset.Subset.antisymm (fun y hy ↦ ?_) hsubQ
      rw [G.mem_finsetClosedNeighborFinset] at hy
      rcases hy with hy | ⟨a, ha, hay⟩
      · exact (Finset.mem_singleton.mp hy) ▸ hxQ
      · rw [Finset.mem_singleton] at ha
        subst a
        obtain ⟨i, rfl⟩ := (isExtremeVertex_iff k (m + 1) x).mp hex
        have hiu : extremeVertex k m i = u := by simpa [init_extremeVertex] using hinit
        exact hiu ▸ eq_extremeVertex_init_of_adj_extremeVertex hay
    rw [hN_eq, Finset.inter_comm, ← cliqueCount_def, hQsdiff] at hcond
    have hnot : ¬ ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∈ D := by
      rintro ⟨h, -⟩; exact h hex
    have hnot2 : ¬ ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D := by
      rintro ⟨h, -⟩; exact h hex
    simp only [hnot, ↓reduceIte, hnot2]
    omega
  · have houtQ : outNeighbor hex ∉ terminalClique k m u := by
      simpa [hinit] using outNeighbor_not_mem_terminalClique hex
    have hN_eq :
        G.finsetClosedNeighborFinset {x} = insert (outNeighbor hex) (terminalClique k m u) := by
      ext y
      rw [G.mem_finsetClosedNeighborFinset, Finset.mem_insert]
      constructor
      · rintro (hy | ⟨a, ha, hay⟩)
        · exact Or.inr ((Finset.mem_singleton.mp hy) ▸ hxQ)
        · rw [Finset.mem_singleton] at ha
          subst a
          by_cases hyQ : y ∈ terminalClique k m u
          · exact Or.inr hyQ
          · exact Or.inl (eq_outNeighbor_of_adj hex (by simpa [hinit] using hyQ) hay)
      · rintro (rfl | hyQ)
        · exact Or.inr ⟨x, Finset.mem_singleton_self x, adj_outNeighbor hex⟩
        · exact (G.mem_finsetClosedNeighborFinset _ _).mp (hsubQ hyQ)
    rw [hN_eq] at hcond
    by_cases houtD : outNeighbor hex ∈ D
    · have h1 : (insert (outNeighbor hex) (terminalClique k m u) \ D) =
          terminalClique k m u \ D := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyD⟩ ↦ ⟨hy.resolve_left (fun heq ↦ hyD (heq ▸ houtD)), hyD⟩,
          fun ⟨hy, hyD⟩ ↦ ⟨Or.inr hy, hyD⟩⟩
      have h2 : (insert (outNeighbor hex) (terminalClique k m u) ∩ D) =
          insert (outNeighbor hex) (D ∩ terminalClique k m u) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyD⟩ ↦ hy.imp id fun h ↦ ⟨hyD, h⟩,
          fun hy ↦ hy.elim (fun h ↦ ⟨Or.inl h, h ▸ houtD⟩) fun ⟨hyD, h⟩ ↦ ⟨Or.inr h, hyD⟩⟩
      rw [h1, h2, hQsdiff, Finset.card_insert_of_notMem
        (fun h ↦ houtQ (Finset.mem_inter.mp h).2), ← cliqueCount_def] at hcond
      have hex1 : ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∈ D := ⟨hex, houtD⟩
      have hex2 : ¬ ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D := by
        rintro ⟨_, h⟩; exact h houtD
      simp only [hex1, ↓reduceIte, hex2]
      omega
    · have h1 : (insert (outNeighbor hex) (terminalClique k m u) \ D) =
          insert (outNeighbor hex) (terminalClique k m u \ D) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyD⟩ ↦ hy.imp id fun h ↦ ⟨h, hyD⟩,
          fun hy ↦ hy.elim (fun h ↦ ⟨Or.inl h, h ▸ houtD⟩) fun ⟨h, hyD⟩ ↦ ⟨Or.inr h, hyD⟩⟩
      have h2 : (insert (outNeighbor hex) (terminalClique k m u) ∩ D) =
          D ∩ terminalClique k m u := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hy, hyD⟩ ↦ ⟨hyD, hy.resolve_left fun h ↦ houtD (h ▸ hyD)⟩,
          fun ⟨hyD, h⟩ ↦ ⟨Or.inr h, hyD⟩⟩
      rw [h1, h2, Finset.card_insert_of_notMem (fun h ↦ houtQ (Finset.mem_sdiff.mp h).1),
        hQsdiff, ← cliqueCount_def] at hcond
      have hex1 : ¬ ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∈ D := by
        rintro ⟨_, h⟩; exact houtD h
      have hex2 : ∃ hx : ¬ IsExtremeVertex k (m + 1) x, outNeighbor hx ∉ D := ⟨hex, houtD⟩
      simp only [hex1, ↓reduceIte, hex2]
      omega

/-- Lemma `lem:minocc`: lower bound $s_u \ge r$ and structure of minimum-occupancy cliques. -/
theorem lem_minocc {k m r : ℕ} (hm : 1 ≤ m) (hk : k = 2 * r + 1)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hsec : (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k))) :
    (∀ u ∉ freeCliques k m D, r ≤ cliqueCount k m D u) ∧
      (∀ u ∉ freeCliques k m D, cliqueCount k m D u = r →
        adjFreeCount k m D u = 0 ∧
        (∀ x ∈ D ∩ terminalClique k m u, ¬ IsExtremeVertex k (m + 1) x) ∧
        (∀ x ∈ D ∩ terminalClique k m u,
          ∃ y ∈ D \ terminalClique k m u, (sierpinskiGraph k (m + 1)).Adj x y)) := by
  obtain ⟨hsecS, hdom⟩ := ((sierpinskiGraph k (m + 1)).isSecureDominatingSet_iff _).mp hsec
  have hge : ∀ u ∉ freeCliques k m D, r ≤ cliqueCount k m D u := by
    intro u hu
    obtain ⟨x, hx⟩ := exists_mem_inter_of_not_mem_freeCliques hu
    rw [Finset.mem_inter] at hx
    have hineq := card_closedNeighbor_of_mem_terminalClique hsecS hx.1 hx.2
    split_ifs at hineq <;> omega
  refine ⟨hge, fun u hu hsu ↦ ?_⟩
  have hnonext : ∀ x ∈ D ∩ terminalClique k m u, ¬ IsExtremeVertex k (m + 1) x := by
    intro x hx hex
    rw [Finset.mem_inter] at hx
    have hineq := card_closedNeighbor_of_mem_terminalClique hsecS hx.1 hx.2
    have hnot1 : ¬ ∃ h : ¬ IsExtremeVertex k (m + 1) x, outNeighbor h ∈ D :=
      fun ⟨h, _⟩ ↦ h hex
    have hnot2 : ¬ ∃ h : ¬ IsExtremeVertex k (m + 1) x, outNeighbor h ∉ D :=
      fun ⟨h, _⟩ ↦ h hex
    simp only [hnot1, hnot2, ↓reduceIte] at hineq
    omega
  have hnbr : ∀ x ∈ D ∩ terminalClique k m u,
      ∃ y ∈ D \ terminalClique k m u, (sierpinskiGraph k (m + 1)).Adj x y := by
    intro x hx
    have hne := hnonext x hx
    rw [Finset.mem_inter] at hx
    have hineq := card_closedNeighbor_of_mem_terminalClique hsecS hx.1 hx.2
    have houtD : outNeighbor hne ∈ D := by
      by_contra hnot
      have hex1 : ¬ ∃ h : ¬ IsExtremeVertex k (m + 1) x, outNeighbor h ∈ D :=
        fun ⟨_, hD⟩ ↦ hnot hD
      have hex2 : ∃ h : ¬ IsExtremeVertex k (m + 1) x, outNeighbor h ∉ D := ⟨hne, hnot⟩
      simp only [hex1, hex2, ↓reduceIte] at hineq
      omega
    refine ⟨outNeighbor hne, Finset.mem_sdiff.mpr ⟨houtD, ?_⟩, adj_outNeighbor hne⟩
    have hinit : Fin.init x = u := (mem_terminalClique_iff k m u x).mp hx.2
    simpa [hinit] using outNeighbor_not_mem_terminalClique hne
  refine ⟨?_, hnonext, hnbr⟩
  by_contra hpos
  rw [adjFreeCount_def, Finset.card_eq_zero] at hpos
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hpos
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
  have hxD : bridgeEndpoint hv.1 ∈ D := (lem_empty hm hdom).2.2.1 hv.2 hv.1
  obtain ⟨y, hy, hxy⟩ := hnbr (bridgeEndpoint hv.1)
    (Finset.mem_inter.mpr ⟨hxD, bridgeEndpoint_mem hv.1⟩)
  rw [Finset.mem_sdiff] at hy
  have hbrQ : bridgeEndpoint hv.1.symm ∉ terminalClique k m u := by
    rw [mem_terminalClique_iff, init_bridgeEndpoint]
    exact hv.1.ne'
  have hinit : Fin.init (bridgeEndpoint hv.1) = u := init_bridgeEndpoint hv.1
  have hy_eq : y = bridgeEndpoint hv.1.symm :=
    adj_not_mem_terminalClique_unique (by simpa [hinit] using hy.2) hxy
      (by simpa [hinit] using hbrQ) (bridgeEndpoint_adj_swap hv.1)
  exact not_mem_of_mem_freeCliques hv.2 (bridgeEndpoint_mem hv.1.symm) (hy_eq ▸ hy.1)

/-- Lemma `lem:minmin`: adjacent minimum-occupancy cliques cannot both have selected bridge ends. -/
theorem lem_minmin {k m r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hsec : (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)))
    {u v : Fin m → Fin k} (huv : (sierpinskiGraph k m).Adj u v)
    (hsu : cliqueCount k m D u = r) (hsv : cliqueCount k m D v = r) :
    bridgeEndpoint huv ∉ D ∨ bridgeEndpoint huv.symm ∉ D := by
  by_contra hboth
  rw [not_or, not_not, not_not] at hboth
  set G := sierpinskiGraph k (m + 1)
  obtain ⟨hsecS, -⟩ := (G.isSecureDominatingSet_iff _).mp hsec
  set x := bridgeEndpoint huv
  set y := bridgeEndpoint huv.symm
  set X : Finset (Fin (m + 1) → Fin k) := {x, y}
  have hXne : X.Nonempty := ⟨x, Finset.mem_insert_self x {y}⟩
  have hXD : X ⊆ D := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hboth.1
    · exact (Finset.mem_singleton.mp hz) ▸ hboth.2
  have hcond := ((G.isSecureSet_coe_iff_finsetClosedNeighborFinset D).mp hsecS).2 X hXne hXD
  have hN_eq : G.finsetClosedNeighborFinset X = terminalClique k m u ∪ terminalClique k m v := by
    ext z
    rw [G.mem_finsetClosedNeighborFinset, Finset.mem_union]
    constructor
    · rintro (hz | ⟨a, ha, haz⟩)
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Or.inl (bridgeEndpoint_mem huv)
        · exact Or.inr ((Finset.mem_singleton.mp hz) ▸ bridgeEndpoint_mem huv.symm)
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · by_cases hzQ : z ∈ terminalClique k m u
          · exact Or.inl hzQ
          · have hyQ : y ∉ terminalClique k m u := by
              rw [mem_terminalClique_iff, init_bridgeEndpoint]
              exact huv.ne'
            have hinit : Fin.init x = u := init_bridgeEndpoint huv
            rw [← hinit] at hzQ hyQ
            have hzy := adj_not_mem_terminalClique_unique hzQ haz hyQ
              (bridgeEndpoint_adj_swap huv)
            exact Or.inr (hzy ▸ bridgeEndpoint_mem huv.symm)
        · obtain rfl := Finset.mem_singleton.mp ha
          by_cases hzQ : z ∈ terminalClique k m v
          · exact Or.inr hzQ
          · have hxQ : x ∉ terminalClique k m v := by
              rw [mem_terminalClique_iff, init_bridgeEndpoint]
              exact huv.ne
            have hinit : Fin.init y = v := init_bridgeEndpoint huv.symm
            rw [← hinit] at hzQ hxQ
            have hzx := adj_not_mem_terminalClique_unique hzQ haz hxQ
              (bridgeEndpoint_adj_swap huv).symm
            exact Or.inl (hzx ▸ bridgeEndpoint_mem huv)
    · rintro (hz | hz)
      · by_cases hzx : z = x
        · exact Or.inl (hzx ▸ Finset.mem_insert_self x {y})
        · exact Or.inr ⟨x, Finset.mem_insert_self x {y},
            terminalClique_isClique k m u (bridgeEndpoint_mem huv) hz (Ne.symm hzx)⟩
      · by_cases hzy : z = y
        · exact Or.inl (hzy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        · exact Or.inr ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y),
            terminalClique_isClique k m v (bridgeEndpoint_mem huv.symm) hz (Ne.symm hzy)⟩
  have hdisj : Disjoint (terminalClique k m u) (terminalClique k m v) :=
    terminalClique_disjoint huv.ne
  rw [hN_eq, Finset.union_sdiff_distrib, Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset),
    Finset.card_union_of_disjoint
      (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)] at hcond
  have hsdu : (terminalClique k m u \ D).card = k - r := by
    have h := Finset.card_sdiff_add_card_inter (terminalClique k m u) D
    rw [terminalClique_card, Finset.inter_comm, ← cliqueCount_def, hsu] at h
    omega
  have hsdv : (terminalClique k m v \ D).card = k - r := by
    have h := Finset.card_sdiff_add_card_inter (terminalClique k m v) D
    rw [terminalClique_card, Finset.inter_comm, ← cliqueCount_def, hsv] at h
    omega
  rw [hsdu, hsdv, Finset.inter_comm (terminalClique k m u) D, ← cliqueCount_def, hsu,
    Finset.inter_comm (terminalClique k m v) D, ← cliqueCount_def, hsv] at hcond
  omega

private theorem lem_capacity_aux {k m r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hsec : (sierpinskiGraph k (m + 1)).IsSecureSet (D : Set (Fin (m + 1) → Fin k)))
    {u : Fin m → Fin k} (X₀ : Finset (Fin (m + 1) → Fin k))
    (hX₀_ne : X₀.Nonempty) (hX₀_sub : X₀ ⊆ D ∩ terminalClique k m u)
    (hX₀_out : ∀ x ∈ X₀, ∀ y ∉ terminalClique k m u,
      (sierpinskiGraph k (m + 1)).Adj x y →
        (∃ hx : ¬ IsExtremeVertex k (m + 1) x, x ∈ outUnselectedSet k m D u ∧ y = outNeighbor hx) ∨
        (∃ v ∈ minOccBridgeSet k m r D u, y ∈ terminalClique k m v))
    (hB_sub : outUnselectedSet k m D u ⊆ X₀) :
    (minOccBridgeCount k m r D u : ℤ) ≤ cliqueCapacity k m D u := by
  classical
  set G := sierpinskiGraph k (m + 1)
  set B := outUnselectedSet k m D u
  set T := minOccBridgeSet k m r D u
  let outMap : (Fin (m + 1) → Fin k) → (Fin (m + 1) → Fin k) := fun x ↦
    if hx : ¬ IsExtremeVertex k (m + 1) x then outNeighbor hx else x
  let brOpp : (Fin m → Fin k) → (Fin (m + 1) → Fin k) := fun v ↦
    if huv : (sierpinskiGraph k m).Adj u v then bridgeEndpoint huv.symm
    else fun _ ↦ ⟨0, by omega⟩
  have houtMap : ∀ {x} (hx : ¬ IsExtremeVertex k (m + 1) x), outMap x = outNeighbor hx :=
    fun hx ↦ dite_eq_left hx
  have hbrOpp : ∀ {v} (huv : (sierpinskiGraph k m).Adj u v),
      brOpp v = bridgeEndpoint huv.symm :=
    fun huv ↦ dite_eq_left huv
  set U_out : Finset (Fin (m + 1) → Fin k) := B.image outMap
  set X_br : Finset (Fin (m + 1) → Fin k) := T.image brOpp
  set X : Finset (Fin (m + 1) → Fin k) := X₀ ∪ X_br
  have hXne : X.Nonempty := hX₀_ne.mono Finset.subset_union_left
  have hXD : X ⊆ D := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz₀ | hz_br
    · exact (Finset.mem_inter.mp (hX₀_sub hz₀)).1
    · rw [Finset.mem_image] at hz_br
      obtain ⟨v, hvT, rfl⟩ := hz_br
      obtain ⟨-, huv, -, hbrD⟩ := (mem_minOccBridgeSet k m r D u v).mp hvT
      rw [hbrOpp huv]
      exact hbrD
  have hcond := ((G.isSecureSet_coe_iff_finsetClosedNeighborFinset D).mp hsec).2 X hXne hXD
  set Q_T := T.biUnion (terminalClique k m)
  have hN_eq : G.finsetClosedNeighborFinset X = (terminalClique k m u ∪ Q_T) ∪ U_out := by
    ext w
    rw [G.mem_finsetClosedNeighborFinset]
    conv_rhs => simp only [Finset.mem_union]
    constructor
    · rintro (hw | ⟨a, ha, haw⟩)
      · rcases Finset.mem_union.mp hw with hw₀ | hw_br
        · exact Or.inl (Or.inl (Finset.mem_inter.mp (hX₀_sub hw₀)).2)
        · rw [Finset.mem_image] at hw_br
          obtain ⟨v, hvT, rfl⟩ := hw_br
          obtain ⟨-, huv, -, -⟩ := (mem_minOccBridgeSet k m r D u v).mp hvT
          refine Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨v, hvT, ?_⟩))
          rw [hbrOpp huv]
          exact bridgeEndpoint_mem huv.symm
      · rcases Finset.mem_union.mp ha with ha₀ | ha_br
        · by_cases hwQ : w ∈ terminalClique k m u
          · exact Or.inl (Or.inl hwQ)
          · rcases hX₀_out a ha₀ w hwQ haw with ⟨ha_ne, haB, rfl⟩ | ⟨v, hvT, hwv⟩
            · refine Or.inr (Finset.mem_image.mpr ⟨a, haB, ?_⟩)
              exact houtMap ha_ne
            · exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨v, hvT, hwv⟩))
        · rw [Finset.mem_image] at ha_br
          obtain ⟨v, hvT, rfl⟩ := ha_br
          obtain ⟨-, huv, -, -⟩ := (mem_minOccBridgeSet k m r D u v).mp hvT
          rw [hbrOpp huv] at haw
          by_cases hwv : w ∈ terminalClique k m v
          · exact Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨v, hvT, hwv⟩))
          · have hbr_not : bridgeEndpoint huv ∉ terminalClique k m v := by
              rw [mem_terminalClique_iff, init_bridgeEndpoint]
              exact huv.ne
            have hinit : Fin.init (bridgeEndpoint huv.symm) = v := init_bridgeEndpoint huv.symm
            have hweq := adj_not_mem_terminalClique_unique (by simpa [hinit] using hwv) haw
              (by simpa [hinit] using hbr_not) (bridgeEndpoint_adj_swap huv).symm
            exact Or.inl (Or.inl (hweq ▸ bridgeEndpoint_mem huv))
    · rintro ((hwQ | hwT) | hwU)
      · obtain ⟨x₀, hx₀⟩ := hX₀_ne
        have hx₀Q : x₀ ∈ terminalClique k m u := (Finset.mem_inter.mp (hX₀_sub hx₀)).2
        by_cases hwx : w = x₀
        · exact Or.inl (Finset.mem_union_left _ (hwx ▸ hx₀))
        · exact Or.inr ⟨x₀, Finset.mem_union_left _ hx₀,
            terminalClique_isClique k m u hx₀Q hwQ (Ne.symm hwx)⟩
      · obtain ⟨v, hvT, hwv⟩ := Finset.mem_biUnion.mp hwT
        obtain ⟨-, huv, -, -⟩ := (mem_minOccBridgeSet k m r D u v).mp hvT
        have hbrX : bridgeEndpoint huv.symm ∈ X :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvT, hbrOpp huv⟩)
        by_cases hwb : w = bridgeEndpoint huv.symm
        · exact Or.inl (hwb ▸ hbrX)
        · exact Or.inr ⟨bridgeEndpoint huv.symm, hbrX,
            terminalClique_isClique k m v (bridgeEndpoint_mem huv.symm) hwv (Ne.symm hwb)⟩
      · obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hwU
        obtain ⟨-, -, hx_ne, -⟩ := (mem_outUnselectedSet k m D u x).mp hxB
        rw [houtMap hx_ne]
        exact Or.inr ⟨x, Finset.mem_union_left _ (hB_sub hxB), adj_outNeighbor hx_ne⟩
  have hU_notD : ∀ z ∈ U_out, z ∉ D := by
    intro z hz
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨-, -, hx_ne, houtD⟩ := (mem_outUnselectedSet k m D u x).mp hxB
    rw [houtMap hx_ne]
    exact houtD
  have hU_notQ : ∀ z ∈ U_out, z ∉ terminalClique k m u := by
    intro z hz
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨-, hxQ, hx_ne, -⟩ := (mem_outUnselectedSet k m D u x).mp hxB
    have hinit : Fin.init x = u := (mem_terminalClique_iff k m u x).mp hxQ
    rw [houtMap hx_ne]
    simpa [hinit] using outNeighbor_not_mem_terminalClique hx_ne
  have hU_notQT : ∀ z ∈ U_out, z ∉ Q_T := by
    intro z hz hmem
    obtain ⟨v, hvT, hzv⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨-, hxQ, hx_ne, -⟩ := (mem_outUnselectedSet k m D u x).mp hxB
    rw [houtMap hx_ne] at hzv
    obtain ⟨-, huv, -, hbrD⟩ := (mem_minOccBridgeSet k m r D u v).mp hvT
    have hadj : G.Adj x (outNeighbor hx_ne) := adj_outNeighbor hx_ne
    have hzeq := eq_bridgeEndpoint_right_of_adj huv hxQ hzv hadj
    exact hU_notD (outNeighbor hx_ne) (Finset.mem_image.mpr ⟨x, hxB, houtMap hx_ne⟩)
      (hzeq ▸ hbrD)
  have hdisj_uT : Disjoint (terminalClique k m u) Q_T := by
    rw [Finset.disjoint_left]
    intro z hzu hzT
    obtain ⟨v, hvT, hzv⟩ := Finset.mem_biUnion.mp hzT
    obtain ⟨-, huv, -, -⟩ := (mem_minOccBridgeSet k m r D u v).mp hvT
    exact (Finset.disjoint_left.mp (terminalClique_disjoint huv.ne)) hzu hzv
  have hdisj_UT : Disjoint (terminalClique k m u ∪ Q_T) U_out := by
    rw [Finset.disjoint_right]
    intro z hzU hz
    rcases Finset.mem_union.mp hz with hzu | hzT
    · exact hU_notQ z hzU hzu
    · exact hU_notQT z hzU hzT
  have hdisj_QT : (T : Set (Fin m → Fin k)).PairwiseDisjoint (terminalClique k m) :=
    fun v₁ _ v₂ _ hne ↦ terminalClique_disjoint hne
  have hU_card : U_out.card = B.card := by
    refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
    obtain ⟨-, -, hx1_ne, -⟩ := (mem_outUnselectedSet k m D u x₁).mp (Finset.mem_coe.mp hx₁)
    obtain ⟨-, -, hx2_ne, -⟩ := (mem_outUnselectedSet k m D u x₂).mp (Finset.mem_coe.mp hx₂)
    rw [houtMap hx1_ne, houtMap hx2_ne] at heq
    by_contra hne
    exact ne_outNeighbor_of_ne hx1_ne hx2_ne hne heq
  have hU_interD : U_out ∩ D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    exact hU_notD z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
  have hU_sdiffD : U_out \ D = U_out := Finset.sdiff_eq_self_iff_disjoint.mpr
    (Finset.disjoint_left.mpr fun z hz ↦ hU_notD z hz)
  have hQT_inter : (Q_T ∩ D).card = T.card * r := by
    have hbi : Q_T ∩ D = T.biUnion fun v ↦ D ∩ terminalClique k m v := by
      ext z
      simp only [Q_T, Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨v, hv, hzv⟩, hzD⟩ ↦ ⟨v, hv, hzD, hzv⟩,
        fun ⟨v, hv, hzD, hzv⟩ ↦ ⟨⟨v, hv, hzv⟩, hzD⟩⟩
    rw [hbi, Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
      (hdisj_QT hv₁ hv₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right)]
    have hterm : ∀ v ∈ T, (D ∩ terminalClique k m v).card = r := fun v hv ↦ by
      rw [← cliqueCount_def]
      exact ((mem_minOccBridgeSet k m r D u v).mp hv).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hQT_sdiff : (Q_T \ D).card = T.card * (k - r) := by
    have hbi : Q_T \ D = T.biUnion fun v ↦ terminalClique k m v \ D := by
      ext z
      simp only [Q_T, Finset.mem_sdiff, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨v, hv, hzv⟩, hzD⟩ ↦ ⟨v, hv, hzv, hzD⟩,
        fun ⟨v, hv, hzv, hzD⟩ ↦ ⟨⟨v, hv, hzv⟩, hzD⟩⟩
    rw [hbi, Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
      (hdisj_QT hv₁ hv₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset)]
    have hterm : ∀ v ∈ T, (terminalClique k m v \ D).card = k - r := fun v hv ↦ by
      have h := Finset.card_sdiff_add_card_inter (terminalClique k m v) D
      rw [terminalClique_card, Finset.inter_comm, ← cliqueCount_def,
        ((mem_minOccBridgeSet k m r D u v).mp hv).1] at h
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hQu_sdiff : (terminalClique k m u \ D).card = k - cliqueCount k m D u := by
    have h := Finset.card_sdiff_add_card_inter (terminalClique k m u) D
    rw [terminalClique_card, Finset.inter_comm, ← cliqueCount_def] at h
    omega
  rw [hN_eq, Finset.union_sdiff_distrib,
    Finset.card_union_of_disjoint (hdisj_UT.mono Finset.sdiff_subset Finset.sdiff_subset),
    Finset.union_sdiff_distrib,
    Finset.card_union_of_disjoint (hdisj_uT.mono Finset.sdiff_subset Finset.sdiff_subset),
    Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint
      (hdisj_UT.mono Finset.inter_subset_left Finset.inter_subset_left),
    Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint
      (hdisj_uT.mono Finset.inter_subset_left Finset.inter_subset_left),
    hU_sdiffD, hU_card, hU_interD, Finset.card_empty, add_zero, hQT_sdiff, hQT_inter,
    hQu_sdiff, Finset.inter_comm (terminalClique k m u) D, ← cliqueCount_def] at hcond
  have hle_k : cliqueCount k m D u ≤ k := cliqueCount_le_k k m D u
  have hr_le : r ≤ k := by omega
  have hmul_sub : T.card * (k - r) = T.card * r + T.card := by
    have hkr : k - r = r + 1 := by omega
    rw [hkr, mul_add, mul_one]
  rw [hmul_sub] at hcond
  rw [minOccBridgeCount_def, cliqueCapacity_def, outUnselectedCount_def]
  dsimp only [T, B] at hcond
  omega

/-- Lemma `lem:capacity`: for $s_u \ge r + 1$, $c_u \ge t_u \ge 0$. -/
theorem lem_capacity {k m r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hsec : (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)))
    {u : Fin m → Fin k} (hsu : r + 1 ≤ cliqueCount k m D u) :
    (minOccBridgeCount k m r D u : ℤ) ≤ cliqueCapacity k m D u ∧ 0 ≤ cliqueCapacity k m D u := by
  obtain ⟨hsecS, -⟩ := ((sierpinskiGraph k (m + 1)).isSecureDominatingSet_iff _).mp hsec
  have hmain : (minOccBridgeCount k m r D u : ℤ) ≤ cliqueCapacity k m D u := by
    by_cases hB : (outUnselectedSet k m D u).Nonempty
    · refine lem_capacity_aux hk hsecS (outUnselectedSet k m D u) hB ?_ ?_ Finset.Subset.rfl
      · intro x hx
        obtain ⟨hxD, hxQ, -⟩ := (mem_outUnselectedSet k m D u x).mp hx
        exact Finset.mem_inter.mpr ⟨hxD, hxQ⟩
      · intro x hx y hyQ hxy
        obtain ⟨hxD, hxQ, hx_ne, houtD⟩ := (mem_outUnselectedSet k m D u x).mp hx
        have hinit : Fin.init x = u := (mem_terminalClique_iff k m u x).mp hxQ
        have hyeq := eq_outNeighbor_of_adj hx_ne (by simpa [hinit] using hyQ) hxy
        exact Or.inl ⟨hx_ne, hx, hyeq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      by_cases hT : (minOccBridgeSet k m r D u).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hT
        obtain ⟨-, huv₀, hbrD₀, -⟩ := (mem_minOccBridgeSet k m r D u v₀).mp hv₀
        refine lem_capacity_aux hk hsecS {bridgeEndpoint huv₀}
          (Finset.singleton_nonempty _) ?_ ?_ (by rw [hB]; exact Finset.empty_subset _)
        · intro x hx
          obtain rfl := Finset.mem_singleton.mp hx
          exact Finset.mem_inter.mpr ⟨hbrD₀, bridgeEndpoint_mem huv₀⟩
        · intro x hx y hyQ hxy
          obtain rfl := Finset.mem_singleton.mp hx
          have hbr_not : bridgeEndpoint huv₀.symm ∉ terminalClique k m u := by
            rw [mem_terminalClique_iff, init_bridgeEndpoint]
            exact huv₀.ne'
          have hinit : Fin.init (bridgeEndpoint huv₀) = u := init_bridgeEndpoint huv₀
          have hyeq := adj_not_mem_terminalClique_unique (by simpa [hinit] using hyQ) hxy
            (by simpa [hinit] using hbr_not) (bridgeEndpoint_adj_swap huv₀)
          exact Or.inr ⟨v₀, hv₀, hyeq ▸ bridgeEndpoint_mem huv₀.symm⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        rw [minOccBridgeCount_def, hT, Finset.card_empty, cliqueCapacity_def,
          outUnselectedCount_def, hB, Finset.card_empty]
        omega
  exact ⟨hmain, le_trans (Int.natCast_nonneg _) hmain⟩

/-- Lemma `lem:excess`: global excess decomposition and local excess properties. -/
theorem lem_excess {k m r : ℕ} (hm : 1 ≤ m) (hk : k = 2 * r + 1)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hsec : (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k))) :
    totalExcess k m D = ∑ u ∈ Finset.univ \ freeCliques k m D, cliqueExcess k m D u ∧
      (∀ u ∉ freeCliques k m D, cliqueCount k m D u = r → cliqueExcess k m D u = -1) ∧
      (∀ u ∉ freeCliques k m D, r + 1 ≤ cliqueCount k m D u →
        cliqueExcess k m D u =
          cliqueCapacity k m D u +
            ((outUnselectedCount k m D u : ℤ) - (adjFreeCount k m D u : ℤ)) ∧
          0 ≤ (outUnselectedCount k m D u : ℤ) - (adjFreeCount k m D u : ℤ) ∧
          0 ≤ cliqueExcess k m D u) ∧
      (∀ u ∉ freeCliques k m D,
        cliqueExcess k m D u ≡ 1 + (adjFreeCount k m D u : ℤ) [ZMOD 2]) := by
  obtain ⟨-, hdom⟩ := ((sierpinskiGraph k (m + 1)).isSecureDominatingSet_iff _).mp hsec
  have hempty := (lem_empty hm hdom).2.2.2
  have hsum_eq :
      ∑ u ∈ Finset.univ \ freeCliques k m D, cliqueExcess k m D u = totalExcess k m D := by
    simp only [cliqueExcess_def, totalExcess_def]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 :
        (∑ u ∈ Finset.univ \ freeCliques k m D, (cliqueCount k m D u : ℤ)) = (D.card : ℤ) := by
      have hs := congrArg (Nat.cast (R := ℤ)) (sum_cliqueCount_sdiff_freeCliques k m D)
      simpa using hs
    have h2 : (∑ _u ∈ Finset.univ \ freeCliques k m D, (k : ℤ)) =
        ((k : ℤ) ^ (m + 1) - (k : ℤ) * ((freeCliques k m D).card : ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_sdiff : (Finset.univ \ freeCliques k m D).card =
          k ^ m - (freeCliques k m D).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
      have hle_pow : (freeCliques k m D).card ≤ k ^ m := by
        simpa [Fintype.card_fun, Fintype.card_fin] using
          Finset.card_le_univ (freeCliques k m D)
      rw [hcard_sdiff, Int.ofNat_sub hle_pow]
      push_cast
      ring
    have h3 : (∑ u ∈ Finset.univ \ freeCliques k m D, (adjFreeCount k m D u : ℤ)) =
        (k : ℤ) * ((freeCliques k m D).card : ℤ) := by
      have hs := congrArg (Nat.cast (R := ℤ)) hempty
      simpa using hs
    rw [h1, h2, h3]
    ring
  have hmin := lem_minocc hm hk hsec
  refine ⟨hsum_eq.symm, ?_, ?_, ?_⟩
  · intro u hu hsu
    have he0 : adjFreeCount k m D u = 0 := (hmin.2 u hu hsu).1
    rw [cliqueExcess_def, hsu, he0]
    omega
  · intro u _ hsu
    have hcap := (lem_capacity hk hsec hsu).2
    have hle := adjFreeCount_le_outUnselectedCount_of_isDominatingSet hdom u
    have hdiff : 0 ≤ (outUnselectedCount k m D u : ℤ) - (adjFreeCount k m D u : ℤ) := by omega
    have heq : cliqueExcess k m D u =
        cliqueCapacity k m D u +
          ((outUnselectedCount k m D u : ℤ) - (adjFreeCount k m D u : ℤ)) := by
      rw [cliqueExcess_def, cliqueCapacity_def]
      ring
    exact ⟨heq, hdiff, by omega⟩
  · intro u _
    rw [Int.modEq_iff_dvd, cliqueExcess_def]
    refine ⟨(r : ℤ) + 1 + (adjFreeCount k m D u : ℤ) - (cliqueCount k m D u : ℤ), ?_⟩
    have hk' : (k : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hk
    rw [hk']
    ring

/-! ### 4. Sufficient Conditions and Half-Order Bound -/

private theorem card_biUnion_terminalClique_inter {k m : ℕ}
    (D : Finset (Fin (m + 1) → Fin k)) (T : Finset (Fin m → Fin k)) :
    (T.biUnion (terminalClique k m) ∩ D).card = ∑ u ∈ T, cliqueCount k m D u := by
  have hbi : T.biUnion (terminalClique k m) ∩ D = T.biUnion fun u ↦ D ∩ terminalClique k m u := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨u, hu, hzu⟩, hzD⟩ ↦ ⟨u, hu, hzD, hzu⟩,
      fun ⟨u, hu, hzD, hzu⟩ ↦ ⟨⟨u, hu, hzu⟩, hzD⟩⟩
  rw [hbi, Finset.card_biUnion fun u₁ _ u₂ _ hne ↦
    (terminalClique_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right]
  exact Finset.sum_congr rfl fun u _ ↦ (cliqueCount_def k m D u).symm

private theorem card_biUnion_terminalClique_sdiff {k m : ℕ}
    (D : Finset (Fin (m + 1) → Fin k)) (T : Finset (Fin m → Fin k)) :
    (T.biUnion (terminalClique k m) \ D).card = ∑ u ∈ T, (k - cliqueCount k m D u) := by
  have hbi : T.biUnion (terminalClique k m) \ D = T.biUnion fun u ↦ terminalClique k m u \ D := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨u, hu, hzu⟩, hzD⟩ ↦ ⟨u, hu, hzu, hzD⟩,
      fun ⟨u, hu, hzu, hzD⟩ ↦ ⟨⟨u, hu, hzu⟩, hzD⟩⟩
  rw [hbi, Finset.card_biUnion fun u₁ _ u₂ _ hne ↦
    (terminalClique_disjoint hne).mono Finset.sdiff_subset Finset.sdiff_subset]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h := Finset.card_sdiff_add_card_inter (terminalClique k m u) D
  rw [terminalClique_card, Finset.inter_comm, ← cliqueCount_def] at h
  omega

private theorem nonempty_of_isDominatingSet {k m : ℕ} (hk : 1 ≤ k)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k))) :
    D.Nonempty := by
  by_contra hD
  rw [Finset.not_nonempty_iff_eq_empty] at hD
  have h0 : (fun _ : Fin (m + 1) ↦ ⟨0, hk⟩ : Fin (m + 1) → Fin k) ∉ D := by
    rw [hD]; exact Finset.notMem_empty _
  obtain ⟨y, hy, -⟩ := (SimpleGraph.isDominatingSet_iff _ _).mp hdom _ h0
  rw [hD, Finset.coe_empty] at hy
  exact Set.notMem_empty y hy

private theorem biUnion_terminalClique_subset_closedNeighbor {k m : ℕ}
    (X : Finset (Fin (m + 1) → Fin k)) :
    (X.image Fin.init).biUnion (terminalClique k m) ⊆
      (sierpinskiGraph k (m + 1)).finsetClosedNeighborFinset X := by
  intro y hy
  obtain ⟨u, hu, hyQ⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hu
  rw [(sierpinskiGraph k (m + 1)).mem_finsetClosedNeighborFinset]
  by_cases hyx : y = x
  · exact Or.inl (hyx ▸ hxX)
  · exact Or.inr ⟨x, hxX, terminalClique_isClique k m (Fin.init x) (by simp) hyQ (Ne.symm hyx)⟩

/-- Proposition `prop:suff-high`: sufficient condition when all occupied cliques have size `≥ r + 1`
and nonnegative capacity. -/
theorem prop_suff_high {k m r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)))
    (hhigh : ∀ u ∉ freeCliques k m D, r + 1 ≤ cliqueCount k m D u ∧ 0 ≤ cliqueCapacity k m D u) :
    (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)) := by
  classical
  set G := sierpinskiGraph k (m + 1)
  refine (G.isSecureDominatingSet_iff (D : Set _)).mpr ⟨?_, hdom⟩
  rw [G.isSecureSet_coe_iff_finsetClosedNeighborFinset]
  refine ⟨nonempty_of_isDominatingSet (by omega) hdom, fun X hXne hXD ↦ ?_⟩
  set T := X.image Fin.init
  set Q_T := T.biUnion (terminalClique k m)
  have hQ_sub : Q_T ⊆ G.finsetClosedNeighborFinset X :=
    biUnion_terminalClique_subset_closedNeighbor X
  have hT_nonfree : ∀ u ∈ T, u ∉ freeCliques k m D := by
    intro u hu hu_free
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hu
    exact not_mem_of_mem_freeCliques hu_free (by simp) (hXD hxX)
  have h_cap_le : (Q_T ∩ D).card ≤ (G.finsetClosedNeighborFinset X ∩ D).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hQ_sub)
  rw [card_biUnion_terminalClique_inter] at h_cap_le
  have h_sdiff_split : (G.finsetClosedNeighborFinset X \ D).card =
      (Q_T \ D).card + ((G.finsetClosedNeighborFinset X \ D) \ Q_T).card := by
    have hsub : Q_T \ D ⊆ G.finsetClosedNeighborFinset X \ D :=
      Finset.sdiff_subset_sdiff hQ_sub Finset.Subset.rfl
    have hpart := Finset.card_sdiff_add_card_eq_card hsub
    have hrem : (G.finsetClosedNeighborFinset X \ D) \ (Q_T \ D) =
        (G.finsetClosedNeighborFinset X \ D) \ Q_T := by
      ext z
      simp only [Finset.mem_sdiff]
      tauto
    rw [hrem] at hpart
    omega
  let outMap : (Fin (m + 1) → Fin k) → (Fin (m + 1) → Fin k) := fun x ↦
    if hx : ¬ IsExtremeVertex k (m + 1) x then outNeighbor hx else x
  have houtMap : ∀ {x} (hx : ¬ IsExtremeVertex k (m + 1) x), outMap x = outNeighbor hx :=
    fun hx ↦ dite_eq_left hx
  have h_out_sub : (G.finsetClosedNeighborFinset X \ D) \ Q_T ⊆
      T.biUnion fun u ↦ (outUnselectedSet k m D u).image outMap := by
    intro y hy
    simp only [Finset.mem_sdiff, G.mem_finsetClosedNeighborFinset] at hy
    obtain ⟨⟨hyN, hyD⟩, hyQ⟩ := hy
    rcases hyN with hyX | ⟨x, hxX, hxy⟩
    · exfalso
      apply hyQ
      exact Finset.mem_biUnion.mpr ⟨Fin.init y, Finset.mem_image_of_mem Fin.init hyX, by simp⟩
    · set u := Fin.init x
      have huT : u ∈ T := Finset.mem_image_of_mem Fin.init hxX
      have hyQu : y ∉ terminalClique k m u := fun hmem ↦
        hyQ (Finset.mem_biUnion.mpr ⟨u, huT, hmem⟩)
      have hx_ne : ¬ IsExtremeVertex k (m + 1) x :=
        (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique x).mpr ⟨y, hyQu, hxy⟩
      have hyeq : y = outNeighbor hx_ne := eq_outNeighbor_of_adj hx_ne hyQu hxy
      have hxB : x ∈ outUnselectedSet k m D u := (mem_outUnselectedSet k m D u x).mpr
        ⟨hXD hxX, by simp [u], hx_ne, hyeq ▸ hyD⟩
      refine Finset.mem_biUnion.mpr ⟨u, huT, Finset.mem_image.mpr ⟨x, hxB, ?_⟩⟩
      rw [houtMap hx_ne, hyeq]
  have h_out_le : ((G.finsetClosedNeighborFinset X \ D) \ Q_T).card ≤
      ∑ u ∈ T, outUnselectedCount k m D u := by
    refine (Finset.card_le_card h_out_sub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
  rw [h_sdiff_split, card_biUnion_terminalClique_sdiff]
  have h_term : ∀ u ∈ T, (k - cliqueCount k m D u) + outUnselectedCount k m D u ≤
      cliqueCount k m D u := by
    intro u hu
    have hcap := (hhigh u (hT_nonfree u hu)).2
    have hle := cliqueCount_le_k k m D u
    rw [cliqueCapacity_def] at hcap
    omega
  calc (∑ u ∈ T, (k - cliqueCount k m D u)) + ((G.finsetClosedNeighborFinset X \ D) \ Q_T).card
      ≤ ∑ u ∈ T, (k - cliqueCount k m D u) + ∑ u ∈ T, outUnselectedCount k m D u := by omega
    _ = ∑ u ∈ T, ((k - cliqueCount k m D u) + outUnselectedCount k m D u) :=
        Finset.sum_add_distrib.symm
    _ ≤ ∑ u ∈ T, cliqueCount k m D u := Finset.sum_le_sum h_term
    _ ≤ (G.finsetClosedNeighborFinset X ∩ D).card := h_cap_le

/-- Proposition `prop:suff-low`: sufficient condition when minimum-occupancy cliques exist and
each selected vertex in them bridges to a higher-occupancy clique. -/
theorem prop_suff_low {k m r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m + 1) → Fin k)}
    (hdom : (sierpinskiGraph k (m + 1)).IsDominatingSet (D : Set (Fin (m + 1) → Fin k)))
    (hge : ∀ u ∉ freeCliques k m D, r ≤ cliqueCount k m D u)
    (hbridge : ∀ v, cliqueCount k m D v = r → ∀ x ∈ D ∩ terminalClique k m v,
      ∃ y ∈ D \ terminalClique k m v,
        (sierpinskiGraph k (m + 1)).Adj x y ∧ r + 1 ≤ cliqueCount k m D (Fin.init y))
    (hcap : ∀ u, r + 1 ≤ cliqueCount k m D u →
      (minOccBridgeCount k m r D u : ℤ) ≤ cliqueCapacity k m D u) :
    (sierpinskiGraph k (m + 1)).IsSecureDominatingSet (D : Set (Fin (m + 1) → Fin k)) := by
  classical
  set G := sierpinskiGraph k (m + 1)
  refine (G.isSecureDominatingSet_iff (D : Set _)).mpr ⟨?_, hdom⟩
  rw [G.isSecureSet_coe_iff_finsetClosedNeighborFinset]
  refine ⟨nonempty_of_isDominatingSet (by omega) hdom, fun X hXne hXD ↦ ?_⟩
  set T := X.image Fin.init
  set Q_T := T.biUnion (terminalClique k m)
  have hQ_sub : Q_T ⊆ G.finsetClosedNeighborFinset X :=
    biUnion_terminalClique_subset_closedNeighbor X
  have hT_nonfree : ∀ u ∈ T, u ∉ freeCliques k m D := by
    intro u hu hu_free
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hu
    exact not_mem_of_mem_freeCliques hu_free (by simp) (hXD hxX)
  set T_low := T.filter fun u ↦ cliqueCount k m D u = r
  set T_high := T.filter fun u ↦ r + 1 ≤ cliqueCount k m D u
  have hT_union : T = T_low ∪ T_high := by
    ext u
    simp only [T_low, T_high, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      have hle := hge u (hT_nonfree u hu)
      by_cases heq : cliqueCount k m D u = r
      · exact Or.inl ⟨hu, heq⟩
      · exact Or.inr ⟨hu, by omega⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hT_disj : Disjoint T_low T_high := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [T_low, T_high, Finset.mem_filter] at hu1 hu2
    omega
  have h_inter_split : (G.finsetClosedNeighborFinset X ∩ D).card =
      (Q_T ∩ D).card + ((G.finsetClosedNeighborFinset X ∩ D) \ Q_T).card := by
    have hsub : Q_T ∩ D ⊆ G.finsetClosedNeighborFinset X ∩ D :=
      Finset.inter_subset_inter_right hQ_sub
    have hpart := Finset.card_sdiff_add_card_eq_card hsub
    have hrem : (G.finsetClosedNeighborFinset X ∩ D) \ (Q_T ∩ D) =
        (G.finsetClosedNeighborFinset X ∩ D) \ Q_T := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hrem] at hpart
    omega
  have h_sdiff_split : (G.finsetClosedNeighborFinset X \ D).card =
      (Q_T \ D).card + ((G.finsetClosedNeighborFinset X \ D) \ Q_T).card := by
    have hsub : Q_T \ D ⊆ G.finsetClosedNeighborFinset X \ D :=
      Finset.sdiff_subset_sdiff hQ_sub Finset.Subset.rfl
    have hpart := Finset.card_sdiff_add_card_eq_card hsub
    have hrem : (G.finsetClosedNeighborFinset X \ D) \ (Q_T \ D) =
        (G.finsetClosedNeighborFinset X \ D) \ Q_T := by
      ext z; simp only [Finset.mem_sdiff]; tauto
    rw [hrem] at hpart
    omega
  let outMap : (Fin (m + 1) → Fin k) → (Fin (m + 1) → Fin k) := fun x ↦
    if hx : ¬ IsExtremeVertex k (m + 1) x then outNeighbor hx else x
  have houtMap : ∀ {x} (hx : ¬ IsExtremeVertex k (m + 1) x), outMap x = outNeighbor hx :=
    fun hx ↦ dite_eq_left hx
  have h_out_sub : (G.finsetClosedNeighborFinset X \ D) \ Q_T ⊆
      T_high.biUnion fun u ↦ (outUnselectedSet k m D u).image outMap := by
    intro y hy
    simp only [Finset.mem_sdiff, G.mem_finsetClosedNeighborFinset] at hy
    obtain ⟨⟨hyN, hyD⟩, hyQ⟩ := hy
    rcases hyN with hyX | ⟨x, hxX, hxy⟩
    · exfalso
      apply hyQ
      exact Finset.mem_biUnion.mpr ⟨Fin.init y, Finset.mem_image_of_mem Fin.init hyX, by simp⟩
    · set u := Fin.init x
      have huT : u ∈ T := Finset.mem_image_of_mem Fin.init hxX
      have hyQu : y ∉ terminalClique k m u := fun hmem ↦
        hyQ (Finset.mem_biUnion.mpr ⟨u, huT, hmem⟩)
      have hu_ne_r : cliqueCount k m D u ≠ r := by
        intro hur
        obtain ⟨z, hz, hxz, -⟩ := hbridge u hur x (Finset.mem_inter.mpr ⟨hXD hxX, by simp [u]⟩)
        rw [Finset.mem_sdiff] at hz
        have hyz := adj_not_mem_terminalClique_unique hyQu hxy hz.2 hxz
        exact hyD (hyz ▸ hz.1)
      have hu_high : u ∈ T_high := by
        rw [Finset.mem_filter]
        have := hge u (hT_nonfree u huT)
        exact ⟨huT, by omega⟩
      have hx_ne : ¬ IsExtremeVertex k (m + 1) x :=
        (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique x).mpr ⟨y, hyQu, hxy⟩
      have hyeq : y = outNeighbor hx_ne := eq_outNeighbor_of_adj hx_ne hyQu hxy
      have hxB : x ∈ outUnselectedSet k m D u := (mem_outUnselectedSet k m D u x).mpr
        ⟨hXD hxX, by simp [u], hx_ne, hyeq ▸ hyD⟩
      refine Finset.mem_biUnion.mpr ⟨u, hu_high, Finset.mem_image.mpr ⟨x, hxB, ?_⟩⟩
      rw [houtMap hx_ne, hyeq]
  have h_out_le : ((G.finsetClosedNeighborFinset X \ D) \ Q_T).card ≤
      ∑ u ∈ T_high, outUnselectedCount k m D u := by
    refine (Finset.card_le_card h_out_sub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
  have h_low_witness : ∀ v ∈ T_low,
      ∃ x ∈ X, Fin.init x = v ∧ ∃ y ∈ D \ terminalClique k m v,
        G.Adj x y ∧ r + 1 ≤ cliqueCount k m D (Fin.init y) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨x, hxX, hxv⟩ := Finset.mem_image.mp hv.1
    obtain ⟨y, hy, hxy, hy_cnt⟩ :=
      hbridge v hv.2 x (Finset.mem_inter.mpr ⟨hXD hxX, (mem_terminalClique_iff k m v x).mpr hxv⟩)
    exact ⟨x, hxX, hxv, y, hy, hxy, hy_cnt⟩
  let pickX : (Fin m → Fin k) → (Fin (m + 1) → Fin k) := fun v ↦
    if hv : v ∈ T_low then (h_low_witness v hv).choose else fun _ ↦ ⟨0, by omega⟩
  let pickY : (Fin m → Fin k) → (Fin (m + 1) → Fin k) := fun v ↦
    if hv : v ∈ T_low then (h_low_witness v hv).choose_spec.2.2.choose else fun _ ↦ ⟨0, by omega⟩
  have hpick_spec : ∀ v (hv : v ∈ T_low),
      pickX v ∈ X ∧ Fin.init (pickX v) = v ∧ pickY v ∈ D \ terminalClique k m v ∧
        G.Adj (pickX v) (pickY v) ∧ r + 1 ≤ cliqueCount k m D (Fin.init (pickY v)) := by
    intro v hv
    have h1 := (h_low_witness v hv).choose_spec
    have h2 := h1.2.2.choose_spec
    have hpX : pickX v = (h_low_witness v hv).choose := dite_eq_left hv
    have hpY : pickY v = (h_low_witness v hv).choose_spec.2.2.choose := dite_eq_left hv
    rw [hpX, hpY]
    exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2⟩
  set T_low_out := T_low.filter fun v ↦ Fin.init (pickY v) ∉ T
  set T_low_in := T_low.filter fun v ↦ Fin.init (pickY v) ∈ T
  have h_low_out_le : T_low_out.card ≤ ((G.finsetClosedNeighborFinset X ∩ D) \ Q_T).card := by
    have hmaps : ∀ v ∈ T_low_out, pickY v ∈ (G.finsetClosedNeighborFinset X ∩ D) \ Q_T := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hxX, -, hyS, hxy, -⟩ := hpick_spec v hv.1
      rw [Finset.mem_sdiff] at hyS
      rw [Finset.mem_sdiff, Finset.mem_inter, G.mem_finsetClosedNeighborFinset]
      refine ⟨⟨Or.inr ⟨pickX v, hxX, hxy⟩, hyS.1⟩, fun hmem ↦ ?_⟩
      obtain ⟨w, hwT, hzw⟩ := Finset.mem_biUnion.mp hmem
      rw [mem_terminalClique_iff] at hzw
      exact hv.2 (hzw ▸ hwT)
    have hinj : Set.InjOn pickY (T_low_out : Set (Fin m → Fin k)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
      obtain ⟨-, hinit₁, hyS₁, hxy₁, -⟩ := hpick_spec v₁ hv₁.1
      obtain ⟨-, hinit₂, hyS₂, hxy₂, -⟩ := hpick_spec v₂ hv₂.1
      rw [Finset.mem_sdiff, mem_terminalClique_iff] at hyS₁ hyS₂
      have hx₁_not : pickX v₁ ∉ terminalClique k m (Fin.init (pickY v₁)) := by
        rw [mem_terminalClique_iff, hinit₁]; exact fun h ↦ hyS₁.2 h.symm
      have hx₂_not : pickX v₂ ∉ terminalClique k m (Fin.init (pickY v₁)) := by
        rw [mem_terminalClique_iff, hinit₂, heq]; exact fun h ↦ hyS₂.2 h.symm
      have hxeq := adj_not_mem_terminalClique_unique hx₁_not hxy₁.symm hx₂_not (heq ▸ hxy₂.symm)
      rw [← hinit₁, ← hinit₂, hxeq]
    exact Finset.card_le_card_of_injOn pickY hmaps hinj
  have h_low_in_sub : T_low_in ⊆ T_high.biUnion fun u ↦ minOccBridgeSet k m r D u := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hxX, hinit_x, hyS, hxy, hy_cnt⟩ := hpick_spec v hv.1
    rw [Finset.mem_sdiff, mem_terminalClique_iff] at hyS
    set u := Fin.init (pickY v)
    have hu_high : u ∈ T_high := Finset.mem_filter.mpr ⟨hv.2, hy_cnt⟩
    have huv : (sierpinskiGraph k m).Adj u v := by
      have hne : u ≠ v := fun h ↦ hyS.2 h
      rw [← hinit_x]
      exact init_adj_of_adj_ne_init (by simpa [u, hinit_x] using hne) hxy.symm
    have hvr : cliqueCount k m D v = r := (Finset.mem_filter.mp hv.1).2
    have hbx : bridgeEndpoint huv.symm = pickX v :=
      (eq_bridgeEndpoint_right_of_adj huv (by simp [u])
        ((mem_terminalClique_iff k m v _).mpr hinit_x) hxy.symm).symm
    have hby : bridgeEndpoint huv = pickY v :=
      (eq_bridgeEndpoint_of_adj huv (by simp [u])
        ((mem_terminalClique_iff k m v _).mpr hinit_x) hxy.symm).symm
    refine Finset.mem_biUnion.mpr ⟨u, hu_high, (mem_minOccBridgeSet k m r D u v).mpr ?_⟩
    exact ⟨hvr, huv, hby ▸ hyS.1, hbx ▸ hXD hxX⟩
  have h_low_in_le : T_low_in.card ≤ ∑ u ∈ T_high, minOccBridgeCount k m r D u := by
    refine (Finset.card_le_card h_low_in_sub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun u _ ↦ by rw [minOccBridgeCount_def]
  have h_low_card : T_low.card ≤
      ((G.finsetClosedNeighborFinset X ∩ D) \ Q_T).card +
        ∑ u ∈ T_high, minOccBridgeCount k m r D u := by
    have hpart := Finset.card_filter_add_card_filter_not
      (fun v ↦ Fin.init (pickY v) ∈ T) (s := T_low)
    change T_low_in.card + T_low_out.card = T_low.card at hpart
    omega
  rw [h_inter_split, h_sdiff_split, card_biUnion_terminalClique_inter,
    card_biUnion_terminalClique_sdiff]
  have h_low_sum : ∑ v ∈ T_low, (cliqueCount k m D v : ℤ) -
      ∑ v ∈ T_low, ((k - cliqueCount k m D v : ℕ) : ℤ) + (T_low.card : ℤ) = 0 := by
    have h1 : ∀ v ∈ T_low, (cliqueCount k m D v : ℤ) = (r : ℤ) := fun v hv ↦ by
      rw [(Finset.mem_filter.mp hv).2]
    have h2 : ∀ v ∈ T_low, ((k - cliqueCount k m D v : ℕ) : ℤ) = (r : ℤ) + 1 := fun v hv ↦ by
      rw [(Finset.mem_filter.mp hv).2]
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have h_high_sum : 0 ≤ ∑ u ∈ T_high, (cliqueCount k m D u : ℤ) -
      ∑ u ∈ T_high, ((k - cliqueCount k m D u : ℕ) : ℤ) -
      ∑ u ∈ T_high, (outUnselectedCount k m D u : ℤ) -
      ∑ u ∈ T_high, (minOccBridgeCount k m r D u : ℤ) := by
    have hterm : ∀ u ∈ T_high,
        (0 : ℤ) ≤ (cliqueCount k m D u : ℤ) - ((k - cliqueCount k m D u : ℕ) : ℤ) -
          (outUnselectedCount k m D u : ℤ) - (minOccBridgeCount k m r D u : ℤ) := by
      intro u hu
      have hu_ge : r + 1 ≤ cliqueCount k m D u := (Finset.mem_filter.mp hu).2
      have hcu := hcap u hu_ge
      have hle := cliqueCount_le_k k m D u
      rw [cliqueCapacity_def] at hcu
      omega
    have hsum := Finset.sum_nonneg hterm
    simp only [Finset.sum_sub_distrib] at hsum
    exact hsum
  have h_split_inter : (∑ u ∈ T, (cliqueCount k m D u : ℤ)) =
      (∑ u ∈ T_low, (cliqueCount k m D u : ℤ)) + (∑ u ∈ T_high, (cliqueCount k m D u : ℤ)) := by
    rw [hT_union, Finset.sum_union hT_disj]
  have h_split_sdiff : (∑ u ∈ T, ((k - cliqueCount k m D u : ℕ) : ℤ)) =
      (∑ u ∈ T_low, ((k - cliqueCount k m D u : ℕ) : ℤ)) +
        (∑ u ∈ T_high, ((k - cliqueCount k m D u : ℕ) : ℤ)) := by
    rw [hT_union, Finset.sum_union hT_disj]
  zify at h_out_le h_low_card
  linarith

/-- Lemma `lem:half` (Brigham–Dutton–Hedetniemi / [BBJJMM2017]):
`⌈|V(G)| / 2⌉ ≤ γ_s(G)` for every finite simple graph `G`. -/
theorem lem_half {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V + 1) / 2 ≤ G.secureDominationNumber :=
  G.ceil_half_card_le_secureDominationNumber

end Papers.arxiv_2610_28222
