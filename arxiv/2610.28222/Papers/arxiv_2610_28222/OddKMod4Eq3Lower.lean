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

public import Papers.arxiv_2610_28222.LocalInequalities

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound for $k \equiv 3 \pmod 4$ ($k \ge 7$, $n \ge 3$)

This module formalizes the lower-bound apparatus for $k \equiv 3 \pmod 4$ with $k \ge 7$ and
$n \ge 3$: the partition of $V(S_k^{n-2})$ into $D$-free block indices $Z$ and non-$D$-free block
indices $U$, the directed-arc counting identity (`lem:direction-count`), the positive block-excess
bounds on $U$ via the handshaking lemma (`lem:U-excess`) and on $Z$ (`lem:Z-excess`), and the
main lower bound $|D| \ge (k^n + k^{n-3}) / 2$ (`thm:k3mod4-lower`).

## Main declarations

- **Block invariants**: `freeBlockSet`, `nonfreeBlockSet`, `arcTarget`, `internalArcCount`,
  `blockIndegZ`, `zeroAdjFreeCount`, `totalZeroAdjFree`, `blockExcess`,
  `sum_blockExcess_eq_totalExcess`.
- **Counting and block-excess bounds**: `lem_direction_count`, `lem_U_excess`, `lem_Z_excess`.
- **Main lower bound**: `thm_k3mod4_lower`, `thm_k3mod4_lower_secureDominationNumber`.

## Source correspondence

`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`):
- `\label{lem:direction-count}`: `lem_direction_count`.
- `\label{lem:U-excess}`: `lem_U_excess`.
- `\label{lem:Z-excess}`: `lem_Z_excess`.
- `\label{thm:k3mod4-lower}`: `thm_k3mod4_lower`, `thm_k3mod4_lower_secureDominationNumber`.


All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. Block Sets, Directed Arcs, and Excess Invariants -/

/-- Set $Z$ of indices $z \in V(S_k^{m'})$ whose $k$-clique block $C_z$ intersects
`freeCliques k (m' + 1) D`. -/
def freeBlockSet (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) :
    Finset (Fin m' → Fin k) :=
  Finset.univ.filter fun z ↦ (terminalClique k m' z ∩ freeCliques k (m' + 1) D).Nonempty

theorem freeBlockSet_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) :
    freeBlockSet k m' D =
      Finset.univ.filter fun z ↦ (terminalClique k m' z ∩ freeCliques k (m' + 1) D).Nonempty := by
  unfold freeBlockSet; rfl

@[simp]
theorem mem_freeBlockSet (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k) :
    z ∈ freeBlockSet k m' D ↔
      (terminalClique k m' z ∩ freeCliques k (m' + 1) D).Nonempty := by
  simp [freeBlockSet_def]

/-- Set $U = V(S_k^{m'}) \setminus Z$ of indices $z$ whose block $C_z$ is disjoint from
`freeCliques k (m' + 1) D`. -/
def nonfreeBlockSet (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) :
    Finset (Fin m' → Fin k) :=
  Finset.univ \ freeBlockSet k m' D

theorem nonfreeBlockSet_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) :
    nonfreeBlockSet k m' D = Finset.univ \ freeBlockSet k m' D := by
  unfold nonfreeBlockSet; rfl

@[simp]
theorem mem_nonfreeBlockSet (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k) :
    z ∈ nonfreeBlockSet k m' D ↔ z ∉ freeBlockSet k m' D := by
  simp [nonfreeBlockSet_def]

/-- Target block $w \in V(S_k^{m'})$ of the unique outgoing arc from $z \in Z$, given by
`Fin.init (outNeighbor hv)` for the unique nonextreme vertex $v \in C_z \cap \mathcal{E}$. -/
noncomputable def arcTarget (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k) : Fin m' → Fin k := by
  classical
  exact if h : ∃ v ∈ terminalClique k m' z ∩ freeCliques k (m' + 1) D,
      ¬ IsExtremeVertex k (m' + 1) v
    then Fin.init (outNeighbor h.choose_spec.2)
    else z

theorem arcTarget_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k)
    [Decidable (∃ v ∈ terminalClique k m' z ∩ freeCliques k (m' + 1) D,
      ¬ IsExtremeVertex k (m' + 1) v)] :
    arcTarget k m' D z =
      if h : ∃ v ∈ terminalClique k m' z ∩ freeCliques k (m' + 1) D,
          ¬ IsExtremeVertex k (m' + 1) v
        then Fin.init (outNeighbor h.choose_spec.2)
        else z := by
  classical
  split_ifs with h
  · rw [arcTarget]; exact dite_eq_left h
  · rw [arcTarget]; exact dite_eq_right h

/-- Count $B$ of directed arcs from $Z$ to $Z$. -/
noncomputable def internalArcCount (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) : ℕ :=
  ((freeBlockSet k m' D).filter fun z ↦ arcTarget k m' D z ∈ freeBlockSet k m' D).card

theorem internalArcCount_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) :
    internalArcCount k m' D =
      ((freeBlockSet k m' D).filter fun z ↦ arcTarget k m' D z ∈ freeBlockSet k m' D).card := by
  unfold internalArcCount; rfl

/-- Number $\mathrm{indeg}_Z(z)$ of directed arcs from $Z$ to $z$. -/
noncomputable def blockIndegZ (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k) : ℕ :=
  ((freeBlockSet k m' D).filter fun w ↦ arcTarget k m' D w = z).card

theorem blockIndegZ_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k) :
    blockIndegZ k m' D z =
      ((freeBlockSet k m' D).filter fun w ↦ arcTarget k m' D w = z).card := by
  unfold blockIndegZ; rfl

/-- Count $d_z = |\{v \in C_z : e_v = 0\}|$ for a block $C_z$. -/
def zeroAdjFreeCount (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k) : ℕ :=
  ((terminalClique k m' z).filter fun v ↦ adjFreeCount k (m' + 1) D v = 0).card

theorem zeroAdjFreeCount_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k))
    (z : Fin m' → Fin k) :
    zeroAdjFreeCount k m' D z =
      ((terminalClique k m' z).filter fun v ↦ adjFreeCount k (m' + 1) D v = 0).card := by
  unfold zeroAdjFreeCount; rfl

/-- Total count $d = \sum_{z \in U} d_z$. -/
def totalZeroAdjFree (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) : ℕ :=
  ∑ z ∈ nonfreeBlockSet k m' D, zeroAdjFreeCount k m' D z

theorem totalZeroAdjFree_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) :
    totalZeroAdjFree k m' D = ∑ z ∈ nonfreeBlockSet k m' D, zeroAdjFreeCount k m' D z := by
  unfold totalZeroAdjFree; rfl

/-- Block excess $\delta(C_z) = \sum_{v \in C_z \setminus \mathcal{E}} x_v$. -/
def blockExcess (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) (z : Fin m' → Fin k) : ℤ :=
  ∑ v ∈ terminalClique k m' z \ freeCliques k (m' + 1) D, cliqueExcess k (m' + 1) D v

theorem blockExcess_def (k m' : ℕ) (D : Finset (Fin (m' + 2) → Fin k)) (z : Fin m' → Fin k) :
    blockExcess k m' D z =
      ∑ v ∈ terminalClique k m' z \ freeCliques k (m' + 1) D, cliqueExcess k (m' + 1) D v := by
  unfold blockExcess; rfl

/-! ### 2. Structural Block and Arc Properties -/

private theorem outNeighbor_congr {k m : ℕ} {x₁ x₂ : Fin (m + 1) → Fin k}
    (hx₁ : ¬ IsExtremeVertex k (m + 1) x₁) (hx₂ : ¬ IsExtremeVertex k (m + 1) x₂)
    (heq : x₁ = x₂) : outNeighbor hx₁ = outNeighbor hx₂ := by
  subst heq
  rfl

private theorem card_terminalClique_inter_freeCliques_le_one {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hdom : (sierpinskiGraph k (m' + 2)).IsDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    (z : Fin m' → Fin k) :
    (terminalClique k m' z ∩ freeCliques k (m' + 1) D).card ≤ 1 := by
  have hind := (lem_empty (by omega : 1 ≤ m' + 1) hdom).1
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [Finset.mem_inter] at hv₁ hv₂
  by_contra hne
  have hadj := terminalClique_isClique k m' z hv₁.1 hv₂.1 hne
  exact hind (Finset.mem_coe.mpr hv₁.2) (Finset.mem_coe.mpr hv₂.2) hne hadj

private theorem arcTarget_eq_init_outNeighbor {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hdom : (sierpinskiGraph k (m' + 2)).IsDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    {z : Fin m' → Fin k} {v : Fin (m' + 1) → Fin k}
    (hv : v ∈ terminalClique k m' z ∩ freeCliques k (m' + 1) D) :
    ∃ hv_ne : ¬ IsExtremeVertex k (m' + 1) v,
      arcTarget k m' D z = Fin.init (outNeighbor hv_ne) := by
  classical
  have hnonext := (lem_empty (by omega : 1 ≤ m' + 1) hdom).2.1
  have hv_ne : ¬ IsExtremeVertex k (m' + 1) v := hnonext v (Finset.mem_inter.mp hv).2
  have hex : ∃ u ∈ terminalClique k m' z ∩ freeCliques k (m' + 1) D,
      ¬ IsExtremeVertex k (m' + 1) u := ⟨v, hv, hv_ne⟩
  have hle := card_terminalClique_inter_freeCliques_le_one hdom z
  have hch : hex.choose = v := Finset.card_le_one.mp hle _ hex.choose_spec.1 _ hv
  refine ⟨hv_ne, ?_⟩
  rw [arcTarget_def, dite_eq_left hex]
  exact congrArg Fin.init (outNeighbor_congr hex.choose_spec.2 hv_ne hch)

private theorem adj_arcTarget_of_mem_freeBlockSet {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hdom : (sierpinskiGraph k (m' + 2)).IsDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    {z : Fin m' → Fin k} (hz : z ∈ freeBlockSet k m' D) :
    (sierpinskiGraph k m').Adj z (arcTarget k m' D z) := by
  obtain ⟨v, hv⟩ := (mem_freeBlockSet k m' D z).mp hz
  obtain ⟨hv_ne, htar⟩ := arcTarget_eq_init_outNeighbor hdom hv
  have hv_init : Fin.init v = z := (mem_terminalClique_iff k m' z v).mp (Finset.mem_inter.mp hv).1
  rw [htar, ← hv_init]
  exact init_adj_init_outNeighbor hv_ne

private theorem not_mem_freeCliques_of_mem_nonfreeBlockSet {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)} {z : Fin m' → Fin k}
    (hz : z ∈ nonfreeBlockSet k m' D) {v : Fin (m' + 1) → Fin k}
    (hv : v ∈ terminalClique k m' z) :
    v ∉ freeCliques k (m' + 1) D := by
  intro hvE
  rw [mem_nonfreeBlockSet, mem_freeBlockSet] at hz
  exact hz ⟨v, Finset.mem_inter.mpr ⟨hv, hvE⟩⟩

private theorem sdiff_freeCliques_of_mem_nonfreeBlockSet {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)} {z : Fin m' → Fin k}
    (hz : z ∈ nonfreeBlockSet k m' D) :
    terminalClique k m' z \ freeCliques k (m' + 1) D = terminalClique k m' z := by
  rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
  intro v hv
  exact not_mem_freeCliques_of_mem_nonfreeBlockSet hz hv

private theorem adjFreeCount_le_one_of_mem_nonfreeBlockSet {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)} {z : Fin m' → Fin k}
    (hz : z ∈ nonfreeBlockSet k m' D) {v : Fin (m' + 1) → Fin k}
    (hv : v ∈ terminalClique k m' z) :
    adjFreeCount k (m' + 1) D v ≤ 1 := by
  rw [adjFreeCount_def]
  refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
  have hv_init : Fin.init v = z := (mem_terminalClique_iff k m' z v).mp hv
  have hy₁Q : y₁ ∉ terminalClique k m' (Fin.init v) := by
    rw [hv_init]
    intro hmem
    exact not_mem_freeCliques_of_mem_nonfreeBlockSet hz hmem hy₁.2
  have hy₂Q : y₂ ∉ terminalClique k m' (Fin.init v) := by
    rw [hv_init]
    intro hmem
    exact not_mem_freeCliques_of_mem_nonfreeBlockSet hz hmem hy₂.2
  exact adj_not_mem_terminalClique_unique hy₁Q hy₁.1 hy₂Q hy₂.1

private theorem adjFreeCount_eq_one_iff_of_mem_nonfreeBlockSet {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)} {z : Fin m' → Fin k}
    (hz : z ∈ nonfreeBlockSet k m' D) {v : Fin (m' + 1) → Fin k}
    (hv : v ∈ terminalClique k m' z) :
    adjFreeCount k (m' + 1) D v = 1 ↔
      ∃ hv_ne : ¬ IsExtremeVertex k (m' + 1) v,
        outNeighbor hv_ne ∈ freeCliques k (m' + 1) D := by
  have hv_init : Fin.init v = z := (mem_terminalClique_iff k m' z v).mp hv
  constructor
  · intro hcard
    rw [adjFreeCount_def, Finset.card_eq_one] at hcard
    obtain ⟨y, hy⟩ := hcard
    have hy_mem : y ∈ (sierpinskiGraph k (m' + 1)).neighborFinset v ∩ freeCliques k (m' + 1) D := by
      rw [hy]
      exact Finset.mem_singleton_self y
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy_mem
    have hyQ : y ∉ terminalClique k m' (Fin.init v) := by
      rw [hv_init]
      intro hmem
      exact not_mem_freeCliques_of_mem_nonfreeBlockSet hz hmem hy_mem.2
    have hv_ne : ¬ IsExtremeVertex k (m' + 1) v :=
      (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique v).mpr ⟨y, hyQ, hy_mem.1⟩
    refine ⟨hv_ne, ?_⟩
    rw [← eq_outNeighbor_of_adj hv_ne hyQ hy_mem.1]
    exact hy_mem.2
  · rintro ⟨hv_ne, houtE⟩
    have hle := adjFreeCount_le_one_of_mem_nonfreeBlockSet hz hv
    have hmem : outNeighbor hv_ne ∈
        (sierpinskiGraph k (m' + 1)).neighborFinset v ∩ freeCliques k (m' + 1) D :=
      Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (adj_outNeighbor hv_ne), houtE⟩
    have hpos : 1 ≤ adjFreeCount k (m' + 1) D v := by
      rw [adjFreeCount_def]
      exact Finset.card_pos.mpr ⟨outNeighbor hv_ne, hmem⟩
    omega

/-- Summing `blockExcess k m' D z` over all $z$ equals `totalExcess k (m' + 1) D`. -/
theorem sum_blockExcess_eq_totalExcess {k m' r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hsec : (sierpinskiGraph k (m' + 2)).IsSecureDominatingSet (D : Set (Fin (m' + 2) → Fin k))) :
    ∑ z : Fin m' → Fin k, blockExcess k m' D z = totalExcess k (m' + 1) D := by
  have hlex := (lem_excess (by omega : 1 ≤ m' + 1) hk hsec).1
  rw [hlex]
  simp only [blockExcess_def]
  have hdisj : ((Finset.univ : Finset (Fin m' → Fin k)) : Set (Fin m' → Fin k)).PairwiseDisjoint
      (fun z ↦ terminalClique k m' z \ freeCliques k (m' + 1) D) := fun z₁ _ z₂ _ hne ↦
    (terminalClique_disjoint hne).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
    mem_terminalClique_iff]
  exact ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨Fin.init v, rfl, hv⟩⟩

/-! ### 3. Directed-Arc Counting Identity (`lem:direction-count`) -/

private theorem card_oneAdjFree_eq_blockIndegZ {k m' : ℕ}
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hdom : (sierpinskiGraph k (m' + 2)).IsDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    {z : Fin m' → Fin k} (hz : z ∈ nonfreeBlockSet k m' D) :
    ((terminalClique k m' z).filter fun v ↦ adjFreeCount k (m' + 1) D v = 1).card =
      blockIndegZ k m' D z := by
  classical
  symm
  rw [blockIndegZ_def]
  have hnonext := (lem_empty (by omega : 1 ≤ m' + 1) hdom).2.1
  have hwitness : ∀ w ∈ (freeBlockSet k m' D).filter (fun w ↦ arcTarget k m' D w = z),
      ∃ y ∈ terminalClique k m' w ∩ freeCliques k (m' + 1) D,
        ¬ IsExtremeVertex k (m' + 1) y := by
    intro w hw
    obtain ⟨y, hy⟩ := (mem_freeBlockSet k m' D w).mp (Finset.mem_filter.mp hw).1
    exact ⟨y, hy, hnonext y (Finset.mem_inter.mp hy).2⟩
  refine Finset.card_bij
    (fun w hw ↦ outNeighbor (hwitness w hw).choose_spec.2) ?_ ?_ ?_
  · intro w hw
    have hy := (hwitness w hw).choose_spec.1
    have hy_ne := (hwitness w hw).choose_spec.2
    obtain ⟨hy_ne', htar⟩ := arcTarget_eq_init_outNeighbor hdom hy
    have hinit : Fin.init (outNeighbor hy_ne) = z := by
      have heq := (Finset.mem_filter.mp hw).2
      rw [htar] at heq
      simpa using heq
    have hvQ : outNeighbor hy_ne ∈ terminalClique k m' z :=
      (mem_terminalClique_iff k m' z _).mpr hinit
    have hv_ne : ¬ IsExtremeVertex k (m' + 1) (outNeighbor hy_ne) :=
      not_isExtremeVertex_outNeighbor hy_ne
    have houtE : outNeighbor hv_ne ∈ freeCliques k (m' + 1) D := by
      rw [outNeighbor_outNeighbor hy_ne]
      exact (Finset.mem_inter.mp hy).2
    exact Finset.mem_filter.mpr
      ⟨hvQ, (adjFreeCount_eq_one_iff_of_mem_nonfreeBlockSet hz hvQ).mpr ⟨hv_ne, houtE⟩⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have hy₁ := (hwitness w₁ hw₁).choose_spec.1
    have hy₁_ne := (hwitness w₁ hw₁).choose_spec.2
    have hy₂ := (hwitness w₂ hw₂).choose_spec.1
    have hy₂_ne := (hwitness w₂ hw₂).choose_spec.2
    have hy_eq : (hwitness w₁ hw₁).choose = (hwitness w₂ hw₂).choose := by
      rw [← outNeighbor_outNeighbor hy₁_ne, ← outNeighbor_outNeighbor hy₂_ne]
      exact outNeighbor_congr (not_isExtremeVertex_outNeighbor hy₁_ne)
        (not_isExtremeVertex_outNeighbor hy₂_ne) heq
    have hw₁_init : Fin.init (hwitness w₁ hw₁).choose = w₁ :=
      (mem_terminalClique_iff k m' w₁ _).mp (Finset.mem_inter.mp hy₁).1
    have hw₂_init : Fin.init (hwitness w₂ hw₂).choose = w₂ :=
      (mem_terminalClique_iff k m' w₂ _).mp (Finset.mem_inter.mp hy₂).1
    rw [← hw₁_init, ← hw₂_init, hy_eq]
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hv_ne, houtE⟩ := (adjFreeCount_eq_one_iff_of_mem_nonfreeBlockSet hz hv.1).mp hv.2
    set y := outNeighbor hv_ne
    set w := Fin.init y
    have hy_inter : y ∈ terminalClique k m' w ∩ freeCliques k (m' + 1) D :=
      Finset.mem_inter.mpr ⟨(mem_terminalClique_iff k m' w y).mpr rfl, houtE⟩
    have hwZ : w ∈ freeBlockSet k m' D := (mem_freeBlockSet k m' D w).mpr ⟨y, hy_inter⟩
    obtain ⟨hy_ne', htar⟩ := arcTarget_eq_init_outNeighbor hdom hy_inter
    have htar_eq : arcTarget k m' D w = z := by
      rw [htar, outNeighbor_congr hy_ne' (not_isExtremeVertex_outNeighbor hv_ne) rfl,
        outNeighbor_outNeighbor hv_ne]
      exact (mem_terminalClique_iff k m' z v).mp hv.1
    have hw_mem : w ∈ (freeBlockSet k m' D).filter (fun w ↦ arcTarget k m' D w = z) :=
      Finset.mem_filter.mpr ⟨hwZ, htar_eq⟩
    refine ⟨w, hw_mem, ?_⟩
    have hle := card_terminalClique_inter_freeCliques_le_one hdom w
    have hch_eq : (hwitness w hw_mem).choose = y :=
      Finset.card_le_one.mp hle _ (hwitness w hw_mem).choose_spec.1 _ hy_inter
    rw [outNeighbor_congr (hwitness w hw_mem).choose_spec.2
      (not_isExtremeVertex_outNeighbor hv_ne) hch_eq, outNeighbor_outNeighbor hv_ne]

/-- Lemma `lem:direction-count`: $B - d = q - (k + 1) |U|$. -/
theorem lem_direction_count {k m' : ℕ} {D : Finset (Fin (m' + 2) → Fin k)}
    (hdom : (sierpinskiGraph k (m' + 2)).IsDominatingSet (D : Set (Fin (m' + 2) → Fin k))) :
    (internalArcCount k m' D : ℤ) - (totalZeroAdjFree k m' D : ℤ) =
      (k ^ m' : ℤ) - ((k : ℤ) + 1) * ((nonfreeBlockSet k m' D).card : ℤ) := by
  classical
  set Z := freeBlockSet k m' D
  set U := nonfreeBlockSet k m' D
  have hpart_U : ∀ z ∈ U, zeroAdjFreeCount k m' D z + blockIndegZ k m' D z = k := by
    intro z hz
    rw [zeroAdjFreeCount_def, ← card_oneAdjFree_eq_blockIndegZ hdom hz]
    have hsub0 : (terminalClique k m' z).filter (fun v ↦ adjFreeCount k (m' + 1) D v = 0) ∪
        (terminalClique k m' z).filter (fun v ↦ adjFreeCount k (m' + 1) D v = 1) =
        terminalClique k m' z := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have hle := adjFreeCount_le_one_of_mem_nonfreeBlockSet hz hv
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · exact Or.inl ⟨hv, h0⟩
        · exact Or.inr ⟨hv, h1⟩
    have hdisj : Disjoint
        ((terminalClique k m' z).filter fun v ↦ adjFreeCount k (m' + 1) D v = 0)
        ((terminalClique k m' z).filter fun v ↦ adjFreeCount k (m' + 1) D v = 1) := by
      rw [Finset.disjoint_left]
      intro v h0 h1
      rw [Finset.mem_filter] at h0 h1
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hsub0, terminalClique_card]
  have hsum_U : totalZeroAdjFree k m' D + ∑ z ∈ U, blockIndegZ k m' D z = k * U.card := by
    rw [totalZeroAdjFree_def, ← Finset.sum_add_distrib]
    have hcongr : ∑ z ∈ U, (zeroAdjFreeCount k m' D z + blockIndegZ k m' D z) = ∑ _z ∈ U, k :=
      Finset.sum_congr rfl hpart_U
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hfiber : ∑ z ∈ U, blockIndegZ k m' D z =
      (Z.filter fun w ↦ arcTarget k m' D w ∈ U).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := arcTarget k m' D) (t := U)
      (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [blockIndegZ_def]
    congr 1
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hwZ, htar⟩ ↦ ⟨⟨hwZ, htar ▸ hz⟩, htar⟩, fun ⟨⟨hwZ, _⟩, htar⟩ ↦ ⟨hwZ, htar⟩⟩
  have hZ_split : internalArcCount k m' D + (Z.filter fun w ↦ arcTarget k m' D w ∈ U).card =
      Z.card := by
    rw [internalArcCount_def]
    have hunion : Z.filter (fun w ↦ arcTarget k m' D w ∈ Z) ∪
        Z.filter (fun w ↦ arcTarget k m' D w ∈ U) = Z := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, U, mem_nonfreeBlockSet]
      tauto
    have hdisj : Disjoint
        (Z.filter fun w ↦ arcTarget k m' D w ∈ Z)
        (Z.filter fun w ↦ arcTarget k m' D w ∈ U) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact (mem_nonfreeBlockSet k m' D _).mp h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hZU_card : Z.card + U.card = k ^ m' := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m' → Fin k)) Z
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h
    change U.card + Z.card = k ^ m' at h
    omega
  zify at hsum_U hfiber hZ_split hZU_card
  linarith

/-! ### 4. Excess Lower Bounds on $U$ (`lem:U-excess`) and $Z$ (`lem:Z-excess`) -/

private theorem minOcc_sum_le_blockExcess {k m' r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hsec : (sierpinskiGraph k (m' + 2)).IsSecureDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    {z : Fin m' → Fin k} (hz : z ∈ nonfreeBlockSet k m' D) :
    -((terminalClique k m' z).filter fun v ↦ cliqueCount k (m' + 1) D v = r).card +
      ∑ w ∈ (terminalClique k m' z).filter fun w ↦ r + 1 ≤ cliqueCount k (m' + 1) D w,
        (minOccBridgeCount k (m' + 1) r D w : ℤ) ≤
      blockExcess k m' D z := by
  set L := (terminalClique k m' z).filter fun v ↦ cliqueCount k (m' + 1) D v = r
  set W := (terminalClique k m' z).filter fun w ↦ r + 1 ≤ cliqueCount k (m' + 1) D w
  have hmin := lem_minocc (by omega : 1 ≤ m' + 1) hk hsec
  have hlex := lem_excess (by omega : 1 ≤ m' + 1) hk hsec
  have hsplit : terminalClique k m' z = L ∪ W := by
    ext v
    simp only [L, W, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hge := hmin.1 v (not_mem_freeCliques_of_mem_nonfreeBlockSet hz hv)
      rcases eq_or_ne (cliqueCount k (m' + 1) D v) r with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, by omega⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint L W := by
    rw [Finset.disjoint_left]
    intro v hvL hvW
    rw [Finset.mem_filter] at hvL hvW
    omega
  rw [blockExcess_def, sdiff_freeCliques_of_mem_nonfreeBlockSet hz, hsplit,
    Finset.sum_union hdisj]
  have hL_sum : ∑ v ∈ L, cliqueExcess k (m' + 1) D v = -(L.card : ℤ) := by
    have hterm : ∀ v ∈ L, cliqueExcess k (m' + 1) D v = -1 := fun v hv ↦ by
      rw [Finset.mem_filter] at hv
      exact hlex.2.1 v (not_mem_freeCliques_of_mem_nonfreeBlockSet hz hv.1) hv.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hW_sum : ∑ w ∈ W, (minOccBridgeCount k (m' + 1) r D w : ℤ) ≤
      ∑ w ∈ W, cliqueExcess k (m' + 1) D w := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [Finset.mem_filter] at hw
    have hw_not := not_mem_freeCliques_of_mem_nonfreeBlockSet hz hw.1
    have h1 := hlex.2.2.1 w hw_not hw.2
    have h2 := (lem_capacity hk hsec hw.2).1
    omega
  linarith

private theorem minOcc_double_count_in_block {k m' r : ℕ} (hk : k = 2 * r + 1)
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hsec : (sierpinskiGraph k (m' + 2)).IsSecureDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    {z : Fin m' → Fin k} (hz : z ∈ nonfreeBlockSet k m' D) :
    (r - 1) * ((terminalClique k m' z).filter fun v ↦ cliqueCount k (m' + 1) D v = r).card ≤
      ∑ w ∈ (terminalClique k m' z).filter fun w ↦ r + 1 ≤ cliqueCount k (m' + 1) D w,
        minOccBridgeCount k (m' + 1) r D w := by
  classical
  set L := (terminalClique k m' z).filter fun v ↦ cliqueCount k (m' + 1) D v = r
  set W := (terminalClique k m' z).filter fun w ↦ r + 1 ≤ cliqueCount k (m' + 1) D w
  have hmin := lem_minocc (by omega : 1 ≤ m' + 1) hk hsec
  have hper : ∀ v ∈ L,
      r - 1 ≤ (W.filter fun w ↦ v ∈ minOccBridgeSet k (m' + 1) r D w).card := by
    intro v hvL
    rw [Finset.mem_filter] at hvL
    obtain ⟨hvQ, hvr⟩ := hvL
    have hv_not := not_mem_freeCliques_of_mem_nonfreeBlockSet hz hvQ
    have hmin_v := hmin.2 v hv_not hvr
    let wMap : (Fin (m' + 2) → Fin k) → (Fin (m' + 1) → Fin k) := fun x ↦
      if hx : ¬ IsExtremeVertex k (m' + 2) x then Fin.init (outNeighbor hx) else v
    have hwMap_spec : ∀ x ∈ D ∩ terminalClique k (m' + 1) v,
        ∃ hx : ¬ IsExtremeVertex k (m' + 2) x,
          wMap x = Fin.init (outNeighbor hx) ∧
          outNeighbor hx ∈ D \ terminalClique k (m' + 1) v := by
      intro x hx
      have hx_ne := hmin_v.2.1 x hx
      obtain ⟨y, hy, hxy⟩ := hmin_v.2.2 x hx
      rw [Finset.mem_sdiff] at hy
      have hx_init : Fin.init x = v := (mem_terminalClique_iff k (m' + 1) v x).mp
        (Finset.mem_inter.mp hx).2
      have hy_eq := eq_outNeighbor_of_adj hx_ne (by simpa [hx_init] using hy.2) hxy
      refine ⟨hx_ne, dite_eq_left hx_ne, ?_⟩
      rw [← hy_eq]
      exact Finset.mem_sdiff.mpr hy
    set Nv := (D ∩ terminalClique k (m' + 1) v).image wMap
    have hNv_card : Nv.card = r := by
      rw [← hvr, cliqueCount_def]
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
      obtain ⟨hx₁_ne, hw₁, hy₁⟩ := hwMap_spec x₁ (Finset.mem_coe.mp hx₁)
      obtain ⟨hx₂_ne, hw₂, hy₂⟩ := hwMap_spec x₂ (Finset.mem_coe.mp hx₂)
      have hx₁Q : x₁ ∈ terminalClique k (m' + 1) v :=
        (Finset.mem_inter.mp (Finset.mem_coe.mp hx₁)).2
      have hx₂Q : x₂ ∈ terminalClique k (m' + 1) v :=
        (Finset.mem_inter.mp (Finset.mem_coe.mp hx₂)).2
      have hx₁_init : Fin.init x₁ = v := (mem_terminalClique_iff k (m' + 1) v x₁).mp hx₁Q
      have hx₂_init : Fin.init x₂ = v := (mem_terminalClique_iff k (m' + 1) v x₂).mp hx₂Q
      set w := wMap x₁
      have hw_ne : w ≠ v := by
        intro hweq
        rw [hw₁] at hweq
        exact (Finset.mem_sdiff.mp hy₁).2 ((mem_terminalClique_iff k (m' + 1) v _).mpr hweq)
      have hvw : (sierpinskiGraph k (m' + 1)).Adj v w := by
        rw [← hx₁_init, hw₁]
        exact init_adj_init_outNeighbor hx₁_ne
      have hy₁Q : outNeighbor hx₁_ne ∈ terminalClique k (m' + 1) w :=
        (mem_terminalClique_iff k (m' + 1) w _).mpr hw₁.symm
      have hy₂Q : outNeighbor hx₂_ne ∈ terminalClique k (m' + 1) w :=
        (mem_terminalClique_iff k (m' + 1) w _).mpr (heq.trans hw₂).symm
      rw [eq_bridgeEndpoint_of_adj hvw hx₁Q hy₁Q (adj_outNeighbor hx₁_ne),
        eq_bridgeEndpoint_of_adj hvw hx₂Q hy₂Q (adj_outNeighbor hx₂_ne)]
    have hNv_out : (Nv \ terminalClique k m' z).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_image] at hw₁ hw₂
      obtain ⟨⟨x₁, hx₁, rfl⟩, hw₁Q⟩ := hw₁
      obtain ⟨⟨x₂, hx₂, rfl⟩, hw₂Q⟩ := hw₂
      obtain ⟨hx₁_ne, hw₁_eq, -⟩ := hwMap_spec x₁ hx₁
      obtain ⟨hx₂_ne, hw₂_eq, -⟩ := hwMap_spec x₂ hx₂
      have hx₁_init : Fin.init x₁ = v :=
        (mem_terminalClique_iff k (m' + 1) v x₁).mp (Finset.mem_inter.mp hx₁).2
      have hx₂_init : Fin.init x₂ = v :=
        (mem_terminalClique_iff k (m' + 1) v x₂).mp (Finset.mem_inter.mp hx₂).2
      have hv_init : Fin.init v = z := (mem_terminalClique_iff k m' z v).mp hvQ
      have hadj₁ : (sierpinskiGraph k (m' + 1)).Adj v (wMap x₁) := by
        rw [← hx₁_init, hw₁_eq]
        exact init_adj_init_outNeighbor hx₁_ne
      have hadj₂ : (sierpinskiGraph k (m' + 1)).Adj v (wMap x₂) := by
        rw [← hx₂_init, hw₂_eq]
        exact init_adj_init_outNeighbor hx₂_ne
      exact adj_not_mem_terminalClique_unique (by simpa [hv_init] using hw₁Q) hadj₁
        (by simpa [hv_init] using hw₂Q) hadj₂
    have hNv_in_sub : Nv ∩ terminalClique k m' z ⊆
        W.filter fun w ↦ v ∈ minOccBridgeSet k (m' + 1) r D w := by
      intro w hw
      rw [Finset.mem_inter, Finset.mem_image] at hw
      obtain ⟨⟨x, hx, rfl⟩, hwQ⟩ := hw
      obtain ⟨hx_ne, hw_eq, hy⟩ := hwMap_spec x hx
      have hxD : x ∈ D := (Finset.mem_inter.mp hx).1
      have hxQ : x ∈ terminalClique k (m' + 1) v := (Finset.mem_inter.mp hx).2
      have hx_init : Fin.init x = v := (mem_terminalClique_iff k (m' + 1) v x).mp hxQ
      have hyD : outNeighbor hx_ne ∈ D := (Finset.mem_sdiff.mp hy).1
      have hyQ : outNeighbor hx_ne ∈ terminalClique k (m' + 1) (wMap x) :=
        (mem_terminalClique_iff k (m' + 1) (wMap x) _).mpr hw_eq.symm
      have hvw : (sierpinskiGraph k (m' + 1)).Adj v (wMap x) := by
        rw [← hx_init, hw_eq]
        exact init_adj_init_outNeighbor hx_ne
      have hbx : bridgeEndpoint hvw = x :=
        (eq_bridgeEndpoint_of_adj hvw hxQ hyQ (adj_outNeighbor hx_ne)).symm
      have hby : bridgeEndpoint hvw.symm = outNeighbor hx_ne :=
        (eq_bridgeEndpoint_right_of_adj hvw hxQ hyQ (adj_outNeighbor hx_ne)).symm
      have hw_not : wMap x ∉ freeCliques k (m' + 1) D := fun hfree ↦
        not_mem_of_mem_freeCliques hfree hyQ hyD
      have hw_ge : r ≤ cliqueCount k (m' + 1) D (wMap x) := hmin.1 (wMap x) hw_not
      have hw_ne_r : cliqueCount k (m' + 1) D (wMap x) ≠ r := fun hwr ↦ by
        rcases lem_minmin hk hsec hvw hvr hwr with h | h
        · exact h (by rw [hbx]; exact hxD)
        · exact h (by rw [hby]; exact hyD)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwQ, by omega⟩,
        (mem_minOccBridgeSet k (m' + 1) r D (wMap x) v).mpr
          ⟨hvr, hvw.symm, by rw [hby]; exact hyD, by rw [hbx]; exact hxD⟩⟩
    have hpart := Finset.card_sdiff_add_card_inter Nv (terminalClique k m' z)
    have hcard_in := Finset.card_le_card hNv_in_sub
    omega
  have hsum_per : (r - 1) * L.card ≤
      ∑ v ∈ L, (W.filter fun w ↦ v ∈ minOccBridgeSet k (m' + 1) r D w).card := by
    calc (r - 1) * L.card
        = ∑ _v ∈ L, (r - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ L, (W.filter fun w ↦ v ∈ minOccBridgeSet k (m' + 1) r D w).card :=
          Finset.sum_le_sum hper
  have hswap :
      ∑ v ∈ L, (W.filter fun w ↦ v ∈ minOccBridgeSet k (m' + 1) r D w).card =
      ∑ w ∈ W, (L.filter fun v ↦ v ∈ minOccBridgeSet k (m' + 1) r D w).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hupper :
      ∑ w ∈ W, (L.filter fun v ↦ v ∈ minOccBridgeSet k (m' + 1) r D w).card ≤
      ∑ w ∈ W, minOccBridgeCount k (m' + 1) r D w := by
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [minOccBridgeCount_def]
    exact Finset.card_le_card fun v hv ↦ (Finset.mem_filter.mp hv).2
  omega

private theorem blockExcess_ge_two_of_zeroAdjFreeCount_eq_zero {k m' r : ℕ}
    (hk : k = 2 * r + 1) (hrodd : Odd r)
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hsec : (sierpinskiGraph k (m' + 2)).IsSecureDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    {z : Fin m' → Fin k} (hz : z ∈ nonfreeBlockSet k m' D)
    (hdz : zeroAdjFreeCount k m' D z = 0) :
    2 ≤ blockExcess k m' D z := by
  classical
  obtain ⟨-, hdom⟩ := ((sierpinskiGraph k (m' + 2)).isSecureDominatingSet_iff _).mp hsec
  have hmin := lem_minocc (by omega : 1 ≤ m' + 1) hk hsec
  have hlex := lem_excess (by omega : 1 ≤ m' + 1) hk hsec
  have he_one : ∀ v ∈ terminalClique k m' z, adjFreeCount k (m' + 1) D v = 1 := by
    intro v hv
    have hne0 : adjFreeCount k (m' + 1) D v ≠ 0 := by
      intro he0
      have hmem : v ∈ (terminalClique k m' z).filter fun v ↦ adjFreeCount k (m' + 1) D v = 0 :=
        Finset.mem_filter.mpr ⟨hv, he0⟩
      rw [zeroAdjFreeCount_def, Finset.card_eq_zero] at hdz
      rw [hdz] at hmem
      exact Finset.notMem_empty v hmem
    have hle1 := adjFreeCount_le_one_of_mem_nonfreeBlockSet hz hv
    omega
  have hs_ge : ∀ v ∈ terminalClique k m' z, r + 1 ≤ cliqueCount k (m' + 1) D v := by
    intro v hv
    have hv_not := not_mem_freeCliques_of_mem_nonfreeBlockSet hz hv
    have hge := hmin.1 v hv_not
    have hne_r : cliqueCount k (m' + 1) D v ≠ r := fun hvr ↦ by
      have he0 := (hmin.2 v hv_not hvr).1
      have he1 := he_one v hv
      omega
    omega
  have hx_even : ∀ v ∈ terminalClique k m' z,
      0 ≤ cliqueExcess k (m' + 1) D v ∧ Even (cliqueExcess k (m' + 1) D v) := by
    intro v hv
    have hv_not := not_mem_freeCliques_of_mem_nonfreeBlockSet hz hv
    have hnonneg := (hlex.2.2.1 v hv_not (hs_ge v hv)).2.2
    have hmod := hlex.2.2.2 v hv_not
    rw [he_one v hv] at hmod
    have hdvd : (2 : ℤ) ∣ cliqueExcess k (m' + 1) D v := by
      have h := Int.modEq_iff_dvd.mp hmod
      omega
    exact ⟨hnonneg, even_iff_two_dvd.mpr hdvd⟩
  have hblk_nonneg : 0 ≤ blockExcess k m' D z := by
    rw [blockExcess_def, sdiff_freeCliques_of_mem_nonfreeBlockSet hz]
    exact Finset.sum_nonneg fun v hv ↦ (hx_even v hv).1
  have hblk_even : Even (blockExcess k m' D z) := by
    rw [blockExcess_def, sdiff_freeCliques_of_mem_nonfreeBlockSet hz]
    exact Finset.even_sum _ fun v hv ↦ (hx_even v hv).2
  by_contra hlt
  have hblk_zero : blockExcess k m' D z = 0 := by
    obtain ⟨t, ht⟩ := hblk_even
    omega
  rw [blockExcess_def, sdiff_freeCliques_of_mem_nonfreeBlockSet hz] at hblk_zero
  have hx_zero : ∀ v ∈ terminalClique k m' z, cliqueExcess k (m' + 1) D v = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun v hv ↦ (hx_even v hv).1) |>.mp hblk_zero
  have hs_eq : ∀ v ∈ terminalClique k m' z, cliqueCount k (m' + 1) D v = r + 1 := by
    intro v hv
    have hxz := hx_zero v hv
    have he1 := he_one v hv
    rw [cliqueExcess_def, he1] at hxz
    omega
  have hb_eq : ∀ v ∈ terminalClique k m' z, outUnselectedCount k (m' + 1) D v = 1 := by
    intro v hv
    have hcap := (lem_capacity hk hsec (hs_ge v hv)).2
    have hle := adjFreeCount_le_outUnselectedCount_of_isDominatingSet hdom v
    rw [cliqueCapacity_def, hs_eq v hv] at hcap
    rw [he_one v hv] at hle
    omega
  have hv_out : ∀ v ∈ terminalClique k m' z,
      ∃ (y : Fin (m' + 1) → Fin k), y ∈ freeCliques k (m' + 1) D ∧
        y ∉ terminalClique k m' z ∧ (sierpinskiGraph k (m' + 1)).Adj v y ∧
        ¬ IsExtremeVertex k (m' + 1) v := by
    intro v hv
    obtain ⟨hv_ne, hyE⟩ := (adjFreeCount_eq_one_iff_of_mem_nonfreeBlockSet hz hv).mp (he_one v hv)
    have hv_init : Fin.init v = z := (mem_terminalClique_iff k m' z v).mp hv
    have hyQ : outNeighbor hv_ne ∉ terminalClique k m' z := by
      simpa [hv_init] using outNeighbor_not_mem_terminalClique hv_ne
    exact ⟨outNeighbor hv_ne, hyE, hyQ, adj_outNeighbor hv_ne, hv_ne⟩
  let Vz := {v : Fin (m' + 1) → Fin k // v ∈ terminalClique k m' z}
  let Gz : SimpleGraph Vz :=
    { Adj := fun v w ↦ ∃ hvw : (sierpinskiGraph k (m' + 1)).Adj v.1 w.1,
        bridgeEndpoint hvw ∈ D ∧ bridgeEndpoint hvw.symm ∈ D,
      symm := ⟨fun _ _ ⟨hvw, h1, h2⟩ ↦ ⟨hvw.symm, h2, h1⟩⟩,
      loopless := ⟨by rintro _ ⟨hvv, _⟩; exact hvv.ne rfl⟩ }
  have hdeg : ∀ v : Vz, Gz.degree v = r := by
    intro v
    obtain ⟨y, hyE, hyQ, hvy, hv_ne⟩ := hv_out v.1 v.2
    have hbr_memD : bridgeEndpoint hvy ∈ D :=
      (lem_empty (by omega : 1 ≤ m' + 1) hdom).2.2.1 hyE hvy
    have hbr_symm_notD : bridgeEndpoint hvy.symm ∉ D :=
      not_mem_of_mem_freeCliques hyE (bridgeEndpoint_mem hvy.symm)
    have hbr_ne : ¬ IsExtremeVertex k (m' + 2) (bridgeEndpoint hvy) := by
      refine (not_isExtremeVertex_iff_exists_adj_not_mem_terminalClique _).mpr
        ⟨bridgeEndpoint hvy.symm, ?_, bridgeEndpoint_adj_swap hvy⟩
      rw [init_bridgeEndpoint, mem_terminalClique_iff, init_bridgeEndpoint]
      exact hvy.ne'
    have hbr_out : outNeighbor hbr_ne = bridgeEndpoint hvy.symm :=
      (eq_outNeighbor_of_adj hbr_ne (by
        rw [init_bridgeEndpoint, mem_terminalClique_iff, init_bridgeEndpoint]
        exact hvy.ne') (bridgeEndpoint_adj_swap hvy)).symm
    have hbr_inB : bridgeEndpoint hvy ∈ outUnselectedSet k (m' + 1) D v.1 :=
      (mem_outUnselectedSet k (m' + 1) D v.1 _).mpr
        ⟨hbr_memD, bridgeEndpoint_mem hvy, hbr_ne, hbr_out ▸ hbr_symm_notD⟩
    have hB_sing : outUnselectedSet k (m' + 1) D v.1 = {bridgeEndpoint hvy} := by
      have hcard := hb_eq v.1 v.2
      rw [outUnselectedCount_def, Finset.card_eq_one] at hcard
      obtain ⟨b₀, hb₀⟩ := hcard
      have heq : bridgeEndpoint hvy = b₀ := by
        have hm := hb₀ ▸ hbr_inB
        exact Finset.mem_singleton.mp hm
      rw [hb₀, heq]
    set Sv := (D ∩ terminalClique k (m' + 1) v.1).erase (bridgeEndpoint hvy)
    have hSv_card : Sv.card = r := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hbr_memD, bridgeEndpoint_mem hvy⟩),
        ← cliqueCount_def, hs_eq v.1 v.2]
      omega
    rw [← Gz.card_neighborFinset_eq_degree, ← hSv_card]
    refine Finset.card_bij (fun w hw ↦
      bridgeEndpoint ((SimpleGraph.mem_neighborFinset Gz v w).mp hw).choose) ?_ ?_ ?_
    · intro w hw
      have hw_adj := (SimpleGraph.mem_neighborFinset Gz v w).mp hw
      have hvw := hw_adj.choose
      have hspec := hw_adj.choose_spec
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_inter.mpr ⟨hspec.1, bridgeEndpoint_mem hvw⟩⟩
      intro heq
      have hwy := bridgeEndpoint_inj_right hvw hvy heq
      exact hyQ (hwy ▸ w.2)
    · intro w₁ hw₁ w₂ hw₂ heq
      have h₁ := ((SimpleGraph.mem_neighborFinset Gz v w₁).mp hw₁).choose
      have h₂ := ((SimpleGraph.mem_neighborFinset Gz v w₂).mp hw₂).choose
      exact Subtype.ext (bridgeEndpoint_inj_right h₁ h₂ heq)
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_inter] at hx
      obtain ⟨hx_ne_br, hxD, hxQ⟩ := hx
      have hx_init : Fin.init x = v.1 := (mem_terminalClique_iff k (m' + 1) v.1 x).mp hxQ
      have hx_ne : ¬ IsExtremeVertex k (m' + 2) x := fun hex ↦
        hv_ne (hx_init ▸ isExtremeVertex_init_of_isExtremeVertex hex)
      have hx_outD : outNeighbor hx_ne ∈ D := by
        by_contra hnot
        have hxB : x ∈ outUnselectedSet k (m' + 1) D v.1 :=
          (mem_outUnselectedSet k (m' + 1) D v.1 x).mpr ⟨hxD, hxQ, hx_ne, hnot⟩
        rw [hB_sing, Finset.mem_singleton] at hxB
        exact hx_ne_br hxB
      set x' := outNeighbor hx_ne
      set w := Fin.init x'
      have hvw : (sierpinskiGraph k (m' + 1)).Adj v.1 w := by
        rw [← hx_init]
        exact init_adj_init_outNeighbor hx_ne
      have hx_br : bridgeEndpoint hvw = x :=
        (eq_bridgeEndpoint_of_adj hvw hxQ ((mem_terminalClique_iff k (m' + 1) w x').mpr rfl)
          (adj_outNeighbor hx_ne)).symm
      have hx'_br : bridgeEndpoint hvw.symm = x' :=
        (eq_bridgeEndpoint_right_of_adj hvw hxQ
          ((mem_terminalClique_iff k (m' + 1) w x').mpr rfl) (adj_outNeighbor hx_ne)).symm
      have hwQ : w ∈ terminalClique k m' z := by
        by_contra hw_notQ
        have hv_init : Fin.init v.1 = z := (mem_terminalClique_iff k m' z v.1).mp v.2
        have hwy := adj_not_mem_terminalClique_unique (by simpa [hv_init] using hw_notQ) hvw
          (by simpa [hv_init] using hyQ) hvy
        have hx'_inQy : x' ∈ terminalClique k (m' + 1) y :=
          (mem_terminalClique_iff k (m' + 1) y x').mpr (hwy ▸ rfl)
        exact not_mem_of_mem_freeCliques hyE hx'_inQy hx_outD
      let w' : Vz := ⟨w, hwQ⟩
      have hw'_mem : w' ∈ Gz.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset Gz v w').mpr
          ⟨hvw, by rw [hx_br]; exact hxD, by rw [hx'_br]; exact hx_outD⟩
      refine ⟨w', hw'_mem, ?_⟩
      have hch := ((SimpleGraph.mem_neighborFinset Gz v w').mp hw'_mem).choose
      have hbx : bridgeEndpoint hch = x :=
        (eq_bridgeEndpoint_of_adj hch hxQ
          ((mem_terminalClique_iff k (m' + 1) w x').mpr rfl) (adj_outNeighbor hx_ne)).symm
      rw [hbx]
  have hshake := Gz.sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ v : Vz, Gz.degree v = k * r := by
    rw [Finset.sum_congr rfl (fun v _ ↦ hdeg v), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_coe, terminalClique_card]
  rw [hsum_deg] at hshake
  have hmod1 : (k * r) % 2 = 1 := by
    have hk1 : k % 2 = 1 := by omega
    have hr1 : r % 2 = 1 := Nat.odd_iff.mp hrodd
    rw [Nat.mul_mod, hk1, hr1]
  have hmod0 : (2 * Gz.edgeFinset.card) % 2 = 0 := by omega
  omega

/-- Lemma `lem:U-excess`: for $k \equiv 3 \pmod 4$ and $k \ge 7$, every $z \in U$ satisfies
$\delta(C_z) \ge 1$, and if $d_z = 0$ then $\delta(C_z) \ge 2$. -/
theorem lem_U_excess {k m' : ℕ} (hk4 : k % 4 = 3) (hk : 7 ≤ k)
    {D : Finset (Fin (m' + 2) → Fin k)}
    (hsec : (sierpinskiGraph k (m' + 2)).IsSecureDominatingSet (D : Set (Fin (m' + 2) → Fin k)))
    {z : Fin m' → Fin k} (hz : z ∈ nonfreeBlockSet k m' D) :
    1 ≤ blockExcess k m' D z ∧
      (zeroAdjFreeCount k m' D z = 0 → 2 ≤ blockExcess k m' D z) := by
  let r := (k - 1) / 2
  have hk_eq : k = 2 * r + 1 := by omega
  have hr3 : 3 ≤ r := by omega
  have hrodd : Odd r := ⟨(k - 3) / 4, by omega⟩
  have htwo : zeroAdjFreeCount k m' D z = 0 → 2 ≤ blockExcess k m' D z := fun hdz ↦
    blockExcess_ge_two_of_zeroAdjFreeCount_eq_zero hk_eq hrodd hsec hz hdz
  refine ⟨?_, htwo⟩
  by_cases hdz : zeroAdjFreeCount k m' D z = 0
  · exact le_trans (by decide : (1 : ℤ) ≤ 2) (htwo hdz)
  · set L := (terminalClique k m' z).filter fun v ↦ cliqueCount k (m' + 1) D v = r
    by_cases hL : 0 < L.card
    · have h1 := minOcc_sum_le_blockExcess hk_eq hsec hz
      have h2 := minOcc_double_count_in_block hk_eq hsec hz
      have h2z : ((r - 1 : ℕ) : ℤ) * (L.card : ℤ) ≤
          ∑ w ∈ (terminalClique k m' z).filter fun w ↦ r + 1 ≤ cliqueCount k (m' + 1) D w,
            (minOccBridgeCount k (m' + 1) r D w : ℤ) := by
        exact_mod_cast h2
      have hrc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      rw [hrc] at h2z
      have hr2 : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
      have hL1 : (1 : ℤ) ≤ (L.card : ℤ) := by omega
      have hprod : (1 : ℤ) ≤ ((r : ℤ) - 2) * (L.card : ℤ) := by nlinarith
      linarith
    · have hL0 : L.card = 0 := by omega
      have hmin := lem_minocc (by omega : 1 ≤ m' + 1) hk_eq hsec
      have hlex := lem_excess (by omega : 1 ≤ m' + 1) hk_eq hsec
      have hpos_d : 0 < zeroAdjFreeCount k m' D z := Nat.pos_of_ne_zero hdz
      rw [zeroAdjFreeCount_def, Finset.card_pos] at hpos_d
      obtain ⟨v₀, hv₀⟩ := hpos_d
      rw [Finset.mem_filter] at hv₀
      have hnonneg : ∀ v ∈ terminalClique k m' z, 0 ≤ cliqueExcess k (m' + 1) D v := by
        intro v hv
        have hv_not := not_mem_freeCliques_of_mem_nonfreeBlockSet hz hv
        have hge := hmin.1 v hv_not
        have hne_r : cliqueCount k (m' + 1) D v ≠ r := fun hvr ↦ by
          have hvL : v ∈ L := Finset.mem_filter.mpr ⟨hv, hvr⟩
          rw [Finset.card_eq_zero] at hL0
          rw [hL0] at hvL
          exact Finset.notMem_empty v hvL
        exact (hlex.2.2.1 v hv_not (by omega)).2.2
      have hv₀_ge1 : 1 ≤ cliqueExcess k (m' + 1) D v₀ := by
        have hv₀_nonneg := hnonneg v₀ hv₀.1
        have hmod := hlex.2.2.2 v₀ (not_mem_freeCliques_of_mem_nonfreeBlockSet hz hv₀.1)
        rw [hv₀.2] at hmod
        have hdvd := Int.modEq_iff_dvd.mp hmod
        omega
      rw [blockExcess_def, sdiff_freeCliques_of_mem_nonfreeBlockSet hz]
      have hsingle := Finset.single_le_sum (fun v hv ↦ hnonneg v hv) hv₀.1
      omega

/-- Lemma `lem:Z-excess`: for every $z \in Z$, $\delta(C_z) \ge \mathrm{indeg}_Z(z)$, and hence
$\sum_{z \in Z} \delta(C_z) \ge B$. -/
theorem lem_Z_excess {k m' : ℕ} (hk : Odd k) {D : Finset (Fin (m' + 2) → Fin k)}
    (hsec : (sierpinskiGraph k (m' + 2)).IsSecureDominatingSet (D : Set (Fin (m' + 2) → Fin k))) :
    (∀ z ∈ freeBlockSet k m' D,
      (blockIndegZ k m' D z : ℤ) ≤ blockExcess k m' D z) ∧
    (internalArcCount k m' D : ℤ) ≤ ∑ z ∈ freeBlockSet k m' D, blockExcess k m' D z := by
  classical
  obtain ⟨r, hk_eq⟩ := hk
  obtain ⟨-, hdom⟩ := ((sierpinskiGraph k (m' + 2)).isSecureDominatingSet_iff _).mp hsec
  have hmin := lem_minocc (by omega : 1 ≤ m' + 1) hk_eq hsec
  have hlex := lem_excess (by omega : 1 ≤ m' + 1) hk_eq hsec
  have hnonext := (lem_empty (by omega : 1 ≤ m' + 1) hdom).2.1
  have hind := (lem_empty (by omega : 1 ≤ m' + 1) hdom).1
  have hper_z : ∀ z ∈ freeBlockSet k m' D,
      (blockIndegZ k m' D z : ℤ) ≤ blockExcess k m' D z := by
    intro z hz
    obtain ⟨vz, hvz⟩ := (mem_freeBlockSet k m' D z).mp hz
    have hvz_inter := Finset.mem_inter.mp hvz
    have he_ge1 : ∀ v ∈ terminalClique k m' z \ freeCliques k (m' + 1) D,
        1 ≤ adjFreeCount k (m' + 1) D v := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      have hne : v ≠ vz := fun heq ↦ hv.2 (heq ▸ hvz_inter.2)
      have hadj := terminalClique_isClique k m' z hv.1 hvz_inter.1 hne
      rw [adjFreeCount_def]
      exact Finset.card_pos.mpr
        ⟨vz, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hvz_inter.2⟩⟩
    have hx_nonneg : ∀ v ∈ terminalClique k m' z \ freeCliques k (m' + 1) D,
        0 ≤ cliqueExcess k (m' + 1) D v := by
      intro v hv
      have hvE := (Finset.mem_sdiff.mp hv).2
      have hge := hmin.1 v hvE
      have hne_r : cliqueCount k (m' + 1) D v ≠ r := fun hvr ↦ by
        have he0 := (hmin.2 v hvE hvr).1
        have he1 := he_ge1 v hv
        omega
      exact (hlex.2.2.1 v hvE (by omega)).2.2
    set Wz := (freeBlockSet k m' D).filter fun w ↦ arcTarget k m' D w = z
    have hwitness : ∀ w ∈ Wz,
        ∃ y ∈ terminalClique k m' w ∩ freeCliques k (m' + 1) D,
          ¬ IsExtremeVertex k (m' + 1) y := by
      intro w hw
      obtain ⟨y, hy⟩ := (mem_freeBlockSet k m' D w).mp (Finset.mem_filter.mp hw).1
      exact ⟨y, hy, hnonext y (Finset.mem_inter.mp hy).2⟩
    let inMap : (Fin m' → Fin k) → (Fin (m' + 1) → Fin k) := fun w ↦
      if hw : w ∈ Wz then outNeighbor (hwitness w hw).choose_spec.2 else vz
    set Vin := Wz.image inMap
    have hVin_card : Vin.card = blockIndegZ k m' D z := by
      rw [blockIndegZ_def]
      refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ ?_
      have hw₁m := Finset.mem_coe.mp hw₁
      have hw₂m := Finset.mem_coe.mp hw₂
      dsimp only [inMap] at heq
      rw [dite_eq_left hw₁m, dite_eq_left hw₂m] at heq
      have hy₁ := (hwitness w₁ hw₁m).choose_spec.1
      have hy₁_ne := (hwitness w₁ hw₁m).choose_spec.2
      have hy₂ := (hwitness w₂ hw₂m).choose_spec.1
      have hy₂_ne := (hwitness w₂ hw₂m).choose_spec.2
      have hy_eq : (hwitness w₁ hw₁m).choose = (hwitness w₂ hw₂m).choose := by
        rw [← outNeighbor_outNeighbor hy₁_ne, ← outNeighbor_outNeighbor hy₂_ne]
        exact outNeighbor_congr (not_isExtremeVertex_outNeighbor hy₁_ne)
          (not_isExtremeVertex_outNeighbor hy₂_ne) heq
      have h1 : Fin.init (hwitness w₁ hw₁m).choose = w₁ :=
        (mem_terminalClique_iff k m' w₁ _).mp (Finset.mem_inter.mp hy₁).1
      have h2 : Fin.init (hwitness w₂ hw₂m).choose = w₂ :=
        (mem_terminalClique_iff k m' w₂ _).mp (Finset.mem_inter.mp hy₂).1
      rw [← h1, ← h2, hy_eq]
    have hVin_sub : Vin ⊆ terminalClique k m' z \ freeCliques k (m' + 1) D := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      dsimp only [inMap]
      rw [dite_eq_left hw]
      set y := (hwitness w hw).choose
      have hy := (hwitness w hw).choose_spec.1
      have hy_ne := (hwitness w hw).choose_spec.2
      obtain ⟨hy_ne', htar⟩ := arcTarget_eq_init_outNeighbor hdom hy
      have hinit : Fin.init (outNeighbor hy_ne) = z := by
        have heq := (Finset.mem_filter.mp hw).2
        rw [htar] at heq
        simpa using heq
      have hvQ : outNeighbor hy_ne ∈ terminalClique k m' z :=
        (mem_terminalClique_iff k m' z _).mpr hinit
      have hv_notE : outNeighbor hy_ne ∉ freeCliques k (m' + 1) D := fun hvE ↦
        hind (Finset.mem_coe.mpr (Finset.mem_inter.mp hy).2) (Finset.mem_coe.mpr hvE)
          (adj_outNeighbor hy_ne).ne (adj_outNeighbor hy_ne)
      exact Finset.mem_sdiff.mpr ⟨hvQ, hv_notE⟩
    have hVin_ge1 : ∀ v ∈ Vin, 1 ≤ cliqueExcess k (m' + 1) D v := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      dsimp only [inMap]
      rw [dite_eq_left hw]
      set y := (hwitness w hw).choose
      have hy := (hwitness w hw).choose_spec.1
      have hy_ne := (hwitness w hw).choose_spec.2
      have hy_inter := Finset.mem_inter.mp hy
      obtain ⟨hy_ne', htar⟩ := arcTarget_eq_init_outNeighbor hdom hy
      have hinit : Fin.init (outNeighbor hy_ne) = z := by
        have heq := (Finset.mem_filter.mp hw).2
        rw [htar] at heq
        simpa using heq
      have hv_mem := hVin_sub (Finset.mem_image_of_mem inMap hw)
      dsimp only [inMap] at hv_mem
      rw [dite_eq_left hw] at hv_mem
      have hv_nonneg := hx_nonneg _ hv_mem
      have hw_ne_z : w ≠ z := by
        intro hweq
        have hadj := adj_arcTarget_of_mem_freeBlockSet hdom (Finset.mem_filter.mp hw).1
        rw [(Finset.mem_filter.mp hw).2, hweq] at hadj
        exact hadj.ne rfl
      have hy_notQz : y ∉ terminalClique k m' z := by
        rw [mem_terminalClique_iff]
        have hwy : Fin.init y = w := (mem_terminalClique_iff k m' w y).mp hy_inter.1
        rw [hwy]
        exact hw_ne_z
      have hvy_ne_vz : vz ≠ y := fun heq ↦ hy_notQz (heq ▸ hvz_inter.1)
      have he_eq : (sierpinskiGraph k (m' + 1)).neighborFinset (outNeighbor hy_ne) ∩
          freeCliques k (m' + 1) D = {vz, y} := by
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hvu, huE⟩
          by_cases huQ : u ∈ terminalClique k m' z
          · refine Or.inl (Finset.card_le_one.mp
              (card_terminalClique_inter_freeCliques_le_one hdom z)
              _ (Finset.mem_inter.mpr ⟨huQ, huE⟩) _ hvz)
          · refine Or.inr (adj_not_mem_terminalClique_unique (by simpa [hinit] using huQ) hvu
              (by simpa [hinit] using hy_notQz) (adj_outNeighbor hy_ne).symm)
        · rintro (hu | hu)
          · rw [hu]
            have hne : outNeighbor hy_ne ≠ vz := fun heq ↦
              (Finset.mem_sdiff.mp hv_mem).2 (heq ▸ hvz_inter.2)
            exact ⟨terminalClique_isClique k m' z (Finset.mem_sdiff.mp hv_mem).1
              hvz_inter.1 hne, hvz_inter.2⟩
          · rw [hu]
            exact ⟨(adj_outNeighbor hy_ne).symm, hy_inter.2⟩
      have he2 : adjFreeCount k (m' + 1) D (outNeighbor hy_ne) = 2 := by
        rw [adjFreeCount_def, he_eq, Finset.card_pair hvy_ne_vz]
      have hmod := hlex.2.2.2 _ (Finset.mem_sdiff.mp hv_mem).2
      rw [he2] at hmod
      have hdvd := Int.modEq_iff_dvd.mp hmod
      omega
    have hsum_le : (Vin.card : ℤ) ≤ ∑ v ∈ Vin, cliqueExcess k (m' + 1) D v := by
      calc (Vin.card : ℤ)
          = ∑ _v ∈ Vin, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ Vin, cliqueExcess k (m' + 1) D v := Finset.sum_le_sum hVin_ge1
    have hsum_sub : ∑ v ∈ Vin, cliqueExcess k (m' + 1) D v ≤ blockExcess k m' D z := by
      rw [blockExcess_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hVin_sub fun v hv _ ↦ hx_nonneg v hv
    linarith
  refine ⟨hper_z, ?_⟩
  have hsum_in : internalArcCount k m' D = ∑ z ∈ freeBlockSet k m' D, blockIndegZ k m' D z := by
    rw [internalArcCount_def, Finset.card_eq_sum_card_fiberwise (f := arcTarget k m' D)
      (t := freeBlockSet k m' D)
      (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [blockIndegZ_def]
    congr 1
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hwZ, _⟩, htar⟩ ↦ ⟨hwZ, htar⟩, fun ⟨hwZ, htar⟩ ↦ ⟨⟨hwZ, htar ▸ hz⟩, htar⟩⟩
  have hsum_le := Finset.sum_le_sum hper_z
  have hcast : (internalArcCount k m' D : ℤ) =
      ∑ z ∈ freeBlockSet k m' D, (blockIndegZ k m' D z : ℤ) := by
    exact_mod_cast hsum_in
  rw [hcast]
  exact hsum_le

/-! ### 5. Main Lower Bound (`thm:k3mod4-lower`) -/

/-- Theorem `thm:k3mod4-lower`: for $k \equiv 3 \pmod 4$, $k \ge 7$, and $n \ge 3$, every secure
dominating set $D$ of $S_k^n$ satisfies $|D| \ge (k^n + k^{n-3}) / 2$. -/
theorem thm_k3mod4_lower {k n : ℕ} (hk4 : k % 4 = 3) (hk : 7 ≤ k) (hn : 3 ≤ n)
    {D : Finset (Fin n → Fin k)}
    (hsec : (sierpinskiGraph k n).IsSecureDominatingSet (D : Set (Fin n → Fin k))) :
    (k ^ n + k ^ (n - 3)) / 2 ≤ D.card := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 2 := ⟨n - 2, by omega⟩
  have hm' : 1 ≤ m' := by omega
  let r := (k - 1) / 2
  have hk_eq : k = 2 * r + 1 := by omega
  have hk_odd : Odd k := ⟨r, hk_eq⟩
  obtain ⟨-, hdom⟩ := ((sierpinskiGraph k (m' + 2)).isSecureDominatingSet_iff _).mp hsec
  set Z := freeBlockSet k m' D
  set U := nonfreeBlockSet k m' D
  set U0 := U.filter fun z ↦ zeroAdjFreeCount k m' D z = 0
  set Upos := U.filter fun z ↦ 0 < zeroAdjFreeCount k m' D z
  have hU_union : U0 ∪ Upos = U := by
    ext z
    simp only [U0, Upos, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hz ↦ (Nat.eq_zero_or_pos _).elim (fun h0 ↦ Or.inl ⟨hz, h0⟩) (fun hp ↦ Or.inr ⟨hz, hp⟩)⟩
  have hU_disj : Disjoint U0 Upos := by
    rw [Finset.disjoint_left]
    intro z h0 hp
    rw [Finset.mem_filter] at h0 hp
    omega
  have hU_card : (U0.card : ℤ) + (Upos.card : ℤ) = (U.card : ℤ) := by
    have h : U0.card + Upos.card = U.card := by
      rw [← Finset.card_union_of_disjoint hU_disj, hU_union]
    exact_mod_cast h
  have hU_excess : (U.card : ℤ) + (U0.card : ℤ) + (internalArcCount k m' D : ℤ) ≤
      totalExcess k (m' + 1) D := by
    rw [← sum_blockExcess_eq_totalExcess hk_eq hsec]
    have hZU_union : Z ∪ U = Finset.univ := by
      ext z
      simp only [U, mem_nonfreeBlockSet, Finset.mem_union, Finset.mem_univ, iff_true]
      exact em _
    have hZU_disj : Disjoint Z U := by
      rw [Finset.disjoint_left]
      intro z hzZ hzU
      exact (mem_nonfreeBlockSet k m' D z).mp hzU hzZ
    have hU_sum_split :
        ∑ z ∈ U, blockExcess k m' D z =
          ∑ z ∈ U0, blockExcess k m' D z + ∑ z ∈ Upos, blockExcess k m' D z := by
      rw [← hU_union, Finset.sum_union hU_disj]
    rw [← hZU_union, Finset.sum_union hZU_disj, hU_sum_split]
    have hU0_sum : 2 * (U0.card : ℤ) ≤ ∑ z ∈ U0, blockExcess k m' D z := by
      calc 2 * (U0.card : ℤ)
          = ∑ _z ∈ U0, (2 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ U0, blockExcess k m' D z := Finset.sum_le_sum fun z hz ↦
            (lem_U_excess hk4 hk hsec (Finset.mem_filter.mp hz).1).2
              (Finset.mem_filter.mp hz).2
    have hUpos_sum : (Upos.card : ℤ) ≤ ∑ z ∈ Upos, blockExcess k m' D z := by
      calc (Upos.card : ℤ)
          = ∑ _z ∈ Upos, (1 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ Upos, blockExcess k m' D z := Finset.sum_le_sum fun z hz ↦
            (lem_U_excess hk4 hk hsec (Finset.mem_filter.mp hz).1).1
    have hZ_sum := (lem_Z_excess hk_odd hsec).2
    linarith
  have hd_ge : (Upos.card : ℤ) ≤ (totalZeroAdjFree k m' D : ℤ) := by
    have hd_eq : totalZeroAdjFree k m' D = ∑ z ∈ U, zeroAdjFreeCount k m' D z :=
      totalZeroAdjFree_def k m' D
    have hpos_sum : Upos.card ≤ ∑ z ∈ Upos, zeroAdjFreeCount k m' D z := by
      calc Upos.card
          = ∑ _z ∈ Upos, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ Upos, zeroAdjFreeCount k m' D z := Finset.sum_le_sum fun z hz ↦
            (Finset.mem_filter.mp hz).2
    have hsplit : ∑ z ∈ U, zeroAdjFreeCount k m' D z =
        ∑ z ∈ U0, zeroAdjFreeCount k m' D z + ∑ z ∈ Upos, zeroAdjFreeCount k m' D z := by
      rw [← hU_union, Finset.sum_union hU_disj]
    rw [hd_eq, hsplit]
    omega
  have hdir := lem_direction_count hdom
  have hΔ_ge1 : (k : ℤ) ^ m' - ((k : ℤ) - 1) * (U.card : ℤ) ≤ totalExcess k (m' + 1) D := by
    linarith
  have hΔ_ge2 : (U.card : ℤ) ≤ totalExcess k (m' + 1) D := by
    omega
  have hk1_nonneg : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hmul_le : ((k : ℤ) - 1) * (U.card : ℤ) ≤ ((k : ℤ) - 1) * totalExcess k (m' + 1) D :=
    mul_le_mul_of_nonneg_left hΔ_ge2 hk1_nonneg
  have hkmul : (k : ℤ) ^ m' ≤ (k : ℤ) * totalExcess k (m' + 1) D := by
    linarith
  have hpow_eq : (k : ℤ) ^ m' = (k : ℤ) * (k : ℤ) ^ (m' - 1) := by
    have hm_sub : m' = (m' - 1) + 1 := by omega
    nth_rw 1 [hm_sub]
    rw [pow_succ']
  rw [hpow_eq] at hkmul
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  have hΔ_pow : (k : ℤ) ^ (m' - 1) ≤ totalExcess k (m' + 1) D :=
    le_of_mul_le_mul_left hkmul hk_pos
  rw [totalExcess_def] at hΔ_pow
  change (k : ℤ) ^ (m' - 1) ≤ 2 * (D.card : ℤ) - (k : ℤ) ^ (m' + 2) at hΔ_pow
  have h2D : k ^ (m' + 2) + k ^ (m' - 1) ≤ 2 * D.card := by
    have h2Dz : (k : ℤ) ^ (m' + 2) + (k : ℤ) ^ (m' - 1) ≤ 2 * (D.card : ℤ) := by
      linarith
    exact_mod_cast h2Dz
  have hsub3 : m' + 2 - 3 = m' - 1 := by omega
  rw [hsub3]
  omega

/-- Corollary: for $k \equiv 3 \pmod 4$, $k \ge 7$, and $n \ge 3$,
$(k^n + k^{n-3}) / 2 \le \gamma_s(S_k^n)$. -/
theorem thm_k3mod4_lower_secureDominationNumber {k n : ℕ} (hk4 : k % 4 = 3) (hk : 7 ≤ k)
    (hn : 3 ≤ n) :
    (k ^ n + k ^ (n - 3)) / 2 ≤ (sierpinskiGraph k n).secureDominationNumber := by
  have : Nonempty (Fin n → Fin k) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨D, hsec, hcard⟩ :=
    (sierpinskiGraph k n).exists_isSecureDominatingSet_card_eq_secureDominationNumber
  exact hcard ▸ thm_k3mod4_lower hk4 hk hn hsec

end Papers.arxiv_2610_28222
