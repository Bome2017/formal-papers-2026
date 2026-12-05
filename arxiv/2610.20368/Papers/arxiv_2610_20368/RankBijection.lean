module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2610_20368.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Rank Data, Kemp–Ramgoolam Graph Monomials, and the Final-Node Bijection

Formalizes rank data $(a, d_2, \dots, d_L)$, Kemp–Ramgoolam graph monomial slices
$\mathbf{Monom}(d_2, \dots, d_L)$, the full graph monomial set $\mathcal{S}$, the left-to-right path
construction from admissible rank data to final nodes, the right-to-left rank-data extraction from
final nodes, and the mutual inverse bijection $V_L \simeq \mathcal{S}$ (`prop:bijection`,
$|\mathcal{S}| = D_L$) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_20368.RankData`: rank data $(a, d_2, \dots, d_L)$ and its exponent-vector
  representation `RankData.expVec`.
- `Papers.arxiv_2610_20368.DegeneracyGraph.IsAdmissibleTuple`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.IsAdmissibleRankData`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.AdmissibleRankData`: admissibility predicates for
  continuation tuples and rank data.
- `Papers.arxiv_2610_20368.DegeneracyGraph.nodeOfRankData`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.rankDataOfNode`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.finalNodeEquivAdmissibleRankData`: forward and inverse
  constructions between final nodes and admissible rank data.
- `Papers.arxiv_2610_20368.graphMonomialPoly`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.graphMonomial`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.monomSet`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.graphMonomialFinset`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.finalNodeEquivGraphMonomials`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.card_graphMonomialFinset`: Kemp–Ramgoolam graph
  monomials, disjoint-union decomposition, bijection $V_L \simeq \mathcal{S}$, and cardinality
  $|\mathcal{S}| = D_L$.

## Source correspondence

Formalizes `arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section `sec:admchld`:
- `eq:Monom`, `eq:Mset`: `RankData`, `DegeneracyGraph.IsAdmissibleTuple`,
  `DegeneracyGraph.IsAdmissibleRankData`, `DegeneracyGraph.monomSet`,
  `DegeneracyGraph.disjoint_monomSet`, `DegeneracyGraph.graphMonomialFinset`,
  `DegeneracyGraph.mem_graphMonomialFinset_iff`.
- `eq:v1`, `eq:vi`, `eq:vL`: `DegeneracyGraph.pathOfRankData`, `DegeneracyGraph.nodeOfRankData`,
  `DegeneracyGraph.rankDataOfNode`.
- `prop:bijection` (`eq:bijection`): `DegeneracyGraph.finalNodeEquivAdmissibleRankData`,
  `DegeneracyGraph.finalNodeEquivGraphMonomials`, `DegeneracyGraph.card_graphMonomialFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20368

/-! ### Rank data $(a, d_2, \dots, d_L)$ and exponent vectors -/

/-- Rank data $(a, d_2, \dots, d_L)$ associated with a graph monomial or final node, consisting of
the first-layer rank $a \in \mathbb{N}$ and positive continuation data
$(d_2, \dots, d_L) \in \mathbb{N}_{\ge 1}^{L-1}$. -/
@[ext]
structure RankData (L : ℕ) where
  /-- Zero-based first-layer rank $a \ge 0$ (exponent of $C_1$). -/
  a : ℕ
  /-- Positive continuation ranks $(d_2, \dots, d_L) \in \mathbb{N}_{\ge 1}^{L - 1}$. -/
  cont : Fin (L - 1) → ℕ+
  deriving DecidableEq

namespace RankData

/-- Exponent vector $(a, d_2 - 1, \dots, d_L - 1) \in \mathbb{N}^L$ of a rank-data tuple. -/
def expVec {L : ℕ} (r : RankData L) : Fin L → ℕ :=
  fun i ↦ if hi : i.1 = 0 then r.a else (r.cont ⟨i.1 - 1, by omega⟩ : ℕ) - 1

theorem expVec_def {L : ℕ} (r : RankData L) :
    r.expVec = fun i ↦ if hi : i.1 = 0 then r.a else (r.cont ⟨i.1 - 1, by omega⟩ : ℕ) - 1 := by
  rfl

@[simp]
theorem expVec_zero {L : ℕ} (hL : 1 ≤ L) (r : RankData L) :
    r.expVec ⟨0, hL⟩ = r.a := by
  simp [expVec]

@[simp]
theorem expVec_succ {L : ℕ} (r : RankData L) (j : Fin (L - 1)) :
    r.expVec ⟨j.1 + 1, by omega⟩ = (r.cont j : ℕ) - 1 := by
  simp [expVec]

/-- Reconstructs `RankData L` from an exponent vector $(e_0, e_1, \dots, e_{L-1})$ for $L \ge 1$. -/
def ofExpVec {L : ℕ} (hL : 1 ≤ L) (e : Fin L → ℕ) : RankData L where
  a := e ⟨0, hL⟩
  cont j := (e ⟨j.1 + 1, by omega⟩).succPNat

theorem ofExpVec_def {L : ℕ} (hL : 1 ≤ L) (e : Fin L → ℕ) :
    ofExpVec hL e = ⟨e ⟨0, hL⟩, fun j ↦ (e ⟨j.1 + 1, by omega⟩).succPNat⟩ := by
  rfl

@[simp]
theorem ofExpVec_expVec {L : ℕ} (hL : 1 ≤ L) (r : RankData L) :
    ofExpVec hL r.expVec = r := by
  ext
  · simp [ofExpVec]
  · rename_i j
    simp only [ofExpVec, expVec_succ]
    exact PNat.succPNat_natPred (r.cont j)

@[simp]
theorem expVec_ofExpVec {L : ℕ} (hL : 1 ≤ L) (e : Fin L → ℕ) :
    (ofExpVec hL e).expVec = e := by
  ext ⟨i, hi⟩
  rcases i with _ | i
  · simp [ofExpVec, expVec]
  · simp [ofExpVec, expVec]

/-- `RankData.expVec` is injective when $L \ge 1$. -/
theorem expVec_injective {L : ℕ} (hL : 1 ≤ L) : Function.Injective (expVec (L := L)) :=
  Function.LeftInverse.injective (ofExpVec_expVec hL)

/-- Tail continuation tuple $(d_{j+2}, \dots, d_L) \in \mathbb{N}_{\ge 1}^{L - (j + 1)}$ extracted
from `r.cont` for any $j : \mathrm{Fin}\,L$. -/
def tailFrom {L : ℕ} (r : RankData L) (j : Fin L) : Fin (L - j.succ.1) → ℕ+ :=
  fun k ↦ r.cont ⟨j.1 + k.1, by
    have hj := j.isLt; have hk := k.isLt
    simp only [Fin.val_succ] at hk
    omega⟩

theorem tailFrom_def {L : ℕ} (r : RankData L) (j : Fin L) :
    r.tailFrom j = fun k ↦ r.cont ⟨j.1 + k.1, by
      have hj := j.isLt; have hk := k.isLt
      simp only [Fin.val_succ] at hk; omega⟩ := by
  rfl

@[simp]
theorem tailFrom_apply {L : ℕ} (r : RankData L) (j : Fin L) (k : Fin (L - j.succ.1)) :
    r.tailFrom j k = r.cont ⟨j.1 + k.1, by
      have hj := j.isLt; have hk := k.isLt
      simp only [Fin.val_succ] at hk; omega⟩ := by
  rfl

@[simp]
theorem tailFrom_zero {L : ℕ} (hL : 1 ≤ L) (r : RankData L) :
    r.tailFrom ⟨0, hL⟩ = r.cont := by
  ext ⟨k, hk⟩
  simp

/-- Decomposition of `r.tailFrom ⟨m, _⟩` when $m + 1 < L$: its head is $d_{m+2}$ and its tail is
`r.tailFrom ⟨m + 1, _⟩`. -/
theorem tailFrom_eq_contCons {L : ℕ} (r : RankData L) {m : ℕ} (hm : m + 1 < L) :
    r.tailFrom ⟨m, by omega⟩ =
      contCons (⟨m + 1, hm⟩ : Fin L) (r.cont ⟨m, by omega⟩)
        (r.tailFrom ⟨m + 1, hm⟩) := by
  ext ⟨k, hk⟩
  rcases k with _ | k
  · rw [tailFrom_apply, contCons_zero]
    congr 1
  · have hkr : k < L - (⟨m + 1, hm⟩ : Fin L).succ.1 := by
      simp only [Fin.val_succ] at hk ⊢; omega
    have hsucc := contCons_succ (⟨m + 1, hm⟩ : Fin L) (r.cont ⟨m, by omega⟩)
      (r.tailFrom ⟨m + 1, hm⟩) ⟨k, hkr⟩ hk
    dsimp only at hsucc
    rw [hsucc, tailFrom_apply, tailFrom_apply]
    congr 1
    ext
    dsimp only
    omega

end RankData

/-! ### Left-to-right path construction and right-to-left rank-data bijection -/

namespace DegeneracyGraph

section Bijection

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Continuation tuple $(d_2, \dots, d_L)$ is **admissible** when $S^{(1)}_{[d_2,\dots,d_L]}$ is
non-empty (`eq:Monom`). -/
def IsAdmissibleTuple (hL : 1 ≤ L) (d : Fin (L - 1) → ℕ+) : Prop :=
  (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ d).Nonempty

theorem isAdmissibleTuple_def (hL : 1 ≤ L) (d : Fin (L - 1) → ℕ+) :
    Γ.IsAdmissibleTuple hL d ↔ (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ d).Nonempty := by
  rfl

/-- Rank data $(a, d_2, \dots, d_L)$ is **admissible** when $(d_2, \dots, d_L)$ is admissible and
$0 \le a \le |S^{(1)}_{[d_2,\dots,d_L]}| - 1$ (`eq:Mset`). -/
def IsAdmissibleRankData (hL : 1 ≤ L) (r : RankData L) : Prop :=
  Γ.IsAdmissibleTuple hL r.cont ∧
    r.a ≤ (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ r.cont).card - 1

theorem isAdmissibleRankData_def (hL : 1 ≤ L) (r : RankData L) :
    Γ.IsAdmissibleRankData hL r ↔
      Γ.IsAdmissibleTuple hL r.cont ∧
        r.a ≤ (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ r.cont).card - 1 := by
  rfl

/-- Admissibility of $(a, d_2, \dots, d_L)$ is equivalent to the strict bound
$a < |S^{(1)}_{[d_2,\dots,d_L]}|$. -/
@[simp, grind =]
theorem isAdmissibleRankData_iff_lt (hL : 1 ≤ L) (r : RankData L) :
    Γ.IsAdmissibleRankData hL r ↔
      r.a < (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ r.cont).card := by
  rw [isAdmissibleRankData_def, isAdmissibleTuple_def]
  refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun hlt ↦ ⟨Finset.card_pos.mp (Nat.zero_lt_of_lt hlt), by omega⟩⟩
  have hpos : 0 < (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ r.cont).card := Finset.card_pos.mpr hne
  omega

/-- Subtype of admissible rank-data tuples of $\Gamma$. -/
abbrev AdmissibleRankData (hL : 1 ≤ L) : Type :=
  {r : RankData L // Γ.IsAdmissibleRankData hL r}

/-- Layerwise survival invariant maintained along `pathOfRankData`: trivial at the root $V_0$, and
$v_{j+1} \in S^{(j+1)}_{[d_{j+2},\dots,d_L]}$ at layers $j + 1 \ge 1$. -/
def SurvivesAt (r : RankData L) (i : Fin (L + 1)) : Γ.Node i → Prop :=
  Fin.cases (fun _ ↦ True) (fun j v ↦ v ∈ Γ.survivingSet j.succ (r.tailFrom j)) i

/-- Left-to-right path construction (`eq:v1`–`eq:vL`) from admissible rank data
$(a, d_2, \dots, d_L)$, producing at each layer $i$ a node $v_i$ satisfying `SurvivesAt`. -/
def pathOfRankData (hL : 1 ≤ L) (r : RankData L) (hr : Γ.IsAdmissibleRankData hL r) :
    ∀ i : Fin (L + 1), {v : Γ.Node i // Γ.SurvivesAt r i v} :=
  Fin.induction
    ⟨Γ.root, trivial⟩
    (fun j prev ↦ by
      let sj := Γ.admissibleChildren j prev.1 (r.tailFrom j)
      have hlt : r.expVec j < sj.card := by
        rcases j with ⟨_ | m, hm⟩
        · have hsj : sj = Γ.survivingSet (⟨0, hL⟩ : Fin L).succ r.cont := by simp [sj]
          rw [hsj, RankData.expVec_zero]
          exact (Γ.isAdmissibleRankData_iff_lt hL r).mp hr
        · have hp : prev.1 ∈ Γ.survivingSet (⟨m, by omega⟩ : Fin L).succ
              (r.tailFrom ⟨m, by omega⟩) := prev.2
          rw [r.tailFrom_eq_contCons hm] at hp
          change prev.1 ∈ Γ.survivingSet (⟨m + 1, hm⟩ : Fin L).castSucc
            (contCons (⟨m + 1, hm⟩ : Fin L) (r.cont ⟨m, by omega⟩)
              (r.tailFrom ⟨m + 1, hm⟩)) at hp
          rw [Γ.mem_survivingSet_castSucc_iff_admissibleChildren, contHead_contCons,
            contTail_contCons] at hp
          change (r.cont ⟨m, by omega⟩ : ℕ) ≤ sj.card at hp
          rw [RankData.expVec_succ r ⟨m, by omega⟩]
          have hpos : 0 < (r.cont ⟨m, by omega⟩ : ℕ) := (r.cont ⟨m, by omega⟩).2
          omega
      let vj := sj.orderEmbOfFin rfl ⟨r.expVec j, hlt⟩
      have hvj : vj ∈ sj := Finset.orderEmbOfFin_mem sj rfl _
      exact ⟨vj, (Γ.mem_admissibleChildren_iff.mp hvj).2⟩)

/-- Final node $T \in V_L$ constructed from admissible rank data (`eq:v1`–`eq:vL`). -/
def nodeOfRankData (hL : 1 ≤ L) (r : Γ.AdmissibleRankData hL) : Γ.FinalNode :=
  (Γ.pathOfRankData hL r.1 r.2 (Fin.last L)).1

theorem nodeOfRankData_def (hL : 1 ≤ L) (r : Γ.AdmissibleRankData hL) :
    Γ.nodeOfRankData hL r = (Γ.pathOfRankData hL r.1 r.2 (Fin.last L)).1 := by
  rfl

/-- At every step $j : \mathrm{Fin}\,L$, `pathOfRankData` selects the child of the previous node
having rank `r.expVec j` inside its admissible child set. -/
private theorem pathOfRankData_step (hL : 1 ≤ L) (r : RankData L)
    (hr : Γ.IsAdmissibleRankData hL r) (j : Fin L) :
    let prev := (Γ.pathOfRankData hL r hr j.castSucc).1
    let cur := (Γ.pathOfRankData hL r hr j.succ).1
    let sj := Γ.admissibleChildren j prev (r.tailFrom j)
    cur ∈ sj ∧ ordRank sj cur = r.expVec j := by
  dsimp only [pathOfRankData]
  rw [Fin.induction_succ]
  exact ⟨Finset.orderEmbOfFin_mem _ rfl _, ordRank_orderEmbOfFin _ _⟩

/-- The ancestor path of `nodeOfRankData hL r` agrees at every layer with `pathOfRankData`. -/
theorem ancestor_nodeOfRankData (hL : 1 ≤ L) (r : Γ.AdmissibleRankData hL) (i : Fin (L + 1)) :
    Γ.ancestor (Γ.nodeOfRankData hL r) i = (Γ.pathOfRankData hL r.1 r.2 i).1 := by
  induction i using Fin.reverseInduction with
  | last => simp [nodeOfRankData]
  | cast j ih =>
    rw [ancestor_castSucc, ih]
    have hmem := (Γ.pathOfRankData_step hL r.1 r.2 j).1
    exact ((Γ.mem_children_iff.mp (Γ.admissibleChildren_subset_children _ _ _ hmem))).symm.symm

/-- At every layer $j : \mathrm{Fin}\,L$, the $(j+1)$-st ancestor of `nodeOfRankData hL r` lies in
the admissible child set of the $j$-th ancestor and has rank `r.1.expVec j`. -/
theorem ancestor_nodeOfRankData_mem_and_ordRank (hL : 1 ≤ L) (r : Γ.AdmissibleRankData hL)
    (j : Fin L) :
    let sj := Γ.admissibleChildren j (Γ.ancestor (Γ.nodeOfRankData hL r) j.castSucc)
      (r.1.tailFrom j)
    Γ.ancestor (Γ.nodeOfRankData hL r) j.succ ∈ sj ∧
      ordRank sj (Γ.ancestor (Γ.nodeOfRankData hL r) j.succ) = r.1.expVec j := by
  simpa only [Γ.ancestor_nodeOfRankData hL r j.castSucc, Γ.ancestor_nodeOfRankData hL r j.succ]
    using Γ.pathOfRankData_step hL r.1 r.2 j

/-- Right-to-left continuation ranks $(d_{i+1}(T), \dots, d_L(T))$ read off from a final node $T$,
bundled with the proof that $v_i(T) \in S^{(i)}_{[d_{i+1}(T),\dots,d_L(T)]}$. -/
def contRanksOfNode (T : Γ.FinalNode) :
    ∀ i : Fin (L + 1), {d : Fin (L - i.1) → ℕ+ // Γ.ancestor T i ∈ Γ.survivingSet i d} :=
  Fin.reverseInduction
    ⟨fun k ↦ False.elim (by have hk := k.isLt; simp at hk), by simp⟩
    (fun j next ↦
      let sj := Γ.admissibleChildren j (Γ.ancestor T j.castSucc) next.1
      have hmem : Γ.ancestor T j.succ ∈ sj :=
        Γ.mem_admissibleChildren_iff.mpr ⟨Γ.ancestor_succ_mem_children T j, next.2⟩
      let dj : ℕ+ := (ordRank sj (Γ.ancestor T j.succ)).succPNat
      ⟨contCons j dj next.1, by
        rw [Γ.mem_survivingSet_castSucc_iff_admissibleChildren, contHead_contCons,
          contTail_contCons]
        change (dj : ℕ) ≤ sj.card
        rw [Nat.succPNat_coe]
        exact Nat.succ_le_of_lt (ordRank_lt_card hmem)⟩)

private theorem contRanksOfNode_castSucc_val (T : Γ.FinalNode) (j : Fin L) :
    (Γ.contRanksOfNode T j.castSucc).1 =
      contCons j
        (ordRank (Γ.admissibleChildren j (Γ.ancestor T j.castSucc)
          (Γ.contRanksOfNode T j.succ).1) (Γ.ancestor T j.succ)).succPNat
        (Γ.contRanksOfNode T j.succ).1 := by
  unfold contRanksOfNode
  rw [Fin.reverseInduction_castSucc]

/-- Rank data $(a(T), d_2(T), \dots, d_L(T))$ read off from a final node $T \in V_L$. -/
def rankDataOfNode (hL : 1 ≤ L) (T : Γ.FinalNode) : RankData L :=
  let c1 := Γ.contRanksOfNode T (⟨0, hL⟩ : Fin L).succ
  let s1 := Γ.survivingSet (⟨0, hL⟩ : Fin L).succ c1.1
  { a := ordRank s1 (Γ.ancestor T (⟨0, hL⟩ : Fin L).succ)
    cont := c1.1 }

theorem rankDataOfNode_def (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.rankDataOfNode hL T =
      { a := ordRank
          (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ (Γ.contRanksOfNode T (⟨0, hL⟩ : Fin L).succ).1)
          (Γ.ancestor T (⟨0, hL⟩ : Fin L).succ)
        cont := (Γ.contRanksOfNode T (⟨0, hL⟩ : Fin L).succ).1 } := by
  rfl

/-- The rank data of any final node $T \in V_L$ is admissible. -/
theorem isAdmissibleRankData_rankDataOfNode (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.IsAdmissibleRankData hL (Γ.rankDataOfNode hL T) := by
  rw [isAdmissibleRankData_iff_lt, rankDataOfNode]
  exact ordRank_lt_card (Γ.contRanksOfNode T (⟨0, hL⟩ : Fin L).succ).2

/-- Bundled admissible rank data of a final node $T \in V_L$. -/
def admissibleRankDataOfNode (hL : 1 ≤ L) (T : Γ.FinalNode) : Γ.AdmissibleRankData hL :=
  ⟨Γ.rankDataOfNode hL T, Γ.isAdmissibleRankData_rankDataOfNode hL T⟩

theorem admissibleRankDataOfNode_def (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.admissibleRankDataOfNode hL T =
      ⟨Γ.rankDataOfNode hL T, Γ.isAdmissibleRankData_rankDataOfNode hL T⟩ := by
  rfl

private theorem contRanksOfNode_eq_tailFrom (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    (Γ.contRanksOfNode T j.succ).1 = (Γ.rankDataOfNode hL T).tailFrom j := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero =>
    ext r
    simp [rankDataOfNode]
  | succ m ih =>
    have hm' : m < L := by omega
    have hstep := ih hm'
    let idx : Fin L := ⟨m + 1, hm⟩
    have hrev := Γ.contRanksOfNode_castSucc_val T idx
    have htail : contTail idx (Γ.contRanksOfNode T idx.castSucc).1 =
        (Γ.contRanksOfNode T idx.succ).1 := by
      rw [hrev, contTail_contCons]
    change (Γ.contRanksOfNode T idx.succ).1 = (Γ.rankDataOfNode hL T).tailFrom idx
    rw [← htail]
    ext ⟨r, hr⟩
    rw [contTail_apply]
    have hr1 : r + 1 < L - (⟨m, hm'⟩ : Fin L).succ.1 := by
      simp only [Fin.val_succ, idx] at hr ⊢
      omega
    have hlhs : (Γ.contRanksOfNode T idx.castSucc).1 ⟨r + 1, by
        simp only [Fin.val_succ, idx] at hr; simp only [Fin.val_castSucc, idx]; omega⟩ =
        (Γ.rankDataOfNode hL T).tailFrom ⟨m, hm'⟩ ⟨r + 1, hr1⟩ :=
      congrFun hstep ⟨r + 1, hr1⟩
    rw [hlhs, RankData.tailFrom_apply, RankData.tailFrom_apply]
    congr 1
    ext
    dsimp only [idx]
    omega

/-- At every layer $j : \mathrm{Fin}\,L$, the $(j+1)$-st ancestor of $T$ belongs to the admissible
child set $R_{j+1}(v_j(T); d_{j+2}(T), \dots, d_L(T))$. -/
theorem ancestor_mem_admissibleChildren_rankDataOfNode (hL : 1 ≤ L) (T : Γ.FinalNode)
    (j : Fin L) :
    Γ.ancestor T j.succ ∈
      Γ.admissibleChildren j (Γ.ancestor T j.castSucc)
        ((Γ.rankDataOfNode hL T).tailFrom j) := by
  rw [← Γ.contRanksOfNode_eq_tailFrom hL T j]
  exact Γ.mem_admissibleChildren_iff.mpr
    ⟨Γ.ancestor_succ_mem_children T j, (Γ.contRanksOfNode T j.succ).2⟩

/-- At every layer $j : \mathrm{Fin}\,L$, `rankDataOfNode` records the rank of $v_{j+1}(T)$ in
$R_{j+1}(v_j(T); d_{j+2}(T),\dots,d_L(T))$. -/
theorem ordRank_ancestor_eq_expVec_rankDataOfNode (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    ordRank (Γ.admissibleChildren j (Γ.ancestor T j.castSucc)
        ((Γ.rankDataOfNode hL T).tailFrom j))
      (Γ.ancestor T j.succ) = (Γ.rankDataOfNode hL T).expVec j := by
  rcases j with ⟨_ | m, hm⟩
  · have hadm : Γ.admissibleChildren ⟨0, hL⟩ (Γ.ancestor T (⟨0, hL⟩ : Fin L).castSucc)
        ((Γ.rankDataOfNode hL T).tailFrom ⟨0, hL⟩) =
        Γ.survivingSet (⟨0, hL⟩ : Fin L).succ (Γ.rankDataOfNode hL T).cont := by
      rw [RankData.tailFrom_zero]
      exact Γ.admissibleChildren_zero (Γ.ancestor T (⟨0, hL⟩ : Fin L).castSucc)
        (Γ.rankDataOfNode hL T).cont
    change ordRank (Γ.admissibleChildren ⟨0, hL⟩ (Γ.ancestor T (⟨0, hL⟩ : Fin L).castSucc)
        ((Γ.rankDataOfNode hL T).tailFrom ⟨0, hL⟩)) (Γ.ancestor T (⟨0, hL⟩ : Fin L).succ) =
      (Γ.rankDataOfNode hL T).expVec ⟨0, hL⟩
    rw [hadm, RankData.expVec_zero]
    rfl
  · let idx : Fin L := ⟨m + 1, hm⟩
    have hrev : contHead idx (Γ.contRanksOfNode T idx.castSucc).1 =
        (ordRank (Γ.admissibleChildren idx (Γ.ancestor T idx.castSucc)
          (Γ.contRanksOfNode T idx.succ).1) (Γ.ancestor T idx.succ)).succPNat := by
      rw [Γ.contRanksOfNode_castSucc_val T idx, contHead_contCons]
    have hhead : contHead idx (Γ.contRanksOfNode T idx.castSucc).1 =
        (Γ.rankDataOfNode hL T).cont ⟨m, by omega⟩ := by
      have htailPrev := Γ.contRanksOfNode_eq_tailFrom hL T ⟨m, by omega⟩
      rw [contHead_apply]
      change (Γ.contRanksOfNode T (⟨m, by omega⟩ : Fin L).succ).1 ⟨0, _⟩ = _
      rw [htailPrev, RankData.tailFrom_apply]
      congr 1
    rw [hhead, Γ.contRanksOfNode_eq_tailFrom hL T idx] at hrev
    have hval : ((Γ.rankDataOfNode hL T).cont ⟨m, by omega⟩ : ℕ) =
        ordRank (Γ.admissibleChildren idx (Γ.ancestor T idx.castSucc)
          ((Γ.rankDataOfNode hL T).tailFrom idx)) (Γ.ancestor T idx.succ) + 1 := by
      simpa only [Nat.succPNat_coe] using congrArg (fun x : ℕ+ ↦ (x : ℕ)) hrev
    change ordRank (Γ.admissibleChildren idx (Γ.ancestor T idx.castSucc)
        ((Γ.rankDataOfNode hL T).tailFrom idx)) (Γ.ancestor T idx.succ) =
      (Γ.rankDataOfNode hL T).expVec ⟨(⟨m, by omega⟩ : Fin (L - 1)).1 + 1, hm⟩
    rw [RankData.expVec_succ]
    change _ = ((Γ.rankDataOfNode hL T).cont ⟨m, by omega⟩ : ℕ) - 1
    omega

/-- `nodeOfRankData` is a left inverse to `admissibleRankDataOfNode`. -/
@[simp]
theorem nodeOfRankData_admissibleRankDataOfNode (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.nodeOfRankData hL (Γ.admissibleRankDataOfNode hL T) = T := by
  suffices ∀ i : Fin (L + 1),
      (Γ.pathOfRankData hL (Γ.rankDataOfNode hL T)
        (Γ.isAdmissibleRankData_rankDataOfNode hL T) i).1 = Γ.ancestor T i by
    rw [nodeOfRankData_def, admissibleRankDataOfNode_def]
    exact (this (Fin.last L)).trans (Γ.ancestor_last T)
  intro i
  induction i using Fin.induction with
  | zero => simp [pathOfRankData]
  | succ j ih =>
    have hstep := Γ.pathOfRankData_step hL (Γ.rankDataOfNode hL T)
      (Γ.isAdmissibleRankData_rankDataOfNode hL T) j
    dsimp only at hstep
    rw [ih] at hstep
    have hmemT := Γ.ancestor_mem_admissibleChildren_rankDataOfNode hL T j
    have hordT := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode hL T j
    have heqOrd : ordRank
        (Γ.admissibleChildren j (Γ.ancestor T j.castSucc) ((Γ.rankDataOfNode hL T).tailFrom j))
        (Γ.pathOfRankData hL (Γ.rankDataOfNode hL T)
          (Γ.isAdmissibleRankData_rankDataOfNode hL T) j.succ).1 =
        ordRank
        (Γ.admissibleChildren j (Γ.ancestor T j.castSucc) ((Γ.rankDataOfNode hL T).tailFrom j))
        (Γ.ancestor T j.succ) := hstep.2.trans hordT.symm
    have h1 := orderEmbOfFin_ordRank hstep.1
    have h2 := orderEmbOfFin_ordRank hmemT
    rw [← h1, ← h2]
    congr 1
    ext
    exact heqOrd

/-- `admissibleRankDataOfNode` is a left inverse to `nodeOfRankData`. -/
@[simp]
theorem admissibleRankDataOfNode_nodeOfRankData (hL : 1 ≤ L) (r : Γ.AdmissibleRankData hL) :
    Γ.admissibleRankDataOfNode hL (Γ.nodeOfRankData hL r) = r := by
  ext1
  apply RankData.expVec_injective hL
  let T := Γ.nodeOfRankData hL r
  suffices ∀ (m : ℕ), ∀ j : Fin L, L - m ≤ j.1 →
      (Γ.rankDataOfNode hL T).expVec j = r.1.expVec j by
    ext j
    exact this L j (by simp)
  intro m
  induction m with
  | zero => intro j hj; have := j.isLt; omega
  | succ m ih =>
    intro j hj
    rcases eq_or_lt_of_le hj with hjm | hjgt
    · have htailEq : (Γ.rankDataOfNode hL T).tailFrom j = r.1.tailFrom j := by
        ext ⟨t, ht⟩
        have hjt : j.1 + t + 1 < L := by
          have := j.isLt; simp only [Fin.val_succ] at ht; omega
        have hidx : L - m ≤ j.1 + t + 1 := by omega
        have hexp := ih ⟨(⟨j.1 + t, by omega⟩ : Fin (L - 1)).1 + 1, hjt⟩ hidx
        rw [RankData.expVec_succ, RankData.expVec_succ] at hexp
        rw [RankData.tailFrom_apply, RankData.tailFrom_apply]
        apply PNat.eq
        have hpos1 : 0 < ((Γ.rankDataOfNode hL T).cont ⟨j.1 + t, by omega⟩ : ℕ) :=
          ((Γ.rankDataOfNode hL T).cont ⟨j.1 + t, by omega⟩).2
        have hpos2 : 0 < (r.1.cont ⟨j.1 + t, by omega⟩ : ℕ) :=
          (r.1.cont ⟨j.1 + t, by omega⟩).2
        dsimp only at hexp ⊢
        omega
      rw [← Γ.ordRank_ancestor_eq_expVec_rankDataOfNode hL T j, htailEq,
        Γ.ancestor_nodeOfRankData hL r j.castSucc, Γ.ancestor_nodeOfRankData hL r j.succ]
      exact (Γ.pathOfRankData_step hL r.1 r.2 j).2
    · exact ih j (by omega)

@[simp]
theorem rankDataOfNode_nodeOfRankData (hL : 1 ≤ L) (r : Γ.AdmissibleRankData hL) :
    Γ.rankDataOfNode hL (Γ.nodeOfRankData hL r) = r.1 :=
  congrArg Subtype.val (Γ.admissibleRankDataOfNode_nodeOfRankData hL r)

/-- **Bijection between final nodes and admissible rank data** (`prop:bijection`, first arrow of
`eq:bijection`). -/
def finalNodeEquivAdmissibleRankData (hL : 1 ≤ L) :
    Γ.FinalNode ≃ Γ.AdmissibleRankData hL where
  toFun := Γ.admissibleRankDataOfNode hL
  invFun := Γ.nodeOfRankData hL
  left_inv := Γ.nodeOfRankData_admissibleRankDataOfNode hL
  right_inv := Γ.admissibleRankDataOfNode_nodeOfRankData hL

@[simp]
theorem finalNodeEquivAdmissibleRankData_apply (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.finalNodeEquivAdmissibleRankData hL T = Γ.admissibleRankDataOfNode hL T := by
  rfl

@[simp]
theorem finalNodeEquivAdmissibleRankData_symm_apply (hL : 1 ≤ L) (r : Γ.AdmissibleRankData hL) :
    (Γ.finalNodeEquivAdmissibleRankData hL).symm r = Γ.nodeOfRankData hL r := by
  rfl

end Bijection

end DegeneracyGraph

/-! ### Kemp–Ramgoolam graph monomials $\mathbf{Monom}(d_2,\dots,d_L)$ and $\mathcal{S}$ -/

/-- Multivariate monomial $(C_1)^a (C_2)^{d_2 - 1} \cdots (C_L)^{d_L - 1} \in R[C_1,\dots,C_L]$
associated with rank data $r = (a, d_2, \dots, d_L)$. -/
noncomputable def graphMonomialPoly (R : Type*) [CommSemiring R] {L : ℕ} (r : RankData L) :
    MvPolynomial (Fin L) R :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r.expVec) 1

theorem graphMonomialPoly_def (R : Type*) [CommSemiring R] {L : ℕ} (r : RankData L) :
    graphMonomialPoly R r = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r.expVec) 1 := by
  rfl

/-- Explicit product form $(C_1)^a \prod_{j=2}^L (C_j)^{d_j - 1}$ of `graphMonomialPoly`. -/
theorem graphMonomialPoly_eq_mul_prod (R : Type*) [CommSemiring R] {L : ℕ} (hL : 1 ≤ L)
    (r : RankData L) :
    graphMonomialPoly R r =
      MvPolynomial.X ⟨0, hL⟩ ^ r.a *
        ∏ j : Fin (L - 1), MvPolynomial.X ⟨j.1 + 1, by omega⟩ ^ ((r.cont j : ℕ) - 1) := by
  rw [graphMonomialPoly_def, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  · obtain ⟨m, hmEq⟩ := Nat.exists_eq_add_of_le hL
    have hm1 : L = m + 1 := by omega
    subst hm1
    have hlhs : (∏ i : Fin (m + 1),
        MvPolynomial.X (R := R) i ^ (Finsupp.equivFunOnFinite.symm r.expVec) i) =
        ∏ i : Fin (m + 1), MvPolynomial.X (R := R) i ^ r.expVec i := rfl
    rw [hlhs, Fin.prod_univ_succ]
    congr 1
  · intro i; simp

/-- Total degree of `graphMonomialPoly R r` over a nontrivial commutative semiring equals
$\sum_{i=1}^L e_i$. -/
@[simp]
theorem totalDegree_graphMonomialPoly (R : Type*) [CommSemiring R] [Nontrivial R] {L : ℕ}
    (r : RankData L) :
    (graphMonomialPoly R r).totalDegree = ∑ i : Fin L, r.expVec i := by
  rw [graphMonomialPoly_def, MvPolynomial.totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rfl

/-- `graphMonomialPoly R` is injective over any nontrivial commutative semiring ($L \ge 1$). -/
theorem graphMonomialPoly_injective (R : Type*) [CommSemiring R] [Nontrivial R] {L : ℕ}
    (hL : 1 ≤ L) :
    Function.Injective (graphMonomialPoly R (L := L)) := by
  intro r₁ r₂ h
  classical
  have hc : (graphMonomialPoly R r₁).coeff (Finsupp.equivFunOnFinite.symm r₂.expVec) =
      (graphMonomialPoly R r₂).coeff (Finsupp.equivFunOnFinite.symm r₂.expVec) :=
    congrArg (fun p : MvPolynomial (Fin L) R ↦ p.coeff (Finsupp.equivFunOnFinite.symm r₂.expVec)) h
  rw [graphMonomialPoly_def, graphMonomialPoly_def, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial] at hc
  simp only [↓reduceIte] at hc
  split_ifs at hc with hsupp
  · exact RankData.expVec_injective hL (Finsupp.equivFunOnFinite.symm.injective hsupp)
  · exact absurd hc.symm one_ne_zero

namespace DegeneracyGraph

section Monomials

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Graph monomial $m_T = (C_1)^a (C_2)^{d_2 - 1} \cdots (C_L)^{d_L - 1}$ of a final node
$T \in V_L$. -/
noncomputable def graphMonomial (R : Type*) [CommSemiring R] (hL : 1 ≤ L) (T : Γ.FinalNode) :
    MvPolynomial (Fin L) R :=
  graphMonomialPoly R (Γ.rankDataOfNode hL T)

theorem graphMonomial_def (R : Type*) [CommSemiring R] (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.graphMonomial R hL T = graphMonomialPoly R (Γ.rankDataOfNode hL T) := by
  rfl

/-- Slice $\mathbf{Monom}(d_2, \dots, d_L)$ (`eq:Monom`), empty when $S^{(1)}_{[d_2,\dots,d_L]}$ is
empty. -/
noncomputable def monomSet (R : Type*) [CommSemiring R] (hL : 1 ≤ L) (d : Fin (L - 1) → ℕ+) :
    Finset (MvPolynomial (Fin L) R) := by
  classical
  exact (Finset.range (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ d).card).image
    (fun a ↦ graphMonomialPoly R ⟨a, d⟩)

theorem monomSet_def (R : Type*) [CommSemiring R] [DecidableEq (MvPolynomial (Fin L) R)]
    (hL : 1 ≤ L) (d : Fin (L - 1) → ℕ+) :
    Γ.monomSet R hL d =
      (Finset.range (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ d).card).image
        (fun a ↦ graphMonomialPoly R ⟨a, d⟩) := by
  ext p
  unfold monomSet
  simp

@[simp]
theorem monomSet_eq_empty_iff (R : Type*) [CommSemiring R] (hL : 1 ≤ L)
    (d : Fin (L - 1) → ℕ+) :
    Γ.monomSet R hL d = ∅ ↔ ¬Γ.IsAdmissibleTuple hL d := by
  classical
  rw [Γ.monomSet_def R hL d]
  simp [IsAdmissibleTuple, Finset.not_nonempty_iff_eq_empty]

/-- Distinct continuation tuples yield disjoint monomial slices $\mathbf{Monom}(d)$. -/
theorem disjoint_monomSet (R : Type*) [CommSemiring R] [Nontrivial R] (hL : 1 ≤ L)
    {d₁ d₂ : Fin (L - 1) → ℕ+} (hne : d₁ ≠ d₂) :
    Disjoint (Γ.monomSet R hL d₁) (Γ.monomSet R hL d₂) := by
  classical
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [Γ.monomSet_def R hL d₁, Finset.mem_image] at hm₁
  rw [Γ.monomSet_def R hL d₂, Finset.mem_image] at hm₂
  obtain ⟨a₁, _, rfl⟩ := hm₁
  obtain ⟨a₂, _, hEq⟩ := hm₂
  have hinj := graphMonomialPoly_injective R hL hEq
  exact hne (congrArg RankData.cont hinj).symm

/-- Finite set $\mathcal{S}$ of Kemp–Ramgoolam graph monomials (`eq:Mset`). -/
noncomputable def graphMonomialFinset (R : Type*) [CommSemiring R] (hL : 1 ≤ L) :
    Finset (MvPolynomial (Fin L) R) := by
  classical
  exact Finset.univ.image (Γ.graphMonomial R hL)

theorem graphMonomialFinset_def (R : Type*) [CommSemiring R]
    [DecidableEq (MvPolynomial (Fin L) R)] (hL : 1 ≤ L) :
    Γ.graphMonomialFinset R hL = Finset.univ.image (Γ.graphMonomial R hL) := by
  ext p
  unfold graphMonomialFinset
  simp

/-- Characterization of $\mathcal{S}$ matching `eq:Mset`: a polynomial lies in $\mathcal{S}$ iff
it equals $(C_1)^a (C_2)^{d_2 - 1} \cdots (C_L)^{d_L - 1}$ for admissible $(a, d_2, \dots, d_L)$. -/
theorem mem_graphMonomialFinset_iff (R : Type*) [CommSemiring R] (hL : 1 ≤ L)
    (p : MvPolynomial (Fin L) R) :
    p ∈ Γ.graphMonomialFinset R hL ↔
      ∃ r : RankData L, Γ.IsAdmissibleRankData hL r ∧ p = graphMonomialPoly R r := by
  classical
  rw [Γ.graphMonomialFinset_def R hL, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, _, rfl⟩
    exact ⟨Γ.rankDataOfNode hL T, Γ.isAdmissibleRankData_rankDataOfNode hL T, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨Γ.nodeOfRankData hL ⟨r, hr⟩, Finset.mem_univ _, ?_⟩
    rw [graphMonomial_def, Γ.rankDataOfNode_nodeOfRankData hL ⟨r, hr⟩]

/-- Downward closure of admissible exponent vectors (`eq:Smonotonicity` & §5): if $e' \le e$
coordinatewise and $e$ is the exponent vector of an admissible rank-data tuple, then $e'$ is also
the exponent vector of an admissible rank-data tuple. -/
theorem isAdmissibleRankData_ofExpVec_of_le (hL : 1 ≤ L) {e' e : Fin L → ℕ} (hle : e' ≤ e)
    (he : Γ.IsAdmissibleRankData hL (RankData.ofExpVec hL e)) :
    Γ.IsAdmissibleRankData hL (RankData.ofExpVec hL e') := by
  rw [isAdmissibleRankData_iff_lt] at he ⊢
  have hcont : (RankData.ofExpVec hL e').cont ≤ (RankData.ofExpVec hL e).cont := by
    intro j
    change ((RankData.ofExpVec hL e').cont j : ℕ) ≤ ((RankData.ofExpVec hL e).cont j : ℕ)
    simp only [RankData.ofExpVec, Nat.succPNat_coe]
    exact Nat.add_le_add_right (hle ⟨j.1 + 1, by omega⟩) 1
  have hsub := Γ.survivingSet_anti (⟨0, hL⟩ : Fin L).succ hcont
  calc (RankData.ofExpVec hL e').a = e' ⟨0, hL⟩ := rfl
    _ ≤ e ⟨0, hL⟩ := hle ⟨0, hL⟩
    _ < (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ (RankData.ofExpVec hL e).cont).card := he
    _ ≤ (Γ.survivingSet (⟨0, hL⟩ : Fin L).succ (RankData.ofExpVec hL e').cont).card :=
      Finset.card_le_card hsub

/-- **Bijection between final nodes $V_L$ and Kemp–Ramgoolam graph monomials $\mathcal{S}$**
(`prop:bijection`, `eq:bijection`). -/
noncomputable def finalNodeEquivGraphMonomials (R : Type*) [CommSemiring R] [Nontrivial R]
    (hL : 1 ≤ L) :
    Γ.FinalNode ≃ Γ.graphMonomialFinset R hL := by
  classical
  exact Equiv.ofBijective
    (fun T ↦ ⟨Γ.graphMonomial R hL T, by
      rw [Γ.graphMonomialFinset_def R hL]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ T)⟩)
    ⟨fun T₁ T₂ h ↦ by
      have hpoly : graphMonomialPoly R (Γ.rankDataOfNode hL T₁) =
          graphMonomialPoly R (Γ.rankDataOfNode hL T₂) := congrArg Subtype.val h
      have hr : Γ.admissibleRankDataOfNode hL T₁ = Γ.admissibleRankDataOfNode hL T₂ :=
        Subtype.ext (graphMonomialPoly_injective R hL hpoly)
      exact (Γ.finalNodeEquivAdmissibleRankData hL).injective hr,
     fun ⟨p, hp⟩ ↦ by
      rw [Γ.graphMonomialFinset_def R hL] at hp
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨T, rfl⟩⟩

/-- **Cardinality of the graph monomial set**: $|\mathcal{S}| = D_L$ (`prop:bijection`). -/
theorem card_graphMonomialFinset (R : Type*) [CommSemiring R] [Nontrivial R] (hL : 1 ≤ L) :
    (Γ.graphMonomialFinset R hL).card = Γ.layerCard (Fin.last L) := by
  classical
  have hcard := Fintype.card_congr (Γ.finalNodeEquivGraphMonomials R hL)
  simpa [Fintype.card_coe] using hcard.symm

end Monomials

end DegeneracyGraph

end Papers.arxiv_2610_20368
