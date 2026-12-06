module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Zhou, Hua Sun, "On the Computation
   Rate of All-Reduce", arXiv:2602.22482 (v1), https://arxiv.org/abs/2602.22482. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22482.Model
public import Papers.arxiv_2602_22482.TreesAndLP
public import Papers.arxiv_2602_22482.CutSetBound
public import Papers.arxiv_2602_22482.PipelinedAchievability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cut-Edges, $1$-MAC-BC Networks, and Bi-Directed Spanning Trees

Exact characterization of the All-Reduce computation rate $R^* = \overline{R} = \underline{R}$
for rooted MAC-BC networks, $1$-MAC-BC networks, cut-set-aligned linear combinations of
$1$-MAC-BC networks (Theorem 3), and arbitrary bi-directed spanning tree networks.

## Main declarations

- `Papers.arxiv_2602_22482.IsOutCutEdge`, `Papers.arxiv_2602_22482.IsInCutEdge`,
  `Papers.arxiv_2602_22482.IsCutEdge`, `Papers.arxiv_2602_22482.exists_outCutEdge`,
  `Papers.arxiv_2602_22482.exists_inCutEdge`, `Papers.arxiv_2602_22482.exists_isCutEdge`,
  `Papers.arxiv_2602_22482.cutSetBound_le_one_of_isCutEdge`,
  `Papers.arxiv_2602_22482.lpLowerBound_le_cutSetBound`,
  `Papers.arxiv_2602_22482.rootedMACBC_rate_eq_one`: existence of outgoing and incoming
  cut-edges in every rooted MAC-BC network on $K \ge 2$ nodes and optimality $R^* = 1$.
- `Papers.arxiv_2602_22482.IsOneMACBCWith`, `Papers.arxiv_2602_22482.IsOneMACBC`,
  `Papers.arxiv_2602_22482.IsOutOneMACBC`, `Papers.arxiv_2602_22482.IsInOneMACBC`,
  `Papers.arxiv_2602_22482.IsCutSetOneMACBC`,
  `Papers.arxiv_2602_22482.oneMACBC_rate_eq_one`: Definition 4 (`1`-MAC-BC networks),
  oriented and cut-set variants, and optimality $R^* = \underline{R} = \overline{R} = 1$.
- `Papers.arxiv_2602_22482.sum_cutSetOneMACBC_rate`,
  `Papers.arxiv_2602_22482.sum_outOneMACBC_rate`,
  `Papers.arxiv_2602_22482.sum_inOneMACBC_rate`,
  `Papers.arxiv_2602_22482.sum_cutSetOneMACBC_real_rate`,
  `Papers.arxiv_2602_22482.sum_outOneMACBC_real_rate`,
  `Papers.arxiv_2602_22482.sum_inOneMACBC_real_rate`: repaired Theorem 3 for
  cut-set-aligned linear combinations of $1$-MAC-BC networks.
- `Papers.arxiv_2602_22482.oneMACBCCounterexample₁`,
  `Papers.arxiv_2602_22482.oneMACBCCounterexample₂`,
  `Papers.arxiv_2602_22482.two_lt_maxComputationRate_counterexampleSum`: 3-node counterexample
  showing that mixing an outgoing $1$-MAC-BC network and an incoming $1$-MAC-BC network on the
  same link $0 \to 1$ yields $R^* = 12 > 2$.
- `Papers.arxiv_2602_22482.IsBidirectedTreeNetwork`,
  `Papers.arxiv_2602_22482.bidirectedTreeMinBw`,
  `Papers.arxiv_2602_22482.bidirectedTree_rate_eq_minBw`,
  `Papers.arxiv_2602_22482.fig4aNetwork`,
  `Papers.arxiv_2602_22482.fig4bNetwork`,
  `Papers.arxiv_2602_22482.fig4dNetwork`,
  `Papers.arxiv_2602_22482.fig4aNetwork_rate_eq_three`,
  `Papers.arxiv_2602_22482.fig6TreeNetwork`: bi-directed spanning tree capacity theorem
  $R^* = \min_{e} \beta_e$ and Figure 4 / Figure 6 instantiations.

## Source correspondence

Corresponds to Section 3.3 (`A Class of Networks where R^* = \overline{R} = \underline{R}`,
Definition 4 at `main.tex:470`, Theorem 3 at `main.tex:543`, Figure 4, and the bi-directed tree
capacity result in Figure 6) of `arXiv:2602.22482v1`.

## Formalization Notes

In `arXiv:2602.22482v1`, Section 3.3, Theorem 3 (`main.tex:543–550`) states that for any $U$
$1$-MAC-BC networks $\mathcal{N}_{MB}^1, \dots, \mathcal{N}_{MB}^U$ sharing the same cut-edge
$i^* \to j^*$, the combination $\sum_{u=1}^U \lambda_u \vec{\beta}_{MB}^u$ has computation rate
$\sum_{u=1}^U \lambda_u$, claiming in the proof that $i^* \to j^*$ continues to be a cut-edge of
the combined network. Because Definition 4 allows $i^* \to j^*$ to be either an outgoing cut-edge at
$i^*$ or an incoming cut-edge at $j^*$, combining one network where $i^* \to j^*$ is the unique
edge leaving $i^*$ (`oneMACBCCounterexample₁` on `Fin 3`, where $0 \to 1$ has bandwidth $1$ and
$0 \to 2$ has bandwidth $0$) with a second network where $i^* \to j^*$ is the unique edge entering
$j^*$ (`oneMACBCCounterexample₂` on `Fin 3`, where $0 \to 1$ has bandwidth $1$ and $2 \to 1$ has
bandwidth $0$) produces a network $N_1 + N_2$ in which $0 \to 1$ is neither an outgoing cut-edge
at $0$ (due to $0 \to 2$ of bandwidth $10$) nor an incoming cut-edge at $1$ (due to $2 \to 1$ of
bandwidth $10$), giving $R^*(N_1 + N_2) = 12 \neq 2$. Restricting to networks sharing a common
cut-set orientation (`IsCutSetOneMACBC`, or uniformly `IsOutOneMACBC` / `IsInOneMACBC`) restores
the equality $R^* = \sum_u \lambda_u$.
-/

public section

open Finset BigOperators

namespace Papers.arxiv_2602_22482

/-! ### 1. Cut-Edges and Optimality of Rooted MAC-BC Networks -/

section CutEdges

/-- A directed link `iStar → jStar` is an outgoing cut-edge of `N` if `N.bw iStar jStar = 1`
and `jStar` is the unique out-neighbor of `iStar` with nonzero bandwidth. -/
@[expose] def IsOutCutEdge {V : Type*} (N : Network V) (iStar jStar : V) : Prop :=
  N.bw iStar jStar = 1 ∧ ∀ j : V, j ≠ jStar → N.bw iStar j = 0

/-- Definitional unfolding of `IsOutCutEdge`. -/
lemma isOutCutEdge_def {V : Type*} (N : Network V) (iStar jStar : V) :
    IsOutCutEdge N iStar jStar ↔
      N.bw iStar jStar = 1 ∧ ∀ j : V, j ≠ jStar → N.bw iStar j = 0 := by rfl

/-- The endpoints of an outgoing cut-edge are distinct by looplessness. -/
theorem IsOutCutEdge.ne {V : Type*} {N : Network V} {iStar jStar : V}
    (h : IsOutCutEdge N iStar jStar) : iStar ≠ jStar := by
  rintro rfl
  have h0 := N.loopless iStar
  rw [h.1] at h0
  exact Nat.one_ne_zero h0

/-- A directed link `iStar → jStar` is an incoming cut-edge of `N` if `N.bw iStar jStar = 1`
and `iStar` is the unique in-neighbor of `jStar` with nonzero bandwidth. -/
@[expose] def IsInCutEdge {V : Type*} (N : Network V) (iStar jStar : V) : Prop :=
  N.bw iStar jStar = 1 ∧ ∀ i : V, i ≠ iStar → N.bw i jStar = 0

/-- Definitional unfolding of `IsInCutEdge`. -/
lemma isInCutEdge_def {V : Type*} (N : Network V) (iStar jStar : V) :
    IsInCutEdge N iStar jStar ↔
      N.bw iStar jStar = 1 ∧ ∀ i : V, i ≠ iStar → N.bw i jStar = 0 := by rfl

/-- The endpoints of an incoming cut-edge are distinct by looplessness. -/
theorem IsInCutEdge.ne {V : Type*} {N : Network V} {iStar jStar : V}
    (h : IsInCutEdge N iStar jStar) : iStar ≠ jStar := by
  rintro rfl
  have h0 := N.loopless iStar
  rw [h.1] at h0
  exact Nat.one_ne_zero h0

/-- A directed link `iStar → jStar` is a cut-edge of `N` if it is either an outgoing cut-edge
at `iStar` or an incoming cut-edge at `jStar`. -/
@[expose] def IsCutEdge {V : Type*} (N : Network V) (iStar jStar : V) : Prop :=
  IsOutCutEdge N iStar jStar ∨ IsInCutEdge N iStar jStar

/-- Definitional unfolding of `IsCutEdge`. -/
lemma isCutEdge_def {V : Type*} (N : Network V) (iStar jStar : V) :
    IsCutEdge N iStar jStar ↔
      IsOutCutEdge N iStar jStar ∨ IsInCutEdge N iStar jStar := by rfl

/-- The endpoints of a cut-edge are distinct by looplessness. -/
theorem IsCutEdge.ne {V : Type*} {N : Network V} {iStar jStar : V}
    (h : IsCutEdge N iStar jStar) : iStar ≠ jStar :=
  h.elim IsOutCutEdge.ne IsInCutEdge.ne

private lemma exists_child_to_root {V : Type*} [Fintype V]
    (T : RootedMACTree V) (hK : 2 ≤ Fintype.card V) :
    ∃ v : V, v ≠ T.root ∧ T.parent v = T.root := by
  classical
  have hcard : 0 < (Finset.univ.erase T.root).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ T.root), Finset.card_univ]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
  have hu_ne : u ≠ T.root := (Finset.mem_erase.mp hu).1
  suffices h : ∀ (d : ℕ) (w : V), T.depth w = d → w ≠ T.root →
      ∃ v : V, v ≠ T.root ∧ T.parent v = T.root from
    h (T.depth u) u rfl hu_ne
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hdw hw
    by_cases hp : T.parent w = T.root
    · exact ⟨w, hw, hp⟩
    · have hstep := T.depth_parent_add_one hw
      exact ih (T.depth (T.parent w)) (by omega) (T.parent w) rfl hp

private lemma exists_entry_eq_one_of_sum_eq_one {V : Type*} [Fintype V]
    (hK : 2 ≤ Fintype.card V) (f : V → ℕ) (hge : ∀ i : V, 1 ≤ f i)
    (hsum : (∑ i : V, f i) = 2 * (Fintype.card V - 1)) :
    ∃ iStar : V, f iStar = 1 := by
  by_contra hall
  push Not at hall
  have h2 : ∀ i : V, 2 ≤ f i := fun i ↦ by
    have h1 := hge i
    have hne := hall i
    omega
  have hle : 2 * Fintype.card V ≤ ∑ i : V, f i := by
    calc
      2 * Fintype.card V = ∑ _i : V, 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ i : V, f i := Finset.sum_le_sum fun i _ ↦ h2 i
  omega

private lemma exists_unique_one_of_sum_eq_one {V : Type*} [Fintype V]
    (g : V → ℕ) (hg : (∑ j : V, g j) = 1) :
    ∃ jStar : V, g jStar = 1 ∧ ∀ j : V, j ≠ jStar → g j = 0 := by
  classical
  have hne0 : (∑ j ∈ Finset.univ, g j) ≠ 0 := by omega
  obtain ⟨jStar, _, hjStar⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hsplit : g jStar + ∑ j ∈ Finset.univ.erase jStar, g j = 1 := by
    rw [Finset.add_sum_erase Finset.univ g (Finset.mem_univ jStar)]
    exact hg
  have hval : g jStar = 1 := by omega
  have hrest : (∑ j ∈ Finset.univ.erase jStar, g j) = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hrest
  exact ⟨jStar, hval, fun j hj ↦ hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩

/-- Every rooted MAC-BC network on at least two nodes has an outgoing cut-edge. -/
theorem exists_outCutEdge {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V) :
    ∃ iStar jStar : V, IsOutCutEdge T.toNetwork iStar jStar := by
  have hout_ge : ∀ i : V, 1 ≤ ∑ j : V, T.toNetwork.bw i j := by
    intro i
    by_cases hi : i = T.macTree.root
    · obtain ⟨v, hv_ne, hv_p⟩ := exists_child_to_root T.bcTree.toMACTree hK
      have hbc : T.bcTree.toNetwork.bw i v = 1 := by
        have h1 := T.bcTree.toNetwork_bw_parent hv_ne
        have hp : T.bcTree.parent v = i := by
          calc
            T.bcTree.parent v = T.bcTree.toMACTree.parent v := rfl
            _ = T.bcTree.toMACTree.root := hv_p
            _ = T.bcTree.root := rfl
            _ = T.macTree.root := T.same_root.symm
            _ = i := hi.symm
        rwa [hp] at h1
      have hle : T.toNetwork.bw i v ≤ ∑ j : V, T.toNetwork.bw i j :=
        Finset.single_le_sum (f := fun j ↦ T.toNetwork.bw i j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      rw [RootedMACBC.toNetwork_bw, hbc] at hle
      omega
    · have hmac : T.macTree.toNetwork.bw i (T.macTree.parent i) = 1 :=
        T.macTree.toNetwork_bw_parent hi
      have hle : T.toNetwork.bw i (T.macTree.parent i) ≤ ∑ j : V, T.toNetwork.bw i j :=
        Finset.single_le_sum (f := fun j ↦ T.toNetwork.bw i j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (T.macTree.parent i))
      rw [RootedMACBC.toNetwork_bw, hmac] at hle
      omega
  have hsum : (∑ i : V, ∑ j : V, T.toNetwork.bw i j) = 2 * (Fintype.card V - 1) := by
    rw [← Network.totalBw_def, totalBw_rootedMACBC]
  obtain ⟨iStar, hiStar⟩ :=
    exists_entry_eq_one_of_sum_eq_one hK (fun i ↦ ∑ j : V, T.toNetwork.bw i j) hout_ge hsum
  obtain ⟨jStar, hj1, hj0⟩ := exists_unique_one_of_sum_eq_one (T.toNetwork.bw iStar) hiStar
  exact ⟨iStar, jStar, hj1, hj0⟩

/-- Every rooted MAC-BC network on at least two nodes has an incoming cut-edge. -/
theorem exists_inCutEdge {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V) :
    ∃ iStar jStar : V, IsInCutEdge T.toNetwork iStar jStar := by
  have hin_ge : ∀ j : V, 1 ≤ ∑ i : V, T.toNetwork.bw i j := by
    intro j
    by_cases hj : j = T.bcTree.root
    · obtain ⟨u, hu_ne, hu_p⟩ := exists_child_to_root T.macTree hK
      have hmac : T.macTree.toNetwork.bw u j = 1 := by
        have h1 := T.macTree.toNetwork_bw_parent hu_ne
        have hp : T.macTree.parent u = j := by
          calc
            T.macTree.parent u = T.macTree.root := hu_p
            _ = T.bcTree.root := T.same_root
            _ = j := hj.symm
        rwa [hp] at h1
      have hle : T.toNetwork.bw u j ≤ ∑ i : V, T.toNetwork.bw i j :=
        Finset.single_le_sum (f := fun i ↦ T.toNetwork.bw i j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      rw [RootedMACBC.toNetwork_bw, hmac] at hle
      omega
    · have hbc : T.bcTree.toNetwork.bw (T.bcTree.parent j) j = 1 :=
        T.bcTree.toNetwork_bw_parent hj
      have hle : T.toNetwork.bw (T.bcTree.parent j) j ≤ ∑ i : V, T.toNetwork.bw i j :=
        Finset.single_le_sum (f := fun i ↦ T.toNetwork.bw i j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (T.bcTree.parent j))
      rw [RootedMACBC.toNetwork_bw, hbc] at hle
      omega
  have hsum : (∑ j : V, ∑ i : V, T.toNetwork.bw i j) = 2 * (Fintype.card V - 1) := by
    rw [Finset.sum_comm, ← Network.totalBw_def, totalBw_rootedMACBC]
  obtain ⟨jStar, hjStar⟩ :=
    exists_entry_eq_one_of_sum_eq_one hK (fun j ↦ ∑ i : V, T.toNetwork.bw i j) hin_ge hsum
  obtain ⟨iStar, hi1, hi0⟩ :=
    exists_unique_one_of_sum_eq_one (fun i ↦ T.toNetwork.bw i jStar) hjStar
  exact ⟨iStar, jStar, hi1, hi0⟩

/-- Every rooted MAC-BC network on at least two nodes admits a cut-edge. -/
theorem exists_isCutEdge {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V) :
    ∃ iStar jStar : V, IsCutEdge T.toNetwork iStar jStar := by
  obtain ⟨iStar, jStar, h⟩ := exists_outCutEdge T hK
  exact ⟨iStar, jStar, Or.inl h⟩

/-- Any network admitting a cut-edge has cut-set upper bound at most `1`. -/
theorem cutSetBound_le_one_of_isCutEdge {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) {iStar jStar : V}
    (h : IsCutEdge N iStar jStar) : cutSetBound N hK ≤ 1 := by
  rcases h with hout | hin
  · have hne : ({iStar} : Finset V).Nonempty := Finset.singleton_nonempty iStar
    have hnu : ({iStar} : Finset V) ≠ Finset.univ := fun huniv ↦
      hout.ne.symm (Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ jStar))
    have hcap : cutCapacity N {iStar} = 1 := by
      rw [cutCapacity_def, Finset.sum_singleton]
      have hj_mem : jStar ∈ Finset.univ \ ({iStar} : Finset V) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ jStar, Finset.notMem_singleton.mpr hout.ne.symm⟩
      rw [← Finset.add_sum_erase _ _ hj_mem, hout.1]
      have hzero :
          (∑ j ∈ (Finset.univ \ ({iStar} : Finset V)).erase jStar, N.bw iStar j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hout.2 j (Finset.mem_erase.mp hj).1
      omega
    exact (cutSetBound_le_cutCapacity N hK hne hnu).trans_eq (by exact_mod_cast hcap)
  · have hne : (Finset.univ.erase jStar).Nonempty :=
      ⟨iStar, Finset.mem_erase.mpr ⟨hin.ne, Finset.mem_univ iStar⟩⟩
    have hnu : Finset.univ.erase jStar ≠ Finset.univ := by
      intro huniv
      have hnot : jStar ∉ Finset.univ.erase jStar := Finset.notMem_erase jStar Finset.univ
      rw [huniv] at hnot
      exact hnot (Finset.mem_univ jStar)
    have hcap : cutCapacity N (Finset.univ.erase jStar) = 1 := by
      rw [cutCapacity_def]
      have hsdiff : Finset.univ \ Finset.univ.erase jStar = {jStar} := by
        ext x
        simp
      rw [hsdiff]
      simp_rw [Finset.sum_singleton]
      have hi_mem : iStar ∈ Finset.univ.erase jStar :=
        Finset.mem_erase.mpr ⟨hin.ne, Finset.mem_univ iStar⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, hin.1]
      have hzero :
          (∑ i ∈ (Finset.univ.erase jStar).erase iStar, N.bw i jStar) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hin.2 i (Finset.mem_erase.mp hi).1
      omega
    exact (cutSetBound_le_cutCapacity N hK hne hnu).trans_eq (by exact_mod_cast hcap)

private lemma exists_mac_crossing {V : Type*} (T : RootedMACTree V) {S : Finset V}
    (hr : T.root ∉ S) {i : V} (hi : i ∈ S) :
    ∃ u ∈ S, ∃ v ∉ S, T.parent u = v ∧ u ≠ T.root := by
  suffices h : ∀ (d : ℕ) (w : V), T.depth w = d → w ∈ S →
      ∃ u ∈ S, ∃ v ∉ S, T.parent u = v ∧ u ≠ T.root from
    h (T.depth i) i rfl hi
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hdw hw
    have hw_ne : w ≠ T.root := fun heq ↦ hr (heq ▸ hw)
    by_cases hp : T.parent w ∈ S
    · have hstep := T.depth_parent_add_one hw_ne
      exact ih (T.depth (T.parent w)) (by omega) (T.parent w) rfl hp
    · exact ⟨w, hw, T.parent w, hp, rfl, hw_ne⟩

private lemma one_le_cutCapacity_rootedMACBC {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    1 ≤ cutCapacity T.toNetwork S := by
  rw [cutCapacity_def]
  by_cases hr : T.bcTree.root ∈ S
  · have hj₀ : ∃ j : V, j ∉ S := by
      by_contra hall
      push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j₀, hj₀⟩ := hj₀
    have hcross : ∃ u ∈ S, ∃ v ∉ S, T.bcTree.parent v = u ∧ v ≠ T.bcTree.root := by
      suffices h : ∀ (d : ℕ) (w : V), T.bcTree.depth w = d → w ∉ S →
          ∃ u ∈ S, ∃ v ∉ S, T.bcTree.parent v = u ∧ v ≠ T.bcTree.root from
        h (T.bcTree.depth j₀) j₀ rfl hj₀
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro w hdw hw
        have hw_ne : w ≠ T.bcTree.root := fun heq ↦ hw (heq ▸ hr)
        by_cases hp : T.bcTree.parent w ∈ S
        · exact ⟨T.bcTree.parent w, hp, w, hw, rfl, hw_ne⟩
        · have hstep := T.bcTree.depth_parent_add_one hw_ne
          exact ih (T.bcTree.depth (T.bcTree.parent w)) (by omega) (T.bcTree.parent w) rfl hp
    obtain ⟨u, hu, v, hv, hp, hv_ne⟩ := hcross
    have hbw : T.bcTree.toNetwork.bw u v = 1 :=
      (T.bcTree.toNetwork_bw_eq_one_iff u v).mpr ⟨hv_ne, hp.symm⟩
    have hv_mem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    have hle1 : T.toNetwork.bw u v ≤ ∑ j ∈ Finset.univ \ S, T.toNetwork.bw u j :=
      Finset.single_le_sum (f := fun j ↦ T.toNetwork.bw u j) (fun _ _ ↦ Nat.zero_le _) hv_mem
    have hle2 :
        (∑ j ∈ Finset.univ \ S, T.toNetwork.bw u j) ≤
          ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, T.toNetwork.bw i j :=
      Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.univ \ S, T.toNetwork.bw i j)
        (fun _ _ ↦ Nat.zero_le _) hu
    rw [RootedMACBC.toNetwork_bw, hbw] at hle1
    omega
  · have hrM : T.macTree.root ∉ S := fun h ↦ hr (T.same_root ▸ h)
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨u, hu, v, hv, hp, hu_ne⟩ := exists_mac_crossing T.macTree hrM hi₀
    have hbw : T.macTree.toNetwork.bw u v = 1 :=
      (T.macTree.toNetwork_bw_eq_one_iff u v).mpr ⟨hu_ne, hp.symm⟩
    have hv_mem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    have hle1 : T.toNetwork.bw u v ≤ ∑ j ∈ Finset.univ \ S, T.toNetwork.bw u j :=
      Finset.single_le_sum (f := fun j ↦ T.toNetwork.bw u j) (fun _ _ ↦ Nat.zero_le _) hv_mem
    have hle2 :
        (∑ j ∈ Finset.univ \ S, T.toNetwork.bw u j) ≤
          ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, T.toNetwork.bw i j :=
      Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.univ \ S, T.toNetwork.bw i j)
        (fun _ _ ↦ Nat.zero_le _) hu
    rw [RootedMACBC.toNetwork_bw, hbw] at hle1
    omega

/-- Weak duality between the Reduce-and-Broadcast LP lower bound and the cut-set upper bound:
`lpLowerBound N ≤ cutSetBound N hK` for every network on at least two nodes. -/
theorem lpLowerBound_le_cutSetBound {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hK : 2 ≤ Fintype.card V) :
    lpLowerBound N ≤ cutSetBound N hK := by
  rw [lpLowerBound_def]
  refine csSup_le ⟨0, 0, zero_isLPFeasible N, by rw [lpObjective_def]; simp⟩ ?_
  rintro r ⟨lam, hlam, rfl⟩
  rw [le_cutSetBound_iff]
  intro S hne hnu
  rw [lpObjective_def, cutCapacity_def]
  push_cast
  calc
    (∑ T : RootedMACBC V, lam T)
      = ∑ T : RootedMACBC V, lam T * 1 := by simp
    _ ≤ ∑ T : RootedMACBC V, lam T * (cutCapacity T.toNetwork S : ℝ) := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast one_le_cutCapacity_rootedMACBC T hne hnu) (hlam.1 T)
    _ = ∑ T : RootedMACBC V, ∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
          lam T * (T.toNetwork.bw i j : ℝ) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [cutCapacity_def]
        push_cast
        simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ S, ∑ T : RootedMACBC V, ∑ j ∈ Finset.univ \ S,
          lam T * (T.toNetwork.bw i j : ℝ) := Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, ∑ T : RootedMACBC V,
          lam T * (T.toNetwork.bw i j : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (N.bw i j : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hlam.2 i j

/-- Every rooted MAC-BC network on at least two nodes has maximum computation rate `1`. -/
theorem rootedMACBC_rate_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F] [Finite F] :
    maxComputationRate T.toNetwork F = 1 := by
  obtain ⟨_, _, hcut⟩ := exists_isCutEdge T hK
  exact le_antisymm
    ((maxComputationRate_le_cutSetBound T.toNetwork hK F).trans
      (cutSetBound_le_one_of_isCutEdge hK hcut))
    (one_le_maxComputationRate_rootedMACBC T hK F)

/-- Every rooted MAC-BC network on at least two nodes has LP lower bound `1`. -/
theorem rootedMACBC_lpLowerBound_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V) :
    lpLowerBound T.toNetwork = 1 := by
  have hle : lpLowerBound T.toNetwork ≤ 1 := by
    have h1 := lpLowerBound_le_totalBw_div T.toNetwork hK
    rw [totalBw_rootedMACBC] at h1
    have hK' : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hK
    have hpos : (0 : ℝ) < 2 * ((Fintype.card V : ℝ) - 1) := by linarith
    have hnum : ((2 * (Fintype.card V - 1) : ℕ) : ℝ) = 2 * ((Fintype.card V : ℝ) - 1) := by
      have h1' : 1 ≤ Fintype.card V := by omega
      push_cast [Nat.cast_sub h1']
      ring
    rw [hnum, div_self hpos.ne'] at h1
    exact h1
  have hge : 1 ≤ lpLowerBound T.toNetwork := by
    have hfam := le_lpLowerBound_of_family (N := T.toNetwork) hK
      (fun _ : Unit ↦ T) (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (fun i j ↦ by simp)
    simpa using hfam
  exact le_antisymm hle hge

/-- Every rooted MAC-BC network on at least two nodes has cut-set upper bound `1`. -/
theorem rootedMACBC_cutSetBound_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACBC V) (hK : 2 ≤ Fintype.card V) :
    cutSetBound T.toNetwork hK = 1 := by
  obtain ⟨_, _, hcut⟩ := exists_isCutEdge T hK
  have hle := cutSetBound_le_one_of_isCutEdge hK hcut
  have hge : 1 ≤ cutSetBound T.toNetwork hK :=
    (rootedMACBC_lpLowerBound_eq_one T hK).ge.trans
      (lpLowerBound_le_cutSetBound T.toNetwork hK)
  exact le_antisymm hle hge

end CutEdges

/-! ### 2. $1$-MAC-BC Networks -/

section OneMACBC

/-- `N` is a `1`-MAC-BC network induced by rooted MAC-BC tree `T` with cut-edge `iStar → jStar`
when `iStar → jStar` is a cut-edge of `T.toNetwork`, `N` vanishes wherever `T.toNetwork` vanishes,
`N.bw iStar jStar = 1`, and `T.toNetwork ≤ N`. -/
@[expose] def IsOneMACBCWith {V : Type*} [DecidableEq V] (N : Network V)
    (T : RootedMACBC V) (iStar jStar : V) : Prop :=
  IsCutEdge T.toNetwork iStar jStar ∧
    (∀ i j : V, T.toNetwork.bw i j = 0 → N.bw i j = 0) ∧
    N.bw iStar jStar = 1 ∧
    T.toNetwork ≤ N

/-- Definitional unfolding of `IsOneMACBCWith`. -/
lemma isOneMACBCWith_def {V : Type*} [DecidableEq V] (N : Network V)
    (T : RootedMACBC V) (iStar jStar : V) :
    IsOneMACBCWith N T iStar jStar ↔
      IsCutEdge T.toNetwork iStar jStar ∧
        (∀ i j : V, T.toNetwork.bw i j = 0 → N.bw i j = 0) ∧
        N.bw iStar jStar = 1 ∧
        T.toNetwork ≤ N := by rfl

/-- `N` is a `1`-MAC-BC network with cut-edge `iStar → jStar` if it is induced by some rooted
MAC-BC network `T`. -/
@[expose] def IsOneMACBC {V : Type*} [DecidableEq V] (N : Network V)
    (iStar jStar : V) : Prop :=
  ∃ T : RootedMACBC V, IsOneMACBCWith N T iStar jStar

/-- Definitional unfolding of `IsOneMACBC`. -/
lemma isOneMACBC_def {V : Type*} [DecidableEq V] (N : Network V) (iStar jStar : V) :
    IsOneMACBC N iStar jStar ↔ ∃ T : RootedMACBC V, IsOneMACBCWith N T iStar jStar := by rfl

/-- `N` is an outgoing `1`-MAC-BC network with cut-edge `iStar → jStar` if it is induced by a
rooted MAC-BC network `T` for which `iStar → jStar` is an outgoing cut-edge at `iStar`. -/
@[expose] def IsOutOneMACBC {V : Type*} [DecidableEq V] (N : Network V)
    (iStar jStar : V) : Prop :=
  ∃ T : RootedMACBC V,
    IsOutCutEdge T.toNetwork iStar jStar ∧
      (∀ i j : V, T.toNetwork.bw i j = 0 → N.bw i j = 0) ∧
      N.bw iStar jStar = 1 ∧
      T.toNetwork ≤ N

/-- Definitional unfolding of `IsOutOneMACBC`. -/
lemma isOutOneMACBC_def {V : Type*} [DecidableEq V] (N : Network V) (iStar jStar : V) :
    IsOutOneMACBC N iStar jStar ↔
      ∃ T : RootedMACBC V,
        IsOutCutEdge T.toNetwork iStar jStar ∧
          (∀ i j : V, T.toNetwork.bw i j = 0 → N.bw i j = 0) ∧
          N.bw iStar jStar = 1 ∧
          T.toNetwork ≤ N := by rfl

/-- `N` is an incoming `1`-MAC-BC network with cut-edge `iStar → jStar` if it is induced by a
rooted MAC-BC network `T` for which `iStar → jStar` is an incoming cut-edge at `jStar`. -/
@[expose] def IsInOneMACBC {V : Type*} [DecidableEq V] (N : Network V)
    (iStar jStar : V) : Prop :=
  ∃ T : RootedMACBC V,
    IsInCutEdge T.toNetwork iStar jStar ∧
      (∀ i j : V, T.toNetwork.bw i j = 0 → N.bw i j = 0) ∧
      N.bw iStar jStar = 1 ∧
      T.toNetwork ≤ N

/-- Definitional unfolding of `IsInOneMACBC`. -/
lemma isInOneMACBC_def {V : Type*} [DecidableEq V] (N : Network V) (iStar jStar : V) :
    IsInOneMACBC N iStar jStar ↔
      ∃ T : RootedMACBC V,
        IsInCutEdge T.toNetwork iStar jStar ∧
          (∀ i j : V, T.toNetwork.bw i j = 0 → N.bw i j = 0) ∧
          N.bw iStar jStar = 1 ∧
          T.toNetwork ≤ N := by rfl

/-- `N` is a cut-set-aligned `1`-MAC-BC network with respect to cut `(S, Sᶜ)` and cut-edge
`iStar → jStar` if `iStar ∈ S`, `jStar ∉ S`, `IsOneMACBC N iStar jStar`, and `iStar → jStar`
is the unique link crossing from `S` to `Sᶜ` with nonzero bandwidth in `N`. -/
@[expose] def IsCutSetOneMACBC {V : Type*} [DecidableEq V] (N : Network V)
    (S : Finset V) (iStar jStar : V) : Prop :=
  iStar ∈ S ∧ jStar ∉ S ∧ IsOneMACBC N iStar jStar ∧
    ∀ i ∈ S, ∀ j ∉ S, (i = iStar ∧ j = jStar) ∨ N.bw i j = 0

/-- Definitional unfolding of `IsCutSetOneMACBC`. -/
lemma isCutSetOneMACBC_def {V : Type*} [DecidableEq V] (N : Network V)
    (S : Finset V) (iStar jStar : V) :
    IsCutSetOneMACBC N S iStar jStar ↔
      iStar ∈ S ∧ jStar ∉ S ∧ IsOneMACBC N iStar jStar ∧
        ∀ i ∈ S, ∀ j ∉ S, (i = iStar ∧ j = jStar) ∨ N.bw i j = 0 := by rfl

/-- Every outgoing `1`-MAC-BC network is a `1`-MAC-BC network. -/
theorem IsOutOneMACBC.toIsOneMACBC {V : Type*} [DecidableEq V] {N : Network V}
    {iStar jStar : V} (h : IsOutOneMACBC N iStar jStar) : IsOneMACBC N iStar jStar := by
  obtain ⟨T, hout, hzero, hbw, hle⟩ := h
  exact ⟨T, Or.inl hout, hzero, hbw, hle⟩

/-- Every incoming `1`-MAC-BC network is a `1`-MAC-BC network. -/
theorem IsInOneMACBC.toIsOneMACBC {V : Type*} [DecidableEq V] {N : Network V}
    {iStar jStar : V} (h : IsInOneMACBC N iStar jStar) : IsOneMACBC N iStar jStar := by
  obtain ⟨T, hin, hzero, hbw, hle⟩ := h
  exact ⟨T, Or.inr hin, hzero, hbw, hle⟩

/-- Every outgoing `1`-MAC-BC network with cut-edge `iStar → jStar` is cut-set-aligned with
respect to the singleton cut `{iStar}`. -/
theorem IsOutOneMACBC.toIsCutSetOneMACBC {V : Type*} [DecidableEq V] {N : Network V}
    {iStar jStar : V} (h : IsOutOneMACBC N iStar jStar) :
    IsCutSetOneMACBC N {iStar} iStar jStar := by
  obtain ⟨T, hout, hzero, hbw, hle⟩ := h
  refine ⟨Finset.mem_singleton_self iStar, Finset.notMem_singleton.mpr hout.ne.symm,
    ⟨T, Or.inl hout, hzero, hbw, hle⟩, fun i hi j hj ↦ ?_⟩
  have hi_eq : i = iStar := Finset.mem_singleton.mp hi
  rw [hi_eq]
  by_cases hij : j = jStar
  · exact Or.inl ⟨rfl, hij⟩
  · exact Or.inr (hzero iStar j (hout.2 j hij))

/-- Every incoming `1`-MAC-BC network with cut-edge `iStar → jStar` is cut-set-aligned with
respect to the co-singleton cut `Finset.univ.erase jStar`. -/
theorem IsInOneMACBC.toIsCutSetOneMACBC {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} {iStar jStar : V} (h : IsInOneMACBC N iStar jStar) :
    IsCutSetOneMACBC N (Finset.univ.erase jStar) iStar jStar := by
  obtain ⟨T, hin, hzero, hbw, hle⟩ := h
  refine ⟨Finset.mem_erase.mpr ⟨hin.ne, Finset.mem_univ iStar⟩,
    Finset.notMem_erase jStar Finset.univ, ⟨T, Or.inr hin, hzero, hbw, hle⟩, fun i hi j hj ↦ ?_⟩
  have hj_eq : j = jStar := by
    by_contra hne
    exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  rw [hj_eq]
  by_cases hii : i = iStar
  · exact Or.inl ⟨hii, rfl⟩
  · exact Or.inr (hzero i jStar (hin.2 i hii))

/-- The designated edge `iStar → jStar` of any `1`-MAC-BC network is a cut-edge of `N`. -/
theorem IsOneMACBC.isCutEdge {V : Type*} [DecidableEq V] {N : Network V}
    {iStar jStar : V} (h : IsOneMACBC N iStar jStar) : IsCutEdge N iStar jStar := by
  obtain ⟨T, hcut, hzero, hbw, _⟩ := h
  rcases hcut with hout | hin
  · exact Or.inl ⟨hbw, fun j hj ↦ hzero iStar j (hout.2 j hj)⟩
  · exact Or.inr ⟨hbw, fun i hi ↦ hzero i jStar (hin.2 i hi)⟩

/-- Every `1`-MAC-BC network on at least two nodes has LP lower bound `1`. -/
theorem oneMACBC_lpLowerBound_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) {iStar jStar : V}
    (h : IsOneMACBC N iStar jStar) : lpLowerBound N = 1 := by
  have hcutN : IsCutEdge N iStar jStar := IsOneMACBC.isCutEdge h
  obtain ⟨T, _, _, _, hle⟩ := h
  have h1 : (1 : ℝ) ≤ lpLowerBound N :=
    (rootedMACBC_lpLowerBound_eq_one T hK).ge.trans (lpLowerBound_mono hle hK)
  have h2 : lpLowerBound N ≤ 1 :=
    (lpLowerBound_le_cutSetBound N hK).trans (cutSetBound_le_one_of_isCutEdge hK hcutN)
  exact le_antisymm h2 h1

/-- Every `1`-MAC-BC network on at least two nodes has cut-set upper bound `1`. -/
theorem oneMACBC_cutSetBound_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) {iStar jStar : V}
    (h : IsOneMACBC N iStar jStar) : cutSetBound N hK = 1 := by
  have hcutN : IsCutEdge N iStar jStar := IsOneMACBC.isCutEdge h
  have h1 : (1 : ℝ) ≤ cutSetBound N hK :=
    (oneMACBC_lpLowerBound_eq_one hK h).ge.trans (lpLowerBound_le_cutSetBound N hK)
  exact le_antisymm (cutSetBound_le_one_of_isCutEdge hK hcutN) h1

/-- Every `1`-MAC-BC network on at least two nodes has maximum computation rate `1`. -/
theorem oneMACBC_rate_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hK : 2 ≤ Fintype.card V) {iStar jStar : V}
    (h : IsOneMACBC N iStar jStar) (F : Type*) [Field F] [Finite F] :
    maxComputationRate N F = 1 := by
  have hcutN : IsCutEdge N iStar jStar := IsOneMACBC.isCutEdge h
  have h1 : (1 : ℝ) ≤ maxComputationRate N F :=
    (oneMACBC_lpLowerBound_eq_one hK h).ge.trans (lpLowerBound_le_maxComputationRate N hK F)
  have h2 : maxComputationRate N F ≤ 1 :=
    (maxComputationRate_le_cutSetBound N hK F).trans
      (cutSetBound_le_one_of_isCutEdge hK hcutN)
  exact le_antisymm h2 h1

end OneMACBC

/-! ### 3. Cut-Set-Aligned Combinations of $1$-MAC-BC Networks and Counterexample -/

section LinearCombinations

private lemma cutCapacity_eq_one_of_isCutSetOneMACBC {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} {S : Finset V} {iStar jStar : V}
    (h : IsCutSetOneMACBC N S iStar jStar) : cutCapacity N S = 1 := by
  rcases h with ⟨hiS, hjS, ⟨_, _, _, hbw1, _⟩, huniq⟩
  rw [cutCapacity_def]
  have hj_mem : jStar ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ jStar, hjS⟩
  rw [← Finset.add_sum_erase S _ hiS, ← Finset.add_sum_erase (Finset.univ \ S) _ hj_mem, hbw1]
  have hrow : (∑ j ∈ (Finset.univ \ S).erase jStar, N.bw iStar j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j ≠ jStar := (Finset.mem_erase.mp hj).1
    have hj_notS : j ∉ S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
    rcases huniq iStar hiS j hj_notS with ⟨_, hjj⟩ | h0
    · exact absurd hjj hj_ne
    · exact h0
  have hcol : (∑ i ∈ S.erase iStar, ∑ j ∈ Finset.univ \ S, N.bw i j) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hi_ne : i ≠ iStar := (Finset.mem_erase.mp hi).1
    have hi_S : i ∈ S := (Finset.mem_erase.mp hi).2
    have hj_notS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    rcases huniq i hi_S j hj_notS with ⟨hii, _⟩ | h0
    · exact absurd hii hi_ne
    · exact h0
  omega

private lemma cutCapacity_sum_real {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℝ) (M : Network V)
    (hM : ∀ i j : V, (M.bw i j : ℝ) = ∑ u : Fin U, lam u * ((N u).bw i j : ℝ)) :
    (cutCapacity M S : ℝ) = ∑ u : Fin U, lam u * (cutCapacity (N u) S : ℝ) := by
  rw [cutCapacity_def]
  push_cast
  calc
    (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, (M.bw i j : ℝ))
      = ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, ∑ u : Fin U, lam u * ((N u).bw i j : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hM i j
    _ = ∑ i ∈ S, ∑ u : Fin U, ∑ j ∈ Finset.univ \ S, lam u * ((N u).bw i j : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ u : Fin U, ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, lam u * ((N u).bw i j : ℝ) :=
          Finset.sum_comm
    _ = ∑ u : Fin U, lam u * (cutCapacity (N u) S : ℝ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [cutCapacity_def]
          push_cast
          simp_rw [← Finset.mul_sum]

private lemma sum_cutSetOneMACBC_real_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (iStar jStar : V) (hiS : iStar ∈ S) (hjS : jStar ∉ S)
    (hK : 2 ≤ Fintype.card V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℝ)
    (hlam : ∀ u : Fin U, 0 ≤ lam u)
    (hN : ∀ u : Fin U, IsCutSetOneMACBC (N u) S iStar jStar)
    (M : Network V)
    (hM : ∀ i j : V, (M.bw i j : ℝ) = ∑ u : Fin U, lam u * ((N u).bw i j : ℝ)) :
    (∑ u : Fin U, lam u) ≤ lpLowerBound M ∧ cutSetBound M hK ≤ ∑ u : Fin U, lam u := by
  classical
  refine ⟨?_, ?_⟩
  · let f : Fin U → RootedMACBC V := fun u ↦ Classical.choose (hN u).2.2.1
    have hle : ∀ u : Fin U, (f u).toNetwork ≤ N u :=
      fun u ↦ (Classical.choose_spec (hN u).2.2.1).2.2.2
    refine le_lpLowerBound_of_family (N := M) hK f lam hlam fun i j ↦ ?_
    rw [hM i j]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle u i j)) (hlam u)
  · have hne : S.Nonempty := ⟨iStar, hiS⟩
    have hnu : S ≠ Finset.univ := fun huniv ↦ hjS (huniv ▸ Finset.mem_univ jStar)
    have hcap : (cutCapacity M S : ℝ) = ∑ u : Fin U, lam u := by
      rw [cutCapacity_sum_real S N lam M hM]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [cutCapacity_eq_one_of_isCutSetOneMACBC (hN u)]
      simp
    exact (cutSetBound_le_cutCapacity M hK hne hnu).trans_eq hcap

/-- Real-weighted LP lower bound for a cut-set-aligned linear combination of `1`-MAC-BC
networks. -/
theorem sum_cutSetOneMACBC_real_lpLowerBound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (iStar jStar : V) (hiS : iStar ∈ S) (hjS : jStar ∉ S)
    (hK : 2 ≤ Fintype.card V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℝ)
    (hlam : ∀ u : Fin U, 0 ≤ lam u)
    (hN : ∀ u : Fin U, IsCutSetOneMACBC (N u) S iStar jStar)
    (M : Network V)
    (hM : ∀ i j : V, (M.bw i j : ℝ) = ∑ u : Fin U, lam u * ((N u).bw i j : ℝ)) :
    lpLowerBound M = ∑ u : Fin U, lam u := by
  obtain ⟨hlow, hhigh⟩ := sum_cutSetOneMACBC_real_bounds S iStar jStar hiS hjS hK N lam hlam hN M hM
  exact le_antisymm ((lpLowerBound_le_cutSetBound M hK).trans hhigh) hlow

/-- Real-weighted cut-set upper bound for a cut-set-aligned linear combination of `1`-MAC-BC
networks. -/
theorem sum_cutSetOneMACBC_real_cutSetBound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (iStar jStar : V) (hiS : iStar ∈ S) (hjS : jStar ∉ S)
    (hK : 2 ≤ Fintype.card V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℝ)
    (hlam : ∀ u : Fin U, 0 ≤ lam u)
    (hN : ∀ u : Fin U, IsCutSetOneMACBC (N u) S iStar jStar)
    (M : Network V)
    (hM : ∀ i j : V, (M.bw i j : ℝ) = ∑ u : Fin U, lam u * ((N u).bw i j : ℝ)) :
    cutSetBound M hK = ∑ u : Fin U, lam u := by
  obtain ⟨hlow, hhigh⟩ := sum_cutSetOneMACBC_real_bounds S iStar jStar hiS hjS hK N lam hlam hN M hM
  exact le_antisymm hhigh (hlow.trans (lpLowerBound_le_cutSetBound M hK))

/-- Real-weighted capacity theorem for a cut-set-aligned linear combination of `1`-MAC-BC
networks. -/
theorem sum_cutSetOneMACBC_real_rate {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (iStar jStar : V) (hiS : iStar ∈ S) (hjS : jStar ∉ S)
    (hK : 2 ≤ Fintype.card V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℝ)
    (hlam : ∀ u : Fin U, 0 ≤ lam u)
    (hN : ∀ u : Fin U, IsCutSetOneMACBC (N u) S iStar jStar)
    (M : Network V)
    (hM : ∀ i j : V, (M.bw i j : ℝ) = ∑ u : Fin U, lam u * ((N u).bw i j : ℝ))
    (F : Type*) [Field F] [Finite F] :
    maxComputationRate M F = ∑ u : Fin U, lam u := by
  obtain ⟨hlow, hhigh⟩ := sum_cutSetOneMACBC_real_bounds S iStar jStar hiS hjS hK N lam hlam hN M hM
  exact le_antisymm
    ((maxComputationRate_le_cutSetBound M hK F).trans hhigh)
    (hlow.trans (lpLowerBound_le_maxComputationRate M hK F))

private lemma network_sum_smul_bw_real {V : Type*} :
    ∀ (U : ℕ) (N : Fin U → Network V) (lam : Fin U → ℕ) (i j : V),
      (((∑ u : Fin U, lam u • N u).bw i j : ℕ) : ℝ) =
        ∑ u : Fin U, (lam u : ℝ) * ((N u).bw i j : ℝ)
  | 0, _, _, i, j => by simp
  | U + 1, N, lam, i, j => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Network.add_bw, Network.smul_bw]
    push_cast
    rw [network_sum_smul_bw_real U (fun u ↦ N u.castSucc) (fun u ↦ lam u.castSucc) i j]

/-- LP lower bound for a nonnegative integer linear combination of cut-set-aligned `1`-MAC-BC
networks. -/
theorem sum_cutSetOneMACBC_lpLowerBound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (iStar jStar : V) (hiS : iStar ∈ S) (hjS : jStar ∉ S)
    (hK : 2 ≤ Fintype.card V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℕ)
    (hN : ∀ u : Fin U, IsCutSetOneMACBC (N u) S iStar jStar) :
    lpLowerBound (∑ u : Fin U, lam u • N u) = ((∑ u : Fin U, lam u : ℕ) : ℝ) := by
  have hreal := sum_cutSetOneMACBC_real_lpLowerBound S iStar jStar hiS hjS hK N
    (fun u ↦ (lam u : ℝ)) (fun u ↦ Nat.cast_nonneg (lam u)) hN
    (∑ u : Fin U, lam u • N u) (network_sum_smul_bw_real U N lam)
  simpa using hreal

/-- Cut-set upper bound for a nonnegative integer linear combination of cut-set-aligned
`1`-MAC-BC networks. -/
theorem sum_cutSetOneMACBC_cutSetBound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (iStar jStar : V) (hiS : iStar ∈ S) (hjS : jStar ∉ S)
    (hK : 2 ≤ Fintype.card V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℕ)
    (hN : ∀ u : Fin U, IsCutSetOneMACBC (N u) S iStar jStar) :
    cutSetBound (∑ u : Fin U, lam u • N u) hK = ((∑ u : Fin U, lam u : ℕ) : ℝ) := by
  have hreal := sum_cutSetOneMACBC_real_cutSetBound S iStar jStar hiS hjS hK N
    (fun u ↦ (lam u : ℝ)) (fun u ↦ Nat.cast_nonneg (lam u)) hN
    (∑ u : Fin U, lam u • N u) (network_sum_smul_bw_real U N lam)
  simpa using hreal

/-- Exact computation rate of a nonnegative integer linear combination of cut-set-aligned
`1`-MAC-BC networks. -/
theorem sum_cutSetOneMACBC_rate {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (iStar jStar : V) (hiS : iStar ∈ S) (hjS : jStar ∉ S)
    (hK : 2 ≤ Fintype.card V) {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℕ)
    (hN : ∀ u : Fin U, IsCutSetOneMACBC (N u) S iStar jStar)
    (F : Type*) [Field F] [Finite F] :
    maxComputationRate (∑ u : Fin U, lam u • N u) F = ((∑ u : Fin U, lam u : ℕ) : ℝ) := by
  have hreal := sum_cutSetOneMACBC_real_rate S iStar jStar hiS hjS hK N
    (fun u ↦ (lam u : ℝ)) (fun u ↦ Nat.cast_nonneg (lam u)) hN
    (∑ u : Fin U, lam u • N u) (network_sum_smul_bw_real U N lam) F
  simpa using hreal

private lemma zero_network_rate_eq_zero {V : Type*} [Fintype V]
    (hK : 2 ≤ Fintype.card V) (F : Type*) [Field F] [Finite F] :
    maxComputationRate (0 : Network V) F = 0 := by
  classical
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hne : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
  have hnu : ({v} : Finset V) ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ] at hc
    omega
  have hcap : cutCapacity (0 : Network V) {v} = 0 := by
    simp [cutCapacity_def]
  have hle : maxComputationRate (0 : Network V) F ≤ 0 :=
    (maxComputationRate_le_cutSetBound (0 : Network V) hK F).trans
      ((cutSetBound_le_cutCapacity (0 : Network V) hK hne hnu).trans_eq (by simp [hcap]))
  exact le_antisymm hle (maxComputationRate_nonneg (0 : Network V) F)

/-- Exact computation rate of a nonnegative integer linear combination of outgoing `1`-MAC-BC
networks sharing the same outgoing cut-edge `iStar → jStar`. -/
theorem sum_outOneMACBC_rate {V : Type*} [Fintype V] [DecidableEq V]
    (iStar jStar : V) (hK : 2 ≤ Fintype.card V)
    {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℕ)
    (hN : ∀ u : Fin U, IsOutOneMACBC (N u) iStar jStar)
    (F : Type*) [Field F] [Finite F] :
    maxComputationRate (∑ u : Fin U, lam u • N u) F = ((∑ u : Fin U, lam u : ℕ) : ℝ) := by
  cases U with
  | zero =>
    simp [zero_network_rate_eq_zero hK F]
  | succ U' =>
    have h0 := (hN ⟨0, Nat.zero_lt_succ U'⟩).toIsCutSetOneMACBC
    exact sum_cutSetOneMACBC_rate {iStar} iStar jStar h0.1 h0.2.1 hK N lam
      (fun u ↦ (hN u).toIsCutSetOneMACBC) F

/-- Exact computation rate of a nonnegative integer linear combination of incoming `1`-MAC-BC
networks sharing the same incoming cut-edge `iStar → jStar`. -/
theorem sum_inOneMACBC_rate {V : Type*} [Fintype V] [DecidableEq V]
    (iStar jStar : V) (hK : 2 ≤ Fintype.card V)
    {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℕ)
    (hN : ∀ u : Fin U, IsInOneMACBC (N u) iStar jStar)
    (F : Type*) [Field F] [Finite F] :
    maxComputationRate (∑ u : Fin U, lam u • N u) F = ((∑ u : Fin U, lam u : ℕ) : ℝ) := by
  cases U with
  | zero =>
    simp [zero_network_rate_eq_zero hK F]
  | succ U' =>
    have h0 := (hN ⟨0, Nat.zero_lt_succ U'⟩).toIsCutSetOneMACBC
    exact sum_cutSetOneMACBC_rate (Finset.univ.erase jStar) iStar jStar h0.1 h0.2.1 hK N lam
      (fun u ↦ (hN u).toIsCutSetOneMACBC) F

/-- Real-weighted capacity theorem for a linear combination of outgoing `1`-MAC-BC networks
sharing the same outgoing cut-edge `iStar → jStar`. -/
theorem sum_outOneMACBC_real_rate {V : Type*} [Fintype V] [DecidableEq V]
    (iStar jStar : V) (hK : 2 ≤ Fintype.card V)
    {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℝ)
    (hlam : ∀ u : Fin U, 0 ≤ lam u)
    (hN : ∀ u : Fin U, IsOutOneMACBC (N u) iStar jStar)
    (M : Network V)
    (hM : ∀ i j : V, (M.bw i j : ℝ) = ∑ u : Fin U, lam u * ((N u).bw i j : ℝ))
    (F : Type*) [Field F] [Finite F] :
    maxComputationRate M F = ∑ u : Fin U, lam u := by
  cases U with
  | zero =>
    have hM0 : M = 0 := by
      ext i j
      have h := hM i j
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_eq_zero] at h
      exact h
    rw [hM0, zero_network_rate_eq_zero hK F]
    simp
  | succ U' =>
    have h0 := (hN ⟨0, Nat.zero_lt_succ U'⟩).toIsCutSetOneMACBC
    exact sum_cutSetOneMACBC_real_rate {iStar} iStar jStar h0.1 h0.2.1 hK N lam hlam
      (fun u ↦ (hN u).toIsCutSetOneMACBC) M hM F

/-- Real-weighted capacity theorem for a linear combination of incoming `1`-MAC-BC networks
sharing the same incoming cut-edge `iStar → jStar`. -/
theorem sum_inOneMACBC_real_rate {V : Type*} [Fintype V] [DecidableEq V]
    (iStar jStar : V) (hK : 2 ≤ Fintype.card V)
    {U : ℕ} (N : Fin U → Network V) (lam : Fin U → ℝ)
    (hlam : ∀ u : Fin U, 0 ≤ lam u)
    (hN : ∀ u : Fin U, IsInOneMACBC (N u) iStar jStar)
    (M : Network V)
    (hM : ∀ i j : V, (M.bw i j : ℝ) = ∑ u : Fin U, lam u * ((N u).bw i j : ℝ))
    (F : Type*) [Field F] [Finite F] :
    maxComputationRate M F = ∑ u : Fin U, lam u := by
  cases U with
  | zero =>
    have hM0 : M = 0 := by
      ext i j
      have h := hM i j
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_eq_zero] at h
      exact h
    rw [hM0, zero_network_rate_eq_zero hK F]
    simp
  | succ U' =>
    have h0 := (hN ⟨0, Nat.zero_lt_succ U'⟩).toIsCutSetOneMACBC
    exact sum_cutSetOneMACBC_real_rate (Finset.univ.erase jStar) iStar jStar h0.1 h0.2.1 hK N lam
      hlam (fun u ↦ (hN u).toIsCutSetOneMACBC) M hM F

/-- Concrete 3-node `1`-MAC-BC network from Figure 4(b), with link bandwidths `0 → 1 : 1`,
`1 → 0 : 2`, `1 → 2 : 2`, `2 → 1 : 2`, and `0` elsewhere. -/
@[expose] def fig4bNetwork : Network (Fin 3) where
  bw i j :=
    if i = 0 ∧ j = 1 then 1
    else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
    else 0
  loopless i := by fin_cases i <;> rfl

/-- `fig4bNetwork` is an outgoing `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem fig4bNetwork_isOutOneMACBC : IsOutOneMACBC fig4bNetwork 0 1 := by
  refine ⟨⟨⟨2, ![1, 2, 2], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩,
    ⟨2, ![1, 2, 2], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩, rfl⟩,
    ⟨rfl, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- `fig4bNetwork` is a `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem fig4bNetwork_isOneMACBC : IsOneMACBC fig4bNetwork 0 1 :=
  fig4bNetwork_isOutOneMACBC.toIsOneMACBC

/-- The maximum computation rate of `fig4bNetwork` over any finite field `F` is `1`. -/
theorem fig4bNetwork_rate_eq_one (F : Type*) [Field F] [Finite F] :
    maxComputationRate fig4bNetwork F = 1 :=
  oneMACBC_rate_eq_one (by decide) fig4bNetwork_isOneMACBC F

/-- Concrete 3-node `1`-MAC-BC network from Figure 4(d), with link bandwidths `0 → 1 : 1`,
`1 → 2 : 2`, `2 → 0 : 2`, and `0` elsewhere. -/
@[expose] def fig4dNetwork : Network (Fin 3) where
  bw i j :=
    if i = 0 ∧ j = 1 then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
    else 0
  loopless i := by fin_cases i <;> rfl

/-- `fig4dNetwork` is an outgoing `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem fig4dNetwork_isOutOneMACBC : IsOutOneMACBC fig4dNetwork 0 1 := by
  refine ⟨⟨⟨0, ![0, 2, 0], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩,
    ⟨0, ![0, 0, 1], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩, rfl⟩,
    ⟨rfl, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- `fig4dNetwork` is a `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem fig4dNetwork_isOneMACBC : IsOneMACBC fig4dNetwork 0 1 :=
  fig4dNetwork_isOutOneMACBC.toIsOneMACBC

/-- The maximum computation rate of `fig4dNetwork` over any finite field `F` is `1`. -/
theorem fig4dNetwork_rate_eq_one (F : Type*) [Field F] [Finite F] :
    maxComputationRate fig4dNetwork F = 1 :=
  oneMACBC_rate_eq_one (by decide) fig4dNetwork_isOneMACBC F

/-- Concrete 3-node network from Figure 4(a), equal to `2 • fig4bNetwork + 1 • fig4dNetwork`. -/
@[expose] def fig4aNetwork : Network (Fin 3) :=
  2 • fig4bNetwork + 1 • fig4dNetwork

/-- The maximum computation rate of `fig4aNetwork` over any finite field `F` is `3`. -/
theorem fig4aNetwork_rate_eq_three (F : Type*) [Field F] [Finite F] :
    maxComputationRate fig4aNetwork F = 3 := by
  let N : Fin 2 → Network (Fin 3) := ![fig4bNetwork, fig4dNetwork]
  let lam : Fin 2 → ℕ := ![2, 1]
  have hN : ∀ u : Fin 2, IsOutOneMACBC (N u) 0 1 := fun u ↦ by
    fin_cases u
    · exact fig4bNetwork_isOutOneMACBC
    · exact fig4dNetwork_isOutOneMACBC
  have hsum : (∑ u : Fin 2, lam u • N u) = fig4aNetwork := by
    rw [Fin.sum_univ_two]
    rfl
  have hrate := sum_outOneMACBC_rate 0 1 (by decide) N lam hN F
  rw [hsum, Fin.sum_univ_two] at hrate
  simpa [lam] using hrate

/-- First 3-node counterexample network `N₁` for Theorem 3's unoriented combination claim:
`0 → 1` is the unique link leaving `0` (`bw 0 1 = 1`), while `1 → 2`, `2 → 0`, and `2 → 1` have
bandwidth `10`. -/
@[expose] def oneMACBCCounterexample₁ : Network (Fin 3) where
  bw i j :=
    if i = 0 ∧ j = 1 then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 10
    else 0
  loopless i := by fin_cases i <;> rfl

/-- Second 3-node counterexample network `N₂` for Theorem 3's unoriented combination claim:
`0 → 1` is the unique link entering `1` (`bw 0 1 = 1`), while `0 → 2`, `1 → 2`, and `2 → 0` have
bandwidth `10`. -/
@[expose] def oneMACBCCounterexample₂ : Network (Fin 3) where
  bw i j :=
    if i = 0 ∧ j = 1 then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 10
    else 0
  loopless i := by fin_cases i <;> rfl

/-- `oneMACBCCounterexample₁` is an outgoing `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem isOutOneMACBC_counterexample₁ : IsOutOneMACBC oneMACBCCounterexample₁ 0 1 := by
  refine ⟨⟨⟨2, ![1, 2, 2], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩,
    ⟨2, ![2, 2, 2], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩, rfl⟩,
    ⟨rfl, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- `oneMACBCCounterexample₁` is a `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem isOneMACBC_counterexample₁ : IsOneMACBC oneMACBCCounterexample₁ 0 1 :=
  isOutOneMACBC_counterexample₁.toIsOneMACBC

/-- `oneMACBCCounterexample₂` is an incoming `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem isInOneMACBC_counterexample₂ : IsInOneMACBC oneMACBCCounterexample₂ 0 1 := by
  refine ⟨⟨⟨0, ![0, 2, 0], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩,
    ⟨0, ![0, 0, 0], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩, rfl⟩,
    ⟨rfl, fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | rfl⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- `oneMACBCCounterexample₂` is a `1`-MAC-BC network with cut-edge `0 → 1`. -/
theorem isOneMACBC_counterexample₂ : IsOneMACBC oneMACBCCounterexample₂ 0 1 :=
  isInOneMACBC_counterexample₂.toIsOneMACBC

/-- The combined network `1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂` achieves
All-Reduce computation rate at least `12`. -/
theorem twelve_le_maxComputationRate_counterexampleSum (F : Type*) [Field F] [Finite F] :
    12 ≤ maxComputationRate (1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂) F := by
  let M : Network (Fin 3) := 1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂
  let T₁ : RootedMACBC (Fin 3) :=
    ⟨⟨0, ![0, 2, 0], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩,
     ⟨0, ![0, 0, 1], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩, rfl⟩
  let T₂ : RootedMACBC (Fin 3) :=
    ⟨⟨2, ![2, 2, 2], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩,
     ⟨2, ![2, 2, 2], rfl, fun v ↦ ⟨2, by fin_cases v <;> rfl⟩⟩, rfl⟩
  let f : Fin 2 → RootedMACBC (Fin 3) := ![T₁, T₂]
  let w : Fin 2 → ℝ := ![2, 10]
  have hw_nonneg : ∀ u : Fin 2, 0 ≤ w u := fun u ↦ by fin_cases u <;> simp [w]
  have hbw : ∀ i j : Fin 3,
      (∑ u : Fin 2, w u * ((f u).toNetwork.bw i j : ℝ)) ≤ (M.bw i j : ℝ) := by
    intro i j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [f, w, T₁, T₂, M, oneMACBCCounterexample₁, oneMACBCCounterexample₂,
        RootedMACBC.toNetwork_bw, RootedMACTree.toNetwork_bw, RootedBCTree.toNetwork_bw] <;>
      norm_num
  have hlow : (12 : ℝ) ≤ lpLowerBound M := by
    have hfam := le_lpLowerBound_of_family (N := M) (by decide) f w hw_nonneg hbw
    have hsum : (∑ u : Fin 2, w u) = 12 := by
      rw [Fin.sum_univ_two]
      norm_num [w]
    exact hsum ▸ hfam
  exact hlow.trans (lpLowerBound_le_maxComputationRate M (by decide) F)

/-- Exact computation rate `12` of `1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂`. -/
theorem maxComputationRate_counterexampleSum_eq_twelve (F : Type*) [Field F] [Finite F] :
    maxComputationRate (1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂) F = 12 := by
  let M : Network (Fin 3) := 1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂
  have hne : ({0} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 0
  have hnu : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hcap : cutCapacity M {0} = 12 := by
    rw [cutCapacity_def, Finset.sum_singleton]
    have hsdiff : Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hsdiff]
    norm_num [M, oneMACBCCounterexample₁, oneMACBCCounterexample₂]
  have hup : maxComputationRate M F ≤ 12 :=
    (maxComputationRate_le_cutSetBound M (by decide) F).trans
      ((cutSetBound_le_cutCapacity M (by decide) hne hnu).trans_eq (by exact_mod_cast hcap))
  exact le_antisymm hup (twelve_le_maxComputationRate_counterexampleSum F)

/-- Combining `oneMACBCCounterexample₁` and `oneMACBCCounterexample₂` with unit weights yields
computation rate strictly greater than `2`, refuting the unoriented Theorem 3 statement. -/
theorem two_lt_maxComputationRate_counterexampleSum (F : Type*) [Field F] [Finite F] :
    2 < maxComputationRate (1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂) F := by
  linarith [twelve_le_maxComputationRate_counterexampleSum F]

/-- The computation rate of `1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂` is
distinct from `2`. -/
theorem maxComputationRate_counterexampleSum_ne_two (F : Type*) [Field F] [Finite F] :
    maxComputationRate (1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂) F ≠ 2 :=
  (two_lt_maxComputationRate_counterexampleSum F).ne'

end LinearCombinations

/-! ### 4. Bi-Directed Spanning Tree Capacity -/

section BidirectedTrees

/-- `N` is a bi-directed spanning tree network supported on `T : RootedMACTree V` if its
nonzero-bandwidth links are precisely the parent edges `i → T.parent i` (`i ≠ T.root`) and their
reverse edges `T.parent i → i`. -/
@[expose] def IsBidirectedTreeNetwork {V : Type*} (N : Network V)
    (T : RootedMACTree V) : Prop :=
  (∀ i j : V, (i ≠ T.root ∧ j = T.parent i) ∨ (j ≠ T.root ∧ i = T.parent j) →
    0 < N.bw i j) ∧
  (∀ i j : V, ¬ ((i ≠ T.root ∧ j = T.parent i) ∨ (j ≠ T.root ∧ i = T.parent j)) →
    N.bw i j = 0)

/-- Definitional unfolding of `IsBidirectedTreeNetwork`. -/
lemma isBidirectedTreeNetwork_def {V : Type*} (N : Network V) (T : RootedMACTree V) :
    IsBidirectedTreeNetwork N T ↔
      (∀ i j : V, (i ≠ T.root ∧ j = T.parent i) ∨ (j ≠ T.root ∧ i = T.parent j) →
        0 < N.bw i j) ∧
      (∀ i j : V, ¬ ((i ≠ T.root ∧ j = T.parent i) ∨ (j ≠ T.root ∧ i = T.parent j)) →
        N.bw i j = 0) := by rfl

/-- Minimum directed link bandwidth across all edges of a bi-directed tree `T` (`0` when `V` has
at most one vertex). -/
@[expose] noncomputable def bidirectedTreeMinBw {V : Type*} [Fintype V]
    (N : Network V) (T : RootedMACTree V) : ℕ := by
  classical
  exact if h : (Finset.univ.filter (· ≠ T.root)).Nonempty then
    (Finset.univ.filter (· ≠ T.root)).inf' h fun u ↦
      min (N.bw u (T.parent u)) (N.bw (T.parent u) u)
  else 0

private lemma bidirectedTreeMinBw_le_fwd {V : Type*} [Fintype V]
    (N : Network V) (T : RootedMACTree V) {u : V} (hu : u ≠ T.root) :
    bidirectedTreeMinBw N T ≤ N.bw u (T.parent u) := by
  classical
  have humem : u ∈ Finset.univ.filter (· ≠ T.root) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hne : (Finset.univ.filter (· ≠ T.root)).Nonempty := ⟨u, humem⟩
  rw [bidirectedTreeMinBw, dite_eq_left hne]
  exact (Finset.inf'_le (f := fun v ↦ min (N.bw v (T.parent v)) (N.bw (T.parent v) v))
    humem).trans (min_le_left _ _)

private lemma bidirectedTreeMinBw_le_bwd {V : Type*} [Fintype V]
    (N : Network V) (T : RootedMACTree V) {u : V} (hu : u ≠ T.root) :
    bidirectedTreeMinBw N T ≤ N.bw (T.parent u) u := by
  classical
  have humem : u ∈ Finset.univ.filter (· ≠ T.root) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hne : (Finset.univ.filter (· ≠ T.root)).Nonempty := ⟨u, humem⟩
  rw [bidirectedTreeMinBw, dite_eq_left hne]
  exact (Finset.inf'_le (f := fun v ↦ min (N.bw v (T.parent v)) (N.bw (T.parent v) v))
    humem).trans (min_le_right _ _)

private lemma exists_eq_bidirectedTreeMinBw {V : Type*} [Fintype V]
    (hK : 2 ≤ Fintype.card V) (N : Network V) (T : RootedMACTree V) :
    ∃ uStar : V, uStar ≠ T.root ∧
      min (N.bw uStar (T.parent uStar)) (N.bw (T.parent uStar) uStar) =
        bidirectedTreeMinBw N T := by
  classical
  have hcard : 0 < (Finset.univ.filter (· ≠ T.root)).card := by
    have hfilt : Finset.univ.filter (· ≠ T.root) = Finset.univ.erase T.root := by
      ext x
      simp [Finset.mem_erase, and_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ T.root), Finset.card_univ]
    omega
  have hne : (Finset.univ.filter (· ≠ T.root)).Nonempty := Finset.card_pos.mp hcard
  obtain ⟨uStar, huStar, hmin⟩ := Finset.exists_mem_eq_inf' hne
    fun v ↦ min (N.bw v (T.parent v)) (N.bw (T.parent v) v)
  refine ⟨uStar, (Finset.mem_filter.mp huStar).2, ?_⟩
  rw [bidirectedTreeMinBw, dite_eq_left hne, ← hmin]

private lemma mac_depth_iterate_le {V : Type*} (T : RootedMACTree V) (u : V) (m : ℕ) :
    T.depth (T.parent^[m] u) ≤ T.depth u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases hv : T.parent^[m] u = T.root
    · have h1 : T.depth (T.parent (T.parent^[m] u)) = T.depth (T.parent^[m] u) := by
        rw [hv, T.parent_root]
      omega
    · have hstep := T.depth_parent_add_one hv
      omega

private noncomputable def macSubtree {V : Type*} [Fintype V]
    (T : RootedMACTree V) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ ∃ m : ℕ, T.parent^[m] u = i

private lemma mem_macSubtree {V : Type*} [Fintype V] {T : RootedMACTree V} {u i : V} :
    u ∈ macSubtree T i ↔ ∃ m : ℕ, T.parent^[m] u = i := by
  classical
  simp [macSubtree]

private lemma self_mem_macSubtree {V : Type*} [Fintype V] (T : RootedMACTree V) (i : V) :
    i ∈ macSubtree T i :=
  mem_macSubtree.mpr ⟨0, rfl⟩

private lemma parent_iterate_root {V : Type*} (T : RootedMACTree V) :
    ∀ m : ℕ, T.parent^[m] T.root = T.root
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', parent_iterate_root T m, T.parent_root]

private lemma root_not_mem_macSubtree_of_ne {V : Type*} [Fintype V]
    (T : RootedMACTree V) {u : V} (hu : u ≠ T.root) :
    T.root ∉ macSubtree T u := by
  rw [mem_macSubtree]
  rintro ⟨m, hm⟩
  rw [parent_iterate_root] at hm
  exact hu hm.symm

private lemma parent_not_mem_macSubtree {V : Type*} [Fintype V]
    (T : RootedMACTree V) {u : V} (hu : u ≠ T.root) :
    T.parent u ∉ macSubtree T u := by
  rw [mem_macSubtree]
  rintro ⟨m, hm⟩
  have hle := mac_depth_iterate_le T (T.parent u) m
  rw [hm] at hle
  have hstep := T.depth_parent_add_one hu
  omega

private lemma cutCapacity_macSubtree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedMACTree V) (N : Network V) (hN : IsBidirectedTreeNetwork N T)
    {u : V} (hu : u ≠ T.root) :
    cutCapacity N (macSubtree T u) = N.bw u (T.parent u) ∧
      cutCapacity N (Finset.univ \ macSubtree T u) = N.bw (T.parent u) u := by
  have hu_mem : u ∈ macSubtree T u := self_mem_macSubtree T u
  have hp_not : T.parent u ∉ macSubtree T u := parent_not_mem_macSubtree T hu
  have hp_sdiff : T.parent u ∈ Finset.univ \ macSubtree T u :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ (T.parent u), hp_not⟩
  have hsdiff_compl : Finset.univ \ (Finset.univ \ macSubtree T u) = macSubtree T u := by
    ext x
    simp
  refine ⟨?_, ?_⟩
  · rw [cutCapacity_def, ← Finset.add_sum_erase (macSubtree T u) _ hu_mem,
      ← Finset.add_sum_erase (Finset.univ \ macSubtree T u) _ hp_sdiff]
    have h1 : (∑ j ∈ (Finset.univ \ macSubtree T u).erase (T.parent u), N.bw u j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ hN.2 u j ?_
      have hj_ne : j ≠ T.parent u := (Finset.mem_erase.mp hj).1
      have hj_not : j ∉ macSubtree T u := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
      rintro (⟨_, hjp⟩ | ⟨_, hup⟩)
      · exact hj_ne hjp
      · exact hj_not (mem_macSubtree.mpr ⟨1, hup.symm⟩)
    have h2 :
        (∑ i ∈ (macSubtree T u).erase u, ∑ j ∈ Finset.univ \ macSubtree T u, N.bw i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hN.2 i j ?_
      have hi_ne : i ≠ u := (Finset.mem_erase.mp hi).1
      obtain ⟨m, hm⟩ := mem_macSubtree.mp (Finset.mem_erase.mp hi).2
      have hj_not : j ∉ macSubtree T u := (Finset.mem_sdiff.mp hj).2
      rintro (⟨_, hjp⟩ | ⟨_, hip⟩)
      · cases m with
        | zero => exact hi_ne hm
        | succ m' =>
          rw [Function.iterate_succ_apply, ← hjp] at hm
          exact hj_not (mem_macSubtree.mpr ⟨m', hm⟩)
      · refine hj_not (mem_macSubtree.mpr ⟨m + 1, ?_⟩)
        rw [Function.iterate_succ_apply T.parent m j, ← hip, hm]
    omega
  · rw [cutCapacity_def, hsdiff_compl,
      ← Finset.add_sum_erase (Finset.univ \ macSubtree T u) _ hp_sdiff,
      ← Finset.add_sum_erase (macSubtree T u) _ hu_mem]
    have h1 : (∑ j ∈ (macSubtree T u).erase u, N.bw (T.parent u) j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ hN.2 (T.parent u) j ?_
      have hj_ne : j ≠ u := (Finset.mem_erase.mp hj).1
      obtain ⟨m, hm⟩ := mem_macSubtree.mp (Finset.mem_erase.mp hj).2
      rintro (⟨_, hjp⟩ | ⟨_, hpj⟩)
      · refine hp_not (mem_macSubtree.mpr ⟨m + 1, ?_⟩)
        rw [Function.iterate_succ_apply T.parent m (T.parent u), ← hjp, hm]
      · cases m with
        | zero => exact hj_ne hm
        | succ m' =>
          refine hp_not (mem_macSubtree.mpr ⟨m', ?_⟩)
          rw [hpj, ← Function.iterate_succ_apply T.parent m' j, hm]
    have h2 :
        (∑ i ∈ (Finset.univ \ macSubtree T u).erase (T.parent u),
          ∑ j ∈ macSubtree T u, N.bw i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hN.2 i j ?_
      have hi_ne : i ≠ T.parent u := (Finset.mem_erase.mp hi).1
      have hi_not : i ∉ macSubtree T u := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2
      obtain ⟨m, hm⟩ := mem_macSubtree.mp hj
      rintro (⟨_, hjp⟩ | ⟨_, hip⟩)
      · refine hi_not (mem_macSubtree.mpr ⟨m + 1, ?_⟩)
        rw [Function.iterate_succ_apply T.parent m i, ← hjp, hm]
      · cases m with
        | zero => exact hi_ne (hip.trans (congrArg T.parent hm))
        | succ m' =>
          refine hi_not (mem_macSubtree.mpr ⟨m', ?_⟩)
          rw [hip, ← Function.iterate_succ_apply T.parent m' j, hm]
    omega

private lemma bidirectedTree_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (hK : 2 ≤ Fintype.card V) (T : RootedMACTree V) (N : Network V)
    (hN : IsBidirectedTreeNetwork N T) :
    (bidirectedTreeMinBw N T : ℝ) ≤ lpLowerBound N ∧
      cutSetBound N hK ≤ (bidirectedTreeMinBw N T : ℝ) := by
  refine ⟨?_, ?_⟩
  · let T_MB : RootedMACBC V :=
      ⟨T, ⟨T.root, T.parent, T.parent_root, T.reaches_root⟩, rfl⟩
    have hfam := le_lpLowerBound_of_family (N := N) hK (fun _ : Unit ↦ T_MB)
      (fun _ : Unit ↦ (bidirectedTreeMinBw N T : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) fun i j ↦ ?_
    · simpa using hfam
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
      by_cases hfwd : i ≠ T.root ∧ j = T.parent i
      · have hbwd : ¬ (j ≠ T.root ∧ i = T.parent j) := by
          rintro ⟨hj, rfl⟩
          have h1 := T.depth_parent_add_one hfwd.1
          have h2 := T.depth_parent_add_one hj
          rw [← hfwd.2] at h1
          omega
        have htbw : T_MB.toNetwork.bw i j = 1 := by
          have h1 : T_MB.macTree.toNetwork.bw i j = 1 :=
            (T.toNetwork_bw_eq_one_iff i j).mpr hfwd
          have h2 : T_MB.bcTree.toNetwork.bw i j = 0 :=
            (T_MB.bcTree.toNetwork_bw_eq_zero_iff i j).mpr (by tauto)
          rw [RootedMACBC.toNetwork_bw, h1, h2]
        rw [htbw, Nat.cast_one, mul_one, hfwd.2]
        exact Nat.cast_le.mpr (bidirectedTreeMinBw_le_fwd N T hfwd.1)
      · by_cases hbwd : j ≠ T.root ∧ i = T.parent j
        · have htbw : T_MB.toNetwork.bw i j = 1 := by
            have h1 : T_MB.macTree.toNetwork.bw i j = 0 :=
              (T.toNetwork_bw_eq_zero_iff i j).mpr (by tauto)
            have h2 : T_MB.bcTree.toNetwork.bw i j = 1 :=
              (T_MB.bcTree.toNetwork_bw_eq_one_iff i j).mpr hbwd
            rw [RootedMACBC.toNetwork_bw, h1, h2]
          rw [htbw, Nat.cast_one, mul_one, hbwd.2]
          exact Nat.cast_le.mpr (bidirectedTreeMinBw_le_bwd N T hbwd.1)
        · have htbw : T_MB.toNetwork.bw i j = 0 := by
            have h1 : T_MB.macTree.toNetwork.bw i j = 0 :=
              (T.toNetwork_bw_eq_zero_iff i j).mpr (by tauto)
            have h2 : T_MB.bcTree.toNetwork.bw i j = 0 :=
              (T_MB.bcTree.toNetwork_bw_eq_zero_iff i j).mpr (by tauto)
            rw [RootedMACBC.toNetwork_bw, h1, h2]
          rw [htbw, Nat.cast_zero, mul_zero]
          exact Nat.cast_nonneg _
  · obtain ⟨uStar, huStar, hmin⟩ := exists_eq_bidirectedTreeMinBw hK N T
    have hne₁ : (macSubtree T uStar).Nonempty := ⟨uStar, self_mem_macSubtree T uStar⟩
    have hnu₁ : macSubtree T uStar ≠ Finset.univ := fun huniv ↦
      root_not_mem_macSubtree_of_ne T huStar (huniv ▸ Finset.mem_univ T.root)
    have hne₂ : (Finset.univ \ macSubtree T uStar).Nonempty :=
      ⟨T.root, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ T.root, root_not_mem_macSubtree_of_ne T huStar⟩⟩
    have hnu₂ : Finset.univ \ macSubtree T uStar ≠ Finset.univ := fun huniv ↦
      (Finset.mem_sdiff.mp (huniv ▸ Finset.mem_univ uStar)).2 (self_mem_macSubtree T uStar)
    obtain ⟨hcap₁, hcap₂⟩ := cutCapacity_macSubtree_eq T N hN huStar
    have hle₁ : cutSetBound N hK ≤ (N.bw uStar (T.parent uStar) : ℝ) :=
      (cutSetBound_le_cutCapacity N hK hne₁ hnu₁).trans_eq (by exact_mod_cast hcap₁)
    have hle₂ : cutSetBound N hK ≤ (N.bw (T.parent uStar) uStar : ℝ) :=
      (cutSetBound_le_cutCapacity N hK hne₂ hnu₂).trans_eq (by exact_mod_cast hcap₂)
    rw [← hmin]
    rcases le_total (N.bw uStar (T.parent uStar)) (N.bw (T.parent uStar) uStar) with h12 | h21
    · rw [min_eq_left h12]
      exact hle₁
    · rw [min_eq_right h21]
      exact hle₂

/-- The LP lower bound of a bi-directed spanning tree network equals the minimum link bandwidth
`bidirectedTreeMinBw N T`. -/
theorem bidirectedTree_lpLowerBound_eq_minBw {V : Type*} [Fintype V] [DecidableEq V]
    (hK : 2 ≤ Fintype.card V) (T : RootedMACTree V) (N : Network V)
    (hN : IsBidirectedTreeNetwork N T) :
    lpLowerBound N = (bidirectedTreeMinBw N T : ℝ) := by
  obtain ⟨hlow, hhigh⟩ := bidirectedTree_bounds hK T N hN
  exact le_antisymm ((lpLowerBound_le_cutSetBound N hK).trans hhigh) hlow

/-- The cut-set upper bound of a bi-directed spanning tree network equals the minimum link
bandwidth `bidirectedTreeMinBw N T`. -/
theorem bidirectedTree_cutSetBound_eq_minBw {V : Type*} [Fintype V] [DecidableEq V]
    (hK : 2 ≤ Fintype.card V) (T : RootedMACTree V) (N : Network V)
    (hN : IsBidirectedTreeNetwork N T) :
    cutSetBound N hK = (bidirectedTreeMinBw N T : ℝ) := by
  obtain ⟨hlow, hhigh⟩ := bidirectedTree_bounds hK T N hN
  exact le_antisymm hhigh (hlow.trans (lpLowerBound_le_cutSetBound N hK))

/-- The maximum All-Reduce computation rate of a bi-directed spanning tree network over any
finite field `F` equals the minimum link bandwidth `bidirectedTreeMinBw N T`. -/
theorem bidirectedTree_rate_eq_minBw {V : Type*} [Fintype V]
    (hK : 2 ≤ Fintype.card V) (T : RootedMACTree V) (N : Network V)
    (hN : IsBidirectedTreeNetwork N T) (F : Type*) [Field F] [Finite F] :
    maxComputationRate N F = (bidirectedTreeMinBw N T : ℝ) := by
  classical
  obtain ⟨hlow, hhigh⟩ := bidirectedTree_bounds hK T N hN
  exact le_antisymm
    ((maxComputationRate_le_cutSetBound N hK F).trans hhigh)
    (hlow.trans (lpLowerBound_le_maxComputationRate N hK F))

private lemma le_bidirectedTreeMinBw {V : Type*} [Fintype V]
    (hK : 2 ≤ Fintype.card V) (N : Network V) (T : RootedMACTree V) (c : ℕ)
    (hc : ∀ u : V, u ≠ T.root → c ≤ min (N.bw u (T.parent u)) (N.bw (T.parent u) u)) :
    c ≤ bidirectedTreeMinBw N T := by
  obtain ⟨uStar, huStar, hmin⟩ := exists_eq_bidirectedTreeMinBw hK N T
  rw [← hmin]
  exact hc uStar huStar

/-- Underlying 5-vertex rooted MAC tree for Figure 6(a) (`0` as root, `1 ↦ 0`, `2 ↦ 0`,
`3 ↦ 2`, `4 ↦ 2`). -/
@[expose] def fig6RootedMACTree : RootedMACTree (Fin 5) where
  root := 0
  parent := ![0, 0, 0, 2, 2]
  parent_root := rfl
  reaches_root v := ⟨2, by fin_cases v <;> rfl⟩

/-- Concrete 5-node bi-directed tree network from Figure 6(a), with edge bandwidths
`0 → 1 : 2`, `1 → 0 : 3`, `0 → 2 : 4`, `2 → 0 : 1`, `2 → 3 : 3`, `3 → 2 : 2`,
`2 → 4 : 2`, `4 → 2 : 2`, and `0` elsewhere. -/
@[expose] def fig6TreeNetwork : Network (Fin 5) where
  bw i j :=
    if i = 0 ∧ j = 1 then 2
    else if i = 1 ∧ j = 0 then 3
    else if i = 0 ∧ j = 2 then 4
    else if i = 2 ∧ j = 0 then 1
    else if i = 2 ∧ j = 3 then 3
    else if i = 3 ∧ j = 2 then 2
    else if i = 2 ∧ j = 4 then 2
    else if i = 4 ∧ j = 2 then 2
    else 0
  loopless i := by fin_cases i <;> rfl

/-- `fig6TreeNetwork` is a bi-directed spanning tree network supported on `fig6RootedMACTree`. -/
theorem fig6TreeNetwork_isBidirectedTree :
    IsBidirectedTreeNetwork fig6TreeNetwork fig6RootedMACTree := by
  refine ⟨fun i j hij ↦ ?_, fun i j hnot ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [fig6TreeNetwork, fig6RootedMACTree]
  · fin_cases i <;> fin_cases j <;> simp_all [fig6TreeNetwork, fig6RootedMACTree]

/-- The minimum link bandwidth of `fig6TreeNetwork` is `1`. -/
theorem fig6TreeNetwork_minBw :
    bidirectedTreeMinBw fig6TreeNetwork fig6RootedMACTree = 1 := by
  have h1 : 1 ≤ bidirectedTreeMinBw fig6TreeNetwork fig6RootedMACTree :=
    le_bidirectedTreeMinBw (by decide) fig6TreeNetwork fig6RootedMACTree 1 fun u hu ↦ by
      fin_cases u
      · exact absurd rfl hu
      · decide
      · decide
      · decide
      · decide
  have h2 : bidirectedTreeMinBw fig6TreeNetwork fig6RootedMACTree ≤ 1 :=
    bidirectedTreeMinBw_le_fwd fig6TreeNetwork fig6RootedMACTree (u := 2) (by decide)
  omega

/-- The maximum computation rate of `fig6TreeNetwork` over any finite field `F` is `1`. -/
theorem fig6TreeNetwork_rate_eq_one (F : Type*) [Field F] [Finite F] :
    maxComputationRate fig6TreeNetwork F = 1 := by
  rw [bidirectedTree_rate_eq_minBw (by decide) fig6RootedMACTree fig6TreeNetwork
    fig6TreeNetwork_isBidirectedTree F, fig6TreeNetwork_minBw, Nat.cast_one]

end BidirectedTrees

end Papers.arxiv_2602_22482
