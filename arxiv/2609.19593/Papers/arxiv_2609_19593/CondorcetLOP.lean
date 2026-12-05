module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daichi Kawashima, Noriyoshi Sukegawa,
   "Condorcet-type properties of the linear ordering problem with ties", arXiv:2609.19593 (v1),
   https://arxiv.org/abs/2609.19593. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19593.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Condorcet-Type Properties of the Linear Ordering Problem (`LOP`)

This module formalizes Section 2.2 (*"Theoretical properties of optimal solutions of the linear
ordering problem"*) of Daichi Kawashima and Noriyoshi Sukegawa, *"Condorcet-type properties of the
linear ordering problem with ties"* (`arXiv:2609.19593v1`), under standard Lean axioms:

1. **Condorcet winners for `LOP`**:
   `IsCondorcetWinner W u` ($w^\succ_{uv} > w^\succ_{vu}$ for all $v \in V \setminus \{u\}$) and
   uniqueness `IsCondorcetWinner.unique`.
2. **Majority graphs $G_W$ and $G_W^+$, semicompleteness, and SCC hierarchy**:
   the majority digraph `majorityGraph W` ($A_W = \{(u, v) : u \neq v, w^\succ_{uv} \ge
   w^\succ_{vu}\}$) and strict majority digraph `strictMajorityGraph W` ($A_W^+ = \{(u, v) :
   u \neq v, w^\succ_{uv} > w^\succ_{vu}\}$), semicompleteness `IsSemicomplete` and
   `isSemicomplete_majorityGraph`, linearity of the reachability order on
   $\mathcal{P}_W = (majorityGraph W).SCC$ (`majorityGraph_scc_le_total`,
   `isTotal_le_majorityGraph_scc`), inter-component strict dominance
   `strictMajorityGraph_adj_of_majorityGraph_toSCC_lt`, topological indexing
   `exists_majorityGraph_scc_topological_equiv` ($V_i \times V_j \subseteq A_W^+$ for
   $1 \le i < j \le m$), and refinement of $\mathcal{P}_W$ by $\mathcal{P}_W^+$
   (`toSCC_majorityGraph_le_of_toSCC_strictMajorityGraph_le`,
   `toSCC_majorityGraph_eq_of_toSCC_strictMajorityGraph_eq`).
3. **Strong Condorcet Criterion (`SCC`, `scc_lop`)**:
   if $u, v \in V$ belong to distinct strongly connected components of $\mathcal{P}_W^+$ and
   $(u, v) \in A_W^+$, then $\pi(u) < \pi(v)$ for every optimal strict ranking $\pi$ of
   $\texttt{LOP}(W)$.
4. **Extended Condorcet Criterion (`XCC`, `xcc_lop`, `xcc_lop_indexed`)**:
   if $V_i < V_j$ in $\mathcal{P}_W$, then $\pi(u) < \pi(v)$ for all $u \in V_i$, $v \in V_j$,
   and every optimal strict ranking $\pi$ of $\texttt{LOP}(W)$, deduced from `scc_lop`.
5. **Condorcet Criterion (`CC`, `cc_lop`)**:
   if $u$ is a Condorcet winner of $\texttt{LOP}(W)$, then $u$ forms the unique source singleton
   component of $\mathcal{P}_W$ and $\pi(u) = 1$ for every optimal strict ranking $\pi$ of
   $\texttt{LOP}(W)$, deduced from `xcc_lop`.
6. **Five-candidate separation benchmark (`fig2Weights`)**:
   concrete 5-candidate instance on `Fin 5` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e`) realizing the
   strict hierarchy among `CC`, `XCC`, and `SCC`.

## Main declarations

- `Papers.arxiv_2609_19593.IsCondorcetWinner`, `isCondorcetWinner_iff`,
  `IsCondorcetWinner.unique`
- `Papers.arxiv_2609_19593.majorityGraph`, `strictMajorityGraph`,
  `strictMajorityGraph_le_majorityGraph`, `IsSemicomplete`, `isSemicomplete_majorityGraph`
- `Papers.arxiv_2609_19593.strictMajorityGraph_adj_of_majorityGraph_toSCC_lt`,
  `majorityGraph_scc_le_total`, `isTotal_le_majorityGraph_scc`,
  `exists_majorityGraph_scc_topological_equiv`,
  `toSCC_majorityGraph_le_of_toSCC_strictMajorityGraph_le`,
  `toSCC_majorityGraph_eq_of_toSCC_strictMajorityGraph_eq`
- `Papers.arxiv_2609_19593.scc_lop`, `xcc_lop`, `xcc_lop_indexed`, `cc_lop`
- `Papers.arxiv_2609_19593.fig2Weights`, `isCondorcetWinner_fig2Weights_zero`,
  `fig2Weights_optimal_rank_zero`, `fig2Weights_majorityGraph_toSCC_one_eq_two`,
  `fig2Weights_strictMajorityGraph_toSCC_one_ne_two`, `fig2Weights_optimal_one_lt_two`

## Source correspondence

- `final_KS_v2.tex`, Section 2.2 (lines 209–372):
  - Definition 1 (lines 212–219): `IsCondorcetWinner`, `IsCondorcetWinner.unique`.
  - Proposition 1 (`CC`, lines 222–224, 275–276): `cc_lop`,
    `IsCondorcetWinner.carrier_toSCC_majorityGraph`, `IsCondorcetWinner.toSCC_majorityGraph_lt`.
  - Definition 2 & discussion (lines 231–258, 264–266, 273–274): `majorityGraph`,
    `strictMajorityGraph`, `IsSemicomplete`, `isSemicomplete_majorityGraph`,
    `strictMajorityGraph_adj_of_majorityGraph_toSCC_lt`, `isTotal_le_majorityGraph_scc`,
    `exists_majorityGraph_scc_topological_equiv`,
    `toSCC_majorityGraph_eq_of_toSCC_strictMajorityGraph_eq`.
  - Proposition 2 (`XCC`, lines 259–262): `xcc_lop`, `xcc_lop_indexed`.
  - Proposition 3 (`SCC`, , lines 268–271): `scc_lop`.
  - Figure 2 (, lines 278–372): `fig2Weights` and its component and
    optimality theorems.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2609_19593

/-! ### 1. Condorcet winners for the linear ordering problem -/

/-- A candidate $u \in V$ is a Condorcet winner for an instance $\texttt{LOP}(W)$ if
$w^\succ_{uv} > w^\succ_{vu}$ for every $v \in V \setminus \{u\}$. -/
def IsCondorcetWinner {V : Type*} (W : LOPWeights V) (u : V) : Prop :=
  ∀ v : V, v ≠ u → W.wStrict v u < W.wStrict u v

/-- Definitional unfolding of `IsCondorcetWinner`. -/
lemma isCondorcetWinner_def {V : Type*} (W : LOPWeights V) (u : V) :
    IsCondorcetWinner W u = (∀ v : V, v ≠ u → W.wStrict v u < W.wStrict u v) := rfl

/-- Characterization of `IsCondorcetWinner`. -/
@[simp, grind =]
theorem isCondorcetWinner_iff {V : Type*} {W : LOPWeights V} {u : V} :
    IsCondorcetWinner W u ↔ ∀ v : V, v ≠ u → W.wStrict v u < W.wStrict u v := .rfl

/-- An instance $\texttt{LOP}(W)$ admits at most one Condorcet winner. -/
theorem IsCondorcetWinner.unique {V : Type*} {W : LOPWeights V} {u v : V}
    (hu : IsCondorcetWinner W u) (hv : IsCondorcetWinner W v) : u = v := by
  by_contra huv
  exact lt_asymm (hu v (Ne.symm huv)) (hv u huv)

/-! ### 2. Majority graphs $G_W$ and $G_W^+$, semicompleteness, and SCC structure -/

/-- The majority graph $G_W = (V, A_W)$ of an instance $\texttt{LOP}(W)$, with arc set
$A_W = \{(u, v) : \{u, v\} \in \mathcal{U},\ w^\succ_{uv} \ge w^\succ_{vu}\}$. -/
def majorityGraph {V : Type*} (W : LOPWeights V) : Digraph V where
  Adj u v := u ≠ v ∧ W.wStrict v u ≤ W.wStrict u v

/-- Definitional unfolding of `majorityGraph`. -/
lemma majorityGraph_def {V : Type*} (W : LOPWeights V) :
    majorityGraph W = ⟨fun u v ↦ u ≠ v ∧ W.wStrict v u ≤ W.wStrict u v⟩ := rfl

/-- Adjacency characterization for `majorityGraph`. -/
@[simp, grind =]
theorem majorityGraph_adj {V : Type*} (W : LOPWeights V) (u v : V) :
    (majorityGraph W).Adj u v ↔ u ≠ v ∧ W.wStrict v u ≤ W.wStrict u v := .rfl

/-- The strict majority graph $G_W^+ = (V, A_W^+)$ of an instance $\texttt{LOP}(W)$, with arc set
$A_W^+ = \{(u, v) : \{u, v\} \in \mathcal{U},\ w^\succ_{uv} > w^\succ_{vu}\}$. -/
def strictMajorityGraph {V : Type*} (W : LOPWeights V) : Digraph V where
  Adj u v := u ≠ v ∧ W.wStrict v u < W.wStrict u v

/-- Definitional unfolding of `strictMajorityGraph`. -/
lemma strictMajorityGraph_def {V : Type*} (W : LOPWeights V) :
    strictMajorityGraph W = ⟨fun u v ↦ u ≠ v ∧ W.wStrict v u < W.wStrict u v⟩ := rfl

/-- Adjacency characterization for `strictMajorityGraph`. -/
@[simp, grind =]
theorem strictMajorityGraph_adj {V : Type*} (W : LOPWeights V) (u v : V) :
    (strictMajorityGraph W).Adj u v ↔ u ≠ v ∧ W.wStrict v u < W.wStrict u v := .rfl

/-- The majority graph $G_W$ is loopless. -/
theorem isLoopless_majorityGraph {V : Type*} (W : LOPWeights V) :
    (majorityGraph W).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- The strict majority graph $G_W^+$ is loopless. -/
theorem isLoopless_strictMajorityGraph {V : Type*} (W : LOPWeights V) :
    (strictMajorityGraph W).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- The strict majority graph $G_W^+$ is asymmetric (`IsOriented`). -/
theorem isOriented_strictMajorityGraph {V : Type*} (W : LOPWeights V) :
    (strictMajorityGraph W).IsOriented :=
  Digraph.isOriented_iff.mpr fun _ _ huv hvu ↦ lt_asymm huv.2 hvu.2

/-- The strict majority graph $G_W^+$ is a spanning subdigraph of the majority graph $G_W$. -/
theorem strictMajorityGraph_le_majorityGraph {V : Type*} (W : LOPWeights V) :
    strictMajorityGraph W ≤ majorityGraph W :=
  fun _ _ h ↦ ⟨h.1, h.2.le⟩

/-- A candidate $u$ is a Condorcet winner if and only if $(u, v) \in A_W^+$ for every $v \neq u$. -/
theorem isCondorcetWinner_iff_forall_strictMajorityGraph_adj
    {V : Type*} {W : LOPWeights V} {u : V} :
    IsCondorcetWinner W u ↔ ∀ v : V, v ≠ u → (strictMajorityGraph W).Adj u v :=
  ⟨fun h v hvu ↦ ⟨hvu.symm, h v hvu⟩, fun h v hvu ↦ (h v hvu).2⟩

noncomputable instance instFintypeMajorityGraphSCC {V : Type*} [Fintype V] (W : LOPWeights V) :
    Fintype (majorityGraph W).SCC :=
  Fintype.ofFinite (majorityGraph W).SCC

noncomputable instance instFintypeStrictMajorityGraphSCC {V : Type*} [Fintype V]
    (W : LOPWeights V) : Fintype (strictMajorityGraph W).SCC :=
  Fintype.ofFinite (strictMajorityGraph W).SCC

/-- A directed graph $D$ is semicomplete if at least one of $(u, v)$ and $(v, u)$ is present for
every pair of distinct vertices $u \neq v$. -/
def IsSemicomplete {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u

/-- Definitional unfolding of `IsSemicomplete`. -/
lemma isSemicomplete_def {V : Type*} (D : Digraph V) :
    IsSemicomplete D = (∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u) := rfl

/-- Characterization of `IsSemicomplete`. -/
@[simp, grind =]
theorem isSemicomplete_iff {V : Type*} {D : Digraph V} :
    IsSemicomplete D ↔ ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u := .rfl

/-- The majority graph $G_W$ of any instance $\texttt{LOP}(W)$ is semicomplete. -/
theorem isSemicomplete_majorityGraph {V : Type*} (W : LOPWeights V) :
    IsSemicomplete (majorityGraph W) := by
  intro u v huv
  rcases le_total (W.wStrict v u) (W.wStrict u v) with hle | hle
  · exact .inl ⟨huv, hle⟩
  · exact .inr ⟨huv.symm, hle⟩

/-- In a semicomplete digraph $D$, any two strongly connected components are comparable in the
reachability partial order. -/
theorem IsSemicomplete.scc_le_total {V : Type*} {D : Digraph V} (hD : IsSemicomplete D)
    (C₁ C₂ : D.SCC) : C₁ ≤ C₂ ∨ C₂ ≤ C₁ := by
  obtain ⟨u, rfl⟩ := D.toSCC_surjective C₁
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C₂
  by_cases huv : u = v
  · exact .inl (huv ▸ le_rfl)
  · rcases hD u v huv with hadj | hadj
    · exact .inl (Digraph.toSCC_le_of_adj hadj)
    · exact .inr (Digraph.toSCC_le_of_adj hadj)

/-- Any two strongly connected components in $\mathcal{P}_W = (majorityGraph W).SCC$ are comparable
in the reachability order. -/
theorem majorityGraph_scc_le_total {V : Type*} (W : LOPWeights V)
    (C₁ C₂ : (majorityGraph W).SCC) : C₁ ≤ C₂ ∨ C₂ ≤ C₁ :=
  (isSemicomplete_majorityGraph W).scc_le_total C₁ C₂

/-- The reachability partial order on $\mathcal{P}_W = (majorityGraph W).SCC$ is total. -/
theorem isTotal_le_majorityGraph_scc {V : Type*} (W : LOPWeights V) :
    Std.Total (· ≤ · : (majorityGraph W).SCC → (majorityGraph W).SCC → Prop) :=
  ⟨majorityGraph_scc_le_total W⟩

/-- Any arc of $G_W$ between distinct strongly connected components of $\mathcal{P}_W$ is a strict
majority arc in $G_W^+$. -/
theorem strictMajorityGraph_adj_of_majorityGraph_adj_of_toSCC_ne {V : Type*} (W : LOPWeights V)
    {u v : V} (hne : (majorityGraph W).toSCC u ≠ (majorityGraph W).toSCC v)
    (hadj : (majorityGraph W).Adj u v) : (strictMajorityGraph W).Adj u v := by
  refine ⟨hadj.1, lt_of_le_of_ne hadj.2 fun heq ↦ hne ?_⟩
  have hadj_rev : (majorityGraph W).Adj v u := ⟨hadj.1.symm, heq.ge⟩
  exact le_antisymm (Digraph.toSCC_le_of_adj hadj) (Digraph.toSCC_le_of_adj hadj_rev)

/-- Between any two distinct strongly connected components of $G_W$ with
$\mathrm{toSCC}(u) < \mathrm{toSCC}(v)$, the arc $(u, v)$ belongs to $A_W^+$. -/
theorem strictMajorityGraph_adj_of_majorityGraph_toSCC_lt {V : Type*} (W : LOPWeights V)
    {u v : V} (hlt : (majorityGraph W).toSCC u < (majorityGraph W).toSCC v) :
    (strictMajorityGraph W).Adj u v := by
  have huv : u ≠ v := fun h ↦ hlt.ne (congrArg (majorityGraph W).toSCC h)
  rcases isSemicomplete_majorityGraph W u v huv with hadj | hadj
  · exact strictMajorityGraph_adj_of_majorityGraph_adj_of_toSCC_ne W hlt.ne hadj
  · exact (not_le_of_gt hlt (Digraph.toSCC_le_of_adj hadj)).elim

/-- If $C_1 < C_2$ in $\mathcal{P}_W$, then $C_1 \times C_2 \subseteq A_W^+$: every candidate in
$C_1$ strictly defeats every candidate in $C_2$. -/
theorem strictMajorityGraph_adj_of_majorityGraph_scc_lt {V : Type*} (W : LOPWeights V)
    {C₁ C₂ : (majorityGraph W).SCC} (hC : C₁ < C₂) {u v : V}
    (hu : u ∈ C₁.carrier) (hv : v ∈ C₂.carrier) : (strictMajorityGraph W).Adj u v := by
  rw [Digraph.SCC.mem_carrier] at hu hv
  exact strictMajorityGraph_adj_of_majorityGraph_toSCC_lt W (hu.symm ▸ hv.symm ▸ hC)

/-- **Topological indexing of $\mathcal{P}_W$**: there exists a bijection
$e : \mathcal{P}_W \simeq \mathrm{Fin}(|\mathcal{P}_W|)$ that is strictly order-preserving
($e(C_1) < e(C_2) \leftrightarrow C_1 < C_2$) and satisfies $C_1 \times C_2 \subseteq A_W^+$
whenever $e(C_1) < e(C_2)$. -/
theorem exists_majorityGraph_scc_topological_equiv {V : Type*} [Fintype V] (W : LOPWeights V) :
    ∃ e : (majorityGraph W).SCC ≃ Fin (Fintype.card (majorityGraph W).SCC),
      (∀ ⦃C₁ C₂ : (majorityGraph W).SCC⦄, e C₁ < e C₂ ↔ C₁ < C₂) ∧
      (∀ ⦃C₁ C₂ : (majorityGraph W).SCC⦄, e C₁ < e C₂ →
        ∀ u ∈ C₁.carrier, ∀ v ∈ C₂.carrier, (strictMajorityGraph W).Adj u v) := by
  obtain ⟨e, he⟩ :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mp (Digraph.isAcyclic_condensation (majorityGraph W))
  have hlt_imp : ∀ ⦃C₁ C₂ : (majorityGraph W).SCC⦄, C₁ < C₂ → e C₁ < e C₂ := by
    intro C₁ C₂ hlt
    have htr := (Digraph.transGen_condensation_iff_lt (D := majorityGraph W)).mpr hlt
    clear hlt
    induction htr with
    | single hadj => exact he hadj
    | tail _ hadj ih => exact ih.trans (he hadj)
  have hiff : ∀ ⦃C₁ C₂ : (majorityGraph W).SCC⦄, e C₁ < e C₂ ↔ C₁ < C₂ := by
    intro C₁ C₂
    refine ⟨fun h ↦ ?_, fun h ↦ hlt_imp h⟩
    rcases majorityGraph_scc_le_total W C₁ C₂ with hle | hle
    · exact lt_of_le_of_ne hle (fun heq ↦ h.ne (congrArg e heq))
    · rcases eq_or_lt_of_le hle with rfl | hgt
      · exact (lt_irrefl _ h).elim
      · exact (lt_asymm h (hlt_imp hgt)).elim
  exact ⟨e, hiff, fun C₁ C₂ h u hu v hv ↦
    strictMajorityGraph_adj_of_majorityGraph_scc_lt W (hiff.mp h) hu hv⟩

/-- Reachability between components in $\mathcal{P}_W^+$ implies reachability in $\mathcal{P}_W$. -/
theorem toSCC_majorityGraph_le_of_toSCC_strictMajorityGraph_le {V : Type*} (W : LOPWeights V)
    {u v : V} (h : (strictMajorityGraph W).toSCC u ≤ (strictMajorityGraph W).toSCC v) :
    (majorityGraph W).toSCC u ≤ (majorityGraph W).toSCC v :=
  Digraph.toSCC_le_iff.mpr
    (ReflTransGen.mono (strictMajorityGraph_le_majorityGraph W) _ _ (Digraph.toSCC_le_iff.mp h))

/-- The strongly connected component decomposition $\mathcal{P}_W^+$ of $G_W^+$ refines
$\mathcal{P}_W$: candidates in the same component of $G_W^+$ belong to the same component of
$G_W$. -/
theorem toSCC_majorityGraph_eq_of_toSCC_strictMajorityGraph_eq {V : Type*} (W : LOPWeights V)
    {u v : V} (h : (strictMajorityGraph W).toSCC u = (strictMajorityGraph W).toSCC v) :
    (majorityGraph W).toSCC u = (majorityGraph W).toSCC v :=
  le_antisymm
    (toSCC_majorityGraph_le_of_toSCC_strictMajorityGraph_le W h.le)
    (toSCC_majorityGraph_le_of_toSCC_strictMajorityGraph_le W h.ge)

/-- Candidates belonging to distinct components of $\mathcal{P}_W$ belong to distinct components of
$\mathcal{P}_W^+$. -/
theorem toSCC_strictMajorityGraph_ne_of_toSCC_majorityGraph_ne {V : Type*} (W : LOPWeights V)
    {u v : V} (h : (majorityGraph W).toSCC u ≠ (majorityGraph W).toSCC v) :
    (strictMajorityGraph W).toSCC u ≠ (strictMajorityGraph W).toSCC v :=
  fun h' ↦ h (toSCC_majorityGraph_eq_of_toSCC_strictMajorityGraph_eq W h')

/-! ### 3. Strong Condorcet Criterion (`SCC`) -/

private def lopPairContrib {V : Type*} [Fintype V]
    (W : LOPWeights V) (π : StrictRanking V) (u v : V) : ℝ :=
  (if π.Prefers u v then W.wStrict u v else 0) +
    (if π.Prefers v u then W.wStrict v u else 0)

private lemma lopPairContrib_of_prefers {V : Type*} [Fintype V]
    (W : LOPWeights V) {π : StrictRanking V} {u v : V} (h : π.Prefers u v) :
    lopPairContrib W π u v = W.wStrict u v := by
  have hnot : ¬ π.Prefers v u := π.prefers_asymm h
  rw [StrictRanking.prefers_iff] at h hnot
  simp [lopPairContrib, h, hnot]

private lemma lopPairContrib_of_prefers_rev {V : Type*} [Fintype V]
    (W : LOPWeights V) {π : StrictRanking V} {u v : V} (h : π.Prefers v u) :
    lopPairContrib W π u v = W.wStrict v u := by
  have hnot : ¬ π.Prefers u v := π.prefers_asymm h
  rw [StrictRanking.prefers_iff] at h hnot
  simp [lopPairContrib, h, hnot]

private lemma lopPairContrib_le_of_prefers_of_le {V : Type*} [Fintype V]
    (W : LOPWeights V) {π π' : StrictRanking V} {u v : V} (huv : u ≠ v)
    (hπ' : π'.Prefers u v) (hw : W.wStrict v u ≤ W.wStrict u v) :
    lopPairContrib W π u v ≤ lopPairContrib W π' u v := by
  rw [lopPairContrib_of_prefers W hπ']
  rcases π.prefers_or_prefers_of_ne huv with hπ | hπ
  · rw [lopPairContrib_of_prefers W hπ]
  · rw [lopPairContrib_of_prefers_rev W hπ]; exact hw

private lemma mul_add_rank_lt_iff {V : Type*} [Fintype V] (π : StrictRanking V)
    {a b : ℕ} {x y : V} :
    a * (Fintype.card V + 1) + π x < b * (Fintype.card V + 1) + π y ↔
      a < b ∨ (a = b ∧ π x < π y) := by
  have hx : π x ≤ Fintype.card V := π.rank_le_card x
  have hy : π y ≤ Fintype.card V := π.rank_le_card y
  rcases lt_trichotomy a b with hab | rfl | hba
  · refine iff_of_true ?_ (.inl hab)
    have hle : (a + 1) * (Fintype.card V + 1) ≤ b * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right (Fintype.card V + 1) hab
    linarith
  · simp
  · refine iff_of_false ?_ (by omega)
    have hle : (b + 1) * (Fintype.card V + 1) ≤ a * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right (Fintype.card V + 1) hba
    linarith

/-- **Strong Condorcet Criterion (`SCC`)**: if candidates $u, v \in V$ belong to distinct strongly
connected components of $\mathcal{P}_W^+$ and $(u, v) \in A_W^+$, then $\pi(u) < \pi(v)$ for every
optimal solution $\pi$ to $\texttt{LOP}(W)$. -/
theorem scc_lop {V : Type*} [Fintype V] [DecidableEq V] (W : LOPWeights V) {u v : V}
    (hcomp : (strictMajorityGraph W).toSCC u ≠ (strictMajorityGraph W).toSCC v)
    (hadj : (strictMajorityGraph W).Adj u v)
    {π : StrictRanking V} (hπ : IsOptimalLOP W π) : π u < π v := by
  obtain ⟨e, he⟩ :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mp
      (Digraph.isAcyclic_condensation (strictMajorityGraph W))
  let f : V → ℕ := fun x ↦
    (e ((strictMajorityGraph W).toSCC x)).1 * (Fintype.card V + 1) + π x
  have hf_lt : ∀ {x y : V}, f x < f y ↔
      e ((strictMajorityGraph W).toSCC x) < e ((strictMajorityGraph W).toSCC y) ∨
        ((strictMajorityGraph W).toSCC x = (strictMajorityGraph W).toSCC y ∧ π x < π y) := by
    intro x y
    dsimp only [f]
    rw [mul_add_rank_lt_iff π, Fin.lt_def, ← Fin.ext_iff, e.injective.eq_iff]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hnot1 : ¬ f x < f y := by omega
    have hnot2 : ¬ f y < f x := by omega
    rw [hf_lt] at hnot1 hnot2
    have hC : (strictMajorityGraph W).toSCC x = (strictMajorityGraph W).toSCC y := by
      apply e.injective
      exact le_antisymm (not_lt.mp fun h ↦ hnot2 (.inl h)) (not_lt.mp fun h ↦ hnot1 (.inl h))
    exact π.injective (le_antisymm
      (not_lt.mp fun h ↦ hnot2 (.inr ⟨hC.symm, h⟩))
      (not_lt.mp fun h ↦ hnot1 (.inr ⟨hC, h⟩)))
  let π' : StrictRanking V := StrictRanking.ofScore f hf_inj
  have hπ'_prefers_of_adj : ∀ {x y : V},
      (strictMajorityGraph W).toSCC x ≠ (strictMajorityGraph W).toSCC y →
      (strictMajorityGraph W).Adj x y → π'.Prefers x y := by
    intro x y hne hxy
    rw [StrictRanking.ofScore_prefers_iff, hf_lt]
    exact .inl (he ⟨hne, x, y, rfl, rfl, hxy⟩)
  have hle_all : ∀ s ∈ unorderedPairs V,
      Sym2.lift ⟨lopPairContrib W π, fun _ _ ↦ add_comm _ _⟩ s ≤
        Sym2.lift ⟨lopPairContrib W π', fun _ _ ↦ add_comm _ _⟩ s := by
    intro s hs
    induction s using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := mk_mem_unorderedPairs.mp hs
      change lopPairContrib W π x y ≤ lopPairContrib W π' x y
      by_cases hC : (strictMajorityGraph W).toSCC x = (strictMajorityGraph W).toSCC y
      · have hpref1 : π'.Prefers x y ↔ π.Prefers x y := by
          rw [StrictRanking.ofScore_prefers_iff, hf_lt, StrictRanking.prefers_iff]
          simp [hC]
        have hpref2 : π'.Prefers y x ↔ π.Prefers y x := by
          rw [StrictRanking.ofScore_prefers_iff, hf_lt, StrictRanking.prefers_iff]
          simp [hC.symm]
        simp only [lopPairContrib, hpref1, hpref2, le_rfl]
      · rcases lt_trichotomy (W.wStrict y x) (W.wStrict x y) with hlt | heq | hgt
        · exact lopPairContrib_le_of_prefers_of_le W hxy
            (hπ'_prefers_of_adj hC ⟨hxy, hlt⟩) hlt.le
        · rcases π.prefers_or_prefers_of_ne hxy with h1 | h1 <;>
            rcases π'.prefers_or_prefers_of_ne hxy with h2 | h2
          · rw [lopPairContrib_of_prefers W h1, lopPairContrib_of_prefers W h2]
          · rw [lopPairContrib_of_prefers W h1, lopPairContrib_of_prefers_rev W h2, heq]
          · rw [lopPairContrib_of_prefers_rev W h1, lopPairContrib_of_prefers W h2, heq]
          · rw [lopPairContrib_of_prefers_rev W h1, lopPairContrib_of_prefers_rev W h2]
        · rw [show lopPairContrib W π x y = lopPairContrib W π y x from add_comm _ _,
            show lopPairContrib W π' x y = lopPairContrib W π' y x from add_comm _ _]
          exact lopPairContrib_le_of_prefers_of_le W hxy.symm
            (hπ'_prefers_of_adj (Ne.symm hC) ⟨hxy.symm, hgt⟩) hgt.le
  by_contra hnot
  have hvu : π.Prefers v u := by
    rcases π.prefers_or_prefers_of_ne hadj.1 with h | h
    · exact (hnot h).elim
    · exact h
  have huv_lt :
      Sym2.lift ⟨lopPairContrib W π, fun _ _ ↦ add_comm _ _⟩ s(u, v) <
        Sym2.lift ⟨lopPairContrib W π', fun _ _ ↦ add_comm _ _⟩ s(u, v) := by
    change lopPairContrib W π u v < lopPairContrib W π' u v
    rw [lopPairContrib_of_prefers_rev W hvu,
      lopPairContrib_of_prefers W (hπ'_prefers_of_adj hcomp hadj)]
    exact hadj.2
  have hobj_lt : lopObjective W π < lopObjective W π' :=
    Finset.sum_lt_sum hle_all ⟨s(u, v), mk_mem_unorderedPairs.mpr hadj.1, huv_lt⟩
  exact not_le_of_gt hobj_lt (hπ π')

/-! ### 4. Extended Condorcet Criterion (`XCC`) -/

/-- **Extended Condorcet Criterion (`XCC`)**: if $C_1 < C_2$ in
$\mathcal{P}_W = (majorityGraph W).SCC$, then $\pi(u) < \pi(v)$ for every $u \in C_1$, every
$v \in C_2$, and every optimal solution $\pi$ to $\texttt{LOP}(W)$. -/
theorem xcc_lop {V : Type*} [Fintype V] [DecidableEq V] (W : LOPWeights V)
    {C₁ C₂ : (majorityGraph W).SCC} (hC : C₁ < C₂)
    {u v : V} (hu : u ∈ C₁.carrier) (hv : v ∈ C₂.carrier)
    {π : StrictRanking V} (hπ : IsOptimalLOP W π) : π u < π v := by
  have hadj : (strictMajorityGraph W).Adj u v :=
    strictMajorityGraph_adj_of_majorityGraph_scc_lt W hC hu hv
  rw [Digraph.SCC.mem_carrier] at hu hv
  have hne : (majorityGraph W).toSCC u ≠ (majorityGraph W).toSCC v := by
    rw [hu, hv]; exact hC.ne
  exact scc_lop W (toSCC_strictMajorityGraph_ne_of_toSCC_majorityGraph_ne W hne) hadj hπ

/-- **Extended Condorcet Criterion (`XCC`, topologically indexed form)**: under any topological
indexing $e : \mathcal{P}_W \simeq \mathrm{Fin}(|\mathcal{P}_W|)$ with
$C_1 \times C_2 \subseteq A_W^+$ for $e(C_1) < e(C_2)$, every $u \in C_1$, $v \in C_2$, and optimal
solution $\pi$ to $\texttt{LOP}(W)$ satisfies $\pi(u) < \pi(v)$. -/
theorem xcc_lop_indexed {V : Type*} [Fintype V] [DecidableEq V] (W : LOPWeights V)
    (e : (majorityGraph W).SCC ≃ Fin (Fintype.card (majorityGraph W).SCC))
    (he : ∀ ⦃C₁ C₂ : (majorityGraph W).SCC⦄, e C₁ < e C₂ →
      ∀ u ∈ C₁.carrier, ∀ v ∈ C₂.carrier, (strictMajorityGraph W).Adj u v)
    {C₁ C₂ : (majorityGraph W).SCC} (hij : e C₁ < e C₂)
    {u v : V} (hu : u ∈ C₁.carrier) (hv : v ∈ C₂.carrier)
    {π : StrictRanking V} (hπ : IsOptimalLOP W π) : π u < π v := by
  have hadj : (strictMajorityGraph W).Adj u v := he hij u hu v hv
  have hC : C₁ < C₂ := by
    refine lt_of_le_of_ne ?_ (fun h ↦ hij.ne (congrArg e h))
    rw [← hu, ← hv]
    exact Digraph.toSCC_le_of_adj (strictMajorityGraph_le_majorityGraph W hadj)
  exact xcc_lop W hC hu hv hπ

/-! ### 5. Condorcet Criterion (`CC`) -/

/-- A Condorcet winner is a source vertex of the majority graph $G_W$. -/
theorem IsCondorcetWinner.isSource_majorityGraph {V : Type*} {W : LOPWeights V} {u : V}
    (hu : IsCondorcetWinner W u) : (majorityGraph W).IsSource u := by
  intro v hvu
  exact not_lt_of_ge hvu.2 (hu v hvu.1)

/-- A Condorcet winner is a source vertex of the strict majority graph $G_W^+$. -/
theorem IsCondorcetWinner.isSource_strictMajorityGraph {V : Type*} {W : LOPWeights V} {u : V}
    (hu : IsCondorcetWinner W u) : (strictMajorityGraph W).IsSource u :=
  hu.isSource_majorityGraph.anti (strictMajorityGraph_le_majorityGraph W)

/-- A Condorcet winner $u$ forms a singleton strongly connected component $\{u\}$ in
$\mathcal{P}_W$. -/
theorem IsCondorcetWinner.carrier_toSCC_majorityGraph {V : Type*} {W : LOPWeights V} {u : V}
    (hu : IsCondorcetWinner W u) : ((majorityGraph W).toSCC u).carrier = {u} := by
  ext v
  simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hvu, _⟩ ↦ hu.isSource_majorityGraph.eq_of_reflTransGen hvu,
    fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

/-- A Condorcet winner $u$ strictly precedes the component of every other candidate $v \neq u$ in
$\mathcal{P}_W$. -/
theorem IsCondorcetWinner.toSCC_majorityGraph_lt {V : Type*} {W : LOPWeights V} {u v : V}
    (hu : IsCondorcetWinner W u) (hvu : v ≠ u) :
    (majorityGraph W).toSCC u < (majorityGraph W).toSCC v := by
  have hadj : (majorityGraph W).Adj u v := ⟨hvu.symm, (hu v hvu).le⟩
  refine lt_of_le_of_ne (Digraph.toSCC_le_of_adj hadj) fun heq ↦ hvu ?_
  have hv_mem : v ∈ ((majorityGraph W).toSCC u).carrier := heq.symm
  rwa [hu.carrier_toSCC_majorityGraph, Set.mem_singleton_iff] at hv_mem

/-- **Condorcet Criterion (`CC`)**: if $u$ is a Condorcet winner of $\texttt{LOP}(W)$, then
$\pi(u) = 1$ for every optimal solution $\pi$ to $\texttt{LOP}(W)$. -/
theorem cc_lop {V : Type*} [Fintype V] [DecidableEq V] (W : LOPWeights V)
    {u : V} (hu : IsCondorcetWinner W u)
    {π : StrictRanking V} (hπ : IsOptimalLOP W π) : π u = 1 := by
  have hlt : ∀ v : V, v ≠ u → π u < π v := fun v hvu ↦
    xcc_lop W (hu.toSCC_majorityGraph_lt hvu) rfl rfl hπ
  have h1_le : 1 ≤ π u := π.one_le_rank u
  by_contra hne
  have h1_mem : 1 ∈ Finset.Icc 1 (Fintype.card V) :=
    Finset.mem_Icc.mpr ⟨le_rfl, h1_le.trans (π.rank_le_card u)⟩
  obtain ⟨v, hv⟩ := π.surjective_on_Icc 1 h1_mem
  have hvu : v ≠ u := fun h ↦ hne (h ▸ hv)
  have hlt_v := hlt v hvu
  omega

/-! ### 6. Five-candidate benchmark separating `CC`, `XCC`, and `SCC` -/

/-- Pairwise strict preference weights on `Fin 5` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e`)
illustrating the hierarchy among `CC`, `XCC`, and `SCC`:
- candidate `0` (`a`) strictly defeats `1, 2, 3, 4` (`wStrict 0 j = 2`, `wStrict j 0 = 1`);
- candidates `1, 2, 3` (`b, c, d`) strictly defeat `4` (`e`) (`wStrict i 4 = 2`, `wStrict 4 i = 1`);
- candidate `1` (`b`) strictly defeats `2` (`c`) (`wStrict 1 2 = 2`, `wStrict 2 1 = 1`);
- pairs `{1, 3}` (`{b, d}`) and `{2, 3}` (`{c, d}`) are tied (`wStrict = 1` in both directions). -/
def fig2WStrict (u v : Fin 5) : ℝ :=
  if u = v then 0
  else if u = 0 then 2
  else if v = 0 then 1
  else if v = 4 then 2
  else if u = 4 then 1
  else if u = 1 ∧ v = 2 then 2
  else if u = 2 ∧ v = 1 then 1
  else 1

theorem fig2WStrict_nonneg (u v : Fin 5) : 0 ≤ fig2WStrict u v := by
  unfold fig2WStrict
  split_ifs <;> norm_num

/-- The 5-candidate `LOPWeights (Fin 5)` benchmark instance separating `CC`, `XCC`, and `SCC`. -/
def fig2Weights : LOPWeights (Fin 5) where
  wStrict := fig2WStrict
  wStrict_nonneg := fig2WStrict_nonneg

/-- Candidate `0` (`a`) is the Condorcet winner of `fig2Weights`. -/
theorem isCondorcetWinner_fig2Weights_zero : IsCondorcetWinner fig2Weights 0 := by
  intro v hv
  fin_cases v <;> first | contradiction | norm_num [fig2Weights, fig2WStrict]

/-- By `CC` (`cc_lop`), every optimal strict ranking of `fig2Weights` ranks candidate `0` (`a`)
first ($\pi(0) = 1$). -/
theorem fig2Weights_optimal_rank_zero {π : StrictRanking (Fin 5)}
    (hπ : IsOptimalLOP fig2Weights π) : π 0 = 1 :=
  cc_lop fig2Weights isCondorcetWinner_fig2Weights_zero hπ

/-- In the majority graph $G_W$ of `fig2Weights`, the tied comparisons between `1` (`b`) and `3`
(`d`) and between `2` (`c`) and `3` (`d`) produce the four arcs `(1, 3), (3, 1), (2, 3), (3, 2)`. -/
theorem fig2Weights_majorityGraph_tied_arcs :
    (majorityGraph fig2Weights).Adj 1 3 ∧
      (majorityGraph fig2Weights).Adj 3 1 ∧
      (majorityGraph fig2Weights).Adj 2 3 ∧
      (majorityGraph fig2Weights).Adj 3 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [majorityGraph_adj]; refine ⟨by decide, ?_⟩; norm_num [fig2Weights, fig2WStrict])

/-- Candidates `1` (`b`) and `3` (`d`) belong to the same strongly connected component of $G_W$. -/
theorem fig2Weights_majorityGraph_toSCC_one_eq_three :
    (majorityGraph fig2Weights).toSCC 1 = (majorityGraph fig2Weights).toSCC 3 := by
  obtain ⟨h13, h31, -, -⟩ := fig2Weights_majorityGraph_tied_arcs
  exact Digraph.toSCC_eq_iff.mpr ⟨.single h13, .single h31⟩

/-- Candidates `2` (`c`) and `3` (`d`) belong to the same strongly connected component of $G_W$. -/
theorem fig2Weights_majorityGraph_toSCC_two_eq_three :
    (majorityGraph fig2Weights).toSCC 2 = (majorityGraph fig2Weights).toSCC 3 := by
  obtain ⟨-, -, h23, h32⟩ := fig2Weights_majorityGraph_tied_arcs
  exact Digraph.toSCC_eq_iff.mpr ⟨.single h23, .single h32⟩

/-- Candidates `1` (`b`) and `2` (`c`) belong to the same strongly connected component of $G_W$,
so `XCC` alone does not order `1` and `2`. -/
theorem fig2Weights_majorityGraph_toSCC_one_eq_two :
    (majorityGraph fig2Weights).toSCC 1 = (majorityGraph fig2Weights).toSCC 2 :=
  fig2Weights_majorityGraph_toSCC_one_eq_three.trans
    fig2Weights_majorityGraph_toSCC_two_eq_three.symm

/-- Candidate `4` (`e`) is a sink vertex of the majority graph $G_W$ of `fig2Weights`. -/
theorem fig2Weights_majorityGraph_isSink_four :
    (majorityGraph fig2Weights).IsSink 4 := by
  intro v h4v
  rw [majorityGraph_adj] at h4v
  rcases h4v with ⟨hneq, hle⟩
  fin_cases v <;> first | contradiction |
    (norm_num [fig2Weights, fig2WStrict] at hle)

/-- In $\mathcal{P}_W$, the middle component containing `{1, 2, 3}` strictly precedes the component
of `4` (`e`). -/
theorem fig2Weights_majorityGraph_toSCC_three_lt_four :
    (majorityGraph fig2Weights).toSCC 3 < (majorityGraph fig2Weights).toSCC 4 := by
  have hadj : (majorityGraph fig2Weights).Adj 3 4 := by
    rw [majorityGraph_adj]
    refine ⟨by decide, ?_⟩
    norm_num [fig2Weights, fig2WStrict]
  refine lt_of_le_of_ne (Digraph.toSCC_le_of_adj hadj) fun heq ↦ ?_
  have h43 : ReflTransGen (majorityGraph fig2Weights).Adj 4 3 :=
    (Digraph.toSCC_eq_iff.mp heq).2
  have h3_eq_4 : (3 : Fin 5) = 4 :=
    fig2Weights_majorityGraph_isSink_four.eq_of_reflTransGen h43
  exact absurd h3_eq_4 (by decide)

/-- By `XCC` (`xcc_lop`), every optimal strict ranking of `fig2Weights` ranks each of `1, 2, 3`
(`b, c, d`) above `4` (`e`). -/
theorem fig2Weights_optimal_bcd_lt_e {π : StrictRanking (Fin 5)}
    (hπ : IsOptimalLOP fig2Weights π) :
    π 1 < π 4 ∧ π 2 < π 4 ∧ π 3 < π 4 := by
  have hC := fig2Weights_majorityGraph_toSCC_three_lt_four
  have h1 : (1 : Fin 5) ∈ ((majorityGraph fig2Weights).toSCC 3).carrier :=
    fig2Weights_majorityGraph_toSCC_one_eq_three
  have h2 : (2 : Fin 5) ∈ ((majorityGraph fig2Weights).toSCC 3).carrier :=
    fig2Weights_majorityGraph_toSCC_two_eq_three
  exact ⟨xcc_lop fig2Weights hC h1 rfl hπ,
    xcc_lop fig2Weights hC h2 rfl hπ,
    xcc_lop fig2Weights hC rfl rfl hπ⟩

/-- In the strict majority graph $G_W^+$ of `fig2Weights`, the tied arcs `(1, 3), (3, 1), (2, 3),
(3, 2)` are absent. -/
theorem fig2Weights_strictMajorityGraph_no_tied_arcs :
    ¬ (strictMajorityGraph fig2Weights).Adj 1 3 ∧
      ¬ (strictMajorityGraph fig2Weights).Adj 3 1 ∧
      ¬ (strictMajorityGraph fig2Weights).Adj 2 3 ∧
      ¬ (strictMajorityGraph fig2Weights).Adj 3 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [strictMajorityGraph_adj]; rintro ⟨_, hlt⟩;
      norm_num [fig2Weights, fig2WStrict] at hlt)

/-- In the strict majority graph $G_W^+$ of `fig2Weights`, the strict arc `(1, 2)` ($(b, c) \in
A_W^+$) is present. -/
theorem fig2Weights_strictMajorityGraph_adj_one_two :
    (strictMajorityGraph fig2Weights).Adj 1 2 := by
  rw [strictMajorityGraph_adj]
  refine ⟨by decide, ?_⟩
  norm_num [fig2Weights, fig2WStrict]

/-- Every arc $(u, v) \in A_W^+$ of `strictMajorityGraph fig2Weights` satisfies $u < v$ in `Fin 5`.
-/
theorem fig2Weights_strictMajorityGraph_lt_of_adj {u v : Fin 5}
    (h : (strictMajorityGraph fig2Weights).Adj u v) : u < v := by
  rw [strictMajorityGraph_adj] at h
  rcases h with ⟨huv, hlt⟩
  fin_cases u <;> fin_cases v <;>
    first | contradiction | decide | (norm_num [fig2Weights, fig2WStrict] at hlt)

/-- Candidates `1` (`b`) and `2` (`c`) belong to distinct strongly connected components of
$G_W^+$. -/
theorem fig2Weights_strictMajorityGraph_toSCC_one_ne_two :
    (strictMajorityGraph fig2Weights).toSCC 1 ≠ (strictMajorityGraph fig2Weights).toSCC 2 := by
  intro heq
  have h21 : ReflTransGen (strictMajorityGraph fig2Weights).Adj 2 1 :=
    (Digraph.toSCC_eq_iff.mp heq).2
  have hle : ∀ {x y : Fin 5},
      ReflTransGen (strictMajorityGraph fig2Weights).Adj x y → x ≤ y := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ hadj ih => exact ih.trans (fig2Weights_strictMajorityGraph_lt_of_adj hadj).le
  have h2_le_1 : (2 : Fin 5) ≤ 1 := hle h21
  exact absurd h2_le_1 (by decide)

/-- By `SCC` (`scc_lop`), every optimal strict ranking of `fig2Weights` ranks candidate `1` (`b`)
above candidate `2` (`c`) ($\pi(1) < \pi(2)$). -/
theorem fig2Weights_optimal_one_lt_two {π : StrictRanking (Fin 5)}
    (hπ : IsOptimalLOP fig2Weights π) : π 1 < π 2 :=
  scc_lop fig2Weights
    fig2Weights_strictMajorityGraph_toSCC_one_ne_two
    fig2Weights_strictMajorityGraph_adj_one_two hπ

end Papers.arxiv_2609_19593
