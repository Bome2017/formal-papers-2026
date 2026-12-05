module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Limited

/-!
# Preliminaries on $k$-Limited Domination

Formalization under standard Lean axioms of Section 2 of Aleksandra Tepeh,
*On $k$-limited domination: complexity and Cartesian products*
(`k-limited-CP-1102026.tex`, `arXiv:2606.22428v2`):
monotonicity and extreme-parameter values of the $k$-limited domination number
$\gamma_k^{\mathrm{L}}(G)$, general lower and upper bounds on connected graphs of order at least
$3$, exact closed-form evaluations for path graphs $P_n$ ($k = 1$) and complete graphs $K_n$
($1 \le k < n$), and sharpness witnesses attaining both bounds.

## Main declarations

- **Monotonicity and extreme parameters**:
  - `Papers.arxiv_2606_22428.isKLimitedDominatingSet_of_maxDegree_le`,
    `Papers.arxiv_2606_22428.isKLimitedDominatingSet_maxDegree`: every dominating set of a
    finite graph `G` is `k`-limited whenever `G.maxDegree ≤ k` (and in particular at
    `k = G.maxDegree`).
  - `Papers.arxiv_2606_22428.isKLimitedDominatingSet_succ`,
    `Papers.arxiv_2606_22428.kLimitedDominationNumber_succ_le`: `(k + 1)`-limited relaxation
    of a `k`-limited dominating set and stepwise monotonicity
    $\gamma_{k+1}^{\mathrm{L}}(G) \le \gamma_k^{\mathrm{L}}(G)$.
  - `Papers.arxiv_2606_22428.kLimitedDominationNumber_maxDegree`:
    $\gamma_{\Delta(G)}^{\mathrm{L}}(G) = \gamma(G)$.
  - `Papers.arxiv_2606_22428.observation_monotone`: full monotonicity and stabilization chain
    from `k = 0` through `G.maxDegree` and all `k ≥ G.maxDegree`.
- **General bounds and sharpness witnesses**:
  - `Papers.arxiv_2606_22428.theorem_bounds`: for every connected finite graph `G` of order
    `n ≥ 3` and every `1 ≤ k < G.maxDegree`,
    $\max\{\gamma(G), \lceil n / (k + 1) \rceil\} \le \gamma_k^{\mathrm{L}}(G) \le n - k$.
  - `Papers.arxiv_2606_22428.theorem_bounds_lower_sharp_pathGraph_four`: non-complete
    connected witness `P_4` attaining the lower bound of
    `Papers.arxiv_2606_22428.theorem_bounds`.
  - `Papers.arxiv_2606_22428.theorem_bounds_upper_sharp_complete_four`: connected witness
    `K_4` attaining the upper bound of `Papers.arxiv_2606_22428.theorem_bounds` across
    `1 ≤ k < 3`.
- **Path and complete graph families**:
  - `Papers.arxiv_2606_22428.proposition_families_path`:
    $\gamma_1^{\mathrm{L}}(P_n) = \lceil n / 2 \rceil$ for every `3 ≤ n`.
  - `Papers.arxiv_2606_22428.proposition_families_complete_fintype`,
    `Papers.arxiv_2606_22428.proposition_families_complete`:
    $\gamma_k^{\mathrm{L}}(K_n) = n - k$ for every `3 ≤ n` and `1 ≤ k < n` (both on general
    `[Fintype V]` and on `Fin n`).

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`):
- Section 2 (`\label{prelim}`, lines 211–226):
  `Papers.arxiv_2606_22428.isKLimitedDominatingSet_of_maxDegree_le`,
  `Papers.arxiv_2606_22428.isKLimitedDominatingSet_maxDegree`,
  `Papers.arxiv_2606_22428.isKLimitedDominatingSet_succ`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_succ_le`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_maxDegree`,
  `Papers.arxiv_2606_22428.observation_monotone`.
- Section 2, `\label{bounds}` (lines 231–240):
  `Papers.arxiv_2606_22428.theorem_bounds`,
  `Papers.arxiv_2606_22428.theorem_bounds_lower_sharp_pathGraph_four`,
  `Papers.arxiv_2606_22428.theorem_bounds_upper_sharp_complete_four`.
- Section 2, `\label{families}` part (i) (line 248):
  `Papers.arxiv_2606_22428.proposition_families_path`.
- Section 2, `\label{families}` part (ii) / `\label{polni}` (line 249):
  `Papers.arxiv_2606_22428.proposition_families_complete_fintype`,
  `Papers.arxiv_2606_22428.proposition_families_complete`.
-/

public section

namespace Papers.arxiv_2606_22428

open SimpleGraph

/-! ### 1. Monotonicity and Extreme Values of $\gamma_k^{\mathrm{L}}(G)$ -/

section Monotonicity

/-- Whenever `G.maxDegree ≤ k`, every dominating set of a finite graph `G` satisfies the
`k`-limited constraint and is therefore a `k`-limited dominating set. -/
theorem isKLimitedDominatingSet_of_maxDegree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V} (hD : G.IsDominatingSet D) {k : ℕ}
    (hk : G.maxDegree ≤ k) :
    G.IsKLimitedDominatingSet k D := by
  classical
  rw [isKLimitedDominatingSet_iff]
  refine ⟨hD, fun u _ ↦ ?_⟩
  have hsub : G.neighborSet u \ D ⊆ (G.neighborFinset u : Set V) := fun w hw ↦ by
    simpa using hw.1
  calc
    (G.neighborSet u \ D).encard ≤ (G.neighborFinset u : Set V).encard :=
      Set.encard_le_encard hsub
    _ = (G.degree u : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, G.card_neighborFinset_eq_degree]
    _ ≤ (k : ℕ∞) := Nat.cast_le.mpr ((G.degree_le_maxDegree u).trans hk)

/-- At `k = G.maxDegree`, every dominating set of a finite graph `G` is automatically a
`G.maxDegree`-limited dominating set. -/
theorem isKLimitedDominatingSet_maxDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Set V} (hD : G.IsDominatingSet D) :
    G.IsKLimitedDominatingSet G.maxDegree D :=
  isKLimitedDominatingSet_of_maxDegree_le hD le_rfl

/-- Every `k`-limited dominating set of `G` is also a `(k + 1)`-limited dominating set of `G`. -/
theorem isKLimitedDominatingSet_succ {V : Type*} {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : G.IsKLimitedDominatingSet k D) :
    G.IsKLimitedDominatingSet (k + 1) D :=
  hD.mono (Nat.le_succ k)

/-- Stepwise monotonicity of the `k`-limited domination number:
`G.kLimitedDominationNumber (k + 1) ≤ G.kLimitedDominationNumber k`. -/
theorem kLimitedDominationNumber_succ_le {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kLimitedDominationNumber (k + 1) ≤ G.kLimitedDominationNumber k :=
  G.kLimitedDominationNumber_antitone (Nat.le_succ k)

/-- At the maximum degree `G.maxDegree`, the `k`-limited domination number coincides with the
classical domination number `G.dominationNumber`. -/
theorem kLimitedDominationNumber_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.kLimitedDominationNumber G.maxDegree = G.dominationNumber :=
  G.kLimitedDominationNumber_eq_dominationNumber_of_maxDegree_le le_rfl

/-- Monotonicity and stabilization of the `k`-limited domination number on a finite graph `G`:
$\gamma_0^{\mathrm{L}}(G) = |V|$, $\gamma_k^{\mathrm{L}}(G)$ is antitone in $k$,
$\gamma_{\Delta(G)}^{\mathrm{L}}(G) = \gamma(G)$, and $\gamma_k^{\mathrm{L}}(G) = \gamma(G)$ for
every $k \ge \Delta(G)$. -/
theorem observation_monotone {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.kLimitedDominationNumber 0 = Fintype.card V ∧
      Antitone G.kLimitedDominationNumber ∧
      G.kLimitedDominationNumber G.maxDegree = G.dominationNumber ∧
      ∀ k ≥ G.maxDegree, G.kLimitedDominationNumber k = G.dominationNumber :=
  ⟨G.kLimitedDominationNumber_zero,
    G.kLimitedDominationNumber_antitone,
    kLimitedDominationNumber_maxDegree G,
    fun _ hk ↦ G.kLimitedDominationNumber_eq_dominationNumber_of_maxDegree_le hk⟩

end Monotonicity

/-! ### 2. General Lower and Upper Bounds -/

section GeneralBounds

private lemma ceil_div_add_one_eq_nat_div {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ⌈(n : ℝ) / (k + 1)⌉₊ = (n + k) / (k + 1) := by
  have h1n : 1 ≤ n := le_trans (by decide : 1 ≤ 3) hn
  have hk_pos : 0 < k + 1 :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.add_le_add_right hk 1)
  have hdiv_pos : 0 < (n + k) / (k + 1) :=
    Nat.div_pos (by simpa [Nat.add_comm] using Nat.add_le_add_right h1n k) hk_pos
  have hk_real_pos : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast hk_pos
  refine (Nat.ceil_eq_iff hdiv_pos.ne').mpr ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hk_real_pos, Nat.cast_sub hdiv_pos, Nat.cast_one]
    have hmul_le : ((n + k) / (k + 1)) * (k + 1) ≤ n + k := Nat.div_mul_le_self (n + k) (k + 1)
    have hmul_real : (((n + k) / (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) + (k : ℝ) := by
      exact_mod_cast hmul_le
    linarith
  · rw [div_le_iff₀ hk_real_pos]
    have hmod : (n + k) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt (n + k) hk_pos)
    have hdiv_mod := Nat.div_add_mod (n + k) (k + 1)
    have hn_le : n ≤ ((n + k) / (k + 1)) * (k + 1) := by
      have hcomm : (k + 1) * ((n + k) / (k + 1)) = ((n + k) / (k + 1)) * (k + 1) :=
        Nat.mul_comm _ _
      omega
    exact_mod_cast hn_le

/-- General lower and upper bounds for the `k`-limited domination number of a connected finite
graph `G` of order `n ≥ 3` when `1 ≤ k < G.maxDegree`:
$$\max\left\{\gamma(G), \left\lceil \frac{n}{k + 1} \right\rceil\right\}
  \le \gamma_k^{\mathrm{L}}(G) \le n - k.$$ -/
theorem theorem_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hk₁ : 1 ≤ k) (hk₂ : k < G.maxDegree) :
    max G.dominationNumber ⌈(Fintype.card V : ℝ) / (k + 1)⌉₊ ≤ G.kLimitedDominationNumber k ∧
      G.kLimitedDominationNumber k ≤ Fintype.card V - k := by
  have : Nonempty V := hconn.nonempty
  refine ⟨max_le (G.dominationNumber_le_kLimitedDominationNumber k) ?_,
    G.kLimitedDominationNumber_le_card_sub_of_le_maxDegree hk₂.le⟩
  rw [ceil_div_add_one_eq_nat_div hn hk₁]
  have hmul := G.card_le_mul_kLimitedDominationNumber k
  have hadd : Fintype.card V + k ≤ (k + 1) * G.kLimitedDominationNumber k + k :=
    Nat.add_le_add_right hmul k
  calc
    (Fintype.card V + k) / (k + 1)
        ≤ ((k + 1) * G.kLimitedDominationNumber k + k) / (k + 1) :=
      Nat.div_le_div_right hadd
    _ = G.kLimitedDominationNumber k + k / (k + 1) :=
      Nat.mul_add_div (Nat.succ_pos k) _ _
    _ = G.kLimitedDominationNumber k := by
      rw [Nat.div_eq_of_lt (Nat.lt_succ_self k), Nat.add_zero]

end GeneralBounds

/-! ### 3. Exact Values for Path Graphs and Complete Graphs -/

section Families

private lemma connected_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).Connected := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have hreach_zero : ∀ (m : ℕ) (hm : m < n),
      (pathGraph n).Reachable ⟨0, hpos⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Reachable.rfl
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      exact (ih hm').trans (Adj.reachable (pathGraph_adj.mpr (Or.inl rfl)))
  exact ⟨fun u v ↦ (hreach_zero u.1 u.2).symm.trans (hreach_zero v.1 v.2)⟩

private lemma one_lt_maxDegree_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    1 < (pathGraph n).maxDegree := by
  let u : Fin n := ⟨1, by omega⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by injection h with h02; omega
  have hsub : ({a, b} : Finset (Fin n)) ⊆ (pathGraph n).neighborFinset u := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset, pathGraph_adj]
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcard : 2 ≤ (pathGraph n).degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
  exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (hcard.trans ((pathGraph n).degree_le_maxDegree u))

/-- For every `n ≥ 3`, the `1`-limited domination number of the `n`-vertex path graph
`pathGraph n` equals `⌈(n : ℝ) / 2⌉₊`. -/
theorem proposition_families_path {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n).kLimitedDominationNumber 1 = ⌈(n : ℝ) / 2⌉₊ := by
  refine le_antisymm (kLimitedDominationNumber_pathGraph_one n).le ?_
  have hcard : 3 ≤ Fintype.card (Fin n) := hn.trans_eq (Fintype.card_fin n).symm
  have hlb := (theorem_bounds (pathGraph n) (connected_pathGraph_of_three_le hn)
    hcard le_rfl (one_lt_maxDegree_pathGraph hn)).1
  have hceil := (max_le_iff.mp hlb).2
  rw [Fintype.card_fin] at hceil
  norm_num at hceil
  exact Nat.ceil_le.mpr hceil

private lemma connected_top_of_three_le_card {V : Type*} [Fintype V]
    (hn : 3 ≤ Fintype.card V) : (⊤ : SimpleGraph V).Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn)
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    exact Reachable.rfl
  · exact Adj.reachable (by simp [huv])

private lemma dominationNumber_top_of_three_le_card {V : Type*} [Fintype V]
    (hn : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).dominationNumber = 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty
  have hdom : (⊤ : SimpleGraph V).IsDominatingSet (({v₀} : Finset V) : Set V) := by
    rw [isDominatingSet_iff]
    intro w hw
    have hwv : w ≠ v₀ := by simpa using hw
    exact ⟨v₀, by simp, by simp [hwv]⟩
  exact ((⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet hdom).trans_eq
    (Finset.card_singleton v₀)

/-- General finite-type complete-graph formula: for any `Fintype V` with `3 ≤ |V|` and any `k`
satisfying `1 ≤ k < |V|`, the `k`-limited domination number of `⊤ : SimpleGraph V` equals
`|V| - k`. -/
theorem proposition_families_complete_fintype {V : Type*} [Fintype V] {k : ℕ}
    (hn : 3 ≤ Fintype.card V) (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card V) :
    (⊤ : SimpleGraph V).kLimitedDominationNumber k = Fintype.card V - k := by
  classical
  refine le_antisymm ?_ (kLimitedDominationNumber_top hk₂).ge
  rcases lt_or_ge k (⊤ : SimpleGraph V).maxDegree with hk_lt | hk_ge
  · exact (theorem_bounds (⊤ : SimpleGraph V) (connected_top_of_three_le_card hn)
      hn hk₁ hk_lt).2
  · rw [(observation_monotone (⊤ : SimpleGraph V)).2.2.2 k hk_ge,
      dominationNumber_top_of_three_le_card hn]
    rw [maxDegree_top] at hk_ge
    omega

/-- For every `n ≥ 3` and `1 ≤ k < n`, the `k`-limited domination number of the complete graph
`⊤ : SimpleGraph (Fin n)` equals `n - k`. -/
theorem proposition_families_complete {n k : ℕ} (hn : 3 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    (⊤ : SimpleGraph (Fin n)).kLimitedDominationNumber k = n - k := by
  have hn' : 3 ≤ Fintype.card (Fin n) := hn.trans_eq (Fintype.card_fin n).symm
  have hk₂' : k < Fintype.card (Fin n) := hk₂.trans_eq (Fintype.card_fin n).symm
  simpa [Fintype.card_fin] using proposition_families_complete_fintype hn' hk₁ hk₂'

end Families

/-! ### 4. Intended-Domain Sharpness Witnesses -/

section SharpnessWitnesses

/-- Non-complete connected witness `pathGraph 4` (`P_4`) satisfying all hypotheses of
`theorem_bounds` at `k = 1` and attaining the lower bound `max γ(P_4) ⌈4 / 2⌉₊ = 2`. -/
theorem theorem_bounds_lower_sharp_pathGraph_four :
    (pathGraph 4).Connected ∧
      1 < (pathGraph 4).maxDegree ∧
      (pathGraph 4).kLimitedDominationNumber 1 =
        max (pathGraph 4).dominationNumber ⌈(4 : ℝ) / 2⌉₊ := by
  have hn : 3 ≤ 4 := by decide
  refine ⟨connected_pathGraph_of_three_le hn, one_lt_maxDegree_pathGraph hn, ?_⟩
  refine le_antisymm ?_ ?_
  · rw [proposition_families_path hn]
    exact le_max_right _ _
  · have hlb := (theorem_bounds (pathGraph 4) (connected_pathGraph_of_three_le hn)
      (by decide) le_rfl (one_lt_maxDegree_pathGraph hn)).1
    have htwo : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [Fintype.card_fin, Nat.cast_ofNat, htwo] at hlb
    exact hlb

/-- Connected witness `⊤ : SimpleGraph (Fin 4)` (`K_4`) satisfying all hypotheses of
`theorem_bounds` for every `1 ≤ k < 3` and attaining the upper bound `4 - k`. -/
theorem theorem_bounds_upper_sharp_complete_four {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < 3) :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      k < (⊤ : SimpleGraph (Fin 4)).maxDegree ∧
      (⊤ : SimpleGraph (Fin 4)).kLimitedDominationNumber k = 4 - k := by
  have hn : 3 ≤ Fintype.card (Fin 4) := by decide
  have hmax : (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 := by
    rw [maxDegree_top, Fintype.card_fin]
  refine ⟨connected_top_of_three_le_card hn, hmax ▸ hk₂, ?_⟩
  exact proposition_families_complete (by decide : 3 ≤ 4) hk₁ (Nat.lt_trans hk₂ (by decide))

end SharpnessWitnesses

end Papers.arxiv_2606_22428
