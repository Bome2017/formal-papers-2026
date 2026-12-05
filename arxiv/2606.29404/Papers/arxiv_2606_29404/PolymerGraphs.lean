module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.HypergraphPartition

/-!
# Polymer Overlap Graphs, Boltzmann Factors, and Connected-Graph Alternating Sign

Combinatorial identities for the subset polymer gas and its overlap graphs from
`arXiv:2606.29404v1` under standard Lean axioms:
1. Pairwise hard-core formulas and simplicity of `polymerPotential` and its Mayer function.
2. Pairwise non-overlap, configuration-simplicity, and standard-graph expansions for
   `polymerBoltzmann` using the common-site overlap predicate `HasCommonSite`.
3. Connected-graph expansion `clusterUrsellTuple_polymerPotential_eq_sum_connectedGraphs` and
   integer lift `polymerClusterUrsellInt` of the polymer cluster Ursell function.
4. Universal deletion-contraction proof of `alternating_connectedGraphs_subgraphs_nonneg` for
   connected spanning subgraphs of a finite simple graph, specialized to
   `polymerClusterUrsellInt` and `clusterUrsellTuple`.

## Main declarations

* `polymerPotential_of_configCard_ne_two`, `mayerFun_polymerPotential_of_configCard_ne_two`,
  `polymerPotential_diracConfig_add_diracConfig`,
  `mayerFun_polymerPotential_diracConfig_add_diracConfig`, `isSimplePotential_polymerPotential`.
* `HasCommonSite`, `polymerBoltzmann_eq_ite`, `polymerBoltzmann_finsetConfig`,
  `polymerBoltzmann_tupleConfig_eq_ite_pairwiseDisjoint`,
  `polymerBoltzmann_tupleConfig_eq_ite_isSimpleConfig`,
  `polymerBoltzmann_tupleConfig_eq_sum_standardGraphs`.
* `polymerClusterUrsellInt`, `clusterUrsellTuple_polymerPotential_eq_sum_connectedGraphs`,
  `coe_polymerClusterUrsellInt`.
* `alternating_connectedGraphs_subgraphs_nonneg`, `alternating_polymerClusterUrsellInt_nonneg`,
  `alternating_clusterUrsellTuple_polymerPotential_eq_norm`,
  `clusterUrsellTuple_polymerPotential_eq_alternating_norm`,
  `clusterUrsellTuple_polymerPotential_im`.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 2.6--2.7 (`\label{thm:dobrushin-sokal-polymer}`) and
  Subsection 5.2 (`\label{prop:gruber-kunz}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_29404

private lemma ite_classical_congr {α : Type*} {P Q : Prop} (h : P ↔ Q) (a b : α) :
    @ite _ P (Classical.propDecidable _) a b = @ite _ Q (Classical.propDecidable _) a b := by
  split_ifs with h1 h2 h2 <;> first | rfl | exact (h2 (h.mp h1)).elim | exact (h1 (h.mpr h2)).elim

private lemma filter_classical_eq {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    @Finset.filter α p (Classical.decPred p) s = s.filter p := by ext x; simp

/-! ### 1. Simplicity and Pairwise Hard-Core Formulas for `polymerPotential` -/

/-- Outside particle count $2$, the pairwise polymer potential $V_{\mathbb P}(\mathbf n)$
vanishes. -/
theorem polymerPotential_of_configCard_ne_two {X : Type*} {n : Polymer X →₀ ℕ}
    (hn : configCard n ≠ 2) : polymerPotential n = 0 := by
  rw [polymerPotential_apply]; simp [hn]

/-- Outside particle count $2$, the polymer Mayer function $f_{\mathbb P}(\mathbf n)$ vanishes. -/
theorem mayerFun_polymerPotential_of_configCard_ne_two {X : Type*} {n : Polymer X →₀ ℕ}
    (hn : configCard n ≠ 2) : mayerFun polymerPotential n = 0 := by
  rw [mayerFun_apply, polymerPotential_of_configCard_ne_two hn, expNeg_zero, sub_self]

/-- The polymer potential vanishes at the empty polymer configuration. -/
@[simp]
theorem polymerPotential_zero {X : Type*} : polymerPotential (0 : Polymer X →₀ ℕ) = 0 :=
  polymerPotential_of_configCard_ne_two (by simp)

/-- The polymer Mayer function vanishes at the empty polymer configuration. -/
@[simp]
theorem mayerFun_polymerPotential_zero {X : Type*} :
    mayerFun polymerPotential (0 : Polymer X →₀ ℕ) = 0 :=
  mayerFun_polymerPotential_of_configCard_ne_two (by simp)

/-- Single-polymer configurations carry zero polymer self-energy. -/
@[simp]
theorem polymerPotential_diracConfig {X : Type*} (P : Polymer X) :
    polymerPotential (diracConfig P) = 0 :=
  polymerPotential_of_configCard_ne_two (by simp)

/-- Single-polymer configurations have vanishing polymer Mayer function. -/
@[simp]
theorem mayerFun_polymerPotential_diracConfig {X : Type*} (P : Polymer X) :
    mayerFun polymerPotential (diracConfig P) = 0 :=
  mayerFun_polymerPotential_of_configCard_ne_two (by simp)

private lemma two_pair_violation_iff_overlap {X : Type*} (P Q : Polymer X) :
    (¬ IsSimpleConfig (diracConfig P + diracConfig Q) ∨
      ¬ (((diracConfig P + diracConfig Q).support : Set (Polymer X)).PairwiseDisjoint
          Subtype.val)) ↔ ∃ x : X, x ∈ P.1 ∧ x ∈ Q.1 := by
  by_cases hPQ : P = Q
  · subst hPQ
    have hns : ¬ IsSimpleConfig (diracConfig P + diracConfig P) := fun hall ↦ by
      have hle := isSimpleConfig_iff.mp hall P
      rw [Finsupp.add_apply, diracConfig_apply_self] at hle; lia
    rcases P.2 with ⟨x, hx⟩; exact ⟨fun _ ↦ ⟨x, hx, hx⟩, fun _ ↦ Or.inl hns⟩
  · have hs : IsSimpleConfig (diracConfig P + diracConfig Q) := isSimpleConfig_iff.mpr fun R ↦ by
      rw [Finsupp.add_apply]
      by_cases hPR : P = R
      · subst hPR; simp [diracConfig_apply_of_ne (Ne.symm hPQ)]
      · by_cases hQR : Q = R
        · subst hQR; simp [diracConfig_apply_of_ne hPR]
        · simp [diracConfig_apply_of_ne hPR, diracConfig_apply_of_ne hQR]
    have hmem_iff : ∀ R : Polymer X,
        R ∈ (diracConfig P + diracConfig Q).support ↔ R = P ∨ R = Q := fun R ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      by_cases hRP : R = P
      · subst hRP; simp
      · by_cases hRQ : R = Q
        · subst hRQ; simp
        · simp [diracConfig_apply_of_ne (Ne.symm hRP), diracConfig_apply_of_ne (Ne.symm hRQ),
            hRP, hRQ]
    refine ⟨?_, fun hoverlap ↦ Or.inr fun hpd ↦ Finset.not_disjoint_iff.mpr hoverlap
      (hpd ((hmem_iff P).mpr (Or.inl rfl)) ((hmem_iff Q).mpr (Or.inr rfl)) hPQ)⟩
    rintro (hns | hndisj)
    · exact (hns hs).elim
    · rw [← Finset.not_disjoint_iff]; intro hdisj; apply hndisj
      intro R hR S hS hRS; simp only [Finset.mem_coe, hmem_iff] at hR hS
      rcases hR with rfl | rfl <;> rcases hS with rfl | rfl <;>
        first | exact (hRS rfl).elim | exact hdisj | exact hdisj.symm

/-- Pairwise hard-core formula $V_{\mathbb P}(\delta_P + \delta_Q) = +\infty
\mathbf 1_{\{P \cap Q \ne \varnothing\}}$ for any two polymers $P, Q \in \mathbb P$. -/
theorem polymerPotential_diracConfig_add_diracConfig {X : Type*} (P Q : Polymer X) :
    polymerPotential (diracConfig P + diracConfig Q) =
      @ite _ (∃ x, x ∈ P.1 ∧ x ∈ Q.1) (Classical.propDecidable _) ⊤ 0 := by
  have hcard : configCard (diracConfig P + diracConfig Q) = 2 := by
    rw [configCard_add, configCard_diracConfig, configCard_diracConfig]
  rw [polymerPotential_apply]
  exact ite_classical_congr ((and_iff_right hcard).trans (two_pair_violation_iff_overlap P Q)) ⊤ 0

/-- Pairwise Mayer function formula $f_{\mathbb P}(\delta_P + \delta_Q) =
-\mathbf 1_{\{P \cap Q \ne \varnothing\}}$ for any two polymers $P, Q \in \mathbb P$. -/
theorem mayerFun_polymerPotential_diracConfig_add_diracConfig {X : Type*} (P Q : Polymer X) :
    mayerFun polymerPotential (diracConfig P + diracConfig Q) =
      @ite _ (∃ x, x ∈ P.1 ∧ x ∈ Q.1) (Classical.propDecidable _) (-1 : ℂ) 0 := by
  rw [mayerFun_apply, polymerPotential_diracConfig_add_diracConfig]; split_ifs <;> simp

/-- Since every polymer is non-empty, `polymerPotential` is a simple potential
($\kappa_{\mathbb P}(2 \delta_P) = 0$ for all $P \in \mathbb P$). -/
theorem isSimplePotential_polymerPotential (X : Type*) :
    IsSimplePotential (polymerPotential (X := X)) := by
  rw [isSimplePotential_iff]; intro P
  have htuple : (2 : ℕ) • diracConfig P = tupleConfig (fun _ : Fin 2 ↦ P) := by
    rw [tupleConfig_def, Fin.sum_univ_two, two_smul]
  rw [htuple, boltzmannFactor_tupleConfig_eq_prod]
  refine Finset.prod_eq_zero (i := Finset.univ) (by simp) ?_
  rw [tupleSubConfig_univ, ← htuple, two_smul,
    mayerFun_polymerPotential_diracConfig_add_diracConfig]
  rcases P.2 with ⟨x, hx⟩; split_ifs with h
  · norm_num
  · exact (h ⟨x, hx, hx⟩).elim

/-! ### 2. Common-Site Overlap and Formulas for `polymerBoltzmann` -/

/-- Edge-overlap predicate $\bigcap_{j \in e} P_j \ne \varnothing$ asserting that the polymers
indexed by $e \subseteq J$ share at least one lattice site. -/
def HasCommonSite {X J : Type*} (Ps : J → Polymer X) (e : Finset J) : Prop :=
  ∃ x : X, ∀ j ∈ e, x ∈ (Ps j).1

/-- Definitional unfolding of `HasCommonSite`. -/
theorem hasCommonSite_def {X J : Type*} (Ps : J → Polymer X) (e : Finset J) :
    HasCommonSite Ps e = ∃ x : X, ∀ j ∈ e, x ∈ (Ps j).1 := by unfold HasCommonSite; rfl

/-- Characterization of `HasCommonSite Ps e` via existence of a shared site. -/
theorem hasCommonSite_iff {X J : Type*} {Ps : J → Polymer X} {e : Finset J} :
    HasCommonSite Ps e ↔ ∃ x : X, ∀ j ∈ e, x ∈ (Ps j).1 := by unfold HasCommonSite; exact Iff.rfl

/-- Every singleton index set shares a common site because polymers are non-empty. -/
@[simp]
theorem hasCommonSite_singleton {X J : Type*} (Ps : J → Polymer X) (j : J) :
    HasCommonSite Ps {j} := by
  rcases (Ps j).2 with ⟨x, hx⟩; exact ⟨x, fun k hk ↦ (Finset.mem_singleton.mp hk) ▸ hx⟩

/-- On a two-element index set $\{j, k\}$, `HasCommonSite` reduces to non-empty intersection
$P_j \cap P_k \ne \varnothing$. -/
@[simp]
theorem hasCommonSite_pair {X J : Type*} [DecidableEq J] (Ps : J → Polymer X) (j k : J) :
    HasCommonSite Ps {j, k} ↔ ∃ x : X, x ∈ (Ps j).1 ∧ x ∈ (Ps k).1 := by simp [hasCommonSite_iff]

/-- Invariance of `HasCommonSite` under an embedding of index sets. -/
@[simp]
theorem hasCommonSite_map {X J K : Type*} (Ps : K → Polymer X) (emb : J ↪ K) (e : Finset J) :
    HasCommonSite Ps (e.map emb) ↔ HasCommonSite (fun j ↦ Ps (emb j)) e := by
  simp [hasCommonSite_iff]

private lemma configCard_tupleSubConfig {J Y : Type*} (ys : J → Y) (e : Finset J) :
    configCard (tupleSubConfig ys e) = e.card := by
  classical
  induction e using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [tupleSubConfig_def, Finset.sum_insert hj, ← tupleSubConfig_def, configCard_add,
      configCard_diracConfig, ih, Finset.card_insert_of_notMem hj, Nat.add_comm]

private lemma mayerFun_polymerPotential_tupleSubConfig_of_card_ne_two {X J : Type*}
    (Ps : J → Polymer X) {e : Finset J} (he : e.card ≠ 2) :
    mayerFun polymerPotential (tupleSubConfig Ps e) = 0 :=
  mayerFun_polymerPotential_of_configCard_ne_two (by rwa [configCard_tupleSubConfig])

private lemma mayerFun_polymerPotential_tupleSubConfig_of_card_eq_two {X J : Type*}
    (Ps : J → Polymer X) {e : Finset J} (he : e.card = 2) :
    mayerFun polymerPotential (tupleSubConfig Ps e) =
      @ite _ (HasCommonSite Ps e) (Classical.propDecidable _) (-1 : ℂ) 0 := by
  classical
  rcases Finset.card_eq_two.mp he with ⟨j, k, hjk, rfl⟩
  rw [tupleSubConfig_def, Finset.sum_pair hjk,
    mayerFun_polymerPotential_diracConfig_add_diracConfig]
  exact ite_classical_congr (hasCommonSite_pair Ps j k).symm (-1 : ℂ) 0

/-- Standard-graph expansion $\kappa_{\mathbb P}(\mathbf P) = \sum_{\mathfrak g \in \mathfrak G_J}
\prod_{e \in \mathfrak g} (-\mathbf 1_{\{\bigcap_{j \in e} P_j \ne \varnothing\}})$ for any finite
polymer tuple $\mathbf P \in \mathbb P^J$. -/
theorem polymerBoltzmann_tupleConfig_eq_sum_standardGraphs {X J : Type*} [Fintype J]
    (Ps : J → Polymer X) :
    polymerBoltzmann (tupleConfig Ps) =
      ∑ g ∈ standardGraphs J,
        ∏ e ∈ g, @ite _ (HasCommonSite Ps e) (Classical.propDecidable _) (-1 : ℂ) 0 := by
  classical
  rw [polymerBoltzmann_def, boltzmannFactor_tupleConfig_eq_sum_hypergraphs]
  have hsub : standardGraphs J ⊆ hypergraphs J := fun g hg ↦ mem_hypergraphs.mpr fun e he ↦
    Finset.card_pos.mp (by have := mem_standardGraphs.mp hg e he; lia)
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun g hg ↦ Finset.prod_congr rfl fun e he ↦
      mayerFun_polymerPotential_tupleSubConfig_of_card_eq_two Ps (mem_standardGraphs.mp hg e he)
  · intro h _ hnot; rw [mem_standardGraphs] at hnot; push Not at hnot
    rcases hnot with ⟨e, he, hcard⟩
    exact Finset.prod_eq_zero he (mayerFun_polymerPotential_tupleSubConfig_of_card_ne_two Ps hcard)

/-- Pairwise non-overlap indicator formula $\kappa_{\mathbb P}(\mathbf P) =
\mathbf 1_{\{\forall j \ne k,\, P_j \cap P_k = \varnothing\}}$ for a finite polymer tuple
$\mathbf P \in \mathbb P^J$. -/
theorem polymerBoltzmann_tupleConfig_eq_ite_pairwiseDisjoint {X J : Type*} [Fintype J]
    (Ps : J → Polymer X) :
    polymerBoltzmann (tupleConfig Ps) =
      @ite _ (Pairwise fun j k ↦ Disjoint (Ps j).1 (Ps k).1)
        (Classical.propDecidable _) (1 : ℂ) 0 := by
  classical
  rw [polymerBoltzmann_def, boltzmannFactor_tupleConfig_eq_prod]
  split_ifs with hpair
  · refine Finset.prod_eq_one fun S _ ↦ ?_
    by_cases hcard : S.card = 2
    · rw [mayerFun_polymerPotential_tupleSubConfig_of_card_eq_two Ps hcard]
      rcases Finset.card_eq_two.mp hcard with ⟨j, k, hjk, rfl⟩
      have hnc : ¬ HasCommonSite Ps {j, k} := by
        rw [hasCommonSite_pair, ← Finset.not_disjoint_iff, not_not]; exact hpair hjk
      split_ifs; simp
    · rw [mayerFun_polymerPotential_tupleSubConfig_of_card_ne_two Ps hcard, add_zero]
  · unfold Pairwise at hpair; push Not at hpair
    rcases hpair with ⟨j, k, hjk, hndisj⟩
    refine Finset.prod_eq_zero (i := {j, k}) (by simp) ?_
    rw [mayerFun_polymerPotential_tupleSubConfig_of_card_eq_two Ps (Finset.card_pair hjk)]
    have hc : HasCommonSite Ps {j, k} :=
      (hasCommonSite_pair Ps j k).mpr (Finset.not_disjoint_iff.mp hndisj)
    split_ifs; norm_num

private lemma finset_sum_finsupp_apply {ι Y : Type*} (s : Finset ι) (f : ι → (Y →₀ ℕ)) (y : Y) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

private lemma sum_finsetConfig_apply {X J : Type*} [Fintype J] (Ss : J → Finset X) (x : X) :
    (∑ j : J, finsetConfig (Ss j)) x =
      (@Finset.filter J (fun j ↦ x ∈ Ss j) (Classical.decPred _) Finset.univ).card := by
  classical
  rw [finset_sum_finsupp_apply]
  have hite : (∑ j : J, finsetConfig (Ss j) x) = ∑ j : J, if x ∈ Ss j then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [finsetConfig_apply]; congr
  rw [hite, Finset.sum_boole, Nat.cast_id]; congr 1; ext j; simp

/-- Configuration-simplicity formula $\kappa_{\mathbb P}(\mathbf P) =
\mathbf 1_{\mathbf F}\big(\sum_{j \in J} \mathbf 1_{P_j}\big)$ for a finite polymer tuple
$\mathbf P \in \mathbb P^J$. -/
theorem polymerBoltzmann_tupleConfig_eq_ite_isSimpleConfig {X J : Type*} [Fintype J]
    (Ps : J → Polymer X) :
    polymerBoltzmann (tupleConfig Ps) =
      @ite _ (IsSimpleConfig (∑ j : J, finsetConfig (Ps j).1))
        (Classical.propDecidable _) (1 : ℂ) 0 := by
  rw [polymerBoltzmann_tupleConfig_eq_ite_pairwiseDisjoint]
  have hiff : (Pairwise fun j k ↦ Disjoint (Ps j).1 (Ps k).1) ↔
      IsSimpleConfig (∑ j : J, finsetConfig (Ps j).1) := by
    rw [isSimpleConfig_iff]; refine ⟨fun hpair x ↦ ?_, fun hsimp j k hjk ↦ ?_⟩
    · rw [sum_finsetConfig_apply, Finset.card_le_one]; intro j hj k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      by_contra hjk; exact Finset.disjoint_left.mp (hpair hjk) hj hk
    · refine Finset.disjoint_left.mpr fun x hxj hxk ↦ ?_
      have hle := hsimp x; rw [sum_finsetConfig_apply, Finset.card_le_one] at hle
      exact hjk (hle j (by simp [hxj]) k (by simp [hxk]))
  exact ite_classical_congr hiff (1 : ℂ) 0

/-- Configuration-level characterization of $\kappa_{\mathbb P}(\mathbf n)$: for every polymer
configuration $\mathbf n \in \mathbf N(\mathbb P)$, $\kappa_{\mathbb P}(\mathbf n)$ equals $1$ if
$\mathbf n$ is simple and its support consists of pairwise disjoint polymers, and $0$ otherwise. -/
theorem polymerBoltzmann_eq_ite {X : Type*} (n : Polymer X →₀ ℕ) :
    polymerBoltzmann n =
      @ite _ (IsSimpleConfig n ∧ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val)
        (Classical.propDecidable _) (1 : ℂ) 0 := by
  classical
  let J := Σ P : n.support, Fin (n P.1)
  let Ps : J → Polymer X := fun j ↦ j.1.1
  have htuple : tupleConfig Ps = n := by
    ext R; rw [tupleConfig_def, finset_sum_finsupp_apply, Fintype.sum_sigma]
    simp only [Ps, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    by_cases hR : R ∈ n.support
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨R, hR⟩ : n.support))]
      have hzero : ∑ P ∈ Finset.univ.erase (⟨R, hR⟩ : n.support),
          n P.1 * diracConfig P.1 R = 0 := Finset.sum_eq_zero fun P hP ↦ by
        simp [diracConfig_apply_of_ne (fun heq ↦ Finset.ne_of_mem_erase hP (Subtype.ext heq))]
      rw [hzero, add_zero, diracConfig_apply_self, mul_one]
    · rw [Finsupp.notMem_support_iff.mp hR]
      exact Finset.sum_eq_zero fun P _ ↦ by
        simp [diracConfig_apply_of_ne (fun heq : P.1 = R ↦ hR (heq ▸ P.2))]
  have hiff : (Pairwise fun j k : J ↦ Disjoint (Ps j).1 (Ps k).1) ↔
      (IsSimpleConfig n ∧ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val) := by
    refine ⟨fun hpair ↦ ⟨isSimpleConfig_iff.mpr fun P ↦ ?_, fun P hP Q hQ hPQ ↦ ?_⟩, ?_⟩
    · by_contra hgt
      have hP : P ∈ n.support := Finsupp.mem_support_iff.mpr (by lia)
      let j₀ : J := ⟨⟨P, hP⟩, ⟨0, by lia⟩⟩; let j₁ : J := ⟨⟨P, hP⟩, ⟨1, by lia⟩⟩
      have hj01 : j₀ ≠ j₁ := fun h ↦ by have := (Sigma.mk.inj_iff.mp h).2; simp at this
      rcases P.2 with ⟨x, hx⟩; exact Finset.disjoint_left.mp (hpair hj01) hx hx
    · simp only [Finset.mem_coe] at hP hQ
      let jP : J := ⟨⟨P, hP⟩, ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hP)⟩⟩
      let jQ : J := ⟨⟨Q, hQ⟩, ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hQ)⟩⟩
      exact hpair (fun h : jP = jQ ↦ hPQ (congrArg (fun u : J ↦ u.1.1) h))
    · rintro ⟨hsimp, hpd⟩ ⟨⟨P, hP⟩, ⟨a, ha⟩⟩ ⟨⟨Q, hQ⟩, ⟨b, hb⟩⟩ hjk
      by_cases hPQ : P = Q
      · subst hPQ; have hle := isSimpleConfig_iff.mp hsimp P
        have hab : a = b := by lia
        exact (hjk (by subst hab; rfl)).elim
      · exact hpd hP hQ hPQ
  rw [congrArg polymerBoltzmann htuple.symm, polymerBoltzmann_tupleConfig_eq_ite_pairwiseDisjoint]
  exact ite_classical_congr hiff (1 : ℂ) 0

/-- On a finite subset $\mathfrak p \Subset \mathbb P$ of polymers,
$\kappa_{\mathbb P}(\mathbf 1_{\mathfrak p})$ is the indicator of pairwise disjointness of
$\mathfrak p$. -/
theorem polymerBoltzmann_finsetConfig {X : Type*} (p : Finset (Polymer X)) :
    polymerBoltzmann (finsetConfig p) =
      @ite _ ((p : Set (Polymer X)).PairwiseDisjoint Subtype.val)
        (Classical.propDecidable _) (1 : ℂ) 0 := by
  have hsupp : (finsetConfig p).support = p := by
    ext P; rw [Finsupp.mem_support_iff, finsetConfig_apply]; split_ifs with hP <;> simp [hP]
  rw [polymerBoltzmann_eq_ite, hsupp]
  exact ite_classical_congr (and_iff_right (isSimpleConfig_finsetConfig p)) (1 : ℂ) 0

/-! ### 3. Connected-Graph Formula and Integer Lift for Polymer Cluster Ursell -/

/-- Connected-graph expansion $\varphi_{\mathbb P}(\mathbf P) =
\sum_{\mathfrak g \in \mathfrak{CG}_J} \prod_{e \in \mathfrak g}
(-\mathbf 1_{\{\bigcap_{j \in e} P_j \ne \varnothing\}})$ of the polymer cluster Ursell function
on a finite tuple $\mathbf P \in \mathbb P^J$. -/
theorem clusterUrsellTuple_polymerPotential_eq_sum_connectedGraphs {X J : Type*} [Fintype J]
    (Ps : J → Polymer X) :
    clusterUrsellTuple polymerPotential Ps =
      ∑ g ∈ connectedGraphs J,
        ∏ e ∈ g, @ite _ (HasCommonSite Ps e) (Classical.propDecidable _) (-1 : ℂ) 0 := by
  classical
  rw [clusterUrsellTuple_def]
  have hsub : connectedGraphs J ⊆ clusterHypergraphs J := fun g hg ↦ by
    rcases mem_connectedGraphs.mp hg with ⟨hcard, hconn⟩
    exact mem_clusterHypergraphs.mpr ⟨fun e he ↦ Finset.card_pos.mp (by have := hcard e he; lia),
      hconn⟩
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun g hg ↦ Finset.prod_congr rfl fun e he ↦
      mayerFun_polymerPotential_tupleSubConfig_of_card_eq_two Ps
        ((mem_connectedGraphs.mp hg).1 e he)
  · intro h hh hnot
    have hnot_std : ¬ ∀ e ∈ h, e.card = 2 := fun hstd ↦
      hnot (mem_connectedGraphs.mpr ⟨hstd, (mem_clusterHypergraphs.mp hh).2⟩)
    push Not at hnot_std; rcases hnot_std with ⟨e, he, hcard⟩
    exact Finset.prod_eq_zero he (mayerFun_polymerPotential_tupleSubConfig_of_card_ne_two Ps hcard)

/-- Integer-valued polymer cluster Ursell sum $\varphi_{\mathbb P}(\mathbf P) \in \mathbb Z$
over connected standard graphs $\mathfrak{CG}_J$. -/
noncomputable def polymerClusterUrsellInt {X J : Type*} [Fintype J] (Ps : J → Polymer X) : ℤ :=
  ∑ g ∈ connectedGraphs J,
    ∏ e ∈ g, @ite _ (HasCommonSite Ps e) (Classical.propDecidable _) (-1 : ℤ) 0

/-- Explicit connected-graph sum formula for `polymerClusterUrsellInt`. -/
theorem polymerClusterUrsellInt_def {X J : Type*} [Fintype J] (Ps : J → Polymer X) :
    polymerClusterUrsellInt Ps =
      ∑ g ∈ connectedGraphs J,
        ∏ e ∈ g, @ite _ (HasCommonSite Ps e) (Classical.propDecidable _) (-1 : ℤ) 0 := by
  unfold polymerClusterUrsellInt; rfl

/-- Casting `polymerClusterUrsellInt Ps` to $\mathbb C$ recovers
`clusterUrsellTuple polymerPotential Ps`. -/
@[simp]
theorem coe_polymerClusterUrsellInt {X J : Type*} [Fintype J] (Ps : J → Polymer X) :
    (polymerClusterUrsellInt Ps : ℂ) = clusterUrsellTuple polymerPotential Ps := by
  rw [polymerClusterUrsellInt_def, clusterUrsellTuple_polymerPotential_eq_sum_connectedGraphs]
  push_cast; refine Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp

/-- On an empty index type, `polymerClusterUrsellInt` vanishes. -/
@[simp]
theorem polymerClusterUrsellInt_of_isEmpty {X J : Type*} [Fintype J] [IsEmpty J]
    (Ps : J → Polymer X) : polymerClusterUrsellInt Ps = 0 := by
  rw [polymerClusterUrsellInt_def]
  have hemp : connectedGraphs J = ∅ := by
    ext g; simp only [mem_connectedGraphs, Finset.notMem_empty, iff_false, not_and]
    intro _ hconn; rcases hconn.nonempty with ⟨j⟩; exact IsEmpty.false j
  rw [hemp, Finset.sum_empty]

/-- On a non-empty subsingleton index type, `polymerClusterUrsellInt` equals $1$. -/
@[simp]
theorem polymerClusterUrsellInt_of_subsingleton {X J : Type*} [Fintype J] [Nonempty J]
    [Subsingleton J] (Ps : J → Polymer X) : polymerClusterUrsellInt Ps = 1 := by
  rw [polymerClusterUrsellInt_def]
  have hsing : connectedGraphs J = {∅} := by
    ext g; rw [mem_connectedGraphs, Finset.mem_singleton]
    refine ⟨fun ⟨hcard, _⟩ ↦ ?_, fun hg ↦ hg ▸ ⟨by simp, SimpleGraph.Connected.of_subsingleton⟩⟩
    by_contra hne; rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
    have hle : e.card ≤ Fintype.card J := Finset.card_le_univ e
    have hJ : Fintype.card J ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    have he2 : e.card = 2 := hcard e he; lia
  rw [hsing, Finset.sum_singleton, Finset.prod_empty]

/-! ### 4. Alternating-Sign Property of Connected-Graph Sums -/

private lemma sum_powerset_filter_image_eq {α β : Type*} [DecidableEq β]
    (E₁ : Finset α) (p : α → β) {h : Finset β} (hh : h ⊆ E₁.image p) :
    ∑ g' ∈ E₁.powerset.filter (fun g' ↦ g'.image p = h), (-1 : ℤ) ^ g'.card =
      (-1 : ℤ) ^ h.card := by
  classical
  induction E₁ using Finset.induction_on generalizing h with
  | empty =>
    have hh0 : h = ∅ := Finset.subset_empty.mp (by simpa using hh)
    have hs : ({∅} : Finset (Finset α)).filter (fun g' ↦ g'.image p = ∅) = {∅} := by
      ext g'; simp +contextual
    rw [hh0, Finset.powerset_empty, hs, Finset.sum_singleton, Finset.card_empty, Finset.card_empty]
  | insert a E₀ ha ih =>
    rw [Finset.powerset_insert, Finset.filter_union]
    have hdisj : Disjoint (E₀.powerset.filter fun g' ↦ g'.image p = h)
        ((E₀.powerset.image (insert a)).filter fun g' ↦ g'.image p = h) :=
      Finset.disjoint_left.mpr fun g' h₁ h₂ ↦ by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h₂).1 with ⟨s, _, rfl⟩
        exact ha (Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1 (Finset.mem_insert_self a s))
    rw [Finset.sum_union hdisj, Finset.filter_image, Finset.sum_image fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have h1 : a ∉ s₁ := fun hm ↦ ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1 hm)
      have h2 : a ∉ s₂ := fun hm ↦ ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1 hm)
      have her := congrArg (·.erase a) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at her]
    have hcard_ins : ∑ s ∈ E₀.powerset.filter (fun s ↦ (insert a s).image p = h),
          (-1 : ℤ) ^ (insert a s).card =
        - ∑ s ∈ E₀.powerset.filter (fun s ↦ insert (p a) (s.image p) = h), (-1 : ℤ) ^ s.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr (by ext s; simp [Finset.image_insert]) fun s hs ↦ ?_
      have has : a ∉ s := fun hm ↦ ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hm)
      rw [Finset.card_insert_of_notMem has, pow_succ]; ring
    rw [hcard_ins]
    by_cases hpa : p a ∈ h
    · have hpart : E₀.powerset.filter (fun s ↦ insert (p a) (s.image p) = h) =
          (E₀.powerset.filter fun s ↦ s.image p = h) ∪
            (E₀.powerset.filter fun s ↦ s.image p = h.erase (p a)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_union]; refine ⟨fun ⟨hs, hi⟩ ↦ ?_, ?_⟩
        · by_cases hm : p a ∈ s.image p
          · exact Or.inl ⟨hs, by rwa [Finset.insert_eq_of_mem hm] at hi⟩
          · exact Or.inr ⟨hs, by rw [← hi, Finset.erase_insert hm]⟩
        · rintro (⟨hs, h1⟩ | ⟨hs, h2⟩)
          · exact ⟨hs, by rw [h1, Finset.insert_eq_of_mem hpa]⟩
          · exact ⟨hs, by rw [h2, Finset.insert_erase hpa]⟩
      have hd2 : Disjoint (E₀.powerset.filter fun s ↦ s.image p = h)
          (E₀.powerset.filter fun s ↦ s.image p = h.erase (p a)) :=
        Finset.disjoint_left.mpr fun s h₁ h₂ ↦ Finset.notMem_erase (p a) h
          ((Finset.mem_filter.mp h₂).2 ▸ (Finset.mem_filter.mp h₁).2 ▸ hpa)
      have hsub_er : h.erase (p a) ⊆ E₀.image p := fun c hc ↦ by
        rcases Finset.mem_erase.mp hc with ⟨hc_ne, hch⟩
        exact (Finset.mem_insert.mp (by simpa [Finset.image_insert] using hh hch)).resolve_left
          hc_ne
      have hcard_er : (-1 : ℤ) ^ h.card = - ((-1 : ℤ) ^ (h.erase (p a)).card) := by
        rw [← Finset.insert_erase hpa, Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
          Finset.erase_insert (Finset.notMem_erase _ _), pow_succ]; ring
      rw [hpart, Finset.sum_union hd2, ih hsub_er, hcard_er]; ring
    · have hemp : E₀.powerset.filter (fun s ↦ insert (p a) (s.image p) = h) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun s _ hi ↦ hpa (hi ▸ Finset.mem_insert_self _ _)
      have hhE₀ : h ⊆ E₀.image p := fun c hc ↦
        (Finset.mem_insert.mp (by simpa [Finset.image_insert] using hh hc)).resolve_left
          (fun heq : c = p a ↦ hpa (heq ▸ hc))
      rw [hemp, Finset.sum_empty, ih hhE₀]; ring

private noncomputable def contractVertex {V : Type*} (e₀ : Finset V) (x : V) :
    Option {v : V // v ∉ e₀} :=
  @dite _ (x ∉ e₀) (Classical.propDecidable _) (fun hx ↦ some ⟨x, hx⟩) (fun _ ↦ none)

private lemma contractVertex_of_notMem {V : Type*} {e₀ : Finset V} {x : V} (hx : x ∉ e₀) :
    contractVertex e₀ x = some ⟨x, hx⟩ := by unfold contractVertex; split_ifs; rfl

private lemma contractVertex_of_mem {V : Type*} {e₀ : Finset V} {x : V} (hx : x ∈ e₀) :
    contractVertex e₀ x = none := by unfold contractVertex; split_ifs; rfl

private noncomputable def contractEdge {V : Type*} (e₀ e : Finset V) :
    Finset (Option {v : V // v ∉ e₀}) :=
  @Finset.image _ _ (Classical.decEq _) (contractVertex e₀) e

private lemma mem_contractEdge {V : Type*} {e₀ e : Finset V} {z : Option {v : V // v ∉ e₀}} :
    z ∈ contractEdge e₀ e ↔ ∃ x ∈ e, contractVertex e₀ x = z := by
  classical unfold contractEdge; convert Finset.mem_image

private lemma card_contractEdge {V : Type*} {e₀ e : Finset V}
    (he₀ : e₀.card = 2) (he : e.card = 2) (hne : e ≠ e₀) : (contractEdge e₀ e).card = 2 := by
  classical
  have hce : contractEdge e₀ e = e.image (contractVertex e₀) := by
    unfold contractEdge; congr 1; exact Subsingleton.elim _ _
  rw [hce]; rcases Finset.card_eq_two.mp he with ⟨a, b, hab, rfl⟩
  rw [Finset.image_insert, Finset.image_singleton]; refine Finset.card_pair fun heq ↦ ?_
  by_cases ha : a ∉ e₀
  · rw [contractVertex_of_notMem ha] at heq
    by_cases hb : b ∉ e₀
    · rw [contractVertex_of_notMem hb] at heq
      exact hab (congrArg Subtype.val (Option.some.inj heq))
    · push Not at hb; rw [contractVertex_of_mem hb] at heq; nomatch heq
  · push Not at ha; rw [contractVertex_of_mem ha] at heq
    by_cases hb : b ∉ e₀
    · rw [contractVertex_of_notMem hb] at heq; nomatch heq
    · push Not at hb
      have hsub : ({a, b} : Finset V) ⊆ e₀ := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (· ▸ ha) fun hxb ↦ (Finset.mem_singleton.mp hxb) ▸ hb
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [he₀, Finset.card_pair hab]))

private lemma connected_insert_iff_contract {V : Type*} {e₀ : Finset V} [DecidableEq V]
    [DecidableEq (Option {v : V // v ∉ e₀})] (he₀ : e₀.Nonempty) (g' : Finset (Finset V)) :
    (primalSimpleGraph (insert e₀ g')).Connected ↔
      (primalSimpleGraph (g'.image (contractEdge e₀))).Connected := by
  let π := contractVertex e₀; rcases he₀ with ⟨u₀, hu₀⟩
  have hreach_e₀ : ∀ {x y : V}, x ∈ e₀ → y ∈ e₀ →
      (primalSimpleGraph (insert e₀ g')).Reachable x y := fun {x y} hx hy ↦ by
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.rfl
    · exact (primalSimpleGraph_adj.mpr ⟨hxy, e₀, Finset.mem_insert_self e₀ g', hx, hy⟩).reachable
  refine ⟨fun hconn ↦ ?_, fun hconn' ↦ ?_⟩
  · have hmap : ∀ x y : V, (primalSimpleGraph (insert e₀ g')).Reachable x y →
        (primalSimpleGraph (g'.image (contractEdge e₀))).Reachable (π x) (π y) := by
      intro x y hxy
      have hr := ((primalSimpleGraph (insert e₀ g')).reachable_iff_reflTransGen x y).mp hxy
      clear hxy; induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact SimpleGraph.Reachable.rfl
      | @head a c hadj _ ih =>
        by_cases hπ : π a = π c
        · rwa [hπ]
        · rcases primalSimpleGraph_adj.mp hadj with ⟨_, e, he, hae, hce⟩
          rcases Finset.mem_insert.mp he with he_eq | heg'
          · rw [he_eq] at hae hce; exfalso; apply hπ
            change contractVertex e₀ a = contractVertex e₀ c
            rw [contractVertex_of_mem hae, contractVertex_of_mem hce]
          · exact (primalSimpleGraph_adj.mpr ⟨hπ, contractEdge e₀ e,
              Finset.mem_image_of_mem _ heg', mem_contractEdge.mpr ⟨a, hae, rfl⟩,
              mem_contractEdge.mpr ⟨c, hce, rfl⟩⟩).reachable.trans ih
    have hsurj : ∀ z' : Option {v : V // v ∉ e₀}, ∃ z : V, π z = z'
      | none => ⟨u₀, contractVertex_of_mem hu₀⟩
      | some v => ⟨v.1, contractVertex_of_notMem v.2⟩
    refine ⟨fun a' b' ↦ ?_⟩
    rcases hsurj a' with ⟨a, rfl⟩; rcases hsurj b' with ⟨b, rfl⟩; exact hmap a b (hconn a b)
  · have : Nonempty V := ⟨u₀⟩
    let σ : Option {v : V // v ∉ e₀} → V | some v => v.1 | none => u₀
    have hσπ : ∀ x : V, (primalSimpleGraph (insert e₀ g')).Reachable x (σ (π x)) := fun x ↦ by
      by_cases hx : x ∉ e₀
      · have hπx : π x = some ⟨x, hx⟩ := contractVertex_of_notMem hx; rw [hπx]
      · push Not at hx; have hπx : π x = none := contractVertex_of_mem hx
        rw [hπx]; exact hreach_e₀ hx hu₀
    have hmap' : ∀ a' b' : Option {v : V // v ∉ e₀},
        (primalSimpleGraph (g'.image (contractEdge e₀))).Reachable a' b' →
        (primalSimpleGraph (insert e₀ g')).Reachable (σ a') (σ b') := by
      intro a' b' hab'
      have hr := ((primalSimpleGraph (g'.image (contractEdge e₀))).reachable_iff_reflTransGen
        a' b').mp hab'
      clear hab'; induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact SimpleGraph.Reachable.rfl
      | @head c' d' hadj' _ ih =>
        rcases primalSimpleGraph_adj.mp hadj' with ⟨hc'd', f, hf, hc'f, hd'f⟩
        rcases Finset.mem_image.mp hf with ⟨e, heg', rfl⟩
        rcases mem_contractEdge.mp hc'f with ⟨x, hxe, rfl⟩
        rcases mem_contractEdge.mp hd'f with ⟨y, hye, rfl⟩
        exact (((hσπ x).symm.trans ((primalSimpleGraph_adj.mpr ⟨fun h ↦ hc'd' (congrArg π h), e,
          Finset.mem_insert_of_mem heg', hxe, hye⟩).reachable.trans (hσπ y)))).trans ih
    exact ⟨fun x y ↦ (hσπ x).trans ((hmap' (π x) (π y) (hconn' (π x) (π y))).trans (hσπ y).symm)⟩

/-- Universal alternating-sign property for connected spanning subgraphs: for any finite non-empty
vertex type $V$ and any edge set $E_0 \subseteq \{e \subseteq V \mid |e| = 2\}$, the signed sum
$(-1)^{|V|-1} \sum_{\mathfrak g \in \mathfrak{CG}_V,\, \mathfrak g \subseteq E_0}
(-1)^{|\mathfrak g|}$ is non-negative. -/
theorem alternating_connectedGraphs_subgraphs_nonneg {V : Type*} [Fintype V] [Nonempty V]
    (E₀ : Finset (Finset V))
    (hE₀ : E₀ ⊆ (Finset.univ : Finset V).powerset.filter fun e ↦ e.card = 2) :
    0 ≤ (-1 : ℤ) ^ (Fintype.card V - 1) *
      ∑ g ∈ @Finset.filter _ (fun g ↦ g ⊆ E₀) (Classical.decPred _) (connectedGraphs V),
        (-1 : ℤ) ^ g.card := by
  suffices hall : ∀ (m : ℕ) {W : Type _} [Fintype W] [Nonempty W] (E : Finset (Finset W)),
      E.card ≤ m → E ⊆ (Finset.univ : Finset W).powerset.filter (fun e ↦ e.card = 2) →
      0 ≤ (-1 : ℤ) ^ (Fintype.card W - 1) *
        ∑ g ∈ @Finset.filter _ (fun g ↦ g ⊆ E) (Classical.decPred _) (connectedGraphs W),
          (-1 : ℤ) ^ g.card from hall E₀.card E₀ le_rfl hE₀
  intro m; induction m with
  | zero =>
    intro W _ _ E hm _; classical
    have hE_emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm); subst hE_emp
    have hpos : 0 < Fintype.card W := Fintype.card_pos
    by_cases hcard1 : Fintype.card W = 1
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      have hfilt : (connectedGraphs W).filter (fun g ↦ g ⊆ ∅) = {∅} := by
        ext g; simp +contextual [mem_connectedGraphs, SimpleGraph.Connected.of_subsingleton]
      rw [filter_classical_eq, hcard1, hfilt, Finset.sum_singleton, Finset.card_empty]; norm_num
    · rcases Fintype.one_lt_card_iff.mp (show 1 < Fintype.card W by lia) with ⟨u, v, huv⟩
      have hfilt : (connectedGraphs W).filter (fun g ↦ g ⊆ ∅) = ∅ := by
        ext g; simp only [Finset.mem_filter, mem_connectedGraphs, Finset.subset_empty,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hconn⟩, rfl⟩; refine huv ?_
        have hr := ((primalSimpleGraph (∅ : Finset (Finset W))).reachable_iff_reflTransGen
          u v).mp (hconn u v)
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | @head _ _ hadj _ _ =>
          rcases primalSimpleGraph_adj.mp hadj with ⟨_, e, he, _⟩
          exact (Finset.notMem_empty e he).elim
      rw [filter_classical_eq, hfilt, Finset.sum_empty, mul_zero]
  | succ m ih =>
    intro W _ _ E hm hE; classical
    by_cases hE_ne : E.Nonempty
    · rcases hE_ne with ⟨e₀, he₀⟩
      have he₀_card : e₀.card = 2 := (Finset.mem_filter.mp (hE he₀)).2
      have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by lia)
      let E₁ := E.erase e₀
      have hE₁_card : E₁.card ≤ m := by have := Finset.card_erase_add_one he₀; lia
      have hE₁_sub : E₁ ⊆ (Finset.univ : Finset W).powerset.filter (fun e ↦ e.card = 2) :=
        (Finset.erase_subset e₀ E).trans hE
      let W' := Option {w : W // w ∉ e₀}; let proj : Finset W → Finset W' := contractEdge e₀
      let E' : Finset (Finset W') := E₁.image proj
      have hE'_card : E'.card ≤ m := Finset.card_image_le.trans hE₁_card
      have hE'_sub : E' ⊆ (Finset.univ : Finset W').powerset.filter (fun f ↦ f.card = 2) := by
        intro f hf; rcases Finset.mem_image.mp hf with ⟨e, he₁, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          card_contractEdge he₀_card (Finset.mem_filter.mp (hE₁_sub he₁)).2
            (Finset.ne_of_mem_erase he₁)⟩
      have hcard_W : Fintype.card {w : W // w ∉ e₀} + 2 = Fintype.card W := by
        rw [Fintype.card_subtype]
        have hun : (Finset.univ.filter fun w : W ↦ w ∉ e₀) ∪ e₀ = Finset.univ := by
          ext w; by_cases hw : w ∈ e₀ <;> simp [hw]
        have hdisj : Disjoint (Finset.univ.filter fun w : W ↦ w ∉ e₀) e₀ :=
          Finset.disjoint_left.mpr fun _ hw hew ↦ (Finset.mem_filter.mp hw).2 hew
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, he₀_card, Finset.card_univ] at hc; exact hc
      have hcard_W' : Fintype.card W' = Fintype.card {w : W // w ∉ e₀} + 1 := Fintype.card_option
      let filtE := (connectedGraphs W).filter (fun g ↦ g ⊆ E)
      let filtE₁ := (connectedGraphs W).filter (fun g ↦ g ⊆ E₁)
      let filtE' := (connectedGraphs W').filter (fun h ↦ h ⊆ E')
      have hnot_e₀ : ∀ {s : Finset (Finset W)},
          s ∈ E₁.powerset.filter (fun g' ↦ insert e₀ g' ∈ connectedGraphs W) → e₀ ∉ s :=
        fun hs hm ↦ Finset.notMem_erase e₀ E (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hm)
      have hsplit_sum : (∑ g ∈ filtE, (-1 : ℤ) ^ g.card) =
          (∑ g ∈ filtE₁, (-1 : ℤ) ^ g.card) -
            ∑ g' ∈ E₁.powerset.filter (fun g' ↦ insert e₀ g' ∈ connectedGraphs W),
              (-1 : ℤ) ^ g'.card := by
        rw [(Finset.sum_filter_add_sum_filter_not filtE (fun g ↦ e₀ ∈ g)
          (fun g ↦ (-1 : ℤ) ^ g.card)).symm]
        have hnot_mem : filtE.filter (fun g ↦ e₀ ∉ g) = filtE₁ := by
          ext g; simp only [filtE, filtE₁, E₁, Finset.mem_filter]
          exact ⟨fun ⟨⟨hg, hgE⟩, hne₀⟩ ↦ ⟨hg, Finset.subset_erase.mpr ⟨hgE, hne₀⟩⟩,
            fun ⟨hg, hgE₁⟩ ↦ ⟨⟨hg, hgE₁.trans (Finset.erase_subset e₀ E)⟩,
              (Finset.subset_erase.mp hgE₁).2⟩⟩
        have himg_mem : filtE.filter (fun g ↦ e₀ ∈ g) =
            (E₁.powerset.filter fun g' ↦ insert e₀ g' ∈ connectedGraphs W).image (insert e₀) := by
          ext g; simp only [filtE, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
          refine ⟨fun ⟨⟨hg, hgE⟩, he₀g⟩ ↦ ⟨g.erase e₀, ⟨Finset.erase_subset_erase e₀ hgE,
            by rwa [Finset.insert_erase he₀g]⟩, Finset.insert_erase he₀g⟩, ?_⟩
          rintro ⟨g', ⟨hg'E₁, hconn⟩, rfl⟩
          exact ⟨⟨hconn, Finset.insert_subset he₀ (hg'E₁.trans (Finset.erase_subset e₀ E))⟩,
            Finset.mem_insert_self e₀ g'⟩
        rw [hnot_mem, add_comm, himg_mem, Finset.sum_image fun g₁' hg₁' g₂' hg₂' heq ↦ by
          have her := congrArg (·.erase e₀) heq
          rwa [Finset.erase_insert (hnot_e₀ hg₁'), Finset.erase_insert (hnot_e₀ hg₂')] at her]
        have hneg : ∑ g' ∈ E₁.powerset.filter (fun g' ↦ insert e₀ g' ∈ connectedGraphs W),
              (-1 : ℤ) ^ (insert e₀ g').card =
            - ∑ g' ∈ E₁.powerset.filter (fun g' ↦ insert e₀ g' ∈ connectedGraphs W),
              (-1 : ℤ) ^ g'.card := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun g' hg' ↦ ?_
          rw [Finset.card_insert_of_notMem (hnot_e₀ hg'), pow_succ]; ring
        rw [hneg]; ring
      have hcontract_sum :
          ∑ g' ∈ E₁.powerset.filter (fun g' ↦ insert e₀ g' ∈ connectedGraphs W),
              (-1 : ℤ) ^ g'.card = ∑ h ∈ filtE', (-1 : ℤ) ^ h.card := by
        have hconn_iff : ∀ {g' : Finset (Finset W)}, g' ⊆ E₁ →
            (insert e₀ g' ∈ connectedGraphs W ↔ g'.image proj ∈ filtE') := fun {g'} hg' ↦ by
          have hstd_ins : ∀ e ∈ insert e₀ g', e.card = 2 := fun e he ↦
            (Finset.mem_insert.mp he).elim (· ▸ he₀_card) fun heg' ↦
              (Finset.mem_filter.mp (hE₁_sub (hg' heg'))).2
          have him_sub : g'.image proj ⊆ E' := Finset.image_subset_image hg'
          have hstd_im : ∀ f ∈ g'.image proj, f.card = 2 := fun f hf ↦
            (Finset.mem_filter.mp (hE'_sub (him_sub hf))).2
          have hci := connected_insert_iff_contract he₀_ne g'
          simp only [filtE', proj, Finset.mem_filter, mem_connectedGraphs]
          exact ⟨fun ⟨_, hc⟩ ↦ ⟨⟨hstd_im, hci.mp hc⟩, him_sub⟩,
            fun ⟨⟨_, hc'⟩, _⟩ ↦ ⟨hstd_ins, hci.mpr hc'⟩⟩
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun g' ↦ g'.image proj) (t := filtE')
          (fun g' hg' ↦ (hconn_iff (Finset.mem_powerset.mp (Finset.mem_filter.mp hg').1)).mp
            (Finset.mem_filter.mp hg').2)]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hfib_eq : (E₁.powerset.filter (fun g' ↦ insert e₀ g' ∈ connectedGraphs W)).filter
            (fun g' ↦ g'.image proj = h) = E₁.powerset.filter (fun g' ↦ g'.image proj = h) := by
          ext g'; simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ⟨⟨hg', _⟩, him⟩ ↦ ⟨hg', him⟩,
            fun ⟨hg', him⟩ ↦ ⟨⟨hg', (hconn_iff hg').mpr (him ▸ hh)⟩, him⟩⟩
        rw [hfib_eq, sum_powerset_filter_image_eq E₁ proj (Finset.mem_filter.mp hh).2]
      have hsign_W : Fintype.card W - 1 = (Fintype.card W' - 1) + 1 := by lia
      have hid : (-1 : ℤ) ^ (Fintype.card W - 1) * ∑ g ∈ filtE, (-1 : ℤ) ^ g.card =
          (-1 : ℤ) ^ (Fintype.card W - 1) * (∑ g ∈ filtE₁, (-1 : ℤ) ^ g.card) +
            (-1 : ℤ) ^ (Fintype.card W' - 1) * (∑ h ∈ filtE', (-1 : ℤ) ^ h.card) := by
        rw [hsplit_sum, hcontract_sum, hsign_W, pow_succ]; ring
      have hd := ih E₁ hE₁_card hE₁_sub; have hc := ih E' hE'_card hE'_sub
      rw [filter_classical_eq] at hd hc ⊢; rw [hid]; exact add_nonneg hd hc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE_ne]; exact ih ∅ (by simp) (Finset.empty_subset _)

/-- Alternating-sign property for the integer polymer cluster Ursell sum: for any non-empty finite
index type $J$ and polymer tuple $\mathbf P \in \mathbb P^J$,
$(-1)^{|J|-1} \varphi_{\mathbb P}(\mathbf P) \ge 0$. -/
theorem alternating_polymerClusterUrsellInt_nonneg {X J : Type*} [Fintype J] [Nonempty J]
    (Ps : J → Polymer X) :
    0 ≤ (-1 : ℤ) ^ (Fintype.card J - 1) * polymerClusterUrsellInt Ps := by
  classical
  let E₀ : Finset (Finset J) :=
    (Finset.univ : Finset J).powerset.filter fun e ↦ e.card = 2 ∧ HasCommonSite Ps e
  have hE₀ : E₀ ⊆ (Finset.univ : Finset J).powerset.filter (fun e ↦ e.card = 2) := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨hpow, hcard, _⟩; exact Finset.mem_filter.mpr ⟨hpow, hcard⟩
  let filt := (connectedGraphs J).filter (fun g ↦ g ⊆ E₀)
  have heq : polymerClusterUrsellInt Ps = ∑ g ∈ filt, (-1 : ℤ) ^ g.card := by
    rw [polymerClusterUrsellInt_def,
      ← Finset.sum_subset (Finset.filter_subset (fun g ↦ g ⊆ E₀) (connectedGraphs J))]
    · refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hprod : ∏ e ∈ g,
          @ite _ (HasCommonSite Ps e) (Classical.propDecidable _) (-1 : ℤ) 0 =
          ∏ _ ∈ g, (-1 : ℤ) := Finset.prod_congr rfl fun e he ↦ by
        have hc : HasCommonSite Ps e :=
          (Finset.mem_filter.mp ((Finset.mem_filter.mp hg).2 he)).2.2
        split_ifs; rfl
      rw [hprod, Finset.prod_const]
    · intro g hg hnot
      have hgE₀ : ¬ g ⊆ E₀ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hg, h⟩)
      rw [Finset.subset_iff] at hgE₀; push Not at hgE₀; rcases hgE₀ with ⟨e, he, he_not⟩
      have hnc : ¬ HasCommonSite Ps e := fun hc ↦ he_not (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ e), (mem_connectedGraphs.mp hg).1 e he, hc⟩)
      refine Finset.prod_eq_zero he ?_; split_ifs; rfl
  have hnonneg := alternating_connectedGraphs_subgraphs_nonneg E₀ hE₀
  rwa [filter_classical_eq, ← heq] at hnonneg

/-- The polymer cluster Ursell function on any finite polymer tuple is purely real. -/
@[simp]
theorem clusterUrsellTuple_polymerPotential_im {X J : Type*} [Fintype J] (Ps : J → Polymer X) :
    (clusterUrsellTuple polymerPotential Ps).im = 0 := by
  rw [← coe_polymerClusterUrsellInt, Complex.intCast_im]

/-- Alternating-sign identity $(-1)^{|J|-1} \varphi_{\mathbb P}(\mathbf P) =
|\varphi_{\mathbb P}(\mathbf P)|$ in $\mathbb C$ for any non-empty finite polymer tuple
$\mathbf P \in \mathbb P^J$. -/
theorem alternating_clusterUrsellTuple_polymerPotential_eq_norm {X J : Type*} [Fintype J]
    [Nonempty J] (Ps : J → Polymer X) :
    (-1 : ℂ) ^ (Fintype.card J - 1) * clusterUrsellTuple polymerPotential Ps =
      (‖clusterUrsellTuple polymerPotential Ps‖ : ℂ) := by
  rw [← coe_polymerClusterUrsellInt]
  have hnonneg : (0 : ℝ) ≤ ((-1 : ℤ) ^ (Fintype.card J - 1) * polymerClusterUrsellInt Ps : ℤ) :=
    by exact_mod_cast alternating_polymerClusterUrsellInt_nonneg Ps
  push_cast at hnonneg
  have habs : ((-1 : ℝ) ^ (Fintype.card J - 1)) * (polymerClusterUrsellInt Ps : ℝ) =
      |(polymerClusterUrsellInt Ps : ℝ)| := by
    calc ((-1 : ℝ) ^ (Fintype.card J - 1)) * (polymerClusterUrsellInt Ps : ℝ)
        = |((-1 : ℝ) ^ (Fintype.card J - 1)) * (polymerClusterUrsellInt Ps : ℝ)| :=
          (abs_of_nonneg hnonneg).symm
      _ = |(-1 : ℝ) ^ (Fintype.card J - 1)| * |(polymerClusterUrsellInt Ps : ℝ)| := abs_mul _ _
      _ = |(polymerClusterUrsellInt Ps : ℝ)| := by simp
  rw [Complex.norm_intCast]; simpa using congrArg (fun x : ℝ ↦ (x : ℂ)) habs

/-- Signed-norm representation $\varphi_{\mathbb P}(\mathbf P) =
(-1)^{|J|-1} |\varphi_{\mathbb P}(\mathbf P)|$ for any non-empty finite polymer tuple
$\mathbf P \in \mathbb P^J$. -/
theorem clusterUrsellTuple_polymerPotential_eq_alternating_norm {X J : Type*} [Fintype J]
    [Nonempty J] (Ps : J → Polymer X) :
    clusterUrsellTuple polymerPotential Ps =
      (-1 : ℂ) ^ (Fintype.card J - 1) * (‖clusterUrsellTuple polymerPotential Ps‖ : ℂ) := by
  rw [← alternating_clusterUrsellTuple_polymerPotential_eq_norm, ← mul_assoc, ← mul_pow]
  norm_num

end Papers.arxiv_2606_29404
