module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2606_21363.ConstructionSystem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Errata Witnesses: Assembly Constraints and Growth Exponents (Witnesses 1–3)

Stand-alone compiling witness constructions on canonical Mathlib and paper carriers for
`arXiv:2606.21363v3` (`zombie_compositions_arxiv.tex`), covering Theorem 1, Theorem 8, Theorem 3,
and Corollary 5.

## Main declarations

* **Matroid constraints (Theorem 1, Theorem 8)**: `parallelPairMatroid`,
  `witness1_coloop_rank_drop`, and `witness1_ensemble_restriction_mismatch`.
* **Assembly lower bound and recurrence (Theorem 3)**: `starAssemblyAlgebra`,
  `starAssemblyAlgebra_growthFunction`, `witness2_star_lower_bound_fails`,
  `witness2_star_asymptotic_fails`, `witness2_k2_vertex_identify_collapse`, and
  `witness2_n0_recurrence`.
* **Doubly-exponential growth exponent (Corollary 5)**: `subDoublyExpAlgebra`,
  `isCompositionMorphism_subDoublyExpAlgebra`, `subDoublyExpAlgebra_growthFunction`,
  `witness3_zero_growth_exponent`, and `witness3_sub_doubly_exponential_log2`.

## Source correspondence

Witnesses correspond to Theorem 1, Theorem 8, Theorem 3, and Corollary 5 in
`zombie_compositions_arxiv.tex` (`arXiv:2606.21363v3`).
-/

@[expose] public section

namespace Papers.arxiv_2606_21363

open Set Function Filter
open scoped Matroid

/-! ### 1. Block Matroid Deletion, Coloop vs. Cocircuit, and Ensemble Restriction -/

section Witness1

/-- Parallel pair of `1`-dimensional rational vectors representing two identical rows in a
rank-`1` block matroid on `Fin 2`. -/
def parallelPairVec : Fin 2 → ℚ := fun _ ↦ 1

/-- Rank-`1` vector matroid over `ℚ` on two parallel elements `0, 1 : Fin 2`. -/
noncomputable def parallelPairMatroid : Matroid (Fin 2) :=
  Matroid.vectorMatroid ℚ parallelPairVec univ

/-- Unfolded definition of `parallelPairMatroid`. -/
lemma parallelPairMatroid_def :
    parallelPairMatroid = Matroid.vectorMatroid ℚ parallelPairVec univ := rfl

private lemma parallelPairMatroid_indep_singleton (i : Fin 2) :
    parallelPairMatroid.Indep {i} := by
  rw [parallelPairMatroid_def, Matroid.vectorMatroid_indep_iff]
  refine ⟨subset_univ _, Fintype.linearIndependent_iff.mpr fun c hc x ↦ ?_⟩
  have hsum : c ⟨i, mem_singleton i⟩ • parallelPairVec i = 0 := by
    simpa [Fintype.sum_unique] using hc
  rcases smul_eq_zero.mp hsum with hcz | hnz
  · exact (Subsingleton.elim x ⟨i, mem_singleton i⟩) ▸ hcz
  · exact absurd hnz (by simp [parallelPairVec])

private lemma parallelPairMatroid_dep_univ : ¬ parallelPairMatroid.Indep univ := by
  rw [parallelPairMatroid_def, Matroid.vectorMatroid_indep_iff]
  rintro ⟨_, hli⟩; rw [Fintype.linearIndependent_iff] at hli
  let c : ↥(univ : Set (Fin 2)) → ℚ := fun x ↦ if x.1 = 0 then 1 else -1
  have hc : ∑ x : ↥(univ : Set (Fin 2)), c x • parallelPairVec x.1 = 0 := by
    have heq : (∑ x : ↥(univ : Set (Fin 2)), c x • parallelPairVec x.1) =
        ∑ x : Fin 2, (if x = 0 then (1 : ℚ) else -1) • parallelPairVec x :=
      Fintype.sum_equiv (Equiv.Set.univ (Fin 2)) _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_two]; simp [parallelPairVec]
  simpa [c] using hli c hc ⟨0, mem_univ 0⟩

private lemma parallelPairMatroid_isBase_singleton (i : Fin 2) :
    parallelPairMatroid.IsBase {i} := by
  rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
  refine ⟨parallelPairMatroid_indep_singleton i, fun J hJ hiJ ↦ by_contra fun hne ↦ ?_⟩
  have hj_eq : J = univ := by
    ext x; refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
    by_cases hxi : x = i
    · exact hxi ▸ hiJ (mem_singleton i)
    · obtain ⟨y, hyJ, hyi⟩ := not_subset.mp fun hsub ↦ hne (hiJ.antisymm hsub)
      exact (by fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all : x = y) ▸ hyJ
  exact parallelPairMatroid_dep_univ (hj_eq ▸ hJ)

/-- The parallel-pair vector matroid has rank `1`. -/
theorem parallelPairMatroid_rank : parallelPairMatroid.rank = 1 := by
  simpa [ncard_singleton] using (parallelPairMatroid_isBase_singleton 0).ncard_eq_rank.symm

/-- The full ground set `{0, 1}` is a circuit of `parallelPairMatroid`. -/
theorem parallelPairMatroid_isCircuit_univ : parallelPairMatroid.IsCircuit univ := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep, Matroid.dep_iff]
  refine ⟨⟨parallelPairMatroid_dep_univ, subset_univ _⟩, fun e _ ↦ ?_⟩
  fin_cases e
  · convert parallelPairMatroid_indep_singleton 1 using 1; ext x; fin_cases x <;> simp
  · convert parallelPairMatroid_indep_singleton 0 using 1; ext x; fin_cases x <;> simp

/-- Neither element of `parallelPairMatroid` is a coloop. -/
theorem parallelPairMatroid_not_isColoop (i : Fin 2) : ¬ parallelPairMatroid.IsColoop i :=
  parallelPairMatroid_isCircuit_univ.not_isColoop_of_mem (mem_univ i)

/-- Deleting any single element from `parallelPairMatroid` preserves its rank `1`. -/
theorem parallelPairMatroid_deleteElem_rank (i : Fin 2) :
    (parallelPairMatroid ＼ {i}).rank = 1 := by
  rw [Matroid.deleteElem_rank_eq_of_not_isColoop (parallelPairMatroid_not_isColoop i),
    parallelPairMatroid_rank]

/-- The full ground set `univ : Set (Fin 2)` is a cocircuit of `parallelPairMatroid`. -/
theorem parallelPairMatroid_isCocircuit_univ : parallelPairMatroid.IsCocircuit univ := by
  rw [Matroid.isCocircuit_iff_minimal_compl_nonspanning, minimal_subset_iff]
  refine ⟨fun hsp ↦ ?_,
    fun J hnot _ ↦ (eq_univ_iff_forall.mpr fun i ↦ by_contra fun hiJ ↦ hnot ?_).symm⟩
  · have h0 : parallelPairMatroid.eRank = 0 := by
      rw [Matroid.eRank_def, ← hsp.closure_eq, Matroid.eRk_closure_eq,
        show parallelPairMatroid.E \ univ = ∅ from by simp [parallelPairMatroid_def],
        Matroid.eRk_empty]
    rw [← parallelPairMatroid.cast_rank_eq, parallelPairMatroid_rank] at h0
    norm_num at h0
  · refine (parallelPairMatroid_isBase_singleton i).spanning.superset ?_
    intro x hx; rw [mem_singleton_iff.mp hx]; exact ⟨mem_univ _, hiJ⟩

/-- Deleting the coloop-free cocircuit `D = {0, 1}` drops rank from `1` to `0`. -/
theorem witness1_coloop_rank_drop :
    let BB' : Set (Fin 2) := ∅
    let D := parallelPairMatroid.E \ BB'
    (∀ e ∈ D, ¬ parallelPairMatroid.IsColoop e) ∧
      (parallelPairMatroid ↾ BB').rank < parallelPairMatroid.rank ∧
      (parallelPairMatroid ＼ D).rank < parallelPairMatroid.rank := by
  intro BB' D
  refine ⟨fun e _ ↦ parallelPairMatroid_not_isColoop e, ?_, ?_⟩
  · rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq',
      show BB' ∩ BB' = ∅ from by simp [BB'], Matroid.rk_empty, parallelPairMatroid_rank]
    exact Nat.zero_lt_one
  · rw [← Matroid.rk_ground, Matroid.delete_ground, Matroid.delete_rk_eq,
      show (parallelPairMatroid.E \ D) \ D = ∅ from by simp [D, BB'], Matroid.rk_empty,
      parallelPairMatroid_rank]
    exact Nat.zero_lt_one

/-- Restricting building blocks to `{0}` empties a two-object ensemble whose objects both use
block `1`, dropping the ensemble block-matroid rank to `0` while `M*|_{0}` has rank `1`. -/
theorem witness1_ensemble_restriction_mismatch :
    let α : Fin 2 → Fin 2 → ℚ := fun j i ↦ if j = 0 then 1 else if i = 1 then 1 else 0
    let Mstar : Matroid (Fin 2) := Matroid.vectorMatroid ℚ (fun i j ↦ α j i) univ
    let X' : Set (Fin 2) := { j | ∀ i ∉ ({0} : Set (Fin 2)), α j i = 0 }
    let Mstar_restricted_ensemble : Matroid (Fin 2) :=
      Matroid.vectorMatroid ℚ (fun i (j : X') ↦ α j.1 i) {0}
    (Mstar ↾ ({0} : Set (Fin 2))).rank = 1 ∧ Mstar_restricted_ensemble.rank = 0 := by
  intro α Mstar X' Mstar_restricted_ensemble
  constructor
  · have hB : (Mstar ↾ ({0} : Set (Fin 2))).IsBase ({0} : Set (Fin 2)) := by
      rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
      refine ⟨?_, fun J hJ h0J ↦ h0J.antisymm (Matroid.restrict_indep_iff.mp hJ).2⟩
      rw [Matroid.restrict_indep_iff]; refine ⟨?_, Subset.rfl⟩
      rw [Matroid.vectorMatroid_indep_iff]
      refine ⟨subset_univ _, Fintype.linearIndependent_iff.mpr fun c hc x ↦ ?_⟩
      have h0 : c ⟨0, mem_singleton 0⟩ • (fun j : Fin 2 ↦ α j 0) = 0 := by
        simpa [Fintype.sum_unique] using hc
      have h0' : c ⟨0, mem_singleton 0⟩ = 0 ∨ α 0 0 = 0 := by
        simpa using congrFun h0 0
      rcases h0' with hcz | hz
      · exact (Subsingleton.elim x ⟨0, mem_singleton 0⟩) ▸ hcz
      · simp [α] at hz
    simpa [ncard_singleton] using hB.ncard_eq_rank.symm
  · have hX' : IsEmpty X' := ⟨fun ⟨j, hj⟩ ↦ by
      have h1 := hj 1 (by decide); fin_cases j <;> simp [α] at h1⟩
    have hloop : ¬ Mstar_restricted_ensemble.Indep ({0} : Set (Fin 2)) := by
      rw [Matroid.vectorMatroid_indep_iff]; rintro ⟨_, hli⟩
      rw [Fintype.linearIndependent_iff] at hli
      have hc : ∑ _x : ↥({0} : Set (Fin 2)),
          (1 : ℚ) • (fun (j : X') ↦ α j.1 _x.1) = 0 := by ext j; exact IsEmpty.elim hX' j
      have h1 := hli (fun _ ↦ 1) hc ⟨0, mem_singleton 0⟩; norm_num at h1
    have hB : Mstar_restricted_ensemble.IsBase ∅ := by
      rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
      refine ⟨Mstar_restricted_ensemble.empty_indep, fun J hJ _ ↦ ?_⟩
      ext x; refine ⟨fun hx ↦ False.elim (Set.notMem_empty x hx), fun hx ↦ ?_⟩
      have hx0 : x = 0 := mem_singleton_iff.mp (hJ.subset_ground hx)
      exact absurd (hJ.subset (singleton_subset_iff.mpr (hx0 ▸ hx))) hloop
    simpa [ncard_empty] using hB.ncard_eq_rank.symm

end Witness1

/-! ### 2. Labelled Paths vs. Isomorphism Classes & `n₀` Recurrence -/

section Witness2

/-- Finite simple graphs on `Fin n` bundled with vertex count `n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Graph-isomorphism setoid on `FinGraph`. -/
def graphIsoSetoid : Setoid FinGraph where
  r G₁ G₂ := Nonempty (G₁.2 ≃g G₂.2)
  iseqv := ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun ⟨f⟩ ↦ ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

/-- Isomorphism classes of finite simple graphs. -/
abbrev GraphClass : Type := Quotient graphIsoSetoid

/-- Number of edges in a finite simple graph `G : FinGraph`. -/
noncomputable def finGraphEdgeCount (G : FinGraph) : ℕ := by
  classical
  exact Finset.card G.2.edgeFinset

lemma finGraphEdgeCount_eq_of_iso {G₁ G₂ : FinGraph} (h : graphIsoSetoid.r G₁ G₂) :
    finGraphEdgeCount G₁ = finGraphEdgeCount G₂ := by
  classical
  obtain ⟨f⟩ := h; unfold finGraphEdgeCount
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr f.mapEdgeSet

/-- Star graph `K_{1, s}` on `Fin (s + 1)` with center `0` and `s` leaves. -/
def starGraph (s : ℕ) : SimpleGraph (Fin (s + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private lemma starGraph_edgeCount (s : ℕ) :
    finGraphEdgeCount ⟨s + 1, starGraph s⟩ = s := by
  classical
  unfold finGraphEdgeCount
  have himg : (starGraph s).edgeFinset =
      Finset.image (fun i : Fin s ↦ s((0 : Fin (s + 1)), i.succ)) Finset.univ := by
    ext e; refine Sym2.ind (fun u v ↦ ?_) e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hv; exact ⟨i, rfl⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hu; exact ⟨i, Sym2.eq_swap⟩
    · rintro ⟨i, hi⟩; rw [Sym2.eq_iff] at hi
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Fin.succ_ne_zero i⟩
      · exact Or.inr ⟨rfl, Fin.succ_ne_zero i⟩
  rw [himg, Finset.card_image_of_injective _ (fun i j hij ↦ by
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨_, h⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ h
    · exact absurd h1.symm (Fin.succ_ne_zero j)), Finset.card_univ, Fintype.card_fin]

private lemma starGraph_iso_iff {s₁ s₂ : ℕ} :
    graphIsoSetoid.r ⟨s₁ + 1, starGraph s₁⟩ ⟨s₂ + 1, starGraph s₂⟩ ↔ s₁ = s₂ := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun h ↦ h ▸ ⟨SimpleGraph.Iso.refl⟩⟩
  have hcard := Fintype.card_congr f.toEquiv; simp only [Fintype.card_fin] at hcard; omega

/-- Star-gluing assembly algebra on `GraphClass` (`m = 1`, `n₀ = 2`, `ν(n₁, n₂) = n₁ * n₂`). -/
noncomputable def starAssemblyAlgebra : AssemblyAlgebra 1 GraphClass where
  blocks := ⟨fun _ ↦ Quotient.mk graphIsoSetoid ⟨2, starGraph 1⟩,
    fun i j _ ↦ Subsingleton.elim i j⟩
  join := Quotient.lift₂
    (fun G₁ G₂ ↦
      { Quotient.mk graphIsoSetoid
          ⟨finGraphEdgeCount G₁ + finGraphEdgeCount G₂ + 1,
            starGraph (finGraphEdgeCount G₁ + finGraphEdgeCount G₂)⟩ })
    fun _ _ _ _ h₁ h₂ ↦ by
      rw [finGraphEdgeCount_eq_of_iso h₁, finGraphEdgeCount_eq_of_iso h₂]
  nu n₁ n₂ := n₁ * n₂
  n0 := 2

private lemma starAssemblyAlgebra_join_mk (s₁ s₂ : ℕ) :
    starAssemblyAlgebra.join
      (Quotient.mk graphIsoSetoid ⟨s₁ + 1, starGraph s₁⟩)
      (Quotient.mk graphIsoSetoid ⟨s₂ + 1, starGraph s₂⟩) =
      {Quotient.mk graphIsoSetoid ⟨s₁ + s₂ + 1, starGraph (s₁ + s₂)⟩} := by
  dsimp only [starAssemblyAlgebra]
  rw [Quotient.lift₂_mk]
  have heq :
      (⟨finGraphEdgeCount ⟨s₁ + 1, starGraph s₁⟩ + finGraphEdgeCount ⟨s₂ + 1, starGraph s₂⟩ + 1,
        starGraph (finGraphEdgeCount ⟨s₁ + 1, starGraph s₁⟩ +
          finGraphEdgeCount ⟨s₂ + 1, starGraph s₂⟩)⟩ : FinGraph) =
        ⟨s₁ + s₂ + 1, starGraph (s₁ + s₂)⟩ := by
    generalize h1 : finGraphEdgeCount ⟨s₁ + 1, starGraph s₁⟩ = e₁
    generalize h2 : finGraphEdgeCount ⟨s₂ + 1, starGraph s₂⟩ = e₂
    rw [starGraph_edgeCount] at h1
    rw [starGraph_edgeCount] at h2
    subst h1; subst h2; rfl
  rw [heq]

private lemma starAssemblyAlgebra_assemblyTree (T : AssemblyTree starAssemblyAlgebra)
    (hT : T.IsRealizable) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ^ T.depth ∧
      T.root = Quotient.mk graphIsoSetoid ⟨s + 1, starGraph s⟩ := by
  induction T with
  | leaf i => exact ⟨1, le_rfl, by simp, rfl⟩
  | node val T₁ T₂ ih₁ ih₂ =>
    rw [AssemblyTree.isRealizable_node] at hT
    obtain ⟨s₁, hs₁1, hs₁le, hr₁⟩ := ih₁ hT.2.1
    obtain ⟨s₂, hs₂1, hs₂le, hr₂⟩ := ih₂ hT.2.2
    have hz : val ∈ starAssemblyAlgebra.join T₁.root T₂.root := hT.1
    rw [hr₁, hr₂, starAssemblyAlgebra_join_mk, mem_singleton_iff] at hz
    refine ⟨s₁ + s₂, by omega, ?_, ?_⟩
    · simp only [AssemblyTree.depth_node, pow_succ']
      have h1 : s₁ ≤ 2 ^ max T₁.depth T₂.depth :=
        hs₁le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have h2 : s₂ ≤ 2 ^ max T₁.depth T₂.depth :=
        hs₂le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      omega
    · simpa [AssemblyTree.root_node] using hz

private lemma starAssemblyAlgebra_reachableSet_iff (C : GraphClass) (a : ℕ) :
    C ∈ reachableSet starAssemblyAlgebra a ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ^ a ∧
        C = Quotient.mk graphIsoSetoid ⟨s + 1, starGraph s⟩ := by
  constructor
  · intro hC
    rw [mem_reachableSet_iff] at hC
    obtain ⟨T, hTC, hTd⟩ := exists_assemblyTree_depth_eq_assemblyIndex hC.1
    have hTC' := (isAssemblyTreeFor_def _ _ _).mp hTC
    obtain ⟨s, hs1, hsle, hr⟩ := starAssemblyAlgebra_assemblyTree T hTC'.1
    refine ⟨s, hs1, hsle.trans (Nat.pow_le_pow_right (by decide) (hTd.trans_le hC.2)), ?_⟩
    rw [← hTC'.2, hr]
  · rintro ⟨s, hs1, hsle, rfl⟩
    induction a generalizing s with
    | zero =>
      have hs : s = 1 := by simp only [pow_zero] at hsle; omega
      subst hs
      rw [reachableSet_zero]
      exact (starAssemblyAlgebra.mem_blockSet_iff).mpr ⟨0, rfl⟩
    | succ a ih =>
      by_cases hhalf : s ≤ 2 ^ a
      · exact reachableSet_mono starAssemblyAlgebra (Nat.le_succ a) (ih s hs1 hhalf)
      · have hx : Quotient.mk graphIsoSetoid ⟨2 ^ a + 1, starGraph (2 ^ a)⟩ ∈
            reachableSet starAssemblyAlgebra a := ih (2 ^ a) Nat.one_le_two_pow le_rfl
        have hy : Quotient.mk graphIsoSetoid ⟨(s - 2 ^ a) + 1, starGraph (s - 2 ^ a)⟩ ∈
            reachableSet starAssemblyAlgebra a :=
          ih (s - 2 ^ a) (by omega) (by rw [pow_succ'] at hsle; omega)
        rw [mem_reachableSet_iff] at hx hy ⊢
        have hjoin : Quotient.mk graphIsoSetoid ⟨s + 1, starGraph s⟩ ∈
            starAssemblyAlgebra.join
              (Quotient.mk graphIsoSetoid ⟨2 ^ a + 1, starGraph (2 ^ a)⟩)
              (Quotient.mk graphIsoSetoid ⟨(s - 2 ^ a) + 1, starGraph (s - 2 ^ a)⟩) := by
          rw [starAssemblyAlgebra_join_mk, mem_singleton_iff, show 2 ^ a + (s - 2 ^ a) = s by omega]
        refine ⟨constructible_join hx.1 hy.1 hjoin, ?_⟩
        exact (assemblyIndex_join_le hx.1 hy.1 hjoin).trans (by omega)

private lemma starAssemblyAlgebra_reachableLayer_iff (C : GraphClass) (a : ℕ) :
    C ∈ reachableLayer starAssemblyAlgebra a ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ^ a ∧
        C = Quotient.mk graphIsoSetoid ⟨s + 1, starGraph s⟩ := by
  rw [reachableLayer_eq_reachableSet]
  exact starAssemblyAlgebra_reachableSet_iff C a

/-- Exact growth function `N(a) = 2 ^ a` of `starAssemblyAlgebra`. -/
theorem starAssemblyAlgebra_growthFunction (a : ℕ) :
    growthFunction starAssemblyAlgebra a = 2 ^ a := by
  rw [growthFunction_def, ← reachableLayer_eq_reachableSet]
  let f : Fin (2 ^ a) → GraphClass :=
    fun i ↦ Quotient.mk graphIsoSetoid ⟨(i.1 + 1) + 1, starGraph (i.1 + 1)⟩
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (by have := starGraph_iso_iff.mp (Quotient.exact hij); omega)
  have hrange : reachableLayer starAssemblyAlgebra a = Set.range f := by
    ext C; rw [starAssemblyAlgebra_reachableLayer_iff, mem_range]
    refine ⟨fun ⟨s, hs1, hsle, hC⟩ ↦ ⟨⟨s - 1, by omega⟩, ?_⟩,
      fun ⟨i, hC⟩ ↦ ⟨i.1 + 1, by omega, by omega, hC.symm⟩⟩
    dsimp only [f]
    rw [show s - 1 + 1 = s by omega]
    exact hC.symm
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every `a ≥ 1`, `growthFunction starAssemblyAlgebra a = 2^a` is strictly smaller than the
claimed product bound `m * ∏ ν(2^i + 1, 2^i + 1)`. -/
theorem witness2_star_lower_bound_fails (a : ℕ) (ha : 1 ≤ a) :
    growthFunction starAssemblyAlgebra a <
      starAssemblyAlgebra.blockSet.card *
        ∏ i ∈ Finset.range a, starAssemblyAlgebra.nu (2 ^ i + 1) (2 ^ i + 1) := by
  rw [starAssemblyAlgebra_growthFunction, starAssemblyAlgebra.card_blockSet, one_mul]
  have hprod : 2 ^ a < ∏ i ∈ Finset.range a, (2 ^ i + 1) * (2 ^ i + 1) := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hgt : 2 < (2 ^ k + 1) * (2 ^ k + 1) := by
        have : 2 ≤ 2 ^ k + 1 := Nat.succ_le_succ Nat.one_le_two_pow
        nlinarith
      exact Nat.mul_lt_mul_of_le_of_lt ih.le hgt (by positivity)
  simpa [starAssemblyAlgebra] using hprod

/-- Asymptotically, `log (growthFunction starAssemblyAlgebra a)` violates `a^2 * log 2 + C * a`. -/
theorem witness2_star_asymptotic_fails (C : ℝ) :
    ∃ a : ℕ, 0 < a ∧
      Real.log (growthFunction starAssemblyAlgebra a : ℝ) <
        (a : ℝ) ^ 2 * Real.log 2 + C * (a : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 - C / Real.log 2)
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  rw [starAssemblyAlgebra_growthFunction, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hk' : 1 - C / Real.log 2 < (k : ℝ) + 1 := by linarith
  have h1 : 1 < ((k + 1 : ℕ) : ℝ) + C / Real.log 2 := by push_cast; linarith
  have hmul := mul_lt_mul_of_pos_right h1 (mul_pos ha hlog2)
  nlinarith [mul_div_cancel₀ C hlog2.ne']

/-- Vertex-identification joining of `G₁` and `G₂` identifying `Sum.inr v` with `Sum.inl u`. -/
def vertexIdentify {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) : SimpleGraph { x : Fin n₁ ⊕ Fin n₂ // x ≠ Sum.inr v } where
  Adj x y := match x.1, y.1 with
    | Sum.inl a, Sum.inl b => G₁.Adj a b | Sum.inr a, Sum.inr b => G₂.Adj a b
    | Sum.inl a, Sum.inr b => a = u ∧ G₂.Adj v b | Sum.inr a, Sum.inl b => b = u ∧ G₂.Adj a v
  symm := ⟨fun x y h ↦ by
    rcases hx : x.1 with a | a <;> rcases hy : y.1 with b | b <;> simp only [hx, hy] at h ⊢
    · exact h.symm
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases hx : x.1 with a | a <;> simp only [hx] at h
    · exact G₁.loopless.irrefl a h
    · exact G₂.loopless.irrefl a h⟩

/-- All `4` labelled vertex-identifications of `K₂` with `K₂` are isomorphic to `P₃`. -/
theorem witness2_k2_vertex_identify_collapse (u v : Fin 2) :
    Nonempty (vertexIdentify (starGraph 1) (starGraph 1) u v ≃g starGraph 2) := by
  let u' : Fin 2 := 1 - u; let v' : Fin 2 := 1 - v
  have hu' : u' ≠ u := by fin_cases u <;> decide
  have hv' : v' ≠ v := by fin_cases v <;> decide
  let toF : { x : Fin 2 ⊕ Fin 2 // x ≠ Sum.inr v } → Fin 3 := fun x ↦
    match x.1 with | Sum.inl a => if a = u then 0 else 1 | Sum.inr _ => 2
  let invF : Fin 3 → { x : Fin 2 ⊕ Fin 2 // x ≠ Sum.inr v }
    | 0 => ⟨Sum.inl u, by simp⟩ | 1 => ⟨Sum.inl u', by simp⟩ | 2 => ⟨Sum.inr v', by simp [hv']⟩
  refine ⟨⟨⟨toF, invF, ?_, fun k ↦ by fin_cases k <;> simp [toF, invF, hu']⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩; rcases x with a | b
    · by_cases ha : a = u
      · subst ha; simp [toF, invF]
      · have : a = u' := by fin_cases u <;> fin_cases a <;> simp_all [u']
        subst this; simp [toF, invF, hu']
    · have : b = v' := by fin_cases v <;> fin_cases b <;> simp_all [v']
      subst this; simp [toF, invF]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases x with a | a <;> rcases y with b | b
    · fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;>
        simp [vertexIdentify, toF, starGraph]
    · have hb : b = v' := by fin_cases v <;> fin_cases b <;> simp_all [v']
      subst hb; fin_cases u <;> fin_cases v <;> fin_cases a <;>
        simp [vertexIdentify, toF, starGraph, v']
    · have ha : a = v' := by fin_cases v <;> fin_cases a <;> simp_all [v']
      subst ha; fin_cases u <;> fin_cases v <;> fin_cases b <;>
        simp [vertexIdentify, toF, starGraph, v']
    · have ha : a = v' := by fin_cases v <;> fin_cases a <;> simp_all [v']
      have hb : b = v' := by fin_cases v <;> fin_cases b <;> simp_all [v']
      subst ha; subst hb; simp [vertexIdentify, toF, starGraph]

/-- The doubling recurrence `n_i = 2 * n_{i-1} - 1` yields `n_i = 1` when `n₀ = 1` and
`n_i = 2^i + 1` when `n₀ = 2`. -/
theorem witness2_n0_recurrence :
    (∀ n : ℕ → ℕ, n 0 = 1 → (∀ i, n (i + 1) = 2 * n i - 1) → ∀ i, n i = 1) ∧
      (∀ n : ℕ → ℕ, n 0 = 2 → (∀ i, n (i + 1) = 2 * n i - 1) → ∀ i, n i = 2 ^ i + 1) := by
  refine ⟨fun n h0 hrec i ↦ ?_, fun n h0 hrec i ↦ ?_⟩
  · induction i with | zero => exact h0 | succ i ih => rw [hrec i, ih]
  · induction i with | zero => simpa using h0 | succ i ih => rw [hrec i, ih, pow_succ']; omega

end Witness2

/-! ### 3. Doubly-Exponential Growth Exponent Counterexamples -/

section Witness3

/-- Empirical doubly-exponential growth-rate sequence `(log (log N(a))) / a`. -/
noncomputable def rhoSeq (N : ℕ → ℕ) (a : ℕ) : ℝ :=
  Real.log (Real.log (N a : ℝ)) / (a : ℝ)

/-- Unfolded definition of `rhoSeq`. -/
lemma rhoSeq_def (N : ℕ → ℕ) (a : ℕ) :
    rhoSeq N a = Real.log (Real.log (N a : ℝ)) / (a : ℝ) := rfl

private lemma tendsto_log_nat_div_atTop :
    Filter.Tendsto (fun a : ℕ ↦ Real.log (a : ℝ) / (a : ℝ)) Filter.atTop (nhds 0) := by
  have hle : ∀ a : ℕ, 1 ≤ a → 0 ≤ Real.log (a : ℝ) / (a : ℝ) ∧
      Real.log (a : ℝ) / (a : ℝ) ≤ 2 / Real.sqrt (a : ℝ) := fun a ha ↦ by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    refine ⟨div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr ha)) ha_pos.le, ?_⟩
    have hs_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
    have hlog_sq : Real.log (a : ℝ) = 2 * Real.log (Real.sqrt (a : ℝ)) := by
      calc Real.log (a : ℝ) = Real.log (Real.sqrt (a : ℝ) ^ 2) := by rw [Real.sq_sqrt ha_pos.le]
        _ = 2 * Real.log (Real.sqrt (a : ℝ)) := by rw [Real.log_pow]; ring
    have hbound : Real.log (Real.sqrt (a : ℝ)) ≤ Real.sqrt (a : ℝ) :=
      (Real.log_le_sub_one_of_pos hs_pos).trans (sub_one_lt _).le
    rw [hlog_sq, div_le_div_iff₀ ha_pos hs_pos]
    nlinarith [Real.mul_self_sqrt ha_pos.le]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    (Filter.eventually_ge_atTop 1 |>.mono fun a ha ↦ (hle a ha).1)
    (Filter.eventually_ge_atTop 1 |>.mono fun a ha ↦ (hle a ha).2)

/-- For `starAssemblyAlgebra` (`N(a) = 2^a`), the growth exponent is `ρ = 0`, refuting `0 < ρ`. -/
theorem witness3_zero_growth_exponent :
    let N := growthFunction starAssemblyAlgebra
    (∀ a, 1 ≤ a → 2 ≤ N a ∧ 0 < Real.log (N a : ℝ)) ∧
      Filter.Tendsto (rhoSeq N) Filter.atTop (nhds 0) ∧
      Filter.limsup (rhoSeq N) Filter.atTop = 0 := by
  intro N
  have hN := starAssemblyAlgebra_growthFunction
  have hpos : ∀ a, 1 ≤ a → 2 ≤ N a ∧ 0 < Real.log (N a : ℝ) := fun a ha ↦ by
    dsimp only [N]; rw [hN a]; refine ⟨Nat.le_self_pow (by omega) 2, Real.log_pos ?_⟩
    exact_mod_cast (Nat.one_lt_two_pow (by omega : a ≠ 0))
  have htend : Filter.Tendsto (rhoSeq N) Filter.atTop (nhds 0) := by
    have hev : ∀ᶠ a : ℕ in Filter.atTop,
        rhoSeq N a = Real.log (a : ℝ) / (a : ℝ) + Real.log (Real.log 2) / (a : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      dsimp only [N]
      rw [rhoSeq_def, hN a, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        Real.log_mul (Nat.cast_pos.mpr ha).ne' (Real.log_pos one_lt_two).ne', add_div]
    have hsum := tendsto_log_nat_div_atTop.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun a : ℕ ↦ Real.log (Real.log 2) / (a : ℝ)) Filter.atTop (nhds 0))
    rw [add_zero] at hsum; exact hsum.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨hpos, htend, htend.limsup_eq⟩

/-- Target sub-doubly-exponential growth sequence `N₂(a) = ⌈exp(2^a / (a + 1))⌉`. -/
noncomputable def subDoublyExpTarget (a : ℕ) : ℕ :=
  Nat.ceil (Real.exp ((2 : ℝ) ^ a / ((a : ℝ) + 1)))

/-- Per-depth fiber multiplicity `delta d` summing to `subDoublyExpTarget a` for all `a ≥ 1`. -/
noncomputable def subDoublyExpDelta : ℕ → ℕ
  | 0 => 1
  | 1 => subDoublyExpTarget 1 - 1
  | d + 2 => subDoublyExpTarget (d + 2) - subDoublyExpTarget (d + 1)

private lemma exp_four_thirds_gt_three : (3 : ℝ) < Real.exp (4 / 3) := by
  have h13 : (4 / 3 : ℝ) < Real.exp (1 / 3) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 3 : ℝ) ≠ 0)]
  have hpow : (3 : ℝ) < Real.exp (1 / 3) ^ 4 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ h13 (by norm_num) (by decide))
  rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (1 / 3 : ℝ) = 4 / 3 by norm_num] at hpow

private lemma subDoublyExpTarget_one_eq_three : subDoublyExpTarget 1 = 3 := by
  have hlo : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hhi : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : ((2 : ℝ) ^ (1 : ℕ) / ((1 : ℝ) + 1)) = 1 := by norm_num
  have hgt : 2 < subDoublyExpTarget 1 := by
    rw [subDoublyExpTarget, Nat.cast_one, h1]
    exact Nat.lt_ceil.mpr (by simpa using hlo)
  have hle : subDoublyExpTarget 1 ≤ 3 := by
    rw [subDoublyExpTarget, Nat.cast_one, h1]
    exact Nat.ceil_le.mpr (by simpa using hhi.le)
  omega

private lemma subDoublyExpTarget_two_ge_four : 4 ≤ subDoublyExpTarget 2 := by
  have h1 : ((2 : ℝ) ^ (2 : ℕ) / ((2 : ℝ) + 1)) = 4 / 3 := by norm_num
  have hgt : (3 : ℝ) < (subDoublyExpTarget 2 : ℝ) := by
    calc (3 : ℝ) < Real.exp (4 / 3) := exp_four_thirds_gt_three
      _ = Real.exp ((2 : ℝ) ^ (2 : ℕ) / ((2 : ℝ) + 1)) := by rw [h1]
      _ ≤ (subDoublyExpTarget 2 : ℝ) := Nat.le_ceil _
  exact_mod_cast hgt

private lemma two_thirds_le_target_step {a : ℕ} (ha : 2 ≤ a) :
    (2 : ℝ) ^ a / ((a : ℝ) + 1) + 2 / 3 ≤ (2 : ℝ) ^ (a + 1) / (((a + 1 : ℕ) : ℝ) + 1) := by
  have h2a : a + 2 ≤ 2 ^ a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ']; omega
  have hnat : 2 * (a + 1) * (a + 2) ≤ 3 * a * 2 ^ a := by nlinarith
  have hreal : (2 : ℝ) * ((a : ℝ) + 1) * ((a : ℝ) + 2) ≤ 3 * (a : ℝ) * (2 : ℝ) ^ a := by
    exact_mod_cast hnat
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  rw [← sub_nonneg, show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by push_cast; ring]
  have hdiff : (2 : ℝ) ^ (a + 1) / ((a : ℝ) + 1 + 1) - ((2 : ℝ) ^ a / ((a : ℝ) + 1) + 2 / 3) =
      (3 * (a : ℝ) * (2 : ℝ) ^ a - 2 * ((a : ℝ) + 1) * ((a : ℝ) + 2)) /
        (3 * ((a : ℝ) + 1) * ((a : ℝ) + 2)) := by
    rw [pow_succ']; field_simp; ring
  rw [hdiff]
  exact div_nonneg (by linarith) (by positivity)

private lemma four_thirds_le_target_arg {a : ℕ} (ha : 2 ≤ a) :
    4 / 3 ≤ (2 : ℝ) ^ a / ((a : ℝ) + 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep := two_thirds_le_target_step hk
    linarith

private lemma subDoublyExpTarget_add_two_le_succ {a : ℕ} (ha : 2 ≤ a) :
    subDoublyExpTarget a + 2 ≤ subDoublyExpTarget (a + 1) := by
  let f : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k / ((k : ℝ) + 1)
  have hexp_gt3 : (3 : ℝ) < Real.exp (f a) :=
    lt_of_lt_of_le exp_four_thirds_gt_three (Real.exp_le_exp.mpr (four_thirds_le_target_arg ha))
  have hexp23 : (5 / 3 : ℝ) < Real.exp (2 / 3) := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hstep : f a + 2 / 3 ≤ f (a + 1) := two_thirds_le_target_step ha
  have hceil_lt : (subDoublyExpTarget a : ℝ) < Real.exp (f a) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hexp_prod : Real.exp (f a) * (5 / 3) < Real.exp (f (a + 1)) := by
    calc Real.exp (f a) * (5 / 3)
        < Real.exp (f a) * Real.exp (2 / 3) :=
          mul_lt_mul_of_pos_left hexp23 (Real.exp_pos _)
      _ = Real.exp (f a + 2 / 3) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (f (a + 1)) := Real.exp_le_exp.mpr hstep
  have hlt_real : (subDoublyExpTarget a : ℝ) + 1 < (subDoublyExpTarget (a + 1) : ℝ) := by
    calc (subDoublyExpTarget a : ℝ) + 1
        < Real.exp (f a) + 2 := by linarith
      _ < Real.exp (f a) * (5 / 3) := by linarith
      _ < Real.exp (f (a + 1)) := hexp_prod
      _ ≤ (subDoublyExpTarget (a + 1) : ℝ) := Nat.le_ceil _
  exact_mod_cast hlt_real

private lemma subDoublyExpDelta_add_two (d : ℕ) :
    subDoublyExpDelta (d + 2) = subDoublyExpTarget (d + 2) - subDoublyExpTarget (d + 1) := rfl

private lemma one_le_subDoublyExpDelta (d : ℕ) : 1 ≤ subDoublyExpDelta d := by
  rcases d with _ | _ | _ | k
  · simp [subDoublyExpDelta]
  · simp [subDoublyExpDelta, subDoublyExpTarget_one_eq_three]
  · simp [subDoublyExpDelta, subDoublyExpTarget_one_eq_three]
    have := subDoublyExpTarget_two_ge_four; omega
  · have h := subDoublyExpTarget_add_two_le_succ (by omega : 2 ≤ k + 2)
    rw [show k + 3 = (k + 1) + 2 by omega, subDoublyExpDelta_add_two,
      show (k + 1) + 2 = k + 2 + 1 by omega, show (k + 1) + 1 = k + 2 by omega]
    omega

private lemma sum_subDoublyExpDelta {a : ℕ} (ha : 1 ≤ a) :
    ∑ d ∈ Finset.range (a + 1), subDoublyExpDelta d = subDoublyExpTarget a := by
  induction a, ha using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ, subDoublyExpDelta, subDoublyExpTarget_one_eq_three]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp [subDoublyExpDelta, subDoublyExpTarget_one_eq_three]
      have := subDoublyExpTarget_two_ge_four; omega
    · have hstep := subDoublyExpTarget_add_two_le_succ hgt
      rw [show k + 1 = (k - 1) + 2 by omega, subDoublyExpDelta_add_two,
        show (k - 1) + 2 = k + 1 by omega, show (k - 1) + 1 = k by omega]
      omega

/-- Genuine assembly algebra on `ℕ × ℕ` with one block `(1, 0)` whose growth function matches
`subDoublyExpTarget a = ⌈exp(2^a / (a + 1))⌉` for all `a ≥ 1`. -/
noncomputable def subDoublyExpAlgebra : AssemblyAlgebra 1 (ℕ × ℕ) where
  blocks := ⟨fun _ ↦ (1, 0), fun i j _ ↦ Subsingleton.elim i j⟩
  join x y :=
    let _ := Classical.propDecidable (∃ d : ℕ, x.1 = 2 ^ d ∧ y.1 = 2 ^ d)
    if ∃ d : ℕ, x.1 = 2 ^ d ∧ y.1 = 2 ^ d then
      {p : ℕ × ℕ | p.1 = x.1 + y.1 ∧ p.2 < subDoublyExpDelta (Nat.log 2 x.1 + 1)}
    else ∅
  nu _ _ := 1
  n0 := 1

private lemma mem_subDoublyExpAlgebra_join {x y z : ℕ × ℕ} :
    z ∈ subDoublyExpAlgebra.join x y ↔
      (∃ d : ℕ, x.1 = 2 ^ d ∧ y.1 = 2 ^ d) ∧
        z.1 = x.1 + y.1 ∧ z.2 < subDoublyExpDelta (Nat.log 2 x.1 + 1) := by
  simp only [subDoublyExpAlgebra]
  split_ifs with hxy
  · exact ⟨fun hz ↦ ⟨hxy, hz⟩, fun hz ↦ hz.2⟩
  · simp [hxy]

/-- The first-coordinate projection `p ↦ (fun _ ↦ p.1)` is a composition morphism for
`subDoublyExpAlgebra`. -/
theorem isCompositionMorphism_subDoublyExpAlgebra :
    IsCompositionMorphism subDoublyExpAlgebra (fun p _ ↦ p.1) := by
  refine ⟨fun i ↦ ?_, fun x y z hz ↦ ?_⟩
  · ext j; fin_cases i; fin_cases j; rfl
  · rw [mem_subDoublyExpAlgebra_join] at hz
    ext j; exact hz.2.1

private lemma subDoublyExpAlgebra_assemblyTree (T : AssemblyTree subDoublyExpAlgebra)
    (hT : T.IsRealizable) :
    ∃ d ≤ T.depth, T.root.1 = 2 ^ d ∧ T.root.2 < subDoublyExpDelta d := by
  induction T with
  | leaf i => exact ⟨0, le_rfl, rfl, one_le_subDoublyExpDelta 0⟩
  | node val T₁ T₂ ih₁ ih₂ =>
    rw [AssemblyTree.isRealizable_node] at hT
    obtain ⟨d₁, hd₁, h11, _⟩ := ih₁ hT.2.1
    obtain ⟨d₂, hd₂, h21, _⟩ := ih₂ hT.2.2
    have hz := mem_subDoublyExpAlgebra_join.mp hT.1
    obtain ⟨d, hx1, hy1⟩ := hz.1
    have hd_eq : d₁ = d := Nat.pow_right_injective (by decide) (h11.symm.trans hx1)
    refine ⟨d + 1, ?_, ?_, ?_⟩
    · simp only [AssemblyTree.depth_node]; omega
    · rw [AssemblyTree.root_node, hz.2.1, hx1, hy1, ← two_mul, ← pow_succ']
    · have hlog : Nat.log 2 T₁.root.1 = d := by rw [hx1, Nat.log_pow (by decide : 1 < 2)]
      simpa [AssemblyTree.root_node, hlog] using hz.2.2

private lemma subDoublyExpAlgebra_reachableSet (a : ℕ) :
    reachableSet subDoublyExpAlgebra a =
      {p : ℕ × ℕ | ∃ d ≤ a, p.1 = 2 ^ d ∧ p.2 < subDoublyExpDelta d} := by
  ext p
  rw [mem_reachableSet_iff]
  constructor
  · rintro ⟨hc, hle⟩
    obtain ⟨T, hTp, hTd⟩ := exists_assemblyTree_depth_eq_assemblyIndex hc
    have hTp' := (isAssemblyTreeFor_def _ _ _).mp hTp
    obtain ⟨d, hd, hp1, hp2⟩ := subDoublyExpAlgebra_assemblyTree T hTp'.1
    exact ⟨d, hd.trans (hTd.trans_le hle), hTp'.2 ▸ hp1, hTp'.2 ▸ hp2⟩
  · rintro ⟨d, hd, hp1, hp2⟩
    induction a generalizing p d with
    | zero =>
      have hd0 : d = 0 := by omega
      subst hd0
      have hp20 : p.2 = 0 := by simp [subDoublyExpDelta] at hp2; omega
      have hpeq : p = (1, 0) := Prod.ext hp1 hp20
      subst hpeq
      exact ⟨constructible_block subDoublyExpAlgebra 0,
        (assemblyIndex_block subDoublyExpAlgebra 0).le⟩
    | succ a ih =>
      by_cases hda : d ≤ a
      · have hprev := ih p d hda hp1 hp2
        exact ⟨hprev.1, hprev.2.trans (Nat.le_succ a)⟩
      · have hd_eq : d = a + 1 := by omega
        subst hd_eq
        have hx := ih (2 ^ a, 0) a le_rfl rfl (one_le_subDoublyExpDelta a)
        have hjoin : p ∈ subDoublyExpAlgebra.join (2 ^ a, 0) (2 ^ a, 0) := by
          simp only [subDoublyExpAlgebra]
          split_ifs with hxy
          · refine ⟨?_, ?_⟩
            · rw [hp1, pow_succ', two_mul]
            · rw [Nat.log_pow (by decide : 1 < 2)]; exact hp2
          · exact absurd ⟨a, rfl, rfl⟩ hxy
        exact ⟨constructible_join hx.1 hx.1 hjoin,
          (assemblyIndex_join_le hx.1 hx.1 hjoin).trans (by omega)⟩

/-- Exact growth function of `subDoublyExpAlgebra` for all `a ≥ 1`. -/
theorem subDoublyExpAlgebra_growthFunction {a : ℕ} (ha : 1 ≤ a) :
    growthFunction subDoublyExpAlgebra a = subDoublyExpTarget a := by
  rw [growthFunction_def, subDoublyExpAlgebra_reachableSet]
  let T : Finset (Σ _d : ℕ, ℕ) :=
    (Finset.range (a + 1)).sigma fun d ↦ Finset.range (subDoublyExpDelta d)
  let g : (Σ _d : ℕ, ℕ) → ℕ × ℕ := fun q ↦ (2 ^ q.1, q.2)
  have hginj : Function.Injective g := by
    intro ⟨d₁, j₁⟩ ⟨d₂, j₂⟩ h
    simp only [g, Prod.mk.injEq] at h
    have hd : d₁ = d₂ := Nat.pow_right_injective (by decide) h.1
    subst hd; exact congrArg (Sigma.mk d₁) h.2
  have hset : {p : ℕ × ℕ | ∃ d ≤ a, p.1 = 2 ^ d ∧ p.2 < subDoublyExpDelta d} =
      ((T.map ⟨g, hginj⟩ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext p
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_range, Function.Embedding.coeFn_mk, T, g]
    constructor
    · rintro ⟨d, hd, hp1, hp2⟩
      exact ⟨⟨d, p.2⟩, ⟨Nat.lt_succ_of_le hd, hp2⟩, Prod.ext hp1.symm rfl⟩
    · rintro ⟨⟨d, j⟩, ⟨hd, hj⟩, rfl⟩
      exact ⟨d, Nat.lt_succ_iff.mp hd, rfl, hj⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma]
  simp only [Finset.card_range]
  exact sum_subDoublyExpDelta ha

/-- `growthFunction subDoublyExpAlgebra` has `ρ = log 2` yet is strictly sub-doubly-exponential. -/
theorem witness3_sub_doubly_exponential_log2 :
    let N := growthFunction subDoublyExpAlgebra
    (∀ a, 1 ≤ a → 2 ≤ N a ∧ 0 < Real.log (N a : ℝ)) ∧
      Filter.Tendsto (rhoSeq N) Filter.atTop (nhds (Real.log 2)) ∧
      Filter.limsup (rhoSeq N) Filter.atTop = Real.log 2 ∧
      Filter.Tendsto (fun a : ℕ ↦ Real.log (N a : ℝ) / (2 : ℝ) ^ a) Filter.atTop (nhds 0) ∧
      (∀ c : ℝ, 0 < c → ∀ᶠ a : ℕ in Filter.atTop, (N a : ℝ) < Real.exp (c * (2 : ℝ) ^ a)) := by
  intro N
  have hN_eq : ∀ a : ℕ, 1 ≤ a → N a = subDoublyExpTarget a := fun _ ha ↦
    subDoublyExpAlgebra_growthFunction ha
  have h1 : ∀ a, 1 ≤ a → 2 ≤ subDoublyExpTarget a ∧ 0 < Real.log (subDoublyExpTarget a : ℝ) :=
    fun a _ ↦ by
      have hexp : 1 < Real.exp ((2 : ℝ) ^ a / ((a : ℝ) + 1)) :=
        Real.one_lt_exp_iff.mpr (by positivity)
      have hceil : 2 ≤ subDoublyExpTarget a :=
        Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hexp))
      exact ⟨hceil, Real.log_pos (by exact_mod_cast (by omega : 1 < subDoublyExpTarget a))⟩
  have hsand : ∀ a : ℕ, 2 ≤ a →
      (2 : ℝ) ^ a / ((a : ℝ) + 1) ≤ Real.log (subDoublyExpTarget a : ℝ) ∧
        Real.log (subDoublyExpTarget a : ℝ) ≤ 2 * ((2 : ℝ) ^ a / ((a : ℝ) + 1)) := fun a ha ↦ by
    have hpow : a + 1 ≤ 2 ^ a := by
      induction a with | zero => omega | succ k ih =>
        by_cases hk : k ≤ 1
        · interval_cases k <;> omega
        · have := ih (by omega); rw [pow_succ']; omega
    have harg_ge : (1 : ℝ) ≤ (2 : ℝ) ^ a / ((a : ℝ) + 1) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hpow)
    have hlo_val : Real.exp ((2 : ℝ) ^ a / ((a : ℝ) + 1)) ≤ (subDoublyExpTarget a : ℝ) :=
      Nat.le_ceil _
    have hceil_lt : (subDoublyExpTarget a : ℝ) < Real.exp ((2 : ℝ) ^ a / ((a : ℝ) + 1)) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hhi_val : (subDoublyExpTarget a : ℝ) ≤
        2 * Real.exp ((2 : ℝ) ^ a / ((a : ℝ) + 1)) := by
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) ^ a / ((a : ℝ) + 1)) :=
        Real.one_le_exp (by positivity)
      linarith
    have hlo : (2 : ℝ) ^ a / ((a : ℝ) + 1) ≤ Real.log (subDoublyExpTarget a : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo_val
    have hNpos : (0 : ℝ) < (subDoublyExpTarget a : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlo_val
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine ⟨hlo, ?_⟩
    calc Real.log (subDoublyExpTarget a : ℝ)
        ≤ Real.log (2 * Real.exp ((2 : ℝ) ^ a / ((a : ℝ) + 1))) :=
          Real.log_le_log hNpos hhi_val
      _ = Real.log 2 + (2 : ℝ) ^ a / ((a : ℝ) + 1) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ 2 * ((2 : ℝ) ^ a / ((a : ℝ) + 1)) := by linarith
  let lower : ℕ → ℝ := fun a ↦ Real.log ((2 : ℝ) ^ a / ((a : ℝ) + 1)) / (a : ℝ)
  have hlow_tend : Filter.Tendsto lower Filter.atTop (nhds (Real.log 2)) := by
    have hev : ∀ᶠ a : ℕ in Filter.atTop,
        lower a = Real.log 2 - Real.log ((a : ℝ) + 1) / (a : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      simp only [lower]; rw [Real.log_div (by positivity) (by positivity), Real.log_pow, sub_div,
        mul_div_cancel_left₀ _ (Nat.cast_pos.mpr ha).ne']
    have hlog1 : Filter.Tendsto (fun a : ℕ ↦ Real.log ((a : ℝ) + 1) / (a : ℝ))
        Filter.atTop (nhds 0) := by
      have hstep : ∀ᶠ a : ℕ in Filter.atTop, Real.log ((a : ℝ) + 1) / (a : ℝ) =
          (Real.log ((a + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) * (((a : ℝ) + 1) / (a : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with a ha
        have : (0 : ℝ) < a := Nat.cast_pos.mpr ha; push_cast; field_simp
      have hratio : Filter.Tendsto (fun a : ℕ ↦ ((a : ℝ) + 1) / (a : ℝ))
          Filter.atTop (nhds 1) := by
        have hinv := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at hinv
        refine hinv.congr' (Filter.eventually_ge_atTop 1 |>.mono fun a ha ↦ ?_)
        have : (0 : ℝ) < a := Nat.cast_pos.mpr ha; field_simp
      have hmul := (tendsto_log_nat_div_atTop.comp (Filter.tendsto_add_atTop_nat 1)).mul hratio
      rw [zero_mul] at hmul; exact hmul.congr' (hstep.mono fun _ h ↦ h.symm)
    have hsub := tendsto_const_nhds (x := Real.log 2) |>.sub hlog1
    rw [sub_zero] at hsub; exact hsub.congr' (hev.mono fun _ h ↦ h.symm)
  have hupp_tend : Filter.Tendsto (fun a : ℕ ↦ Real.log 2 / (a : ℝ) + lower a)
      Filter.atTop (nhds (Real.log 2)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hlow_tend
  have htend_target :
      Filter.Tendsto (rhoSeq subDoublyExpTarget) Filter.atTop (nhds (Real.log 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hupp_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with a ha
      rw [rhoSeq_def]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (hsand a ha).1)
        (Nat.cast_nonneg a)
    · filter_upwards [Filter.eventually_ge_atTop 2] with a ha
      have hle_log : Real.log (Real.log (subDoublyExpTarget a : ℝ)) ≤
          Real.log 2 + Real.log ((2 : ℝ) ^ a / ((a : ℝ) + 1)) := by
        rw [← Real.log_mul (by norm_num) (by positivity : ((2 : ℝ) ^ a / ((a : ℝ) + 1)) ≠ 0)]
        exact Real.log_le_log (h1 a (by omega)).2 (hsand a ha).2
      rw [rhoSeq_def]
      simpa [lower, add_div] using div_le_div_of_nonneg_right hle_log (Nat.cast_nonneg a)
  have htend_log2 : Filter.Tendsto (rhoSeq N) Filter.atTop (nhds (Real.log 2)) :=
    htend_target.congr' ((Filter.eventually_ge_atTop 1).mono fun a ha ↦ by
      simp [rhoSeq_def, hN_eq a ha])
  have htend_sub : Filter.Tendsto (fun a : ℕ ↦ Real.log (N a : ℝ) / (2 : ℝ) ^ a)
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun a : ℕ ↦ 2 / ((a : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      rw [hN_eq a ha]; exact div_nonneg (h1 a ha).2.le (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 2] with a ha
      rw [hN_eq a (by omega)]
      have h2a : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
      calc Real.log (subDoublyExpTarget a : ℝ) / (2 : ℝ) ^ a
          ≤ (2 * ((2 : ℝ) ^ a / ((a : ℝ) + 1))) / (2 : ℝ) ^ a :=
            div_le_div_of_nonneg_right (hsand a ha).2 h2a.le
        _ = 2 / ((a : ℝ) + 1) := by field_simp
  refine ⟨fun a ha ↦ hN_eq a ha ▸ h1 a ha, htend_log2, htend_log2.limsup_eq, htend_sub,
    fun c hc ↦ ?_⟩
  filter_upwards [(htend_sub.eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)]
    with a ⟨hdiv, ha⟩
  have hpos : 2 ≤ N a := (hN_eq a ha ▸ h1 a ha).1
  have hNpos : (0 : ℝ) < (N a : ℝ) := by exact_mod_cast (by omega : 0 < N a)
  exact (Real.log_lt_iff_lt_exp hNpos).mp ((div_lt_iff₀ (by positivity)).mp hdiv)

end Witness3


end Papers.arxiv_2606_21363
