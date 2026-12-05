module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathys Rennela, "Quasilinear Equivalence Checking for Detector Error Models", arXiv:2606.14677 (v1),
https://arxiv.org/abs/2606.14677. Original paper copyright (c) 2026 Mathys Rennela, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_14677.Completeness
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Observable-Coherence Classes, Factorization, and Generalised Soundness

Formalization of the second half of Section 5 of Mathys Rennela, *Quasilinear Equivalence Checking
for Detector Error Models* (`arXiv:2606.14677v1`), establishing:

- Bipartite observable-scope graph `scopeObservableGraph`, connected components `coherenceClass`,
  class observables `classObservables`, class targets `classTargets`, and marginal distributions
  `obsMarginal` and `targetMarginal`.
- `obsMarginal_factors_over_coherenceClasses`: factorization of observable marginals across distinct
  coherence classes.
- `jointDist_factors_over_coherenceClasses`: factorization of joint target distributions across
  distinct
  coherence classes for detector-separated terms.
- `Papers.arxiv_2606_14677.generalised_soundness`:
  soundness of scope-local equivalence for detector-separated terms with matching
  observable-coherence classes.

## Main declarations

- `Papers.arxiv_2606_14677.scopeObservableGraph`,
  `Papers.arxiv_2606_14677.scopeObservableGraph_adj_inl_inr`,
  `Papers.arxiv_2606_14677.scopeObservableGraph_adj_inr_inl`,
  `Papers.arxiv_2606_14677.scopeObservableGraph_adj_inl_inl`,
  `Papers.arxiv_2606_14677.scopeObservableGraph_adj_inr_inr`.
- `Papers.arxiv_2606_14677.coherenceClass`, `Papers.arxiv_2606_14677.coherenceClass_def`,
  `Papers.arxiv_2606_14677.classObservables`, `Papers.arxiv_2606_14677.classObservables_def`,
  `Papers.arxiv_2606_14677.mem_classObservables_iff`,
  `Papers.arxiv_2606_14677.classTargets`, `Papers.arxiv_2606_14677.classTargets_def`,
  `Papers.arxiv_2606_14677.mem_classTargets_iff`,
  `Papers.arxiv_2606_14677.disjoint_classObservables_of_ne`,
  `Papers.arxiv_2606_14677.disjoint_classTargets_of_ne`.
- `Papers.arxiv_2606_14677.restrictObsHom`, `Papers.arxiv_2606_14677.restrictTargetHom`,
  `Papers.arxiv_2606_14677.obsMarginal`, `Papers.arxiv_2606_14677.obsMarginal_def`,
  `Papers.arxiv_2606_14677.targetMarginal`, `Papers.arxiv_2606_14677.targetMarginal_def`,
  `Papers.arxiv_2606_14677.obsMarginal_factors_over_coherenceClasses`,
  `Papers.arxiv_2606_14677.jointDist_factors_over_coherenceClasses`,
  `Papers.arxiv_2606_14677.generalised_soundness`.

## Source correspondence

`arXiv:2606.14677v1` Section 5:

- `\label{lem:marginal-factorization}`: `scopeObservableGraph`, `coherenceClass`,
  `classObservables`, `obsMarginal`, `obsMarginal_factors_over_coherenceClasses`.
- `\label{lem:joint-factorization}`: `classTargets`, `targetMarginal`,
  `jointDist_factors_over_coherenceClasses`.
- `\label{thm:generalised-soundness}`: `generalised_soundness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14677

/-! ### 1. Observable-Coherence Classes -/

section CoherenceDefs

variable {D O : Type*} [DecidableEq D] [DecidableEq O]

/-- Bipartite observable-scope graph of `t` on `O ⊕ ScopePos t`, connecting observable `j` to
scope position `p` iff `j ∈ t.scopeObsAt p.1`. -/
def scopeObservableGraph (t : DemTerm D O) : SimpleGraph (O ⊕ ScopePos t) where
  Adj u v := match u, v with
    | Sum.inl j, Sum.inr p => j ∈ t.scopeObsAt p.1
    | Sum.inr p, Sum.inl j => j ∈ t.scopeObsAt p.1
    | _, _ => False
  symm := ⟨fun {u v} h ↦ by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

@[simp]
theorem scopeObservableGraph_adj_inl_inr (t : DemTerm D O) (j : O) (p : ScopePos t) :
    (scopeObservableGraph t).Adj (Sum.inl j) (Sum.inr p) ↔ j ∈ t.scopeObsAt p.1 := Iff.rfl

@[simp]
theorem scopeObservableGraph_adj_inr_inl (t : DemTerm D O) (p : ScopePos t) (j : O) :
    (scopeObservableGraph t).Adj (Sum.inr p) (Sum.inl j) ↔ j ∈ t.scopeObsAt p.1 := Iff.rfl

@[simp]
theorem scopeObservableGraph_adj_inl_inl (t : DemTerm D O) (j₁ j₂ : O) :
    ¬ (scopeObservableGraph t).Adj (Sum.inl j₁) (Sum.inl j₂) := id

@[simp]
theorem scopeObservableGraph_adj_inr_inr (t : DemTerm D O) (p₁ p₂ : ScopePos t) :
    ¬ (scopeObservableGraph t).Adj (Sum.inr p₁) (Sum.inr p₂) := id

/-- Observable-coherence class of a scope position `p` in `t`, defined as its connected component
in `scopeObservableGraph t`. -/
def coherenceClass (t : DemTerm D O) (p : ScopePos t) :
    (scopeObservableGraph t).ConnectedComponent :=
  (scopeObservableGraph t).connectedComponentMk (Sum.inr p)

/-- Definitional unfolding lemma for `coherenceClass`. -/
theorem coherenceClass_def (t : DemTerm D O) (p : ScopePos t) :
    coherenceClass t p = (scopeObservableGraph t).connectedComponentMk (Sum.inr p) := rfl

/-- Set of observable indices belonging to observable-coherence class `C`. -/
def classObservables (t : DemTerm D O) (C : (scopeObservableGraph t).ConnectedComponent) : Set O :=
  { j : O | (scopeObservableGraph t).connectedComponentMk (Sum.inl j) = C }

/-- Definitional unfolding lemma for `classObservables`. -/
theorem classObservables_def (t : DemTerm D O) (C : (scopeObservableGraph t).ConnectedComponent) :
    classObservables t C =
      { j : O | (scopeObservableGraph t).connectedComponentMk (Sum.inl j) = C } := rfl

@[simp]
theorem mem_classObservables_iff (t : DemTerm D O)
    (C : (scopeObservableGraph t).ConnectedComponent) (j : O) :
    j ∈ classObservables t C ↔ (scopeObservableGraph t).connectedComponentMk (Sum.inl j) = C :=
  Iff.rfl

/-- Set of detector and observable targets appearing in scopes of `t` whose coherence class is
`C`. -/
def classTargets (t : DemTerm D O)
    (C : (scopeObservableGraph t).ConnectedComponent) : Set (D ⊕ O) :=
  { x : D ⊕ O | ∃ p : ScopePos t, coherenceClass t p = C ∧ x ∈ t.scopeTargetsAt p.1 }

/-- Definitional unfolding lemma for `classTargets`. -/
theorem classTargets_def (t : DemTerm D O) (C : (scopeObservableGraph t).ConnectedComponent) :
    classTargets t C =
      { x : D ⊕ O | ∃ p : ScopePos t, coherenceClass t p = C ∧ x ∈ t.scopeTargetsAt p.1 } := rfl

@[simp]
theorem mem_classTargets_iff (t : DemTerm D O)
    (C : (scopeObservableGraph t).ConnectedComponent) (x : D ⊕ O) :
    x ∈ classTargets t C ↔ ∃ p : ScopePos t, coherenceClass t p = C ∧ x ∈ t.scopeTargetsAt p.1 :=
  Iff.rfl

/-- Distinct observable-coherence classes have disjoint observable sets. -/
theorem disjoint_classObservables_of_ne (t : DemTerm D O)
    {C₁ C₂ : (scopeObservableGraph t).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (classObservables t C₁) (classObservables t C₂) := by
  rw [Set.disjoint_left]; intro j hj₁ hj₂; exact hne (hj₁.symm.trans hj₂)

/-- For a detector-separated term, distinct observable-coherence classes have disjoint target
sets. -/
theorem disjoint_classTargets_of_ne {t : DemTerm D O} (hdet : IsDetectorSeparated t)
    {C₁ C₂ : (scopeObservableGraph t).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (classTargets t C₁) (classTargets t C₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨p₁, hp₁, hx₁⟩ ⟨p₂, hp₂, hx₂⟩
  cases x with
  | inl i =>
    rw [← DemTerm.mem_scopeDetAt] at hx₁ hx₂
    exact hne (hp₁.symm.trans ((Subtype.ext (hdet p₁.1 p₂.1 i hx₁ hx₂)) ▸ hp₂))
  | inr j =>
    rw [← DemTerm.mem_scopeObsAt] at hx₁ hx₂
    have hadj : ∀ p : ScopePos t, j ∈ t.scopeObsAt p.1 →
        (scopeObservableGraph t).connectedComponentMk (Sum.inl j) = coherenceClass t p :=
      fun p h ↦ SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        ((scopeObservableGraph_adj_inl_inr t j p).mpr h)
    exact hne ((hadj p₁ hx₁).trans hp₁ |>.symm.trans ((hadj p₂ hx₂).trans hp₂))

end CoherenceDefs

/-! ### 2. Marginals, Factorization Lemmas, and Generalised Soundness -/

section MarginalsAndFactorization

/-- Additive homomorphism restricting a DEM configuration to the observable subset `S : Set O`. -/
noncomputable def restrictObsHom {D O : Type*} (S : Set O) :
    DemConfig D O →+ (O → ZMod 2) where
  toFun x o := by classical exact if o ∈ S then x.2 o else 0
  map_zero' := by ext o; simp
  map_add' x y := by ext o; simp only [Pi.add_apply, Prod.snd_add]; split_ifs <;> simp

/-- Additive homomorphism restricting a DEM configuration to the target subset `I : Set (D ⊕ O)`. -/
noncomputable def restrictTargetHom {D O : Type*} (I : Set (D ⊕ O)) :
    DemConfig D O →+ DemConfig D O where
  toFun x := by
    classical
    exact (fun d ↦ if Sum.inl d ∈ I then x.1 d else 0,
           fun o ↦ if Sum.inr o ∈ I then x.2 o else 0)
  map_zero' := by ext d <;> simp
  map_add' x y := by
    ext d
    · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
    · simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp

/-- Marginal probability distribution of `t.unroll` restricted to the observable subset
`S : Set O` (zeroing out observables outside `S`). -/
noncomputable def obsMarginal {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (S : Set O) : PMF (O → ZMod 2) :=
  (scopeDist t.unroll).map (restrictObsHom S)

/-- Definitional unfolding lemma for `obsMarginal`. -/
theorem obsMarginal_def {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (S : Set O) :
    obsMarginal t S = (scopeDist t.unroll).map (restrictObsHom S) := rfl

/-- Marginal probability distribution of `t.unroll` restricted to the target subset
`I : Set (D ⊕ O)` (zeroing out targets outside `I`). -/
noncomputable def targetMarginal {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (I : Set (D ⊕ O)) : PMF (DemConfig D O) :=
  (scopeDist t.unroll).map (restrictTargetHom I)

/-- Definitional unfolding lemma for `targetMarginal`. -/
theorem targetMarginal_def {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (I : Set (D ⊕ O)) :
    targetMarginal t I = (scopeDist t.unroll).map (restrictTargetHom I) := rfl

private lemma map_restrictObsHom_of_subset {D O : Type*} [DecidableEq D] [DecidableEq O]
    {S : Set O} {u : DemTerm D O} (hsub : (u.topLocalTargets.toRight : Set O) ⊆ S) :
    (scopeDist u).map (restrictObsHom S) = (scopeDist u).map (restrictObsHom Set.univ) := by
  refine map_addMonoidHom_scopeDist_eq_of_targetVec (restrictObsHom S)
    (restrictObsHom Set.univ) fun T hT ↦ ?_
  ext o; simp only [restrictObsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Set.mem_univ, ↓reduceIte]
  by_cases ho : Sum.inr o ∈ effectiveTargets T
  · simp [hsub (Finset.mem_coe.mpr
      (Finset.mem_toRight.mpr (hT (effectiveTargets_subset_toFinset T ho))))]
  · simp [ho]

private lemma map_restrictObsHom_of_disjoint {D O : Type*} [DecidableEq D] [DecidableEq O]
    {S : Set O} {u : DemTerm D O} (hdisj : Disjoint (u.topLocalTargets.toRight : Set O) S) :
    (scopeDist u).map (restrictObsHom S) = PMF.pure 0 := by
  have hzero : (scopeDist u).map (0 : DemConfig D O →+ (O → ZMod 2)) = PMF.pure 0 := by
    have h : (⇑(0 : DemConfig D O →+ (O → ZMod 2))) = Function.const _ 0 := rfl
    rw [h, PMF.map_const]
  rw [← hzero]
  refine map_addMonoidHom_scopeDist_eq_of_targetVec (restrictObsHom S) 0 fun T hT ↦ ?_
  ext o
  simp only [restrictObsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply,
    Pi.zero_apply, targetVec_snd]
  split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (fun h ↦ Set.disjoint_left.mp hdisj
    (Finset.mem_coe.mpr (Finset.mem_toRight.mpr (hT (effectiveTargets_subset_toFinset T h)))) h1)

private lemma map_restrictTargetHom_of_subset {D O : Type*} [DecidableEq D] [DecidableEq O]
    {I : Set (D ⊕ O)} {u : DemTerm D O} (hsub : (u.topLocalTargets : Set (D ⊕ O)) ⊆ I) :
    (scopeDist u).map (restrictTargetHom I) = scopeDist u := by
  have h := map_addMonoidHom_scopeDist_eq_of_targetVec (restrictTargetHom I)
    (AddMonoidHom.id _) (u := u) fun T hT ↦ by
      have hmem : ∀ z ∈ effectiveTargets T, z ∈ I :=
        fun z hz ↦ hsub (Finset.mem_coe.mpr (hT (effectiveTargets_subset_toFinset T hz)))
      ext x
      · simp only [restrictTargetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          AddMonoidHom.id_apply, targetVec_fst]
        by_cases h1 : Sum.inl x ∈ I <;> by_cases h2 : Sum.inl x ∈ effectiveTargets T <;>
          first | exact absurd (hmem _ h2) h1 | simp only [h1, h2, ↓reduceIte]
      · simp only [restrictTargetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          AddMonoidHom.id_apply, targetVec_snd]
        by_cases h1 : Sum.inr x ∈ I <;> by_cases h2 : Sum.inr x ∈ effectiveTargets T <;>
          first | exact absurd (hmem _ h2) h1 | simp only [h1, h2, ↓reduceIte]
  simpa only [AddMonoidHom.coe_id, PMF.map_id] using h

private lemma map_restrictTargetHom_of_disjoint {D O : Type*} [DecidableEq D] [DecidableEq O]
    {I : Set (D ⊕ O)} {u : DemTerm D O} (hdisj : Disjoint (u.topLocalTargets : Set (D ⊕ O)) I) :
    (scopeDist u).map (restrictTargetHom I) = PMF.pure 0 := by
  have hzero : (scopeDist u).map (0 : DemConfig D O →+ DemConfig D O) = PMF.pure 0 := by
    have h : (⇑(0 : DemConfig D O →+ DemConfig D O)) = Function.const _ 0 := rfl
    rw [h, PMF.map_const]
  rw [← hzero]
  refine map_addMonoidHom_scopeDist_eq_of_targetVec (restrictTargetHom I) 0 fun T hT ↦ ?_
  have hnot : ∀ z ∈ I, z ∉ effectiveTargets T := fun z hz h ↦
    Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (hT (effectiveTargets_subset_toFinset T h))) hz
  ext x
  · simp only [restrictTargetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.zero_apply, Prod.fst_zero, Pi.zero_apply, targetVec_fst]
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (hnot _ h1)
  · simp only [restrictTargetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.zero_apply, Prod.snd_zero, Pi.zero_apply, targetVec_snd]
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (hnot _ h1)

private lemma scopeObs_subset_classObservables {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (p : ScopePos t) :
    (t.scopeObsAt p.1 : Set O) ⊆ classObservables t (coherenceClass t p) := by
  intro j hj
  exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    ((scopeObservableGraph_adj_inl_inr t j p).mpr (Finset.mem_coe.mp hj))

private lemma scopeTargets_subset_classTargets {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) (p : ScopePos t) :
    (t.scopeTargetsAt p.1 : Set (D ⊕ O)) ⊆ classTargets t (coherenceClass t p) :=
  fun _ hx ↦ ⟨p, rfl, Finset.mem_coe.mp hx⟩

private lemma subtermAtScope_eq_some_of_scopePos {D O : Type*} (t : DemTerm D O)
    (p : ScopePos t) : ∃ u : DemTerm D O, t.subtermAtScope p.1 = some u :=
  Option.isSome_iff_exists.mp ((subtermAtScope_isSome_iff_hasPath t p.1).mpr p.2)

/-- Marginal observable factorization: for any DEM term `t` and distinct observable-coherence
classes `C₁ ≠ C₂`, the marginal observable distribution on
`classObservables t C₁ ∪ classObservables t C₂` factors as the XOR-convolution of the two class
marginals. -/
theorem obsMarginal_factors_over_coherenceClasses {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) {C₁ C₂ : (scopeObservableGraph t).ConnectedComponent} (hne : C₁ ≠ C₂) :
    obsMarginal t (classObservables t C₁ ∪ classObservables t C₂) =
      xorConv (obsMarginal t (classObservables t C₁)) (obsMarginal t (classObservables t C₂)) := by
  let S₁ := classObservables t C₁; let S₂ := classObservables t C₂
  simp only [obsMarginal_def, scopeDist_unroll_eq_xorConvFinset_scopePos t]
  simp_rw [map_addMonoidHom_xorConvFinset]
  rw [← xorConvFinset_distrib]
  refine xorConvFinset_congr fun p _ ↦ ?_
  obtain ⟨u, hu⟩ := subtermAtScope_eq_some_of_scopePos t p
  have hu_obs : u.topLocalTargets.toRight = t.scopeObsAt p.1 := by
    simp [DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def, hu]
  have hsub_class : (u.topLocalTargets.toRight : Set O) ⊆
      classObservables t (coherenceClass t p) := hu_obs ▸ scopeObs_subset_classObservables t p
  simp only [hu, Option.getD_some, map_addMonoidHom_xorConvPow]
  by_cases hp1 : coherenceClass t p = C₁
  · have hsub1 : (u.topLocalTargets.toRight : Set O) ⊆ S₁ := by
      dsimp only [S₁]; rw [← hp1]; exact hsub_class
    have hdisj2 : Disjoint (u.topLocalTargets.toRight : Set O) S₂ :=
      (disjoint_classObservables_of_ne t hne).mono_left hsub1
    rw [map_restrictObsHom_of_subset (hsub1.trans Set.subset_union_left),
      map_restrictObsHom_of_subset hsub1, map_restrictObsHom_of_disjoint hdisj2,
      xorConvPow_pure_zero, xorConv_pure_zero]
  · by_cases hp2 : coherenceClass t p = C₂
    · have hsub2 : (u.topLocalTargets.toRight : Set O) ⊆ S₂ := by
        dsimp only [S₂]; rw [← hp2]; exact hsub_class
      have hdisj1 : Disjoint (u.topLocalTargets.toRight : Set O) S₁ :=
        (disjoint_classObservables_of_ne t hne).symm.mono_left hsub2
      rw [map_restrictObsHom_of_subset (hsub2.trans Set.subset_union_right),
        map_restrictObsHom_of_disjoint hdisj1, map_restrictObsHom_of_subset hsub2,
        xorConvPow_pure_zero, pure_zero_xorConv]
    · have hdisj1 : Disjoint (u.topLocalTargets.toRight : Set O) S₁ :=
        (disjoint_classObservables_of_ne t hp1).mono_left hsub_class
      have hdisj2 : Disjoint (u.topLocalTargets.toRight : Set O) S₂ :=
        (disjoint_classObservables_of_ne t hp2).mono_left hsub_class
      rw [map_restrictObsHom_of_disjoint (Set.disjoint_union_right.mpr ⟨hdisj1, hdisj2⟩),
        map_restrictObsHom_of_disjoint hdisj1, map_restrictObsHom_of_disjoint hdisj2,
        xorConvPow_pure_zero, pure_zero_xorConv]

private lemma targetMarginal_union_of_aligned
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t : DemTerm D O) {I₁ I₂ : Set (D ⊕ O)} (hdisj : Disjoint I₁ I₂)
    (halign₁ : ∀ p : ScopePos t, (t.scopeTargetsAt p.1 : Set (D ⊕ O)) ⊆ I₁ ∨
      Disjoint (t.scopeTargetsAt p.1 : Set (D ⊕ O)) I₁)
    (halign₂ : ∀ p : ScopePos t, (t.scopeTargetsAt p.1 : Set (D ⊕ O)) ⊆ I₂ ∨
      Disjoint (t.scopeTargetsAt p.1 : Set (D ⊕ O)) I₂) :
    targetMarginal t (I₁ ∪ I₂) = xorConv (targetMarginal t I₁) (targetMarginal t I₂) := by
  simp only [targetMarginal_def, scopeDist_unroll_eq_xorConvFinset_scopePos t]
  simp_rw [map_addMonoidHom_xorConvFinset]
  rw [← xorConvFinset_distrib]
  refine xorConvFinset_congr fun p _ ↦ ?_
  obtain ⟨u, hu⟩ := subtermAtScope_eq_some_of_scopePos t p
  have hu_loc : u.topLocalTargets = t.scopeTargetsAt p.1 := by simp [DemTerm.scopeTargetsAt_def, hu]
  simp only [hu, Option.getD_some, map_addMonoidHom_xorConvPow]
  rcases halign₁ p with hsub1 | hdisj1
  · have hsub1' : (u.topLocalTargets : Set (D ⊕ O)) ⊆ I₁ := hu_loc ▸ hsub1
    have hdisj2' : Disjoint (u.topLocalTargets : Set (D ⊕ O)) I₂ := hdisj.mono_left hsub1'
    rw [map_restrictTargetHom_of_subset (hsub1'.trans Set.subset_union_left),
      map_restrictTargetHom_of_subset hsub1', map_restrictTargetHom_of_disjoint hdisj2',
      xorConvPow_pure_zero, xorConv_pure_zero]
  · have hdisj1' : Disjoint (u.topLocalTargets : Set (D ⊕ O)) I₁ := hu_loc ▸ hdisj1
    rcases halign₂ p with hsub2 | hdisj2
    · have hsub2' : (u.topLocalTargets : Set (D ⊕ O)) ⊆ I₂ := hu_loc ▸ hsub2
      rw [map_restrictTargetHom_of_subset (hsub2'.trans Set.subset_union_right),
        map_restrictTargetHom_of_disjoint hdisj1', map_restrictTargetHom_of_subset hsub2',
        xorConvPow_pure_zero, pure_zero_xorConv]
    · have hdisj2' : Disjoint (u.topLocalTargets : Set (D ⊕ O)) I₂ := hu_loc ▸ hdisj2
      rw [map_restrictTargetHom_of_disjoint (Set.disjoint_union_right.mpr ⟨hdisj1', hdisj2'⟩),
        map_restrictTargetHom_of_disjoint hdisj1', map_restrictTargetHom_of_disjoint hdisj2',
        xorConvPow_pure_zero, pure_zero_xorConv]

private lemma classTargets_aligned {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t : DemTerm D O} (hdet : IsDetectorSeparated t)
    (C : (scopeObservableGraph t).ConnectedComponent) (p : ScopePos t) :
    (t.scopeTargetsAt p.1 : Set (D ⊕ O)) ⊆ classTargets t C ∨
      Disjoint (t.scopeTargetsAt p.1 : Set (D ⊕ O)) (classTargets t C) := by
  by_cases hp : coherenceClass t p = C
  · exact Or.inl (hp ▸ scopeTargets_subset_classTargets t p)
  · exact Or.inr ((disjoint_classTargets_of_ne hdet hp).mono_left
      (scopeTargets_subset_classTargets t p))

private lemma biUnion_classTargets_aligned {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t : DemTerm D O} (hdet : IsDetectorSeparated t)
    (s : Finset (scopeObservableGraph t).ConnectedComponent) (p : ScopePos t) :
    (t.scopeTargetsAt p.1 : Set (D ⊕ O)) ⊆ (⋃ C ∈ s, classTargets t C) ∨
      Disjoint (t.scopeTargetsAt p.1 : Set (D ⊕ O)) (⋃ C ∈ s, classTargets t C) := by
  by_cases hp : coherenceClass t p ∈ s
  · exact Or.inl ((scopeTargets_subset_classTargets t p).trans (Set.subset_biUnion_of_mem hp))
  · refine Or.inr ?_
    have hdisj : Disjoint (classTargets t (coherenceClass t p)) (⋃ C ∈ s, classTargets t C) :=
      Set.disjoint_iUnion₂_right.mpr fun C hC ↦
        disjoint_classTargets_of_ne hdet (fun h ↦ hp (h ▸ hC))
    exact hdisj.mono_left (scopeTargets_subset_classTargets t p)

/-- Joint target factorization: for a detector-separated DEM term `t` and distinct
observable-coherence classes `C₁ ≠ C₂`, the joint target distribution on
`classTargets t C₁ ∪ classTargets t C₂` factors as the XOR-convolution of the two class target
marginals. -/
theorem jointDist_factors_over_coherenceClasses {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t : DemTerm D O} (hdet : IsDetectorSeparated t)
    {C₁ C₂ : (scopeObservableGraph t).ConnectedComponent} (hne : C₁ ≠ C₂) :
    targetMarginal t (classTargets t C₁ ∪ classTargets t C₂) =
      xorConv (targetMarginal t (classTargets t C₁)) (targetMarginal t (classTargets t C₂)) :=
  targetMarginal_union_of_aligned t (disjoint_classTargets_of_ne hdet hne)
    (classTargets_aligned hdet C₁) (classTargets_aligned hdet C₂)

private lemma targetMarginal_biUnion_classTargets {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t : DemTerm D O} (hdet : IsDetectorSeparated t)
    (s : Finset (scopeObservableGraph t).ConnectedComponent) :
    targetMarginal t (⋃ C ∈ s, classTargets t C) =
      xorConvFinset s (fun C ↦ targetMarginal t (classTargets t C)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, xorConvFinset_empty,
      targetMarginal_def, scopeDist_unroll_eq_xorConvFinset_scopePos]
    rw [map_addMonoidHom_xorConvFinset]
    refine xorConvFinset_eq_pure_zero fun p _ ↦ ?_
    obtain ⟨u, hu⟩ := subtermAtScope_eq_some_of_scopePos t p
    have hdisj0 : Disjoint (u.topLocalTargets : Set (D ⊕ O)) ∅ := Set.disjoint_empty _
    rw [hu, Option.getD_some, map_addMonoidHom_xorConvPow,
      map_restrictTargetHom_of_disjoint hdisj0, xorConvPow_pure_zero]
  | insert C₀ s hC₀ ih =>
    have hunion : (⋃ C ∈ insert C₀ s, classTargets t C) =
        classTargets t C₀ ∪ ⋃ C ∈ s, classTargets t C := by ext x; simp
    rw [hunion, xorConvFinset_insert hC₀, ← ih]
    have hdisj : Disjoint (classTargets t C₀) (⋃ C ∈ s, classTargets t C) :=
      Set.disjoint_iUnion₂_right.mpr fun C hC ↦
        disjoint_classTargets_of_ne hdet (fun h ↦ hC₀ (h ▸ hC))
    exact targetMarginal_union_of_aligned t hdisj
      (classTargets_aligned hdet C₀) (biUnion_classTargets_aligned hdet s)

private lemma scopeDist_unroll_eq_xorConvFinset_classes
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t : DemTerm D O} (hdet : IsDetectorSeparated t)
    [DecidableEq (scopeObservableGraph t).ConnectedComponent] :
    scopeDist t.unroll =
      xorConvFinset ((Finset.univ : Finset (ScopePos t)).image (coherenceClass t))
        (fun C ↦ targetMarginal t (classTargets t C)) := by
  let classes : Finset (scopeObservableGraph t).ConnectedComponent :=
    (Finset.univ : Finset (ScopePos t)).image (coherenceClass t)
  rw [← targetMarginal_biUnion_classTargets hdet classes, targetMarginal_def,
    scopeDist_unroll_eq_xorConvFinset_scopePos t, map_addMonoidHom_xorConvFinset]
  refine xorConvFinset_congr fun p _ ↦ ?_
  obtain ⟨u, hu⟩ := subtermAtScope_eq_some_of_scopePos t p
  have hp_mem : coherenceClass t p ∈ classes := Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hu_loc : u.topLocalTargets = t.scopeTargetsAt p.1 := by simp [DemTerm.scopeTargetsAt_def, hu]
  have hsub : (u.topLocalTargets : Set (D ⊕ O)) ⊆ ⋃ C ∈ classes, classTargets t C :=
    hu_loc ▸ (scopeTargets_subset_classTargets t p).trans (Set.subset_biUnion_of_mem hp_mem)
  simp [hu, map_addMonoidHom_xorConvPow, map_restrictTargetHom_of_subset hsub]

private lemma targetMarginal_classTargets_eq_filter
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t : DemTerm D O} (hdet : IsDetectorSeparated t)
    (C : (scopeObservableGraph t).ConnectedComponent)
    [DecidablePred fun p : ScopePos t ↦ coherenceClass t p = C] :
    targetMarginal t (classTargets t C) =
      xorConvFinset (Finset.univ.filter fun p : ScopePos t ↦ coherenceClass t p = C)
        (fun p ↦ scopePathDist t p.1) := by
  rw [targetMarginal_def, scopeDist_unroll_eq_xorConvFinset_scopePos t,
    map_addMonoidHom_xorConvFinset, ← xorConvFinset_filter_ite_pure_zero]
  refine xorConvFinset_congr fun p _ ↦ ?_
  obtain ⟨u, hu⟩ := subtermAtScope_eq_some_of_scopePos t p
  have hu_loc : u.topLocalTargets = t.scopeTargetsAt p.1 := by simp [DemTerm.scopeTargetsAt_def, hu]
  simp only [scopePathDist_def, hu, Option.getD_some, map_addMonoidHom_xorConvPow]
  by_cases hp : coherenceClass t p = C
  · have hsub : (u.topLocalTargets : Set (D ⊕ O)) ⊆ classTargets t C :=
      hu_loc ▸ hp ▸ scopeTargets_subset_classTargets t p
    simp [hp, map_restrictTargetHom_of_subset hsub]
  · have hdisj : Disjoint (u.topLocalTargets : Set (D ⊕ O)) (classTargets t C) :=
      hu_loc ▸ (disjoint_classTargets_of_ne hdet hp).mono_left
        (scopeTargets_subset_classTargets t p)
    simp [hp, map_restrictTargetHom_of_disjoint hdisj, xorConvPow_pure_zero]

private lemma reachable_map_of_hcoh {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (hskel : t₁.skeleton = t₂.skeleton)
    (hcoh : ∀ j : O, ∀ p : ScopePos t₁,
      (scopeObservableGraph t₁).connectedComponentMk (Sum.inl j) = coherenceClass t₁ p ↔
        (scopeObservableGraph t₂).connectedComponentMk (Sum.inl j) =
          coherenceClass t₂ ⟨p.1, hskel ▸ p.2⟩)
    {u v : O ⊕ ScopePos t₁} (h : (scopeObservableGraph t₁).Reachable u v) :
    (scopeObservableGraph t₂).Reachable
      (Sum.map id (fun p : ScopePos t₁ ↦ (⟨p.1, hskel ▸ p.2⟩ : ScopePos t₂)) u)
      (Sum.map id (fun p : ScopePos t₁ ↦ (⟨p.1, hskel ▸ p.2⟩ : ScopePos t₂)) v) := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    cases a <;> cases b
    · simp at hab
    · simp only [scopeObservableGraph_adj_inl_inr] at hab
      have h1 : (scopeObservableGraph t₁).connectedComponentMk (Sum.inl _) = coherenceClass t₁ _ :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((scopeObservableGraph_adj_inl_inr t₁ _ _).mpr hab)
      exact SimpleGraph.ConnectedComponent.exact ((hcoh _ _).mp h1)
    · simp only [scopeObservableGraph_adj_inr_inl] at hab
      have h1 : (scopeObservableGraph t₁).connectedComponentMk (Sum.inl _) = coherenceClass t₁ _ :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((scopeObservableGraph_adj_inl_inr t₁ _ _).mpr hab)
      exact (SimpleGraph.ConnectedComponent.exact ((hcoh _ _).mp h1)).symm
    · simp at hab

private lemma coherenceClass_eq_iff_of_hcoh {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (hskel : t₁.skeleton = t₂.skeleton)
    (hcoh : ∀ j : O, ∀ p : ScopePos t₁,
      (scopeObservableGraph t₁).connectedComponentMk (Sum.inl j) = coherenceClass t₁ p ↔
        (scopeObservableGraph t₂).connectedComponentMk (Sum.inl j) =
          coherenceClass t₂ ⟨p.1, hskel ▸ p.2⟩)
    (p₁ p₂ : ScopePos t₁) :
    coherenceClass t₁ p₁ = coherenceClass t₁ p₂ ↔
      coherenceClass t₂ ⟨p₁.1, hskel ▸ p₁.2⟩ = coherenceClass t₂ ⟨p₂.1, hskel ▸ p₂.2⟩ := by
  constructor
  · intro h
    exact SimpleGraph.ConnectedComponent.sound
      (reachable_map_of_hcoh hskel hcoh (SimpleGraph.ConnectedComponent.exact h))
  · intro h
    have hcoh' : ∀ j : O, ∀ q : ScopePos t₂,
        (scopeObservableGraph t₂).connectedComponentMk (Sum.inl j) = coherenceClass t₂ q ↔
          (scopeObservableGraph t₁).connectedComponentMk (Sum.inl j) =
            coherenceClass t₁ ⟨q.1, hskel.symm ▸ q.2⟩ := by
      intro j q; let q' : ScopePos t₁ := ⟨q.1, hskel.symm ▸ q.2⟩
      have hqq' : (⟨q'.1, hskel ▸ q'.2⟩ : ScopePos t₂) = q := Subtype.ext rfl
      rw [← hqq']; exact (hcoh j q').symm
    exact SimpleGraph.ConnectedComponent.sound
      (reachable_map_of_hcoh hskel.symm hcoh' (SimpleGraph.ConnectedComponent.exact h))

/-- Generalised soundness: for skeleton-compatible,
detector-separated DEM terms whose observable indices induce the same coherence partition across
scopes, scope-local equivalence implies decoder-equivalence ($t_1 \sim t_2 \implies t_1 \approx
t_2$). -/
theorem generalised_soundness {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (hskel : t₁.skeleton = t₂.skeleton)
    (hdet₁ : IsDetectorSeparated t₁) (hdet₂ : IsDetectorSeparated t₂)
    (hcoh : ∀ j : O, ∀ p : ScopePos t₁,
      (scopeObservableGraph t₁).connectedComponentMk (Sum.inl j) = coherenceClass t₁ p ↔
        (scopeObservableGraph t₂).connectedComponentMk (Sum.inl j) =
          coherenceClass t₂ ⟨p.1, hskel ▸ p.2⟩)
    (hsim : ScopeEquiv t₁ t₂) : DecoderEquiv t₁ t₂ := by
  classical
  rw [decoderEquiv_iff, scopeDist_unroll_eq_xorConvFinset_classes hdet₁,
    scopeDist_unroll_eq_xorConvFinset_classes hdet₂]
  let liftPos : ScopePos t₁ → ScopePos t₂ := fun p ↦ ⟨p.1, hskel ▸ p.2⟩
  let mapClass : (scopeObservableGraph t₁).ConnectedComponent →
      (scopeObservableGraph t₂).ConnectedComponent := fun C₁ ↦
    if h : ∃ p : ScopePos t₁, coherenceClass t₁ p = C₁
      then coherenceClass t₂ (liftPos h.choose)
      else coherenceClass t₂ ⟨[], t₂.skeleton.hasPath_nil⟩
  have hmap_mk : ∀ p : ScopePos t₁,
      mapClass (coherenceClass t₁ p) = coherenceClass t₂ (liftPos p) := by
    intro p; have hex : ∃ p' : ScopePos t₁, coherenceClass t₁ p' = coherenceClass t₁ p := ⟨p, rfl⟩
    dsimp only [mapClass]; split_ifs
    exact (coherenceClass_eq_iff_of_hcoh hskel hcoh _ p).mp hex.choose_spec
  let classes₁ : Finset (scopeObservableGraph t₁).ConnectedComponent :=
    (Finset.univ : Finset (ScopePos t₁)).image (coherenceClass t₁)
  let classes₂ : Finset (scopeObservableGraph t₂).ConnectedComponent :=
    (Finset.univ : Finset (ScopePos t₂)).image (coherenceClass t₂)
  have himg : classes₁.image mapClass = classes₂ := by
    ext C₂; simp only [classes₁, classes₂, Finset.mem_image]
    constructor
    · rintro ⟨C₁, ⟨p, _, rfl⟩, rfl⟩; exact ⟨liftPos p, Finset.mem_univ _, (hmap_mk p).symm⟩
    · rintro ⟨q, _, rfl⟩
      refine ⟨coherenceClass t₁ ⟨q.1, hskel.symm ▸ q.2⟩,
        ⟨⟨q.1, hskel.symm ▸ q.2⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hmap_mk]
  have hinj : Set.InjOn mapClass (classes₁ : Set (scopeObservableGraph t₁).ConnectedComponent) := by
    intro C₁ hC₁ C₁' hC₁' heq
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₁'
    rcases hC₁ with ⟨p, _, rfl⟩; rcases hC₁' with ⟨p', _, rfl⟩
    rw [hmap_mk, hmap_mk] at heq; exact (coherenceClass_eq_iff_of_hcoh hskel hcoh p p').mpr heq
  change xorConvFinset classes₁ _ = xorConvFinset classes₂ _
  rw [← himg, xorConvFinset_image hinj]
  refine xorConvFinset_congr fun C₁ hC₁ ↦ ?_
  rcases Finset.mem_image.mp hC₁ with ⟨p₀, _, rfl⟩
  rw [hmap_mk, targetMarginal_classTargets_eq_filter hdet₁,
    targetMarginal_classTargets_eq_filter hdet₂]
  let S₁ : Finset (ScopePos t₁) :=
    Finset.univ.filter fun p : ScopePos t₁ ↦ coherenceClass t₁ p = coherenceClass t₁ p₀
  let S₂ : Finset (ScopePos t₂) :=
    Finset.univ.filter fun q : ScopePos t₂ ↦ coherenceClass t₂ q = coherenceClass t₂ (liftPos p₀)
  have hS_img : S₁.image liftPos = S₂ := by
    ext q; simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (coherenceClass_eq_iff_of_hcoh hskel hcoh p p₀).mp hp
    · intro hq; let q' : ScopePos t₁ := ⟨q.1, hskel.symm ▸ q.2⟩
      refine ⟨q', ?_, Subtype.ext rfl⟩
      refine (coherenceClass_eq_iff_of_hcoh hskel hcoh q' p₀).mpr ?_
      have hq1 : (⟨q'.1, hskel ▸ q'.2⟩ : ScopePos t₂) = q := Subtype.ext rfl
      rwa [hq1]
  have hS_inj : Set.InjOn liftPos (S₁ : Set (ScopePos t₁)) :=
    fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  change xorConvFinset S₁ _ = xorConvFinset S₂ _
  rw [← hS_img, xorConvFinset_image hS_inj]
  refine xorConvFinset_congr fun p _ ↦ ?_
  simp only [scopePathDist_def, liftPos, hskel]
  have hopt : ∀ o : Option (DemTerm D O),
      scopeDist (o.getD .empty) = (o.map scopeDist).getD (PMF.pure 0) :=
    fun o ↦ by cases o <;> simp
  rw [hopt, hopt, (scopeEquiv_iff.mp hsim).2 p.1]

private theorem generalised_soundness_nonvacuous_witness :
    ∃ t : DemTerm ℕ ℕ, ¬ IsObservableSeparated t ∧ IsDetectorSeparated t ∧
      DecoderEquiv t t := by
  let p10 : Prob := Prob.ofRat (1 / 10) (by norm_num) (by norm_num)
  let t : DemTerm ℕ ℕ :=
    .seq (.error p10 {Sum.inl 0, Sum.inr 0}) (.repeat 2 (.error p10 {Sum.inl 1, Sum.inr 0}))
  have hnotObs : ¬ IsObservableSeparated t := by
    intro hobs
    have h0 : (0 : ℕ) ∈ t.scopeObsAt [] := by
      simp [t, DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def]
    have h1 : (0 : ℕ) ∈ t.scopeObsAt [0] := by
      simp [t, DemTerm.scopeObsAt_def, DemTerm.scopeTargetsAt_def]
    exact absurd (hobs [] [0] 0 h0 h1) (by decide)
  have hdet : IsDetectorSeparated t := by
    intro p₁ p₂ i hi₁ hi₂
    rcases p₁ with _ | ⟨_ | _, _ | _⟩ <;> rcases p₂ with _ | ⟨_ | _, _ | _⟩ <;>
      simp_all [t, DemTerm.scopeDetAt_def, DemTerm.scopeTargetsAt_def]
  exact ⟨t, hnotObs, hdet,
    generalised_soundness rfl hdet hdet (fun _ _ ↦ Iff.rfl) (scopeEquiv_refl t)⟩

end MarginalsAndFactorization

end Papers.arxiv_2606_14677

end
