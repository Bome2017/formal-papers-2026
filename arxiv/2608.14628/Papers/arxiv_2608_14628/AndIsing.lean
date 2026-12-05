module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Papers.arxiv_2608_14628.PolymatroidRank
public import Papers.arxiv_2608_14628.RelatedPolynomials

/-!
# And Ising Interaction Family, Boolean Polymatroid, and Contraction

Formalizes Section 5.4 (`sec:AndIsing`, `L1713–1807`) of Berrekkal, Ellis-Monaghan, Moody, and
de Mulatier, *A formal framework for higher-order spin models via hypergraphs, polymatroids, and
the Tutte polynomial* (`arXiv:2608.14628v1`), under standard Lean axioms:

- **Proposition 5.23** (Properties of `andIsingFamily`): `andIsing_solutionSet_eq_singleton`,
  `andIsing_isGroupCoset`, `andIsing_isGloballySatisfiable`, `andIsingDecomp`,
  `andIsing_isFuncRepr`, `andIsingDecomp_isContractionClosedAt`,
  `andIsing_isContractionClosed`, and `andIsing_properties`.
- **Definition 5.24** (Boolean polymatroid): `booleanPolymatroid`, `booleanPolymatroid_def`,
  `booleanPolymatroid_ground`, `booleanPolymatroid_rk_coe`, `booleanPolymatroid_rk_of_subset`,
  and `booleanPolymatroid_r` on finite ground set `H.edges` with rank `ρ_H(A) = #(H.edgesVerts A)`.
- **Proposition 5.25** (`prop:and_ising_rank`): `andIsing_countingFunc_eq_two_pow_sub`,
  `andIsing_rankFunc_eq_booleanPolymatroid`, and `andIsing_toPolymatroid_eq_booleanPolymatroid`.
- **Remark 5.26** (`rem:and_ising_poincare`): `andIsing_rankGenFunc_eq_poincarePoly`,
  `andIsing_evalRankPoly_eq_poincarePoly`, `andIsing_partitionFunction_eq_poincarePoly`,
  `andIsing_evalRankPoly_neg_one_eq_transversals`, `andIsing_evalRankPoly_neg_one_eq_poincarePoly`,
  `andIsing_transversals_eq_poincarePoly`, and
  `andIsing_transversals_eq_poincarePoly_of_no_isolated`.
- **Proposition 5.27** (`prop:and_contraction`): `andIsing_funcDecomp_indep_eq_empty`,
  `andIsing_funcDecomp_dep_eq_univ`, `andIsing_contractEdgeVerts_eq_sdiff`,
  `andIsing_contractHypergraph_verts`, `andIsing_contractHypergraph_edges`, and
  `andIsing_contractHypergraph_inc_of_mem`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Structural Properties of `andIsingFamily` (Proposition 5.23) -/

section Properties

/-- Characterization of the arity-`k` solution set of `andIsingFamily` as the singleton
`{fun _ ↦ 1}`. -/
lemma andIsing_solutionSet_eq_singleton (k : ℕ) :
    andIsingFamily.solutionSet k = {(fun _ : Fin k ↦ (1 : ZMod 2))} := by
  ext s
  rw [InteractionFamily.mem_solutionSet, andIsingFamily_phi, Set.mem_singleton_iff]
  split_ifs with h
  · exact iff_of_true rfl (funext h)
  · exact iff_of_false one_ne_zero.symm (fun hs ↦ h fun i ↦ congrFun hs i)

/-- Proposition 5.23(1): `andIsingFamily` is group–coset, since every `solutionSet k` is the
singleton coset `(fun _ ↦ 1) + ⊥`. -/
theorem andIsing_isGroupCoset : andIsingFamily.IsGroupCoset :=
  InteractionFamily.isGroupCoset_of_singleton fun k ↦
    ⟨fun _ ↦ 1, andIsing_solutionSet_eq_singleton k⟩

/-- Proposition 5.23(2): `andIsingFamily` is globally satisfiable, witnessed by the all-`1`
configuration. -/
theorem andIsing_isGloballySatisfiable : andIsingFamily.IsGloballySatisfiable := by
  rw [InteractionFamily.isGloballySatisfiable_iff]
  refine ⟨1, fun k ↦ ?_⟩
  simp [andIsingFamily_phi]

/-- Proposition 5.23(3): Explicit functional decomposition of `andIsingFamily` at arity `k`,
with `indep = ∅`, `dep = Finset.univ`, and constant all-`1` dependency map. -/
@[expose] def andIsingDecomp (k : ℕ) : FuncDecomp andIsingFamily k where
  indep := ∅
  dep := Finset.univ
  disjoint := Finset.disjoint_empty_left _
  union_univ := Finset.empty_union _
  sigma _ _ := 1
  mem_iff s := by
    simp only [andIsingFamily_phi, Finset.mem_univ, Subtype.forall, true_implies]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false one_ne_zero.symm h

/-- The independent coordinate set of `andIsingDecomp k` is empty. -/
@[simp] lemma andIsingDecomp_indep (k : ℕ) : (andIsingDecomp k).indep = ∅ := rfl

/-- The dependent coordinate set of `andIsingDecomp k` is `Finset.univ`. -/
@[simp] lemma andIsingDecomp_dep (k : ℕ) : (andIsingDecomp k).dep = Finset.univ := rfl

/-- The dependency map of `andIsingDecomp k` is constantly `1`. -/
@[simp] lemma andIsingDecomp_sigma (k : ℕ) (sI : (andIsingDecomp k).indep → ZMod 2)
    (j : (andIsingDecomp k).dep) : (andIsingDecomp k).sigma sI j = 1 := rfl

/-- Proposition 5.23(3): `andIsingFamily` is functionally representable. -/
theorem andIsing_isFuncRepr : andIsingFamily.IsFuncRepr :=
  (InteractionFamily.isFuncRepr_iff andIsingFamily).mpr
    ⟨andIsing_isLoopblind, andIsingFamily_isBoolean, fun k ↦ ⟨andIsingDecomp k⟩⟩

private lemma one_lt_natCard_zmod_two : 1 < Nat.card (ZMod 2) := by
  rw [Nat.card_eq_fintype_card, ZMod.card]
  norm_num

/-- Proposition 5.23(4): `andIsingDecomp k` satisfies the contraction-closure condition. -/
lemma andIsingDecomp_isContractionClosedAt (k : ℕ) :
    andIsingFamily.IsContractionClosedAt (andIsingDecomp k) := by
  rw [InteractionFamily.isContractionClosedAt_iff]
  intro k' hk A
  let d := andIsingDecomp k
  have hext : ∀ (s : {j : Fin k' // j ∉ d.depCast hk} → ZMod 2) (j : Fin k'),
      d.extendSigma hk s j = if hj : j ∈ d.depCast hk then 1 else s ⟨j, hj⟩ := fun s j ↦ by
    rw [d.extendSigma_def]
    split_ifs with hj
    · exact andIsingDecomp_sigma k _ _
    · rfl
  have heval : ∀ (s : {j : Fin k' // j ∉ d.depCast hk} → ZMod 2),
      andIsingFamily.evalMultiset (A.val.map (d.extendSigma hk s)) =
        if ∀ j ∈ A, (hj : j ∉ d.depCast hk) → s ⟨j, hj⟩ = 1 then 1 else 0 := fun s ↦ by
    rw [andIsingFamily_evalMultiset]
    have hiff : (∀ x ∈ A.val.map (d.extendSigma hk s), x = 1) ↔
        ∀ j ∈ A, (hj : j ∉ d.depCast hk) → s ⟨j, hj⟩ = 1 := by
      simp only [Multiset.mem_map, Finset.mem_val, forall_exists_index, and_imp]
      refine ⟨fun h j hj hjn ↦ ?_, fun h x j hj hx ↦ ?_⟩
      · have h1 := h (d.extendSigma hk s j) j hj rfl
        rwa [d.extendSigma_of_notMem hk s hjn] at h1
      · subst hx
        rw [hext s j]
        split_ifs with hjd
        · rfl
        · exact h j hj hjd
    by_cases hp : ∀ j ∈ A, (hj : j ∉ d.depCast hk) → s ⟨j, hj⟩ = 1
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr hp)).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mp hc)).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]
  by_cases hsub : A ⊆ d.depCast hk
  · refine Or.inl ⟨1, fun s ↦ ?_⟩
    rw [heval s]
    exact ite_eq_left_iff.mpr fun hc ↦ (hc fun j hj hjn ↦ (hjn (hsub hj)).elim).elim
  · right
    let A' : Finset {j : Fin k' // j ∉ d.depCast hk} := A.subtype (fun j ↦ j ∉ d.depCast hk)
    have hA'eq : ∀ s : {j : Fin k' // j ∉ d.depCast hk} → ZMod 2,
        andIsingFamily.evalMultiset (A.val.map (d.extendSigma hk s)) =
          andIsingFamily.evalMultiset (A'.val.map s) := fun s ↦ by
      rw [heval s, andIsingFamily_evalMultiset]
      have hiff : (∀ j ∈ A, (hj : j ∉ d.depCast hk) → s ⟨j, hj⟩ = 1) ↔
          ∀ x ∈ A'.val.map s, x = 1 := by
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_subtype, A',
          forall_exists_index, and_imp]
        exact ⟨fun h x a ha hx ↦ hx ▸ h a.1 ha a.2, fun h j hj hjn ↦ h (s ⟨j, hjn⟩) ⟨j, hjn⟩ hj rfl⟩
      by_cases hp : ∀ j ∈ A, (hj : j ∉ d.depCast hk) → s ⟨j, hj⟩ = 1
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mp hp)).elim]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mpr hc)).elim]
    have hnc : ¬ ∃ c : ℂ, ∀ s : {j : Fin k' // j ∉ d.depCast hk} → ZMod 2,
        andIsingFamily.evalMultiset (A.val.map (d.extendSigma hk s)) = c := by
      rw [Finset.not_subset] at hsub
      obtain ⟨j₀, hj₀A, hj₀n⟩ := hsub
      rintro ⟨c, hc⟩
      have h1 : andIsingFamily.evalMultiset (A.val.map (d.extendSigma hk (fun _ ↦ 1))) = 1 := by
        rw [heval]
        exact ite_eq_left_iff.mpr fun h ↦ (h fun _ _ _ ↦ rfl).elim
      have h0 : andIsingFamily.evalMultiset (A.val.map (d.extendSigma hk (fun _ ↦ 0))) = 0 := by
        rw [heval]
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        have h01 := h j₀ hj₀A hj₀n
        exact ((by decide : (0 : ZMod 2) ≠ 1) h01).elim
      have hc1 : (1 : ℂ) = 0 := h1.symm.trans ((hc _).trans ((hc _).symm.trans h0))
      exact one_ne_zero hc1
    exact ⟨A', hA'eq, fun B hB ↦ (andIsingFamily.contractionClosed_subset_unique hk d A hnc
      hA'eq hB).symm⟩

/-- Proposition 5.23(4): `andIsingFamily` is contraction-closed. -/
theorem andIsing_isContractionClosed : andIsingFamily.IsContractionClosed :=
  InteractionFamily.contractionClosed_of_decomp one_lt_natCard_zmod_two andIsing_isFuncRepr
    fun k ↦ ⟨andIsingDecomp k, andIsingDecomp_isContractionClosedAt k⟩

/-- Proposition 5.23 (Properties of `andIsingFamily`): `andIsingFamily` is group–coset, globally
satisfiable, functionally representable, and contraction-closed. -/
theorem andIsing_properties :
    andIsingFamily.IsGroupCoset ∧ andIsingFamily.IsGloballySatisfiable ∧
      andIsingFamily.IsFuncRepr ∧ andIsingFamily.IsContractionClosed :=
  ⟨andIsing_isGroupCoset, andIsing_isGloballySatisfiable, andIsing_isFuncRepr,
    andIsing_isContractionClosed⟩

end Properties

/-! ### 2. The Boolean Polymatroid (Definition 5.24) -/

section BooleanPolymatroid

private lemma edgesVerts_mono {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E)
    {A B : Finset E} (hAB : A ⊆ B) : H.edgesVerts A ⊆ H.edgesVerts B := by
  intro v hv
  rw [MultisetHypergraph.mem_edgesVerts] at hv ⊢
  obtain ⟨e, heA, hve⟩ := hv
  exact ⟨e, hAB heA, hve⟩

private lemma edgesVerts_union {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) (A B : Finset E) :
    H.edgesVerts (A ∪ B) = H.edgesVerts A ∪ H.edgesVerts B := by
  ext v
  simp only [MultisetHypergraph.mem_edgesVerts, Finset.mem_union]
  exact ⟨fun ⟨e, he, hve⟩ ↦ he.elim (fun h ↦ Or.inl ⟨e, h, hve⟩) (fun h ↦ Or.inr ⟨e, h, hve⟩),
    fun h ↦ h.elim (fun ⟨e, he, hve⟩ ↦ ⟨e, Or.inl he, hve⟩)
      (fun ⟨e, he, hve⟩ ↦ ⟨e, Or.inr he, hve⟩)⟩

private lemma edgesVerts_inter_subset {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) (A B : Finset E) :
    H.edgesVerts (A ∩ B) ⊆ H.edgesVerts A ∩ H.edgesVerts B := by
  intro v hv
  simp only [MultisetHypergraph.mem_edgesVerts, Finset.mem_inter] at hv ⊢
  obtain ⟨e, ⟨heA, heB⟩, hve⟩ := hv
  exact ⟨⟨e, heA, hve⟩, ⟨e, heB, hve⟩⟩

private lemma edgesVerts_submodular {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) (A B : Finset E) :
    #(H.edgesVerts (A ∩ B)) + #(H.edgesVerts (A ∪ B)) ≤
      #(H.edgesVerts A) + #(H.edgesVerts B) := by
  have h1 : #(H.edgesVerts (A ∩ B)) ≤ #(H.edgesVerts A ∩ H.edgesVerts B) :=
    Finset.card_le_card (edgesVerts_inter_subset H A B)
  have h2 := Finset.card_union_add_card_inter (H.edgesVerts A) (H.edgesVerts B)
  rw [edgesVerts_union]
  omega

/-- Definition 5.24 (Boolean polymatroid): The *boolean polymatroid* (also known as the covering
hypermatroid) associated with `H : MultisetHypergraph V E`, on finite ground set `H.edges` with
rank `ρ_H(A) = #(H.edgesVerts A)`. -/
noncomputable def booleanPolymatroid {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) : Polymatroid E :=
  Polymatroid.ofSetRank (H.edges : Set E) H.edges.finite_toSet
    (fun X ↦ by
      classical
      exact #(H.edgesVerts
        (H.edges.finite_toSet.subset
          (Set.inter_subset_right : X ∩ (H.edges : Set E) ⊆ _)).toFinset))
    (by
      classical
      simp [MultisetHypergraph.edgesVerts_def])
    (by
      classical
      intro X Y hXY _
      refine Finset.card_le_card (edgesVerts_mono H fun e he ↦ ?_)
      simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff] at he ⊢
      exact ⟨hXY he.1, he.2⟩)
    (by
      classical
      intro X Y _ _
      let FX := (H.edges.finite_toSet.subset
        (Set.inter_subset_right : X ∩ (H.edges : Set E) ⊆ _)).toFinset
      let FY := (H.edges.finite_toSet.subset
        (Set.inter_subset_right : Y ∩ (H.edges : Set E) ⊆ _)).toFinset
      have hinter : (H.edges.finite_toSet.subset
          (Set.inter_subset_right : (X ∩ Y) ∩ (H.edges : Set E) ⊆ _)).toFinset = FX ∩ FY := by
        ext e; simp [FX, FY]; tauto
      have hunion : (H.edges.finite_toSet.subset
          (Set.inter_subset_right : (X ∪ Y) ∩ (H.edges : Set E) ⊆ _)).toFinset = FX ∪ FY := by
        ext e; simp [FX, FY]; tauto
      rw [hinter, hunion]
      exact edgesVerts_submodular H FX FY)

/-- Ground set of `booleanPolymatroid H`. -/
@[simp] lemma booleanPolymatroid_ground {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) :
    (booleanPolymatroid H).E = (H.edges : Set E) :=
  Polymatroid.ofSetRank_ground ..

/-- Rank of `booleanPolymatroid H` on an arbitrary finite edge subset `A : Finset E`. -/
@[simp] lemma booleanPolymatroid_rk_coe {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) (A : Finset E) :
    (booleanPolymatroid H).rk (A : Set E) = #(H.edgesVerts (A ∩ H.edges)) := by
  classical
  change (Polymatroid.ofSetRank ..).rk (A : Set E) = _
  rw [Polymatroid.ofSetRank_rk]
  have hfin : (H.edges.finite_toSet.subset
      (Set.inter_subset_right :
        ((A : Set E) ∩ (H.edges : Set E)) ∩ (H.edges : Set E) ⊆ _)).toFinset = A ∩ H.edges := by
    ext e; simp
  rw [hfin]

/-- Rank of `booleanPolymatroid H` on a subset `A ⊆ H.edges`. -/
lemma booleanPolymatroid_rk_of_subset {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    (booleanPolymatroid H).rk (A : Set E) = #(H.edgesVerts A) := by
  classical
  rw [booleanPolymatroid_rk_coe, Finset.inter_eq_left.mpr hA]

/-- Total rank of `booleanPolymatroid H` equals `#(H.edgesVerts H.edges)`. -/
@[simp] lemma booleanPolymatroid_r {V E : Type*} [DecidableEq V]
    (H : MultisetHypergraph V E) :
    (booleanPolymatroid H).r = #(H.edgesVerts H.edges) := by
  rw [Polymatroid.r_def, booleanPolymatroid_ground, booleanPolymatroid_rk_of_subset H le_rfl]

/-- Definitional rank characterization of `booleanPolymatroid H` on subsets `X ⊆ H.edges`. -/
lemma booleanPolymatroid_def {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E) :
    (booleanPolymatroid H).E = (H.edges : Set E) ∧
      ∀ A : Finset E, A ⊆ H.edges → (booleanPolymatroid H).rk (A : Set E) = #(H.edgesVerts A) :=
  ⟨booleanPolymatroid_ground H, fun _ hA ↦ booleanPolymatroid_rk_of_subset H hA⟩

end BooleanPolymatroid

/-! ### 3. Boolean Rank Function of `andIsingFamily` (Proposition 5.25) -/

section RankFunction

private lemma edgesVerts_subset_verts {V E : Type*} [DecidableEq V] (H : MultisetHypergraph V E)
    {A : Finset E} (hA : A ⊆ H.edges) : H.edgesVerts A ⊆ H.verts := by
  intro v hv
  obtain ⟨e, heA, hve⟩ := (H.mem_edgesVerts A v).mp hv
  exact H.inc_subset_verts (hA heA) hve

private lemma inducedModel_andIsing_phi_eq_one_iff {V E : Type*} [DecidableEq E]
    (H : MultisetHypergraph V E) {e : E} (he : e ∈ H.edges) (s : H.verts → ZMod 2) :
    (andIsingFamily.inducedModel H).phi e s = 1 ↔
      ∀ (v : V) (hv : v ∈ H.inc e), s ⟨v, H.inc_subset_verts he hv⟩ = 1 := by
  rw [andIsingFamily.inducedModel_phi_of_mem H he s, andIsingFamily_evalMultiset]
  have hiff : (∀ x ∈ H.restrictState he s, x = 1) ↔
      ∀ (v : V) (hv : v ∈ H.inc e), s ⟨v, H.inc_subset_verts he hv⟩ = 1 := by
    rw [H.restrictState_def he s]
    simp only [Multiset.mem_pmap]
    exact ⟨fun h v hv ↦ h _ ⟨v, hv, rfl⟩, fun h _ ⟨v, hv, hx⟩ ↦ hx ▸ h v hv⟩
  split_ifs with hp
  · exact iff_of_true rfl (hiff.mp hp)
  · exact iff_of_false one_ne_zero.symm (fun h ↦ hp (hiff.mpr h))

private def andIsingSolutionEquiv {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    {s : H.verts → ZMod 2 //
        ∀ e ∈ A, e ∈ H.edges → (andIsingFamily.inducedModel H).phi e s = 1} ≃
      (↥(H.verts \ H.edgesVerts A) → ZMod 2) where
  toFun s v := s.1 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
  invFun t :=
    ⟨fun v ↦ if hv : v.1 ∈ H.edgesVerts A then 1 else t ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩,
      fun e heA heH ↦ (inducedModel_andIsing_phi_eq_one_iff H heH _).mpr fun v hv ↦ by
        have hve : v ∈ H.edgesVerts A := (H.mem_edgesVerts A v).mpr ⟨e, heA, hv⟩
        exact dite_eq_left hve⟩
  left_inv s := by
    ext v
    dsimp only
    by_cases hv : v.1 ∈ H.edgesVerts A
    · rw [dite_eq_left hv]
      obtain ⟨e, heA, hve⟩ := (H.mem_edgesVerts A v.1).mp hv
      have hphi := s.2 e heA (hA heA)
      exact ((inducedModel_andIsing_phi_eq_one_iff H (hA heA) s.1).mp hphi v.1 hve).symm
    · exact dite_eq_right hv
  right_inv t := by
    ext v
    dsimp only
    exact dite_eq_right (Finset.mem_sdiff.mp v.2).2

/-- Proposition 5.25 (`prop:and_ising_rank`, counting form): for any `H : MultisetHypergraph V E`
(possibly with loops) and any `A ⊆ H.edges`, the And Ising counting function equals
`2 ^ (#H.verts - #(H.edgesVerts A))`. -/
theorem andIsing_countingFunc_eq_two_pow_sub {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    (andIsingFamily.inducedModel H).countingFunc A = 2 ^ (#H.verts - #(H.edgesVerts A)) := by
  rw [HypergraphicalModel.countingFunc_def, Nat.card_congr (andIsingSolutionEquiv H hA),
    Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
    Nat.card_eq_fintype_card (α := ↥(H.verts \ H.edgesVerts A)), Fintype.card_coe,
    Finset.card_sdiff, Finset.inter_eq_left.mpr (edgesVerts_subset_verts H hA)]

/-- Proposition 5.25 (`prop:and_ising_rank`): for any `H : MultisetHypergraph V E` and any
`A ⊆ H.edges`, the rank function of `andIsingFamily.inducedModel H` coincides with the rank
function of `booleanPolymatroid H`. -/
theorem andIsing_rankFunc_eq_booleanPolymatroid {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) {A : Finset E} (hA : A ⊆ H.edges) :
    (andIsingFamily.inducedModel H).rankFunc A =
      (((booleanPolymatroid H).rk (A : Set E) : ℝ) : WithTop ℝ) := by
  have hcnt := andIsing_countingFunc_eq_two_pow_sub H hA
  have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  conv_rhs at hcnt => rw [← hcard]
  rw [HypergraphicalModel.rankFunc_eq_of_countingFunc_eq_pow _ one_lt_natCard_zmod_two hcnt,
    booleanPolymatroid_rk_of_subset H hA]
  congr 1
  rw [Nat.cast_sub (Finset.card_le_card (edgesVerts_subset_verts H hA))]
  ring

/-- For any loopless hypergraph `H`, the polymatroid `andIsingFamily.toPolymatroid` constructed via
Corollary 4.10 coincides with `booleanPolymatroid H`. -/
theorem andIsing_toPolymatroid_eq_booleanPolymatroid {V E : Type*}
    [DecidableEq V] [DecidableEq E] {H : MultisetHypergraph V E} (hH : H.IsLoopless)
    (hq : 1 < Nat.card (ZMod 2) := by rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num) :
    andIsingFamily.toPolymatroid hq andIsing_isContractionClosed andIsing_isGroupCoset hH =
      booleanPolymatroid H := by
  refine Polymatroid.ext (by rw [InteractionFamily.toPolymatroid_ground, booleanPolymatroid_ground])
    fun X hX ↦ ?_
  rw [InteractionFamily.toPolymatroid_ground] at hX
  let A := (H.edges.finite_toSet.subset hX).toFinset
  have hXA : (A : Set E) = X := (H.edges.finite_toSet.subset hX).coe_toFinset
  have hA : A ⊆ H.edges := fun e he ↦ Finset.mem_coe.mp (hX (by simpa [A] using he))
  rw [← hXA]
  have hr1 := InteractionFamily.rankFunc_eq_toPolymatroid_rk andIsingFamily
    hq andIsing_isContractionClosed andIsing_isGroupCoset hH A
  have hr2 := andIsing_rankFunc_eq_booleanPolymatroid H hA
  exact_mod_cast WithTop.coe_injective (hr1.symm.trans hr2)

end RankFunction

/-! ### 4. Poincaré Polynomial and Hypergraph Transversals (Remark 5.26) -/

section PoincareAndTransversals

/-- Remark 5.26 (`rem:and_ising_poincare`, rank generating function specialization):
`Z̃(2, (η - 1)_{e ∈ E}; r_{M(H; I^{And-Is})}) = 2^{-ρ_H(E)} τ(2, η; ρ_H)`. -/
theorem andIsing_rankGenFunc_eq_poincarePoly {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) (eta : ℂ) :
    rankGenFunc 2 (fun _ ↦ eta - 1) H.edges (andIsingFamily.inducedModel H).rankFunc =
      (2 : ℂ) ^ (-((booleanPolymatroid H).r : ℂ)) * poincarePoly (booleanPolymatroid H) 2 eta := by
  have hfin : (booleanPolymatroid H).finite_ground.toFinset = H.edges := by
    ext e
    simp
  rw [rankGenFunc_congr (fun _ _ ↦ rfl) (fun _ hA ↦ andIsing_rankFunc_eq_booleanPolymatroid H hA),
    ← hfin, rankGenFunc_eq_poincarePoly (booleanPolymatroid H) 2 eta (by norm_num)]

/-- Remark 5.26 (`rem:and_ising_poincare`, `evalRankPoly` form):
`evalRankPoly (fun _ ↦ η - 1) = 2^{|V| - ρ_H(E)} τ(2, η; ρ_H)`. -/
theorem andIsing_evalRankPoly_eq_poincarePoly {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) (eta : ℂ) :
    (andIsingFamily.inducedModel H).evalRankPoly (fun _ ↦ eta - 1) =
      (2 : ℂ) ^ (#H.verts - (booleanPolymatroid H).r) *
        poincarePoly (booleanPolymatroid H) 2 eta := by
  have hcard : (Nat.card (ZMod 2) : ℂ) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  have h := evalRankPoly_eq_poincarePoly_of_polymatroid (andIsingFamily.inducedModel H)
    one_lt_natCard_zmod_two (booleanPolymatroid H) (booleanPolymatroid_ground H)
    (fun _ hA ↦ andIsing_rankFunc_eq_booleanPolymatroid H hA) eta
  have hle : (booleanPolymatroid H).r ≤ #H.verts := by
    rw [booleanPolymatroid_r]
    exact Finset.card_le_card (edgesVerts_subset_verts H le_rfl)
  rw [hcard, ← Int.ofNat_sub hle, zpow_natCast] at h
  exact h

/-- Remark 5.26 (`rem:and_ising_poincare`, partition function form):
whenever `exp(g e) = η` for all `e ∈ H.edges`,
`Z(M(H; I^{And-Is}); g) = 2^{|V| - ρ_H(E)} τ(2, η; ρ_H)`. -/
theorem andIsing_partitionFunction_eq_poincarePoly {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultisetHypergraph V E) (eta : ℂ) (g : E → ℂ)
    (hg : ∀ e ∈ H.edges, Complex.exp (g e) = eta) :
    (andIsingFamily.inducedModel H).partitionFunction g =
      (2 : ℂ) ^ (#H.verts - (booleanPolymatroid H).r) *
        poincarePoly (booleanPolymatroid H) 2 eta := by
  rw [(andIsingFamily.inducedModel H).partitionFunction_eq_evalRankPoly
      (andIsingFamily_isBoolean.inducedModel H) g,
    (andIsingFamily.inducedModel H).evalRankPoly_congr (v₂ := fun _ ↦ eta - 1) fun e he ↦ by
      rw [hg e he]]
  exact andIsing_evalRankPoly_eq_poincarePoly H eta

private lemma inducedLooplessModel_andIsing_phi_eq_zero_iff {V E : Type*} [DecidableEq E]
    (H : MultiHypergraph V E) {e : E} (he : e ∈ H.edges)
    (s : (MultisetHypergraph.ofMultiHypergraph H).verts → ZMod 2) :
    (andIsingFamily.inducedLooplessModel H).phi e s = 0 ↔
      ∃ v : V, ∃ hv : v ∈ H.inc e, s ⟨v, H.inc_subset_verts he hv⟩ = 0 := by
  have he' : e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges := he
  change (andIsingFamily.inducedModel (MultisetHypergraph.ofMultiHypergraph H)).phi e s = 0 ↔
    ∃ v : V, ∃ hv : v ∈ H.inc e, s ⟨v, H.inc_subset_verts he hv⟩ = 0
  rw [InteractionFamily.inducedModel_phi_of_mem _ _ he' s, andIsingFamily_evalMultiset]
  have hiff : (¬ ∀ x ∈ (MultisetHypergraph.ofMultiHypergraph H).restrictState he' s, x = 1) ↔
      ∃ v : V, ∃ hv : v ∈ H.inc e, s ⟨v, H.inc_subset_verts he hv⟩ = 0 := by
    rw [MultisetHypergraph.restrictState_def]
    simp only [not_forall, Multiset.mem_pmap, MultisetHypergraph.ofMultiHypergraph_inc,
      Finset.mem_val]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hne1⟩
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact ⟨v, hv, (h01 _).resolve_right hne1⟩
    · rintro ⟨v, hv, h0⟩
      exact ⟨0, ⟨v, hv, h0⟩, by decide⟩
  split_ifs with h
  · exact iff_of_false one_ne_zero (fun hx ↦ (not_not.mpr h) (hiff.mpr hx))
  · exact iff_of_true rfl (hiff.mp h)

private noncomputable def andIsingZeroSetEquivTransversal {V E : Type*} [DecidableEq E]
    (H : MultiHypergraph V E) :
    {s : (MultisetHypergraph.ofMultiHypergraph H).verts → ZMod 2 //
        ∀ e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges,
          (andIsingFamily.inducedLooplessModel H).phi e s = 0} ≃
      {T : Finset V // T ⊆ H.verts ∧ H.toHypergraph.IsVertexCover (T : Set V)} := by
  classical
  refine
    { toFun := fun ⟨s, hs⟩ ↦
        ⟨Finset.image Subtype.val (Finset.univ.filter fun v : H.verts ↦ s v = 0), ?_, ?_⟩
      invFun := fun ⟨T, hT, hvc⟩ ↦ ⟨fun v ↦ if v.1 ∈ T then 0 else 1, fun e he ↦ ?_⟩
      left_inv := fun ⟨s, _⟩ ↦ ?_
      right_inv := fun ⟨T, hT, _⟩ ↦ ?_ }
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact w.2
  · rw [Hypergraph.isVertexCover_iff]
    intro e' he'
    rw [MultiHypergraph.toHypergraph_edgeSet] at he'
    obtain ⟨e, he, rfl⟩ := he'
    obtain ⟨v, hv, hsv⟩ := (inducedLooplessModel_andIsing_phi_eq_zero_iff H he s).mp (hs e he)
    refine ⟨v, Finset.mem_coe.mpr hv, Finset.mem_coe.mpr ?_⟩
    rw [Finset.mem_image]
    exact ⟨⟨v, H.inc_subset_verts he hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsv⟩, rfl⟩
  · rw [inducedLooplessModel_andIsing_phi_eq_zero_iff H he]
    have he' : (H.inc e : Set V) ∈ H.toHypergraph.edgeSet := by
      rw [MultiHypergraph.toHypergraph_edgeSet]
      exact ⟨e, he, rfl⟩
    obtain ⟨v, hv_inc, hvT⟩ := (Hypergraph.isVertexCover_iff.mp hvc) _ he'
    refine ⟨v, Finset.mem_coe.mp hv_inc, ?_⟩
    exact ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_coe.mp hvT)).elim
  · ext v
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
      exists_and_right, exists_eq_right]
    split_ifs with h
    · obtain ⟨_, hsv⟩ := h
      exact hsv.symm
    · push Not at h
      exact ((h01 (s v)).resolve_left (h v.2)).symm
  · ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
      exists_and_right, exists_eq_right]
    refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hvT ↦ ⟨hT hvT, ite_eq_left_iff.mpr fun h ↦ (h hvT).elim⟩⟩
    by_contra hnv
    rw [ite_eq_right_iff.mpr fun h ↦ (hnv h).elim] at hv
    exact (by decide : (1 : ZMod 2) ≠ 0) hv

/-- Remark 5.26 (`rem:and_ising_poincare`, transversal counting form):
evaluating `evalRankPoly` of the loopless And Ising model at `v_e = -1` counts the transversals
(vertex covers) `T ⊆ H.verts` of `H.toHypergraph`. -/
theorem andIsing_evalRankPoly_neg_one_eq_transversals {V E : Type*} [DecidableEq E]
    (H : MultiHypergraph V E) :
    (andIsingFamily.inducedLooplessModel H).evalRankPoly (fun _ ↦ -1) =
      (Nat.card {T : Finset V // T ⊆ H.verts ∧ H.toHypergraph.IsVertexCover (T : Set V)} : ℂ) := by
  have hbool : (andIsingFamily.inducedLooplessModel H).IsBoolean :=
    andIsingFamily_isBoolean.inducedModel (MultisetHypergraph.ofMultiHypergraph H)
  rw [HypergraphicalModel.evalRankPoly_neg_one _ hbool,
    Nat.card_congr (andIsingZeroSetEquivTransversal H)]

/-- Remark 5.26 (`rem:and_ising_poincare`, Poincaré evaluation for `evalRankPoly (-1)`):
`evalRankPoly (fun _ ↦ -1)` equals `2^{|V| - ρ_H(E)} τ(2, 0; ρ_H)`. -/
theorem andIsing_evalRankPoly_neg_one_eq_poincarePoly {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) :
    (andIsingFamily.inducedLooplessModel H).evalRankPoly (fun _ ↦ -1) =
      (2 : ℂ) ^ (#H.verts - (booleanPolymatroid (MultisetHypergraph.ofMultiHypergraph H)).r) *
        poincarePoly (booleanPolymatroid (MultisetHypergraph.ofMultiHypergraph H)) 2 0 := by
  have h := andIsing_evalRankPoly_eq_poincarePoly (MultisetHypergraph.ofMultiHypergraph H) 0
  simp only [zero_sub, MultisetHypergraph.ofMultiHypergraph_verts] at h
  exact h

/-- Remark 5.26 (`rem:and_ising_poincare`, general hypergraph transversal formula):
for any `H : MultiHypergraph V E`, the number of transversals of `H.toHypergraph` equals
`2^{|V| - ρ_H(E)} τ(2, 0; ρ_H)`. -/
theorem andIsing_transversals_eq_poincarePoly {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) :
    (Nat.card {T : Finset V // T ⊆ H.verts ∧ H.toHypergraph.IsVertexCover (T : Set V)} : ℂ) =
      (2 : ℂ) ^ (#H.verts - (booleanPolymatroid (MultisetHypergraph.ofMultiHypergraph H)).r) *
        poincarePoly (booleanPolymatroid (MultisetHypergraph.ofMultiHypergraph H)) 2 0 := by
  classical
  exact (andIsing_evalRankPoly_neg_one_eq_transversals H).symm.trans
    (andIsing_evalRankPoly_neg_one_eq_poincarePoly H)

/-- Remark 5.26 (`rem:and_ising_poincare`, no-isolated-vertices specialization):
when `H` has no isolated vertices, i.e.,
`(MultisetHypergraph.ofMultiHypergraph H).edgesVerts H.edges = H.verts`, the number of
transversals of `H.toHypergraph` equals `τ(2, 0; ρ_H)`. -/
theorem andIsing_transversals_eq_poincarePoly_of_no_isolated {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E)
    (hiso : (MultisetHypergraph.ofMultiHypergraph H).edgesVerts H.edges = H.verts) :
    (Nat.card {T : Finset V // T ⊆ H.verts ∧ H.toHypergraph.IsVertexCover (T : Set V)} : ℂ) =
      poincarePoly (booleanPolymatroid (MultisetHypergraph.ofMultiHypergraph H)) 2 0 := by
  rw [andIsing_transversals_eq_poincarePoly H, booleanPolymatroid_r,
    MultisetHypergraph.ofMultiHypergraph_edges, hiso, Nat.sub_self, pow_zero, one_mul]

end PoincareAndTransversals

/-! ### 5. Contraction of Hyperedges under And Ising (Proposition 5.27) -/

section Contraction

/-- In any functional decomposition `d : FuncDecomp andIsingFamily k`, the independent set
`d.indep` is empty. -/
theorem andIsing_funcDecomp_indep_eq_empty {k : ℕ} (d : FuncDecomp andIsingFamily k) :
    d.indep = ∅ := by
  have hcard : Nat.card (andIsingFamily.solutionSet k) = 1 := by
    rw [andIsing_solutionSet_eq_singleton, Nat.card_unique]
  have hpow := d.natCard_solutionSet
  rw [hcard, Nat.card_eq_fintype_card, ZMod.card] at hpow
  have hzero : #d.indep = 0 := by
    by_contra hne
    have hge : 2 ≤ 2 ^ #d.indep := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ #d.indep := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hne)
    omega
  exact Finset.card_eq_zero.mp hzero

/-- In any functional decomposition `d : FuncDecomp andIsingFamily k`, the dependent set `d.dep`
equals `Finset.univ`. -/
theorem andIsing_funcDecomp_dep_eq_univ {k : ℕ} (d : FuncDecomp andIsingFamily k) :
    d.dep = Finset.univ := by
  have hun := d.union_univ
  rwa [andIsing_funcDecomp_indep_eq_empty d, Finset.empty_union] at hun

private lemma andIsing_funcDecomp_indepVerts_empty {V E : Type*} [DecidableEq V]
    {H : MultisetHypergraph V E} {e : E}
    (d : FuncDecomp andIsingFamily (H.inc e).card) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.indepVerts enum = ∅ := by
  rw [d.indepVerts_def, andIsing_funcDecomp_indep_eq_empty d, Finset.map_empty]

private lemma andIsing_funcDecomp_depVerts_eq {V E : Type*} [DecidableEq V]
    {H : MultisetHypergraph V E} {e : E}
    (d : FuncDecomp andIsingFamily (H.inc e).card) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    d.depVerts enum = H.edgeVerts e := by
  have h := d.indepVerts_union_depVerts enum
  rwa [andIsing_funcDecomp_indepVerts_empty d enum, Finset.empty_union] at h

private lemma andIsing_funcDecomp_sigma_eq_one {k : ℕ} (d : FuncDecomp andIsingFamily k)
    (sI : d.indep → ZMod 2) (j : d.dep) : d.sigma sI j = 1 := by
  have hphi := d.phi_extend_eq_one sI
  have hmem : d.extend sI ∈ andIsingFamily.solutionSet k :=
    (andIsingFamily.mem_solutionSet k _).mpr hphi
  rw [andIsing_solutionSet_eq_singleton, Set.mem_singleton_iff] at hmem
  have hj := congrFun hmem j.1
  rwa [d.extend_of_mem_dep sI j.2] at hj

private lemma mem_sdiff_depVerts_of_mem {V E : Type*} [DecidableEq V]
    {H : MultisetHypergraph V E} {e : E} (d : FuncDecomp andIsingFamily (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges) {v : V}
    (hv : v ∈ H.edgeVerts f \ H.edgeVerts e) :
    v ∈ H.verts \ d.depVerts enum := by
  rw [andIsing_funcDecomp_depVerts_eq d enum]
  exact Finset.mem_sdiff.mpr
    ⟨H.inc_subset_verts hf ((H.mem_edgeVerts f v).mp (Finset.mem_sdiff.mp hv).1),
      (Finset.mem_sdiff.mp hv).2⟩

private lemma andIsing_restrictedPhi_eq_sdiff {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} {e : E} (d : FuncDecomp andIsingFamily (H.inc e).card)
    (he : e ∈ H.edges) (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges)
    (s' : (H.verts \ d.depVerts enum : Finset V) → ZMod 2) :
    d.restrictedPhi he enum f s' =
      if ∀ (v : V) (hv : v ∈ H.edgeVerts f \ H.edgeVerts e),
          s' ⟨v, mem_sdiff_depVerts_of_mem d enum hf hv⟩ = 1
        then 1 else 0 := by
  rw [d.restrictedPhi_apply, andIsingFamily.inducedModel_phi_of_mem H hf,
    H.restrictState_def hf, andIsingFamily_evalMultiset]
  have hiff : (∀ x ∈ (H.inc f).pmap (fun v hv ↦ d.extendVerts he enum s' ⟨v, hv⟩)
      (H.inc_subset_verts hf), x = 1) ↔
      ∀ (v : V) (hv : v ∈ H.edgeVerts f \ H.edgeVerts e),
        s' ⟨v, mem_sdiff_depVerts_of_mem d enum hf hv⟩ = 1 := by
    simp only [Multiset.mem_pmap, forall_exists_index]
    constructor
    · intro h v hv
      have hvf : v ∈ H.inc f := (H.mem_edgeVerts f v).mp (Finset.mem_sdiff.mp hv).1
      have hve : v ∉ d.depVerts enum := by
        rw [andIsing_funcDecomp_depVerts_eq d enum]; exact (Finset.mem_sdiff.mp hv).2
      have heq := h _ v hvf rfl
      rwa [d.extendVerts_of_notMem he enum s' hve] at heq
    · intro h _ v hv rfl
      by_cases hve : v ∈ d.depVerts enum
      · rw [d.extendVerts_of_mem he enum s' hve, d.sigmaVerts_def]
        exact andIsing_funcDecomp_sigma_eq_one d _ _
      · rw [d.extendVerts_of_notMem he enum s' hve]
        have hv' : v ∈ H.edgeVerts f \ H.edgeVerts e := by
          rw [← andIsing_funcDecomp_depVerts_eq d enum]
          exact Finset.mem_sdiff.mpr ⟨(H.mem_edgeVerts f v).mpr hv, hve⟩
        exact h v hv'
  by_cases hp : ∀ (v : V) (hv : v ∈ H.edgeVerts f \ H.edgeVerts e),
      s' ⟨v, mem_sdiff_depVerts_of_mem d enum hf hv⟩ = 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr hp)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mp hc)).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]

/-- Proposition 5.27 (`prop:and_contraction`, contracted edge vertex set): for any loopless
hypergraph `H`, active edge `e ∈ H.edges`, functional decomposition `d`, and surviving edge
`f ∈ H.edges.erase e`, the contracted vertex set of `f` is `H.edgeVerts f \ H.edgeVerts e`. -/
theorem andIsing_contractEdgeVerts_eq_sdiff {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} {e : E} (d : FuncDecomp andIsingFamily (H.inc e).card)
    (hcc : andIsingFamily.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e) :
    d.contractEdgeVerts hcc hH he enum f = H.edgeVerts f \ H.edgeVerts e := by
  have hfH : f ∈ H.edges := (Finset.mem_erase.mp hf).2
  by_cases hemp : H.edgeVerts f \ H.edgeVerts e = ∅
  · rw [hemp]
    refine d.contractEdgeVerts_of_const hcc hH he enum f ⟨1, fun s' ↦ ?_⟩
    rw [andIsing_restrictedPhi_eq_sdiff d he enum hfH s']
    exact ite_eq_left_iff.mpr fun hc ↦
      (hc fun v hv ↦ (Finset.notMem_empty v (hemp ▸ hv)).elim).elim
  · have hne : (H.edgeVerts f \ H.edgeVerts e).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hsub : H.edgeVerts f \ H.edgeVerts e ⊆ H.verts \ d.depVerts enum :=
      fun _ hv ↦ mem_sdiff_depVerts_of_mem d enum hfH hv
    have hnc : ¬ ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → ZMod 2,
        d.restrictedPhi he enum f s' = c := by
      rintro ⟨c, hc⟩
      obtain ⟨v₀, hv₀⟩ := hne
      have h1 : d.restrictedPhi he enum f (fun _ ↦ 1) = 1 := by
        rw [andIsing_restrictedPhi_eq_sdiff d he enum hfH]
        exact ite_eq_left_iff.mpr fun h ↦ (h fun _ _ ↦ rfl).elim
      have h0 : d.restrictedPhi he enum f (fun _ ↦ 0) = 0 := by
        rw [andIsing_restrictedPhi_eq_sdiff d he enum hfH]
        exact ite_eq_right_iff.mpr fun h ↦ ((by decide : (0 : ZMod 2) ≠ 1) (h v₀ hv₀)).elim
      exact one_ne_zero (h1.symm.trans ((hc _).trans ((hc _).symm.trans h0)))
    refine d.contractEdgeVerts_eq_of_nonconst hcc hH he enum hf hnc hsub fun s' ↦ ?_
    rw [andIsing_restrictedPhi_eq_sdiff d he enum hfH s', andIsingFamily_evalMultiset]
    have hiff : (∀ (v : V) (hv : v ∈ H.edgeVerts f \ H.edgeVerts e),
          s' ⟨v, mem_sdiff_depVerts_of_mem d enum hfH hv⟩ = 1) ↔
        ∀ x ∈ (H.edgeVerts f \ H.edgeVerts e).val.pmap (fun v hv ↦ s' ⟨v, hv⟩) hsub, x = 1 := by
      simp only [Multiset.mem_pmap, Finset.mem_val]
      exact ⟨fun h _ ⟨v, hv, hx⟩ ↦ hx ▸ h v hv, fun h v hv ↦ h _ ⟨v, hv, rfl⟩⟩
    by_cases hp : ∀ (v : V) (hv : v ∈ H.edgeVerts f \ H.edgeVerts e),
        s' ⟨v, mem_sdiff_depVerts_of_mem d enum hfH hv⟩ = 1
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mp hp)).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mpr hc)).elim]

/-- Proposition 5.27 (`prop:and_contraction`, vertex set): the vertex set of the And Ising
contracted hypergraph `d.contractHypergraph hcc hH he enum` is `H.verts \ H.edgeVerts e`. -/
theorem andIsing_contractHypergraph_verts {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} {e : E} (d : FuncDecomp andIsingFamily (H.inc e).card)
    (hcc : andIsingFamily.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    (d.contractHypergraph hcc hH he enum).verts = H.verts \ H.edgeVerts e := by
  rw [d.contractHypergraph_verts, andIsing_funcDecomp_depVerts_eq d enum]

/-- Proposition 5.27 (`prop:and_contraction`, edge set): the edge set of the And Ising
contracted hypergraph `d.contractHypergraph hcc hH he enum` is `H.edges.erase e`. -/
theorem andIsing_contractHypergraph_edges {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} {e : E} (d : FuncDecomp andIsingFamily (H.inc e).card)
    (hcc : andIsingFamily.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) :
    (d.contractHypergraph hcc hH he enum).edges = H.edges.erase e :=
  d.contractHypergraph_edges hcc hH he enum

/-- Proposition 5.27 (`prop:and_contraction`, surviving hyperedges): for every
`f ∈ H.edges.erase e`, the contracted hyperedge in `d.contractHypergraph hcc hH he enum` has
vertex multiset `(H.edgeVerts f \ H.edgeVerts e).val`. -/
theorem andIsing_contractHypergraph_inc_of_mem {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} {e : E} (d : FuncDecomp andIsingFamily (H.inc e).card)
    (hcc : andIsingFamily.IsContractionClosedAt d) (hH : H.IsLoopless) (he : e ∈ H.edges)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {f : E} (hf : f ∈ H.edges.erase e) :
    (d.contractHypergraph hcc hH he enum).inc f = (H.edgeVerts f \ H.edgeVerts e).val := by
  rw [d.contractHypergraph_inc_of_mem hcc hH he enum hf,
    andIsing_contractEdgeVerts_eq_sdiff d hcc hH he enum hf]

end Contraction

end Papers.arxiv_2608_14628
