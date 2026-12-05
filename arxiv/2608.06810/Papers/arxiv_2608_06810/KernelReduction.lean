module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xucheng Bu, Lihua Feng, Lu Lu, Rongrong Lu,
   "A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families", arXiv:2608.06810,
   https://arxiv.org/abs/2608.06810. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06810/README.md.
-/

public import Papers.arxiv_2608_06810.Defs

/-!
# Cover-Kernel Reduction, Residual Covering, and Two-Section Connectedness (`arXiv:2608.06810`)

Formalizes the structural reduction of Section 3.1 (`prop:cover-kernel`), residual covering of
lifts and pure product layers, and two-section (`primalGraph`) connectedness of the canonical
Frankl and Hilton--Milner candidate families (`franklT`, `hiltonMilnerT`), under standard Lean
axioms.

## Main declarations

- **Maximal extension**: `IsMaximalTIntersecting`, `isMaximalTIntersecting_def`,
  `isMaximalTIntersecting_iff`, `exists_maximal_isNontriviallyTIntersecting`,
  `tTransversalNum_ge_succ_of_isNontriviallyTIntersecting`.
- **Cover-kernel reduction (`prop:cover-kernel`)**: `cover_kernel_case_ge`,
  `liftOf_edges_subset_of_tTransversalNum_eq`, `cover_kernel_case_eq`,
  `isIso_franklT_of_kernel_eq_completePlusOne`, `isIso_hiltonMilnerT_of_kernel_eq_rStar`.
- **Residual covering & canonical pure product layers**:
  `liftOf_sdiff_pureProductLayer_rStar`, `liftOf_sdiff_pureProductLayer_completePlusOne`,
  `pureProductLayer_frankl_edges_subset`, `franklT_sdiff_pureProductLayer_subset_tStar`,
  `pureProductLayer_hiltonMilner_edges_subset`, `hiltonMilnerT_sdiff_pureProductLayer_cover`.
- **Two-section connectedness**: `franklT_primalGraph_connected`,
  `hiltonMilnerT_primalGraph_connected`.

## Source correspondence

`SpectraHMFtheoremFinal.tex` (`arXiv:2608.06810`):
-  (lines 560--592): `IsMaximalTIntersecting`,
  `exists_maximal_isNontriviallyTIntersecting`,
  `tTransversalNum_ge_succ_of_isNontriviallyTIntersecting`.
-  (lines 594--734): `cover_kernel_case_ge`,
  `liftOf_edges_subset_of_tTransversalNum_eq`, `cover_kernel_case_eq`,
  `isIso_franklT_of_kernel_eq_completePlusOne`, `isIso_hiltonMilnerT_of_kernel_eq_rStar`.
- Section 4 (`lines 1307--1314`, `1659--1683`): `liftOf_sdiff_pureProductLayer_rStar`,
  `liftOf_sdiff_pureProductLayer_completePlusOne`, `pureProductLayer_frankl_edges_subset`,
  `franklT_sdiff_pureProductLayer_subset_tStar`, `pureProductLayer_hiltonMilner_edges_subset`,
  `hiltonMilnerT_sdiff_pureProductLayer_cover`.
- Section 4 (`lines 1386--1392`): `franklT_primalGraph_connected`,
  `hiltonMilnerT_primalGraph_connected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06810

open Finset TauCeti

/-! ### 1. Maximal `t`-intersecting extension and nontriviality bounds -/

section MaximalExtension

/-- A `k`-uniform hypergraph `G` on `V` is maximal `t`-intersecting if it is `t`-intersecting
and every `k`-subset of `V` that `t`-intersects every edge of `G` already belongs to `G.edges`. -/
@[expose] def IsMaximalTIntersecting {k : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph k V) (t : ℕ) : Prop :=
  G.IsTIntersecting t ∧ ∀ e : Finset V, #e = k → (∀ f ∈ G.edges, t ≤ #(e ∩ f)) → e ∈ G.edges

/-- Definitional unfolding of `IsMaximalTIntersecting`. -/
theorem isMaximalTIntersecting_def {k : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph k V) (t : ℕ) :
    IsMaximalTIntersecting G t =
      (G.IsTIntersecting t ∧
        ∀ e : Finset V, #e = k → (∀ f ∈ G.edges, t ≤ #(e ∩ f)) → e ∈ G.edges) :=
  rfl

/-- Characterization of `IsMaximalTIntersecting`. -/
@[grind =]
theorem isMaximalTIntersecting_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {t : ℕ} :
    IsMaximalTIntersecting G t ↔
      G.IsTIntersecting t ∧
        ∀ e : Finset V, #e = k → (∀ f ∈ G.edges, t ≤ #(e ∩ f)) → e ∈ G.edges :=
  Iff.rfl

/-- A maximal `t`-intersecting hypergraph is `t`-intersecting. -/
theorem IsMaximalTIntersecting.isTIntersecting {k t : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} (h : IsMaximalTIntersecting G t) : G.IsTIntersecting t :=
  h.1

/-- Any `k`-set `t`-intersecting every edge of a maximal `t`-intersecting hypergraph belongs to
its edge set. -/
theorem IsMaximalTIntersecting.mem_of_forall_le_card_inter {k t : ℕ} {V : Type*}
    [DecidableEq V] {G : UniformHypergraph k V} (h : IsMaximalTIntersecting G t)
    {e : Finset V} (he : #e = k) (hint : ∀ f ∈ G.edges, t ≤ #(e ∩ f)) : e ∈ G.edges :=
  h.2 e he hint

/-- Any nontrivially `t`-intersecting hypergraph on a ground set of size at least `t` has at
least one edge. -/
theorem edges_nonempty_of_isNontriviallyTIntersecting {k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {G : UniformHypergraph k V} (htV : t ≤ Fintype.card V)
    (hnt : G.edges.IsNontriviallyTIntersecting t) : G.edges.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using htV)
  exact hnt.not_isTriviallyTIntersecting
    ⟨T, hT, fun F hF ↦ absurd hF (by simp [hemp])⟩

/-- Nontrivial `t`-intersection on a ground set of size at least `t` forces `1 ≤ t` and
`t < k`. -/
theorem one_le_and_lt_of_isNontriviallyTIntersecting {k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {G : UniformHypergraph k V} (htV : t ≤ Fintype.card V)
    (hnt : G.edges.IsNontriviallyTIntersecting t) : 1 ≤ t ∧ t < k := by
  have hne : G.edges.Nonempty := edges_nonempty_of_isNontriviallyTIntersecting htV hnt
  have ht1 : 1 ≤ t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    subst h0
    exact hnt.not_isTriviallyTIntersecting ⟨∅, rfl, fun _ _ ↦ Finset.empty_subset _⟩
  have htk : t < k := by
    by_contra hkt
    obtain ⟨A, hA⟩ := hne
    have hAcard : #A = k := G.edge_card A hA
    have hAA : t ≤ #A := by simpa using hnt.isTIntersecting hA hA
    obtain ⟨T, hTA, hT⟩ := Finset.exists_subset_card_eq (s := A) hAA
    refine hnt.not_isTriviallyTIntersecting ⟨T, hT, fun B hB ↦ hTA.trans ?_⟩
    have hinter : t ≤ #(A ∩ B) := hnt.isTIntersecting hA hB
    have heq : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact heq ▸ Finset.inter_subset_right
  exact ⟨ht1, htk⟩

private lemma exists_maximal_isNontriviallyTIntersecting_aux {k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (m : ℕ) :
    ∀ G : UniformHypergraph k V,
      #((Finset.univ : Finset V).powersetCard k \ G.edges) = m →
      t ≤ Fintype.card V →
      G.edges.IsNontriviallyTIntersecting t →
      ∃ M : UniformHypergraph k V,
        G.edges ⊆ M.edges ∧ IsMaximalTIntersecting M t ∧
          M.edges.IsNontriviallyTIntersecting t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm htV hnt
    by_cases hmax : IsMaximalTIntersecting G t
    · exact ⟨G, Finset.Subset.rfl, hmax, hnt⟩
    · have ⟨_, htk⟩ := one_le_and_lt_of_isNontriviallyTIntersecting htV hnt
      have hGint : G.IsTIntersecting t := hnt.isTIntersecting
      rw [isMaximalTIntersecting_iff, not_and_or] at hmax
      have hnot := hmax.resolve_left (not_not.mpr hGint)
      push Not at hnot
      obtain ⟨e, hecard, heint, henot⟩ := hnot
      let G' : UniformHypergraph k V :=
        { edges := insert e G.edges
          edge_card := fun f hf ↦ by
            rcases Finset.mem_insert.mp hf with rfl | hfG
            · exact hecard
            · exact G.edge_card f hfG }
      have hG'sub : G.edges ⊆ G'.edges := Finset.subset_insert e G.edges
      have hG'int : G'.IsTIntersecting t := by
        rw [TauCeti.UniformHypergraph.isTIntersecting_iff]
        intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | haG <;>
          rcases Finset.mem_insert.mp hb with rfl | hbG
        · rw [Finset.inter_self, hecard]; omega
        · exact heint b hbG
        · rw [Finset.inter_comm]; exact heint a haG
        · exact hGint haG hbG
      have hG'nt : G'.edges.IsNontriviallyTIntersecting t := by
        rw [Finset.isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting]
        refine ⟨hG'int, fun htriv ↦ hnt.not_isTriviallyTIntersecting ?_⟩
        obtain ⟨T, hT, hTsub⟩ := htriv
        exact ⟨T, hT, fun f hf ↦ hTsub (hG'sub hf)⟩
      have heU : e ∈ (Finset.univ : Finset V).powersetCard k \ G.edges :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩, henot⟩
      have hsdiff : (Finset.univ : Finset V).powersetCard k \ G'.edges =
          ((Finset.univ : Finset V).powersetCard k \ G.edges).erase e := by
        ext f
        simp only [G', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
        tauto
      have hlt : #((Finset.univ : Finset V).powersetCard k \ G'.edges) < m := by
        have hpos : 0 < #((Finset.univ : Finset V).powersetCard k \ G.edges) :=
          Finset.card_pos.mpr ⟨e, heU⟩
        rw [hsdiff, Finset.card_erase_of_mem heU]
        omega
      obtain ⟨M, hMG', hMmax, hMnt⟩ := ih _ hlt G' rfl htV hG'nt
      exact ⟨M, hG'sub.trans hMG', hMmax, hMnt⟩

/-- Every nontrivially `t`-intersecting `k`-uniform hypergraph on a ground set of size at least
`t` extends to a maximal nontrivially `t`-intersecting `k`-uniform hypergraph. -/
theorem exists_maximal_isNontriviallyTIntersecting {k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (G : UniformHypergraph k V) (htV : t ≤ Fintype.card V)
    (hnt : G.edges.IsNontriviallyTIntersecting t) :
    ∃ M : UniformHypergraph k V,
      G.edges ⊆ M.edges ∧ IsMaximalTIntersecting M t ∧ M.edges.IsNontriviallyTIntersecting t :=
  exists_maximal_isNontriviallyTIntersecting_aux
    #((Finset.univ : Finset V).powersetCard k \ G.edges) G rfl htV hnt

/-- Every nontrivially `t`-intersecting `k`-uniform hypergraph on a ground set of size at least
`t` has `t`-transversal number at least `t + 1`. -/
theorem tTransversalNum_ge_succ_of_isNontriviallyTIntersecting {k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {G : UniformHypergraph k V} (htV : t ≤ Fintype.card V)
    (hnt : G.edges.IsNontriviallyTIntersecting t) :
    (t + 1 : ℕ∞) ≤ G.tTransversalNum t := by
  have hne : G.edges.Nonempty := edges_nonempty_of_isNontriviallyTIntersecting htV hnt
  obtain ⟨A, hA⟩ := hne
  rw [TauCeti.UniformHypergraph.le_tTransversalNum_iff]
  intro T hT
  have hle_cast : ((t + 1 : ℕ) : ℕ∞) ≤ (#T : ℕ∞) ↔ t + 1 ≤ #T := Nat.cast_le
  rw [show (t + 1 : ℕ∞) = ((t + 1 : ℕ) : ℕ∞) by push_cast; rfl, hle_cast]
  by_contra hTlt
  have hTle : #T ≤ t := by omega
  have hTA : t ≤ #(T ∩ A) := hT hA
  have hTeq : #T = t := by
    have h1 : #(T ∩ A) ≤ #T := Finset.card_le_card Finset.inter_subset_left
    omega
  refine hnt.not_isTriviallyTIntersecting ⟨T, hTeq, fun B hB ↦ ?_⟩
  have hTB : t ≤ #(T ∩ B) := hT hB
  have hsub : T ∩ B = T :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact hsub ▸ Finset.inter_subset_right

end MaximalExtension

/-! ### 2. Cover-kernel reduction (`prop:cover-kernel`) -/

section CoverKernel

private lemma card_inter_insert_le {V : Type*} [DecidableEq V] (A S : Finset V) (x : V) :
    #(A ∩ insert x S) ≤ #(A ∩ S) + 1 := by
  refine (Finset.card_le_card fun v hv ↦ ?_).trans (Finset.card_insert_le x (A ∩ S))
  obtain ⟨hvA, hvS⟩ := Finset.mem_inter.mp hv
  rcases Finset.mem_insert.mp hvS with rfl | hvS'
  · exact Finset.mem_insert_self v _
  · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvA, hvS'⟩)

private lemma mem_of_card_inter_insert_ge {V : Type*} [DecidableEq V] {A S : Finset V}
    {t : ℕ} {x : V} (hx : #(A ∩ S) < t) (hge : t ≤ #(insert x S ∩ A)) : x ∈ A := by
  rw [Finset.inter_comm] at hge
  by_contra hxA
  have hinter : A ∩ insert x S = A ∩ S := by
    ext v; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hvA, rfl | hvS⟩
      · exact (hxA hvA).elim
      · exact ⟨hvA, hvS⟩
    · rintro ⟨hvA, hvS⟩; exact ⟨hvA, Or.inr hvS⟩
  rw [hinter] at hge
  omega

private lemma eq_insert_of_subset_card_succ {V : Type*} [DecidableEq V] {K X : Finset V}
    {t : ℕ} (hXK : X ⊆ K) (hK : #K = t + 1) (hX : #X = t) :
    ∃ y ∈ K, y ∉ X ∧ K = insert y X := by
  have hdiff : #(K \ X) = 1 := by
    have := Finset.card_sdiff_add_card_inter K X
    rw [Finset.inter_eq_right.mpr hXK, hK, hX] at this; omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff
  have hyK : y ∈ K := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
  have hyX : y ∉ X := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).2
  refine ⟨y, hyK, hyX, ?_⟩
  ext v; simp only [Finset.mem_insert]
  constructor
  · intro hv
    by_cases hvX : v ∈ X
    · exact Or.inr hvX
    · left; have : v ∈ K \ X := Finset.mem_sdiff.mpr ⟨hv, hvX⟩
      rwa [hy_eq, Finset.mem_singleton] at this
  · rintro (rfl | hvX)
    · exact hyK
    · exact hXK hvX

private lemma eq_union_erase_of_inter_card {V : Type*} [DecidableEq V] {F X Y : Finset V}
    {k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hF : #F = k) (hX : #X = t) (hY : #Y = k - t + 1)
    (hXY : Disjoint X Y) (hYF : Y ⊆ F) (hFX : #(F ∩ X) = t - 1) :
    ∃ x ∈ X, F = (X ∪ Y).erase x := by
  have hdiff : #(X \ (F ∩ X)) = 1 := by
    have := Finset.card_sdiff_add_card_inter X (F ∩ X)
    rw [Finset.inter_eq_right.mpr Finset.inter_subset_right, hX, hFX] at this; omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff
  have hxX : x ∈ X := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
  have hxF : x ∉ F := fun h ↦
    (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2 (Finset.mem_inter.mpr ⟨h, hxX⟩)
  refine ⟨x, hxX, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hvF
    rw [Finset.mem_erase, Finset.mem_union]
    refine ⟨fun h ↦ hxF (h ▸ hvF), ?_⟩
    by_cases hvY : v ∈ Y
    · exact Or.inr hvY
    · left; by_contra hvX
      have hdisj : Disjoint (F ∩ X) Y := hXY.mono_left Finset.inter_subset_right
      have hsub : (F ∩ X) ∪ Y ⊆ F := Finset.union_subset Finset.inter_subset_left hYF
      have hcard : #((F ∩ X) ∪ Y) = k := by
        rw [Finset.card_union_of_disjoint hdisj, hFX, hY]; omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hF, hcard])
      rcases Finset.mem_union.mp (heq ▸ hvF) with hvFX | hvY'
      · exact hvX (Finset.mem_inter.mp hvFX).2
      · exact hvY hvY'
  · rw [Finset.card_erase_of_mem (Finset.mem_union_left Y hxX),
      Finset.card_union_of_disjoint hXY, hX, hY, hF]; omega

private lemma exists_sdiff_witness_of_lt {k t : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} (hG : G.IsTIntersecting t) {F B S : Finset V}
    (hF : F ∈ G.edges) (hB : B ∈ G.edges) (hBS : #(B ∩ S) < t) :
    (F ∩ (B \ S)).Nonempty := by
  have hFB : t ≤ #(F ∩ B) := hG hF hB
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : F ∩ B ⊆ B ∩ S := fun z hz ↦ by
    obtain ⟨hzF, hzB⟩ := Finset.mem_inter.mp hz
    by_cases hzS : z ∈ S
    · exact Finset.mem_inter.mpr ⟨hzB, hzS⟩
    · exact absurd (Finset.mem_inter.mpr ⟨hzF, Finset.mem_sdiff.mpr ⟨hzB, hzS⟩⟩)
        (hemp ▸ Finset.notMem_empty z)
  have := (Finset.card_le_card hsub).trans_lt hBS
  omega

/-- Case `(i)` of `prop:cover-kernel`: if `τ_t(G) ≥ t + 2`, then `G` is covered by at most
`constB0 k t` full `k`-uniform `(t + 2)`-stars. -/
theorem cover_kernel_case_ge {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph k V} (hmax : IsMaximalTIntersecting G t)
    (hnt : G.edges.IsNontriviallyTIntersecting t) (htau : (t + 2 : ℕ∞) ≤ G.tTransversalNum t)
    (htV : t ≤ Fintype.card V) :
    ∃ C : Finset (Finset V),
      #C ≤ constB0 k t ∧ (∀ T ∈ C, #T = t + 2) ∧
        G.edges ⊆ C.biUnion fun T ↦ (tStar T k).edges := by
  classical
  obtain ⟨A, hA⟩ := edges_nonempty_of_isNontriviallyTIntersecting htV hnt
  have hAcard : #A = k := G.edge_card A hA
  have hnot_tt : ∀ T : Finset V, #T ≤ t + 1 → ¬ G.IsTTransversal t T := fun T hTc hT ↦ by
    have hle := htau.trans hT.tTransversalNum_le
    rw [show (t + 2 : ℕ∞) = ((t + 2 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le] at hle
    omega
  have hexB : ∀ T : Finset V, ¬ G.IsTTransversal t T → ∃ B ∈ G.edges, #(B ∩ T) < t := by
    intro T hT
    rw [TauCeti.UniformHypergraph.isTTransversal_iff] at hT
    push Not at hT
    obtain ⟨B, hB, hlt⟩ := hT
    exact ⟨B, hB, by rwa [Finset.inter_comm]⟩
  let witnessB : Finset V → Finset V := fun T ↦
    if h : G.IsTTransversal t T then ∅ else Classical.choose (hexB T h)
  have hwB_spec : ∀ {T : Finset V} (h : ¬ G.IsTTransversal t T),
      witnessB T ∈ G.edges ∧ #(witnessB T ∩ T) < t := fun {T} h ↦ by
    simpa [witnessB, h] using Classical.choose_spec (hexB T h)
  let innerSet : Finset V → Finset (Finset V) := fun S ↦
    if G.IsTTransversal t S then ∅ else (witnessB S \ S).image fun y ↦ insert y S
  have hinner_card : ∀ S : Finset V, #(innerSet S) ≤ k := fun S ↦ by
    dsimp only [innerSet]; split_ifs with h
    · simp
    · refine Finset.card_image_le.trans ((Finset.card_le_card Finset.sdiff_subset).trans ?_)
      rw [G.edge_card _ (hwB_spec h).1]
  let outerSet : Finset V → Finset (Finset V) := fun T ↦
    if G.IsTTransversal t T then ∅ else (witnessB T \ T).biUnion fun x ↦ innerSet (insert x T)
  have houter_card : ∀ T : Finset V, #(outerSet T) ≤ k ^ 2 := fun T ↦ by
    dsimp only [outerSet]; split_ifs with h
    · simp
    · calc #((witnessB T \ T).biUnion fun x ↦ innerSet (insert x T))
          ≤ ∑ x ∈ witnessB T \ T, #(innerSet (insert x T)) := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ witnessB T \ T, k := Finset.sum_le_sum fun x _ ↦ hinner_card (insert x T)
        _ = #(witnessB T \ T) * k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ #(witnessB T) * k :=
            Nat.mul_le_mul_right k (Finset.card_le_card Finset.sdiff_subset)
        _ = k ^ 2 := by rw [G.edge_card _ (hwB_spec h).1, pow_two]
  let C : Finset (Finset V) := (A.powersetCard t).biUnion outerSet
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [constB0_def]
    calc #C ≤ ∑ T ∈ A.powersetCard t, #(outerSet T) := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ A.powersetCard t, k ^ 2 := Finset.sum_le_sum fun T _ ↦ houter_card T
      _ = #(A.powersetCard t) * k ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = k.choose t * k ^ 2 := by rw [Finset.card_powersetCard, hAcard]
  · intro S hS
    obtain ⟨T, hTA, hSouter⟩ := Finset.mem_biUnion.mp hS
    have hTcard : #T = t := (Finset.mem_powersetCard.mp hTA).2
    have hTnot : ¬ G.IsTTransversal t T := hnot_tt T (by omega)
    dsimp only [outerSet] at hSouter
    split_ifs at hSouter
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at hSouter
    obtain ⟨x, ⟨_, hxT⟩, hSinner⟩ := hSouter
    have hxTcard : #(insert x T) = t + 1 := by rw [Finset.card_insert_of_notMem hxT, hTcard]
    have hTxnot : ¬ G.IsTTransversal t (insert x T) := hnot_tt (insert x T) (by omega)
    dsimp only [innerSet] at hSinner
    split_ifs at hSinner
    simp only [Finset.mem_image, Finset.mem_sdiff] at hSinner
    obtain ⟨y, ⟨_, hyTx⟩, rfl⟩ := hSinner
    rw [Finset.card_insert_of_notMem hyTx, hxTcard]
  · intro F hF
    obtain ⟨T, hTAF, hTcard⟩ := Finset.exists_subset_card_eq (hmax.isTIntersecting hA hF)
    have hTmem : T ∈ A.powersetCard t :=
      Finset.mem_powersetCard.mpr ⟨hTAF.trans Finset.inter_subset_left, hTcard⟩
    have hTF : T ⊆ F := hTAF.trans Finset.inter_subset_right
    have hTnot : ¬ G.IsTTransversal t T := hnot_tt T (by omega)
    obtain ⟨hBTmem, hBTinter⟩ := hwB_spec hTnot
    obtain ⟨x, hx⟩ := exists_sdiff_witness_of_lt hmax.isTIntersecting hF hBTmem hBTinter
    obtain ⟨hxF, hxBT⟩ := Finset.mem_inter.mp hx
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hxBT).2
    have hxTF : insert x T ⊆ F := Finset.insert_subset_iff.mpr ⟨hxF, hTF⟩
    have hxTcard : #(insert x T) = t + 1 := by rw [Finset.card_insert_of_notMem hxT, hTcard]
    have hTxnot : ¬ G.IsTTransversal t (insert x T) := hnot_tt (insert x T) (by omega)
    obtain ⟨hCTxmem, hCTxinter⟩ := hwB_spec hTxnot
    obtain ⟨y, hy⟩ := exists_sdiff_witness_of_lt hmax.isTIntersecting hF hCTxmem hCTxinter
    obtain ⟨hyF, hyCTx⟩ := Finset.mem_inter.mp hy
    have hSmem : insert y (insert x T) ∈ C := by
      refine Finset.mem_biUnion.mpr ⟨T, hTmem, ?_⟩
      dsimp only [outerSet]
      split_ifs
      refine Finset.mem_biUnion.mpr ⟨x, hxBT, ?_⟩
      dsimp only [innerSet]
      split_ifs
      exact Finset.mem_image.mpr ⟨y, hyCTx, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨insert y (insert x T), hSmem,
      mem_edges_tStar.mpr ⟨G.edge_card F hF, Finset.insert_subset_iff.mpr ⟨hyF, hxTF⟩⟩⟩

/-- Every `k`-set containing a `(t + 1)`-kernel edge `t`-intersects every edge of `G`, and hence
lies in `G.edges` when `G` is maximal `t`-intersecting. -/
theorem liftOf_edges_subset_of_tTransversalNum_eq {k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {G : UniformHypergraph k V} (hmax : IsMaximalTIntersecting G t) :
    (liftOf (kernelOf G (t + 1) t) k).edges ⊆ G.edges := by
  intro F hF
  rw [mem_edges_liftOf] at hF
  obtain ⟨hFk, T, hTK, hTF⟩ := hF
  rw [mem_edges_kernelOf] at hTK
  refine hmax.mem_of_forall_le_card_inter hFk fun H hH ↦ ?_
  exact (hTK.2 hH).trans (Finset.card_le_card (Finset.inter_subset_inter hTF Finset.Subset.rfl))

private lemma kernel_isTIntersecting_of_ge {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (h2k : 2 * k + 2 ≤ Fintype.card V) {G : UniformHypergraph k V}
    (hmax : IsMaximalTIntersecting G t) (htk : t < k) :
    (kernelOf G (t + 1) t).IsTIntersecting t := by
  rw [TauCeti.UniformHypergraph.isTIntersecting_iff]
  intro T₁ hT₁ T₂ hT₂
  by_contra hlt
  rw [mem_edges_kernelOf] at hT₁ hT₂
  have hun : #(T₁ ∪ T₂) ≤ 2 * t + 2 := by
    have := Finset.card_union_add_card_inter T₁ T₂
    rw [hT₁.1, hT₂.1] at this; omega
  have hrem₁ : k - (t + 1) ≤ #(Finset.univ \ (T₁ ∪ T₂)) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨D₁, hD₁sub, hD₁card⟩ := Finset.exists_subset_card_eq hrem₁
  have hrem₂ : k - (t + 1) ≤ #((Finset.univ \ (T₁ ∪ T₂)) \ D₁) := by
    rw [Finset.card_sdiff_of_subset hD₁sub,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hD₁card]; omega
  obtain ⟨D₂, hD₂sub, hD₂card⟩ := Finset.exists_subset_card_eq hrem₂
  have hdisj₁ : Disjoint T₁ D₁ := Finset.disjoint_left.mpr fun v hv₁ hvD₁ ↦
    (Finset.mem_sdiff.mp (hD₁sub hvD₁)).2 (Finset.mem_union_left T₂ hv₁)
  have hdisj₂ : Disjoint T₂ D₂ := Finset.disjoint_left.mpr fun v hv₂ hvD₂ ↦
    (Finset.mem_sdiff.mp (hD₂sub.trans Finset.sdiff_subset hvD₂)).2
      (Finset.mem_union_right T₁ hv₂)
  have hG₁card : #(T₁ ∪ D₁) = k := by
    rw [Finset.card_union_of_disjoint hdisj₁, hT₁.1, hD₁card]; omega
  have hG₂card : #(T₂ ∪ D₂) = k := by
    rw [Finset.card_union_of_disjoint hdisj₂, hT₂.1, hD₂card]; omega
  have hG₁mem : T₁ ∪ D₁ ∈ G.edges := hmax.mem_of_forall_le_card_inter hG₁card fun F hF ↦
    (hT₁.2 hF).trans
      (Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_left Finset.Subset.rfl))
  have hG₂mem : T₂ ∪ D₂ ∈ G.edges := hmax.mem_of_forall_le_card_inter hG₂card fun F hF ↦
    (hT₂.2 hF).trans
      (Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_left Finset.Subset.rfl))
  have hGinter : (T₁ ∪ D₁) ∩ (T₂ ∪ D₂) ⊆ T₁ ∩ T₂ := fun v hv ↦ by
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp hv₁ with hvT₁ | hvD₁ <;>
      rcases Finset.mem_union.mp hv₂ with hvT₂ | hvD₂
    · exact Finset.mem_inter.mpr ⟨hvT₁, hvT₂⟩
    · exact absurd hvT₁ (fun h ↦ (Finset.mem_sdiff.mp (hD₂sub.trans Finset.sdiff_subset hvD₂)).2
        (Finset.mem_union_left T₂ h))
    · exact absurd hvT₂ (fun h ↦ (Finset.mem_sdiff.mp (hD₁sub hvD₁)).2
        (Finset.mem_union_right T₁ h))
    · exact absurd hvD₁ (Finset.mem_sdiff.mp (hD₂sub hvD₂)).2
  have := hmax.isTIntersecting hG₁mem hG₂mem
  have := Finset.card_le_card hGinter
  omega

private lemma cover_kernel_case_eq_sdiff {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph k V} (hmax : IsMaximalTIntersecting G t)
    (htau : G.tTransversalNum t = (t + 1 : ℕ∞)) (hKne : (kernelOf G (t + 1) t).edges.Nonempty) :
    ∃ C : Finset (Finset V),
      #C ≤ constBR k t ∧ (∀ T ∈ C, #T = t + 2) ∧
        (G.edges \ (liftOf (kernelOf G (t + 1) t) k).edges) ⊆
          C.biUnion fun T ↦ (tStar T k).edges := by
  classical
  set K := kernelOf G (t + 1) t
  obtain ⟨T₀, hT₀K⟩ := hKne
  have hT₀mem := mem_edges_kernelOf.mp hT₀K
  have hnot_tt_t : ∀ S : Finset V, #S ≤ t → ¬ G.IsTTransversal t S := fun S hSc hS ↦ by
    have hle := hS.tTransversalNum_le
    rw [htau, show (t + 1 : ℕ∞) = ((t + 1 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le] at hle
    omega
  have hexW : ∀ S : Finset V, ¬ G.IsTTransversal t S → ∃ B ∈ G.edges, #(B ∩ S) < t := by
    intro S hS
    rw [TauCeti.UniformHypergraph.isTTransversal_iff] at hS
    push Not at hS
    obtain ⟨B, hB, hlt⟩ := hS
    exact ⟨B, hB, by rwa [Finset.inter_comm]⟩
  let witnessW : Finset V → Finset V := fun S ↦
    if h : G.IsTTransversal t S then ∅ else Classical.choose (hexW S h)
  have hwW_spec : ∀ {S : Finset V} (h : ¬ G.IsTTransversal t S),
      witnessW S ∈ G.edges ∧ #(witnessW S ∩ S) < t := fun {S} h ↦ by
    simpa [witnessW, h] using Classical.choose_spec (hexW S h)
  let innerC : Finset V → Finset (Finset V) := fun S ↦
    if G.IsTTransversal t S then ∅ else (witnessW S \ S).image fun y ↦ insert y S
  have hinnerC_card : ∀ S : Finset V, #(innerC S) ≤ k := fun S ↦ by
    dsimp only [innerC]; split_ifs with h
    · simp
    · refine Finset.card_image_le.trans ((Finset.card_le_card Finset.sdiff_subset).trans ?_)
      rw [G.edge_card _ (hwW_spec h).1]
  let branchC : V → Finset (Finset V) := fun i ↦
    let S := T₀.erase i
    if G.IsTTransversal t S then ∅ else (witnessW S \ S).biUnion fun x ↦ innerC (insert x S)
  have hbranchC_card : ∀ i ∈ T₀, #(branchC i) ≤ k ^ 2 := fun i _ ↦ by
    dsimp only [branchC]; split_ifs with hS
    · simp
    · calc #((witnessW (T₀.erase i) \ T₀.erase i).biUnion fun x ↦ innerC (insert x (T₀.erase i)))
          ≤ ∑ x ∈ witnessW (T₀.erase i) \ T₀.erase i, #(innerC (insert x (T₀.erase i))) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ witnessW (T₀.erase i) \ T₀.erase i, k :=
            Finset.sum_le_sum fun x _ ↦ hinnerC_card _
        _ = #(witnessW (T₀.erase i) \ T₀.erase i) * k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ #(witnessW (T₀.erase i)) * k :=
            Nat.mul_le_mul_right k (Finset.card_le_card Finset.sdiff_subset)
        _ = k ^ 2 := by rw [G.edge_card _ (hwW_spec hS).1, pow_two]
  let C : Finset (Finset V) := T₀.biUnion branchC
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [constBR_def]
    calc #C ≤ ∑ i ∈ T₀, #(branchC i) := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ T₀, k ^ 2 := Finset.sum_le_sum hbranchC_card
      _ = #T₀ * k ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = (t + 1) * k ^ 2 := by rw [hT₀mem.1]
  · intro U hU
    obtain ⟨i, hiT₀, hUbr⟩ := Finset.mem_biUnion.mp hU
    have hScard : #(T₀.erase i) = t := by rw [Finset.card_erase_of_mem hiT₀, hT₀mem.1]; omega
    have hSnot : ¬ G.IsTTransversal t (T₀.erase i) := hnot_tt_t (T₀.erase i) (by omega)
    dsimp only [branchC] at hUbr
    split_ifs at hUbr
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at hUbr
    obtain ⟨x, ⟨_, hxS⟩, hUin⟩ := hUbr
    have hxScard : #(insert x (T₀.erase i)) = t + 1 := by
      rw [Finset.card_insert_of_notMem hxS, hScard]
    dsimp only [innerC] at hUin
    split_ifs at hUin with hSx
    · exact absurd hUin (Finset.notMem_empty _)
    · simp only [Finset.mem_image, Finset.mem_sdiff] at hUin
      obtain ⟨y, ⟨_, hySx⟩, rfl⟩ := hUin
      rw [Finset.card_insert_of_notMem hySx, hxScard]
  · intro F hF
    obtain ⟨hFG, hFnL⟩ := Finset.mem_sdiff.mp hF
    have hFk : #F = k := G.edge_card F hFG
    have hFT₀_ge : t ≤ #(F ∩ T₀) := by rw [Finset.inter_comm]; exact hT₀mem.2 hFG
    have hT₀notF : ¬ T₀ ⊆ F := fun hsub ↦ hFnL (mem_edges_liftOf.mpr ⟨hFk, T₀, hT₀K, hsub⟩)
    have hFT₀_lt : #(F ∩ T₀) < #T₀ :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
        fun h ↦ hT₀notF (h ▸ Finset.inter_subset_left)⟩)
    have hFT₀_eq : #(F ∩ T₀) = t := by rw [hT₀mem.1] at hFT₀_lt; omega
    obtain ⟨i, hiT₀, _, hT₀_eq⟩ := eq_insert_of_subset_card_succ
      (Finset.inter_subset_right : F ∩ T₀ ⊆ T₀) hT₀mem.1 hFT₀_eq
    have hiF : i ∉ F := fun hiF' ↦ by
      have hiFT₀ : i ∈ F ∩ T₀ := Finset.mem_inter.mpr ⟨hiF', hiT₀⟩
      have : i ∉ F ∩ T₀ := by
        intro h
        have h1 : #(insert i (F ∩ T₀)) = #(F ∩ T₀) := by rw [Finset.insert_eq_of_mem h]
        rw [← hT₀_eq, hT₀mem.1, hFT₀_eq] at h1; omega
      exact this hiFT₀
    have hS_eq : T₀.erase i = F ∩ T₀ := by
      nth_rw 1 [hT₀_eq]
      rw [Finset.erase_insert (fun h ↦ hiF (Finset.mem_inter.mp h).1)]
    let S := T₀.erase i
    have hSF : S ⊆ F := show T₀.erase i ⊆ F from hS_eq ▸ Finset.inter_subset_left
    have hScard : #S = t := by rw [Finset.card_erase_of_mem hiT₀, hT₀mem.1]; omega
    have hSnot : ¬ G.IsTTransversal t S := hnot_tt_t S (by omega)
    obtain ⟨hBSmem, hBSinter⟩ := hwW_spec hSnot
    obtain ⟨x, hx⟩ := exists_sdiff_witness_of_lt hmax.isTIntersecting hFG hBSmem hBSinter
    obtain ⟨hxF, hxBS⟩ := Finset.mem_inter.mp hx
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hxBS).2
    have hxSF : insert x S ⊆ F := Finset.insert_subset_iff.mpr ⟨hxF, hSF⟩
    have hxScard : #(insert x S) = t + 1 := by rw [Finset.card_insert_of_notMem hxS, hScard]
    have hSxnot : ¬ G.IsTTransversal t (insert x S) := fun htr ↦
      hFnL (mem_edges_liftOf.mpr ⟨hFk, insert x S, mem_edges_kernelOf.mpr ⟨hxScard, htr⟩, hxSF⟩)
    obtain ⟨hCSxmem, hCSxinter⟩ := hwW_spec hSxnot
    obtain ⟨y, hy⟩ := exists_sdiff_witness_of_lt hmax.isTIntersecting hFG hCSxmem hCSxinter
    obtain ⟨hyF, hyCSx⟩ := Finset.mem_inter.mp hy
    have hUmem : insert y (insert x S) ∈ C := by
      refine Finset.mem_biUnion.mpr ⟨i, hiT₀, ?_⟩
      dsimp only [branchC]
      split_ifs with hS
      · exact (hSnot hS).elim
      · refine Finset.mem_biUnion.mpr ⟨x, hxBS, ?_⟩
        dsimp only [innerC]
        split_ifs with hSx
        · exact (hSxnot hSx).elim
        · exact Finset.mem_image.mpr ⟨y, hyCSx, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨insert y (insert x S), hUmem,
      mem_edges_tStar.mpr ⟨hFk, Finset.insert_subset_iff.mpr ⟨hyF, hxSF⟩⟩⟩

private lemma kernel_classification {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (h2k : 2 * k + 2 ≤ Fintype.card V) {G : UniformHypergraph k V}
    (ht1 : 1 ≤ t) (htk : t < k) (htau : G.tTransversalNum t = (t + 1 : ℕ∞))
    (hKne : (kernelOf G (t + 1) t).edges.Nonempty)
    (hKint : (kernelOf G (t + 1) t).IsTIntersecting t) :
    (∃ Z : Finset V, #Z = t + 2 ∧
      (kernelOf G (t + 1) t).edges ⊆ (completePlusOne Z (t + 1)).edges) ∨
    (∃ X Y : Finset V, #X = t ∧ #Y = k - t + 1 ∧ Disjoint X Y ∧
      (kernelOf G (t + 1) t).edges ⊆ (rStar X Y (t + 1)).edges) := by
  set K := kernelOf G (t + 1) t
  by_cases hcardK : #K.edges ≤ 1
  · right
    obtain ⟨T, hTK⟩ := hKne
    have hK_eq : K.edges = {T} := by
      ext E
      refine ⟨fun hE ↦ ?_, fun hE ↦ (Finset.mem_singleton.mp hE) ▸ hTK⟩
      by_contra hET
      have hne : E ≠ T := fun h ↦ hET (h ▸ Finset.mem_singleton_self T)
      have := Finset.one_lt_card.mpr ⟨T, hTK, E, hE, hne.symm⟩
      omega
    have hTcard : #T = t + 1 := (mem_edges_kernelOf.mp hTK).1
    obtain ⟨y, hyT⟩ := Finset.card_pos.mp (by rw [hTcard]; omega : 0 < #T)
    let X := T.erase y
    have hXcard : #X = t := by rw [Finset.card_erase_of_mem hyT, hTcard]; omega
    have hyX : y ∉ X := Finset.notMem_erase y T
    have hrem : k - t ≤ #((Finset.univ \ X).erase y) := by
      have hyUX : y ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyX⟩
      rw [Finset.card_erase_of_mem hyUX, Finset.card_sdiff_of_subset (Finset.subset_univ X),
        Finset.card_univ, hXcard]; omega
    obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hrem
    let Y := insert y Y'
    have hyY' : y ∉ Y' := fun h ↦ Finset.notMem_erase y _ (hY'sub h)
    have hYcard : #Y = k - t + 1 := by rw [Finset.card_insert_of_notMem hyY', hY'card]
    have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun v hvX hvY ↦ by
      rcases Finset.mem_insert.mp hvY with rfl | hvY'
      · exact hyX hvX
      · exact (Finset.mem_sdiff.mp (Finset.erase_subset y _ (hY'sub hvY'))).2 hvX
    refine ⟨X, Y, hXcard, hYcard, hXY, fun E hE ↦ ?_⟩
    rw [hK_eq, Finset.mem_singleton] at hE; subst hE
    rw [mem_edges_rStar hXcard hXY rfl]
    exact ⟨y, Finset.mem_insert_self y Y', (Finset.insert_erase hyT).symm⟩
  · obtain ⟨K₁, hK₁, K₂, hK₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #K.edges)
    have hK₁card : #K₁ = t + 1 := (mem_edges_kernelOf.mp hK₁).1
    have hK₂card : #K₂ = t + 1 := (mem_edges_kernelOf.mp hK₂).1
    have h12_ge : t ≤ #(K₁ ∩ K₂) := hKint hK₁ hK₂
    have h12_lt : #(K₁ ∩ K₂) < t + 1 := by
      by_contra hge
      have h1 : K₁ ∩ K₂ = K₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : K₁ ∩ K₂ = K₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (h1.symm.trans h2)
    have h12_eq : #(K₁ ∩ K₂) = t := by omega
    let X := K₁ ∩ K₂
    have hXcard : #X = t := h12_eq
    obtain ⟨a, haK₁, haX, hK₁_eq⟩ :=
      eq_insert_of_subset_card_succ Finset.inter_subset_left hK₁card hXcard
    obtain ⟨b, hbK₂, hbX, hK₂_eq⟩ :=
      eq_insert_of_subset_card_succ Finset.inter_subset_right hK₂card hXcard
    have hab : a ≠ b := fun h ↦ by subst h; exact hne (hK₁_eq.trans hK₂_eq.symm)
    by_cases hallX : ∀ E ∈ K.edges, X ⊆ E
    · right
      have hnotX : ¬ G.IsTTransversal t X := fun htr ↦ by
        have hle := htr.tTransversalNum_le
        rw [htau, hXcard, show (t + 1 : ℕ∞) = ((t + 1 : ℕ) : ℕ∞) by push_cast; rfl,
          Nat.cast_le] at hle
        omega
      rw [TauCeti.UniformHypergraph.isTTransversal_iff] at hnotX
      push Not at hnotX
      obtain ⟨G₀, hG₀mem, hG₀X⟩ := hnotX
      rw [Finset.inter_comm] at hG₀X
      have hG₀card : #G₀ = k := G.edge_card G₀ hG₀mem
      have haG₀ : a ∈ G₀ := by
        have htr := (mem_edges_kernelOf.mp hK₁).2 hG₀mem
        rw [hK₁_eq] at htr
        exact mem_of_card_inter_insert_ge hG₀X htr
      have hG₀X_eq : #(G₀ ∩ X) = t - 1 := by
        have htr := (mem_edges_kernelOf.mp hK₁).2 hG₀mem
        rw [Finset.inter_comm, hK₁_eq] at htr
        change t ≤ #(G₀ ∩ insert a X) at htr
        have hle := card_inter_insert_le G₀ X a
        omega
      let Y := G₀ \ X
      have hXY : Disjoint X Y := _root_.disjoint_sdiff_self_right
      have hYcard : #Y = k - t + 1 := by
        have hadd : #Y + #(G₀ ∩ X) = #G₀ := Finset.card_sdiff_add_card_inter G₀ X
        rw [hG₀card, hG₀X_eq] at hadd; omega
      refine ⟨X, Y, hXcard, hYcard, hXY, fun E hEK ↦ ?_⟩
      have hEKmem := mem_edges_kernelOf.mp hEK
      obtain ⟨y, hyE, hyX, hE_eq⟩ :=
        eq_insert_of_subset_card_succ (hallX E hEK) hEKmem.1 hXcard
      have hyG₀ : y ∈ G₀ := by
        have htr := hEKmem.2 hG₀mem
        rw [hE_eq] at htr
        exact mem_of_card_inter_insert_ge hG₀X htr
      rw [mem_edges_rStar hXcard hXY rfl]
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hyG₀, hyX⟩, hE_eq⟩
    · left
      push Not at hallX
      obtain ⟨K₃, hK₃, hnotXK₃⟩ := hallX
      have hK₃card : #K₃ = t + 1 := (mem_edges_kernelOf.mp hK₃).1
      have hK₃X_lt : #(K₃ ∩ X) < t := by
        rw [← hXcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
          fun h ↦ hnotXK₃ (h ▸ Finset.inter_subset_left)⟩)
      have haK₃ : a ∈ K₃ := by
        have h := hKint hK₁ hK₃
        rw [hK₁_eq] at h
        exact mem_of_card_inter_insert_ge hK₃X_lt h
      have hbK₃ : b ∈ K₃ := by
        have h := hKint hK₂ hK₃
        rw [hK₂_eq] at h
        exact mem_of_card_inter_insert_ge hK₃X_lt h
      have hK₃X_eq : #(K₃ ∩ X) = t - 1 := by
        have h := hKint hK₃ hK₁
        rw [hK₁_eq] at h
        change t ≤ #(K₃ ∩ insert a X) at h
        have hle := card_inter_insert_le K₃ X a
        omega
      have hK₃_sub : K₃ ⊆ insert a (insert b X) := by
        have hsub : insert a (insert b (K₃ ∩ X)) ⊆ K₃ :=
          Finset.insert_subset_iff.mpr ⟨haK₃, Finset.insert_subset_iff.mpr
            ⟨hbK₃, Finset.inter_subset_left⟩⟩
        have hcard_lhs : #(insert a (insert b (K₃ ∩ X))) = t + 1 := by
          have ha_n : a ∉ insert b (K₃ ∩ X) := fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hab rfl
            · exact haX (Finset.mem_inter.mp h').2
          have hb_n : b ∉ K₃ ∩ X := fun h ↦ hbX (Finset.mem_inter.mp h).2
          rw [Finset.card_insert_of_notMem ha_n, Finset.card_insert_of_notMem hb_n,
            hK₃X_eq]; omega
        rw [← Finset.eq_of_subset_of_card_le hsub (by rw [hK₃card, hcard_lhs])]
        exact Finset.insert_subset_insert a
          (Finset.insert_subset_insert b Finset.inter_subset_right)
      let Z := insert a (insert b X)
      have hZcard : #Z = t + 2 := by
        have ha_n : a ∉ insert b X := fun h ↦
          (Finset.mem_insert.mp h).elim (fun h' ↦ hab h') haX
        rw [Finset.card_insert_of_notMem ha_n, Finset.card_insert_of_notMem hbX, hXcard]
      refine ⟨Z, hZcard, fun K₄ hK₄ ↦ ?_⟩
      have hK₄card : #K₄ = t + 1 := (mem_edges_kernelOf.mp hK₄).1
      rw [mem_edges_completePlusOne]
      refine ⟨?_, hK₄card⟩
      have h41 : t ≤ #(K₄ ∩ K₁) := hKint hK₄ hK₁
      have h41_le : #(K₄ ∩ K₁) ≤ #(K₄ ∩ X) + 1 := by
        rw [hK₁_eq]; exact card_inter_insert_le K₄ X a
      have h4X_le : #(K₄ ∩ X) ≤ t := hXcard ▸ Finset.card_le_card Finset.inter_subset_right
      rcases eq_or_lt_of_le h4X_le with h4X_eq | h4X_lt
      · have hXK₄ : X ⊆ K₄ :=
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega) : K₄ ∩ X = X) ▸
            Finset.inter_subset_left
        obtain ⟨c, hcK₄, hcX, hK₄_eq⟩ := eq_insert_of_subset_card_succ hXK₄ hK₄card hXcard
        have hcK₃ : c ∈ K₃ := by
          by_contra hcK₃'
          have hinter : K₄ ∩ K₃ ⊆ K₃ ∩ X := fun v hv ↦ by
            obtain ⟨hv₄, hv₃⟩ := Finset.mem_inter.mp hv
            rw [hK₄_eq, Finset.mem_insert] at hv₄
            rcases hv₄ with rfl | hvX
            · exact (hcK₃' hv₃).elim
            · exact Finset.mem_inter.mpr ⟨hv₃, hvX⟩
          have := (Finset.card_le_card hinter).trans_eq hK₃X_eq
          have := hKint hK₄ hK₃
          omega
        rw [hK₄_eq]
        exact Finset.insert_subset_iff.mpr ⟨hK₃_sub hcK₃, fun v hvX ↦
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvX)⟩
      · have h4X_eq : #(K₄ ∩ X) = t - 1 := by omega
        have haK₄ : a ∈ K₄ := by
          have h := hKint hK₁ hK₄; rw [hK₁_eq] at h
          exact mem_of_card_inter_insert_ge h4X_lt h
        have hbK₄ : b ∈ K₄ := by
          have h := hKint hK₂ hK₄; rw [hK₂_eq] at h
          exact mem_of_card_inter_insert_ge h4X_lt h
        have hsub : insert a (insert b (K₄ ∩ X)) ⊆ K₄ :=
          Finset.insert_subset_iff.mpr ⟨haK₄, Finset.insert_subset_iff.mpr
            ⟨hbK₄, Finset.inter_subset_left⟩⟩
        have hcard_lhs : #(insert a (insert b (K₄ ∩ X))) = t + 1 := by
          have ha_n : a ∉ insert b (K₄ ∩ X) := fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hab rfl
            · exact haX (Finset.mem_inter.mp h').2
          have hb_n : b ∉ K₄ ∩ X := fun h ↦ hbX (Finset.mem_inter.mp h).2
          rw [Finset.card_insert_of_notMem ha_n, Finset.card_insert_of_notMem hb_n, h4X_eq]; omega
        rw [← Finset.eq_of_subset_of_card_le hsub (by rw [hK₄card, hcard_lhs])]
        exact Finset.insert_subset_insert a
          (Finset.insert_subset_insert b Finset.inter_subset_right)

/-- Case `(ii)` of `prop:cover-kernel`: when `n ≥ 2k + 2` and `τ_t(G) = t + 1`, the kernel
`K = kernelOf G (t + 1) t` is nonempty and `t`-intersecting, `G.edges \ (liftOf K k).edges` is
covered by at most `constBR k t` full `(t + 2)`-stars, and `K` embeds into either
`completePlusOne Z (t + 1)` (`#Z = t + 2`) or `rStar X Y (t + 1)` (`#X = t`, `#Y = k - t + 1`,
`Disjoint X Y`). -/
theorem cover_kernel_case_eq {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (h2k : 2 * k + 2 ≤ Fintype.card V) {G : UniformHypergraph k V}
    (hmax : IsMaximalTIntersecting G t) (hnt : G.edges.IsNontriviallyTIntersecting t)
    (htau : G.tTransversalNum t = (t + 1 : ℕ∞)) :
    let r := t + 1
    let K := kernelOf G r t
    (K.edges.Nonempty ∧ K.IsTIntersecting t) ∧
    (∃ C : Finset (Finset V),
      #C ≤ constBR k t ∧ (∀ T ∈ C, #T = t + 2) ∧
        (G.edges \ (liftOf K k).edges) ⊆ C.biUnion fun T ↦ (tStar T k).edges) ∧
    ((∃ Z : Finset V, #Z = r + 1 ∧ K.edges ⊆ (completePlusOne Z r).edges) ∨
      (∃ X Y : Finset V, #X = t ∧ #Y = k - t + 1 ∧ Disjoint X Y ∧
        K.edges ⊆ (rStar X Y r).edges)) := by
  dsimp only
  have hGne : G.edges.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : G.tTransversalNum t = ((0 : ℕ) : ℕ∞) := by
      rw [TauCeti.UniformHypergraph.tTransversalNum_def, hemp, Finset.tTransversalNum_empty]
      rfl
    rw [h0, show (t + 1 : ℕ∞) = ((t + 1 : ℕ) : ℕ∞) by push_cast; rfl] at htau
    have h0' := Nat.cast_injective htau
    omega
  have htV : t ≤ Fintype.card V := by
    obtain ⟨A, hA⟩ := hGne
    have h1 : t ≤ #(A ∩ A) := hmax.isTIntersecting hA hA
    rw [Finset.inter_self] at h1
    exact h1.trans (Finset.card_le_univ A)
  have ⟨ht1, htk⟩ := one_le_and_lt_of_isNontriviallyTIntersecting htV hnt
  have hKne : (kernelOf G (t + 1) t).edges.Nonempty := by
    have htE : ∀ E ∈ G.edges, t ≤ #E := fun E hE ↦ by rw [G.edge_card E hE]; omega
    obtain ⟨T, -, hTtt, hTcard⟩ := Finset.exists_isTTransversal_card_eq_tTransversalNum htE
    rw [← TauCeti.UniformHypergraph.tTransversalNum_def, htau] at hTcard
    have hTc : #T = t + 1 := by
      rw [show (t + 1 : ℕ∞) = ((t + 1 : ℕ) : ℕ∞) by push_cast; rfl] at hTcard
      exact Nat.cast_injective hTcard
    exact ⟨T, mem_edges_kernelOf.mpr ⟨hTc, hTtt⟩⟩
  have hKint := kernel_isTIntersecting_of_ge h2k hmax htk
  have hcover := cover_kernel_case_eq_sdiff hmax htau hKne
  have hclass := kernel_classification h2k ht1 htk htau hKne hKint
  exact ⟨⟨hKne, hKint⟩, hcover, hclass⟩

/-- The lift of `completePlusOne Z (t + 1)` equals `franklFamily Z t k`. -/
theorem liftOf_completePlusOne_edges_eq_franklFamily {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Finset V) (t k : ℕ) :
    (liftOf (completePlusOne Z (t + 1)) k).edges = (franklFamily Z t k).edges := by
  ext F
  simp only [mem_edges_liftOf, mem_edges_completePlusOne, mem_edges_franklFamily]
  constructor
  · rintro ⟨hFk, T, ⟨hTZ, hTc⟩, hTF⟩
    refine ⟨hFk, ?_⟩
    rw [← hTc]
    exact Finset.card_le_card (Finset.subset_inter hTF hTZ)
  · rintro ⟨hFk, hFZ⟩
    obtain ⟨T, hTFZ, hTc⟩ := Finset.exists_subset_card_eq hFZ
    exact ⟨hFk, T, ⟨hTFZ.trans Finset.inter_subset_right, hTc⟩,
      hTFZ.trans Finset.inter_subset_left⟩

private noncomputable def perm_of_card_eq {n : ℕ} {Z Z' : Finset (Fin n)} (hcard : #Z = #Z') :
    Equiv.Perm (Fin n) := by
  classical
  let e₁ : ↥Z ≃ ↥Z' :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  have hcompl : #(Finset.univ \ Z) = #(Finset.univ \ Z') := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z),
      Finset.card_sdiff_of_subset (Finset.subset_univ Z'), hcard]
  let e₂ : ↥(Finset.univ \ Z) ≃ ↥(Finset.univ \ Z') :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl])).symm
  exact
    { toFun := fun x ↦
        if hx : x ∈ Z then (e₁ ⟨x, hx⟩ : Fin n)
        else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ : Fin n)
      invFun := fun y ↦
        if hy : y ∈ Z' then (e₁.symm ⟨y, hy⟩ : Fin n)
        else (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ : Fin n)
      left_inv := fun x ↦ by
        dsimp only; split_ifs with hx hy hy'
        · exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
        · exact absurd (e₁ ⟨x, hx⟩).2 hy
        · exact absurd hy' (Finset.mem_sdiff.mp (e₂ _).2).2
        · exact congrArg Subtype.val (e₂.symm_apply_apply _)
      right_inv := fun y ↦ by
        dsimp only; split_ifs with hy hx hx'
        · exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
        · exact absurd (e₁.symm ⟨y, hy⟩).2 hx
        · exact absurd hx' (Finset.mem_sdiff.mp (e₂.symm _).2).2
        · exact congrArg Subtype.val (e₂.apply_symm_apply _) }

private lemma map_perm_of_card_eq {n : ℕ} {Z Z' : Finset (Fin n)} (hcard : #Z = #Z') :
    Z.map (perm_of_card_eq hcard).toEmbedding = Z' := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp only [perm_of_card_eq, Equiv.coe_fn_mk]
    split_ifs
    exact Subtype.coe_prop _
  · intro hy'
    refine ⟨(perm_of_card_eq hcard).symm y, ?_, Equiv.apply_symm_apply _ y⟩
    dsimp only [perm_of_card_eq, Equiv.coe_fn_symm_mk]
    split_ifs
    exact Subtype.coe_prop _

private noncomputable def perm_of_disjoint_card_eq {n : ℕ} {X Y X' Y' : Finset (Fin n)}
    (hXY : Disjoint X Y) (hXY' : Disjoint X' Y') (hX : #X = #X') (hY : #Y = #Y') :
    Equiv.Perm (Fin n) := by
  classical
  let eX : ↥X ≃ ↥X' :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe X)).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let eY : ↥Y ≃ ↥Y' :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  have hcompl : #(Finset.univ \ (X ∪ Y)) = #(Finset.univ \ (X' ∪ Y')) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hXY, Finset.card_union_of_disjoint hXY', hX, hY]
  let eC : ↥(Finset.univ \ (X ∪ Y)) ≃ ↥(Finset.univ \ (X' ∪ Y')) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl])).symm
  exact
    { toFun := fun x ↦
        if hx : x ∈ X then (eX ⟨x, hx⟩ : Fin n)
        else if hy : x ∈ Y then (eY ⟨x, hy⟩ : Fin n)
        else (eC ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h ↦
          (Finset.mem_union.mp h).elim hx hy⟩⟩ : Fin n)
      invFun := fun y ↦
        if hy : y ∈ X' then (eX.symm ⟨y, hy⟩ : Fin n)
        else if hy' : y ∈ Y' then (eY.symm ⟨y, hy'⟩ : Fin n)
        else (eC.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h ↦
          (Finset.mem_union.mp h).elim hy hy'⟩⟩ : Fin n)
      left_inv := fun x ↦ by
        dsimp only
        by_cases hx : x ∈ X
        · split_ifs with h1 h2
          · exact congrArg Subtype.val (eX.symm_apply_apply ⟨x, hx⟩)
          · exact absurd (eX ⟨x, hx⟩).2 h1
          · exact absurd (eX ⟨x, hx⟩).2 h1
        · by_cases hy : x ∈ Y
          · split_ifs with h1 h2
            · exact absurd h1 (Finset.disjoint_right.mp hXY' (eY ⟨x, hy⟩).2)
            · exact congrArg Subtype.val (eY.symm_apply_apply ⟨x, hy⟩)
            · exact absurd (eY ⟨x, hy⟩).2 h2
          · split_ifs with h1 h2
            · exact absurd h1
                (fun h ↦ (Finset.mem_sdiff.mp (eC _).2).2 (Finset.mem_union_left Y' h))
            · exact absurd h2
                (fun h ↦ (Finset.mem_sdiff.mp (eC _).2).2 (Finset.mem_union_right X' h))
            · exact congrArg Subtype.val (eC.symm_apply_apply _)
      right_inv := fun y ↦ by
        dsimp only
        by_cases hy : y ∈ X'
        · split_ifs with h1 h2
          · exact congrArg Subtype.val (eX.apply_symm_apply ⟨y, hy⟩)
          · exact absurd (eX.symm ⟨y, hy⟩).2 h1
          · exact absurd (eX.symm ⟨y, hy⟩).2 h1
        · by_cases hy' : y ∈ Y'
          · split_ifs with h1 h2
            · exact absurd h1 (Finset.disjoint_right.mp hXY (eY.symm ⟨y, hy'⟩).2)
            · exact congrArg Subtype.val (eY.apply_symm_apply ⟨y, hy'⟩)
            · exact absurd (eY.symm ⟨y, hy'⟩).2 h2
          · split_ifs with h1 h2
            · exact absurd h1
                (fun h ↦ (Finset.mem_sdiff.mp (eC.symm _).2).2 (Finset.mem_union_left Y h))
            · exact absurd h2
                (fun h ↦ (Finset.mem_sdiff.mp (eC.symm _).2).2 (Finset.mem_union_right X h))
            · exact congrArg Subtype.val (eC.apply_symm_apply _) }

private lemma map_perm_of_disjoint_card_eq {n : ℕ} {X Y X' Y' : Finset (Fin n)}
    (hXY : Disjoint X Y) (hXY' : Disjoint X' Y') (hX : #X = #X') (hY : #Y = #Y') :
    X.map (perm_of_disjoint_card_eq hXY hXY' hX hY).toEmbedding = X' ∧
      Y.map (perm_of_disjoint_card_eq hXY hXY' hX hY).toEmbedding = Y' := by
  let φ := perm_of_disjoint_card_eq hXY hXY' hX hY
  constructor
  · ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp only [φ, perm_of_disjoint_card_eq, Equiv.coe_fn_mk]
      split_ifs
      exact Subtype.coe_prop _
    · intro hy'
      refine ⟨φ.symm y, ?_, Equiv.apply_symm_apply _ y⟩
      dsimp only [φ, perm_of_disjoint_card_eq, Equiv.coe_fn_symm_mk]
      split_ifs
      exact Subtype.coe_prop _
  · ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxX : x ∉ X := Finset.disjoint_right.mp hXY hx
      dsimp only [φ, perm_of_disjoint_card_eq, Equiv.coe_fn_mk]
      split_ifs
      exact Subtype.coe_prop _
    · intro hy'
      have hyX' : y ∉ X' := Finset.disjoint_right.mp hXY' hy'
      refine ⟨φ.symm y, ?_, Equiv.apply_symm_apply _ y⟩
      dsimp only [φ, perm_of_disjoint_card_eq, Equiv.coe_fn_symm_mk]
      split_ifs
      exact Subtype.coe_prop _

private lemma mem_erase_map_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) {X Y X' Y' e : Finset (Fin n)}
    (hmapX : X.map φ.toEmbedding = X') (hmapY : Y.map φ.toEmbedding = Y') :
    (∃ j ∈ X, e = (X ∪ Y).erase j) ↔
      ∃ j' ∈ X', e.map φ.toEmbedding = (X' ∪ Y').erase j' := by
  subst hmapX hmapY
  constructor
  · rintro ⟨j, hjX, rfl⟩
    exact ⟨φ j, Finset.mem_map_of_mem _ hjX, by
      simp only [← Finset.map_union, Finset.map_erase, Equiv.coe_toEmbedding]⟩
  · rintro ⟨j', hj', heq⟩
    obtain ⟨j, hjX, rfl⟩ := Finset.mem_map.mp hj'
    rw [← Finset.map_union, ← Finset.map_erase] at heq
    exact ⟨j, hjX, Finset.map_injective φ.toEmbedding heq⟩

/-- Equality case `(a)` of `prop:cover-kernel`: if `K = completePlusOne Z (t + 1)` with
`#Z = t + 2`, then `G` is isomorphic to `franklT n k t`. -/
theorem isIso_franklT_of_kernel_eq_completePlusOne {n k t : ℕ}
    {G : UniformHypergraph k (Fin n)} (hmax : IsMaximalTIntersecting G t) (ht : 1 ≤ t)
    {Z : Finset (Fin n)} (hZ : #Z = t + 2)
    (hker : kernelOf G (t + 1) t = completePlusOne Z (t + 1)) :
    G.IsIso (franklT n k t) := by
  classical
  have hG_eq : G.edges = (franklFamily Z t k).edges := by
    apply Finset.Subset.antisymm
    · intro F hF
      have hFk : #F = k := G.edge_card F hF
      rw [mem_edges_franklFamily]
      refine ⟨hFk, ?_⟩
      by_contra hlt
      have hFZ_le : #(F ∩ Z) ≤ t := by omega
      rcases eq_or_lt_of_le hFZ_le with hFZ_eq | hFZ_lt
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hFZ_eq]; omega : 0 < #(F ∩ Z))
        have hzZ : z ∈ Z := (Finset.mem_inter.mp hz).2
        let T := Z.erase z
        have hTK : T ∈ (kernelOf G (t + 1) t).edges := by
          rw [hker, mem_edges_completePlusOne]
          exact ⟨Finset.erase_subset z Z, by rw [Finset.card_erase_of_mem hzZ, hZ]; omega⟩
        have htr : t ≤ #(T ∩ F) := (mem_edges_kernelOf.mp hTK).2 hF
        have hTF : T ∩ F = (F ∩ Z).erase z := by
          ext v; simp only [T, Finset.mem_inter, Finset.mem_erase]; tauto
        rw [hTF, Finset.card_erase_of_mem hz, hFZ_eq] at htr
        omega
      · obtain ⟨T, hTZ, hTc⟩ := Finset.exists_subset_card_eq (s := Z) (by omega : t + 1 ≤ #Z)
        have hTK : T ∈ (kernelOf G (t + 1) t).edges := by
          rw [hker, mem_edges_completePlusOne]; exact ⟨hTZ, hTc⟩
        have htr : t ≤ #(T ∩ F) := (mem_edges_kernelOf.mp hTK).2 hF
        have hsub : T ∩ F ⊆ F ∩ Z := fun v hv ↦ by
          obtain ⟨hvT, hvF⟩ := Finset.mem_inter.mp hv
          exact Finset.mem_inter.mpr ⟨hvF, hTZ hvT⟩
        have := (Finset.card_le_card hsub).trans_lt hFZ_lt
        omega
    · rw [← liftOf_completePlusOne_edges_eq_franklFamily Z t k, ← hker]
      exact liftOf_edges_subset_of_tTransversalNum_eq hmax
  have hZn : t + 2 ≤ n := by simpa [hZ] using Finset.card_le_univ Z
  have hZcard : #Z = #(initFinset n (t + 2)) := hZ.trans (card_initFinset hZn).symm
  let φ := perm_of_card_eq hZcard
  have hmapZ : Z.map φ.toEmbedding = initFinset n (t + 2) := map_perm_of_card_eq hZcard
  refine UniformHypergraph.isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  rw [hG_eq, mem_edges_franklFamily, mem_edges_franklT, Finset.card_map, ← hmapZ,
    ← Finset.map_inter, Finset.card_map]

/-- Equality case `(b)` of `prop:cover-kernel`: if `K = rStar X Y (t + 1)` with `#X = t`,
`#Y = k - t + 1`, and `Disjoint X Y`, then `G` is isomorphic to `hiltonMilnerT n k t`. -/
theorem isIso_hiltonMilnerT_of_kernel_eq_rStar {n k t : ℕ}
    {G : UniformHypergraph k (Fin n)} (hmax : IsMaximalTIntersecting G t)
    (hnt : G.edges.IsNontriviallyTIntersecting t) (ht : 1 ≤ t) (htk : t < k)
    {X Y : Finset (Fin n)} (hX : #X = t) (hY : #Y = k - t + 1) (hXY : Disjoint X Y)
    (hker : kernelOf G (t + 1) t = rStar X Y (t + 1)) :
    G.IsIso (hiltonMilnerT n k t) := by
  classical
  have hlift_sub : (liftOf (rStar X Y (t + 1)) k).edges ⊆ G.edges := by
    rw [← hker]
    exact liftOf_edges_subset_of_tTransversalNum_eq hmax
  have hlift_eq : ∀ H : Finset (Fin n),
      H ∈ (liftOf (rStar X Y (t + 1)) k).edges ↔ #H = k ∧ X ⊆ H ∧ (H ∩ Y).Nonempty := by
    intro H
    rw [mem_edges_liftOf]
    constructor
    · rintro ⟨hHk, T, hTR, hTH⟩
      rw [mem_edges_rStar hX hXY rfl] at hTR
      obtain ⟨y, hyY, rfl⟩ := hTR
      exact ⟨hHk, (Finset.subset_insert y X).trans hTH,
        ⟨y, Finset.mem_inter.mpr ⟨hTH (Finset.mem_insert_self y X), hyY⟩⟩⟩
    · rintro ⟨hHk, hXH, y, hy⟩
      obtain ⟨hyH, hyY⟩ := Finset.mem_inter.mp hy
      exact ⟨hHk, insert y X, (mem_edges_rStar hX hXY rfl).mpr ⟨y, hyY, rfl⟩,
        Finset.insert_subset_iff.mpr ⟨hyH, hXH⟩⟩
  have htV : t ≤ Fintype.card (Fin n) := hX ▸ Finset.card_le_univ X
  have htau_ge : (t + 1 : ℕ∞) ≤ G.tTransversalNum t :=
    tTransversalNum_ge_succ_of_isNontriviallyTIntersecting htV hnt
  have hnotX : ¬ G.IsTTransversal t X := fun htr ↦ by
    have hle := htau_ge.trans htr.tTransversalNum_le
    rw [hX, show (t + 1 : ℕ∞) = ((t + 1 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le] at hle
    omega
  rw [TauCeti.UniformHypergraph.isTTransversal_iff] at hnotX
  push Not at hnotX
  obtain ⟨G₀, hG₀mem, hG₀X⟩ := hnotX
  rw [Finset.inter_comm] at hG₀X
  have hG₀card : #G₀ = k := G.edge_card G₀ hG₀mem
  have hYne : Y.Nonempty := Finset.card_pos.mp (by rw [hY]; omega)
  have hY_mem_of_le : ∀ F ∈ G.edges, #(F ∩ X) < t → Y ⊆ F ∧ #(F ∩ X) = t - 1 := by
    intro F hF hFX_lt
    have hYF : Y ⊆ F := fun y hyY ↦ by
      have hTK : insert y X ∈ (kernelOf G (t + 1) t).edges := by
        rw [hker, mem_edges_rStar hX hXY rfl]; exact ⟨y, hyY, rfl⟩
      exact mem_of_card_inter_insert_ge hFX_lt ((mem_edges_kernelOf.mp hTK).2 hF)
    obtain ⟨y₀, hy₀Y⟩ := hYne
    have hTK : insert y₀ X ∈ (kernelOf G (t + 1) t).edges := by
      rw [hker, mem_edges_rStar hX hXY rfl]; exact ⟨y₀, hy₀Y, rfl⟩
    have htr : t ≤ #(insert y₀ X ∩ F) := (mem_edges_kernelOf.mp hTK).2 hF
    rw [Finset.inter_comm] at htr
    have hle := card_inter_insert_le F X y₀
    exact ⟨hYF, by omega⟩
  obtain ⟨hYG₀, hG₀X_eq⟩ := hY_mem_of_le G₀ hG₀mem hG₀X
  obtain ⟨x₀, hx₀X, rfl⟩ :=
    eq_union_erase_of_inter_card ht htk.le hG₀card hX hY hXY hYG₀ hG₀X_eq
  have hG_sub : G.edges ⊆ (hiltonMilnerFamilyT X Y k).edges := by
    intro F hF
    have hFk : #F = k := G.edge_card F hF
    rw [mem_edges_hiltonMilnerFamilyT hX hY hXY htk.le]
    by_cases hFL : F ∈ (liftOf (rStar X Y (t + 1)) k).edges
    · exact Or.inl ((hlift_eq F).mp hFL)
    · right
      have hXF_not : ¬ X ⊆ F := by
        intro hXF
        have hFY_empty : F ∩ Y = ∅ := by
          by_contra hne
          exact hFL ((hlift_eq F).mpr ⟨hFk, hXF, Finset.nonempty_iff_ne_empty.mpr hne⟩)
        have hinter : F ∩ ((X ∪ Y).erase x₀) ⊆ X.erase x₀ := fun v hv ↦ by
          obtain ⟨hvF, hvE⟩ := Finset.mem_inter.mp hv
          obtain ⟨hvne, hvXY⟩ := Finset.mem_erase.mp hvE
          rcases Finset.mem_union.mp hvXY with hvX | hvY
          · exact Finset.mem_erase.mpr ⟨hvne, hvX⟩
          · exact absurd (Finset.mem_inter.mpr ⟨hvF, hvY⟩) (hFY_empty ▸ Finset.notMem_empty v)
        have hle := (Finset.card_le_card hinter).trans_eq
          (by rw [Finset.card_erase_of_mem hx₀X, hX])
        have hge := hmax.isTIntersecting hF hG₀mem
        omega
      have hFX_lt : #(F ∩ X) < t := by
        rw [← hX]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
          fun h ↦ hXF_not (h ▸ Finset.inter_subset_left)⟩)
      obtain ⟨hYF, hFX_eq⟩ := hY_mem_of_le F hF hFX_lt
      exact eq_union_erase_of_inter_card ht htk.le hFk hX hY hXY hYF hFX_eq
  have hG_eq : G.edges = (hiltonMilnerFamilyT X Y k).edges := by
    refine Finset.Subset.antisymm hG_sub fun F hF ↦ ?_
    rcases (mem_edges_hiltonMilnerFamilyT hX hY hXY htk.le).mp hF with hmain | ⟨j, hjX, rfl⟩
    · exact hlift_sub ((hlift_eq F).mpr hmain)
    · have hcard : #((X ∪ Y).erase j) = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_union_left Y hjX),
          Finset.card_union_of_disjoint hXY, hX, hY]; omega
      exact hmax.mem_of_forall_le_card_inter hcard fun H hH ↦
        hiltonMilnerFamilyT_isTIntersecting hX hY hXY htk hF (hG_sub hH)
  have hkn : k + 1 ≤ n := by
    have h := Finset.card_le_univ (X ∪ Y)
    rw [Finset.card_union_of_disjoint hXY, hX, hY, Fintype.card_fin] at h
    omega
  have hXY' : Disjoint (initFinset n t) (hiltonMilnerCoreY n k t) :=
    disjoint_initFinset_hiltonMilnerCoreY n k t
  have hX' : #X = #(initFinset n t) := hX.trans (card_initFinset (by omega)).symm
  have hY' : #Y = #(hiltonMilnerCoreY n k t) :=
    hY.trans (card_hiltonMilnerCoreY htk.le hkn).symm
  let φ := perm_of_disjoint_card_eq hXY hXY' hX' hY'
  obtain ⟨hmapX, hmapY⟩ := map_perm_of_disjoint_card_eq hXY hXY' hX' hY'
  refine UniformHypergraph.isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  rw [hG_eq, mem_edges_hiltonMilnerFamilyT hX hY hXY htk.le, hiltonMilnerT_def,
    mem_edges_hiltonMilnerFamilyT (card_initFinset (by omega)) (card_hiltonMilnerCoreY htk.le hkn)
      hXY' htk.le]
  have hX_iff : X ⊆ e ↔ initFinset n t ⊆ e.map φ.toEmbedding := by
    rw [← hmapX]; exact Finset.map_subset_map.symm
  have hY_iff : (e ∩ Y).Nonempty ↔ (e.map φ.toEmbedding ∩ hiltonMilnerCoreY n k t).Nonempty := by
    rw [← hmapY, ← Finset.map_inter]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨φ y, Finset.mem_map_of_mem _ hy⟩,
      fun ⟨y', hy'⟩ ↦ by obtain ⟨y, hy, _⟩ := Finset.mem_map.mp hy'; exact ⟨y, hy⟩⟩
  have hEx_iff := mem_erase_map_iff (e := e) φ hmapX hmapY
  rw [Finset.card_map, hX_iff, hY_iff, hEx_iff]

end CoverKernel

/-! ### 3. Residual covering and canonical pure product layers -/

section ResidualAndPureLayers

/-- If `K ⊆ rStar X Y (t + 1)`, then every edge of `liftOf K k` outside
`pureProductLayer K (X ∪ Y) k` contains at least two vertices of `Y`, and hence these edges are
covered by at most `constBS k t` full `(t + 2)`-stars. -/
theorem liftOf_sdiff_pureProductLayer_rStar {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {K : UniformHypergraph (t + 1) V} {X Y : Finset V} (hK : K.edges ⊆ (rStar X Y (t + 1)).edges)
    (hXY : Disjoint X Y) (hX : #X = t) (hY : #Y = k - t + 1) :
    ∃ C : Finset (Finset V),
      #C ≤ constBS k t ∧ (∀ T ∈ C, #T = t + 2) ∧
        ((liftOf K k).edges \ (pureProductLayer K (X ∪ Y) k).edges) ⊆
          C.biUnion fun T ↦ (tStar T k).edges := by
  let C : Finset (Finset V) := (Y.powersetCard 2).image fun P ↦ X ∪ P
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [constBS_def]
    calc #C ≤ #(Y.powersetCard 2) := Finset.card_image_le
      _ = (k - t + 1).choose 2 := by rw [Finset.card_powersetCard, hY]
  · intro S hS
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hPY, hP2⟩ := Finset.mem_powersetCard.mp hP
    rw [Finset.card_union_of_disjoint (hXY.mono_right hPY), hX, hP2]
  · intro F hF
    obtain ⟨hFL, hFnM⟩ := Finset.mem_sdiff.mp hF
    obtain ⟨hFk, T, hTK, hTF⟩ := mem_edges_liftOf.mp hFL
    obtain ⟨y, hyY, rfl⟩ := (mem_edges_rStar hX hXY rfl).mp (hK hTK)
    have hXF : X ⊆ F := (Finset.subset_insert y X).trans hTF
    have hyF : y ∈ F := hTF (Finset.mem_insert_self y X)
    have hFnK : F ∩ (X ∪ Y) ∉ K.edges := fun hmem ↦
      hFnM (mem_edges_pureProductLayer.mpr ⟨hFk, hmem⟩)
    have hFY_ne : F ∩ Y ≠ {y} := fun heq ↦ by
      apply hFnK
      have hinter : F ∩ (X ∪ Y) = insert y X := by
        rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hXF, heq]
        ext v; simp
      rwa [hinter]
    have hyFY : y ∈ F ∩ Y := Finset.mem_inter.mpr ⟨hyF, hyY⟩
    have hy'_ex : ((F ∩ Y).erase y).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hFY_ne
      ext v; simp only [Finset.mem_singleton]
      constructor
      · intro hv; by_contra hne
        exact Finset.notMem_empty v (hemp ▸ Finset.mem_erase.mpr ⟨hne, hv⟩)
      · rintro rfl; exact hyFY
    obtain ⟨y', hy'⟩ := hy'_ex
    obtain ⟨hy'ne, hy'FY⟩ := Finset.mem_erase.mp hy'
    obtain ⟨hy'F, hy'Y⟩ := Finset.mem_inter.mp hy'FY
    let P : Finset V := {y, y'}
    have hPY : P ⊆ Y := Finset.insert_subset_iff.mpr ⟨hyY, Finset.singleton_subset_iff.mpr hy'Y⟩
    have hP2 : #P = 2 := Finset.card_pair (Ne.symm hy'ne)
    have hXP_mem : X ∪ P ∈ C :=
      Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨hPY, hP2⟩, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨X ∪ P, hXP_mem, mem_edges_tStar.mpr ⟨hFk, ?_⟩⟩
    exact Finset.union_subset hXF
      (Finset.insert_subset_iff.mpr ⟨hyF, Finset.singleton_subset_iff.mpr hy'F⟩)

/-- If `K ⊆ completePlusOne Z (t + 1)` with `#Z = t + 2`, then every edge of `liftOf K k`
outside `pureProductLayer K Z k` contains `Z`, and hence lies in `(tStar Z k).edges`. -/
theorem liftOf_sdiff_pureProductLayer_completePlusOne {k t : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {K : UniformHypergraph (t + 1) V} {Z : Finset V}
    (hK : K.edges ⊆ (completePlusOne Z (t + 1)).edges) (hZ : #Z = t + 2) :
    ((liftOf K k).edges \ (pureProductLayer K Z k).edges) ⊆ (tStar Z k).edges := by
  intro F hF
  obtain ⟨hFL, hFnM⟩ := Finset.mem_sdiff.mp hF
  obtain ⟨hFk, T, hTK, hTF⟩ := mem_edges_liftOf.mp hFL
  obtain ⟨hTZ, hTcard⟩ := mem_edges_completePlusOne.mp (hK hTK)
  have hFnK : F ∩ Z ∉ K.edges := fun hmem ↦ hFnM (mem_edges_pureProductLayer.mpr ⟨hFk, hmem⟩)
  have hTFZ : T ⊆ F ∩ Z := Finset.subset_inter hTF hTZ
  have hne : T ≠ F ∩ Z := fun heq ↦ hFnK (heq ▸ hTK)
  have hlt : t + 1 < #(F ∩ Z) := by
    rw [← hTcard]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTFZ, hne⟩)
  have hFZ_eq : F ∩ Z = Z := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact mem_edges_tStar.mpr ⟨hFk, hFZ_eq ▸ Finset.inter_subset_left⟩

/-- The pure product layer of `franklT n k t` is a subhypergraph of `franklT n k t`. -/
theorem pureProductLayer_frankl_edges_subset (n k t : ℕ) :
    (pureProductLayer (completePlusOne (initFinset n (t + 2)) (t + 1))
      (initFinset n (t + 2)) k).edges ⊆ (franklT n k t).edges := by
  intro F hF
  obtain ⟨hFk, hFZ⟩ := mem_edges_pureProductLayer.mp hF
  rw [mem_edges_completePlusOne] at hFZ
  exact mem_edges_franklT.mpr ⟨hFk, hFZ.2.ge⟩

/-- Every edge of `franklT n k t` outside its pure product layer contains `initFinset n (t + 2)`,
and hence lies in `(tStar (initFinset n (t + 2)) k).edges`. -/
theorem franklT_sdiff_pureProductLayer_subset_tStar (n k t : ℕ) :
    ((franklT n k t).edges \
      (pureProductLayer (completePlusOne (initFinset n (t + 2)) (t + 1))
        (initFinset n (t + 2)) k).edges) ⊆ (tStar (initFinset n (t + 2)) k).edges := by
  intro F hF
  obtain ⟨hFF, hFnM⟩ := Finset.mem_sdiff.mp hF
  obtain ⟨hFk, hFZ⟩ := mem_edges_franklT.mp hFF
  have hFnK : F ∩ initFinset n (t + 2) ∉
      (completePlusOne (initFinset n (t + 2)) (t + 1)).edges := fun hmem ↦
    hFnM (mem_edges_pureProductLayer.mpr ⟨hFk, hmem⟩)
  rw [mem_edges_completePlusOne] at hFnK
  have hcard_ne : #(F ∩ initFinset n (t + 2)) ≠ t + 1 := fun hc ↦
    hFnK ⟨Finset.inter_subset_right, hc⟩
  have hle_t2 : #(initFinset n (t + 2)) ≤ t + 2 := by
    have hinj : ∀ a ∈ initFinset n (t + 2), ∀ b ∈ initFinset n (t + 2),
        a.val = b.val → a = b := fun _ _ _ _ h ↦ Fin.ext h
    have hmap : ((initFinset n (t + 2)).image Fin.val) ⊆ Finset.range (t + 2) := fun m hm ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (mem_initFinset.mp hi)
    calc #(initFinset n (t + 2)) = #((initFinset n (t + 2)).image Fin.val) :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.range (t + 2)) := Finset.card_le_card hmap
      _ = t + 2 := Finset.card_range (t + 2)
  have hFZ_eq : F ∩ initFinset n (t + 2) = initFinset n (t + 2) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact mem_edges_tStar.mpr ⟨hFk, hFZ_eq ▸ Finset.inter_subset_left⟩

/-- The pure product layer of `hiltonMilnerT n k t` is a subhypergraph of
`hiltonMilnerT n k t`. -/
theorem pureProductLayer_hiltonMilner_edges_subset {n k t : ℕ} (htk : t ≤ k) (hkn : k + 1 ≤ n) :
    (pureProductLayer (rStar (initFinset n t) (hiltonMilnerCoreY n k t) (t + 1))
      (initFinset n (k + 1)) k).edges ⊆ (hiltonMilnerT n k t).edges := by
  intro F hF
  obtain ⟨hFk, hFU⟩ := mem_edges_pureProductLayer.mp hF
  have hX : #(initFinset n t) = t := card_initFinset (by omega)
  have hXY : Disjoint (initFinset n t) (hiltonMilnerCoreY n k t) :=
    disjoint_initFinset_hiltonMilnerCoreY n k t
  obtain ⟨y, hyY, hy_eq⟩ := (mem_edges_rStar hX hXY rfl).mp hFU
  have hsub : insert y (initFinset n t) ⊆ F := hy_eq ▸ Finset.inter_subset_left
  refine (mem_edges_hiltonMilnerT htk hkn).mpr (Or.inl ⟨hFk, ?_, ?_⟩)
  · exact (Finset.subset_insert y (initFinset n t)).trans hsub
  · exact ⟨y, Finset.mem_inter.mpr ⟨hsub (Finset.mem_insert_self y _), hyY⟩⟩

/-- The edges of `hiltonMilnerT n k t` outside its pure product layer are covered by at most
`constBS k t` full `(t + 2)`-stars together with `t` exceptional `k`-edges. -/
theorem hiltonMilnerT_sdiff_pureProductLayer_cover {n k t : ℕ} (htk : t ≤ k) (hkn : k + 1 ≤ n) :
    ∃ (C E : Finset (Finset (Fin n))),
      #C ≤ constBS k t ∧ (∀ T ∈ C, #T = t + 2) ∧ #E ≤ t ∧ (∀ F ∈ E, #F = k) ∧
      ((hiltonMilnerT n k t).edges \
        (pureProductLayer (rStar (initFinset n t) (hiltonMilnerCoreY n k t) (t + 1))
          (initFinset n (k + 1)) k).edges) ⊆ (C.biUnion fun T ↦ (tStar T k).edges) ∪ E := by
  let X := initFinset n t
  let Y := hiltonMilnerCoreY n k t
  let U := initFinset n (k + 1)
  let K := rStar X Y (t + 1)
  have hX : #X = t := card_initFinset (by omega)
  have hY : #Y = k - t + 1 := card_hiltonMilnerCoreY htk hkn
  have hXY : Disjoint X Y := disjoint_initFinset_hiltonMilnerCoreY n k t
  have hU_eq : U = X ∪ Y := by
    ext i; simp only [U, X, Y, Finset.mem_union, mem_initFinset, mem_hiltonMilnerCoreY]; omega
  obtain ⟨C, hCcard, hCsize, hCcov⟩ :=
    liftOf_sdiff_pureProductLayer_rStar (K := K) Finset.Subset.rfl hXY hX hY
  let E : Finset (Finset (Fin n)) := X.image fun j ↦ U.erase j
  refine ⟨C, E, hCcard, hCsize, Finset.card_image_le.trans_eq hX, ?_, ?_⟩
  · intro F hF
    obtain ⟨j, hjX, rfl⟩ := Finset.mem_image.mp hF
    have hjU : j ∈ U := hU_eq ▸ Finset.mem_union_left Y hjX
    rw [Finset.card_erase_of_mem hjU, card_initFinset hkn]; omega
  · intro F hF
    obtain ⟨hFH, hFnM⟩ := Finset.mem_sdiff.mp hF
    rcases (mem_edges_hiltonMilnerT htk hkn).mp hFH with
        ⟨hFk, hXF, y, hy⟩ | ⟨j, hjX, rfl⟩
    · apply Finset.mem_union_left
      refine hCcov (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · obtain ⟨hyF, hyY⟩ := Finset.mem_inter.mp hy
        exact mem_edges_liftOf.mpr ⟨hFk, insert y X,
          (mem_edges_rStar hX hXY rfl).mpr ⟨y, hyY, rfl⟩,
          Finset.insert_subset_iff.mpr ⟨hyF, hXF⟩⟩
      · have hFnM' : F ∉ (pureProductLayer K (X ∪ Y) k).edges := by rwa [← hU_eq]
        exact hFnM'
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjX, rfl⟩)

end ResidualAndPureLayers

/-! ### 4. Two-section (`primalGraph`) connectedness -/

section PrimalGraphConnected

private lemma adj_primalGraph_of_mem_edges {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    {e : Finset V} (he : e ∈ H.edges) {u v : V} (hne : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) :
    H.toHypergraph.primalGraph.Adj u v :=
  Hypergraph.primalGraph_adj.mpr
    ⟨hne, (e : Set V), TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he, hu, hv⟩

private lemma exists_superset_card_eq {n k m : ℕ} {S : Finset (Fin n)} (hS : #S = m)
    (hmk : m ≤ k) (hkn : k ≤ n) : ∃ e : Finset (Fin n), S ⊆ e ∧ #e = k := by
  have hrem : k - m ≤ #(Finset.univ \ S) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hS]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint S D := _root_.disjoint_sdiff_self_right.mono_right hDsub
  refine ⟨S ∪ D, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hS, hDcard]; omega

/-- The two-section `primalGraph` of `franklT n k t` is connected for `1 ≤ t`, `t + 2 ≤ k`, and
`k + 1 ≤ n`. -/
theorem franklT_primalGraph_connected {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n) : (franklT n k t).toHypergraph.primalGraph.Connected := by
  let v₀ : Fin n := ⟨0, by omega⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v₀, fun w ↦ ?_⟩
  by_cases hw : w = v₀
  · rw [hw]
  · have hZcard : #(initFinset n (t + 2)) = t + 2 := card_initFinset (by omega)
    have hv₀Z : v₀ ∈ initFinset n (t + 2) := mem_initFinset.mpr (by simp [v₀])
    by_cases hwZ : w ∈ initFinset n (t + 2)
    · obtain ⟨e, hesub, hecard⟩ := exists_superset_card_eq hZcard htk (by omega)
      have hemem : e ∈ (franklT n k t).edges := by
        rw [mem_edges_franklT]
        refine ⟨hecard, ?_⟩
        rw [Finset.inter_eq_right.mpr hesub, hZcard]; omega
      exact (adj_primalGraph_of_mem_edges hemem (Ne.symm hw)
        (hesub hv₀Z) (hesub hwZ)).reachable
    · let v₁ : Fin n := ⟨1, by omega⟩
      have hv₁Z : v₁ ∈ initFinset n (t + 2) := mem_initFinset.mpr (by simp [v₁])
      have hv₀₁ : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; simp [v₀, v₁] at this
      let Z₀ := (initFinset n (t + 2)).erase v₁
      have hZ₀card : #Z₀ = t + 1 := by rw [Finset.card_erase_of_mem hv₁Z, hZcard]; omega
      have hv₀Z₀ : v₀ ∈ Z₀ := Finset.mem_erase.mpr ⟨hv₀₁, hv₀Z⟩
      have hwZ₀ : w ∉ Z₀ := fun h ↦ hwZ (Finset.erase_subset v₁ _ h)
      let S := insert w Z₀
      have hScard : #S = t + 2 := by rw [Finset.card_insert_of_notMem hwZ₀, hZ₀card]
      obtain ⟨e, hesub, hecard⟩ := exists_superset_card_eq hScard htk (by omega)
      have hemem : e ∈ (franklT n k t).edges := by
        rw [mem_edges_franklT]
        refine ⟨hecard, ?_⟩
        have hZ₀sub : Z₀ ⊆ e ∩ initFinset n (t + 2) := Finset.subset_inter
          ((Finset.subset_insert w Z₀).trans hesub) (Finset.erase_subset v₁ _)
        exact hZ₀card ▸ Finset.card_le_card hZ₀sub
      exact (adj_primalGraph_of_mem_edges hemem (Ne.symm hw)
        (hesub (Finset.mem_insert_of_mem hv₀Z₀))
        (hesub (Finset.mem_insert_self w Z₀))).reachable

/-- The two-section `primalGraph` of `hiltonMilnerT n k t` is connected for `1 ≤ t`, `t + 2 ≤ k`,
and `k + 1 ≤ n`. -/
theorem hiltonMilnerT_primalGraph_connected {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n) : (hiltonMilnerT n k t).toHypergraph.primalGraph.Connected := by
  let v₀ : Fin n := ⟨0, by omega⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v₀, fun w ↦ ?_⟩
  by_cases hw : w = v₀
  · rw [hw]
  · let X := initFinset n t
    let Y := hiltonMilnerCoreY n k t
    have hX : #X = t := card_initFinset (by omega)
    have hY : #Y = k - t + 1 := card_hiltonMilnerCoreY (by omega) hkn
    have hXY : Disjoint X Y := disjoint_initFinset_hiltonMilnerCoreY n k t
    have hv₀X : v₀ ∈ X := mem_initFinset.mpr (by simp [v₀]; omega)
    by_cases hwY : w ∈ Y
    · have hYne : ∃ y' ∈ Y, y' ≠ w := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hY]; omega : 1 < #Y)
        by_cases haw : a = w
        · exact ⟨b, hb, fun h ↦ hab (haw.trans h.symm)⟩
        · exact ⟨a, ha, haw⟩
      obtain ⟨y', hy'Y, hy'ne⟩ := hYne
      let e := X ∪ Y.erase y'
      have hdisj : Disjoint X (Y.erase y') := hXY.mono_right (Finset.erase_subset y' Y)
      have hecard : #e = k := by
        rw [Finset.card_union_of_disjoint hdisj, hX, Finset.card_erase_of_mem hy'Y, hY]; omega
      have hemem : e ∈ (hiltonMilnerT n k t).edges := by
        rw [mem_edges_hiltonMilnerT (by omega) hkn]
        have hw_mem : w ∈ X ∪ Y.erase y' :=
          Finset.mem_union_right X (Finset.mem_erase.mpr ⟨hy'ne.symm, hwY⟩)
        exact Or.inl ⟨hecard, Finset.subset_union_left, ⟨w, Finset.mem_inter.mpr ⟨hw_mem, hwY⟩⟩⟩
      exact (adj_primalGraph_of_mem_edges hemem (Ne.symm hw)
        (Finset.mem_union_left _ hv₀X)
        (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy'ne.symm, hwY⟩))).reachable
    · by_cases hwX : w ∈ X
      · obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by rw [hY]; omega : 0 < #Y)
        let e := X ∪ Y.erase y
        have hdisj : Disjoint X (Y.erase y) := hXY.mono_right (Finset.erase_subset y Y)
        have hecard : #e = k := by
          rw [Finset.card_union_of_disjoint hdisj, hX, Finset.card_erase_of_mem hyY, hY]; omega
        have hYne : (Y.erase y).Nonempty := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hyY, hY]; omega : 0 < #(Y.erase y))
        obtain ⟨y', hy'⟩ := hYne
        have hemem : e ∈ (hiltonMilnerT n k t).edges := by
          rw [mem_edges_hiltonMilnerT (by omega) hkn]
          have hy'_mem : y' ∈ X ∪ Y.erase y := Finset.mem_union_right X hy'
          exact Or.inl ⟨hecard, Finset.subset_union_left,
            ⟨y', Finset.mem_inter.mpr ⟨hy'_mem, Finset.erase_subset y Y hy'⟩⟩⟩
        exact (adj_primalGraph_of_mem_edges hemem (Ne.symm hw)
          (Finset.mem_union_left _ hv₀X) (Finset.mem_union_left _ hwX)).reachable
      · let y : Fin n := ⟨t, by omega⟩
        have hyY : y ∈ Y := mem_hiltonMilnerCoreY.mpr ⟨by simp [y], by simp [y]; omega⟩
        have hyX : y ∉ X := Finset.disjoint_right.mp hXY hyY
        have hwy : w ≠ y := fun h ↦ hwY (h ▸ hyY)
        let S := insert w (insert y X)
        have hw_notin : w ∉ insert y X := fun h ↦
          (Finset.mem_insert.mp h).elim hwy hwX
        have hScard : #S = t + 2 := by
          rw [Finset.card_insert_of_notMem hw_notin, Finset.card_insert_of_notMem hyX, hX]
        obtain ⟨e, hesub, hecard⟩ := exists_superset_card_eq hScard htk (by omega)
        have hemem : e ∈ (hiltonMilnerT n k t).edges := by
          rw [mem_edges_hiltonMilnerT (by omega) hkn]
          refine Or.inl ⟨hecard, (Finset.subset_insert y X).trans
            ((Finset.subset_insert w _).trans hesub), ?_⟩
          exact ⟨y, Finset.mem_inter.mpr
            ⟨hesub (Finset.mem_insert_of_mem (Finset.mem_insert_self y X)), hyY⟩⟩
        exact (adj_primalGraph_of_mem_edges hemem (Ne.symm hw)
          (hesub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv₀X)))
          (hesub (Finset.mem_insert_self w _))).reachable

end PrimalGraphConnected

end Papers.arxiv_2608_06810
