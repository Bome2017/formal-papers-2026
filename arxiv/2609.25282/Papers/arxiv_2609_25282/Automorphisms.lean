module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štefan Gyürki, "An infinite family of
   intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure",
   arXiv:2609.25282, https://arxiv.org/abs/2609.25282v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25282.WLClosure

/-!
# Automorphisms, Intransitivity, Non-Schurian Schemes, and Rigidity

Formalizes Sections 3.3 (automorphisms and intransitivity) and 3.6 (rigidity) of Štefan Gyürki,
*"An infinite family of intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman
closure"* (`arXiv:2609.25282`) under standard Lean axioms, reusing `Digraph.ExtendedAut`,
`ExtendedAut.autSubgroup`, `ExtendedAut.isoMulEquivAutSubgroup`,
`ExtendedAut.autSubgroup_index_le_two`,
`Digraph.isVertexTransitive_of_extendedAut_isPretransitive_of_odd`,
`Digraph.subsingleton_extendedAut_iff`, `AssociationScheme.IsSchurianScheme`,
`AssociationScheme.SchemeAut`, `Digraph.digraphAutSubgroup`,
`AssociationScheme.schemeAut_eq_digraphAutSubgroup_of_coherentClosure_eq`, and
`AssociationScheme.not_isSchurianScheme_of_coherentClosure_eq_of_not_isVertexTransitive` from
`PaperLib`.

## Main declarations

- `Papers.arxiv_2609_25282.isVertexTransitive_of_extendedAut_transitive`
- `Papers.arxiv_2609_25282.paperDoublingIso_preserves_coherentClosure`
- `Papers.arxiv_2609_25282.paperDoublingIso_preserves_schemeMatrix`
- `Papers.arxiv_2609_25282.paperDoublingIso_fst_eq`
- `Papers.arxiv_2609_25282.paperDoublingIso_snd_const`
- `Papers.arxiv_2609_25282.paperDoublingIso_classification`
- `Papers.arxiv_2609_25282.paperDoublingIsoToExtendedAut`
- `Papers.arxiv_2609_25282.extendedAutToPaperDoublingIso`
- `Papers.arxiv_2609_25282.paperDoublingIsoEquivExtendedAut`
- `Papers.arxiv_2609_25282.not_isVertexTransitive_paperDoublingDigraph`
- `Papers.arxiv_2609_25282.schemeAut_schemeMatrix_eq_aut_paperDoublingDigraph`
- `Papers.arxiv_2609_25282.not_isSchurianScheme_schemeMatrix`
- `Papers.arxiv_2609_25282.isRigid_paperDoublingDigraph_of_subsingleton_extendedAut`
- `Papers.arxiv_2609_25282.isRigid_paperDoublingDigraph_of_subsingleton_iso_of_isEmpty_antiAut`

## Source correspondence

- `MScript35.tex` (`arXiv:2609.25282`):
  - Section 2.2 (lines 203--217) & Section 2.4 (lines 288--293):
    `AssociationScheme.IsSchurianScheme`, `AssociationScheme.SchemeAut`,
    `Digraph.ExtendedAut`, `ExtendedAut.autSubgroup`, `ExtendedAut.isoMulEquivAutSubgroup`,
    `ExtendedAut.autSubgroup_index_le_two` (imported from `PaperLib`).
  - Section 3.3 & Lemma `\label{ext}` (lines 435--465):
    `isVertexTransitive_of_extendedAut_transitive`, `paperDoublingIso_preserves_schemeMatrix`,
    `paperDoublingIso_classification`, `paperDoublingIsoEquivExtendedAut`.
  - Theorem `\label{intrans}` (lines 467--480): `not_isVertexTransitive_paperDoublingDigraph`.
  - Corollary `\label{nsc}` (lines 482--496):
    `schemeAut_schemeMatrix_eq_aut_paperDoublingDigraph`, `not_isSchurianScheme_schemeMatrix`.
  - Section 3.6 `\label{rigid}` (lines 591--595):
    `isRigid_paperDoublingDigraph_of_subsingleton_extendedAut`,
    `isRigid_paperDoublingDigraph_of_subsingleton_iso_of_isEmpty_antiAut`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph

namespace Papers.arxiv_2609_25282

/-! ### 1. Transitivity of Extended Automorphisms Implies Vertex-Transitivity -/

/-- If `T` is a doubly regular tournament whose extended automorphism group `ExtendedAut T` acts
transitively on `V`, then `T` is vertex-transitive. -/
theorem isVertexTransitive_of_extendedAut_transitive {V : Type*} [Fintype V] {T : Digraph V}
    {q : ℕ} (h : IsDoublyRegularTournament T q)
    (hvt : MulAction.IsPretransitive (ExtendedAut T) V) : T.IsVertexTransitive := by
  have hcard := h.card_eq
  exact Digraph.isVertexTransitive_of_extendedAut_isPretransitive_of_odd
    ⟨2 * q + 1, by omega⟩ hvt

/-! ### 2. Preservation of Weisfeiler--Leman Closure and Automorphism Group Isomorphism -/

/-- Every automorphism of `paperDoublingDigraph T` preserves every matrix in
`coherentClosure {(paperDoublingDigraph T).adjMatrix ℂ}`. -/
theorem paperDoublingIso_preserves_coherentClosure {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T))
    {M : Matrix (V × Fin 2) (V × Fin 2) ℂ}
    (hM : M ∈ coherentClosure {(paperDoublingDigraph T).adjMatrix ℂ}) (p r : V × Fin 2) :
    M (φ p) (φ r) = M p r := by
  refine coherentClosure_perm_invariant φ.toEquiv (fun N hN a b ↦ ?_) hM p r
  rw [Set.mem_singleton_iff.mp hN]
  by_cases hadj : (paperDoublingDigraph T).Adj a b
  · exact (Digraph.adjMatrix_apply_of_adj (φ.map_rel_iff.mpr hadj)).trans
      (Digraph.adjMatrix_apply_of_adj hadj).symm
  · exact (Digraph.adjMatrix_apply_of_not_adj (mt φ.map_rel_iff.mp hadj)).trans
      (Digraph.adjMatrix_apply_of_not_adj hadj).symm

/-- For a doubly regular tournament `T`, every automorphism of `paperDoublingDigraph T` preserves
each of the six basis matrices `schemeMatrix T ℂ i`. -/
theorem paperDoublingIso_preserves_schemeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q)
    (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T)) (i : Fin 6) (p r : V × Fin 2) :
    schemeMatrix T ℂ i (φ p) (φ r) = schemeMatrix T ℂ i p r :=
  paperDoublingIso_preserves_coherentClosure φ (by
    rw [coherentClosure_paperDoublingDigraph_eq h,
      (isAssociationScheme_schemeMatrix h).mem_boseMesnerCoherentAlgebra_iff]
    exact (isAssociationScheme_schemeMatrix h).apply_mem_boseMesnerSubmodule i) p r

private lemma paperDoublingIso_fst_zero_eq_one {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : IsDoublyRegularTournament T q)
    (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T)) (x : V) :
    (φ (x, 0)).1 = (φ (x, 1)).1 ∧ (φ (x, 0)).2 ≠ (φ (x, 1)).2 := by
  classical
  have hR1 := paperDoublingIso_preserves_schemeMatrix h φ 1 (x, 0) (x, 1)
  rw [schemeMatrix_one, twoLayerBlock_apply_zero_one, Matrix.one_apply_eq] at hR1
  rcases h0 : (φ (x, 0)) with ⟨u, a⟩
  rcases h1 : (φ (x, 1)) with ⟨v, b⟩
  rw [h0, h1] at hR1
  fin_cases a <;> fin_cases b <;> dsimp at hR1 ⊢
  · exact absurd hR1 zero_ne_one
  · rw [Matrix.one_apply] at hR1
    split_ifs at hR1 with huv
    · exact ⟨huv, by decide⟩
    · exact absurd hR1 zero_ne_one
  · rw [Matrix.one_apply] at hR1
    split_ifs at hR1 with huv
    · exact ⟨huv, by decide⟩
    · exact absurd hR1 zero_ne_one
  · exact absurd hR1 zero_ne_one

/-- Every automorphism of `paperDoublingDigraph T` preserves the fibres `{(x, 0), (x, 1)}`. -/
theorem paperDoublingIso_fst_eq {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : IsDoublyRegularTournament T q)
    (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T)) (x : V) (i : Fin 2) :
    (φ (x, i)).1 = (φ (x, 0)).1 := by
  fin_cases i
  · rfl
  · exact (paperDoublingIso_fst_zero_eq_one h φ x).1.symm

/-- For a doubly regular tournament `T`, `(φ (x, 0)).2` is constant across `x : V`. -/
theorem paperDoublingIso_snd_const {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : IsDoublyRegularTournament T q)
    (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T)) (x y : V) :
    (φ (x, 0)).2 = (φ (y, 0)).2 := by
  classical
  have hadj_eq : ∀ u v : V, T.Adj u v → (φ (u, 0)).2 = (φ (v, 0)).2 := fun u v huv ↦ by
    have hR4 := paperDoublingIso_preserves_schemeMatrix h φ 4 (u, 0) (v, 0)
    rw [schemeMatrix_four, twoLayerBlock_apply_zero_zero,
      Digraph.adjMatrix_apply_of_adj huv] at hR4
    rcases h0 : (φ (u, 0)) with ⟨u', a⟩
    rcases h1 : (φ (v, 0)) with ⟨v', b⟩
    rw [h0, h1] at hR4
    fin_cases a <;> fin_cases b <;> dsimp at hR4 ⊢ <;> exact absurd hR4 zero_ne_one
  by_cases hxy : x = y
  · subst hxy; rfl
  · rcases h.isTournament.adj_or_adj hxy with huv | huv
    exacts [hadj_eq x y huv, (hadj_eq y x huv).symm]

/-- Classification of automorphisms `φ` of `paperDoublingDigraph T`: either
`φ (x, i) = (g x, i)` with `g` an automorphism of `T`, or `φ (x, i) = (g x, 1 - i)` with `g` an
anti-automorphism of `T`. -/
theorem paperDoublingIso_classification {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : IsDoublyRegularTournament T q)
    (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T)) :
    ((∀ x : V, ∀ i : Fin 2, φ (x, i) = ((φ (x, 0)).1, i)) ∧
      ∀ x y : V, T.Adj (φ (x, 0)).1 (φ (y, 0)).1 ↔ T.Adj x y) ∨
    ((∀ x : V, ∀ i : Fin 2, φ (x, i) = ((φ (x, 0)).1, 1 - i)) ∧
      ∀ x y : V, T.Adj (φ (x, 0)).1 (φ (y, 0)).1 ↔ T.Adj y x) := by
  obtain ⟨x₀⟩ := h.nonempty
  have hc : (φ (x₀, 0)).2 = 0 ∨ (φ (x₀, 0)).2 = 1 := by omega
  rcases hc.imp (fun h0 x ↦ (paperDoublingIso_snd_const h φ x x₀).trans h0)
      (fun h1 x ↦ (paperDoublingIso_snd_const h φ x x₀).trans h1) with h0 | h1
  · refine .inl ⟨fun x i ↦ Prod.ext (paperDoublingIso_fst_eq h φ x i) ?_, fun x y ↦ ?_⟩
    · have hne := (paperDoublingIso_fst_zero_eq_one h φ x).2
      rw [h0 x] at hne
      fin_cases i <;> dsimp
      · exact h0 x
      · omega
    · have hadj := φ.map_rel_iff (a := (x, 0)) (b := (y, 0))
      rwa [show φ (x, 0) = ((φ (x, 0)).1, 0) from Prod.ext rfl (h0 x),
        show φ (y, 0) = ((φ (y, 0)).1, 0) from Prod.ext rfl (h0 y),
        paperDoublingDigraph_adj_zero, paperDoublingDigraph_adj_zero] at hadj
  · refine .inr ⟨fun x i ↦ Prod.ext (paperDoublingIso_fst_eq h φ x i) ?_, fun x y ↦ ?_⟩
    · have hne := (paperDoublingIso_fst_zero_eq_one h φ x).2
      rw [h1 x] at hne
      fin_cases i <;> dsimp
      · rw [h1 x]
      · change (φ (x, 1)).2 = 0; omega
    · have hadj := φ.map_rel_iff (a := (y, 0)) (b := (x, 0))
      rwa [show φ (y, 0) = ((φ (y, 0)).1, 1) from Prod.ext rfl (h1 y),
        show φ (x, 0) = ((φ (x, 0)).1, 1) from Prod.ext rfl (h1 x),
        paperDoublingDigraph_adj_one, paperDoublingDigraph_adj_zero] at hadj

/-- Group homomorphism from automorphisms of `paperDoublingDigraph T` to `ExtendedAut T`,
mapping `φ` to `x ↦ (φ (x, 0)).1`. -/
@[expose] noncomputable def paperDoublingIsoToExtendedAut {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q) :
    ((paperDoublingDigraph T).Iso (paperDoublingDigraph T)) →* ExtendedAut T where
  toFun φ :=
    { toEquiv :=
        { toFun := fun x ↦ (φ (x, 0)).1
          invFun := fun y ↦ (φ.symm (y, 0)).1
          left_inv := fun x ↦ (paperDoublingIso_fst_eq h φ.symm _ _).symm.trans
            (congrArg Prod.fst (φ.symm_apply_apply (x, 0)))
          right_inv := fun y ↦ (paperDoublingIso_fst_eq h φ _ _).symm.trans
            (congrArg Prod.fst (φ.apply_symm_apply (y, 0))) }
      isIsoOrAntiAut :=
        (paperDoublingIso_classification h φ).imp (fun ⟨_, hi⟩ ↦ hi) fun ⟨_, ha⟩ ↦ ha }
  map_one' := ExtendedAut.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' φ₁ φ₂ := ExtendedAut.ext (Equiv.ext fun x ↦
    paperDoublingIso_fst_eq h φ₁ (φ₂ (x, 0)).1 (φ₂ (x, 0)).2)

@[simp] theorem paperDoublingIsoToExtendedAut_apply {V : Type*} [Fintype V] {T : Digraph V}
    {q : ℕ} (h : IsDoublyRegularTournament T q)
    (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T)) (x : V) :
    paperDoublingIsoToExtendedAut h φ x = (φ (x, 0)).1 := rfl

/-- Group homomorphism from `ExtendedAut T` to automorphisms of `paperDoublingDigraph T`,
preserving layers on `ExtendedAut.autSubgroup T` and swapping `i ↦ 1 - i` outside
`ExtendedAut.autSubgroup T`. -/
@[expose] noncomputable def extendedAutToPaperDoublingIso {V : Type*} (T : Digraph V) :
    ExtendedAut T →* ((paperDoublingDigraph T).Iso (paperDoublingDigraph T)) where
  toFun g := by
    classical
    refine
      { toFun := fun p ↦ (g p.1, if g ∈ ExtendedAut.autSubgroup T then p.2 else 1 - p.2)
        invFun := fun p ↦ (g⁻¹ p.1, if g ∈ ExtendedAut.autSubgroup T then p.2 else 1 - p.2)
        left_inv := fun ⟨x, i⟩ ↦ by
          by_cases hg : g ∈ ExtendedAut.autSubgroup T <;> fin_cases i <;> simp [hg]
        right_inv := fun ⟨x, i⟩ ↦ by
          by_cases hg : g ∈ ExtendedAut.autSubgroup T <;> fin_cases i <;> simp [hg]
        map_rel_iff' := fun {p r} ↦ ?_ }
    rcases p with ⟨x, i⟩
    rcases r with ⟨y, j⟩
    by_cases hg : g ∈ ExtendedAut.autSubgroup T
    · have hm := ExtendedAut.mem_autSubgroup_iff.mp hg
      fin_cases j
      · simp [hg, hm x y]
      · simp [hg, hm y x]
    · have hr := ExtendedAut.map_adj_iff_rev_of_notMem hg
      fin_cases j
      · simp [hg, hr y x]
      · simp [hg, hr x y]
  map_one' := by classical exact RelIso.ext fun ⟨_, _⟩ ↦ by simp
  map_mul' g₁ g₂ := by
    classical
    refine RelIso.ext fun ⟨x, i⟩ ↦ Prod.ext rfl ?_
    change (if g₁ * g₂ ∈ ExtendedAut.autSubgroup T then i else 1 - i) =
      if g₁ ∈ ExtendedAut.autSubgroup T then (if g₂ ∈ ExtendedAut.autSubgroup T then i else 1 - i)
      else 1 - (if g₂ ∈ ExtendedAut.autSubgroup T then i else 1 - i)
    rw [ExtendedAut.mul_mem_autSubgroup_iff]
    by_cases h1 : g₁ ∈ ExtendedAut.autSubgroup T <;>
      by_cases h2 : g₂ ∈ ExtendedAut.autSubgroup T <;> fin_cases i <;> simp [h1, h2]

@[simp] theorem extendedAutToPaperDoublingIso_apply {V : Type*} (T : Digraph V)
    (g : ExtendedAut T) (x : V) (i : Fin 2) :
    extendedAutToPaperDoublingIso T g (x, i) =
      (g x, @ite (Fin 2) (g ∈ ExtendedAut.autSubgroup T)
        (Classical.propDecidable _) i (1 - i)) :=
  rfl

/-- Group isomorphism between the automorphism group of `paperDoublingDigraph T` and
`ExtendedAut T` for any doubly regular tournament `T`. -/
@[expose] noncomputable def paperDoublingIsoEquivExtendedAut {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q) :
    ((paperDoublingDigraph T).Iso (paperDoublingDigraph T)) ≃* ExtendedAut T where
  toFun := paperDoublingIsoToExtendedAut h
  invFun := extendedAutToPaperDoublingIso T
  left_inv φ := by
    classical
    refine RelIso.ext fun ⟨x, i⟩ ↦ ?_
    rcases paperDoublingIso_classification h φ with ⟨hact, hiso⟩ | ⟨hact, hanti⟩
    · simp [show paperDoublingIsoToExtendedAut h φ ∈ ExtendedAut.autSubgroup T from hiso,
        hact x i]
    · have hnot : paperDoublingIsoToExtendedAut h φ ∉ ExtendedAut.autSubgroup T := fun hm ↦ by
        obtain ⟨x₀⟩ := h.nonempty
        obtain ⟨y₀, hadj⟩ := T.outDegree_pos_iff.mp (by rw [h.outDegree_eq x₀]; omega)
        exact h.isOriented.not_adj_symm
          ((ExtendedAut.mem_autSubgroup_iff.mp hm x₀ y₀).mpr hadj) ((hanti y₀ x₀).mpr hadj)
      simp [hnot, hact x i]
  right_inv _ := ExtendedAut.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' := (paperDoublingIsoToExtendedAut h).map_mul'

@[simp] theorem paperDoublingIsoEquivExtendedAut_apply_apply {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q)
    (φ : (paperDoublingDigraph T).Iso (paperDoublingDigraph T)) (x : V) :
    paperDoublingIsoEquivExtendedAut h φ x = (φ (x, 0)).1 := rfl

@[simp] theorem paperDoublingIsoEquivExtendedAut_symm_apply {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q) (g : ExtendedAut T)
    (x : V) (i : Fin 2) :
    (paperDoublingIsoEquivExtendedAut h).symm g (x, i) =
      (g x, @ite (Fin 2) (g ∈ ExtendedAut.autSubgroup T)
        (Classical.propDecidable _) i (1 - i)) :=
  rfl

/-! ### 3. Intransitivity of `paperDoublingDigraph T` -/

/-- If a doubly regular tournament `T` is not vertex-transitive, then `paperDoublingDigraph T`
is not vertex-transitive. -/
theorem not_isVertexTransitive_paperDoublingDigraph {V : Type*} [Fintype V] {T : Digraph V}
    {q : ℕ} (h : IsDoublyRegularTournament T q) (hnot : ¬ T.IsVertexTransitive) :
    ¬ (paperDoublingDigraph T).IsVertexTransitive := by
  intro hvt; apply hnot
  refine isVertexTransitive_of_extendedAut_transitive h ⟨fun u v ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hvt (u, 0) (v, 0)
  exact ⟨paperDoublingIsoEquivExtendedAut h φ,
    by rw [ExtendedAut.smul_def, paperDoublingIsoEquivExtendedAut_apply_apply, hφ]⟩

/-! ### 4. Schurian Schemes and Non-Schurianness -/

/-- For every doubly regular tournament `T`, `SchemeAut (schemeMatrix T ℂ)` equals
`digraphAutSubgroup (paperDoublingDigraph T)`. -/
theorem schemeAut_schemeMatrix_eq_aut_paperDoublingDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q) :
    SchemeAut (schemeMatrix T ℂ) = digraphAutSubgroup (paperDoublingDigraph T) :=
  schemeAut_eq_digraphAutSubgroup_of_coherentClosure_eq (isAssociationScheme_schemeMatrix h)
    (coherentClosure_paperDoublingDigraph_eq h)

/-- If `T` is a non-vertex-transitive doubly regular tournament, then `schemeMatrix T ℂ` is
non-Schurian. -/
theorem not_isSchurianScheme_schemeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q)
    (hnot : ¬ T.IsVertexTransitive) : ¬ IsSchurianScheme (schemeMatrix T ℂ) :=
  not_isSchurianScheme_of_coherentClosure_eq_of_not_isVertexTransitive
    (isAssociationScheme_schemeMatrix h) (coherentClosure_paperDoublingDigraph_eq h)
    (not_isVertexTransitive_paperDoublingDigraph h hnot)

/-! ### 5. Rigidity of `paperDoublingDigraph T` -/

/-- If `ExtendedAut T` is trivial (`Subsingleton`), then `paperDoublingDigraph T` is rigid. -/
theorem isRigid_paperDoublingDigraph_of_subsingleton_extendedAut {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q)
    (hrigid : Subsingleton (ExtendedAut T)) :
    Subsingleton ((paperDoublingDigraph T).Iso (paperDoublingDigraph T)) :=
  (paperDoublingIsoEquivExtendedAut h).toEquiv.subsingleton

/-- If `T` is a rigid doubly regular tournament not isomorphic to its reverse, then
`paperDoublingDigraph T` is rigid. -/
theorem isRigid_paperDoublingDigraph_of_subsingleton_iso_of_isEmpty_antiAut
    {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ} (h : IsDoublyRegularTournament T q)
    (hiso : Subsingleton (T.Iso T)) (hanti : IsEmpty T.AntiAut) :
    Subsingleton ((paperDoublingDigraph T).Iso (paperDoublingDigraph T)) := by
  refine isRigid_paperDoublingDigraph_of_subsingleton_extendedAut h
    ((Digraph.subsingleton_extendedAut_iff fun hsymm ↦ ?_).mpr ⟨hiso, hanti⟩)
  obtain ⟨x₀⟩ := h.nonempty
  obtain ⟨_, hadj⟩ := T.outDegree_pos_iff.mp (by rw [h.outDegree_eq x₀]; omega)
  exact h.isOriented.not_adj_symm hadj (hsymm hadj)

end Papers.arxiv_2609_25282
