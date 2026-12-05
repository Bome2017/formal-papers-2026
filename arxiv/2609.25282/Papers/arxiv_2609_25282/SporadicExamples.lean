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

public import Papers.arxiv_2609_25282.Automorphisms
public import Papers.arxiv_2609_25282.SzekeresIntransitive

/-!
# Concrete Family Members and Sporadic Rigidity Examples (Section 3.5 & Section 3.6)

Formalizes the first concrete members `p = 13, 29, 37` of the doubled Szekeres family `Γ_p`
(`MScript35.tex` lines 567--569) and Section 3.6 (`\label{rigid}`, `MScript35.tex` lines 571--597)
of Štefan Gyürki, *"An infinite family of intransitive directed strongly regular graphs with
rank 6 Weisfeiler--Leman closure"* (`arXiv:2609.25282`), proved under standard Lean axioms:

1. **First concrete members `p = 13, 29, 37`**:
   `gammaP_thirteen_spec`, `gammaP_twentyNine_spec`, and `gammaP_thirtySeven_spec`, giving
   intransitive proper DSRGs with parameters `(54, 26, 13, 12, 13)`, `(118, 58, 29, 28, 29)`, and
   `(150, 74, 37, 36, 37)` and noncommutative non-Schurian rank-`6` WL-closures.
2. **Order-`15` intransitive doubly regular tournament and order-`30` DSRG**:
   `isDoublyRegularTournament_intransDRT15`, `not_isVertexTransitive_intransDRT15`, and
   `order30_intransitive_dsrg_spec` (`(30, 14, 7, 6, 7)`).
3. **Order-`23` rigid non-self-reversed doubly regular tournament and order-`46` rigid DSRG**:
   `isDoublyRegularTournament_rigidDRT23`, `subsingleton_iso_rigidDRT23`,
   `isEmpty_antiAut_rigidDRT23`, `rigid_order23_doubling_spec`, and `order46_rigid_dsrg_spec`
   (`(46, 22, 11, 10, 11)`).

## Main declarations

- `Papers.arxiv_2609_25282.gammaP_thirteen_spec`
- `Papers.arxiv_2609_25282.gammaP_twentyNine_spec`
- `Papers.arxiv_2609_25282.gammaP_thirtySeven_spec`
- `Papers.arxiv_2609_25282.isDoublyRegularTournament_intransDRT15`
- `Papers.arxiv_2609_25282.not_isVertexTransitive_intransDRT15`
- `Papers.arxiv_2609_25282.order30_intransitive_dsrg_spec`
- `Papers.arxiv_2609_25282.isDoublyRegularTournament_rigidDRT23`
- `Papers.arxiv_2609_25282.subsingleton_iso_rigidDRT23`
- `Papers.arxiv_2609_25282.isEmpty_antiAut_rigidDRT23`
- `Papers.arxiv_2609_25282.rigid_order23_doubling_spec`
- `Papers.arxiv_2609_25282.order46_rigid_dsrg_spec`

## Source correspondence

- `MScript35.tex` (`arXiv:2609.25282`):
  - Section 3.5 concrete parameters (lines 567--569): `gammaP_thirteen_spec`,
    `gammaP_twentyNine_spec`, `gammaP_thirtySeven_spec`.
  - Section 3.6 `\label{rigid}` (lines 571--597): `isDoublyRegularTournament_intransDRT15`,
    `not_isVertexTransitive_intransDRT15`, `order30_intransitive_dsrg_spec`,
    `isDoublyRegularTournament_rigidDRT23`, `subsingleton_iso_rigidDRT23`,
    `isEmpty_antiAut_rigidDRT23`, `rigid_order23_doubling_spec`, `order46_rigid_dsrg_spec`.
-/

public section

namespace Papers.arxiv_2609_25282

open AssociationScheme Digraph Finset

/-! ### 1. First Concrete Members of the Doubled Szekeres Family (`p = 13, 29, 37`) -/

section ConcreteSzekeresMembers

private lemma gammaP_spec_of_prime (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (hp13 : 13 ≤ p) :
    (gammaP p).IsProperDSRGWith (4 * p + 2) (2 * p) p (p - 1) p ∧
      ¬ (gammaP p).IsVertexTransitive ∧
      (gammaP p).wlRank = 6 ∧
      ¬ IsSchurianScheme (gammaPScheme p) := by
  have hdrt := isDoublyRegularTournament_szekeresTournament p hp8
  have hintr := not_isVertexTransitive_szekeresTournament p hp8 hp13
  have hdsrg := isProperDSRGWith_paperDoublingDigraph hdrt
  have h1 : 8 * ((p - 1) / 2) + 6 = 4 * p + 2 := by omega
  have h2 : 4 * ((p - 1) / 2) + 2 = 2 * p := by omega
  have h3 : 2 * ((p - 1) / 2) + 1 = p := by omega
  have h4 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [h1, h2, h3, h4] at hdsrg
  exact ⟨hdsrg, not_isVertexTransitive_paperDoublingDigraph hdrt hintr,
    wlRank_paperDoublingDigraph_eq_six hdrt, not_isSchurianScheme_schemeMatrix hdrt hintr⟩

/-- First member `p = 13` (`MScript35.tex` lines 567--569): `Γ_{13}` is an intransitive proper
DSRG with parameters `(54, 26, 13, 12, 13)` and noncommutative non-Schurian rank-`6` WL-closure.
-/
theorem gammaP_thirteen_spec :
    (gammaP 13).IsProperDSRGWith 54 26 13 12 13 ∧
      ¬ (gammaP 13).IsVertexTransitive ∧
      (gammaP 13).wlRank = 6 ∧
      ¬ IsSchurianScheme (gammaPScheme 13) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact gammaP_spec_of_prime 13 (by decide) (by decide)

/-- Second member `p = 29` (`MScript35.tex` lines 567--569): `Γ_{29}` is an intransitive proper
DSRG with parameters `(118, 58, 29, 28, 29)` and noncommutative non-Schurian rank-`6` WL-closure.
-/
theorem gammaP_twentyNine_spec :
    (gammaP 29).IsProperDSRGWith 118 58 29 28 29 ∧
      ¬ (gammaP 29).IsVertexTransitive ∧
      (gammaP 29).wlRank = 6 ∧
      ¬ IsSchurianScheme (gammaPScheme 29) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact gammaP_spec_of_prime 29 (by decide) (by decide)

/-- Third member `p = 37` (`MScript35.tex` lines 567--569): `Γ_{37}` is an intransitive proper
DSRG with parameters `(150, 74, 37, 36, 37)` and noncommutative non-Schurian rank-`6` WL-closure.
-/
theorem gammaP_thirtySeven_spec :
    (gammaP 37).IsProperDSRGWith 150 74 37 36 37 ∧
      ¬ (gammaP 37).IsVertexTransitive ∧
      (gammaP 37).wlRank = 6 ∧
      ¬ IsSchurianScheme (gammaPScheme 37) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact gammaP_spec_of_prime 37 (by decide) (by decide)

end ConcreteSzekeresMembers

/-! ### 2. Finite Certification Helpers for Section 3.6 Witnesses -/

section FiniteCertification

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a, p a ↔ q (e a)) :
    #(univ.filter p) = #(univ.filter q) := by
  refine Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, (hpq a).mp (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply b⟩)
  have hqb : q b := (mem_filter.mp hb).2
  rw [← e.apply_symm_apply b] at hqb
  exact (hpq (e.symm b)).mpr hqb

private def col0 {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (x : Fin n) : ℕ :=
  ∑ y : Fin n, if D.Adj x y then
    (∑ z : Fin n, if D.Adj x z ∧ D.Adj y z then
      (#(univ.filter fun w : Fin n ↦ D.Adj x w ∧ D.Adj y w ∧ D.Adj z w) + 1) ^ 2
    else 0) ^ 2
  else 0

private lemma col0_iso {n : ℕ} {D E : Digraph (Fin n)} [DecidableRel D.Adj]
    [DecidableRel E.Adj] (φ : D.Iso E) (x : Fin n) :
    col0 E (φ x) = col0 D x := by
  refine (Fintype.sum_equiv φ.toEquiv
    (fun y ↦ if D.Adj x y then
      (∑ z : Fin n, if D.Adj x z ∧ D.Adj y z then
        (#(univ.filter fun w : Fin n ↦ D.Adj x w ∧ D.Adj y w ∧ D.Adj z w) + 1) ^ 2
      else 0) ^ 2
    else 0)
    (fun y' ↦ if E.Adj (φ x) y' then
      (∑ z' : Fin n, if E.Adj (φ x) z' ∧ E.Adj y' z' then
        (#(univ.filter fun w' : Fin n ↦ E.Adj (φ x) w' ∧ E.Adj y' w' ∧ E.Adj z' w') + 1) ^ 2
      else 0) ^ 2
    else 0)
    fun y ↦ ?_).symm
  change (if D.Adj x y then _ else 0) = if E.Adj (φ x) (φ y) then _ else 0
  by_cases hxy : D.Adj x y
  · have hxy' : E.Adj (φ x) (φ y) := φ.map_rel_iff.mpr hxy
    simp only [hxy, hxy', ↓reduceIte]
    refine congrArg (· ^ 2) (Fintype.sum_equiv φ.toEquiv
      (fun z ↦ if D.Adj x z ∧ D.Adj y z then
        (#(univ.filter fun w : Fin n ↦ D.Adj x w ∧ D.Adj y w ∧ D.Adj z w) + 1) ^ 2
      else 0)
      (fun z' ↦ if E.Adj (φ x) z' ∧ E.Adj (φ y) z' then
        (#(univ.filter fun w' : Fin n ↦ E.Adj (φ x) w' ∧ E.Adj (φ y) w' ∧ E.Adj z' w') + 1) ^ 2
      else 0)
      fun z ↦ ?_)
    change (if D.Adj x z ∧ D.Adj y z then _ else 0) =
      if E.Adj (φ x) (φ z) ∧ E.Adj (φ y) (φ z) then _ else 0
    refine ite_congr (propext (and_congr φ.map_rel_iff.symm φ.map_rel_iff.symm))
      (fun _ ↦ ?_) fun _ ↦ rfl
    refine congrArg (fun k ↦ (k + 1) ^ 2) (card_filter_equiv φ.toEquiv fun w ↦ ?_)
    exact and_congr φ.map_rel_iff.symm (and_congr φ.map_rel_iff.symm φ.map_rel_iff.symm)
  · have hxy' : ¬ E.Adj (φ x) (φ y) := mt φ.map_rel_iff.mp hxy
    simp only [hxy, hxy', ↓reduceIte]

private def invColor {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (x : Fin n) : ℕ :=
  ∑ y : Fin n, if D.Adj x y then ((col0 D y % 127) + 1) ^ 2 else 0

private lemma invColor_iso {n : ℕ} {D E : Digraph (Fin n)} [DecidableRel D.Adj]
    [DecidableRel E.Adj] (φ : D.Iso E) (x : Fin n) :
    invColor E (φ x) = invColor D x := by
  refine (Fintype.sum_equiv φ.toEquiv
    (fun y ↦ if D.Adj x y then ((col0 D y % 127) + 1) ^ 2 else 0)
    (fun y' ↦ if E.Adj (φ x) y' then ((col0 E y' % 127) + 1) ^ 2 else 0)
    fun y ↦ ?_).symm
  change (if D.Adj x y then _ else 0) = if E.Adj (φ x) (φ y) then _ else 0
  by_cases hxy : D.Adj x y
  · have hxy' : E.Adj (φ x) (φ y) := φ.map_rel_iff.mpr hxy
    simp only [hxy, hxy', ↓reduceIte]
    exact congrArg (fun k ↦ ((k % 127) + 1) ^ 2) (col0_iso φ y).symm
  · have hxy' : ¬ E.Adj (φ x) (φ y) := mt φ.map_rel_iff.mp hxy
    simp only [hxy, hxy', ↓reduceIte]

private lemma isDoublyRegularTournament_of_decide {n : ℕ} [NeZero n] (T : Digraph (Fin n))
    [DecidableRel T.Adj] (q : ℕ) (hn : n = 4 * q + 3)
    (hloop : ∀ v : Fin n, ¬ T.Adj v v)
    (htour : ∀ u v : Fin n, u ≠ v → (T.Adj u v ↔ ¬ T.Adj v u))
    (hout : ∀ v : Fin n, #(univ.filter fun w : Fin n ↦ T.Adj v w) = 2 * q + 1)
    (hinter : ∀ x y : Fin n, x < y →
      #(univ.filter fun z : Fin n ↦ T.Adj x z ∧ T.Adj y z) = q) :
    T.IsDoublyRegularTournament q := by
  have hT : T.IsTournament :=
    isTournament_iff_isLoopless_and_forall_ne.mpr ⟨hloop, fun _ _ huv ↦ htour _ _ huv⟩
  refine ⟨inferInstance, hT, fun v ↦ ⟨?_, ?_⟩, fun x y hxy ↦ ?_⟩
  · rw [T.outDegree_eq_card_filter v, hout v]
  · have hsum := hT.outDegree_add_inDegree v
    rw [T.outDegree_eq_card_filter v, hout v, Fintype.card_fin] at hsum
    omega
  · have hncard : (T.outNeighborSet x ∩ T.outNeighborSet y).ncard =
        #(univ.filter fun z : Fin n ↦ T.Adj x z ∧ T.Adj y z) := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext z
      simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_coe, mem_filter, mem_univ,
        true_and]
    rw [hncard]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hinter x y hlt
    · rw [Finset.filter_congr fun _ _ ↦ and_comm]
      exact hinter y x hgt

end FiniteCertification

/-! ### 3. Section 3.6: Sporadic Order-30 Intransitive and Order-46 Rigid DSRGs -/

section SectionThreeSix

/-- The explicit order-`15` tournament `intransDRT15` (`MScript35.tex` lines 574--579) is a
doubly regular tournament with parameter `q = 3` (out-degree `7`). -/
theorem isDoublyRegularTournament_intransDRT15 : intransDRT15.IsDoublyRegularTournament 3 :=
  isDoublyRegularTournament_of_decide intransDRT15 3 rfl
    (by decide) (by decide) (by decide) (by decide)

/-- The explicit order-`15` doubly regular tournament `intransDRT15` is not vertex-transitive. -/
theorem not_isVertexTransitive_intransDRT15 : ¬ intransDRT15.IsVertexTransitive := by
  intro hvt
  obtain ⟨φ, hφ⟩ := hvt 0 8
  have hne : col0 intransDRT15 0 ≠ col0 intransDRT15 8 := by decide
  exact hne (by rw [← hφ, col0_iso φ 0])

/-- **Section 3.6 order-30 construction (`MScript35.tex` lines 574--579)**: doubling
`intransDRT15` yields an intransitive proper DSRG of order `30` with parameters
`(30, 14, 7, 6, 7)` whose Weisfeiler--Leman closure is a non-Schurian homogeneous
association scheme of rank `6`. -/
theorem order30_intransitive_dsrg_spec :
    (paperDoublingDigraph intransDRT15).IsProperDSRGWith 30 14 7 6 7 ∧
      ¬ (paperDoublingDigraph intransDRT15).IsVertexTransitive ∧
      (paperDoublingDigraph intransDRT15).wlRank = 6 ∧
      ¬ IsSchurianScheme (schemeMatrix intransDRT15 ℂ) :=
  ⟨isProperDSRGWith_paperDoublingDigraph isDoublyRegularTournament_intransDRT15,
    not_isVertexTransitive_paperDoublingDigraph isDoublyRegularTournament_intransDRT15
      not_isVertexTransitive_intransDRT15,
    wlRank_paperDoublingDigraph_eq_six isDoublyRegularTournament_intransDRT15,
    not_isSchurianScheme_schemeMatrix isDoublyRegularTournament_intransDRT15
      not_isVertexTransitive_intransDRT15⟩

/-- The explicit order-`23` tournament `rigidDRT23` (`MScript35.tex` lines 581--597) is a
doubly regular tournament with parameter `q = 5` (out-degree `11`). -/
theorem isDoublyRegularTournament_rigidDRT23 : rigidDRT23.IsDoublyRegularTournament 5 :=
  isDoublyRegularTournament_of_decide rigidDRT23 5 rfl
    (by decide) (by decide) (by decide) (by decide)

/-- The explicit order-`23` doubly regular tournament `rigidDRT23` has trivial automorphism
group (`Subsingleton (rigidDRT23.Iso rigidDRT23)`). -/
theorem subsingleton_iso_rigidDRT23 : Subsingleton (rigidDRT23.Iso rigidDRT23) := by
  have hinj : Function.Injective (invColor rigidDRT23) := by decide
  refine ⟨fun φ ψ ↦ RelIso.ext fun x ↦ ?_⟩
  have hfix : ∀ χ : rigidDRT23.Iso rigidDRT23, ∀ v : Fin 23, χ v = v :=
    fun χ v ↦ hinj (invColor_iso χ v)
  exact (hfix φ x).trans (hfix ψ x).symm

/-- The explicit order-`23` doubly regular tournament `rigidDRT23` is not isomorphic to its
reverse (`IsEmpty rigidDRT23.AntiAut`). -/
theorem isEmpty_antiAut_rigidDRT23 : IsEmpty rigidDRT23.AntiAut := by
  let _ : DecidableRel rigidDRT23.reverse.Adj := fun x y ↦
    inferInstanceAs (Decidable (rigidDRT23.Adj y x))
  have hanti : ∀ y : Fin 23, invColor rigidDRT23.reverse y ≠ invColor rigidDRT23 0 := by
    decide
  exact ⟨fun f ↦ hanti (f 0) (invColor_iso f 0)⟩

/-- **Section 3.6 order-23 specialization (`MScript35.tex` lines 583--595)**: if `T` is a rigid
doubly regular tournament of order `23` (`q = 5`) not isomorphic to its reverse, then
`paperDoublingDigraph T` is a rigid proper DSRG with parameters `(46, 22, 11, 10, 11)` whose
Weisfeiler--Leman closure is the homogeneous noncommutative non-Schurian rank-`6` association
scheme `schemeMatrix T ℂ`. -/
theorem rigid_order23_doubling_spec {V : Type*} [Fintype V] [DecidableEq V] {T : Digraph V}
    (h : T.IsDoublyRegularTournament 5) (hiso : Subsingleton (T.Iso T))
    (hanti : IsEmpty T.AntiAut) :
    (paperDoublingDigraph T).IsProperDSRGWith 46 22 11 10 11 ∧
      Subsingleton ((paperDoublingDigraph T).Iso (paperDoublingDigraph T)) ∧
      IsAssociationScheme (0 : Fin 6) (schemeMatrix T ℂ) ∧
      ¬ IsCommAssociationScheme (0 : Fin 6) (schemeMatrix T ℂ) ∧
      coherentClosure {(paperDoublingDigraph T).adjMatrix ℂ} =
        (isAssociationScheme_schemeMatrix h).boseMesnerCoherentAlgebra ∧
      (paperDoublingDigraph T).wlRank = 6 ∧
      ¬ IsSchurianScheme (schemeMatrix T ℂ) := by
  have hnot : ¬ T.IsVertexTransitive := fun hvt ↦ by
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y ↦ by
      obtain ⟨φ, rfl⟩ := hvt x y
      rw [Subsingleton.elim φ (RelIso.refl T.Adj)]
      rfl
    have hcard := h.card_eq
    omega
  exact ⟨isProperDSRGWith_paperDoublingDigraph h,
    isRigid_paperDoublingDigraph_of_subsingleton_iso_of_isEmpty_antiAut h hiso hanti,
    isAssociationScheme_schemeMatrix h,
    not_isCommAssociationScheme_schemeMatrix h,
    coherentClosure_paperDoublingDigraph_eq h,
    wlRank_paperDoublingDigraph_eq_six h,
    not_isSchurianScheme_schemeMatrix h hnot⟩

/-- **Section 3.6 concrete rigid witness (`MScript35.tex` lines 583--597)**:
`paperDoublingDigraph rigidDRT23` is a rigid proper DSRG with parameters `(46, 22, 11, 10, 11)`
whose Weisfeiler--Leman closure is the homogeneous noncommutative non-Schurian rank-`6`
association scheme `schemeMatrix rigidDRT23 ℂ`. -/
theorem order46_rigid_dsrg_spec :
    (paperDoublingDigraph rigidDRT23).IsProperDSRGWith 46 22 11 10 11 ∧
      Subsingleton ((paperDoublingDigraph rigidDRT23).Iso (paperDoublingDigraph rigidDRT23)) ∧
      IsAssociationScheme (0 : Fin 6) (schemeMatrix rigidDRT23 ℂ) ∧
      ¬ IsCommAssociationScheme (0 : Fin 6) (schemeMatrix rigidDRT23 ℂ) ∧
      coherentClosure {(paperDoublingDigraph rigidDRT23).adjMatrix ℂ} =
        (isAssociationScheme_schemeMatrix
          isDoublyRegularTournament_rigidDRT23).boseMesnerCoherentAlgebra ∧
      (paperDoublingDigraph rigidDRT23).wlRank = 6 ∧
      ¬ IsSchurianScheme (schemeMatrix rigidDRT23 ℂ) :=
  rigid_order23_doubling_spec isDoublyRegularTournament_rigidDRT23
    subsingleton_iso_rigidDRT23 isEmpty_antiAut_rigidDRT23

end SectionThreeSix

end Papers.arxiv_2609_25282
