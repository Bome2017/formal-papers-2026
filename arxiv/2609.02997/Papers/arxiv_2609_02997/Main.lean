module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Zesheng Chen, "Finite-index
   extensions of essentially free countable Borel equivalence relations", arXiv:2609.02997,
   https://arxiv.org/abs/2609.02997, DOI: https://doi.org/10.5802/mrr.30. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.OrbitEquivalence.FiniteSubset

/-!
# Finite-Index Extensions of Essentially Free Countable Borel Equivalence Relations

Complete formalization of Jason Zesheng Chen, *"Finite-index extensions of essentially free
countable Borel equivalence relations"* (`arXiv:2609.02997v2`, September 2026).

## Main declarations

- `Papers.arxiv_2609_02997.cber_isFreeBorel_iff_freeAction`: characterization of free countable
  Borel equivalence relations via Borel actions of countable groups with trivial point stabilizers.
- `Papers.arxiv_2609_02997.cber_isEssentiallyFree_tfae`,
  `Papers.arxiv_2609_02997.cber_isEssentiallyFree_iff_borelReducible`: Kechris Chapter 10
  equivalence between Borel bireducibility and Borel reducibility to a free CBER on a standard
  Borel space.
- `Papers.arxiv_2609_02997.finiteIndex_extension_tfae`: equivalence between finite index in
  `Setoid.HasFiniteIndex`, finitely many `E`-classes inside each `F`-class, and `Finite` classwise
  quotients.
- `Papers.arxiv_2609_02997.kaya_finiteIndex_borelReducible_finRel`: Kaya's reduction
  `F ≤_B E^{\mathrm{fin}}`.
- `Papers.arxiv_2609_02997.image_reduces_finRel`: Borel reducibility functoriality
  `E ≤_B Q → E^{\mathrm{fin}} ≤_B Q^{\mathrm{fin}}` via the subset image map `a ↦ f[a]`.
- `Papers.arxiv_2609_02997.wreathOrbitRel_iff_quotient_classes_eq`,
  `Papers.arxiv_2609_02997.wreath_distinctClassTupleSet_freeAction`: freeness, standard Borel
  structure, and exact class-set orbit characterization for the wreath product `Γ^n ⋊ S_n ↷ D_n`.
- `Papers.arxiv_2609_02997.wreathSum_finRel_reduction`: Borel linear-order reduction
  `Q^{\mathrm{fin}} ≤_B ⨁_{n ≥ 1} R_n` into the essentially free countable disjoint sum of the
  wreath-product orbit relations.
- `Papers.arxiv_2609_02997.finiteIndex_extension_essentiallyFree`: main theorem showing that every
  finite-index CBER extension `E ≤ F` of an essentially free CBER `E` is essentially free.
- `Papers.arxiv_2609_02997.equality_free_countableIndex_in_cber`,
  `Papers.arxiv_2609_02997.countableIndex_vs_finiteIndex_nat`,
  `Papers.arxiv_2609_02997.countableIndex_extension_iff_all_essentiallyFree`: Remark 1 showing that
  every CBER extends `⊥` with countable index, separating countable index from finite index on `ℕ`,
  and characterizing countable-index preservation.
- `Papers.arxiv_2609_02997.finiteIndex_extension_eZero_prod_witness`: joint non-smooth
  intended-domain witness on Cantor space `(ℕ → Bool) × Bool` (index `2` verified via `ncard = 2`).

## Source correspondence

Formalizes `v0.2_finite_index_essential_freeness.tex`:
- Preliminaries (L30–34): `Papers.arxiv_2609_02997.cber_isFreeBorel_iff_freeAction`,
  `Papers.arxiv_2609_02997.cber_isEssentiallyFree_tfae`,
  `Papers.arxiv_2609_02997.cber_isEssentiallyFree_iff_borelReducible`.
- Finite-index definition (L34–38): `Setoid.HasFiniteIndex`,
  `Papers.arxiv_2609_02997.finiteIndex_extension_tfae`.
- Theorem 1 (L40–44): `Papers.arxiv_2609_02997.finiteIndex_extension_essentiallyFree`.
- Finite-subset space & Kaya's reduction (L47–63): `Descriptive.NonemptyBorelFinset`,
  `Setoid.finRel`, `Papers.arxiv_2609_02997.kaya_finiteIndex_borelReducible_finRel`,
  `Papers.arxiv_2609_02997.image_reduces_finRel`.
- Wreath-product action & linear-order reduction (L65–95):
  `Papers.arxiv_2609_02997.wreathOrbitRel_iff_quotient_classes_eq`,
  `Papers.arxiv_2609_02997.wreath_distinctClassTupleSet_freeAction`,
  `Papers.arxiv_2609_02997.wreathSum_finRel_reduction`.
- Remark 1 (L97–100): `Papers.arxiv_2609_02997.equality_free_countableIndex_in_cber`,
  `Papers.arxiv_2609_02997.countableIndex_vs_finiteIndex_nat`,
  `Papers.arxiv_2609_02997.countableIndex_extension_iff_all_essentiallyFree`.
- Remark 2 (L102–104): wreath-product freeness documented in
  `Papers.arxiv_2609_02997.wreath_distinctClassTupleSet_freeAction`; treeability commentary noted in
  `README.md`.
-/

@[expose] public section

open Descriptive MeasureTheory Set Setoid

namespace Papers.arxiv_2609_02997

section Preliminaries

/-- A countable Borel equivalence relation on a standard Borel space `X` is free (`IsFreeBorel`)
iff it is the orbit equivalence relation of a Borel action of a countable group `Γ` with trivial
point stabilizers (`∀ γ x, γ • x = x → γ = 1`). -/
theorem cber_isFreeBorel_iff_freeAction {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} :
    (E.IsFreeBorel ∧ E.IsCountableBorel) ↔
      ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (_ : MulAction Γ X)
        (_ : MeasurableConstSMul Γ X),
        (∀ (γ : Γ) (x : X), γ • x = x → γ = 1) ∧ E = MulAction.orbitRel Γ X := by
  constructor
  · rintro ⟨hfree, _⟩
    rcases isFreeBorel_iff E |>.mp hfree with ⟨Γ, hGrp, hCnt, hAct, hMC, hCanc, rfl⟩
    refine ⟨Γ, hGrp, hCnt, hAct, hMC, fun γ x hx ↦ ?_, rfl⟩
    exact IsCancelSMul.right_cancel' γ 1 x (hx.trans (one_smul Γ x).symm)
  · rintro ⟨Γ, hGrp, hCnt, hAct, hMC, hstab, rfl⟩
    have hCanc : IsCancelSMul Γ X := by
      refine ⟨fun {γ₁ γ₂ x} h ↦ ?_⟩
      have hfx : (γ₁⁻¹ * γ₂) • x = x := by rw [mul_smul, ← h, inv_smul_smul]
      have h1 : γ₁⁻¹ * γ₂ = 1 := hstab (γ₁⁻¹ * γ₂) x hfx
      exact eq_of_inv_mul_eq_one h1
    have hfree : (MulAction.orbitRel Γ X).IsFreeBorel := isFreeBorel_of_action rfl
    exact ⟨hfree, hfree.isCountableBorel⟩

/-- For a countable Borel equivalence relation `E` on a standard Borel space `X`, essential
freeness (`E.IsEssentiallyFree`), Borel bireducibility to a free CBER on a standard Borel space,
and Borel reducibility to a free CBER on a standard Borel space are pairwise equivalent. -/
theorem cber_isEssentiallyFree_tfae {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel) :
    List.TFAE
      [ E.IsEssentiallyFree,
        ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Setoid Y),
          Q.IsFreeBorel ∧ Q.IsCountableBorel ∧ E.BorelBireducible Q,
        ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Setoid Y),
          Q.IsFreeBorel ∧ Q.IsCountableBorel ∧ E.BorelReducible Q ] := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨Y, mY, sY, Q, hQ_free, hEQ⟩ := (isEssentiallyFree_iff E).mp h
    exact ⟨Y, mY, sY, Q, hQ_free, hQ_free.isCountableBorel, hEQ⟩
  tfae_have 2 → 3 := by
    rintro ⟨Y, mY, sY, Q, hQ_free, hQ_cber, hEQ⟩
    exact ⟨Y, mY, sY, Q, hQ_free, hQ_cber, (borelBireducible_iff.mp hEQ).1⟩
  tfae_have 3 → 1 := by
    rintro ⟨Y, _, _, Q, hQ_free, _, hred⟩
    exact (isEssentiallyFree_iff_exists_free_borelReducible hE).mpr
      ⟨Y, inferInstance, inferInstance, Q, hQ_free, hred⟩
  tfae_finish

/-- A countable Borel equivalence relation `E` on a standard Borel space `X` is essentially free
iff it is Borel reducible to some free countable Borel equivalence relation on a standard Borel
space. -/
theorem cber_isEssentiallyFree_iff_borelReducible {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsEssentiallyFree ↔
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Setoid Y),
        Q.IsFreeBorel ∧ Q.IsCountableBorel ∧ E.BorelReducible Q :=
  (cber_isEssentiallyFree_tfae hE).out 1 3

/-- For equivalence relations `E ≤ F`, `E.HasFiniteIndex F`, having only finitely many `E`-classes
inside each `F`-class, and having a finite quotient `[x]_F / E` for every `x` are equivalent. -/
theorem finiteIndex_extension_tfae {X : Type*} {E F : Setoid X} (hsub : E ≤ F) :
    List.TFAE
      [ E.HasFiniteIndex F,
        ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Finite,
        ∀ x : X, Finite (Quotient (E.comap (Subtype.val : {y : X | F x y} → X))) ] := by
  tfae_have 1 → 2 := fun h x ↦ h.finite_classes x
  tfae_have 2 → 3 := fun h ↦
    ((hasFiniteIndex_iff_finite_quotient E F).mp ((hasFiniteIndex_iff E F).mpr ⟨hsub, h⟩)).2
  tfae_have 3 → 1 := fun h ↦ (hasFiniteIndex_iff_finite_quotient E F).mpr ⟨hsub, h⟩
  tfae_finish

end Preliminaries

section ProofIngredients

/-- Kaya's finite-subset reduction: if `E ≤ F` are countable Borel equivalence relations on a
standard Borel space `X` and `E` has finite index in `F`, then `F` is Borel reducible to
`E.finRel` on `NonemptyBorelFinset X`. -/
theorem kaya_finiteIndex_borelReducible_finRel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E F : Setoid X} (hE : E.IsCountableBorel)
    (hF : F.IsCountableBorel) (hsub : E ≤ F)
    (hfin : ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Finite) :
    F.BorelReducible E.finRel :=
  HasFiniteIndex.borelReducible_finRel hE.measurableSet_graph hF
    ((hasFiniteIndex_iff E F).mpr ⟨hsub, hfin⟩)

/-- If `f : X → Y` is a Borel reduction of `E` to `Q` between standard Borel spaces, then the
direct-image map `a ↦ a.image f` on nonempty finite subsets is measurable and reduces `E.finRel`
to `Q.finRel`. -/
theorem image_reduces_finRel {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {E : Setoid X} {Q : Setoid Y} {f : X → Y}
    (hf_meas : Measurable f) (hf_red : ∀ x₁ x₂ : X, E x₁ x₂ ↔ Q (f x₁) (f x₂)) :
    Measurable (NonemptyBorelFinset.image f) ∧
      ∀ a b : NonemptyBorelFinset X, E.finRel a b ↔ Q.finRel (a.image f) (b.image f) :=
  ⟨NonemptyBorelFinset.measurable_image hf_meas, finRel_image_iff hf_red⟩

/-- Two `n`-tuples `y, z` of pairwise `Q`-inequivalent points in `Y` lie in the same orbit of the
wreath product `TauCeti.WreathProduct Γ (Fin n)` iff their coordinates represent the same set of
`Q`-equivalence classes in `Quotient Q`. -/
theorem wreathOrbitRel_iff_quotient_classes_eq {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    {n : ℕ} (y z : distinctClassTupleSet (MulAction.orbitRel Γ Y) n) :
    MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin n))
        (distinctClassTupleSet (MulAction.orbitRel Γ Y) n) y z ↔
      {q : Quotient (MulAction.orbitRel Γ Y) | ∃ i : Fin n, ⟦y.1 i⟧ = q} =
        {q : Quotient (MulAction.orbitRel Γ Y) | ∃ j : Fin n, ⟦z.1 j⟧ = q} := by
  let Q : Setoid Y := MulAction.orbitRel Γ Y
  rw [orbitRel_distinctClassTupleSet_iff y z]
  constructor
  · intro h
    ext q
    induction q using Quotient.ind with
    | _ a =>
      simp only [Set.mem_ofPred_eq, Quotient.eq_iff_equiv]
      simpa only [Q.comm] using h a
  · intro heq a
    have ha := Set.ext_iff.mp heq (⟦a⟧ : Quotient (MulAction.orbitRel Γ Y))
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := ha.mp ⟨i, Quotient.sound hi⟩
      exact ⟨j, Quotient.exact hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := ha.mpr ⟨j, Quotient.sound hj⟩
      exact ⟨i, Quotient.exact hi⟩

/-- For a free Borel action of a countable group `Γ` on a standard Borel space `Y` with orbit
relation `Q`, and any `n : ℕ` (in particular `n ≥ 1`): the space `distinctClassTupleSet Q n` is
standard Borel, the wreath product `Γ^n ⋊ S_n` acts Borel-measurably and freely (trivial point
stabilizers) on it, its orbit relation `R_n` is free Borel (`IsFreeBorel`) and countable Borel, and
`R_n` equates tuples representing the same `Q`-classes. -/
theorem wreath_distinctClassTupleSet_freeAction {Γ Y : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction Γ Y] [MeasurableConstSMul Γ Y]
    [IsCancelSMul Γ Y] (n : ℕ) :
    let Q : Setoid Y := MulAction.orbitRel Γ Y
    let D := distinctClassTupleSet Q n
    let R := MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin n)) D
    StandardBorelSpace D ∧
      (∀ (w : TauCeti.WreathProduct Γ (Fin n)) (y : D), w • y = y → w = 1) ∧
      R.IsFreeBorel ∧
      R.IsCountableBorel ∧
      ∀ y z : D,
        R y z ↔ {q : Quotient Q | ∃ i : Fin n, ⟦y.1 i⟧ = q} =
          {q : Quotient Q | ∃ j : Fin n, ⟦z.1 j⟧ = q} := by
  let Q : Setoid Y := MulAction.orbitRel Γ Y
  let D := distinctClassTupleSet Q n
  let R := MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin n)) D
  have hQ_cber : Q.IsCountableBorel := instIsCountableBorelOrbitRel
  have instStdD : StandardBorelSpace D :=
    standardBorelSpace_distinctClassTupleSet hQ_cber.measurableSet_graph n
  have hR_free : R.IsFreeBorel := isFreeBorel_orbitRel_distinctClassTupleSet n
  refine ⟨instStdD, fun w y hw ↦ ?_, hR_free, hR_free.isCountableBorel,
    fun y z ↦ wreathOrbitRel_iff_quotient_classes_eq y z⟩
  exact IsCancelSMul.right_cancel' w 1 y (hw.trans (one_smul _ y).symm)

/-- Borel linear-order reduction of `Q^{\mathrm{fin}}` into the countable disjoint sum
`⨁_{k : ℕ} R_{k + 1}` (indexing `n ≥ 1`) together with essential freeness of the target sum. -/
theorem wreathSum_finRel_reduction {Γ Y : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] [MulAction Γ Y] [MeasurableConstSMul Γ Y] [IsCancelSMul Γ Y] :
    let Q : Setoid Y := MulAction.orbitRel Γ Y
    let S := disjointSum (fun k : ℕ ↦ distinctClassTupleSet Q (k + 1))
      (fun k ↦ MulAction.orbitRel (TauCeti.WreathProduct Γ (Fin (k + 1)))
        (distinctClassTupleSet Q (k + 1)))
    Q.finRel.BorelReducible S ∧ S.IsEssentiallyFree := by
  let Q : Setoid Y := MulAction.orbitRel Γ Y
  have hQ_cber : Q.IsCountableBorel := instIsCountableBorelOrbitRel
  have instStdD : ∀ k : ℕ, StandardBorelSpace (distinctClassTupleSet Q (k + 1)) := fun k ↦
    standardBorelSpace_distinctClassTupleSet hQ_cber.measurableSet_graph (k + 1)
  refine ⟨finRel_borelReducible_disjointSum_wreath, ?_⟩
  exact isEssentiallyFree_disjointSum _ fun k ↦
    (isFreeBorel_orbitRel_distinctClassTupleSet (Γ := Γ) (Y := Y) (k + 1)).isEssentiallyFree

end ProofIngredients

section MainTheorem

/-- Let `E ≤ F` be countable Borel equivalence relations on a standard Borel space `X`. If `E`
is essentially free and has finite index in `F` (each `F`-class contains only finitely many
`E`-classes; no uniform bound is assumed), then `F` is essentially free. -/
theorem finiteIndex_extension_essentiallyFree {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E F : Setoid X} (hE : E.IsCountableBorel)
    (hF : F.IsCountableBorel) (hsub : E ≤ F) (hE_free : E.IsEssentiallyFree)
    (hfin : ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Finite) :
    F.IsEssentiallyFree := by
  have hF_to_Efin : F.BorelReducible E.finRel :=
    kaya_finiteIndex_borelReducible_finRel hE hF hsub hfin
  obtain ⟨Y, instMY, instStdY, Q, hQ_free, hEQ⟩ := (isEssentiallyFree_iff E).mp hE_free
  obtain ⟨Γ, instGrp, instCnt, instAct, instMC, instCanc, rfl⟩ := (isFreeBorel_iff Q).mp hQ_free
  let Q₀ : Setoid Y := MulAction.orbitRel Γ Y
  obtain ⟨f, hf_meas, hf_red⟩ := borelReducible_iff.mp (borelBireducible_iff.mp hEQ).1
  obtain ⟨him_meas, him_red⟩ := image_reduces_finRel hf_meas hf_red
  have hEfin_to_Q₀fin : E.finRel.BorelReducible Q₀.finRel :=
    borelReducible_iff.mpr ⟨NonemptyBorelFinset.image f, him_meas, him_red⟩
  obtain ⟨hQ₀fin_to_sum, hsum_free⟩ := wreathSum_finRel_reduction (Γ := Γ) (Y := Y)
  exact (hF_to_Efin.trans (hEfin_to_Q₀fin.trans hQ₀fin_to_sum)).isEssentiallyFree hF hsum_free

end MainTheorem

section RemarksAndWitness

/-- For any measurable space `X` and any countable Borel equivalence relation `F` on `X`, the
equality relation `⊥ : Setoid X` is a free Borel equivalence relation and has countable index in
`F`. -/
theorem equality_free_countableIndex_in_cber (X : Type*) [MeasurableSpace X] {F : Setoid X}
    (hF : F.IsCountableBorel) :
    (⊥ : Setoid X).IsFreeBorel ∧ (⊥ : Setoid X).HasCountableIndex F :=
  ⟨isFreeBorel_bot X, hasCountableIndex_bot_of_isCountableBorel hF⟩

/-- Sharpness separation between countable index and finite index: `(⊥ : Setoid ℕ)` is free and
essentially free and extends to `(⊤ : Setoid ℕ)` with countable index, yet does not have finite
index in `(⊤ : Setoid ℕ)`. -/
theorem countableIndex_vs_finiteIndex_nat :
    (⊥ : Setoid ℕ).IsFreeBorel ∧
      (⊥ : Setoid ℕ).IsEssentiallyFree ∧
      (⊥ : Setoid ℕ).HasCountableIndex (⊤ : Setoid ℕ) ∧
      ¬ (⊥ : Setoid ℕ).HasFiniteIndex (⊤ : Setoid ℕ) :=
  ⟨isFreeBorel_bot ℕ, isEssentiallyFree_bot ℕ, hasCountableIndex_bot_top_nat,
    not_hasFiniteIndex_bot_top_nat⟩

/-- On a standard Borel space `X`, replacing finite index by countable index preserves essential
freeness for all CBER extensions iff every CBER on `X` is essentially free. -/
theorem countableIndex_extension_iff_all_essentiallyFree (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] :
    (∀ E F : Setoid X, E.IsCountableBorel → F.IsCountableBorel →
        E.IsEssentiallyFree → E.HasCountableIndex F → F.IsEssentiallyFree) ↔
      (∀ F : Setoid X, F.IsCountableBorel → F.IsEssentiallyFree) :=
  forall_hasCountableIndex_isEssentiallyFree_iff X

/-- Joint intended-domain non-smooth witness on Cantor space `(ℕ → Bool) × Bool`: setting
`E := (eZero × Δ_Bool)` and `F := (comap Prod.fst eZero)`, all hypotheses of
`Papers.arxiv_2609_02997.finiteIndex_extension_essentiallyFree` hold simultaneously (`E < F`
strictly with exactly `2` `E`-classes inside each `F`-class, both `E` and `F` countable Borel and
non-smooth), and `F` is essentially free. -/
theorem finiteIndex_extension_eZero_prod_witness :
    let E : Setoid ((ℕ → Bool) × Bool) :=
      Setoid.comap Prod.fst TauCeti.eZero ⊓ Setoid.comap Prod.snd (⊥ : Setoid Bool)
    let F : Setoid ((ℕ → Bool) × Bool) := Setoid.comap Prod.fst TauCeti.eZero
    E.IsCountableBorel ∧ F.IsCountableBorel ∧ E ≤ F ∧ E ≠ F ∧
      E.IsEssentiallyFree ∧
      (∀ x : (ℕ → Bool) × Bool,
        {q : Quotient E | ∃ y : (ℕ → Bool) × Bool, F x y ∧ ⟦y⟧ = q}.Finite) ∧
      (∀ x : (ℕ → Bool) × Bool,
        {q : Quotient E | ∃ y : (ℕ → Bool) × Bool, F x y ∧ ⟦y⟧ = q}.ncard = 2) ∧
      F.IsEssentiallyFree ∧ ¬ E.IsSmooth ∧ ¬ F.IsSmooth := by
  intro E F
  have hE_cber : E.IsCountableBorel := isCountableBorel_eZero_prod_bot
  have hF_cber : F.IsCountableBorel := isCountableBorel_eZero_prod_fst
  have hsub : E ≤ F := hasFiniteIndex_eZero_pair.le
  have hne : E ≠ F := by
    intro heq
    have hF_rel : F (fun _ ↦ false, false) (fun _ ↦ false, true) := TauCeti.eZero.refl _
    have hE_rel : E (fun _ ↦ false, false) (fun _ ↦ false, true) := heq ▸ hF_rel
    exact Bool.noConfusion hE_rel.2
  have hE_free : E.IsEssentiallyFree := isEssentiallyFree_eZero_prod_bot
  have hfin : ∀ x : (ℕ → Bool) × Bool,
      {q : Quotient E | ∃ y : (ℕ → Bool) × Bool, F x y ∧ ⟦y⟧ = q}.Finite :=
    hasFiniteIndex_eZero_pair.finite_classes
  have hF_free : F.IsEssentiallyFree :=
    finiteIndex_extension_essentiallyFree hE_cber hF_cber hsub hE_free hfin
  exact ⟨hE_cber, hF_cber, hsub, hne, hE_free, hfin, eZero_pair_classes_ncard_eq_two,
    hF_free, not_isSmooth_eZero_prod_bot, not_isSmooth_eZero_prod_fst⟩

end RemarksAndWitness

end Papers.arxiv_2609_02997
