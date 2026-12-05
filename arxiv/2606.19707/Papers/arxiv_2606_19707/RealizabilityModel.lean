module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
   "Axiomatic Justification in Constructive Morse Set Theory", arXiv:2606.19707 (v1),
   https://arxiv.org/abs/2606.19707. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_19707.Defs

/-!
# Set-Theoretic BHK Realizability Models and Consistency

Explicit set-theoretic BHK realizability models for Constructive Morse Set Theory (CMST)
justification theory built directly on Mathlib's `ZFSet.{u}` and `ZFClass.{u}` over
`Papers.arxiv_2606_19707.Defs`, establishing joint consistency of all ten justification axioms,
independence of the tenth axiom (unique self-checking of justification-set membership), concrete
non-degenerate evaluations, and counterexamples to three source statement discrepancies (under
standard Lean axioms).

## Main declarations

* **Canonical realizability model**: `ZFClass.canonicalJustSet`, `ZFClass.canonicalJst`,
  `ZFClass.justSet_canonicalJst`, `ZFClass.instIsPreJustificationCanonicalJst`,
  `ZFClass.instIsJustificationCanonicalJst`.
* **Concrete non-degenerate evaluations**: `ZFClass.canonicalJustSet_neg_bot`,
  `ZFClass.canonicalJustSet_conj_neg_bot`, `ZFClass.canonicalJustSet_disj_neg_bot`,
  `ZFClass.canonicalJustSet_disj_neg_bot_nontrivial`, `ZFClass.canonicalJst_ball_two_eq_disj`,
  `ZFClass.canonicalJst_bex_two_eq_disj`.
* **Errata counterexamples on `canonicalJst`**: `ZFClass.erratum1_counterexample_canonicalJst`,
  `ZFClass.erratum2_counterexample_canonicalJst`, `ZFClass.erratum3_counterexample_canonicalJst`.
* **Independence of unique membership self-checking**: `ZFClass.multiWitnessJustSet`,
  `ZFClass.multiWitnessJst`, `ZFClass.justSet_multiWitnessJst`,
  `ZFClass.instIsPreJustificationMultiWitnessJst`, `ZFClass.not_isJustification_multiWitnessJst`.

## Source correspondence

* `arXiv_Axiomatic_justification_theory_180626.tex`:
  `\subsection{4.3 \ \ Axioms for justification theory}` (consistency and inhabitation of axioms
  `(4.3.1)`–`(4.3.10)` via `ZFClass.canonicalJst`), §4.4 lines `2179–2182` (independence of axiom
  `(4.3.10)` via `ZFClass.multiWitnessJst`), and §4.4 statements `(4.4.33)`, `(4.4.35)`, and
  `(4.4.40)`.

## Formalization notes

* Statement discrepancy in `(4.4.33)`: the conclusion defines `F` via `crd'' T` rather than
  `crd''' T`, refuted by `ZFClass.erratum1_counterexample_canonicalJst` on `ZFClass.canonicalJst`.
* Statement discrepancy in `(4.4.35)`: the conclusion passes `crd' crd'' T` instead of `crd'' T`
  to `.F` and omits application to `crd''' T`, refuted by
  `ZFClass.erratum2_counterexample_canonicalJst` on `ZFClass.canonicalJst`.
* Statement discrepancy in `(4.4.40)`: the conclusion defines `f` via `crd''' .F (x, .ϕ x)`
  instead of `crd' .F (x, .ϕ x)`, refuted by `ZFClass.erratum3_counterexample_canonicalJst` on
  `ZFClass.canonicalJst`.
-/

@[expose] public section

open scoped ZFClass

namespace Papers.arxiv_2606_19707

universe u

namespace ZFClass

open _root_.ZFClass

/-! ### Shared proof infrastructure for set-theoretic BHK models -/

private lemma cmem_coe_zfSet_iff {P : ZFClass.{u}} {S : ZFSet.{u}} :
    P ᶜ∈ (S : ZFClass.{u}) ↔ ∃ s ∈ S, P = (s : ZFClass.{u}) :=
  ⟨fun ⟨s, hs, hsS⟩ ↦ ⟨s, hsS, hs.symm⟩, fun ⟨s, hsS, hP⟩ ↦ ⟨s, hP.symm, hsS⟩⟩

private lemma justSet_of_coe_fn (fn : CMSTFormula.{u} → ZFSet.{u}) (p : CMSTFormula.{u}) :
    justSet (fun P q ↦ P ᶜ∈ (fn q : ZFClass.{u})) p = (fn p : ZFClass.{u}) := by
  refine eq_iff_forall_cmem.mpr fun P ↦ ?_
  rw [justSet_def, cmem_classify_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cmem_univ_of_cmem h, h⟩⟩

private lemma ite_pos_eq {p : Prop} {dec : Decidable p} {α : Type*} {a b : α} (hp : p) :
    @ite α p dec a b = a := by
  split_ifs
  rfl

private lemma ite_neg_eq {p : Prop} {dec : Decidable p} {α : Type*} {a b : α} (hp : ¬ p) :
    @ite α p dec a b = b := by
  split_ifs
  rfl

private lemma depDomain_of_coe_fn {fn : CMSTFormula.{u} → ZFSet.{u}} {memW : ZFSet.{u}}
    (hmem : ∀ x A, fn (.mem x A) = @ite _ (x ᶜ∈ A) (Classical.propDecidable _) memW ∅)
    {A : ZFClass.{u}} {a₀ : ZFSet.{u}} (ha : (a₀ : ZFClass.{u}) = A) :
    depDomain (fun P q ↦ P ᶜ∈ (fn q : ZFClass.{u})) A = (ZFSet.prod a₀ memW : ZFClass.{u}) := by
  classical
  refine eq_iff_forall_cmem.mpr fun t ↦ ?_
  rw [depDomain_def, cmem_classify2_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpair, h1, h2⟩
    rw [hmem, ite_pos_eq h1] at h2
    have h1' : crd1 t ᶜ∈ (a₀ : ZFClass.{u}) := ha.symm ▸ h1
    obtain ⟨a, ha₀, haEq⟩ := cmem_coe_zfSet_iff.mp h1'
    obtain ⟨b, hbW, hbEq⟩ := cmem_coe_zfSet_iff.mp h2
    refine cmem_coe_zfSet_iff.mpr ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha₀, hbW⟩, ?_⟩
    rw [hpair.eq_morsePair, haEq, hbEq, coe_pair]
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨a, ha₀, b, hbW, rfl⟩ := ZFSet.mem_prod.mp hz
    have haA : (a : ZFClass.{u}) ᶜ∈ A := ha ▸ coe_cmem.mpr ha₀
    refine ⟨isOrderedPair_coe_pair a b, ?_, ?_⟩
    · rwa [crd1_coe_pair]
    · rw [crd1_coe_pair, crd2_coe_pair, hmem, ite_pos_eq haA]
      exact coe_cmem.mpr hbW

private lemma conj_iff_of_clauses {fn : CMSTFormula.{u} → ZFSet.{u}}
    (hconj : ∀ p q, fn (p.conj q) = ZFSet.prod (fn p) (fn q))
    (P : ZFClass.{u}) (p q : CMSTFormula.{u}) :
    P ᶜ∈ (fn (p.conj q) : ZFClass.{u}) ↔
      IsOrderedPair P ∧ crd1 P ᶜ∈ (fn p : ZFClass.{u}) ∧ crd2 P ᶜ∈ (fn q : ZFClass.{u}) := by
  rw [hconj]
  refine ⟨?_, ?_⟩
  · intro hP
    obtain ⟨z, hz, rfl⟩ := cmem_coe_zfSet_iff.mp hP
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
    refine ⟨isOrderedPair_coe_pair a b, ?_, ?_⟩
    · rw [crd1_coe_pair]
      exact coe_cmem.mpr ha
    · rw [crd2_coe_pair]
      exact coe_cmem.mpr hb
  · rintro ⟨hpair, h1, h2⟩
    obtain ⟨a, ha, haEq⟩ := cmem_coe_zfSet_iff.mp h1
    obtain ⟨b, hb, hbEq⟩ := cmem_coe_zfSet_iff.mp h2
    refine cmem_coe_zfSet_iff.mpr ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩, ?_⟩
    rw [hpair.eq_morsePair, haEq, hbEq, coe_pair]

private lemma disj_iff_of_clauses {fn : CMSTFormula.{u} → ZFSet.{u}}
    (hdisj : ∀ p q, fn (p.disj q) =
      (@ZFSet.image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) (fn p)) ∪
        (@ZFSet.image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _) (fn q)))
    (P : ZFClass.{u}) (p q : CMSTFormula.{u}) :
    P ᶜ∈ (fn (p.disj q) : ZFClass.{u}) ↔
      IsOrderedPair P ∧
        ((crd1 P = ∅ ∧ crd2 P ᶜ∈ (fn p : ZFClass.{u})) ∨
          (crd1 P = one ∧ crd2 P ᶜ∈ (fn q : ZFClass.{u}))) := by
  rw [hdisj]
  refine ⟨?_, ?_⟩
  · intro hP
    obtain ⟨z, hz, rfl⟩ := cmem_coe_zfSet_iff.mp hP
    rcases ZFSet.mem_union.mp hz with hz | hz
    · obtain ⟨w, hw, rfl⟩ :=
        (@ZFSet.mem_image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) _ _).mp hz
      refine ⟨isOrderedPair_coe_pair ∅ w, Or.inl ⟨?_, ?_⟩⟩
      · rw [crd1_coe_pair, coe_empty]
      · rw [crd2_coe_pair]
        exact coe_cmem.mpr hw
    · obtain ⟨w, hw, rfl⟩ :=
        (@ZFSet.mem_image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _) _ _).mp hz
      refine ⟨isOrderedPair_coe_pair ZFSet.one w, Or.inr ⟨?_, ?_⟩⟩
      · rw [crd1_coe_pair, ← one_def]
      · rw [crd2_coe_pair]
        exact coe_cmem.mpr hw
  · rintro ⟨hpair, ⟨h0, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨w, hw, hwEq⟩ := cmem_coe_zfSet_iff.mp h2
      refine cmem_coe_zfSet_iff.mpr ⟨ZFSet.pair ∅ w, ?_, ?_⟩
      · exact ZFSet.mem_union.mpr (Or.inl
          ((@ZFSet.mem_image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) _ _).mpr ⟨w, hw, rfl⟩))
      · rw [hpair.eq_morsePair, h0, hwEq, ← coe_empty, coe_pair]
    · obtain ⟨w, hw, hwEq⟩ := cmem_coe_zfSet_iff.mp h2
      refine cmem_coe_zfSet_iff.mpr ⟨ZFSet.pair ZFSet.one w, ?_, ?_⟩
      · exact ZFSet.mem_union.mpr (Or.inr
          ((@ZFSet.mem_image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _) _ _).mpr
            ⟨w, hw, rfl⟩))
      · rw [hpair.eq_morsePair, h1, hwEq, one_def, coe_pair]

private lemma imp_iff_of_clauses {fn : CMSTFormula.{u} → ZFSet.{u}}
    (himp : ∀ p q, fn (p.imp q) = ZFSet.funs (fn p) (fn q))
    (F : ZFClass.{u}) (p q : CMSTFormula.{u}) :
    F ᶜ∈ (fn (p.imp q) : ZFClass.{u}) ↔
      IsOnTo (justSet (fun P r ↦ P ᶜ∈ (fn r : ZFClass.{u})) p)
        (justSet (fun P r ↦ P ᶜ∈ (fn r : ZFClass.{u})) q) F := by
  rw [himp, coe_funs,
    cmem_mapsClass_iff_isOnTo_of_cmem_univ (cmem_univ.mpr ⟨_, rfl⟩),
    justSet_of_coe_fn, justSet_of_coe_fn]

private lemma ball_iff_of_clauses {fn : CMSTFormula.{u} → ZFSet.{u}} {memW : ZFSet.{u}}
    (hmem : ∀ x A, fn (.mem x A) = @ite _ (x ᶜ∈ A) (Classical.propDecidable _) memW ∅)
    (hball : ∀ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}, (a₀ : ZFClass.{u}) = A →
      ∀ u : ZFClass.{u} → CMSTFormula.{u},
        fn (.ball A u) =
          (ZFSet.funs (ZFSet.prod a₀ memW)
            (ZFSet.iUnion fun t : ZFSet.prod a₀ memW ↦
              fn (u (crd1 (t.1 : ZFClass.{u}))))).sep
            fun f ↦ ∀ t ∈ ZFSet.prod a₀ memW,
              morseApp (f : ZFClass.{u}) (t : ZFClass.{u}) ᶜ∈
                (fn (u (crd1 (t : ZFClass.{u}))) : ZFClass.{u}))
    {A : ZFClass.{u}} (hA : A ᶜ∈ (.univ : ZFClass.{u})) (F : ZFClass.{u})
    (u : ZFClass.{u} → CMSTFormula.{u}) :
    F ᶜ∈ (fn (.ball A u) : ZFClass.{u}) ↔
      IsOn (depDomain (fun P q ↦ P ᶜ∈ (fn q : ZFClass.{u})) A) F ∧
        ∀ t : ZFClass.{u}, t ᶜ∈ depDomain (fun P q ↦ P ᶜ∈ (fn q : ZFClass.{u})) A →
          morseApp F t ᶜ∈ (fn (u (crd1 t)) : ZFClass.{u}) := by
  obtain ⟨a₀, ha⟩ := cmem_univ.mp hA
  let D : ZFSet.{u} := ZFSet.prod a₀ memW
  let Y : ZFSet.{u} := ZFSet.iUnion fun t : D ↦ fn (u (crd1 (t.1 : ZFClass.{u})))
  have hdd : depDomain (fun P q ↦ P ᶜ∈ (fn q : ZFClass.{u})) A = (D : ZFClass.{u}) :=
    depDomain_of_coe_fn hmem ha
  rw [hball ha u, hdd]
  refine ⟨?_, ?_⟩
  · intro hF
    obtain ⟨f, hf, rfl⟩ := cmem_coe_zfSet_iff.mp hF
    obtain ⟨hfFuns, hfApp⟩ := ZFSet.mem_sep.mp hf
    have honTo : IsOnTo (D : ZFClass.{u}) (Y : ZFClass.{u}) (f : ZFClass.{u}) :=
      (cmem_mapsClass_iff_isOnTo_of_cmem_univ (cmem_univ.mpr ⟨D, rfl⟩)).mp
        (coe_cmem_mapsClass_iff_isFunc.mpr (ZFSet.mem_funs.mp hfFuns))
    rw [isOnTo_def] at honTo
    refine ⟨(isOn_def _ _).mpr ⟨honTo.1, honTo.2.1⟩, fun t ht ↦ ?_⟩
    obtain ⟨t₀, ht₀, rfl⟩ := cmem_coe_zfSet_iff.mp ht
    exact hfApp t₀ ht₀
  · rintro ⟨hon, happ⟩
    rw [isOn_def] at hon
    have hFu : F ᶜ∈ (.univ : ZFClass.{u}) :=
      hon.1.cmem_univ_of_dmn (hon.2.symm ▸ cmem_univ.mpr ⟨D, rfl⟩)
    obtain ⟨f, hfEq⟩ := cmem_univ.mp hFu
    subst hfEq
    refine cmem_coe_zfSet_iff.mpr ⟨f, ZFSet.mem_sep.mpr ⟨ZFSet.mem_funs.mpr ?_, ?_⟩, rfl⟩
    · refine coe_cmem_mapsClass_iff_isFunc.mp
        ((cmem_mapsClass_iff_isOnTo_of_cmem_univ (cmem_univ.mpr ⟨D, rfl⟩)).mpr ?_)
      rw [isOnTo_def]
      refine ⟨hon.1, hon.2, subset_iff_forall_cmem.mpr fun y hy ↦ ?_⟩
      obtain ⟨t, ht⟩ := cmem_rng_iff.mp hy
      have htD : t ᶜ∈ (D : ZFClass.{u}) := hon.2 ▸ cmem_dmn_iff.mpr ⟨y, ht⟩
      have hye : y = morseApp (f : ZFClass.{u}) t := (hon.1.eq_morseApp_of_morsePair_cmem ht).symm
      rw [hye]
      have happ' := happ t htD
      obtain ⟨t₀, ht₀, rfl⟩ := cmem_coe_zfSet_iff.mp htD
      obtain ⟨w, hw, hwEq⟩ := cmem_coe_zfSet_iff.mp happ'
      refine cmem_coe_zfSet_iff.mpr ⟨w, ZFSet.mem_iUnion.mpr ⟨⟨t₀, ht₀⟩, hw⟩, hwEq⟩
    · intro t₀ ht₀
      exact happ (t₀ : ZFClass.{u}) (coe_cmem.mpr ht₀)

private lemma bex_iff_of_clauses {fn : CMSTFormula.{u} → ZFSet.{u}} {memW : ZFSet.{u}}
    (hmem : ∀ x A, fn (.mem x A) = @ite _ (x ᶜ∈ A) (Classical.propDecidable _) memW ∅)
    (hbex : ∀ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}, (a₀ : ZFClass.{u}) = A →
      ∀ u : ZFClass.{u} → CMSTFormula.{u},
        fn (.bex A u) =
          ZFSet.iUnion fun x : a₀ ↦
            ZFSet.iUnion fun p : memW ↦
              @ZFSet.image (fun q ↦ ZFSet.triple x.1 p.1 q) (Classical.allZFSetDefinable _)
                (fn (u (x.1 : ZFClass.{u}))))
    {A : ZFClass.{u}} (hA : A ᶜ∈ (.univ : ZFClass.{u})) (T : ZFClass.{u})
    (u : ZFClass.{u} → CMSTFormula.{u}) :
    T ᶜ∈ (fn (.bex A u) : ZFClass.{u}) ↔
      IsOrderedTriple T ∧
        crd2 T ᶜ∈ (fn (.mem (crd1 T) A) : ZFClass.{u}) ∧
        crd3 T ᶜ∈ (fn (u (crd1 T)) : ZFClass.{u}) := by
  classical
  obtain ⟨a₀, ha⟩ := cmem_univ.mp hA
  rw [hbex ha u]
  refine ⟨?_, ?_⟩
  · intro hT
    obtain ⟨z, hz, rfl⟩ := cmem_coe_zfSet_iff.mp hT
    obtain ⟨x, hz⟩ := ZFSet.mem_iUnion.mp hz
    obtain ⟨p, hz⟩ := ZFSet.mem_iUnion.mp hz
    obtain ⟨q, hq, rfl⟩ :=
      (@ZFSet.mem_image (fun q ↦ ZFSet.triple x.1 p.1 q) (Classical.allZFSetDefinable _) _ _).mp hz
    refine ⟨isOrderedTriple_coe_triple x.1 p.1 q, ?_, ?_⟩
    · rw [crd1_coe_triple, crd2_coe_triple, hmem,
        ite_pos_eq (ha ▸ coe_cmem.mpr x.2)]
      exact coe_cmem.mpr p.2
    · rw [crd1_coe_triple, crd3_coe_triple]
      exact coe_cmem.mpr hq
  · rintro ⟨htriple, h2, h3⟩
    have h1A : crd1 T ᶜ∈ A := by
      by_contra hnA
      rw [hmem, ite_neg_eq hnA, coe_empty] at h2
      exact notCMem_empty h2
    rw [hmem, ite_pos_eq h1A] at h2
    have h1' : crd1 T ᶜ∈ (a₀ : ZFClass.{u}) := ha.symm ▸ h1A
    obtain ⟨a, ha₀, haEq⟩ := cmem_coe_zfSet_iff.mp h1'
    obtain ⟨p, hpW, hpEq⟩ := cmem_coe_zfSet_iff.mp h2
    have h3' : crd3 T ᶜ∈ (fn (u (a : ZFClass.{u})) : ZFClass.{u}) := by
      rwa [haEq] at h3
    obtain ⟨q, hq, hqEq⟩ := cmem_coe_zfSet_iff.mp h3'
    refine cmem_coe_zfSet_iff.mpr ⟨ZFSet.triple a p q, ?_, ?_⟩
    · refine ZFSet.mem_iUnion.mpr ⟨⟨a, ha₀⟩, ZFSet.mem_iUnion.mpr ⟨⟨p, hpW⟩, ?_⟩⟩
      exact (@ZFSet.mem_image (fun q ↦ ZFSet.triple a p q) (Classical.allZFSetDefinable _) _ _).mpr
        ⟨q, hq, rfl⟩
    · rw [htriple.eq_morseTriple, haEq, hpEq, hqEq, coe_triple]

private lemma isPreJustification_of_clauses (fn : CMSTFormula.{u} → ZFSet.{u}) (memW : ZFSet.{u})
    (hmemW : memW.Nonempty)
    (hbot : fn .bot = ∅)
    (hmem : ∀ x A, fn (.mem x A) = @ite _ (x ᶜ∈ A) (Classical.propDecidable _) memW ∅)
    (heq : ∀ A B, fn (.eq A B) = @ite _ (A = B) (Classical.propDecidable _) ZFSet.one ∅)
    (hconj : ∀ p q, fn (p.conj q) = ZFSet.prod (fn p) (fn q))
    (hdisj : ∀ p q, fn (p.disj q) =
      (@ZFSet.image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) (fn p)) ∪
        (@ZFSet.image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _) (fn q)))
    (himp : ∀ p q, fn (p.imp q) = ZFSet.funs (fn p) (fn q))
    (hball_univ : ∀ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}, (a₀ : ZFClass.{u}) = A →
      ∀ u : ZFClass.{u} → CMSTFormula.{u},
        fn (.ball A u) =
          (ZFSet.funs (ZFSet.prod a₀ memW)
            (ZFSet.iUnion fun t : ZFSet.prod a₀ memW ↦
              fn (u (crd1 (t.1 : ZFClass.{u}))))).sep
            fun f ↦ ∀ t ∈ ZFSet.prod a₀ memW,
              morseApp (f : ZFClass.{u}) (t : ZFClass.{u}) ᶜ∈
                (fn (u (crd1 (t : ZFClass.{u}))) : ZFClass.{u}))
    (hball_not : ∀ {A : ZFClass.{u}}, A ᶜ∉ (.univ : ZFClass.{u}) →
      ∀ u : ZFClass.{u} → CMSTFormula.{u},
        fn (.ball A u) =
          @ite _ (∀ x : ZFClass.{u}, x ᶜ∈ A → (u x).Holds) (Classical.propDecidable _)
            ZFSet.one ∅)
    (hbex_univ : ∀ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}, (a₀ : ZFClass.{u}) = A →
      ∀ u : ZFClass.{u} → CMSTFormula.{u},
        fn (.bex A u) =
          ZFSet.iUnion fun x : a₀ ↦
            ZFSet.iUnion fun p : memW ↦
              @ZFSet.image (fun q ↦ ZFSet.triple x.1 p.1 q) (Classical.allZFSetDefinable _)
                (fn (u (x.1 : ZFClass.{u}))))
    (hbex_not : ∀ {A : ZFClass.{u}}, A ᶜ∉ (.univ : ZFClass.{u}) →
      ∀ u : ZFClass.{u} → CMSTFormula.{u},
        fn (.bex A u) =
          @ite _ (∃ x : ZFClass.{u}, x ᶜ∈ A ∧ (u x).Holds) (Classical.propDecidable _)
            ZFSet.one ∅) :
    IsPreJustification (fun P p ↦ P ᶜ∈ (fn p : ZFClass.{u})) where
  holds_iff_exists_jst p := by
    classical
    induction p with
    | bot =>
      simp [hbot]
    | mem x A =>
      rw [CMSTFormula.holds_mem, hmem]
      refine ⟨fun hx ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
      · rw [ite_pos_eq hx]
        obtain ⟨w, hw⟩ := hmemW
        exact ⟨(w : ZFClass.{u}), coe_cmem.mpr hw⟩
      · by_contra hnx
        rw [ite_neg_eq hnx, coe_empty] at hP
        exact notCMem_empty hP
    | eq A B =>
      rw [CMSTFormula.holds_eq, heq]
      refine ⟨fun h ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
      · rw [ite_pos_eq h, ← one_def]
        exact ⟨∅, empty_cmem_one⟩
      · by_contra hn
        rw [ite_neg_eq hn, coe_empty] at hP
        exact notCMem_empty hP
    | conj p q ihp ihq =>
      rw [CMSTFormula.holds_conj, ihp, ihq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
        have hPu : P ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ_of_cmem hP
        have hQu : Q ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ_of_cmem hQ
        refine ⟨morsePair P Q, (conj_iff_of_clauses hconj _ p q).mpr ?_⟩
        refine ⟨isOrderedPair_morsePair_iff.mpr ⟨hPu, hQu⟩, ?_, ?_⟩
        · rwa [crd1_morsePair hPu hQu]
        · rwa [crd2_morsePair hPu hQu]
      · rintro ⟨P, hP⟩
        obtain ⟨_, h1, h2⟩ := (conj_iff_of_clauses hconj P p q).mp hP
        exact ⟨⟨crd1 P, h1⟩, ⟨crd2 P, h2⟩⟩
    | disj p q ihp ihq =>
      rw [CMSTFormula.holds_disj, ihp, ihq]
      refine ⟨?_, ?_⟩
      · rintro (⟨P, hP⟩ | ⟨Q, hQ⟩)
        · have hPu : P ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ_of_cmem hP
          refine ⟨morsePair ∅ P, (disj_iff_of_clauses hdisj _ p q).mpr ?_⟩
          refine ⟨isOrderedPair_morsePair_iff.mpr ⟨empty_cmem_univ, hPu⟩, Or.inl ⟨?_, ?_⟩⟩
          · exact crd1_morsePair empty_cmem_univ hPu
          · rwa [crd2_morsePair empty_cmem_univ hPu]
        · have hQu : Q ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ_of_cmem hQ
          refine ⟨morsePair one Q, (disj_iff_of_clauses hdisj _ p q).mpr ?_⟩
          refine ⟨isOrderedPair_morsePair_iff.mpr ⟨one_cmem_univ, hQu⟩, Or.inr ⟨?_, ?_⟩⟩
          · exact crd1_morsePair one_cmem_univ hQu
          · rwa [crd2_morsePair one_cmem_univ hQu]
      · rintro ⟨P, hP⟩
        obtain ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩ := (disj_iff_of_clauses hdisj P p q).mp hP
        · exact Or.inl ⟨crd2 P, h2⟩
        · exact Or.inr ⟨crd2 P, h2⟩
    | imp p q ihp ihq =>
      rw [CMSTFormula.holds_imp]
      refine ⟨fun hpq ↦ ?_, fun ⟨F, hF⟩ hp ↦ ?_⟩
      · by_cases hph : p.Holds
        · obtain ⟨Q, hQ⟩ := ihq.mp (hpq hph)
          let jstFn : ZFClass.{u} → CMSTFormula.{u} → Prop := fun P r ↦ P ᶜ∈ (fn r : ZFClass.{u})
          refine ⟨morseLambda (justSet jstFn p) (fun _ ↦ Q), ?_⟩
          rw [imp_iff_of_clauses himp]
          exact isOnTo_morseLambda fun _ _ ↦ (justSet_of_coe_fn fn q).symm ▸ hQ
        · have hJp : justSet (fun P r ↦ P ᶜ∈ (fn r : ZFClass.{u})) p = ∅ := by
            refine eq_empty_iff_forall_notCMem.mpr fun P hP ↦ ?_
            rw [justSet_of_coe_fn] at hP
            exact hph (ihp.mpr ⟨P, hP⟩)
          refine ⟨∅, ?_⟩
          rw [imp_iff_of_clauses himp, hJp, isOnTo_def, rng_empty]
          exact ⟨isFunction_empty, dmn_empty, fun _ hz ↦ False.elim (Set.notMem_empty _ hz)⟩
      · obtain ⟨P, hP⟩ := ihp.mp hp
        rw [imp_iff_of_clauses himp] at hF
        have hPj : P ᶜ∈ justSet (fun R r ↦ R ᶜ∈ (fn r : ZFClass.{u})) p := by
          rwa [justSet_of_coe_fn]
        have hFQ := hF.morseApp_cmem hPj
        rw [justSet_of_coe_fn] at hFQ
        exact ihq.mpr ⟨_, hFQ⟩
    | ball A u ih =>
      rw [CMSTFormula.holds_ball]
      by_cases hA : A ᶜ∈ (.univ : ZFClass.{u})
      · refine ⟨fun hu ↦ ?_, fun ⟨F, hF⟩ x hx ↦ ?_⟩
        · let τ : ZFClass.{u} → ZFClass.{u} :=
            fun t ↦ Classical.epsilon fun P ↦ P ᶜ∈ (fn (u (crd1 t)) : ZFClass.{u})
          let dd := depDomain (fun P q ↦ P ᶜ∈ (fn q : ZFClass.{u})) A
          have hτ : ∀ t : ZFClass.{u}, t ᶜ∈ dd → τ t ᶜ∈ (fn (u (crd1 t)) : ZFClass.{u}) := by
            intro t ht
            dsimp only [dd] at ht
            rw [depDomain_def, cmem_classify2_iff] at ht
            exact Classical.epsilon_spec ((ih (crd1 t)).mp (hu (crd1 t) ht.2.1))
          refine ⟨morseLambda dd τ, (ball_iff_of_clauses hmem hball_univ hA _ u).mpr ?_⟩
          refine ⟨isOn_morseLambda_of_forall_cmem_univ fun t ht ↦ cmem_univ_of_cmem (hτ t ht), ?_⟩
          intro t ht
          rw [morseApp_morseLambda ht (cmem_univ_of_cmem (hτ t ht))]
          exact hτ t ht
        · obtain ⟨_, hFapp⟩ := (ball_iff_of_clauses hmem hball_univ hA F u).mp hF
          obtain ⟨w, hw⟩ := hmemW
          have hxu : x ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ_of_cmem hx
          have hwu : (w : ZFClass.{u}) ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ.mpr ⟨w, rfl⟩
          let t := morsePair x (w : ZFClass.{u})
          have htd : t ᶜ∈ depDomain (fun P q ↦ P ᶜ∈ (fn q : ZFClass.{u})) A := by
            rw [depDomain_def, morsePair_cmem_classify2_iff]
            refine ⟨hxu, hwu, hx, ?_⟩
            rw [hmem, ite_pos_eq hx]
            exact coe_cmem.mpr hw
          have hApp := hFapp t htd
          rw [crd1_morsePair hxu hwu] at hApp
          exact (ih x).mpr ⟨morseApp F t, hApp⟩
      · rw [hball_not hA u]
        refine ⟨fun hu ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
        · rw [ite_pos_eq hu, ← one_def]
          exact ⟨∅, empty_cmem_one⟩
        · by_contra hnu
          rw [ite_neg_eq hnu, coe_empty] at hP
          exact notCMem_empty hP
    | bex A u ih =>
      rw [CMSTFormula.holds_bex]
      by_cases hA : A ᶜ∈ (.univ : ZFClass.{u})
      · refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, hux⟩
          obtain ⟨Q, hQ⟩ := (ih x).mp hux
          obtain ⟨w, hw⟩ := hmemW
          have hxu : x ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ_of_cmem hx
          have hwu : (w : ZFClass.{u}) ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ.mpr ⟨w, rfl⟩
          have hQu : Q ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ_of_cmem hQ
          refine ⟨morseTriple x (w : ZFClass.{u}) Q,
            (bex_iff_of_clauses hmem hbex_univ hA _ u).mpr ?_⟩
          refine ⟨isOrderedTriple_morseTriple_iff.mpr ⟨hxu, hwu, hQu⟩, ?_, ?_⟩
          · rw [crd1_morseTriple hxu hwu hQu, crd2_morseTriple hxu hwu hQu, hmem, ite_pos_eq hx]
            exact coe_cmem.mpr hw
          · rwa [crd1_morseTriple hxu hwu hQu, crd3_morseTriple hxu hwu hQu]
        · rintro ⟨T, hT⟩
          obtain ⟨_, h2, h3⟩ := (bex_iff_of_clauses hmem hbex_univ hA T u).mp hT
          have hxA : crd1 T ᶜ∈ A := by
            by_contra hnx
            rw [hmem, ite_neg_eq hnx, coe_empty] at h2
            exact notCMem_empty h2
          exact ⟨crd1 T, hxA, (ih (crd1 T)).mpr ⟨crd3 T, h3⟩⟩
      · rw [hbex_not hA u]
        refine ⟨fun hu ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
        · rw [ite_pos_eq hu, ← one_def]
          exact ⟨∅, empty_cmem_one⟩
        · by_contra hnu
          rw [ite_neg_eq hnu, coe_empty] at hP
          exact notCMem_empty hP
  cmem_univ_of_jst h := cmem_univ_of_cmem h
  jst_conj_iff := conj_iff_of_clauses hconj
  jst_disj_iff := disj_iff_of_clauses hdisj
  jst_imp_iff := imp_iff_of_clauses himp
  jst_ball_iff hA := ball_iff_of_clauses hmem hball_univ hA
  jst_bex_iff hA := bex_iff_of_clauses hmem hbex_univ hA

/-! ### Canonical Set-Theoretic BHK Realizability Model -/

/-- Canonical set-theoretic BHK realizability set assigned to each `CMSTFormula`. -/
noncomputable def canonicalJustSet : CMSTFormula.{u} → ZFSet.{u}
  | .bot => ∅
  | .mem x A => @ite _ (x ᶜ∈ A) (Classical.propDecidable _) ZFSet.one ∅
  | .eq A B => @ite _ (A = B) (Classical.propDecidable _) ZFSet.one ∅
  | .conj p q => ZFSet.prod (canonicalJustSet p) (canonicalJustSet q)
  | .disj p q =>
      (@ZFSet.image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) (canonicalJustSet p)) ∪
        (@ZFSet.image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _) (canonicalJustSet q))
  | .imp p q => ZFSet.funs (canonicalJustSet p) (canonicalJustSet q)
  | .ball A u =>
      @dite _ (A ᶜ∈ (.univ : ZFClass.{u})) (Classical.propDecidable _)
        (fun hA ↦
          let a₀ : ZFSet.{u} := Classical.choose (cmem_univ.mp hA)
          let D : ZFSet.{u} := ZFSet.prod a₀ ZFSet.one
          let Y : ZFSet.{u} :=
            ZFSet.iUnion (fun t : D ↦ canonicalJustSet (u (crd1 (t.1 : ZFClass.{u}))))
          (ZFSet.funs D Y).sep fun f ↦
            ∀ t ∈ D,
              morseApp (f : ZFClass.{u}) (t : ZFClass.{u}) ᶜ∈
                (canonicalJustSet (u (crd1 (t : ZFClass.{u}))) : ZFClass.{u}))
        (fun _ ↦
          @ite _ (∀ x : ZFClass.{u}, x ᶜ∈ A → (u x).Holds) (Classical.propDecidable _)
            ZFSet.one ∅)
  | .bex A u =>
      @dite _ (A ᶜ∈ (.univ : ZFClass.{u})) (Classical.propDecidable _)
        (fun hA ↦
          let a₀ : ZFSet.{u} := Classical.choose (cmem_univ.mp hA)
          ZFSet.iUnion fun x : a₀ ↦
            @ZFSet.image (fun q ↦ ZFSet.triple x.1 ∅ q) (Classical.allZFSetDefinable _)
              (canonicalJustSet (u (x.1 : ZFClass.{u}))))
        (fun _ ↦
          @ite _ (∃ x : ZFClass.{u}, x ᶜ∈ A ∧ (u x).Holds) (Classical.propDecidable _)
            ZFSet.one ∅)

/-- Canonical set-theoretic BHK justification relation `P ᶜ∈ canonicalJustSet p`. -/
def canonicalJst (P : ZFClass.{u}) (p : CMSTFormula.{u}) : Prop :=
  P ᶜ∈ (canonicalJustSet p : ZFClass.{u})

theorem canonicalJst_def (P : ZFClass.{u}) (p : CMSTFormula.{u}) :
    canonicalJst P p = (P ᶜ∈ (canonicalJustSet p : ZFClass.{u})) := rfl

@[simp, grind =]
theorem canonicalJst_iff {P : ZFClass.{u}} {p : CMSTFormula.{u}} :
    canonicalJst P p ↔ P ᶜ∈ (canonicalJustSet p : ZFClass.{u}) :=
  Iff.rfl

@[simp]
theorem justSet_canonicalJst (p : CMSTFormula.{u}) :
    justSet canonicalJst p = (canonicalJustSet p : ZFClass.{u}) :=
  justSet_of_coe_fn canonicalJustSet p

@[simp]
theorem canonicalJustSet_bot : canonicalJustSet (.bot : CMSTFormula.{u}) = ∅ := rfl

@[simp]
theorem canonicalJustSet_mem (x A : ZFClass.{u}) :
    canonicalJustSet (.mem x A) = @ite _ (x ᶜ∈ A) (Classical.propDecidable _) ZFSet.one ∅ := rfl

@[simp]
theorem canonicalJustSet_eq (A B : ZFClass.{u}) :
    canonicalJustSet (.eq A B) = @ite _ (A = B) (Classical.propDecidable _) ZFSet.one ∅ := rfl

@[simp]
theorem canonicalJustSet_conj (p q : CMSTFormula.{u}) :
    canonicalJustSet (p.conj q) = ZFSet.prod (canonicalJustSet p) (canonicalJustSet q) := rfl

@[simp]
theorem canonicalJustSet_disj (p q : CMSTFormula.{u}) :
    canonicalJustSet (p.disj q) =
      (@ZFSet.image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) (canonicalJustSet p)) ∪
        (@ZFSet.image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _)
          (canonicalJustSet q)) := rfl

@[simp]
theorem canonicalJustSet_imp (p q : CMSTFormula.{u}) :
    canonicalJustSet (p.imp q) = ZFSet.funs (canonicalJustSet p) (canonicalJustSet q) := rfl

/-- Evaluation of `canonicalJustSet` on a bounded universal formula over a set-sized domain. -/
theorem canonicalJustSet_ball_of_cmem_univ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}
    (ha : (a₀ : ZFClass.{u}) = A) (u : ZFClass.{u} → CMSTFormula.{u}) :
    canonicalJustSet (.ball A u) =
      (ZFSet.funs (ZFSet.prod a₀ ZFSet.one)
        (ZFSet.iUnion fun t : ZFSet.prod a₀ ZFSet.one ↦
          canonicalJustSet (u (crd1 (t.1 : ZFClass.{u}))))).sep
        fun f ↦ ∀ t ∈ ZFSet.prod a₀ ZFSet.one,
          morseApp (f : ZFClass.{u}) (t : ZFClass.{u}) ᶜ∈
            (canonicalJustSet (u (crd1 (t : ZFClass.{u}))) : ZFClass.{u}) := by
  have hA : A ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ.mpr ⟨a₀, ha⟩
  have hcho : Classical.choose (cmem_univ.mp hA) = a₀ :=
    SetLike.coe_injective ((Classical.choose_spec (cmem_univ.mp hA)).trans ha.symm)
  rw [canonicalJustSet, dite_eq_left_of_eq_true (eq_true hA)]
  cases hcho
  rfl

@[simp]
theorem canonicalJustSet_ball_of_not_cmem_univ {A : ZFClass.{u}}
    (hnA : A ᶜ∉ (.univ : ZFClass.{u})) (u : ZFClass.{u} → CMSTFormula.{u}) :
    canonicalJustSet (.ball A u) =
      @ite _ (∀ x : ZFClass.{u}, x ᶜ∈ A → (u x).Holds) (Classical.propDecidable _)
        ZFSet.one ∅ := by
  rw [canonicalJustSet, dite_eq_right_of_eq_false (eq_false hnA)]

/-- Evaluation of `canonicalJustSet` on a bounded existential formula over a set-sized domain. -/
theorem canonicalJustSet_bex_of_cmem_univ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}
    (ha : (a₀ : ZFClass.{u}) = A) (u : ZFClass.{u} → CMSTFormula.{u}) :
    canonicalJustSet (.bex A u) =
      ZFSet.iUnion fun x : a₀ ↦
        @ZFSet.image (fun q ↦ ZFSet.triple x.1 ∅ q) (Classical.allZFSetDefinable _)
          (canonicalJustSet (u (x.1 : ZFClass.{u}))) := by
  have hA : A ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ.mpr ⟨a₀, ha⟩
  have hcho : Classical.choose (cmem_univ.mp hA) = a₀ :=
    SetLike.coe_injective ((Classical.choose_spec (cmem_univ.mp hA)).trans ha.symm)
  rw [canonicalJustSet, dite_eq_left_of_eq_true (eq_true hA)]
  cases hcho
  rfl

@[simp]
theorem canonicalJustSet_bex_of_not_cmem_univ {A : ZFClass.{u}}
    (hnA : A ᶜ∉ (.univ : ZFClass.{u})) (u : ZFClass.{u} → CMSTFormula.{u}) :
    canonicalJustSet (.bex A u) =
      @ite _ (∃ x : ZFClass.{u}, x ᶜ∈ A ∧ (u x).Holds) (Classical.propDecidable _)
        ZFSet.one ∅ := by
  rw [canonicalJustSet, dite_eq_right_of_eq_false (eq_false hnA)]

private lemma canonicalJustSet_bex_eq_iUnion {A : ZFClass.{u}} {a₀ : ZFSet.{u}}
    (ha : (a₀ : ZFClass.{u}) = A) (u : ZFClass.{u} → CMSTFormula.{u}) :
    canonicalJustSet (.bex A u) =
      ZFSet.iUnion fun x : a₀ ↦
        ZFSet.iUnion fun p : ZFSet.one ↦
          @ZFSet.image (fun q ↦ ZFSet.triple x.1 p.1 q) (Classical.allZFSetDefinable _)
            (canonicalJustSet (u (x.1 : ZFClass.{u}))) := by
  rw [canonicalJustSet_bex_of_cmem_univ ha u]
  ext z
  simp only [ZFSet.mem_iUnion]
  refine ⟨fun ⟨x, hz⟩ ↦ ?_, fun ⟨x, p, hz⟩ ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ :=
      (@ZFSet.mem_image (fun q ↦ ZFSet.triple x.1 ∅ q) (Classical.allZFSetDefinable _) _ _).mp hz
    exact ⟨x, ⟨∅, ZFSet.empty_mem_one⟩,
      (@ZFSet.mem_image (fun q ↦ ZFSet.triple x.1 ∅ q) (Classical.allZFSetDefinable _) _ _).mpr
        ⟨q, hq, rfl⟩⟩
  · obtain ⟨q, hq, rfl⟩ :=
      (@ZFSet.mem_image (fun q ↦ ZFSet.triple x.1 p.1 q) (Classical.allZFSetDefinable _) _ _).mp hz
    have hp0 : p.1 = ∅ := ZFSet.mem_one_iff.mp p.2
    refine ⟨x, (@ZFSet.mem_image (fun q ↦ ZFSet.triple x.1 ∅ q) (Classical.allZFSetDefinable _)
      _ _).mpr ⟨q, hq, by rw [hp0]⟩⟩

/-- The canonical realizability model `canonicalJst` satisfies all core BHK axioms. -/
instance instIsPreJustificationCanonicalJst : IsPreJustification canonicalJst.{u} :=
  isPreJustification_of_clauses canonicalJustSet ZFSet.one ⟨∅, ZFSet.empty_mem_one⟩
    canonicalJustSet_bot canonicalJustSet_mem canonicalJustSet_eq canonicalJustSet_conj
    canonicalJustSet_disj canonicalJustSet_imp canonicalJustSet_ball_of_cmem_univ
    canonicalJustSet_ball_of_not_cmem_univ canonicalJustSet_bex_eq_iUnion
    canonicalJustSet_bex_of_not_cmem_univ

/-- The canonical realizability model `canonicalJst` satisfies all ten justification axioms,
including unique membership self-checking for justification sets. -/
instance instIsJustificationCanonicalJst : IsJustification canonicalJst.{u} where
  toIsPreJustification := instIsPreJustificationCanonicalJst
  existsUnique_jst_mem_justSet {x p} hx := by
    refine ⟨∅, ?_, fun P hP ↦ ?_⟩
    · change canonicalJst (∅ : ZFClass.{u}) (.mem x (justSet canonicalJst p))
      rw [canonicalJst_iff, canonicalJustSet_mem, ite_pos_eq hx, ← one_def]
      exact empty_cmem_one
    · change canonicalJst P (.mem x (justSet canonicalJst p)) at hP
      rw [canonicalJst_iff, canonicalJustSet_mem, ite_pos_eq hx, ← one_def, cmem_one_iff] at hP
      exact hP

/-! ### Concrete Non-Degenerate Evaluations on `canonicalJst` -/

/-- The canonical justification set of `¬ ⊥` is `{∅}`. -/
theorem canonicalJustSet_neg_bot :
    canonicalJustSet (CMSTFormula.bot.neg : CMSTFormula.{u}) = ZFSet.one := by
  have hJ : justSet canonicalJst (CMSTFormula.bot.neg : CMSTFormula.{u}) = one :=
    not_holds_iff_justSet_neg_eq_one.mp (by simp)
  rw [justSet_canonicalJst, one_def] at hJ
  exact SetLike.coe_injective hJ

/-- The canonical justification set of `¬ ⊥ ∧ ¬ ⊥` is the singleton `{(∅, ∅)}`. -/
theorem canonicalJustSet_conj_neg_bot :
    canonicalJustSet ((CMSTFormula.bot.neg.conj CMSTFormula.bot.neg) : CMSTFormula.{u}) =
      {ZFSet.pair ∅ ∅} := by
  ext z
  rw [canonicalJustSet_conj, canonicalJustSet_neg_bot, ZFSet.mem_prod, ZFSet.mem_singleton]
  simp only [ZFSet.mem_one_iff]
  exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ by subst ha hb; exact hz,
    fun hz ↦ ⟨∅, rfl, ∅, rfl, hz⟩⟩

/-- The canonical justification set of `¬ ⊥ ∨ ¬ ⊥` is `{(∅, ∅), (1, ∅)}`. -/
theorem canonicalJustSet_disj_neg_bot :
    canonicalJustSet ((CMSTFormula.bot.neg.disj CMSTFormula.bot.neg) : CMSTFormula.{u}) =
      {ZFSet.pair ∅ ∅, ZFSet.pair ZFSet.one ∅} := by
  ext z
  rw [canonicalJustSet_disj, canonicalJustSet_neg_bot, ZFSet.mem_union,
    @ZFSet.mem_image (ZFSet.pair ∅) (Classical.allZFSetDefinable _),
    @ZFSet.mem_image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _),
    ZFSet.mem_pair]
  simp only [ZFSet.mem_one_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨∅, rfl, rfl⟩
    · exact Or.inr ⟨∅, rfl, rfl⟩

/-- The canonical justification set of `¬ ⊥ ∨ ¬ ⊥` contains two distinct justifications. -/
theorem canonicalJustSet_disj_neg_bot_nontrivial :
    ∃ a b : ZFSet.{u}, a ≠ b ∧
      a ∈ canonicalJustSet ((CMSTFormula.bot.neg.disj CMSTFormula.bot.neg) : CMSTFormula.{u}) ∧
      b ∈ canonicalJustSet ((CMSTFormula.bot.neg.disj CMSTFormula.bot.neg) : CMSTFormula.{u}) := by
  refine ⟨ZFSet.pair ∅ ∅, ZFSet.pair ZFSet.one ∅, ?_, ?_, ?_⟩
  · intro h
    exact ZFSet.empty_ne_one (ZFSet.pair_inj.mp h).1
  · rw [canonicalJustSet_disj_neg_bot]
    exact ZFSet.mem_pair.mpr (Or.inl rfl)
  · rw [canonicalJustSet_disj_neg_bot]
    exact ZFSet.mem_pair.mpr (Or.inr rfl)

private lemma canonicalJst_empty_mem_of_cmem {x A : ZFClass.{u}} (hx : x ᶜ∈ A) :
    canonicalJst (∅ : ZFClass.{u}) (.mem x A) := by
  rw [canonicalJst_iff, canonicalJustSet_mem, ite_pos_eq hx, ← one_def]
  exact empty_cmem_one

private lemma canonicalJst_empty_eq_refl (A : ZFClass.{u}) :
    canonicalJst (∅ : ZFClass.{u}) (.eq A A) := by
  rw [canonicalJst_iff, canonicalJustSet_eq, ite_pos_eq rfl, ← one_def]
  exact empty_cmem_one

/-- Non-degenerate bounded universal justification over `two = {∅, 1}` taking distinct values at
the two domain elements. -/
theorem canonicalJst_ball_two_eq_disj :
    let F : ZFClass.{u} :=
      morseLambda (depDomain canonicalJst two) (fun t ↦ morsePair (crd1 t) ∅)
    canonicalJst F (.ball two (fun x ↦ CMSTFormula.disj (.eq x ∅) (.eq x one))) ∧
      morseApp F (morsePair ∅ ∅) = morsePair ∅ ∅ ∧
      morseApp F (morsePair one ∅) = morsePair one ∅ ∧
      morsePair (∅ : ZFClass.{u}) ∅ ≠ morsePair one ∅ := by
  intro F
  have hmem0 : canonicalJst (∅ : ZFClass.{u}) (.mem ∅ two) :=
    canonicalJst_empty_mem_of_cmem (cmem_two_iff.mpr (Or.inr rfl))
  have hmem1 : canonicalJst (∅ : ZFClass.{u}) (.mem one two) :=
    canonicalJst_empty_mem_of_cmem (cmem_two_iff.mpr (Or.inl rfl))
  have ht0 : morsePair (∅ : ZFClass.{u}) ∅ ᶜ∈ depDomain canonicalJst two :=
    morsePair_cmem_depDomain_iff.mpr ⟨cmem_two_iff.mpr (Or.inr rfl), hmem0⟩
  have ht1 : morsePair one.{u} ∅ ᶜ∈ depDomain canonicalJst two :=
    morsePair_cmem_depDomain_iff.mpr ⟨cmem_two_iff.mpr (Or.inl rfl), hmem1⟩
  have hFu : ∀ t : ZFClass.{u}, t ᶜ∈ depDomain canonicalJst two →
      morsePair (crd1 t) (∅ : ZFClass.{u}) ᶜ∈ (.univ : ZFClass.{u}) := by
    intro t ht
    obtain ⟨hpair, _, _⟩ := cmem_depDomain_iff.mp ht
    exact morsePair_cmem_univ_iff.mpr ⟨hpair.crd1_cmem_univ, empty_cmem_univ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [canonicalJst_iff, ← justSet_canonicalJst, cmem_justSet_iff,
      IsPreJustification.jst_ball_iff (jst := canonicalJst) two_cmem_univ]
    refine ⟨isOn_morseLambda_of_forall_cmem_univ hFu, fun t ht ↦ ?_⟩
    rw [morseApp_morseLambda ht (hFu t ht)]
    obtain ⟨_, h1, _⟩ := cmem_depDomain_iff.mp ht
    rw [jst_morsePair_disj_iff (jst := canonicalJst)]
    rcases cmem_two_iff.mp h1 with hEq | hEq
    · exact Or.inr ⟨hEq, hEq ▸ canonicalJst_empty_eq_refl one⟩
    · exact Or.inl ⟨hEq, hEq ▸ canonicalJst_empty_eq_refl ∅⟩
  · dsimp only [F]
    rw [morseApp_morseLambda ht0 (hFu _ ht0), crd1_morsePair empty_cmem_univ empty_cmem_univ]
  · dsimp only [F]
    rw [morseApp_morseLambda ht1 (hFu _ ht1), crd1_morsePair one_cmem_univ empty_cmem_univ]
  · intro hEq
    exact empty_ne_one (morsePair_inj_of_cmem_univ empty_cmem_univ empty_cmem_univ hEq).1

/-- Non-degenerate bounded existential justifications over `two = {∅, 1}` witnessing two distinct
realizers for the two elements of `two`. -/
theorem canonicalJst_bex_two_eq_disj :
    canonicalJst (morseTriple ∅ ∅ (morsePair ∅ ∅))
      (.bex two.{u} (fun x ↦ CMSTFormula.disj (.eq x ∅) (.eq x one))) ∧
    canonicalJst (morseTriple one ∅ (morsePair one ∅))
      (.bex two.{u} (fun x ↦ CMSTFormula.disj (.eq x ∅) (.eq x one))) ∧
    morseTriple (∅ : ZFClass.{u}) ∅ (morsePair ∅ ∅) ≠
      morseTriple one ∅ (morsePair one ∅) := by
  have hp00 : morsePair (∅ : ZFClass.{u}) ∅ ᶜ∈ (.univ : ZFClass.{u}) :=
    morsePair_cmem_univ_iff.mpr ⟨empty_cmem_univ, empty_cmem_univ⟩
  have hp10 : morsePair one.{u} ∅ ᶜ∈ (.univ : ZFClass.{u}) :=
    morsePair_cmem_univ_iff.mpr ⟨one_cmem_univ, empty_cmem_univ⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [canonicalJst_iff, ← justSet_canonicalJst, cmem_justSet_iff,
      IsPreJustification.jst_bex_iff (jst := canonicalJst) (two_cmem_univ.{u})]
    refine ⟨isOrderedTriple_morseTriple_iff.mpr
      ⟨empty_cmem_univ.{u}, empty_cmem_univ.{u}, hp00⟩, ?_, ?_⟩
    · rw [crd1_morseTriple empty_cmem_univ.{u} empty_cmem_univ.{u} hp00,
        crd2_morseTriple empty_cmem_univ.{u} empty_cmem_univ.{u} hp00]
      exact canonicalJst_empty_mem_of_cmem (cmem_two_iff.mpr (Or.inr rfl))
    · rw [crd1_morseTriple empty_cmem_univ.{u} empty_cmem_univ.{u} hp00,
        crd3_morseTriple empty_cmem_univ.{u} empty_cmem_univ.{u} hp00,
        jst_morsePair_disj_iff (jst := canonicalJst)]
      exact Or.inl ⟨rfl, canonicalJst_empty_eq_refl ∅⟩
  · rw [canonicalJst_iff, ← justSet_canonicalJst, cmem_justSet_iff,
      IsPreJustification.jst_bex_iff (jst := canonicalJst) (two_cmem_univ.{u})]
    refine ⟨isOrderedTriple_morseTriple_iff.mpr
      ⟨one_cmem_univ.{u}, empty_cmem_univ.{u}, hp10⟩, ?_, ?_⟩
    · rw [crd1_morseTriple one_cmem_univ.{u} empty_cmem_univ.{u} hp10,
        crd2_morseTriple one_cmem_univ.{u} empty_cmem_univ.{u} hp10]
      exact canonicalJst_empty_mem_of_cmem (cmem_two_iff.mpr (Or.inl rfl))
    · rw [crd1_morseTriple one_cmem_univ.{u} empty_cmem_univ.{u} hp10,
        crd3_morseTriple one_cmem_univ.{u} empty_cmem_univ.{u} hp10,
        jst_morsePair_disj_iff (jst := canonicalJst)]
      exact Or.inr ⟨rfl, canonicalJst_empty_eq_refl one⟩
  · intro hEq
    exact empty_ne_one
      (morseTriple_inj_of_cmem_univ empty_cmem_univ empty_cmem_univ hp00 hEq).1

/-! ### Concrete Errata Counterexamples on `canonicalJst` -/

private lemma not_isOrderedPair_empty : ¬ IsOrderedPair (∅ : ZFClass.{u}) := by
  intro h
  obtain ⟨a, b, hab⟩ := isOrderedPair_iff_exists_zfSet.mp h
  have hmem : ({a} : ZFSet.{u}) ∈ (∅ : ZFSet.{u}) := by
    rw [← SetLike.mem_coe, coe_empty]
    rw [hab, SetLike.mem_coe]
    exact ZFSet.mem_pair.mpr (Or.inl rfl)
  exact ZFSet.notMem_empty {a} hmem

private lemma crd1_empty_eq_univ : crd1 (∅ : ZFClass.{u}) = .univ := by
  rw [crd1_def]
  refine morseThe_eq_univ_of_not_existsUnique ?_
  rintro ⟨A, ⟨hAu, ⟨B, hBu, hEq⟩ | ⟨B, C, hBu, hCu, hEq⟩⟩, _⟩
  · exact not_isOrderedPair_empty ⟨A, B, hAu, hBu, hEq⟩
  · obtain ⟨a, rfl⟩ := cmem_univ.mp hAu
    obtain ⟨b, rfl⟩ := cmem_univ.mp hBu
    obtain ⟨c, rfl⟩ := cmem_univ.mp hCu
    rw [coe_triple] at hEq
    have hmem : ZFSet.pair (∅ : ZFSet.{u}) a ∈ (∅ : ZFSet.{u}) := by
      rw [← SetLike.mem_coe, coe_empty]
      rw [hEq, SetLike.mem_coe]
      exact ZFSet.mem_triple_iff.mpr (Or.inl rfl)
    exact ZFSet.notMem_empty _ hmem

private lemma morseApp_univ (F : ZFClass.{u}) : morseApp F (.univ : ZFClass.{u}) = .univ := by
  rw [morseApp_def]
  refine morseThe_eq_univ_of_not_existsUnique ?_
  rintro ⟨y, hy, _⟩
  exact univ_notCMem_univ (morsePair_cmem_univ_iff.mp (cmem_univ_of_cmem hy)).1

/-- Counterexample on `canonicalJst` refuting the literal statement of the bounded-existential
elimination of a constant formula that projects `crd2 T` instead of `crd3 T`. -/
theorem erratum1_counterexample_canonicalJst :
    let A : ZFClass.{u} := one.{u}
    let y : CMSTFormula.{u} := CMSTFormula.bot.neg.conj CMSTFormula.bot.neg
    let F : ZFClass.{u} :=
      morseLambda (justSet canonicalJst (CMSTFormula.bex A (fun _ ↦ y))) (fun T ↦ crd2 T)
    A ᶜ∈ .univ ∧ ¬ canonicalJst F ((CMSTFormula.bex A (fun _ ↦ y)).imp y) := by
  intro A y F
  refine ⟨one_cmem_univ, fun hF ↦ ?_⟩
  rw [canonicalJst_iff, ← justSet_canonicalJst, cmem_justSet_iff,
    IsPreJustification.jst_imp_iff (jst := canonicalJst)] at hF
  have hp00 : morsePair (∅ : ZFClass.{u}) ∅ ᶜ∈ (.univ : ZFClass.{u}) :=
    morsePair_cmem_univ_iff.mpr ⟨empty_cmem_univ, empty_cmem_univ⟩
  let T : ZFClass.{u} := morseTriple ∅ ∅ (morsePair ∅ ∅)
  have hneg : canonicalJst (∅ : ZFClass.{u}) CMSTFormula.bot.neg :=
    not_holds_iff_jst_empty_neg.mp (by simp)
  have hy : canonicalJst (morsePair ∅ ∅) y :=
    jst_morsePair_conj_iff.mpr ⟨hneg, hneg⟩
  have hT : T ᶜ∈ justSet canonicalJst (CMSTFormula.bex A (fun _ ↦ y)) := by
    rw [cmem_justSet_iff, IsPreJustification.jst_bex_iff (jst := canonicalJst) one_cmem_univ]
    refine ⟨isOrderedTriple_morseTriple_iff.mpr ⟨empty_cmem_univ, empty_cmem_univ, hp00⟩, ?_, ?_⟩
    · rw [crd1_morseTriple empty_cmem_univ empty_cmem_univ hp00,
        crd2_morseTriple empty_cmem_univ empty_cmem_univ hp00]
      exact canonicalJst_empty_mem_of_cmem empty_cmem_one
    · rwa [crd3_morseTriple empty_cmem_univ empty_cmem_univ hp00]
  have hApp : morseApp F T ᶜ∈ justSet canonicalJst y := hF.morseApp_cmem hT
  have hcrd2 : crd2 T = ∅ := crd2_morseTriple empty_cmem_univ empty_cmem_univ hp00
  rw [morseApp_morseLambda hT (hcrd2.symm ▸ empty_cmem_univ), hcrd2, cmem_justSet_iff,
    IsPreJustification.jst_conj_iff (jst := canonicalJst)] at hApp
  exact not_isOrderedPair_empty hApp.1

/-- Counterexample on `canonicalJst` refuting the literal statement of bounded-existential
monotonicity that passes `crd1 (crd2 T)` to `F` without applying to `crd3 T`. -/
theorem erratum2_counterexample_canonicalJst :
    let A : ZFClass.{u} := one.{u}
    let u : ZFClass.{u} → CMSTFormula.{u} := fun _ ↦ CMSTFormula.bot.neg
    let v : ZFClass.{u} → CMSTFormula.{u} := fun _ ↦ CMSTFormula.bot.neg
    let F : ZFClass.{u} :=
      morseLambda (depDomain canonicalJst A) (fun _ ↦ morseLambda one (fun _ ↦ ∅))
    let G : ZFClass.{u} :=
      morseLambda (justSet canonicalJst (CMSTFormula.bex A u))
        (fun T ↦ morseTriple (crd1 T) (crd2 T)
          (morseApp F (morsePair (crd1 T) (crd1 (crd2 T)))))
    A ᶜ∈ .univ ∧
      canonicalJst F (.ball A (fun x ↦ (u x).imp (v x))) ∧
      ¬ canonicalJst G ((CMSTFormula.bex A u).imp (CMSTFormula.bex A v)) := by
  intro A u v F G
  refine ⟨one_cmem_univ, ?_, fun hG ↦ ?_⟩
  · have hLamU : morseLambda one (fun _ ↦ (∅ : ZFClass.{u})) ᶜ∈ (.univ : ZFClass.{u}) :=
      morseLambda_cmem_univ_of_cmem_univ one_cmem_univ
    rw [canonicalJst_iff, ← justSet_canonicalJst, cmem_justSet_iff,
      IsPreJustification.jst_ball_iff (jst := canonicalJst) one_cmem_univ]
    refine ⟨isOn_morseLambda_of_forall_cmem_univ fun _ _ ↦ hLamU, fun t ht ↦ ?_⟩
    rw [morseApp_morseLambda ht hLamU, IsPreJustification.jst_imp_iff (jst := canonicalJst)]
    have hJ : justSet canonicalJst (CMSTFormula.bot.neg : CMSTFormula.{u}) = one :=
      not_holds_iff_justSet_neg_eq_one.mp (by simp)
    dsimp only [u, v]
    rw [hJ]
    exact isOnTo_morseLambda fun _ _ ↦ empty_cmem_one
  · rw [canonicalJst_iff, ← justSet_canonicalJst, cmem_justSet_iff,
      IsPreJustification.jst_imp_iff (jst := canonicalJst), isOnTo_def] at hG
    let T : ZFClass.{u} := morseTriple ∅ ∅ ∅
    have hT : T ᶜ∈ justSet canonicalJst (CMSTFormula.bex A u) := by
      rw [cmem_justSet_iff, IsPreJustification.jst_bex_iff (jst := canonicalJst) one_cmem_univ]
      refine ⟨isOrderedTriple_morseTriple_iff.mpr
        ⟨empty_cmem_univ, empty_cmem_univ, empty_cmem_univ⟩, ?_, ?_⟩
      · rw [crd1_morseTriple empty_cmem_univ empty_cmem_univ empty_cmem_univ,
          crd2_morseTriple empty_cmem_univ empty_cmem_univ empty_cmem_univ]
        exact canonicalJst_empty_mem_of_cmem empty_cmem_one
      · rw [crd3_morseTriple empty_cmem_univ empty_cmem_univ empty_cmem_univ]
        exact not_holds_iff_jst_empty_neg.mp (by simp)
    have hTd : T ᶜ∈ dmn G := hG.2.1.symm ▸ hT
    rw [cmem_dmn_morseLambda_iff] at hTd
    have hcrd1 : crd1 T = ∅ := crd1_morseTriple empty_cmem_univ empty_cmem_univ empty_cmem_univ
    have hcrd2 : crd2 T = ∅ := crd2_morseTriple empty_cmem_univ empty_cmem_univ empty_cmem_univ
    have hpair : morsePair (crd1 T) (crd1 (crd2 T)) = .univ := by
      rw [hcrd1, hcrd2, crd1_empty_eq_univ]
      exact morsePair_eq_univ_of_not fun h ↦ univ_notCMem_univ h.2
    have htriple : morseTriple (crd1 T) (crd2 T)
        (morseApp F (morsePair (crd1 T) (crd1 (crd2 T)))) = .univ := by
      rw [hpair, morseApp_univ]
      exact morseTriple_eq_univ_of_not fun h ↦ univ_notCMem_univ h.2.2
    rw [htriple] at hTd
    exact univ_notCMem_univ hTd.2

/-- Counterexample on `canonicalJst` refuting the literal statement of the justification-set
choice principle that projects `crd3` instead of `crd1` for the chosen element of `B`. -/
theorem erratum3_counterexample_canonicalJst :
    let p : CMSTFormula.{u} := CMSTFormula.bot.neg
    let B : ZFClass.{u} := (({ZFSet.one} : ZFSet.{u}) : ZFClass.{u})
    let u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u} := fun _ _ ↦ CMSTFormula.bot.neg
    let F : ZFClass.{u} :=
      morseLambda (depDomain canonicalJst (justSet canonicalJst p))
        (fun _ ↦ morseTriple one ∅ ∅)
    let ϕ : ZFClass.{u} :=
      morseLambda (justSet canonicalJst p)
        (fun x ↦ morseThe (fun P ↦ canonicalJst P (.mem x (justSet canonicalJst p))))
    let f : ZFClass.{u} :=
      morseLambda (justSet canonicalJst p)
        (fun x ↦ crd3 (morseApp F (morsePair x (morseApp ϕ x))))
    B ᶜ∈ .univ ∧
      canonicalJst F (.ball (justSet canonicalJst p) (fun x ↦ .bex B (u' x))) ∧
      ¬ (f ᶜ∈ onClass (justSet canonicalJst p) ∩ toClass B) := by
  intro p B u' F ϕ f
  have hB : B ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ.mpr ⟨{ZFSet.one}, rfl⟩
  have hJp : justSet canonicalJst p = one := not_holds_iff_justSet_neg_eq_one.mp (by simp)
  have hTriU : morseTriple one.{u} ∅ ∅ ᶜ∈ (.univ : ZFClass.{u}) :=
    morseTriple_cmem_univ_iff.mpr ⟨one_cmem_univ, empty_cmem_univ, empty_cmem_univ⟩
  have honeB : one.{u} ᶜ∈ B := by
    rw [one_def]
    exact coe_cmem.mpr (ZFSet.mem_singleton.mpr rfl)
  refine ⟨hB, ?_, fun hf ↦ ?_⟩
  · rw [canonicalJst_iff, ← justSet_canonicalJst, cmem_justSet_iff,
      IsPreJustification.jst_ball_iff (jst := canonicalJst) (justSet_cmem_univ p)]
    refine ⟨isOn_morseLambda_of_forall_cmem_univ fun _ _ ↦ hTriU, fun t ht ↦ ?_⟩
    rw [morseApp_morseLambda ht hTriU, IsPreJustification.jst_bex_iff (jst := canonicalJst) hB]
    refine ⟨isOrderedTriple_morseTriple_iff.mpr
      ⟨one_cmem_univ, empty_cmem_univ, empty_cmem_univ⟩, ?_, ?_⟩
    · rw [crd1_morseTriple one_cmem_univ empty_cmem_univ empty_cmem_univ,
        crd2_morseTriple one_cmem_univ empty_cmem_univ empty_cmem_univ]
      exact canonicalJst_empty_mem_of_cmem honeB
    · rw [crd3_morseTriple one_cmem_univ empty_cmem_univ empty_cmem_univ]
      exact not_holds_iff_jst_empty_neg.mp (by simp)
  · rw [← mapsClass_eq_onClass_inter_toClass,
      cmem_mapsClass_iff_isOnTo_of_cmem_univ (justSet_cmem_univ p)] at hf
    have h0J : (∅ : ZFClass.{u}) ᶜ∈ justSet canonicalJst p := hJp ▸ empty_cmem_one
    have hf0 : morseApp f ∅ ᶜ∈ B := hf.morseApp_cmem h0J
    have hthe :
        morseThe (fun P ↦ canonicalJst P (.mem (∅ : ZFClass.{u}) (justSet canonicalJst p))) =
          ∅ := by
      refine morseThe_eq_of_unique (canonicalJst_empty_mem_of_cmem h0J) fun Y hY ↦ ?_
      rw [canonicalJst_iff, canonicalJustSet_mem, ite_pos_eq h0J, ← one_def, cmem_one_iff] at hY
      exact hY
    have hphi0 : morseApp ϕ ∅ = ∅ :=
      (morseApp_morseLambda h0J (hthe.symm ▸ empty_cmem_univ)).trans hthe
    have hdd : morsePair (∅ : ZFClass.{u}) ∅ ᶜ∈ depDomain canonicalJst (justSet canonicalJst p) :=
      morsePair_cmem_depDomain_iff.mpr ⟨h0J, canonicalJst_empty_mem_of_cmem h0J⟩
    have hf0_val : morseApp f ∅ = ∅ := by
      have harg : crd3 (morseApp F (morsePair ∅ (morseApp ϕ ∅))) = ∅ := by
        rw [hphi0, morseApp_morseLambda hdd hTriU,
          crd3_morseTriple one_cmem_univ empty_cmem_univ empty_cmem_univ]
      exact (morseApp_morseLambda h0J (harg.symm ▸ empty_cmem_univ)).trans harg
    rw [hf0_val] at hf0
    obtain ⟨z, hz, hzB⟩ := hf0
    have hz0 : z = ∅ := SetLike.coe_injective (hz.trans coe_empty.symm)
    rw [hz0] at hzB
    change ∅ ∈ ({ZFSet.one} : ZFSet.{u}) at hzB
    exact ZFSet.empty_ne_one (ZFSet.mem_singleton.mp hzB)

/-! ### Independence of Unique Membership Self-Checking (`multiWitnessJst`) -/

/-- Second set-theoretic BHK realizability set assigning `{∅, 1}` (two distinct witnesses) to
every true membership statement, identical in structure to `canonicalJustSet` elsewhere. -/
noncomputable def multiWitnessJustSet : CMSTFormula.{u} → ZFSet.{u}
  | .bot => ∅
  | .mem x A => @ite _ (x ᶜ∈ A) (Classical.propDecidable _) ZFSet.two ∅
  | .eq A B => @ite _ (A = B) (Classical.propDecidable _) ZFSet.one ∅
  | .conj p q => ZFSet.prod (multiWitnessJustSet p) (multiWitnessJustSet q)
  | .disj p q =>
      (@ZFSet.image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) (multiWitnessJustSet p)) ∪
        (@ZFSet.image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _)
          (multiWitnessJustSet q))
  | .imp p q => ZFSet.funs (multiWitnessJustSet p) (multiWitnessJustSet q)
  | .ball A u =>
      @dite _ (A ᶜ∈ (.univ : ZFClass.{u})) (Classical.propDecidable _)
        (fun hA ↦
          let a₀ : ZFSet.{u} := Classical.choose (cmem_univ.mp hA)
          let D : ZFSet.{u} := ZFSet.prod a₀ ZFSet.two
          let Y : ZFSet.{u} :=
            ZFSet.iUnion (fun t : D ↦ multiWitnessJustSet (u (crd1 (t.1 : ZFClass.{u}))))
          (ZFSet.funs D Y).sep fun f ↦
            ∀ t ∈ D,
              morseApp (f : ZFClass.{u}) (t : ZFClass.{u}) ᶜ∈
                (multiWitnessJustSet (u (crd1 (t : ZFClass.{u}))) : ZFClass.{u}))
        (fun _ ↦
          @ite _ (∀ x : ZFClass.{u}, x ᶜ∈ A → (u x).Holds) (Classical.propDecidable _)
            ZFSet.one ∅)
  | .bex A u =>
      @dite _ (A ᶜ∈ (.univ : ZFClass.{u})) (Classical.propDecidable _)
        (fun hA ↦
          let a₀ : ZFSet.{u} := Classical.choose (cmem_univ.mp hA)
          ZFSet.iUnion fun x : a₀ ↦
            ZFSet.iUnion fun p : ZFSet.two ↦
              @ZFSet.image (fun q ↦ ZFSet.triple x.1 p.1 q) (Classical.allZFSetDefinable _)
                (multiWitnessJustSet (u (x.1 : ZFClass.{u}))))
        (fun _ ↦
          @ite _ (∃ x : ZFClass.{u}, x ᶜ∈ A ∧ (u x).Holds) (Classical.propDecidable _)
            ZFSet.one ∅)

/-- Second set-theoretic BHK justification relation `P ᶜ∈ multiWitnessJustSet p`. -/
def multiWitnessJst (P : ZFClass.{u}) (p : CMSTFormula.{u}) : Prop :=
  P ᶜ∈ (multiWitnessJustSet p : ZFClass.{u})

theorem multiWitnessJst_def (P : ZFClass.{u}) (p : CMSTFormula.{u}) :
    multiWitnessJst P p = (P ᶜ∈ (multiWitnessJustSet p : ZFClass.{u})) := rfl

@[simp, grind =]
theorem multiWitnessJst_iff {P : ZFClass.{u}} {p : CMSTFormula.{u}} :
    multiWitnessJst P p ↔ P ᶜ∈ (multiWitnessJustSet p : ZFClass.{u}) :=
  Iff.rfl

@[simp]
theorem justSet_multiWitnessJst (p : CMSTFormula.{u}) :
    justSet multiWitnessJst p = (multiWitnessJustSet p : ZFClass.{u}) :=
  justSet_of_coe_fn multiWitnessJustSet p

@[simp]
theorem multiWitnessJustSet_bot : multiWitnessJustSet (.bot : CMSTFormula.{u}) = ∅ := rfl

@[simp]
theorem multiWitnessJustSet_mem (x A : ZFClass.{u}) :
    multiWitnessJustSet (.mem x A) =
      @ite _ (x ᶜ∈ A) (Classical.propDecidable _) ZFSet.two ∅ := rfl

@[simp]
theorem multiWitnessJustSet_eq (A B : ZFClass.{u}) :
    multiWitnessJustSet (.eq A B) =
      @ite _ (A = B) (Classical.propDecidable _) ZFSet.one ∅ := rfl

@[simp]
theorem multiWitnessJustSet_conj (p q : CMSTFormula.{u}) :
    multiWitnessJustSet (p.conj q) =
      ZFSet.prod (multiWitnessJustSet p) (multiWitnessJustSet q) := rfl

@[simp]
theorem multiWitnessJustSet_disj (p q : CMSTFormula.{u}) :
    multiWitnessJustSet (p.disj q) =
      (@ZFSet.image (ZFSet.pair ∅) (Classical.allZFSetDefinable _) (multiWitnessJustSet p)) ∪
        (@ZFSet.image (ZFSet.pair ZFSet.one) (Classical.allZFSetDefinable _)
          (multiWitnessJustSet q)) := rfl

@[simp]
theorem multiWitnessJustSet_imp (p q : CMSTFormula.{u}) :
    multiWitnessJustSet (p.imp q) =
      ZFSet.funs (multiWitnessJustSet p) (multiWitnessJustSet q) := rfl

/-- Evaluation of `multiWitnessJustSet` on a bounded universal formula over a set-sized domain. -/
theorem multiWitnessJustSet_ball_of_cmem_univ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}
    (ha : (a₀ : ZFClass.{u}) = A) (u : ZFClass.{u} → CMSTFormula.{u}) :
    multiWitnessJustSet (.ball A u) =
      (ZFSet.funs (ZFSet.prod a₀ ZFSet.two)
        (ZFSet.iUnion fun t : ZFSet.prod a₀ ZFSet.two ↦
          multiWitnessJustSet (u (crd1 (t.1 : ZFClass.{u}))))).sep
        fun f ↦ ∀ t ∈ ZFSet.prod a₀ ZFSet.two,
          morseApp (f : ZFClass.{u}) (t : ZFClass.{u}) ᶜ∈
            (multiWitnessJustSet (u (crd1 (t : ZFClass.{u}))) : ZFClass.{u}) := by
  have hA : A ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ.mpr ⟨a₀, ha⟩
  have hcho : Classical.choose (cmem_univ.mp hA) = a₀ :=
    SetLike.coe_injective ((Classical.choose_spec (cmem_univ.mp hA)).trans ha.symm)
  rw [multiWitnessJustSet, dite_eq_left_of_eq_true (eq_true hA)]
  cases hcho
  rfl

@[simp]
theorem multiWitnessJustSet_ball_of_not_cmem_univ {A : ZFClass.{u}}
    (hnA : A ᶜ∉ (.univ : ZFClass.{u})) (u : ZFClass.{u} → CMSTFormula.{u}) :
    multiWitnessJustSet (.ball A u) =
      @ite _ (∀ x : ZFClass.{u}, x ᶜ∈ A → (u x).Holds) (Classical.propDecidable _)
        ZFSet.one ∅ := by
  rw [multiWitnessJustSet, dite_eq_right_of_eq_false (eq_false hnA)]

/-- Evaluation of `multiWitnessJustSet` on a bounded existential formula over a set-sized domain. -/
theorem multiWitnessJustSet_bex_of_cmem_univ {A : ZFClass.{u}} {a₀ : ZFSet.{u}}
    (ha : (a₀ : ZFClass.{u}) = A) (u : ZFClass.{u} → CMSTFormula.{u}) :
    multiWitnessJustSet (.bex A u) =
      ZFSet.iUnion fun x : a₀ ↦
        ZFSet.iUnion fun p : ZFSet.two ↦
          @ZFSet.image (fun q ↦ ZFSet.triple x.1 p.1 q) (Classical.allZFSetDefinable _)
            (multiWitnessJustSet (u (x.1 : ZFClass.{u}))) := by
  have hA : A ᶜ∈ (.univ : ZFClass.{u}) := cmem_univ.mpr ⟨a₀, ha⟩
  have hcho : Classical.choose (cmem_univ.mp hA) = a₀ :=
    SetLike.coe_injective ((Classical.choose_spec (cmem_univ.mp hA)).trans ha.symm)
  rw [multiWitnessJustSet, dite_eq_left_of_eq_true (eq_true hA)]
  cases hcho
  rfl

@[simp]
theorem multiWitnessJustSet_bex_of_not_cmem_univ {A : ZFClass.{u}}
    (hnA : A ᶜ∉ (.univ : ZFClass.{u})) (u : ZFClass.{u} → CMSTFormula.{u}) :
    multiWitnessJustSet (.bex A u) =
      @ite _ (∃ x : ZFClass.{u}, x ᶜ∈ A ∧ (u x).Holds) (Classical.propDecidable _)
        ZFSet.one ∅ := by
  rw [multiWitnessJustSet, dite_eq_right_of_eq_false (eq_false hnA)]

/-- The multi-witness realizability model satisfies all nine core BHK axioms. -/
instance instIsPreJustificationMultiWitnessJst : IsPreJustification multiWitnessJst.{u} :=
  isPreJustification_of_clauses multiWitnessJustSet ZFSet.two
    ⟨∅, ZFSet.mem_two_iff.mpr (Or.inr rfl)⟩
    multiWitnessJustSet_bot multiWitnessJustSet_mem multiWitnessJustSet_eq
    multiWitnessJustSet_conj multiWitnessJustSet_disj multiWitnessJustSet_imp
    multiWitnessJustSet_ball_of_cmem_univ multiWitnessJustSet_ball_of_not_cmem_univ
    multiWitnessJustSet_bex_of_cmem_univ multiWitnessJustSet_bex_of_not_cmem_univ

/-- The tenth justification axiom (unique self-checking of justification-set membership) is
independent of the nine core BHK axioms: `multiWitnessJst` satisfies `IsPreJustification` yet fails
uniqueness at `p = ¬ ⊥` and `x = ∅`. -/
theorem not_isJustification_multiWitnessJst : ¬ IsJustification multiWitnessJst.{u} := by
  intro h
  let p : CMSTFormula.{u} := CMSTFormula.bot.neg
  have hJp : justSet multiWitnessJst p = one :=
    not_holds_iff_justSet_neg_eq_one.mp (by simp)
  have hx : (∅ : ZFClass.{u}) ᶜ∈ justSet multiWitnessJst p := hJp ▸ empty_cmem_one
  obtain ⟨P₀, _, huniq⟩ := h.existsUnique_jst_mem_justSet hx
  have h0 : multiWitnessJst ∅ (.mem ∅ (justSet multiWitnessJst p)) := by
    rw [multiWitnessJst_iff, multiWitnessJustSet_mem, ite_pos_eq hx, ← two_def]
    exact cmem_two_iff.mpr (Or.inr rfl)
  have h1 : multiWitnessJst one (.mem ∅ (justSet multiWitnessJst p)) := by
    rw [multiWitnessJst_iff, multiWitnessJustSet_mem, ite_pos_eq hx, ← two_def]
    exact cmem_two_iff.mpr (Or.inl rfl)
  exact empty_ne_one ((huniq ∅ h0).trans (huniq one h1).symm)

end ZFClass

end Papers.arxiv_2606_19707
