module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27203.ContinuumChainNorm

/-!
# Syntactic Completeness of `axiomsWithLower D` for `DownChain D` (Remark 3.5)

Proves `eqTheoryOfClass_downChain_eq` and `finEquationalTheory_downChain_eq`: the finite-variable
equational theory of the quotient Łukasiewicz chain algebra `downChainAlg D` coincides with
`EqTheory.closure (axiomsWithLower D)`.
-/

public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2603_27203

section ChainCompleteness

attribute [local instance] downChainStruct

private lemma normVec_notMem_of_eq_coe (D : LowerSet RatUnit) {n : ℕ}
    (t : JmtLang.Term (Fin n)) {j : Fin n} {q : RatUnit}
    (hq : normVec D t j = (q : WithBot RatUnit)) : q ∉ D := by
  intro hqD
  rw [normVec_def] at hq
  cases hr : rawNormVec t j using WithBot.recBotCoe with
  | bot =>
    rw [hr, maskDownSet_bot] at hq
    exact nomatch hq
  | coe r =>
    rw [hr] at hq
    by_cases hrD : r ∈ D
    · rw [maskDownSet_coe_mem hrD] at hq
      exact nomatch hq
    · rw [maskDownSet_coe_notMem hrD] at hq
      have hqr : r = q := WithBot.coe_eq_coe.mp hq
      subst hqr
      exact hrD hqD

private lemma realize_termOfVec_singleOne {D : LowerSet RatUnit} {n : ℕ}
    (h1 : ratUnitOne ∉ D) (j : Fin n) (w : Fin n → WithBot RatUnit) :
    let v : Fin n → DownChain D := fun k ↦
      if k = j then (⟨ratUnitOne, h1⟩ : {q : RatUnit // q ∉ D}) else ⊥
    @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v (termOfVec w) =
      projDownChain D (w j) := by
  intro v
  rw [termOfVec_def, realize_joinTerms, List.foldr_map]
  apply le_antisymm
  · rw [foldr_max_le_iff]
    intro k _
    rw [realize_termOfCoeff]
    by_cases hkj : k = j
    · subst hkj
      have hv : v k = (⟨ratUnitOne, h1⟩ : {q : RatUnit // q ∉ D}) := ite_eq_left rfl
      rw [hv]
      change projDownChain D (lukMul (w k) (ratUnitOne : WithBot RatUnit)) ≤ _
      rw [lukMul_one_right]
    · have hv : v k = ⊥ := ite_eq_right hkj
      rw [hv]
      change projDownChain D (lukMul (w k) ⊥) ≤ _
      rw [lukMul_bot_right, projDownChain_bot]
      exact bot_le
  · have hle := le_foldr_max_of_mem
      (fun k ↦ @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v
        (termOfCoeff k (w k)))
      (List.mem_finRange j)
    rw [realize_termOfCoeff] at hle
    have hv : v j = (⟨ratUnitOne, h1⟩ : {q : RatUnit // q ∉ D}) := ite_eq_left rfl
    rw [hv] at hle
    change projDownChain D (w j) ≤ _
    rw [liftDownChain_coe, lukMul_one_right] at hle
    exact hle

private lemma normVec_eq_of_realize_eq {D : LowerSet RatUnit} {n : ℕ}
    {s t : JmtLang.Term (Fin n)}
    (heq : ∀ v : Fin n → DownChain D,
      @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v (termOfVec (normVec D s)) =
        @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v
          (termOfVec (normVec D t))) :
    normVec D s = normVec D t := by
  have hle : ∀ u₁ u₂ : JmtLang.Term (Fin n),
      (∀ v : Fin n → DownChain D,
        @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v
            (termOfVec (normVec D u₁)) ≤
          @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v
            (termOfVec (normVec D u₂))) →
      ∀ j : Fin n, normVec D u₁ j ≤ normVec D u₂ j := by
    intro u₁ u₂ hrel j
    cases h1 : normVec D u₁ j using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe p =>
      have hp : p ∉ D := normVec_notMem_of_eq_coe D u₁ h1
      have h1not : ratUnitOne ∉ D := fun h1D ↦
        hp (D.lower (Subtype.mk_le_mk.mpr p.2.2) h1D)
      let v : Fin n → DownChain D := fun k ↦
        if k = j then (⟨ratUnitOne, h1not⟩ : {q : RatUnit // q ∉ D}) else ⊥
      have hrelv := hrel v
      rw [realize_termOfVec_singleOne h1not j (normVec D u₁),
        realize_termOfVec_singleOne h1not j (normVec D u₂), h1,
        projDownChain_coe_notMem hp] at hrelv
      cases h2 : normVec D u₂ j using WithBot.recBotCoe with
      | bot =>
        rw [h2, projDownChain_bot] at hrelv
        exact (not_lt_of_ge hrelv (WithBot.bot_lt_coe _)).elim
      | coe q =>
        have hq : q ∉ D := normVec_notMem_of_eq_coe D u₂ h2
        rw [h2, projDownChain_coe_notMem hq, WithBot.coe_le_coe] at hrelv
        exact WithBot.coe_le_coe.mpr (Subtype.coe_le_coe.mpr hrelv)
  funext j
  exact le_antisymm
    (hle s t (fun v ↦ le_of_eq (heq v)) j)
    (hle t s (fun v ↦ le_of_eq (heq v).symm) j)

/-- The bundled `JmtLang`-structure on `DownChain D`. -/
@[expose] noncomputable def downChainAlg (D : LowerSet RatUnit) : Bundled.{0} JmtLang.Structure :=
  ⟨DownChain D, downChainStruct D⟩

theorem downChainAlg_def (D : LowerSet RatUnit) :
    downChainAlg D = ⟨DownChain D, downChainStruct D⟩ :=
  rfl

/-- Syntactic completeness of `axiomsWithLower D` for `DownChain D`. -/
theorem eqTheoryOfClass_downChain_eq (D : LowerSet RatUnit) :
    eqTheoryOfClass {downChainAlg D} = EqTheory.closure (axiomsWithLower D) := by
  ext ⟨n, s, t⟩
  rw [mem_eqTheoryOfClass, EqTheory.mem_closure_iff]
  refine ⟨fun hsat ↦ ?_, fun hder ↦ ?_⟩
  · have hmod : @SatisfiesEquation JmtLang (DownChain D) (downChainStruct D) (Fin n) s t :=
      hsat (downChainAlg D) rfl
    have hns := derives_normVec D s
    have hnt := derives_normVec D t
    have hsound : ∀ e ∈ axiomsWithLower D,
        @SatisfiesEquation JmtLang (DownChain D) (downChainStruct D) (Fin e.1) e.2.1 e.2.2 :=
      fun _ he ↦ downChainStruct_models_axiomsWithLower D he
    have hreal : ∀ v : Fin n → DownChain D,
        @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v
            (termOfVec (normVec D s)) =
          @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v
            (termOfVec (normVec D t)) := by
      intro v
      rw [← (satisfiesEquation_iff.mp (hns.sound hsound) v),
        ← (satisfiesEquation_iff.mp (hnt.sound hsound) v),
        satisfiesEquation_iff.mp hmod v]
    have hvec := normVec_eq_of_realize_eq hreal
    rw [hvec] at hns
    exact hns.trans hnt.symm
  · intro M hM
    rcases Set.mem_singleton_iff.mp hM with rfl
    exact hder.sound fun _ he ↦ downChainStruct_models_axiomsWithLower D he

/-- Syntactic completeness of `axiomsWithLower D` for `DownChain D` at underlying set level. -/
theorem finEquationalTheory_downChain_eq (D : LowerSet RatUnit) :
    finEquationalTheory.{0} {downChainAlg D} =
      (EqTheory.closure (axiomsWithLower D) : Set JmtLang.FinEquation) := by
  rw [← coe_eqTheoryOfClass, eqTheoryOfClass_downChain_eq]

end ChainCompleteness

end Papers.arxiv_2603_27203
