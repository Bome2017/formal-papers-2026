module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Matsuoka, "On Representability of
   Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type
   System", arXiv:2603.25337, https://arxiv.org/abs/2603.25337. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25337.GeneralizedRepresentability
public import Papers.arxiv_2603_25337.NormalForms
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange

/-!
# Inductive-Style Representability and Hybrid Composition (Section 3.4, `main.tex:420-453`)

This module formalizes Section 3.4 of Matsuoka (`arXiv:2603.25337`):
1. Disproof of the literal single-`v_0` formula for `M_{n,i}^{Fun}` (`main.tex:437`) at `n = 2,
   r = 2` (`indStepFunLiteral2_not_typable`): passing only one `v_0` forces `I` to be typed at
   `T_2`, which contradicts `normalBeta_baseType_char 2`.
2. The repaired `n`-argument step combinator `indStepFunComb` passing `n` copies of `v_0`,
   the inductive combinator `inductiveComb` (Main Theorem 3), which is pure lambda (pair-free /
   `copy`-free) and reduces via `StepBeta1` only, and a `StepBeta1`-only pure-lambda variant of
   Main Theorem 2 (`genMultiCombPure`).
3. Both hybrid composition constructions (`main.tex:448-453`): circuit-style composition of
   inductively constructed combinators and inductive-style composition of circuit-style
   combinators.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Discrepancy #5: Untypability of literal single-`v_0` `M_{2,i}^{Fun}` (`main.tex:437`) -/

/-- `idComb` cannot have type `Ty.baseType 2`: it is `β`-normal, whereas every closed `β`-normal
term of type `T_2` is `permComb 2 π` with three outer abstractions. -/
public theorem idComb_not_baseType_two : ¬ HasType [] idComb (Ty.baseType 2) := by
  intro hty
  have hnorm : Relation.Normal StepBeta idComb := fun ⟨u, hu⟩ ↦
    normalBetaEta_idComb
      ⟨u, CongClosure.mono (fun _ _ h ↦ h.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))) hu⟩
  rcases normalBeta_baseType_char 2 hty hnorm with ⟨π, heq⟩ | ⟨h21, _⟩
  · simp [idComb_eq_abs, permComb_eq_absN] at heq
  · omega

/-- A type `T` obtained from a closed non-`∀` type `A` by wrapping zero or more vacuous `∀`
quantifiers. -/
private inductive IsDummyAllOf (A : Ty) : Ty → Prop where
  | base : IsDummyAllOf A A
  | all {T : Ty} : IsDummyAllOf A T → IsDummyAllOf A (.all T)

private theorem IsDummyAllOf.lc {A T : Ty} (hA : A.LC) (h : IsDummyAllOf A T) : T.LC := by
  induction h with
  | base => exact hA
  | all _ ih =>
    change Ty.LCAt _ 1
    exact Ty.lcAt_mono ih (Nat.zero_le 1)

private theorem IsDummyAllOf.ftv {A T : Ty} (hA : A.ftv = ∅) (h : IsDummyAllOf A T) :
    T.ftv = ∅ := by
  induction h with
  | base => exact hA
  | all _ ih => exact ih

private theorem openTyRec_eq_self_of_not_mem_ftv' {A : Ty} {k b : ℕ}
    (hlc : (A.openTyRec k (.fvar b)).LCAt k) (hb : b ∉ (A.openTyRec k (.fvar b)).ftv) :
    A.openTyRec k (.fvar b) = A := by
  induction A generalizing k with
  | bvar i =>
    simp only [Ty.openTyRec_bvar] at hlc hb ⊢
    by_cases hik : i = k
    · subst hik; simp at hb
    · simp [hik]
  | fvar _ => rfl
  | prod A B ihA ihB =>
    simp only [Ty.openTyRec_prod, Ty.lcAt_prod_iff, Ty.ftv_prod, Finset.mem_union, not_or]
      at hlc hb ⊢
    exact congrArg₂ Ty.prod (ihA hlc.1 hb.1) (ihB hlc.2 hb.2)
  | arr A B ihA ihB =>
    simp only [Ty.openTyRec_arr, Ty.lcAt_arr_iff, Ty.ftv_arr, Finset.mem_union, not_or]
      at hlc hb ⊢
    exact congrArg₂ Ty.arr (ihA hlc.1 hb.1) (ihB hlc.2 hb.2)
  | all A ih =>
    simp only [Ty.openTyRec_all, Ty.lcAt_all_iff, Ty.ftv_all] at hlc hb ⊢
    exact congrArg Ty.all (ih hlc hb)

private theorem HasType.inv_app_left {Γ : Ctx} {s t : Term} {T : Ty}
    (h : HasType Γ (.app s t) T) :
    ∃ Γ₁ Γ₂ A B, Γ.Perm (Γ₁ ++ Γ₂) ∧ HasType Γ₁ s (.arr A B) ∧ HasType Γ₂ t A := by
  generalize heq : Term.app s t = u at h
  induction h with
  | id _ => cases heq
  | ex _ ih =>
    rcases ih heq with ⟨Γ₁, Γ₂, A, B, hp, hs, ht⟩
    exact ⟨Γ₁, Γ₂, A, B, ((List.Perm.swap _ _ _).append_left _).trans hp, hs, ht⟩
  | abs _ _ _ _ => cases heq
  | app hs ht _ _ _ =>
    cases heq
    exact ⟨_, _, _, _, List.Perm.refl _, hs, ht⟩
  | pair _ _ _ _ _ => cases heq
  | letPair _ _ _ _ _ _ => cases heq
  | allInst _ _ _ ih => exact ih heq
  | @allIntro L Γ _ _ _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    exact ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
      (fun hm ↦ ha (Finset.mem_union_right _ hm)) heq

private theorem HasType.fvar_dummyAll {F : ℕ} {A T : Ty}
    (hA_lc : A.LC) (hA_ftv : A.ftv = ∅) (hA_notAll : ∀ X, A ≠ .all X)
    (h : HasType [(F, A)] (.fvar F) T) : IsDummyAllOf A T := by
  generalize hΓ : [(F, A)] = Γ at h
  generalize hu : Term.fvar F = u at h
  induction h with
  | id _ =>
    cases hΓ; exact .base
  | @ex Γ₁ Γ₂ _ _ _ _ _ _ _ _ =>
    have hlen := congrArg List.length hΓ
    simp at hlen
    omega
  | abs _ _ _ _ => cases hu
  | app _ _ _ _ _ => cases hu
  | pair _ _ _ _ _ => cases hu
  | letPair _ _ _ _ _ _ => cases hu
  | @allInst _ _ A' B _ _ _ ih =>
    have h1 := ih hΓ hu
    cases h1 with
    | base => exact absurd rfl (hA_notAll A')
    | all h2 =>
      rw [Ty.openTy_of_lc (h2.lc hA_lc)]
      exact h2
  | @allIntro L Γ _ A' _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    have h1 := ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
      (fun hm ↦ ha (Finset.mem_union_right _ hm)) hΓ hu
    have hlc1 : (A'.openTyRec 0 (.fvar a)).LCAt 0 := h1.lc hA_lc
    have hftv1 : a ∉ (A'.openTyRec 0 (.fvar a)).ftv := by
      change a ∉ (A'.openTy (.fvar a)).ftv
      rw [h1.ftv hA_ftv]; simp
    have heq := openTyRec_eq_self_of_not_mem_ftv' hlc1 hftv1
    rw [Ty.openTy_eq_openTyRec, heq] at h1
    exact .all h1

private theorem ctx_singleton_split {Γ₁ Γ₂ : Ctx} {F : ℕ} {U : Ty}
    (hcat : Γ₁ ++ Γ₂ = [(F, U)]) (h2 : ctxDom Γ₂ = ∅) :
    Γ₁ = [(F, U)] ∧ Γ₂ = [] := by
  cases Γ₂ with
  | nil => simp only [List.append_nil] at hcat; exact ⟨hcat, rfl⟩
  | cons p Δ =>
    exfalso
    have hm : p.1 ∈ ctxDom (p :: Δ) := by rw [ctxDom_cons]; exact Finset.mem_insert_self _ _
    rw [h2] at hm
    simp at hm

private theorem HasType.app_dummyAll {F : ℕ} {U C D : Ty} {s t : Term} {T : Ty}
    (hD_lc : D.LC) (hD_ftv : D.ftv = ∅) (hD_notAll : ∀ X, D ≠ .all X)
    (ht_fv : t.fv = ∅)
    (hs_ty : ∀ T', HasType [(F, U)] s T' → IsDummyAllOf (.arr C D) T')
    (h : HasType [(F, U)] (.app s t) T) :
    IsDummyAllOf D T ∧ HasType [] t C := by
  generalize hΓ : [(F, U)] = Γ at h
  generalize hu : Term.app s t = u at h
  induction h with
  | id _ => cases hu
  | @ex Γ₁ Γ₂ _ _ _ _ _ _ _ _ =>
    have hlen := congrArg List.length hΓ
    simp at hlen
    omega
  | abs _ _ _ _ => cases hu
  | @app Γ₁ Γ₂ s' t' A B hs ht _ _ _ =>
    cases hu
    have hdom₂ : ctxDom Γ₂ = ∅ := by rw [← ht.fv_eq_dom, ht_fv]
    rcases ctx_singleton_split hΓ.symm hdom₂ with ⟨rfl, rfl⟩
    have hcd := hs_ty (.arr A B) hs
    cases hcd with
    | base => exact ⟨.base, ht⟩
  | pair _ _ _ _ _ => cases hu
  | letPair _ _ _ _ _ _ => cases hu
  | @allInst _ _ A' B _ _ _ ih =>
    rcases ih hΓ hu with ⟨h1, htC⟩
    cases h1 with
    | base => exact absurd rfl (hD_notAll A')
    | all h2 =>
      rw [Ty.openTy_of_lc (h2.lc hD_lc)]
      exact ⟨h2, htC⟩
  | @allIntro L Γ _ A' _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    rcases ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
      (fun hm ↦ ha (Finset.mem_union_right _ hm)) hΓ hu with ⟨h1, htC⟩
    have hlc1 : (A'.openTyRec 0 (.fvar a)).LCAt 0 := h1.lc hD_lc
    have hftv1 : a ∉ (A'.openTyRec 0 (.fvar a)).ftv := by
      change a ∉ (A'.openTy (.fvar a)).ftv
      rw [h1.ftv hD_ftv]; simp
    have heq := openTyRec_eq_self_of_not_mem_ftv' hlc1 hftv1
    rw [Ty.openTy_eq_openTyRec, heq] at h1
    exact ⟨.all h1, htC⟩

private theorem HasType.app_arg_of_dummyAll {F : ℕ} {U C D : Ty} {s t : Term} {T : Ty}
    (ht_fv : t.fv = ∅)
    (hs_ty : ∀ T', HasType [(F, U)] s T' → IsDummyAllOf (.arr C D) T')
    (h : HasType [(F, U)] (.app s t) T) :
    HasType [] t C := by
  generalize hΓ : [(F, U)] = Γ at h
  generalize hu : Term.app s t = u at h
  induction h with
  | id _ => cases hu
  | @ex Γ₁ Γ₂ _ _ _ _ _ _ _ _ =>
    have hlen := congrArg List.length hΓ
    simp at hlen
    omega
  | abs _ _ _ _ => cases hu
  | @app Γ₁ Γ₂ s' t' A B hs ht _ _ _ =>
    cases hu
    have hdom₂ : ctxDom Γ₂ = ∅ := by rw [← ht.fv_eq_dom, ht_fv]
    rcases ctx_singleton_split hΓ.symm hdom₂ with ⟨rfl, rfl⟩
    have hcd := hs_ty (.arr A B) hs
    cases hcd with
    | base => exact ht
  | pair _ _ _ _ _ => cases hu
  | letPair _ _ _ _ _ _ => cases hu
  | allInst _ _ _ ih => exact ih hΓ hu
  | @allIntro L Γ _ _ _ ih =>
    let a := freshNat (L ∪ ctxFtv Γ)
    have ha : a ∉ L ∪ ctxFtv Γ := freshNat_not_mem _
    exact ih a (fun hm ↦ ha (Finset.mem_union_left _ hm))
      (fun hm ↦ ha (Finset.mem_union_right _ hm)) hΓ hu

/-- Literal transcription of the paper's `M_{n,i}^{Fun}` formula (`main.tex:437`) at `n = 2, r = 2`,
passing only a single `v_0` followed by `r = 2` copies of `I`:
`fun F h₁ h₂ = (F v₀ I I) (M h₁ h₂)`. -/
@[expose] public def indStepFunLiteral2 (M : Term) : Term :=
  .abs (.abs (.abs
    (.app (.app (.app (.app (.bvar 2) (valComb 2 ⟨0, by decide⟩)) idComb) idComb)
      (.app (.app M (.bvar 1)) (.bvar 0)))))

private theorem perm_subctx_singleton {Γ Γ₁ Γ₂ : Ctx} {F : ℕ} {U : Ty}
    (hp : Γ.Perm (Γ₁ ++ Γ₂)) (hnd : (Γ.map Prod.fst).Nodup)
    (hmem : (F, U) ∈ Γ) (hdom : ctxDom Γ₁ = {F}) :
    Γ₁ = [(F, U)] := by
  have hnd_app : ((Γ₁ ++ Γ₂).map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mp hnd
  rw [List.map_append, List.nodup_append] at hnd_app
  have hnd₁ : (Γ₁.map Prod.fst).Nodup := hnd_app.1
  have hmem_dom : ∀ p ∈ Γ₁, p.1 = F := by
    intro p hp1
    have hm : p.1 ∈ ctxDom Γ₁ := List.mem_toFinset.mpr (List.mem_map_of_mem hp1)
    rw [hdom, Finset.mem_singleton] at hm
    exact hm
  cases Γ₁ with
  | nil =>
    have hm : F ∈ ctxDom ([] : Ctx) := by rw [hdom]; exact Finset.mem_singleton_self F
    simp [ctxDom_nil] at hm
  | cons p Δ =>
    cases Δ with
    | nil =>
      have hpF : p.1 = F := hmem_dom p List.mem_cons_self
      have hp_in_G : p ∈ Γ := hp.symm.subset List.mem_cons_self
      have heq_p : p = (F, U) := by
        rcases p with ⟨x, A⟩
        dsimp only at hpF
        subst x
        have huniq : ∀ (L : Ctx), (L.map Prod.fst).Nodup → (F, A) ∈ L → (F, U) ∈ L → A = U := by
          intro L
          induction L with
          | nil => intro _ h1 _; cases h1
          | cons q L ih =>
            intro hndL h1 h2
            rw [List.map_cons, List.nodup_cons] at hndL
            rcases List.mem_cons.mp h1 with rfl | h1'
            · rcases List.mem_cons.mp h2 with h2eq | h2'
              · exact (Prod.mk.inj h2eq).2.symm
              · exact absurd (List.mem_map_of_mem (f := Prod.fst) h2') hndL.1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact absurd (List.mem_map_of_mem (f := Prod.fst) h1') hndL.1
              · exact ih hndL.2 h1' h2'
        exact congrArg (F, ·) (huniq Γ hnd hp_in_G hmem)
      rw [heq_p]
    | cons q Δ' =>
      exfalso
      rw [List.map_cons, List.nodup_cons] at hnd₁
      have hpF : p.1 = F := hmem_dom p List.mem_cons_self
      have hqF : q.1 = F := hmem_dom q (List.mem_cons_of_mem _ List.mem_cons_self)
      exact hnd₁.1 (by rw [hpF, ← hqF]; exact List.mem_map_of_mem List.mem_cons_self)

/-- **Discrepancy #5 (`main.tex:437`)**: for EVERY term `M`, the literal single-`v_0` formula
`indStepFunLiteral2 M` (`fun F h₁ h₂ = (F v₀ I I) (M h₁ h₂)`) is untypable at
`U_{2,2} -> U_{2,2}`. -/
public theorem indStepFunLiteral2_not_typable (M : Term) :
    ¬ HasType [] (indStepFunLiteral2 M) (.arr (Ty.arrowType 2 2) (Ty.arrowType 2 2)) := by
  intro hty
  rcases HasType.inv_abs_arr hty with ⟨L₁, h1⟩
  let F := freshNat L₁
  have hF : F ∉ L₁ := freshNat_not_mem L₁
  have hty1 : HasType [(F, Ty.arrowType 2 2)]
      (.abs (.abs (.app (.app (.app (.app (.fvar F) (valComb 2 ⟨0, by decide⟩)) idComb) idComb)
        (.app (.app (M.openTmRec 2 (.fvar F)) (.bvar 1)) (.bvar 0)))))
      (.arr (Ty.baseType 2) (.arr (Ty.baseType 2) (Ty.baseType 2))) := by
    have h := h1 F hF
    simpa [Term.openTmRec_of_lc (lc_valComb 2 _), Term.openTmRec_of_lc lc_idComb] using h
  rcases HasType.inv_abs_arr hty1 with ⟨L₂, h2⟩
  let h₁ := freshNat (insert F L₂)
  have hh₁_ne : h₁ ≠ F := by
    intro heq
    have hm : h₁ ∈ insert F L₂ := by rw [heq]; exact Finset.mem_insert_self F L₂
    exact freshNat_not_mem (insert F L₂) hm
  have hh₁_L : h₁ ∉ L₂ := fun hm ↦
    freshNat_not_mem (insert F L₂) (Finset.mem_insert_of_mem hm)
  have hty2 : HasType [(h₁, Ty.baseType 2), (F, Ty.arrowType 2 2)]
      (.abs (.app (.app (.app (.app (.fvar F) (valComb 2 ⟨0, by decide⟩)) idComb) idComb)
        (.app (.app ((M.openTmRec 2 (.fvar F)).openTmRec 1 (.fvar h₁)) (.fvar h₁)) (.bvar 0))))
      (.arr (Ty.baseType 2) (Ty.baseType 2)) := by
    have h := h2 h₁ hh₁_L
    simpa [Term.openTmRec_of_lc (lc_valComb 2 _), Term.openTmRec_of_lc lc_idComb] using h
  rcases HasType.inv_abs_arr hty2 with ⟨L₃, h3⟩
  let h₂ := freshNat (insert h₁ (insert F L₃))
  have hh₂_ne₁ : h₂ ≠ h₁ := by
    intro heq
    have hm : h₂ ∈ insert h₁ (insert F L₃) := by rw [heq]; exact Finset.mem_insert_self h₁ _
    exact freshNat_not_mem (insert h₁ (insert F L₃)) hm
  have hh₂_neF : h₂ ≠ F := by
    intro heq
    have hm : h₂ ∈ insert h₁ (insert F L₃) := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self F L₃)
    exact freshNat_not_mem (insert h₁ (insert F L₃)) hm
  have hh₂_L : h₂ ∉ L₃ := fun hm ↦
    freshNat_not_mem (insert h₁ (insert F L₃))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hty3 : HasType [(h₂, Ty.baseType 2), (h₁, Ty.baseType 2), (F, Ty.arrowType 2 2)]
      (.app (.app (.app (.app (.fvar F) (valComb 2 ⟨0, by decide⟩)) idComb) idComb)
        (.app (.app (((M.openTmRec 2 (.fvar F)).openTmRec 1 (.fvar h₁)).openTmRec 0 (.fvar h₂))
          (.fvar h₁)) (.fvar h₂)))
      (Ty.baseType 2) := by
    have h := h3 h₂ hh₂_L
    simpa [Term.openTm_eq_openTmRec, Term.openTmRec_of_lc (lc_valComb 2 _),
      Term.openTmRec_of_lc lc_idComb] using h
  rcases hty3.inv_app_left with ⟨Γ₁, Γ₂, _, _, hp1, hs1, _⟩
  have hnd3 : (([(h₂, Ty.baseType 2), (h₁, Ty.baseType 2), (F, Ty.arrowType 2 2)] : Ctx).map
      Prod.fst).Nodup := by
    simp [hh₂_ne₁, hh₂_neF, hh₁_ne]
  have hdom1 : ctxDom Γ₁ = {F} := by
    rw [← hs1.fv_eq_dom]
    simp [fv_valComb, fv_idComb]
  have hΓ₁_eq : Γ₁ = [(F, Ty.arrowType 2 2)] :=
    perm_subctx_singleton hp1 hnd3 (by simp) hdom1
  rw [hΓ₁_eq] at hs1
  rcases hs1.inv_app_left with ⟨Γ₁', Γ₂', _, _, hp2, hs2, _⟩
  have hdom2 : ctxDom Γ₁' = {F} := by
    rw [← hs2.fv_eq_dom]
    simp [fv_valComb, fv_idComb]
  have hΓ₁'_eq : Γ₁' = [(F, Ty.arrowType 2 2)] :=
    perm_subctx_singleton hp2 (by simp) List.mem_cons_self hdom2
  rw [hΓ₁'_eq] at hs2
  have hlcT2 : (Ty.baseType 2).LC := Ty.lc_baseType 2
  have hftvT2 : (Ty.baseType 2).ftv = ∅ := Ty.ftv_baseType 2
  have hU22_lc : (Ty.arrowType 2 2).LC := Ty.lc_arrowType 2 2
  have hU22_ftv : (Ty.arrowType 2 2).ftv = ∅ := Ty.ftv_arrowType 2 2
  have hF_ty : ∀ T', HasType [(F, Ty.arrowType 2 2)] (.fvar F) T' →
      IsDummyAllOf (.arr (Ty.baseType 2) (.arr (Ty.baseType 2) (Ty.baseType 2))) T' :=
    fun _ h ↦ h.fvar_dummyAll hU22_lc hU22_ftv (fun _ heq ↦ by cases heq)
  have hFv0_ty : ∀ T', HasType [(F, Ty.arrowType 2 2)] (.app (.fvar F) (valComb 2 ⟨0, by decide⟩))
      T' → IsDummyAllOf (.arr (Ty.baseType 2) (Ty.baseType 2)) T' := by
    intro T' h
    exact (h.app_dummyAll (D := .arr (Ty.baseType 2) (Ty.baseType 2)) ⟨hlcT2, hlcT2⟩
      (by simp [hftvT2]) (fun _ heq ↦ by cases heq) (fv_valComb 2 _) hF_ty).1
  have hId_T2 : HasType [] idComb (Ty.baseType 2) :=
    hs2.app_arg_of_dummyAll fv_idComb hFv0_ty
  exact idComb_not_baseType_two hId_T2

/-! ### Repaired `indStepFunComb` (`M_{n,i}^{Fun}`) and `indStepComb` (`main.tex:432-446`) -/

/-- Body of the repaired inductive-step wrapper `indStepFunComb n r M`:
`(F v₀ ... v₀ I ... I) (M h₁ ... hₙ)` with `F = .bvar n` and `h_{k+1} = .bvar (n - 1 - k)`. -/
@[expose] public def indStepFunBody (n r : ℕ) [NeZero r] (M : Term) : Term :=
  .app
    (Term.appList
      (Term.appList (.bvar n)
        (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (List.replicate r idComb))
    (Term.appList M ((List.finRange n).map fun k ↦ .bvar (n - 1 - k.val)))

/-- Repaired inductive-step wrapper `M_{n,i}^{Fun}` (`main.tex:435-438`) of type
`U_{n, r} -> U_{n, r}`:
`fun F h₁ ... hₙ = (F v₀ ... v₀ I ... I) (M h₁ ... hₙ)`,
supplying `n` copies of `v₀` (instead of a single `v₀`) so that `F v₀ ... v₀` has type `T_r`. -/
@[expose] public def indStepFunComb (n r : ℕ) [NeZero r] (M : Term) : Term :=
  Term.absN (n + 1) (indStepFunBody n r M)

/-- `indStepFunComb n r M` is pure lambda whenever `M` is pure lambda. -/
public theorem isPureLambda_indStepFunComb (n r : ℕ) [NeZero r] {M : Term}
    (hM : M.IsPureLambda) : (indStepFunComb n r M).IsPureLambda := by
  refine Term.isPureLambda_absN ⟨Term.isPureLambda_appList
    (Term.isPureLambda_appList trivial ?_) ?_, Term.isPureLambda_appList hM ?_⟩
  · intro s hs; rw [(List.mem_replicate.mp hs).2]; exact isPureLambda_valComb r _
  · intro s hs; rw [(List.mem_replicate.mp hs).2]; trivial
  · intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial

private theorem lcAt_indStepFunBody (n r : ℕ) [NeZero r] {M : Term} (hM : M.LC) :
    (indStepFunBody n r M).LCAt (n + 1) := by
  refine ⟨lcAt_appList (lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) ?_) ?_,
    lcAt_appList (Term.lcAt_mono hM (Nat.zero_le _)) ?_⟩
  · intro s hs; rw [(List.mem_replicate.mp hs).2]
    exact Term.lcAt_mono (lc_valComb r _) (Nat.zero_le _)
  · intro s hs; rw [(List.mem_replicate.mp hs).2]
    exact Term.lcAt_mono lc_idComb (Nat.zero_le _)
  · intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨k, _, rfl⟩
    exact Term.lcAt_bvar_of_lt (by omega)

/-- `indStepFunComb n r M` is locally closed whenever `M` is locally closed. -/
public theorem lc_indStepFunComb (n r : ℕ) [NeZero r] {M : Term} (hM : M.LC) :
    (indStepFunComb n r M).LC := by
  apply lcAt_absN
  rw [Nat.zero_add]
  exact lcAt_indStepFunBody n r hM

private theorem openListDesc_replicate_lc (ss : List Term) (m : ℕ) {t : Term} (ht : t.LC) :
    (List.replicate m t).map (openListDesc ss) = List.replicate m t := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, openListDesc_of_lc ss ht, ih]

private theorem openListDesc_indStepFunBody (n r : ℕ) [NeZero r] {M F : Term} {args : List Term}
    (hM : M.LC) (hF : F.LC) (hargs : ∀ s ∈ args, s.LC) (hlen : args.length = n) :
    openListDesc (F :: args) (indStepFunBody n r M) =
      .app
        (Term.appList
          (Term.appList F (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
          (List.replicate r idComb))
        (Term.appList M args) := by
  have hss_lc : ∀ s ∈ F :: args, s.LC := by
    intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
    · exact hF
    · exact hargs s hs'
  simp only [indStepFunBody, openListDesc_app, openListDesc_appList,
    openListDesc_replicate_lc _ _ (lc_valComb r _),
    openListDesc_replicate_lc _ _ lc_idComb,
    openListDesc_of_lc _ hM, List.map_map]
  have hF_open : openListDesc (F :: args) (.bvar n) = F := by
    rw [openListDesc_bvar_lt hss_lc (by simp [hlen])]
    simp [hlen]
  rw [hF_open]
  congr 2
  apply List.ext_getElem (by simp [hlen])
  intro k hk₁ hk₂
  simp only [List.length_map, List.length_finRange] at hk₁
  simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, Fin.val_cast]
  rw [openListDesc_bvar_lt hss_lc (by simp [hlen]; omega)]
  have hsub : (F :: args).length - 1 - (n - 1 - k) = k + 1 := by simp [hlen]; omega
  simp only [hsub, List.getElem_cons_succ]

private theorem arrowType_eq_arrowList (m r : ℕ) :
    Ty.arrowType m r = arrowList (List.replicate m (Ty.baseType r)) (Ty.baseType r) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Ty.arrowType_succ, List.replicate_succ, arrowList_cons, ih]

private theorem zip_replicate_eq' {α β : Type*} (l : List α) (b : β) :
    l.zip (List.replicate l.length b) = l.map fun a ↦ (a, b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

/-- Typing for `indStepFunComb n r M` (`main.tex:432`): if `⊢ M : U_{n, r}`, then
`⊢ indStepFunComb n r M : U_{n, r} -> U_{n, r}`. -/
public theorem hasType_indStepFunComb (n r : ℕ) [NeZero r] {M : Term}
    (hM : HasType [] M (Ty.arrowType n r)) :
    HasType [] (indStepFunComb n r M) (.arr (Ty.arrowType n r) (Ty.arrowType n r)) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcU : (Ty.arrowType n r).LC := by
    have hiter : ∀ k, (Ty.iterArr k (Ty.baseType r) (Ty.baseType r)).LC := by
      intro k; induction k with
      | zero => exact hlcT
      | succ k ih => exact ⟨hlcT, ih⟩
    exact hiter n
  have hty_eq : Ty.arr (Ty.arrowType n r) (Ty.arrowType n r) =
      arrowList (Ty.arrowType n r :: List.replicate n (Ty.baseType r)) (Ty.baseType r) := by
    rw [arrowType_eq_arrowList n r]; rfl
  rw [hty_eq]
  have hlen_ty : (Ty.arrowType n r :: List.replicate n (Ty.baseType r)).length = n + 1 := by simp
  have habs_eq : indStepFunComb n r M =
      Term.absN (Ty.arrowType n r :: List.replicate n (Ty.baseType r)).length
        (indStepFunBody n r M) := by
    rw [indStepFunComb, hlen_ty]
  rw [habs_eq]
  refine hasTypeGen_absN ∅ _ ?_ ?_
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact hlcU
    · exact (List.mem_replicate.mp hA').2 ▸ hlcT
  · intro xs hxs_len hnd _
    rw [hlen_ty] at hxs_len
    cases xs with
    | nil => simp at hxs_len
    | cons F hs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxs_len
      rw [List.nodup_cons] at hnd
      have hhs_lc : ∀ s ∈ hs.map Term.fvar, s.LC := by
        intro s hsm; simp only [List.mem_map] at hsm; rcases hsm with ⟨_, _, rfl⟩; trivial
      have hopen : openListDesc ((F :: hs).map Term.fvar) (indStepFunBody n r M) =
          .app
            (Term.appList
              (Term.appList (.fvar F)
                (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
              (List.replicate r idComb))
            (Term.appList M (hs.map Term.fvar)) := by
        simpa only [List.map_cons] using
          openListDesc_indStepFunBody n r hM.lc_term (F := .fvar F) trivial hhs_lc
            (by simp [hxs_len])
      rw [hopen]
      -- Left side: `[(F, U_{n,r})] ⊢ (F v_0 ... v_0) I ... I : T_r -> T_r`.
      have hF_v0 : HasType [(F, Ty.arrowType n r)]
          (Term.appList (.fvar F)
            (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
          (Ty.baseType r) := by
        have hF_id : HasType [(F, Ty.arrowType n r)] (.fvar F)
            (Ty.iterArr (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).length
              (Ty.baseType r) (Ty.baseType r)) := by
          rw [List.length_replicate]
          exact HasTypeGen.id (mono := false) (x := F) hlcU
        refine hasTypeGen_appList_closed hF_id ?_
        intro s hsm; rw [(List.mem_replicate.mp hsm).2]; exact hasType_valComb r _
      have hF_inst : HasType [(F, Ty.arrowType n r)]
          (Term.appList (.fvar F)
            (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
          (Ty.iterArr (List.replicate r idComb).length
            (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
        simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
          HasTypeGen.allInst hF_v0 (B := Ty.baseType r) hlcT (by simp)
      have hF_ids : HasType [(F, Ty.arrowType n r)]
          (Term.appList
            (Term.appList (.fvar F)
              (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
            (List.replicate r idComb))
          (.arr (Ty.baseType r) (Ty.baseType r)) := by
        refine hasTypeGen_appList_closed hF_inst ?_
        intro s hsm; rw [(List.mem_replicate.mp hsm).2]; exact hasType_idComb_inst hlcT
      -- Right side: `hs.map (·, T_r) ⊢ M h_1 ... h_n : T_r`.
      have hM_hs : ∀ (vs : List ℕ) (Γ₀ : Ctx) (t₀ : Term),
          HasType Γ₀ t₀ (Ty.iterArr vs.length (Ty.baseType r) (Ty.baseType r)) →
          vs.Nodup → (∀ v ∈ vs, v ∉ ctxDom Γ₀) →
          HasType (Γ₀ ++ vs.map fun v ↦ (v, Ty.baseType r))
            (Term.appList t₀ (vs.map Term.fvar)) (Ty.baseType r) := by
        intro vs
        induction vs with
        | nil => intro Γ₀ t₀ ht₀ _ _; simpa using ht₀
        | cons v vs ih =>
          intro Γ₀ t₀ ht₀ hnd_v hdisj_v
          rw [List.nodup_cons] at hnd_v
          have hdisj1 : Disjoint (ctxDom Γ₀) (ctxDom [(v, Ty.baseType r)]) := by
            simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_right,
              Finset.disjoint_empty_right, and_true]
            exact hdisj_v v List.mem_cons_self
          have ht₁ := HasTypeGen.app ht₀ (HasTypeGen.id (x := v) hlcT) hdisj1
          have hdisj' : ∀ w ∈ vs, w ∉ ctxDom (Γ₀ ++ [(v, Ty.baseType r)]) := by
            intro w hw hm
            simp only [ctxDom_append, ctxDom_cons, ctxDom_nil, Finset.mem_union, Finset.mem_insert,
              Finset.notMem_empty, or_false] at hm
            rcases hm with hG | heq
            · exact hdisj_v w (List.mem_cons_of_mem _ hw) hG
            · exact hnd_v.1 (heq ▸ hw)
          simpa [List.append_assoc] using
            ih (Γ₀ ++ [(v, Ty.baseType r)]) (.app t₀ (.fvar v)) ht₁ hnd_v.2 hdisj'
      have hM_app : HasType (hs.map fun v ↦ (v, Ty.baseType r))
          (Term.appList M (hs.map Term.fvar)) (Ty.baseType r) := by
        have hM' : HasType [] M (Ty.iterArr hs.length (Ty.baseType r) (Ty.baseType r)) := by
          rw [hxs_len]; exact hM
        simpa using hM_hs hs [] M hM' hnd.2 (by simp)
      have hdisj_all : Disjoint (ctxDom [(F, Ty.arrowType n r)])
          (ctxDom (hs.map fun v ↦ (v, Ty.baseType r))) := by
        simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_left,
          Finset.disjoint_empty_left, and_true, ctxDom_map_pair, List.mem_toFinset]
        exact hnd.1
      have hder := HasTypeGen.app hF_ids hM_app hdisj_all
      have hzip : (F :: hs).zip (Ty.arrowType n r :: List.replicate n (Ty.baseType r)) =
          (F, Ty.arrowType n r) :: hs.map fun v ↦ (v, Ty.baseType r) := by
        simp only [List.zip_cons_cons, ← hxs_len, zip_replicate_eq']
      rw [hzip, List.append_nil]
      exact hder.perm (List.reverse_perm _).symm

private theorem indStepFunComb_open_beta1 (n r : ℕ) [NeZero r] {M F : Term}
    (hM : M.LC) (hF : F.LC) (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (.app (indStepFunComb n r M) F) (valArgs xs))
      (.app
        (Term.appList
          (Term.appList F (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
          (List.replicate r idComb))
        (Term.appList M (valArgs xs))) := by
  have hlen : (F :: valArgs xs).length = n + 1 := by simp [length_valArgs]
  have hargs_lc : ∀ s ∈ F :: valArgs xs, s.LC := by
    intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
    · exact hF
    · exact lc_valArgs xs s hs'
  have h1 := (absN_appList_steps hlen (lcAt_indStepFunBody n r hM) hargs_lc).reflTransGen
  rwa [openListDesc_indStepFunBody n r hM hF (lc_valArgs xs) (length_valArgs xs)] at h1

/-- `StepBeta1` reduction of `indStepFunComb n r M`: whenever `F v₀ ... v₀ ⟶*_{β₁} v_c`,
`indStepFunComb n r M F v_{xs 0} ... v_{xs (n-1)} ⟶*_{β₁} M v_{xs 0} ... v_{xs (n-1)}`. -/
public theorem indStepFunComb_beta1 (n r : ℕ) [NeZero r] {M F : Term} {c : Fin r}
    (hM : M.LC) (hF : F.LC)
    (hF0 : Relation.ReflTransGen StepBeta1
      (Term.appList F (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (valComb r c))
    (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (.app (indStepFunComb n r M) F) (valArgs xs))
      (Term.appList M (valArgs xs)) := by
  have hids_lc : ∀ s ∈ List.replicate r idComb, s.LC := by
    intro s hs; rw [(List.mem_replicate.mp hs).2]; exact lc_idComb
  have h1 := indStepFunComb_open_beta1 n r hM hF xs
  have h2 := ReflTransGen.cong_appL (beta1_appList_left (List.replicate r idComb) hids_lc hF0)
    (lc_appList hM (lc_valArgs xs))
  have h3 := (valComb_id_steps r c (lc_appList hM (lc_valArgs xs))).reflTransGen
  exact h1.trans (h2.trans h3)

/-- `StepBeta` version of `indStepFunComb_beta1`, allowing `F` to use `β₂` (for hybrid composition
over circuit-style combinators). -/
public theorem indStepFunComb_beta (n r : ℕ) [NeZero r] {M F : Term} {c : Fin r}
    (hM : M.LC) (hF : F.LC)
    (hF0 : Relation.ReflTransGen StepBeta
      (Term.appList F (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (valComb r c))
    (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta
      (Term.appList (.app (indStepFunComb n r M) F) (valArgs xs))
      (Term.appList M (valArgs xs)) := by
  have hids_lc : ∀ s ∈ List.replicate r idComb, s.LC := by
    intro s hs; rw [(List.mem_replicate.mp hs).2]; exact lc_idComb
  have h1 := ReflTransGen.beta_of_beta1 (indStepFunComb_open_beta1 n r hM hF xs)
  have h2 := ReflTransGen.cong_appL (beta_appList_left (List.replicate r idComb) hids_lc hF0)
    (lc_appList hM (lc_valArgs xs))
  have h3 := ReflTransGen.beta_of_beta1
    (valComb_id_steps r c (lc_appList hM (lc_valArgs xs))).reflTransGen
  exact h1.trans (h2.trans h3)

private theorem valArgs_zero_eq_replicate (n r : ℕ) [NeZero r] :
    valArgs (fun _ : Fin n ↦ (⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ : Fin r)) =
      List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
  apply List.ext_getElem (by simp [valArgs_eq_map_finRange])
  intro k _ _; simp [valArgs_eq_map_finRange]

private theorem lc_composeChain' {fs : List Term} {x : Term} (hfs : ∀ f ∈ fs, f.LC) (hx : x.LC) :
    (composeChain fs x).LC := by
  induction fs with
  | nil => exact hx
  | cons f fs ih =>
    exact ⟨hfs f List.mem_cons_self, ih fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)⟩

private theorem composeChain_indStepFunComb_zero_beta1 (n r : ℕ) [NeZero r] :
    ∀ (Ms : List Term), (∀ M ∈ Ms, M.LC) →
      (∀ M ∈ Ms, ∃ c : Fin r, Relation.ReflTransGen StepBeta1
        (Term.appList M (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (valComb r c)) →
      ∃ c : Fin r, Relation.ReflTransGen StepBeta1
        (Term.appList
          (composeChain (Ms.map (indStepFunComb n r))
            (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (valComb r c)
  | [], _, _ => by
    refine ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩, ?_⟩
    rw [← valArgs_zero_eq_replicate n r]
    exact constNComb_beta1 r n _ _
  | M :: Ms, hlc, hev => by
    have hM_lc : M.LC := hlc M List.mem_cons_self
    have hMs_lc : ∀ N ∈ Ms, N.LC := fun N hN ↦ hlc N (List.mem_cons_of_mem _ hN)
    rcases composeChain_indStepFunComb_zero_beta1 n r Ms hMs_lc
      (fun N hN ↦ hev N (List.mem_cons_of_mem _ hN)) with ⟨cTail, hTail⟩
    rcases hev M List.mem_cons_self with ⟨cM, hM0⟩
    have hF_lc : (composeChain (Ms.map (indStepFunComb n r))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).LC :=
      lc_composeChain' (fun s hs ↦ by
        simp only [List.mem_map] at hs; rcases hs with ⟨N, hN, rfl⟩
        exact lc_indStepFunComb n r (hMs_lc N hN)) (lc_constNComb r n _)
    refine ⟨cM, ?_⟩
    rw [← valArgs_zero_eq_replicate n r]
    exact (indStepFunComb_beta1 n r hM_lc hF_lc hTail _).trans (by
      rw [valArgs_zero_eq_replicate n r]; exact hM0)

private theorem composeChain_indStepFunComb_zero_beta (n r : ℕ) [NeZero r] :
    ∀ (Ms : List Term), (∀ M ∈ Ms, M.LC) →
      (∀ M ∈ Ms, ∃ c : Fin r, Relation.ReflTransGen StepBeta
        (Term.appList M (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (valComb r c)) →
      ∃ c : Fin r, Relation.ReflTransGen StepBeta
        (Term.appList
          (composeChain (Ms.map (indStepFunComb n r))
            (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))
          (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (valComb r c)
  | [], _, _ => by
    refine ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩, ?_⟩
    rw [← valArgs_zero_eq_replicate n r]
    exact ReflTransGen.beta_of_beta1 (constNComb_beta1 r n _ _)
  | M :: Ms, hlc, hev => by
    have hM_lc : M.LC := hlc M List.mem_cons_self
    have hMs_lc : ∀ N ∈ Ms, N.LC := fun N hN ↦ hlc N (List.mem_cons_of_mem _ hN)
    rcases composeChain_indStepFunComb_zero_beta n r Ms hMs_lc
      (fun N hN ↦ hev N (List.mem_cons_of_mem _ hN)) with ⟨cTail, hTail⟩
    rcases hev M List.mem_cons_self with ⟨cM, hM0⟩
    have hF_lc : (composeChain (Ms.map (indStepFunComb n r))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).LC :=
      lc_composeChain' (fun s hs ↦ by
        simp only [List.mem_map] at hs; rcases hs with ⟨N, hN, rfl⟩
        exact lc_indStepFunComb n r (hMs_lc N hN)) (lc_constNComb r n _)
    refine ⟨cM, ?_⟩
    rw [← valArgs_zero_eq_replicate n r]
    exact (indStepFunComb_beta n r hM_lc hF_lc hTail _).trans (by
      rw [valArgs_zero_eq_replicate n r]; exact hM0)

/-- Inductive step combinator `M_{n+1, f}` (`main.tex:443-445`) combining `r` given `n`-variable
combinators `sub : Fin r → Term` into a single `(n+1)`-variable combinator of type `U_{n+1, r}`:
`fun h = h (sub_{r-1})^{Fun} ... (sub_0)^{Fun} const_{n, 0}`. -/
@[expose] public def indStepComb (n r : ℕ) [NeZero r] (sub : Fin r → Term) : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun j ↦ indStepFunComb n r (sub j)))
    (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))

/-- `indStepComb n r sub` is pure lambda whenever every `sub j` is pure lambda. -/
public theorem isPureLambda_indStepComb (n r : ℕ) [NeZero r] {sub : Fin r → Term}
    (hsub : ∀ j, (sub j).IsPureLambda) : (indStepComb n r sub).IsPureLambda := by
  refine ⟨Term.isPureLambda_appList trivial ?_, isPureLambda_constNComb r n _⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨j, _, rfl⟩
  exact isPureLambda_indStepFunComb n r (hsub j)

/-- `indStepComb n r sub` is locally closed whenever every `sub j` is locally closed. -/
public theorem lc_indStepComb (n r : ℕ) [NeZero r] {sub : Fin r → Term}
    (hsub : ∀ j, (sub j).LC) : (indStepComb n r sub).LC := by
  refine ⟨lcAt_appList Nat.zero_lt_one ?_,
    Term.lcAt_mono (lc_constNComb r n _) (Nat.zero_le 1)⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨j, _, rfl⟩
  exact Term.lcAt_mono (lc_indStepFunComb n r (hsub j)) (Nat.zero_le 1)

/-- Typing for `indStepComb n r sub` (`main.tex:441`): if every `sub j` has type `U_{n, r}`,
then `indStepComb n r sub` has type `U_{n+1, r}`. -/
public theorem hasType_indStepComb (n r : ℕ) [NeZero r] {sub : Fin r → Term}
    (hsub : ∀ j, HasType [] (sub j) (Ty.arrowType n r)) :
    HasType [] (indStepComb n r sub) (Ty.arrowType (n + 1) r) := by
  have hlcU : (Ty.arrowType n r).LC := by
    have hiter : ∀ k, (Ty.iterArr k (Ty.baseType r) (Ty.baseType r)).LC := by
      intro k; induction k with
      | zero => exact Ty.lc_baseType r
      | succ k ih => exact ⟨Ty.lc_baseType r, ih⟩
    exact hiter n
  refine HasTypeGen.abs ∅ (Ty.lc_baseType r) fun h _ ↦ ?_
  have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun j ↦ indStepFunComb n r (sub j)))
      (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).openTm (.fvar h) =
      .app (Term.appList (.fvar h) (descArgs fun j ↦ indStepFunComb n r (sub j)))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
    simp [Term.openTm_appList, Term.openTm_of_lc (lc_constNComb r n _),
      map_openTm_descArgs_of_lc (fun j ↦ lc_indStepFunComb n r (hsub j).lc_term)]
  rw [hopen]
  have hh : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (Ty.arrowType n r) (Ty.arrowType n r))
        (.arr (Ty.arrowType n r) (Ty.arrowType n r))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) (Ty.lc_baseType r)
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := Ty.arrowType n r) hlcU (by simp)
  have happ : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun j ↦ indStepFunComb n r (sub j)))
      (.arr (Ty.arrowType n r) (Ty.arrowType n r)) := by
    refine hasTypeGen_appList_closed (A := .arr (Ty.arrowType n r) (Ty.arrowType n r))
      (args := descArgs fun j ↦ indStepFunComb n r (sub j)) (by simpa using hh) ?_
    intro s hs
    simp only [descArgs_eq_reverse_map, List.mem_map] at hs
    rcases hs with ⟨j, _, rfl⟩
    exact hasType_indStepFunComb n r (hsub j)
  exact HasTypeGen.app_closed_r happ (hasType_constNComb r n _)

/-- `StepBeta1` reduction of `indStepComb n r sub`: selects `sub j` and evaluates it on `xs`. -/
public theorem indStepComb_beta1 (n r : ℕ) [NeZero r] {sub : Fin r → Term}
    (hsub_lc : ∀ j, (sub j).LC)
    (hsub0 : ∀ j, ∃ c : Fin r, Relation.ReflTransGen StepBeta1
      (Term.appList (sub j) (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (valComb r c))
    (j : Fin r) (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (indStepComb n r sub) (valComb r j :: valArgs xs))
      (Term.appList (sub j) (valArgs xs)) := by
  have h1 : StepBeta1 (.app (indStepComb n r sub) (valComb r j))
      (.app (Term.appList (valComb r j) (descArgs fun k ↦ indStepFunComb n r (sub k)))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
    have hhead := CongClosure.head
      (Beta1Head.beta1 (lc_indStepComb n r hsub_lc) (lc_valComb r j))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ indStepFunComb n r (sub k)))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).openTm (valComb r j) =
        .app (Term.appList (valComb r j) (descArgs fun k ↦ indStepFunComb n r (sub k)))
          (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
      simp [Term.openTm_appList, Term.openTm_of_lc (lc_constNComb r n _),
        map_openTm_descArgs_of_lc (fun k ↦ lc_indStepFunComb n r (hsub_lc k))]
    rw [hopen] at hhead; exact hhead
  have h2 := (valComb_apply_steps r j (fun k ↦ indStepFunComb n r (sub k))
    (fun k ↦ lc_indStepFunComb n r (hsub_lc k))
    (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
    (lc_constNComb r n _)).reflTransGen
  have hhead_step : Relation.ReflTransGen StepBeta1
      (.app (indStepComb n r sub) (valComb r j))
      (composeChain ((List.finRange r).map fun k ↦ indStepFunComb n r (sub (finAddMod j k)))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) :=
    (Relation.ReflTransGen.single h1).trans h2
  have hlift := beta1_appList_left (valArgs xs) (lc_valArgs xs) hhead_step
  have hfin : (List.finRange r).map (fun k ↦ sub (finAddMod j k)) =
      sub j :: ((List.finRange r).tail.map fun k ↦ sub (finAddMod j k)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2; ext; simp [finAddMod_val, Nat.mod_eq_of_lt j.isLt]
  have hmap : ((List.finRange r).map fun k ↦ indStepFunComb n r (sub (finAddMod j k))) =
      indStepFunComb n r (sub j) ::
        (((List.finRange r).tail.map fun k ↦ sub (finAddMod j k)).map (indStepFunComb n r)) := by
    have hcomp : ((List.finRange r).map fun k ↦ indStepFunComb n r (sub (finAddMod j k))) =
        ((List.finRange r).map fun k ↦ sub (finAddMod j k)).map (indStepFunComb n r) := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp, hfin, List.map_cons]
  rw [hmap] at hlift
  let tailMs := (List.finRange r).tail.map fun k ↦ sub (finAddMod j k)
  have htail_lc : ∀ M ∈ tailMs, M.LC := by
    intro M hM; simp only [tailMs, List.mem_map] at hM; rcases hM with ⟨k, _, rfl⟩; exact hsub_lc _
  have htail_ev : ∀ M ∈ tailMs, ∃ c : Fin r, Relation.ReflTransGen StepBeta1
      (Term.appList M (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (valComb r c) := by
    intro M hM; simp only [tailMs, List.mem_map] at hM; rcases hM with ⟨k, _, rfl⟩; exact hsub0 _
  rcases composeChain_indStepFunComb_zero_beta1 n r tailMs htail_lc htail_ev with ⟨cTail, hTail⟩
  have hF_lc : (composeChain (tailMs.map (indStepFunComb n r))
      (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).LC :=
    lc_composeChain' (fun s hs ↦ by
      simp only [List.mem_map] at hs; rcases hs with ⟨M, hM, rfl⟩
      exact lc_indStepFunComb n r (htail_lc M hM)) (lc_constNComb r n _)
  exact hlift.trans (indStepFunComb_beta1 n r (hsub_lc j) hF_lc hTail xs)

/-- `StepBeta` version of `indStepComb_beta1` (used for hybrid inductive-over-circuit
composition). -/
public theorem indStepComb_beta (n r : ℕ) [NeZero r] {sub : Fin r → Term}
    (hsub_lc : ∀ j, (sub j).LC)
    (hsub0 : ∀ j, ∃ c : Fin r, Relation.ReflTransGen StepBeta
      (Term.appList (sub j) (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (valComb r c))
    (j : Fin r) (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta
      (Term.appList (indStepComb n r sub) (valComb r j :: valArgs xs))
      (Term.appList (sub j) (valArgs xs)) := by
  have h1 : StepBeta1 (.app (indStepComb n r sub) (valComb r j))
      (.app (Term.appList (valComb r j) (descArgs fun k ↦ indStepFunComb n r (sub k)))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
    have hhead := CongClosure.head
      (Beta1Head.beta1 (lc_indStepComb n r hsub_lc) (lc_valComb r j))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ indStepFunComb n r (sub k)))
        (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).openTm (valComb r j) =
        .app (Term.appList (valComb r j) (descArgs fun k ↦ indStepFunComb n r (sub k)))
          (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
      simp [Term.openTm_appList, Term.openTm_of_lc (lc_constNComb r n _),
        map_openTm_descArgs_of_lc (fun k ↦ lc_indStepFunComb n r (hsub_lc k))]
    rw [hopen] at hhead; exact hhead
  have h2 := (valComb_apply_steps r j (fun k ↦ indStepFunComb n r (sub k))
    (fun k ↦ lc_indStepFunComb n r (hsub_lc k))
    (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)
    (lc_constNComb r n _)).reflTransGen
  have hlift := ReflTransGen.beta_of_beta1
    (beta1_appList_left (valArgs xs) (lc_valArgs xs) ((Relation.ReflTransGen.single h1).trans h2))
  have hfin : (List.finRange r).map (fun k ↦ sub (finAddMod j k)) =
      sub j :: ((List.finRange r).tail.map fun k ↦ sub (finAddMod j k)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2; ext; simp [finAddMod_val, Nat.mod_eq_of_lt j.isLt]
  have hmap : ((List.finRange r).map fun k ↦ indStepFunComb n r (sub (finAddMod j k))) =
      indStepFunComb n r (sub j) ::
        (((List.finRange r).tail.map fun k ↦ sub (finAddMod j k)).map (indStepFunComb n r)) := by
    have hcomp : ((List.finRange r).map fun k ↦ indStepFunComb n r (sub (finAddMod j k))) =
        ((List.finRange r).map fun k ↦ sub (finAddMod j k)).map (indStepFunComb n r) := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp, hfin, List.map_cons]
  rw [hmap] at hlift
  let tailMs := (List.finRange r).tail.map fun k ↦ sub (finAddMod j k)
  have htail_lc : ∀ M ∈ tailMs, M.LC := by
    intro M hM; simp only [tailMs, List.mem_map] at hM; rcases hM with ⟨k, _, rfl⟩; exact hsub_lc _
  have htail_ev : ∀ M ∈ tailMs, ∃ c : Fin r, Relation.ReflTransGen StepBeta
      (Term.appList M (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (valComb r c) := by
    intro M hM; simp only [tailMs, List.mem_map] at hM; rcases hM with ⟨k, _, rfl⟩; exact hsub0 _
  rcases composeChain_indStepFunComb_zero_beta n r tailMs htail_lc htail_ev with ⟨cTail, hTail⟩
  have hF_lc : (composeChain (tailMs.map (indStepFunComb n r))
      (constNComb r n ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).LC :=
    lc_composeChain' (fun s hs ↦ by
      simp only [List.mem_map] at hs; rcases hs with ⟨M, hM, rfl⟩
      exact lc_indStepFunComb n r (htail_lc M hM)) (lc_constNComb r n _)
  exact hlift.trans (indStepFunComb_beta n r (hsub_lc j) hF_lc hTail xs)

/-! ### Main Theorem 3: `copy`-free inductive construction (`main.tex:420-446`) -/

/-- Main Theorem 3 combinator (Section 3.4, `main.tex:420-446`): inductively constructed,
pair-free (`copy`-free) pure linear lambda term representing any `f : (Fin n → Fin r) → Fin r`. -/
@[expose] public def inductiveComb : (n r : ℕ) → [NeZero r] → ((Fin n → Fin r) → Fin r) → Term
  | 0, r, _, f => valComb r (f Fin.elim0)
  | n + 1, r, _, f => indStepComb n r fun j ↦ inductiveComb n r fun xs ↦ f (Fin.cons j xs)

/-- Main Theorem 3 (pair-freedom / `copy`-freedom, `main.tex:446`): `inductiveComb n r f` is a
pure linear lambda term containing no pairs or `let`-pair bindings. -/
public theorem isPureLambda_inductiveComb :
    ∀ (n r : ℕ) [NeZero r] (f : (Fin n → Fin r) → Fin r), (inductiveComb n r f).IsPureLambda
  | 0, r, _, f => isPureLambda_valComb r (f Fin.elim0)
  | n + 1, r, _, f =>
    isPureLambda_indStepComb n r fun j ↦ isPureLambda_inductiveComb n r fun xs ↦ f (Fin.cons j xs)

/-- Main Theorem 3 (typing, `main.tex:441`): `inductiveComb n r f` has type `U_{n, r}`. -/
public theorem hasType_inductiveComb :
    ∀ (n r : ℕ) [NeZero r] (f : (Fin n → Fin r) → Fin r),
      HasType [] (inductiveComb n r f) (Ty.arrowType n r)
  | 0, r, _, f => hasType_valComb r (f Fin.elim0)
  | n + 1, r, _, f =>
    hasType_indStepComb n r fun j ↦ hasType_inductiveComb n r fun xs ↦ f (Fin.cons j xs)

/-- Main Theorem 3 (soundness, `main.tex:420-446`): `inductiveComb n r f` represents every
`n`-variable `r`-valued function `f` using **`StepBeta1` ONLY** (no `copy`, no `β₂`). -/
public theorem inductiveComb_beta1 :
    ∀ (n r : ℕ) [NeZero r] (f : (Fin n → Fin r) → Fin r) (xs : Fin n → Fin r),
      Relation.ReflTransGen StepBeta1
        (Term.appList (inductiveComb n r f) (valArgs xs)) (valComb r (f xs))
  | 0, r, _, f, xs => by
    have hxs : xs = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hxs
    exact Relation.ReflTransGen.refl
  | n + 1, r, _, f, xs => by
    have hxs_eq : xs = Fin.cons (xs 0) (fun i ↦ xs i.succ) := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hxs_eq, valArgs_cons]
    have hsub_lc : ∀ j : Fin r, (inductiveComb n r fun ys ↦ f (Fin.cons j ys)).LC :=
      fun j ↦ (hasType_inductiveComb n r _).lc_term
    have hsub0 : ∀ j : Fin r, ∃ c : Fin r, Relation.ReflTransGen StepBeta1
        (Term.appList (inductiveComb n r fun ys ↦ f (Fin.cons j ys))
          (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
        (valComb r c) := by
      intro j
      refine ⟨f (Fin.cons j fun _ ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩), ?_⟩
      rw [← valArgs_zero_eq_replicate n r]
      exact inductiveComb_beta1 n r _ _
    exact (indStepComb_beta1 n r hsub_lc hsub0 (xs 0) (fun i ↦ xs i.succ)).trans
      (inductiveComb_beta1 n r (fun ys ↦ f (Fin.cons (xs 0) ys)) (fun i ↦ xs i.succ))

/-! ### Pure-lambda (`StepBeta1`-only) generalized multi-valued representability -/

/-- Pair-free (`copy`-free) version of Main Theorem 2, obtained by wrapping `inductiveComb`
inside `wrapHeteroComb`. -/
@[expose] public def genMultiCombPure (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) (r' : ℕ) [NeZero r']
    (f : ((i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) → Fin r') : Term :=
  let R := commonRadix rs r'
  let inMaps : List Term :=
    List.ofFn fun i : Fin rs.length ↦
      unaryHeteroComb (rs[i.val]'i.isLt) R
        (Fin.castLE (le_commonRadix_of_mem (List.getElem_mem i.isLt)))
  let outMap : Term :=
    unaryHeteroComb R r' fun y ↦
      if h : y.val < r' then ⟨y.val, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩
  let fExt : (Fin rs.length → Fin R) → Fin R := fun ys ↦
    Fin.castLE (le_max_left r' _)
      (f fun i ↦
        if h : (ys i).val < rs[i.val]'i.isLt then ⟨(ys i).val, h⟩
        else ⟨0, hrs _ (List.getElem_mem i.isLt)⟩)
  wrapHeteroComb inMaps outMap (inductiveComb rs.length R fExt)

/-- `genMultiCombPure` is pure lambda (pair-free / `copy`-free). -/
public theorem isPureLambda_genMultiCombPure (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r)
    (r' : ℕ) [NeZero r'] (f : ((i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) → Fin r') :
    (genMultiCombPure rs hrs r' f).IsPureLambda := by
  refine isPureLambda_wrapHeteroComb ?_ (isPureLambda_unaryHeteroComb _ _ _)
    (isPureLambda_inductiveComb _ _ _)
  intro m hm
  simp only [List.mem_ofFn] at hm
  rcases hm with ⟨i, rfl⟩
  exact isPureLambda_unaryHeteroComb _ _ _

/-- `genMultiCombPure` has type `Ty.genArrowType rs r'`. -/
public theorem hasType_genMultiCombPure (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) (r' : ℕ) [NeZero r']
    (f : ((i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) → Fin r') :
    HasType [] (genMultiCombPure rs hrs r' f) (Ty.genArrowType rs r') := by
  unfold genMultiCombPure
  refine hasType_wrapHeteroComb (R := commonRadix rs r') (by simp) ?_
    (hasType_unaryHeteroComb _ _ _) (hasType_inductiveComb _ _ _)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  exact hasType_unaryHeteroComb (rs[i]'h2) (commonRadix rs r') _

/-- `genMultiCombPure` represents every generalized multi-valued function using `StepBeta1` ONLY. -/
public theorem genMultiCombPure_beta1 (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) (r' : ℕ) [NeZero r']
    (f : ((i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) → Fin r')
    (xs : (i : Fin rs.length) → Fin (rs[i.val]'i.isLt)) :
    Relation.ReflTransGen StepBeta1
      (Term.appList (genMultiCombPure rs hrs r' f) (genValArgs xs)) (valComb r' (f xs)) := by
  unfold genMultiCombPure
  dsimp only
  let R := commonRadix rs r'
  let inMaps : List Term :=
    List.ofFn fun i : Fin rs.length ↦
      unaryHeteroComb (rs[i.val]'i.isLt) R
        (Fin.castLE (le_commonRadix_of_mem (List.getElem_mem i.isLt)))
  let outMap : Term :=
    unaryHeteroComb R r' fun y ↦
      if h : y.val < r' then ⟨y.val, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩
  let fExt : (Fin rs.length → Fin R) → Fin R := fun ys ↦
    Fin.castLE (le_max_left r' _)
      (f fun i ↦
        if h : (ys i).val < rs[i.val]'i.isLt then ⟨(ys i).val, h⟩
        else ⟨0, hrs _ (List.getElem_mem i.isLt)⟩)
  let core := inductiveComb rs.length R fExt
  have hlen_in : inMaps.length = rs.length := by simp [inMaps]
  have hlen_args : (genValArgs xs).length = inMaps.length := by
    simp [genValArgs_eq_map_finRange, hlen_in]
  have hout_lc : outMap.LC := lc_unaryHeteroComb _ _ _
  have hcore_lc : core.LC := (hasType_inductiveComb _ _ _).lc_term
  have hargs_lc : ∀ s ∈ genValArgs xs, s.LC := by
    intro s hs; simp only [genValArgs_eq_map_finRange, List.mem_map] at hs; rcases hs with ⟨_, _,
      rfl⟩
    exact lc_valComb _ _
  have hmaps_lc : ∀ i : Fin inMaps.length, (inMaps[i.val]'i.isLt).LC := by
    intro i; simp only [inMaps, List.getElem_ofFn]; exact lc_unaryHeteroComb _ _ _
  have hbody_lc : (Term.app outMap (Term.appList core
      ((List.finRange inMaps.length).map fun i ↦
        .app (inMaps[i.val]'i.isLt) (.bvar (inMaps.length - 1 - i.val))))).LCAt
      inMaps.length := by
    refine ⟨Term.lcAt_mono hout_lc (Nat.zero_le _),
      lcAt_appList (Term.lcAt_mono hcore_lc (Nat.zero_le _)) ?_⟩
    intro s hs; simp only [List.mem_map] at hs; rcases hs with ⟨i, _, rfl⟩
    exact ⟨Term.lcAt_mono (hmaps_lc i) (Nat.zero_le _), Term.lcAt_bvar_of_lt (by omega)⟩
  have h1 := (absN_appList_steps hlen_args hbody_lc hargs_lc).reflTransGen
  let ys : Fin rs.length → Fin R :=
    fun i ↦ Fin.castLE (le_commonRadix_of_mem (List.getElem_mem i.isLt)) (xs i)
  have hopen : openListDesc (genValArgs xs)
      (.app outMap (Term.appList core
        ((List.finRange inMaps.length).map fun i ↦
          .app (inMaps[i.val]'i.isLt) (.bvar (inMaps.length - 1 - i.val))))) =
      .app outMap (Term.appList core
        ((List.finRange rs.length).map fun i ↦
          .app (inMaps[i.val]'(by rw [hlen_in]; exact i.isLt))
            (valComb (rs[i.val]'i.isLt) (xs i)))) := by
    simp only [openListDesc_app, openListDesc_appList,
      openListDesc_of_lc _ hout_lc, openListDesc_of_lc _ hcore_lc, List.map_map]
    congr 2
    apply List.ext_getElem (by simp [hlen_in])
    intro k hk₁ hk₂
    have hki : k < inMaps.length := by simpa [hlen_in] using hk₂
    simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, Fin.val_cast,
      openListDesc_app]
    rw [openListDesc_of_lc _ (hmaps_lc ⟨k, hki⟩)]
    rw [openListDesc_bvar_lt hargs_lc (by simp [hlen_args]; omega)]
    congr 1
    have hsub : (genValArgs xs).length - 1 - (inMaps.length - 1 - k) = k := by omega
    simp only [hsub]
    simp only [genValArgs_eq_map_finRange, List.getElem_map]
  rw [hopen] at h1
  have hlift_args : ∀ (l₁ l₂ : List Term) (t₀ : Term), t₀.LC →
      (∀ a ∈ l₁, a.LC) → (∀ b ∈ l₂, b.LC) →
      List.Forall₂ (Relation.ReflTransGen StepBeta1) l₁ l₂ →
      Relation.ReflTransGen StepBeta1 (Term.appList t₀ l₁) (Term.appList t₀ l₂) := by
    intro l₁ l₂
    induction l₁ generalizing l₂ with
    | nil => intro _ _ _ _ hfa; cases hfa; exact Relation.ReflTransGen.refl
    | cons a l₁ ih =>
      intro t₀ ht₀ hl₁ hl₂ hfa
      cases hfa with
      | cons hab htail =>
        have hstep := ReflTransGen.cong_appR ht₀ hab
        have h1' := beta1_appList_left l₁ (fun u hu ↦ hl₁ u (List.mem_cons_of_mem _ hu)) hstep
        exact h1'.trans (ih _ (.app t₀ _) ⟨ht₀, hl₂ _ List.mem_cons_self⟩
          (fun u hu ↦ hl₁ u (List.mem_cons_of_mem _ hu))
          (fun u hu ↦ hl₂ u (List.mem_cons_of_mem _ hu)) htail)
  have hfa : List.Forall₂ (Relation.ReflTransGen StepBeta1)
      ((List.finRange rs.length).map fun i ↦
        .app (inMaps[i.val]'(by rw [hlen_in]; exact i.isLt)) (valComb (rs[i.val]'i.isLt) (xs i)))
      (valArgs ys) := by
    rw [valArgs_eq_map_finRange, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun i _ ↦ ?_
    simp only [inMaps, List.getElem_ofFn]
    exact unaryHeteroComb_beta1 _ _ _ (xs i)
  have hl1_lc : ∀ a ∈ ((List.finRange rs.length).map fun i ↦
      Term.app (inMaps[i.val]'(by rw [hlen_in]; exact i.isLt))
        (valComb (rs[i.val]'i.isLt) (xs i))), a.LC := by
    intro a ha; simp only [List.mem_map] at ha; rcases ha with ⟨i, _, rfl⟩
    exact ⟨hmaps_lc ⟨i.val, by rw [hlen_in]; exact i.isLt⟩, lc_valComb _ _⟩
  have h2 := ReflTransGen.cong_appR hout_lc
    (hlift_args _ _ core hcore_lc hl1_lc (lc_valArgs ys) hfa)
  have h3 := ReflTransGen.cong_appR hout_lc (inductiveComb_beta1 rs.length R fExt ys)
  have h4 := unaryHeteroComb_beta1 R r'
    (fun y ↦ if h : y.val < r' then ⟨y.val, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩)
    (fExt ys)
  have hf_eq : (if h : (fExt ys).val < r' then ⟨(fExt ys).val, h⟩
      else ⟨0, Nat.pos_of_ne_zero (NeZero.ne r')⟩) = f xs := by
    have hinner : (fun i : Fin rs.length ↦
        if h : (ys i).val < rs[i.val]'i.isLt then ⟨(ys i).val, h⟩
        else ⟨0, hrs _ (List.getElem_mem i.isLt)⟩) = xs := by
      ext i; simp [ys, (xs i).isLt]
    simp [fExt, hinner, Fin.castLE, (f xs).isLt]
  rw [hf_eq] at h4
  exact h1.trans (h2.trans (h3.trans h4))

/-! ### Hybrid circuit-style / inductive-style composition (`main.tex:448-453`) -/

/-- Hybrid composition (circuit over inductive, `main.tex:449-450`): combines two inductively
constructed `n`-variable combinators `f, g` in circuit style via a binary combinator `op`. -/
@[expose] public def hybridCircuitOfInductiveComb (n r : ℕ) [NeZero r]
    (op : Fin r → Fin r → Fin r) (f g : (Fin n → Fin r) → Fin r) : Term :=
  .app (.app (pointwiseBinComb r (binaryComb r op) n) (inductiveComb n r f)) (inductiveComb n r g)

/-- Typing for `hybridCircuitOfInductiveComb` (`main.tex:449-450`). -/
public theorem hasType_hybridCircuitOfInductiveComb (n r : ℕ) [NeZero r]
    (op : Fin r → Fin r → Fin r) (f g : (Fin n → Fin r) → Fin r) :
    HasType [] (hybridCircuitOfInductiveComb n r op f g) (Ty.arrowType n r) :=
  HasTypeGen.app_closed_r
    (HasTypeGen.app_closed_r (hasType_pointwiseBinComb r (hasType_binaryComb r op) n)
      (hasType_inductiveComb n r f))
    (hasType_inductiveComb n r g)

/-- Soundness for `hybridCircuitOfInductiveComb` (`main.tex:449-450`): evaluates via `StepBeta`
to `op (f xs) (g xs)`. -/
public theorem hybridCircuitOfInductiveComb_represents (n r : ℕ) [NeZero r]
    (op : Fin r → Fin r → Fin r) (f g : (Fin n → Fin r) → Fin r) (xs : Fin n → Fin r) :
    Relation.ReflTransGen StepBeta
      (Term.appList (hybridCircuitOfInductiveComb n r op f g) (valArgs xs))
      (valComb r (op (f xs) (g xs))) := by
  have hf_lc := (hasType_inductiveComb n r f).lc_term
  have hg_lc := (hasType_inductiveComb n r g).lc_term
  have h1 := pointwiseBinComb_beta r (lc_binaryComb r op) n xs hf_lc hg_lc
  have hf_red := ReflTransGen.beta_of_beta1 (inductiveComb_beta1 n r f xs)
  have hg_red := ReflTransGen.beta_of_beta1 (inductiveComb_beta1 n r g xs)
  have h2 := ReflTransGen.cong_appL (ReflTransGen.cong_appR (lc_binaryComb r op) hf_red)
    (lc_appList hg_lc (lc_valArgs xs))
  have h3 := ReflTransGen.cong_appR
    (show (Term.app (binaryComb r op) (valComb r (f xs))).LC from
      ⟨lc_binaryComb r op, lc_valComb r (f xs)⟩) hg_red
  have h4 := ReflTransGen.beta_of_beta1 (binaryComb_beta1 r op (f xs) (g xs))
  exact h1.trans (h2.trans (h3.trans h4))

/-- Hybrid composition (inductive over circuit, `main.tex:451-453`): composes `r` circuit-style
`n`-variable combinators into an `(n+1)`-variable combinator via `indStepComb`. -/
@[expose] public def hybridInductiveOfCircuitComb (n r : ℕ) [NeZero r]
    (f : (Fin (n + 1) → Fin r) → Fin r) : Term :=
  indStepComb n r fun j ↦ circuitComb n r fun xs ↦ f (Fin.cons j xs)

/-- Typing for `hybridInductiveOfCircuitComb` (`main.tex:451-453`). -/
public theorem hasType_hybridInductiveOfCircuitComb (n r : ℕ) [NeZero r]
    (f : (Fin (n + 1) → Fin r) → Fin r) :
    HasType [] (hybridInductiveOfCircuitComb n r f) (Ty.arrowType (n + 1) r) :=
  hasType_indStepComb n r fun j ↦ hasType_circuitComb n r fun xs ↦ f (Fin.cons j xs)

/-- Soundness for `hybridInductiveOfCircuitComb` (`main.tex:451-453`): evaluates via `StepBeta`
to `f xs`. -/
public theorem hybridInductiveOfCircuitComb_represents (n r : ℕ) [NeZero r]
    (f : (Fin (n + 1) → Fin r) → Fin r) (xs : Fin (n + 1) → Fin r) :
    Relation.ReflTransGen StepBeta
      (Term.appList (hybridInductiveOfCircuitComb n r f) (valArgs xs))
      (valComb r (f xs)) := by
  have hxs_eq : xs = Fin.cons (xs 0) (fun i ↦ xs i.succ) := by
    funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hxs_eq, valArgs_cons]
  have hsub_lc : ∀ j : Fin r, (circuitComb n r fun ys ↦ f (Fin.cons j ys)).LC :=
    fun j ↦ (hasType_circuitComb n r _).lc_term
  have hsub0 : ∀ j : Fin r, ∃ c : Fin r, Relation.ReflTransGen StepBeta
      (Term.appList (circuitComb n r fun ys ↦ f (Fin.cons j ys))
        (List.replicate n (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))
      (valComb r c) := by
    intro j
    refine ⟨f (Fin.cons j fun _ ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩), ?_⟩
    rw [← valArgs_zero_eq_replicate n r]
    exact circuitComb_represents n r _ _
  exact (indStepComb_beta n r hsub_lc hsub0 (xs 0) (fun i ↦ xs i.succ)).trans
    (circuitComb_represents n r (fun ys ↦ f (Fin.cons (xs 0) ys)) (fun i ↦ xs i.succ))

end Papers.arxiv_2603_25337
