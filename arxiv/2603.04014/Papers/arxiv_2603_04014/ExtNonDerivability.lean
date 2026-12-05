module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04014.ExtSoundness

/-!
# Non-Derivability of FunExt and Induction in $\lambda P2 + \mathrm{Id} + \mathsf{UIP}$

This module formalizes Section 5 non-derivability results over `(LambdaId, genIdRefl)` under
standard Lean axioms, following Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent
Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165, `SBpaper.tex:1461–1515`).

Because bare second-order signatures `N : ⋆, z : N, s : N → N` admit degenerate collapse in
$\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ (e.g., $N := (\mathsf{true} =^{\mathsf{bool}}
\mathsf{true})$, $z := \mathsf{refl}$, $s := \lambda \_.\,\mathsf{refl}$, where UIP proves
induction), Theorem 5.11 is stated for any representation `(N, z, s)` equipped with a
propositionally verified polymorphic iterator (`HasNatIterator`), instantiated non-vacuously by
Church numerals (`churchNatIterator`).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.evalExtCtor_extArr_toSet`, `LambdaP2Ext.evalExtCtor_extBoolType_genIdRefl`:
  semantic arrow-set interpretation and exact 5-element characterization of `⟦bool⟧` in `genIdRefl`.
* `LambdaP2Ext.funExtWitnessF`, `LambdaP2Ext.funExtWitnessG`,
  `LambdaP2Ext.evalExtCtor_funExt_bool_eq_empty`, `LambdaP2Ext.not_exists_hasType_funExt_bool`:
  failure of functional extensionality.
* `LambdaP2Ext.extIndNatFor`, `LambdaP2Ext.extNatType`, `LambdaP2Ext.extZero`,
  `LambdaP2Ext.extSucc`, `LambdaP2Ext.extIndNatType`, `LambdaP2Ext.extIndPred`,
  `LambdaP2Ext.extRelNatType`, `LambdaP2Ext.extRelZero`, `LambdaP2Ext.extRelSucc`,
  `LambdaP2Ext.extIndRelNatType`, `LambdaP2Ext.not_exists_hasType_extIndNatType`,
  `LambdaP2Ext.not_exists_hasType_extIndRelNatType`: failure of induction
  for Church numerals and Section 1 relativized numerals.
* `LambdaP2Ext.HasNatIterator`, `LambdaP2Ext.not_exists_hasType_extIndNatFor_of_iterator`,
  `LambdaP2Ext.churchNatIterator`: non-derivability of induction in
  $\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ for any natural-number data type with a verified
  iterator, with Church numerals as non-vacuity witness.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 5, `\label{lem.funext}` (`SBpaper.tex:1464–1496`):
  `LambdaP2Ext.evalExtCtor_funExt_bool_eq_empty`, `LambdaP2Ext.not_exists_hasType_funExt_bool`.
* `arXiv:2603.04014` (v1), Section 5, `\label{lem.no-ind}` (`SBpaper.tex:1498–1507`):
  `LambdaP2Ext.evalExtCtor_extIndNatType_genIdRefl_eq_empty`,
  `LambdaP2Ext.not_exists_hasType_extIndNatType`,
  `LambdaP2Ext.evalExtCtor_extIndRelNatType_genIdRefl_eq_empty`,
  `LambdaP2Ext.not_exists_hasType_extIndRelNatType`.
* `arXiv:2603.04014` (v1), Section 5, `\label{thm.nonderlampt}` (`SBpaper.tex:1509–1515`):
  `LambdaP2Ext.HasNatIterator`, `LambdaP2Ext.not_exists_hasType_extIndNatFor_of_iterator`,
  `LambdaP2Ext.churchNatIterator`.

## Formalization notes

None (Section 5 Theorem 5.11 uses `cfgIdUIP` without $\Sigma$-types; see
`Papers/arxiv_2603_04014/ExtSoundness.lean` and `Papers/arxiv_2603_04014/README.md` for
Lemma 5.4).
-/

public section

namespace Papers.arxiv_2603_04014
namespace LambdaP2Ext

open CombinatoryAlgebra
open Papers.arxiv_2603_04014.LambdaP2

section Helpers
private lemma shiftT1_cvar (n : ℕ) : shiftT1 (.cvar n) = .cvar n := rfl
private lemma shiftT1_tvar (n : ℕ) : shiftT1 (.tvar n) = .tvar (n + 1) := rfl
private lemma shiftT1_app (f a : ExtTerm) : shiftT1 (.app f a) = .app (shiftT1 f) (shiftT1 a) :=
  rfl
private lemma shiftT1_liftSubstC_zero (sc : ℕ → ExtTerm) :
    (shiftT1 ∘ liftSubstC sc) 0 = .cvar 0 := rfl
private lemma shiftT1_extArr (A B : ExtTerm) :
    shiftT1 (extArr A B) = extArr (shiftT1 A) (shiftT1 B) := by
  rw [shiftT1_def, ren_extArr, ← shiftT1_def, ← shiftT1_def]
private lemma shiftC1_extArr (A B : ExtTerm) :
    shiftC1 (extArr A B) = extArr (shiftC1 A) (shiftC1 B) := by
  rw [shiftC1_def, ren_extArr, ← shiftC1_def, ← shiftC1_def]
private lemma shiftC1_subst (st sc M) :
    subst (shiftC1 ∘ st) (liftSubstC sc) (shiftC1 M) = shiftC1 (subst st sc M) := by
  simp only [shiftC1_def, subst_ren, ren_subst]; exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) M
private lemma evalExtTerm_consVal_of_shiftT1 {M : ExtTerm} (h : shiftT1 M = M) (a ρ) :
    evalExtTerm M (consVal a ρ) = evalExtTerm M ρ := by
  have h1 := evalExtTerm_shiftT1 M a ρ; rwa [h] at h1
private theorem hasType_cast {cfg exactConv Γ M T T'}
    (h : HasType cfg exactConv Γ M T) (heq : T = T') : HasType cfg exactConv Γ M T' := heq ▸ h
private theorem weaken_closed {cfg exactConv Γ} (hwf : WfCtx cfg exactConv Γ)
    {M T : ExtTerm} (hM : HasType cfg exactConv [] M T)
    (hMr : ∀ rt rc, ren rt rc M = M := by intro _ _; rfl)
    (hTr : ∀ rt rc, ren rt rc T = T := by intro _ _; rfl) : HasType cfg exactConv Γ M T :=
  match hwf with
  | .nil => hM
  | .consTerm h hU => by simpa only [shiftT1_def, hMr, hTr] using
      hasType_weakenTerm_any (weaken_closed h hM hMr hTr) hU
  | .consCtor h hK => by simpa only [shiftC1_def, hMr, hTr] using
      hasType_weakenCtor_any (weaken_closed h hM hMr hTr) hK
private theorem hasType_appArr {cfg exactConv Γ f a A B}
    (hf : HasType cfg exactConv Γ f (extArr A B)) (ha : HasType cfg exactConv Γ a A) :
    HasType cfg exactConv Γ (.app f a) B := by
  rw [extArr_def] at hf; have h0 := HasType.appTerm hf ha; rwa [substT0_shiftT1] at h0
private theorem hasType_lamArrTT {cfg exactConv Γ A B b} (hA : HasType cfg exactConv Γ A .star)
    (hB : HasType cfg exactConv Γ B .star)
    (hb : HasType cfg exactConv ((.term, A) :: Γ) b (shiftT1 B)) :
    HasType cfg exactConv Γ (.lam .term A b) (extArr A B) := by
  rw [extArr_def]
  exact .lamTerm (.inl rfl) (by rw [← extArr_def]; exact hasType_extArr_any hA hB) hb
private def iterCtx (Γ : ExtCtx) : ExtCtx :=
  (.term, extArr (.cvar 0) (.cvar 0)) :: (.term, .cvar 0) :: (.ctor, .star) :: Γ
private lemma iterCtx_hc {cfg exactConv Γ} (hwf : WfCtx cfg exactConv Γ) :
    HasType cfg exactConv ((.ctor, .star) :: Γ) (.cvar 0) .star ∧
    HasType cfg exactConv ((.term, .cvar 0) :: (.ctor, .star) :: Γ) (.cvar 0) .star :=
  let h1 := WfCtx.consCtor hwf (.ax hwf)
  ⟨.varCtor h1 rfl, .varCtor (WfCtx.consTerm h1 (.varCtor h1 rfl)) rfl⟩
private theorem wfCtx_iterCtx {cfg exactConv Γ} (hwf : WfCtx cfg exactConv Γ) :
    WfCtx cfg exactConv (iterCtx Γ) :=
  let ⟨hc1, hc2⟩ := iterCtx_hc hwf
  .consTerm (.consTerm (.consCtor hwf (.ax hwf)) hc1) (hasType_extArr_any hc2 hc2)
private theorem weakenIterCtx {cfg exactConv Γ M T} (hwf : WfCtx cfg exactConv Γ)
    (hM : HasType cfg exactConv Γ M T) : HasType cfg exactConv (iterCtx Γ)
      (shiftT1 (shiftT1 (shiftC1 M))) (shiftT1 (shiftT1 (shiftC1 T))) :=
  let ⟨hc1, hc2⟩ := iterCtx_hc hwf
  hasType_weakenTerm_any (hasType_weakenTerm_any (hasType_weakenCtor_any hM (.ax hwf)) hc1)
    (hasType_extArr_any hc2 hc2)
private theorem hasType_lam_iterArr {cfg exactConv Γ b B} (hwf : WfCtx cfg exactConv Γ)
    (hB : HasType cfg exactConv ((.ctor, .star) :: Γ) B .star) (hbT : shiftT1 B = B)
    (hb : HasType cfg exactConv (iterCtx Γ) b B) : HasType cfg exactConv Γ
      (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0)) b)))
      (.pi .ctor .star (extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0)) B))) := by
  obtain ⟨hc1, hc2⟩ := iterCtx_hc hwf
  have hArr1 := hasType_extArr_any (hasType_extArr_any hc1 hc1) hB
  refine .lamCtor (.piCT (.ax hwf) (hasType_extArr_any hc1 hArr1)) (hasType_lamArrTT hc1 hArr1 ?_)
  simpa [shiftT1_extArr, shiftT1_cvar, hbT] using hasType_lamArrTT (hasType_extArr_any hc2 hc2)
    (by simpa [hbT] using hasType_weakenTerm_star hB hc1) (by simpa [iterCtx, hbT] using hb)
private theorem hasType_pi_iterCtx {cfg exactConv Γ body} (hwf : WfCtx cfg exactConv Γ)
    (hb : HasType cfg exactConv (iterCtx Γ) body .star) : HasType cfg exactConv Γ (.pi .ctor
      .star (.pi .term (.cvar 0) (.pi .term (extArr (.cvar 0) (.cvar 0)) body))) .star :=
  let ⟨hc1, hc2⟩ := iterCtx_hc hwf
  .piCT (.ax hwf) (.piTT hc1 (.piTT (hasType_extArr_any hc2 hc2) hb))
private theorem hasType_lam_iterCtx {cfg exactConv Γ b B} (hwf : WfCtx cfg exactConv Γ)
    (hB : HasType cfg exactConv (iterCtx Γ) B .star) (hb : HasType cfg exactConv (iterCtx Γ) b B) :
    HasType cfg exactConv Γ
      (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0)) b)))
      (.pi .ctor .star (.pi .term (.cvar 0) (.pi .term (extArr (.cvar 0) (.cvar 0)) B))) :=
  let ⟨hc1, hc2⟩ := iterCtx_hc hwf
  let hB2 := HasType.piTT (hasType_extArr_any hc2 hc2) hB; let hB1 := HasType.piTT hc1 hB2
  .lamCtor (.piCT (.ax hwf) hB1) (.lamTerm (.inl rfl) hB1 (.lamTerm (.inl rfl) hB2 hb))
private theorem extConv_appLeft {f f'} (a : ExtTerm) (h : ExtConv f f') :
    ExtConv (.app f a) (.app f' a) := h.rec (fun _ _ s ↦ .rel _ _ (.appLeft a s))
  (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ i₁ i₂ ↦ i₁.trans i₂)
private theorem extConv_appRight (f : ExtTerm) {a a'} (h : ExtConv a a') :
    ExtConv (.app f a) (.app f a') := h.rec (fun _ _ s ↦ .rel _ _ (.appRight f s))
  (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ i₁ i₂ ↦ i₁.trans i₂)
private theorem extBetaT {U b a R} (h : substT0 a b = R) : ExtConv (.app (.lam .term U b) a) R :=
  h ▸ Relation.EqvGen.rel _ _ (.betaTerm U b a)
private theorem extBetaC {U b P R} (h : substC0 P b = R) : ExtConv (.app (.lam .ctor U b) P) R :=
  h ▸ Relation.EqvGen.rel _ _ (.betaCtor U b P)
private lemma mem_genIdRefl_of_closed {M T ξ ρ} (hM : HasType cfgIdUIP false [] M T)
    (hT : HasType cfgIdUIP false [] T .star) :
    evalExtTerm M ρ ∈ (evalExtCtor genIdRefl T ξ ρ).toSet :=
  (soundness_id_uip genIdRefl hasWellDefinedId_genIdRefl rfl hM
    ((modelsCtx_nil genIdRefl ξ ρ).mpr trivial)).2.2 hT
private theorem not_exists_hasType_of_empty {T} (exactConv : Bool)
    (hT : HasType cfgIdUIP false [] T .star) (ξ ρ)
    (hE : (evalExtCtor genIdRefl T ξ ρ).toSet = ∅) :
    ¬ ∃ M : ExtTerm, HasType cfgIdUIP exactConv [] M T := by
  rintro ⟨M, hM⟩
  have hM' : HasType cfgIdUIP false [] M T := by
    cases exactConv
    · exact hM
    · exact hM.of_exactConv
  have hmem := mem_genIdRefl_of_closed hM' hT (ξ := ξ) (ρ := ρ); rw [hE] at hmem; exact hmem

/-- Semantic evaluation of `extArr A B` equals `arrowSet`. -/
@[simp, grind =] theorem evalExtCtor_extArr_toSet (P : PolysetStructure LambdaId)
    (A B : ExtTerm) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    (evalExtCtor P (extArr A B) ξ ρ).toSet =
      arrowSet (evalExtCtor P A ξ ρ).toSet (evalExtCtor P B ξ ρ).toSet := by
  rw [extArr_def, evalExtCtor_pi_term, ConstructorVal.toSet_polyset, arrowSet_def]
  congr 2; funext t; rw [evalExtCtor_shiftT1]
end Helpers

section FunExtFailure
private theorem freeVarsBound_ren_le : ∀ {M : IdTerm} {f k},
    (∀ n < M.freeVarsBound, f n < k) → (M.ren f).freeVarsBound ≤ k
  | .var n, _, _, h => h n (Nat.lt_succ_self n)
  | .const _, _, k, _ => Nat.zero_le k
  | .app _ _, _, _, h => max_le
      (freeVarsBound_ren_le fun n hn ↦ h n (by
        rw [LambdaTerm.freeVarsBound_app]; exact lt_of_lt_of_le hn (le_max_left _ _)))
      (freeVarsBound_ren_le fun n hn ↦ h n (by
        rw [LambdaTerm.freeVarsBound_app]; exact lt_of_lt_of_le hn (le_max_right _ _)))
  | .lam _, _, k, h => Nat.sub_le_of_le_add (freeVarsBound_ren_le fun
      | 0, _ => Nat.zero_lt_succ k
      | m + 1, hn => Nat.succ_lt_succ (h m (by rw [LambdaTerm.freeVarsBound_lam]; omega)))
private theorem freeVarsBound_substs_le : ∀ {M : IdTerm} {σ k},
    (∀ n < M.freeVarsBound, (σ n).freeVarsBound ≤ k) → (M.substs σ).freeVarsBound ≤ k
  | .var n, _, _, h => h n (Nat.lt_succ_self n)
  | .const _, _, k, _ => Nat.zero_le k
  | .app _ _, _, _, h => max_le
      (freeVarsBound_substs_le fun n hn ↦ h n (by
        rw [LambdaTerm.freeVarsBound_app]; exact lt_of_lt_of_le hn (le_max_left _ _)))
      (freeVarsBound_substs_le fun n hn ↦ h n (by
        rw [LambdaTerm.freeVarsBound_app]; exact lt_of_lt_of_le hn (le_max_right _ _)))
  | .lam _, _, k, h => Nat.sub_le_of_le_add (freeVarsBound_substs_le fun
      | 0, _ => Nat.succ_le_succ (Nat.zero_le k)
      | m + 1, hn => by
        rw [LambdaTerm.liftSubst_succ, LambdaTerm.shift1_def]
        exact freeVarsBound_ren_le fun j hj ↦ Nat.succ_lt_succ
          (lt_of_lt_of_le hj (h m (by rw [LambdaTerm.freeVarsBound_lam]; omega))))
private theorem freeVarsBound_substZero_le (N M : IdTerm) :
    (LambdaTerm.substZero N M).freeVarsBound ≤ max (M.freeVarsBound - 1) N.freeVarsBound := by
  rw [LambdaTerm.substZero_def]
  exact freeVarsBound_substs_le fun
    | 0, _ => le_max_right _ _
    | m + 1, h => by rw [LambdaTerm.substZeroEnv_succ, LambdaTerm.freeVarsBound_var]; omega
private theorem idStep_freeVarsBound_le {M M' : IdTerm} (h : IdStep M M') :
    M'.freeVarsBound ≤ M.freeVarsBound := by
  induction h with
  | beta M N => exact freeVarsBound_substZero_le N M
  | jRefl _ _ _ | fstPair _ _ | sndPair _ _ => simp only [LambdaTerm.freeVarsBound_app]; omega
  | reflApp _ | fstRefl | sndRefl => exact Nat.zero_le _
  | appLeft _ _ ih | appRight _ _ ih => simp only [LambdaTerm.freeVarsBound_app]; omega
  | lam _ ih => exact Nat.sub_le_sub_right ih 1
private theorem reflTransGen_idStep_freeVarsBound_le {M M' : IdTerm}
    (h : Relation.ReflTransGen IdStep M M') : M'.freeVarsBound ≤ M.freeVarsBound := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact le_trans (idStep_freeVarsBound_le s) ih
private theorem reflTransGen_idStep_ren {M N : IdTerm} (f : ℕ → ℕ)
    (h : Relation.ReflTransGen IdStep M N) : Relation.ReflTransGen IdStep (M.ren f) (N.ren f) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hs.ren f)
private theorem app_var_reflTransGen_cases_aux {U T : IdTerm}
    (h : Relation.ReflTransGen IdStep U T) (hT : ∀ X Y, T ≠ .app X Y) : ∀ {P k},
      U = .app P (.var k) → (Relation.ReflTransGen IdStep P (.const .refl) ∧ T = .const .refl) ∨
        ∃ B, Relation.ReflTransGen IdStep P (.lam B) ∧
          Relation.ReflTransGen IdStep (LambdaTerm.substZero (.var k) B) T := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro P k hU; exact absurd hU (hT P (.var k))
  | head hs hrest ih =>
    intro P k hU; subst hU; cases hs with
    | beta B _ => exact .inr ⟨B, .refl, hrest⟩
    | reflApp _ => exact .inl ⟨.refl,
        (Relation.eq_of_isNormalForm_of_reflTransGen (isNormalForm_const .refl) hrest).symm⟩
    | appLeft _ hsP =>
      rcases ih rfl with ⟨hP, rfl⟩ | ⟨B, hP, hB⟩
      · exact .inl ⟨.head hsP hP, rfl⟩
      · exact .inr ⟨B, .head hsP hP, hB⟩
    | appRight _ hsVar => cases hsVar
private def cycRen (k n : ℕ) : ℕ := if n = k then 0 else if n < k then n + 1 else n
private def uncycRen (k : ℕ) : ℕ → ℕ | 0 => k | m + 1 => if m < k then m else m + 1
private theorem cycRen_uncycRen (k n : ℕ) : cycRen k (uncycRen k n) = n := by
  cases n with
  | zero => simp [uncycRen, cycRen]
  | succ m => simp [uncycRen, cycRen]; split_ifs <;> omega
private theorem reflTransGen_idStep_of_substZero_var {k : ℕ} {N T : IdTerm}
    (hN : N.freeVarsBound ≤ k + 1)
    (hred : Relation.ReflTransGen IdStep (LambdaTerm.substZero (.var k) N) T) :
    Relation.ReflTransGen IdStep N (T.ren (cycRen k)) := by
  have hsub : LambdaTerm.substZero (.var k) N = N.ren (uncycRen k) := by
    rw [LambdaTerm.substZero_def, ← LambdaTerm.substs_var (N.ren (uncycRen k)),
      LambdaTerm.substs_ren]
    exact LambdaTerm.substs_congr fun
      | 0, _ => rfl | m + 1, hn => by simp [uncycRen, show m < k by omega]
  have h1 := reflTransGen_idStep_ren (cycRen k) hred; rw [hsub, LambdaTerm.ren_comp] at h1
  rwa [show cycRen k ∘ uncycRen k = id from funext (cycRen_uncycRen k), LambdaTerm.ren_id] at h1
private theorem lamClass_const_refl_mul_mul (x y : LambdaId) :
    LambdaId.lamClass (.const .refl) * x * y = LambdaId.reflVal := by
  induction x using LambdaId.ind with | _ X =>
  rw [LambdaId.lamClass_mul_mk, LambdaTerm.substZero_const, ← LambdaId.reflVal_def,
    LambdaId.reflVal_mul]
private theorem lamClass_lam_const_refl_mul_mul (x y : LambdaId) :
    LambdaId.lamClass (.lam (.const .refl)) * x * y = LambdaId.reflVal := by
  induction x using LambdaId.ind with | _ X => induction y using LambdaId.ind with | _ Y =>
  rw [LambdaId.lamClass_mul_mk]
  change LambdaId.lamClass (LambdaTerm.substZero X.shift1 (.const .refl)) * LambdaId.mk Y = _
  rw [LambdaTerm.substZero_const, LambdaId.lamClass_mul_mk, LambdaTerm.substZero_const,
    ← LambdaId.reflVal_def]

/-- Exact 5-element characterization of `extBoolType` in `genIdRefl` (`SBpaper.tex:1478-1481`). -/
theorem evalExtCtor_extBoolType_genIdRefl (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    (evalExtCtor genIdRefl extBoolType ξ ρ).toSet =
      {kComb, LambdaId.kStarComb, LambdaId.reflVal,
        LambdaId.lamClass (.const .refl), LambdaId.lamClass (.lam (.const .refl))} := by
  ext b; constructor
  · intro hb; induction b using LambdaId.ind with | _ M =>
    let k₁ := M.freeVarsBound; let k₂ := k₁ + 1
    have mkEq {N} (h : Relation.ReflTransGen IdStep M N) : LambdaId.mk M = LambdaId.mk N :=
      LambdaId.mk_eq_iff.mpr (Relation.EqvGen.reflTransGen_le_eqvGen IdStep _ _ h)
    have hmem : LambdaId.mk (.app (.app M (.var k₁)) (.var k₂)) ∈
        ({LambdaId.reflVal, LambdaId.mk (.var k₁), LambdaId.mk (.var k₂)} : Set LambdaId) := by
      rw [← LambdaId.mk_mul_mk, ← LambdaId.mk_mul_mk]
      exact (mem_evalExtBoolType_iff genIdRefl ξ ρ (LambdaId.mk M)).mp hb _
        (mem_genIdRefl_iff.mpr (.inr (Set.mem_insert _ _)))
        (LambdaId.mk (.var k₁)) (Or.inr (Or.inl rfl))
        (LambdaId.mk (.var k₂)) (Or.inr (Or.inr rfl))
    simp only [LambdaId.reflVal_def, Set.mem_insert_iff, Set.mem_singleton_iff,
      LambdaId.mk_eq_iff] at hmem
    have ⟨T, hT, hApp2⟩ : ∃ T : IdTerm, (T = .const .refl ∨ T = .var k₁ ∨ T = .var k₂) ∧
        Relation.ReflTransGen IdStep (.app (.app M (.var k₁)) (.var k₂)) T := by
      have go {T} (hnf : Relation.IsNormalForm IdStep T)
          (he : IdEqv (.app (.app M (.var k₁)) (.var k₂)) T) :
          Relation.ReflTransGen IdStep (.app (.app M (.var k₁)) (.var k₂)) T :=
        let ⟨_, h1, h2⟩ := isChurchRosser_idStep _ _ he
        (Relation.eq_of_isNormalForm_of_reflTransGen hnf h2).symm ▸ h1
      rcases hmem with h | h | h
      · exact ⟨_, .inl rfl, go (isNormalForm_const _) h⟩
      · exact ⟨_, .inr (.inl rfl), go (isNormalForm_var _) h⟩
      · exact ⟨_, .inr (.inr rfl), go (isNormalForm_var _) h⟩
    rcases app_var_reflTransGen_cases_aux hApp2
        (fun _ _ h ↦ by rcases hT with rfl | rfl | rfl <;> cases h) rfl with
        ⟨hApp1, rfl⟩ | ⟨B₁, hApp1, hB₁⟩
    · rcases app_var_reflTransGen_cases_aux hApp1 (fun _ _ h ↦ by cases h) rfl with
          ⟨hM, _⟩ | ⟨B₀, hM, hB₀⟩
      · rw [mkEq hM, ← LambdaId.reflVal_def]; simp
      · have hB₀r := reflTransGen_idStep_of_substZero_var
          (by have := reflTransGen_idStep_freeVarsBound_le hM; simp at this; omega) hB₀
        rw [LambdaTerm.ren_const] at hB₀r
        rw [mkEq (hM.trans (reflTransGen_idStep_lam hB₀r)), ← LambdaId.lamClass_def]; simp
    · rcases app_var_reflTransGen_cases_aux hApp1 (fun _ _ h ↦ by cases h) rfl with
          ⟨_, hBad⟩ | ⟨B₀, hM, hB₀⟩
      · cases hBad
      · have hb₀ : B₀.freeVarsBound ≤ k₁ + 1 := by
          have := reflTransGen_idStep_freeVarsBound_le hM; simp at this; omega
        have hB₁r := reflTransGen_idStep_of_substZero_var (by
          have := reflTransGen_idStep_freeVarsBound_le hB₀
          have := freeVarsBound_substZero_le (.var k₁) B₀; simp at *; omega) hB₁
        have stepB {T₁} (h : Relation.ReflTransGen IdStep B₁ T₁) :=
          reflTransGen_idStep_of_substZero_var hb₀ (hB₀.trans (reflTransGen_idStep_lam h))
        rcases hT with rfl | rfl | rfl
        · rw [LambdaTerm.ren_const] at hB₁r; have hr := stepB hB₁r
          rw [LambdaTerm.ren_lam, LambdaTerm.ren_const] at hr
          rw [mkEq (hM.trans (reflTransGen_idStep_lam hr)), ← LambdaId.lamClass_def]; simp
        · rw [LambdaTerm.ren_var, show cycRen k₂ k₁ = k₂ by simp [cycRen, k₂]] at hB₁r
          have hr := stepB hB₁r
          rw [LambdaTerm.ren_lam, LambdaTerm.ren_var, show LambdaTerm.liftRen (cycRen k₁) k₂ = 1
            by simp [k₂, LambdaTerm.liftRen_succ, cycRen]] at hr
          rw [mkEq (hM.trans (reflTransGen_idStep_lam hr)), ← LambdaQuot.kTerm_def,
            ← LambdaId.kComb_eq]; simp
        · rw [LambdaTerm.ren_var, show cycRen k₂ k₂ = 0 by simp [cycRen]] at hB₁r
          have hr := stepB hB₁r; rw [LambdaTerm.ren_lam, LambdaTerm.ren_var,
            LambdaTerm.liftRen_zero] at hr
          rw [mkEq (hM.trans (reflTransGen_idStep_lam hr)), ← LambdaQuot.kStarTerm_def,
            ← LambdaId.kStarComb_def]; simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact kComb_mem_evalExtBoolType genIdRefl ξ ρ
    · exact kStarComb_mem_evalExtBoolType genIdRefl ξ ρ
    · exact reflVal_mem_evalExtBoolType ξ ρ
    all_goals
      rw [mem_evalExtBoolType_iff]; intro X hX x hx _ _
      first | rw [lamClass_const_refl_mul_mul] | rw [lamClass_lam_const_refl_mul_mul]
      exact (mem_genIdRefl_iff.mp hX).resolve_left (Set.Nonempty.ne_empty ⟨x, hx⟩)

/-- First functional-extensionality counterwitness (`SBpaper.tex:1471`). -/
def funExtWitnessF : ExtTerm :=
  .lam .term extBoolType (.app (.app (.app (.tvar 0) extBoolType) extTrue) extFalse)
theorem funExtWitnessF_def : funExtWitnessF =
    .lam .term extBoolType (.app (.app (.app (.tvar 0) extBoolType) extTrue) extFalse) := by rfl
@[simp, grind =] theorem headClass_funExtWitnessF : headClass funExtWitnessF = .term := by rfl

/-- Second functional-extensionality counterwitness (`SBpaper.tex:1472`). -/
def funExtWitnessG : ExtTerm := .lam .term extBoolType
  (.app (.app (.app (.app (.app (.app (.tvar 0) extBoolType) extTrue) extFalse) extBoolType)
    extTrue) extFalse)
theorem funExtWitnessG_def : funExtWitnessG = .lam .term extBoolType (.app (.app (.app (.app (.app
    (.app (.tvar 0) extBoolType) extTrue) extFalse) extBoolType) extTrue) extFalse) := by rfl
@[simp, grind =] theorem headClass_funExtWitnessG : headClass funExtWitnessG = .term := by rfl

private theorem hasType_funExtWitnessBody {cfg exactConv M}
    (hM : HasType cfg exactConv [(.term, extBoolType)] M extBoolType) : HasType cfg exactConv
      [(.term, extBoolType)] (.app (.app (.app M extBoolType) extTrue) extFalse) extBoolType :=
  have h1 : HasType cfg exactConv [(.term, extBoolType)] (.app M extBoolType)
      (extArr extBoolType (extArr extBoolType extBoolType)) := by
    simpa [substC0_def, subst_extArr, subst_cvar, shiftT1_def] using
      HasType.appCtor (hasType_cast hM extBoolType_def) (hasType_extBoolType hM.wfCtx)
  hasType_appArr (hasType_appArr h1 (hasType_extTrue hM.wfCtx)) (hasType_extFalse hM.wfCtx)

/-- Closed typing of `funExtWitnessF : bool → bool`. -/
theorem hasType_funExtWitnessF {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] funExtWitnessF (extArr extBoolType extBoolType) := by
  have hB := hasType_extBoolType (cfg := cfg) (exactConv := exactConv) .nil
  rw [funExtWitnessF_def]
  have h0 : HasType cfg exactConv [(.term, extBoolType)] (.tvar 0) extBoolType :=
    .varTerm (n := 0) (.consTerm .nil hB) (by simp [shiftT1_def])
  exact hasType_lamArrTT hB hB (by simpa [shiftT1_def] using hasType_funExtWitnessBody h0)

/-- Closed typing of `funExtWitnessG : bool → bool`. -/
theorem hasType_funExtWitnessG {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] funExtWitnessG (extArr extBoolType extBoolType) := by
  have hB := hasType_extBoolType (cfg := cfg) (exactConv := exactConv) .nil
  rw [funExtWitnessG_def]
  have h0 : HasType cfg exactConv [(.term, extBoolType)] (.tvar 0) extBoolType :=
    .varTerm (n := 0) (.consTerm .nil hB) (by simp [shiftT1_def])
  exact hasType_lamArrTT hB hB
    (by simpa [shiftT1_def] using hasType_funExtWitnessBody (hasType_funExtWitnessBody h0))

/-- Closed formation of `funExtType extBoolType extBoolType : ⋆` when `cfg.hasId = true`. -/
theorem hasType_funExt_bool {cfg : ExtConfig} {exactConv : Bool} (hid : cfg.hasId = true) :
    HasType cfg exactConv [] (funExtType extBoolType extBoolType) .star := by
  have hB := hasType_extBoolType (cfg := cfg) (exactConv := exactConv) .nil
  let piB := ExtTerm.pi .term extBoolType extBoolType
  have hPi : HasType cfg exactConv [] piB .star := by
    simpa [piB, extArr_def, shiftT1_def, ren_extBoolType] using hasType_extArr_any hB hB
  have hPi1 : HasType cfg exactConv [(.term, piB)] piB .star := by
    simpa [piB, shiftT1_def, ren_extBoolType] using hasType_weakenTerm_star hPi hPi
  let Γ2 : ExtCtx := [(.term, piB), (.term, piB)]
  have hwf2 := WfCtx.consTerm (.consTerm .nil hPi) hPi1
  have hB2 := hasType_extBoolType hwf2; have hwf3 := WfCtx.consTerm hwf2 hB2
  have hf3 : HasType cfg exactConv ((.term, extBoolType) :: Γ2) (.tvar 2) piB :=
    .varTerm (n := 2) hwf3 (by simp [Γ2, piB, shiftT1_def, ren_extBoolType])
  have hg3 : HasType cfg exactConv ((.term, extBoolType) :: Γ2) (.tvar 1) piB :=
    .varTerm (n := 1) hwf3 (by simp [Γ2, piB, shiftT1_def, ren_extBoolType])
  have hx3 : HasType cfg exactConv ((.term, extBoolType) :: Γ2) (.tvar 0) extBoolType :=
    .varTerm (n := 0) hwf3 (by simp [shiftT1_def])
  rw [funExtType_def]; simp only [shiftT1_def, ren_pi_term, ren_extBoolType]
  exact .piTT hPi (.piTT hPi1 (hasType_extArr_any (.piTT hB2 (.idForm hid
    (hasType_extBoolType hwf3) (by simpa [substT0_def] using HasType.appTerm hf3 hx3)
    (by simpa [substT0_def] using HasType.appTerm hg3 hx3)))
    (.idForm hid (by simpa [piB, extArr_def, shiftT1_def] using hasType_extArr_any hB2 hB2)
      (.varTerm (n := 1) hwf2 (by simp [shiftT1_def]))
      (.varTerm (n := 0) hwf2 (by simp [shiftT1_def])))))

/-- Evaluation of `funExtWitnessF` applied to `b : LambdaId`. -/
theorem evalExtTerm_funExtWitnessF_mul (ρ : ℕ → LambdaId) (b : LambdaId) :
    evalExtTerm funExtWitnessF ρ * b = b * kComb * LambdaId.kStarComb := by
  rw [funExtWitnessF_def, evalExtTerm_lam_term_mul (by rfl), evalExtTerm_app_term rfl
    headClass_extFalse, evalExtTerm_app_term rfl headClass_extTrue,
    evalExtTerm_app_nonTerm (by rw [headClass_extBoolType]; decide),
    evalExtTerm_tvar, consVal_zero, evalExtTerm_extTrue, evalExtTerm_extFalse]

/-- Evaluation of `funExtWitnessG` applied to `b : LambdaId`. -/
theorem evalExtTerm_funExtWitnessG_mul (ρ : ℕ → LambdaId) (b : LambdaId) :
    evalExtTerm funExtWitnessG ρ * b =
      b * kComb * LambdaId.kStarComb * kComb * LambdaId.kStarComb := by
  rw [funExtWitnessG_def, evalExtTerm_lam_term_mul (by rfl),
    evalExtTerm_app_term rfl headClass_extFalse, evalExtTerm_app_term rfl headClass_extTrue,
    evalExtTerm_app_nonTerm (by rw [headClass_extBoolType]; decide),
    evalExtTerm_app_term rfl headClass_extFalse, evalExtTerm_app_term rfl headClass_extTrue,
    evalExtTerm_app_nonTerm (by rw [headClass_extBoolType]; decide),
    evalExtTerm_tvar, consVal_zero, evalExtTerm_extTrue, evalExtTerm_extFalse]

/-- `funExtWitnessF` and `funExtWitnessG` agree pointwise on `⟦bool⟧` (`SBpaper.tex:1487-1491`). -/
theorem evalExtTerm_funExtWitnessF_mul_eq_funExtWitnessG_mul
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) {b : LambdaId}
    (hb : b ∈ (evalExtCtor genIdRefl extBoolType ξ ρ).toSet) :
    evalExtTerm funExtWitnessF ρ * b = evalExtTerm funExtWitnessG ρ * b := by
  rw [evalExtTerm_funExtWitnessF_mul, evalExtTerm_funExtWitnessG_mul,
    evalExtCtor_extBoolType_genIdRefl] at *
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only [kComb_mul_mul,
    LambdaId.kStarComb_mul_mul, LambdaId.reflVal_mul, lamClass_const_refl_mul_mul,
    lamClass_lam_const_refl_mul_mul]

/-- `LambdaId.reflVal` witnesses pointwise equality of `funExtWitnessF` and `funExtWitnessG`. -/
theorem reflVal_mem_semIdSet_funExtWitness (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId)
    {b : LambdaId} (hb : b ∈ (evalExtCtor genIdRefl extBoolType ξ ρ).toSet) :
    LambdaId.reflVal ∈ semIdSet genIdRefl (evalExtCtor genIdRefl extBoolType ξ ρ).toSet
      (evalExtTerm funExtWitnessF ρ * b) (evalExtTerm funExtWitnessG ρ * b) := by
  have hf := mem_genIdRefl_of_closed (hasType_funExtWitnessF (cfg := cfgIdUIP) (exactConv := false))
    (hasType_extArr_any (hasType_extBoolType .nil) (hasType_extBoolType .nil)) (ξ := ξ) (ρ := ρ)
  rw [evalExtCtor_extArr_toSet, mem_arrowSet_iff] at hf
  rw [evalExtTerm_funExtWitnessF_mul_eq_funExtWitnessG_mul ξ ρ hb]
  exact reflVal_mem_semIdSet genIdRefl
    (evalExtTerm_funExtWitnessF_mul_eq_funExtWitnessG_mul ξ ρ hb ▸ hf b hb)

/-- In `LambdaId`, `evalExtTerm funExtWitnessF ρ ≠ evalExtTerm funExtWitnessG ρ`. -/
theorem evalExtTerm_funExtWitnessF_ne_funExtWitnessG (ρ : ℕ → LambdaId) :
    evalExtTerm funExtWitnessF ρ ≠ evalExtTerm funExtWitnessG ρ := by
  intro hEq; have hApp := congrArg (fun x ↦ x * iComb * kComb) hEq
  rw [evalExtTerm_funExtWitnessF_mul, evalExtTerm_funExtWitnessG_mul, iComb_mul, kComb_mul_mul,
    LambdaId.kStarComb_mul_mul] at hApp; exact LambdaId.kComb_ne_kStarComb.symm hApp

/-- **Lemma 5.9 (semantic)** (`\label{lem.funext}`, `SBpaper.tex:1464-1496`). -/
theorem evalExtCtor_funExt_bool_eq_empty (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    (evalExtCtor genIdRefl (funExtType extBoolType extBoolType) ξ ρ).toSet = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro q hq
  have hBA := hasType_extArr_any (hasType_extBoolType (cfg := cfgIdUIP) (exactConv := false) .nil)
    (hasType_extBoolType .nil)
  have hfM := mem_genIdRefl_of_closed (hasType_funExtWitnessF (exactConv := false)) hBA
    (ξ := ξ) (ρ := ρ)
  have hgM := mem_genIdRefl_of_closed (hasType_funExtWitnessG (exactConv := false)) hBA
    (ξ := ξ) (ρ := ρ)
  rw [extArr_def, shiftT1_def, ren_extBoolType] at hfM hgM
  rw [funExtType_def, evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff] at hq
  have hq1 := hq _ hfM
  rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff] at hq1
  have hq2 := hq1 _ (by rwa [evalExtCtor_shiftT1])
  rw [evalExtCtor_extArr_toSet, mem_arrowSet_iff] at hq2
  have hId := hq2 LambdaId.reflVal (by
    rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff]; intro b hb
    rw [evalExtCtor_shiftT1, evalExtCtor_shiftT1] at hb
    rw [LambdaId.reflVal_mul, evalExtCtor_idTy, ConstructorVal.toSet_polyset,
      evalExtTerm_app_term rfl (by simp), evalExtTerm_app_term rfl (by simp)]
    simp only [evalExtTerm_tvar, consVal_zero, consVal_succ, ren_extBoolType,
      evalExtCtor_extBoolType_genIdRefl]
    simpa [evalExtCtor_extBoolType_genIdRefl] using reflVal_mem_semIdSet_funExtWitness ξ ρ hb)
  simp only [evalExtCtor_idTy, ConstructorVal.toSet_polyset, evalExtTerm_tvar,
    consVal_zero, consVal_succ] at hId
  exact evalExtTerm_funExtWitnessF_ne_funExtWitnessG ρ (eq_of_mem_semIdSet hId)

/-- **Lemma 5.9 (syntactic)** (`\label{lem.funext}`, `SBpaper.tex:1464-1496`). -/
theorem not_exists_hasType_funExt_bool (exactConv : Bool) :
    ¬ ∃ M : ExtTerm, HasType cfgIdUIP exactConv [] M (funExtType extBoolType extBoolType) :=
  not_exists_hasType_of_empty exactConv (hasType_funExt_bool rfl) (fun _ ↦ .polyset ∅)
    (fun _ ↦ LambdaId.reflVal) (evalExtCtor_funExt_bool_eq_empty _ _)
end FunExtFailure

section InductionAndChurchNat
/-- Second-order induction formula for `(N, z, s)` in `ExtTerm`. -/
def extIndNatFor (N z s : ExtTerm) : ExtTerm :=
  .pi .ctor (.pi .term N .star) (extArr (.app (.cvar 0) (shiftC1 z)) (extArr (.pi .term (shiftC1 N)
    (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app (shiftT1 (shiftC1 s)) (.tvar 0)))))
    (.pi .term (shiftC1 N) (.app (.cvar 0) (.tvar 0)))))
theorem extIndNatFor_def (N z s : ExtTerm) : extIndNatFor N z s = .pi .ctor (.pi .term N .star)
    (extArr (.app (.cvar 0) (shiftC1 z)) (extArr (.pi .term (shiftC1 N)
      (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app (shiftT1 (shiftC1 s)) (.tvar 0)))))
      (.pi .term (shiftC1 N) (.app (.cvar 0) (.tvar 0))))) := by rfl
@[simp, grind =] theorem headClass_extIndNatFor (N z s : ExtTerm) :
    headClass (extIndNatFor N z s) = .ctor := by rfl

/-- Well-formedness of `extIndNatFor N z s : ⋆`. -/
theorem hasType_extIndNatFor {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx} {N z s : ExtTerm}
    (hN : HasType cfg exactConv Γ N .star) (hz : HasType cfg exactConv Γ z N)
    (hs : HasType cfg exactConv Γ s (extArr N N)) :
    HasType cfg exactConv Γ (extIndNatFor N z s) .star := by
  have hK := HasType.piTK hN (.ax (.consTerm hN.wfCtx hN))
  have hwf1 := WfCtx.consCtor hN.wfCtx hK; have hN1 := hasType_weakenCtor_star hN hK
  have hP1 := HasType.varCtor (n := 0) hwf1 rfl
  rw [shiftC1_def, ren_pi_term, ren_star, ← shiftC1_def] at hP1
  have hP2 := hasType_weakenTerm_any hP1 hN1
  rw [shiftT1_def (M := .cvar 0), ren_cvar, id_eq, shiftT1_def, ren_pi_term, ren_star,
    ← shiftT1_def] at hP2
  have hs2 := hasType_weakenTerm_any (hasType_weakenCtor_any hs hK) hN1
  rw [shiftC1_extArr, shiftT1_extArr] at hs2
  have hy2 := HasType.varTerm (n := 0) (WfCtx.consTerm hwf1 hN1) rfl
  have hPy2 := hasType_appTerm_star (.cvar 0) (.tvar 0) hP2 hy2; rw [extIndNatFor_def]
  exact .piCT hK (hasType_extArr_any (hasType_appTerm_star (.cvar 0) (shiftC1 z) hP1
    (hasType_weakenCtor_any hz hK)) (hasType_extArr_any (.piTT hN1 (hasType_extArr_any hPy2
      (hasType_appTerm_star (.cvar 0) (.app (shiftT1 (shiftC1 s)) (.tvar 0)) hP2
        (hasType_appArr hs2 hy2)))) (.piTT hN1 hPy2)))

/-- Semantic evaluation of `extIndNatFor N z s` recovers `semIndNat` when `headClass s = .term`. -/
theorem evalExtCtor_extIndNatFor_toSet (P : PolysetStructure LambdaId)
    (N z s : ExtTerm) (hs : headClass s = .term)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    (evalExtCtor P (extIndNatFor N z s) ξ ρ).toSet =
      semIndNat P (evalExtCtor P N ξ ρ).toSet (evalExtTerm z ρ) (evalExtTerm s ρ) := by
  rw [extIndNatFor_def, evalExtCtor_pi_ctor, ConstructorVal.toSet_polyset,
    evalExtKind_pi_term_kind P rfl, semIndNat_eq_iInter_constructorVal]
  ext q; simp only [Set.mem_iInter, evalExtKind_star]; refine forall₂_congr fun c _ ↦ ?_
  have hs' : headClass (shiftT1 (shiftC1 s)) = .term := by
    rw [headClass_shiftT1, headClass_shiftC1]; exact hs
  simp only [evalExtCtor_extArr_toSet, mem_arrowSet_iff, evalExtCtor_app, evalExtCtor_cvar,
    consVal_zero, evalExtTerm_shiftC1, evalExtCtor_pi_term, evalExtCtor_shiftC1,
    ConstructorVal.toSet_polyset, evalExtTerm_tvar]
  rw [depProd_congr fun t _ ↦ by rw [evalExtTerm_app_term hs' rfl, evalExtTerm_shiftT1,
    evalExtTerm_shiftC1, evalExtTerm_tvar, consVal_zero]]

private theorem evalExtCtor_extIndNatFor_eq_empty_of_not_range {N z s : ExtTerm}
    (hN : HasType cfgIdUIP false [] N .star) (hz : HasType cfgIdUIP false [] z N)
    (hs : HasType cfgIdUIP false [] s (extArr N N)) (ξ ρ) (hNotRange : LambdaId.reflVal ∉
      Set.range (fun n : ℕ ↦ (fun x ↦ evalExtTerm s ρ * x)^[n] (evalExtTerm z ρ))) :
    (evalExtCtor genIdRefl (extIndNatFor N z s) ξ ρ).toSet = ∅ := by
  have hsmem := mem_genIdRefl_of_closed hs (hasType_extArr_any hN hN) (ξ := ξ) (ρ := ρ)
  have hNmem : (evalExtCtor genIdRefl N ξ ρ).toSet ∈ genIdRefl := by
    have h := (soundness_id_uip genIdRefl hasWellDefinedId_genIdRefl rfl hN
      ((modelsCtx_nil genIdRefl ξ ρ).mpr trivial)).2.1 (.ax .nil)
    rw [evalExtKind_star] at h; exact ConstructorVal.toSet_mem_of_mem_star h
  rw [evalExtCtor_extArr_toSet] at hsmem
  rw [evalExtCtor_extIndNatFor_toSet genIdRefl N z s
    (headClass_term hs (hasType_extArr_any hN hN)), genIdRefl_def]
  exact semIndNat_eq_empty_of_mem_generated_not_range reflVal_singleton_closed
    (by simpa [genIdRefl_def] using hNmem) (mem_genIdRefl_of_closed hz hN) hsmem
    (Set.mem_singleton LambdaId.reflVal) hNotRange

/-- Church natural-number type $\mathsf{nat}$ in `ExtTerm`. -/
def extNatType : ExtTerm :=
  .pi .ctor .star (extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0)) (.cvar 0)))
theorem extNatType_def : extNatType =
    .pi .ctor .star (extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0)) (.cvar 0))) := by rfl
@[simp, grind =] theorem headClass_extNatType : headClass extNatType = .ctor := by rfl
@[simp, grind =] theorem ren_extNatType (rt rc : ℕ → ℕ) :
    ren rt rc extNatType = extNatType := by rfl
@[simp, grind =] theorem subst_extNatType (st sc : ℕ → ExtTerm) :
    subst st sc extNatType = extNatType := by rfl
private lemma shiftT1_extNatType : shiftT1 extNatType = extNatType := by
  rw [shiftT1_def, ren_extNatType]
private lemma shiftC1_extNatType : shiftC1 extNatType = extNatType := by
  rw [shiftC1_def, ren_extNatType]

/-- Church zero $\mathsf{zero}$ in `ExtTerm`. -/
def extZero : ExtTerm :=
  .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0)) (.tvar 1)))
theorem extZero_def : extZero = .lam .ctor .star
    (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0)) (.tvar 1))) := by rfl
@[simp, grind =] theorem headClass_extZero : headClass extZero = .term := by rfl
@[simp, grind =] theorem ren_extZero (rt rc : ℕ → ℕ) : ren rt rc extZero = extZero := by rfl
@[simp, grind =] theorem subst_extZero (st sc : ℕ → ExtTerm) :
    subst st sc extZero = extZero := by rfl

/-- Church successor $\mathsf{succ}$ in `ExtTerm`. -/
def extSucc : ExtTerm := .lam .term extNatType (.lam .ctor .star (.lam .term (.cvar 0)
  (.lam .term (extArr (.cvar 0) (.cvar 0))
    (.app (.tvar 0) (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0))))))
theorem extSucc_def : extSucc = .lam .term extNatType (.lam .ctor .star (.lam .term (.cvar 0)
    (.lam .term (extArr (.cvar 0) (.cvar 0))
      (.app (.tvar 0) (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0)))))) := by rfl
@[simp, grind =] theorem headClass_extSucc : headClass extSucc = .term := by rfl
@[simp, grind =] theorem ren_extSucc (rt rc : ℕ → ℕ) : ren rt rc extSucc = extSucc := by rfl
@[simp, grind =] theorem subst_extSucc (st sc : ℕ → ExtTerm) :
    subst st sc extSucc = extSucc := by rfl

/-- Induction principle type `extIndNatType := extIndNatFor extNatType extZero extSucc`. -/
def extIndNatType : ExtTerm := extIndNatFor extNatType extZero extSucc
theorem extIndNatType_def : extIndNatType = extIndNatFor extNatType extZero extSucc := by rfl
@[simp, grind =] theorem headClass_extIndNatType : headClass extIndNatType = .ctor := by rfl

private lemma hasType_natAppCtor0 {cfg exactConv Γ M} (hM : HasType cfg exactConv Γ M extNatType)
    (hc : HasType cfg exactConv Γ (.cvar 0) .star) : HasType cfg exactConv Γ (.app M (.cvar 0))
      (extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0)) (.cvar 0))) := by
  simpa [substC0_def, subst_extArr, subst_cvar] using
    HasType.appCtor (hasType_cast hM extNatType_def) hc

/-- Closed typing $\vdash \mathsf{nat} : \star$. -/
theorem hasType_extNatType {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extNatType .star := by
  have hc0 : HasType cfg exactConv [(.ctor, .star)] (.cvar 0) .star :=
    .varCtor (n := 0) (.consCtor .nil (.ax .nil)) rfl
  rw [extNatType_def]
  exact .piCT (.ax .nil)
    (hasType_extArr_any hc0 (hasType_extArr_any (hasType_extArr_any hc0 hc0) hc0))

/-- Closed typing $\vdash \mathsf{zero} : \mathsf{nat}$. -/
theorem hasType_extZero {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extZero extNatType := by
  have hc0 : HasType cfg exactConv [(.ctor, .star)] (.cvar 0) .star :=
    .varCtor (n := 0) (.consCtor .nil (.ax .nil)) rfl
  rw [extZero_def, extNatType_def]
  exact hasType_lam_iterArr .nil hc0 (shiftT1_cvar 0)
    (.varTerm (n := 1) (wfCtx_iterCtx .nil) (by simp [iterCtx, shiftT1_def]))

/-- Closed typing $\vdash \mathsf{succ} : \mathsf{nat} \to \mathsf{nat}$. -/
theorem hasType_extSucc {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extSucc (extArr extNatType extNatType) := by
  have hNat := hasType_extNatType (cfg := cfg) (exactConv := exactConv)
  have hwf1 := WfCtx.consTerm .nil hNat; have hwf4 := wfCtx_iterCtx hwf1
  have hc0_1 : HasType cfg exactConv [(.ctor, .star), (.term, extNatType)] (.cvar 0) .star :=
    .varCtor (n := 0) (.consCtor hwf1 (.ax hwf1)) rfl
  have hnα := hasType_natAppCtor0 (.varTerm (n := 2) hwf4
    (by simp [iterCtx, shiftT1_def, shiftC1_def]) : HasType cfg exactConv _ (.tvar 2) extNatType)
    (.varCtor (n := 0) hwf4 rfl)
  have hf : HasType cfg exactConv (iterCtx [(.term, extNatType)]) (.tvar 0)
      (extArr (.cvar 0) (.cvar 0)) := .varTerm (n := 0) hwf4 (by simp [iterCtx, shiftT1_def])
  have hLam := hasType_lam_iterArr hwf1 hc0_1 (shiftT1_cvar 0) (hasType_appArr hf (hasType_appArr
    (hasType_appArr hnα (.varTerm (n := 1) hwf4 (by simp [iterCtx, shiftT1_def]))) hf))
  rw [← extNatType_def] at hLam; rw [extSucc_def]
  exact hasType_lamArrTT hNat hNat (by rwa [shiftT1_extNatType])

/-- Closed formation $\vdash \mathsf{ind}_{\mathsf{nat}} : \star$. -/
theorem hasType_extIndNatType {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extIndNatType .star :=
  hasType_extIndNatFor hasType_extNatType hasType_extZero hasType_extSucc

private theorem evalExtTerm_extZero_mul_mul (ρ : ℕ → LambdaId) (a f : LambdaId) :
    evalExtTerm extZero ρ * a * f = a := by
  rw [extZero_def, evalExtTerm_lam_ctor, evalExtTerm_lam_term_mul (by rfl),
    evalExtTerm_lam_term_mul (by rfl), evalExtTerm_tvar, consVal_succ, consVal_zero]

private theorem evalExtTerm_extSucc_mul_mul_mul (ρ : ℕ → LambdaId) (m a f : LambdaId) :
    evalExtTerm extSucc ρ * m * a * f = f * (m * a * f) := by
  rw [extSucc_def, evalExtTerm_lam_term_mul (by rfl), evalExtTerm_lam_ctor,
    evalExtTerm_lam_term_mul (by rfl), evalExtTerm_lam_term_mul (by rfl),
    evalExtTerm_app_term rfl rfl, evalExtTerm_app_term rfl rfl, evalExtTerm_app_term rfl rfl,
    evalExtTerm_app_nonTerm (by rw [headClass_cvar]; decide)]
  simp only [evalExtTerm_tvar, consVal_zero, consVal_succ]

/-- **Lemma 5.10 (Church numerals, semantic)** (`\label{lem.no-ind}`, `SBpaper.tex:1498-1507`). -/
theorem evalExtCtor_extIndNatType_genIdRefl_eq_empty (ξ : ℕ → ConstructorVal LambdaId)
    (ρ : ℕ → LambdaId) : (evalExtCtor genIdRefl extIndNatType ξ ρ).toSet = ∅ := by
  let iter := evalExtTerm (.lam .term .star (.lam .term .star (.lam .term .star
    (.app (.app (.tvar 0) (.tvar 2)) (.tvar 1))))) ρ
  have hIter : ∀ a f m : LambdaId, iter * a * f * m = m * a * f := fun a f m ↦ by
    rw [evalExtTerm_lam_term_mul (by rfl), evalExtTerm_lam_term_mul (by rfl),
      evalExtTerm_lam_term_mul (by rfl), evalExtTerm_app_term rfl rfl,
      evalExtTerm_app_term rfl rfl]; simp only [evalExtTerm_tvar, consVal_zero, consVal_succ]
  rw [extIndNatType_def]
  exact evalExtCtor_extIndNatFor_eq_empty_of_not_range hasType_extNatType hasType_extZero
    hasType_extSucc ξ ρ fun ⟨n, hn⟩ ↦ LambdaId.ne_reflVal_of_iterator _ _ iter
      (fun a f ↦ by rw [hIter, evalExtTerm_extZero_mul_mul]) (fun a f k ↦ by
        rw [hIter, hIter, Function.iterate_succ_apply', evalExtTerm_extSucc_mul_mul_mul]) n hn

/-- **Lemma 5.10 (Church numerals, syntactic)** (`\label{lem.no-ind}`, `SBpaper.tex:1498-1507`). -/
theorem not_exists_hasType_extIndNatType (exactConv : Bool) :
    ¬ ∃ M : ExtTerm, HasType cfgIdUIP exactConv [] M extIndNatType :=
  not_exists_hasType_of_empty exactConv hasType_extIndNatType (fun _ ↦ .polyset ∅)
    (fun _ ↦ LambdaId.reflVal) (evalExtCtor_extIndNatType_genIdRefl_eq_empty _ _)
end InductionAndChurchNat

section RelativizedNat
/-- Inductive predicate $\mathsf{Ind}\,x$ (`SBpaper.tex:383-384`). -/
def extIndPred (x : ExtTerm) : ExtTerm :=
  .pi .ctor (extArr extNatType .star) (extArr (.app (.cvar 0) extZero) (extArr (.pi .term
    extNatType (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app extSucc (.tvar 0)))))
    (.app (.cvar 0) (shiftC1 x))))
theorem extIndPred_def (x : ExtTerm) : extIndPred x = .pi .ctor (extArr extNatType .star)
    (extArr (.app (.cvar 0) extZero) (extArr (.pi .term extNatType
      (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app extSucc (.tvar 0)))))
      (.app (.cvar 0) (shiftC1 x)))) := by rfl
@[simp, grind =] theorem headClass_extIndPred (x : ExtTerm) :
    headClass (extIndPred x) = .ctor := by rfl
@[simp, grind =] theorem ren_extIndPred (rt rc : ℕ → ℕ) (x : ExtTerm) :
    ren rt rc (extIndPred x) = extIndPred (ren rt rc x) := by
  simp only [extIndPred_def, ren_pi_ctor, ren_extArr, ren_extNatType, ren_star, ren_app, ren_cvar,
    liftRen_zero, ren_extZero, ren_pi_term, ren_tvar, ren_extSucc]
  congr 4; simp only [shiftC1_def, ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) x
@[simp, grind =] theorem subst_extIndPred (st sc : ℕ → ExtTerm) (x : ExtTerm) :
    subst st sc (extIndPred x) = extIndPred (subst st sc x) := by
  simp only [extIndPred_def, subst_pi_ctor, subst_extArr, subst_extNatType, subst_star, subst_app,
    subst_cvar, liftSubstC_zero, subst_extZero, subst_pi_term, subst_tvar, liftSubstT_zero,
    subst_extSucc, shiftC1_subst, shiftT1_liftSubstC_zero]

/-- Second-order dependent term-existential $\exists x : \sigma.\, \tau$ (`SBpaper.tex:389-390`). -/
def extDepExists (σ τ : ExtTerm) : ExtTerm :=
  .pi .ctor .star (extArr (.pi .term (shiftC1 σ) (extArr (shiftC1 τ) (.cvar 0))) (.cvar 0))
theorem extDepExists_def (σ τ : ExtTerm) : extDepExists σ τ = .pi .ctor .star
    (extArr (.pi .term (shiftC1 σ) (extArr (shiftC1 τ) (.cvar 0))) (.cvar 0)) := by rfl
@[simp, grind =] theorem headClass_extDepExists (σ τ : ExtTerm) :
    headClass (extDepExists σ τ) = .ctor := by rfl

/-- Relativized natural-number type $N := \exists x : \mathsf{nat}.\, \mathsf{Ind}\,x$
(`SBpaper.tex:385-386`). -/
def extRelNatType : ExtTerm := extDepExists extNatType (extIndPred (.tvar 0))
theorem extRelNatType_def : extRelNatType = extDepExists extNatType (extIndPred (.tvar 0)) := by rfl
@[simp, grind =] theorem headClass_extRelNatType : headClass extRelNatType = .ctor := by rfl
@[simp, grind =] theorem ren_extRelNatType (rt rc : ℕ → ℕ) :
    ren rt rc extRelNatType = extRelNatType := by rfl

/-- Proof term $q_{\mathsf{zero}} : \mathsf{Ind}\,\mathsf{zero}$ (`SBpaper.tex:401`). -/
def extQZero : ExtTerm :=
  .lam .ctor (extArr extNatType .star) (.lam .term (.app (.cvar 0) extZero)
    (.lam .term (.pi .term extNatType
      (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app extSucc (.tvar 0))))) (.tvar 1)))
theorem extQZero_def : extQZero = .lam .ctor (extArr extNatType .star)
    (.lam .term (.app (.cvar 0) extZero) (.lam .term (.pi .term extNatType
      (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app extSucc (.tvar 0))))) (.tvar 1))) :=
  by rfl
@[simp, grind =] theorem headClass_extQZero : headClass extQZero = .term := by rfl

/-- Proof term $q_{\mathsf{succ}}$ (`SBpaper.tex:402-403`). -/
def extQSucc : ExtTerm :=
  .lam .term extNatType (.lam .term (extIndPred (.tvar 0)) (.lam .ctor (extArr extNatType .star)
    (.lam .term (.app (.cvar 0) extZero) (.lam .term (.pi .term extNatType
      (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app extSucc (.tvar 0)))))
      (.app (.app (.tvar 0) (.tvar 3))
        (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0)))))))
theorem extQSucc_def : extQSucc = .lam .term extNatType (.lam .term (extIndPred (.tvar 0))
    (.lam .ctor (extArr extNatType .star) (.lam .term (.app (.cvar 0) extZero)
      (.lam .term (.pi .term extNatType
        (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app extSucc (.tvar 0)))))
        (.app (.app (.tvar 0) (.tvar 3))
          (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0))))))) := by rfl
@[simp, grind =] theorem headClass_extQSucc : headClass extQSucc = .term := by rfl

/-- Relativized zero $\underline{\mathsf{0}}$ (`SBpaper.tex:394-395`). -/
def extRelZero : ExtTerm :=
  .lam .ctor .star (.lam .term (.pi .term extNatType (extArr (extIndPred (.tvar 0)) (.cvar 0)))
    (.app (.app (.tvar 0) extZero) extQZero))
theorem extRelZero_def : extRelZero = .lam .ctor .star
    (.lam .term (.pi .term extNatType (extArr (extIndPred (.tvar 0)) (.cvar 0)))
      (.app (.app (.tvar 0) extZero) extQZero)) := by rfl
@[simp, grind =] theorem headClass_extRelZero : headClass extRelZero = .term := by rfl

/-- Relativized successor $\underline{\mathsf{succ}} : N \to N$ (`SBpaper.tex:396-399`). -/
def extRelSucc : ExtTerm :=
  .lam .term extRelNatType (.app (.app (.tvar 0) extRelNatType) (.lam .term extNatType
    (.lam .term (extIndPred (.tvar 0)) (.lam .ctor .star
      (.lam .term (.pi .term extNatType (extArr (extIndPred (.tvar 0)) (.cvar 0)))
        (.app (.app (.tvar 0) (.app extSucc (.tvar 2)))
          (.app (.app extQSucc (.tvar 2)) (.tvar 1))))))))
theorem extRelSucc_def : extRelSucc = .lam .term extRelNatType
    (.app (.app (.tvar 0) extRelNatType) (.lam .term extNatType (.lam .term (extIndPred (.tvar 0))
      (.lam .ctor .star (.lam .term (.pi .term extNatType (extArr (extIndPred (.tvar 0)) (.cvar 0)))
        (.app (.app (.tvar 0) (.app extSucc (.tvar 2)))
          (.app (.app extQSucc (.tvar 2)) (.tvar 1)))))))) := by rfl
@[simp, grind =] theorem headClass_extRelSucc : headClass extRelSucc = .term := by rfl

/-- Induction principle type for relativized natural numbers. -/
def extIndRelNatType : ExtTerm := extIndNatFor extRelNatType extRelZero extRelSucc
theorem extIndRelNatType_def :
    extIndRelNatType = extIndNatFor extRelNatType extRelZero extRelSucc := by rfl
@[simp, grind =] theorem headClass_extIndRelNatType : headClass extIndRelNatType = .ctor := by rfl

private def indStepTy : ExtTerm :=
  .pi .term extNatType (extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app extSucc (.tvar 0))))
private def relHTy : ExtTerm := .pi .term extNatType (extArr (extIndPred (.tvar 0)) (.cvar 0))
private theorem hasType_indPred_dom {cfg exactConv Γ} (hwf : WfCtx cfg exactConv Γ) :
    HasType cfg exactConv Γ (extArr extNatType .star) .box :=
  let hN := weaken_closed hwf (hasType_extNatType (cfg := cfg) (exactConv := exactConv))
  by rw [extArr_def]; exact .piTK hN (.ax (.consTerm hwf hN))
private theorem hasType_cvar0_ind {cfg exactConv Γ}
    (hwf1 : WfCtx cfg exactConv ((.ctor, extArr extNatType .star) :: Γ)) : HasType cfg exactConv
      ((.ctor, extArr extNatType .star) :: Γ) (.cvar 0) (.pi .term extNatType .star) := by
  have h := HasType.varCtor (n := 0) hwf1 rfl; rwa [shiftC1_def, extArr_def, shiftT1_def] at h
private theorem hasType_indStepTy {cfg exactConv Γ}
    (hwf1 : WfCtx cfg exactConv ((.ctor, extArr extNatType .star) :: Γ)) :
    HasType cfg exactConv ((.ctor, extArr extNatType .star) :: Γ) indStepTy .star := by
  have hNat1 := weaken_closed hwf1 (hasType_extNatType (cfg := cfg) (exactConv := exactConv))
  have hwf2 := WfCtx.consTerm hwf1 hNat1
  have hP2 := hasType_weakenTerm_any (hasType_cvar0_ind hwf1) hNat1
  rw [shiftT1_def (M := .cvar 0), ren_cvar, id_eq, shiftT1_def, ren_pi_term, ren_extNatType,
    ren_star] at hP2
  have hy := HasType.varTerm (n := 0) hwf2 rfl
  exact .piTT hNat1 (hasType_extArr_any (hasType_appTerm_star (.cvar 0) (.tvar 0) hP2 hy)
    (hasType_appTerm_star (.cvar 0) (.app extSucc (.tvar 0)) hP2
      (hasType_appArr (weaken_closed hwf2 hasType_extSucc) hy)))

/-- Formation of `extIndPred x : ⋆` when `Γ ⊢ x : extNatType`. -/
theorem hasType_extIndPred {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx} {x : ExtTerm}
    (hx : HasType cfg exactConv Γ x extNatType) : HasType cfg exactConv Γ (extIndPred x) .star := by
  have hK := hasType_indPred_dom hx.wfCtx; have hwf1 := WfCtx.consCtor hx.wfCtx hK
  have hP1 := hasType_cvar0_ind hwf1
  have hx1 := hasType_weakenCtor_any hx hK
  rw [shiftC1_def (M := extNatType), ren_extNatType] at hx1; rw [extIndPred_def]
  exact .piCT hK (hasType_extArr_any (hasType_appTerm_star (.cvar 0) extZero hP1
    (weaken_closed hwf1 hasType_extZero)) (hasType_extArr_any (hasType_indStepTy hwf1)
    (hasType_appTerm_star (.cvar 0) (shiftC1 x) hP1 hx1)))

private theorem hasType_relHTy {cfg exactConv Γ}
    (hwf1 : WfCtx cfg exactConv ((.ctor, .star) :: Γ)) :
    HasType cfg exactConv ((.ctor, .star) :: Γ) relHTy .star :=
  have hNat1 := weaken_closed hwf1 (hasType_extNatType (cfg := cfg) (exactConv := exactConv))
  let hwf1n := WfCtx.consTerm hwf1 hNat1
  .piTT hNat1 (hasType_extArr_any (hasType_extIndPred (.varTerm (n := 0) hwf1n rfl))
    (.varCtor (n := 0) hwf1n rfl))
private theorem hasType_lam_indPred {cfg exactConv Γ x body}
    (hx : HasType cfg exactConv Γ x extNatType)
    (hb : HasType cfg exactConv ((.term, indStepTy) :: (.term, .app (.cvar 0) extZero) ::
      (.ctor, extArr extNatType .star) :: Γ) body
      (.app (.cvar 0) (shiftT1 (shiftT1 (shiftC1 x))))) :
    HasType cfg exactConv Γ (.lam .ctor (extArr extNatType .star)
      (.lam .term (.app (.cvar 0) extZero) (.lam .term indStepTy body))) (extIndPred x) := by
  have hK := hasType_indPred_dom hx.wfCtx; have hwf1 := WfCtx.consCtor hx.wfCtx hK
  let Γ2 := (.term, ExtTerm.app (.cvar 0) extZero) :: (.ctor, extArr extNatType .star) :: Γ
  have hP1 := hasType_cvar0_ind hwf1
  have hPz1 := hasType_appTerm_star (.cvar 0) extZero hP1 (weaken_closed hwf1 hasType_extZero)
  have hS1 := hasType_indStepTy hwf1
  have hPx1 := hasType_appTerm_star (.cvar 0) (shiftC1 x) hP1
    (by simpa [shiftC1_def] using hasType_weakenCtor_any hx hK)
  have hS2 : HasType cfg exactConv Γ2 indStepTy .star := by
    simpa [indStepTy, shiftT1_def] using hasType_weakenTerm_star hS1 hPz1
  have hPx2 : HasType cfg exactConv Γ2 (.app (.cvar 0) (shiftT1 (shiftC1 x))) .star := by
    simpa [shiftT1_def] using hasType_weakenTerm_star hPx1 hPz1
  rw [extIndPred_def]
  refine .lamCtor (by simpa [extIndPred_def] using hasType_extIndPred hx)
    (hasType_lamArrTT hPz1 (hasType_extArr_any hS1 hPx1) ?_)
  simpa [indStepTy, shiftT1_def, shiftC1_def] using
    hasType_lamArrTT hS2 hPx2 (by simpa [shiftT1_def] using hb)
private theorem hasType_lam_extRelNat {cfg exactConv Γ body} (hwf : WfCtx cfg exactConv Γ)
    (hRN : HasType cfg exactConv Γ (.pi .ctor .star (extArr relHTy (.cvar 0))) .star)
    (hb : HasType cfg exactConv ((.term, relHTy) :: (.ctor, .star) :: Γ) body (.cvar 0)) :
    HasType cfg exactConv Γ (.lam .ctor .star (.lam .term relHTy body)) extRelNatType := by
  have hwf1 := WfCtx.consCtor hwf (.ax hwf); rw [extRelNatType_def, extDepExists_def]
  exact .lamCtor (by simpa [relHTy, shiftC1_def] using hRN) (hasType_lamArrTT (hasType_relHTy hwf1)
    (.varCtor (n := 0) hwf1 rfl) (by simpa [shiftT1_def] using hb))
private lemma hasType_app_relHTy {cfg exactConv Γ x}
    (hwf : WfCtx cfg exactConv ((.term, relHTy) :: (.ctor, .star) :: Γ))
    (hx : HasType cfg exactConv ((.term, relHTy) :: (.ctor, .star) :: Γ) x extNatType) :
    HasType cfg exactConv ((.term, relHTy) :: (.ctor, .star) :: Γ) (.app (.tvar 0) x)
      (extArr (extIndPred x) (.cvar 0)) := by
  have h0 : HasType cfg exactConv ((.term, relHTy) :: (.ctor, .star) :: Γ) (.tvar 0) relHTy :=
    .varTerm (n := 0) hwf rfl
  simpa [relHTy, substT0_def] using HasType.appTerm h0 hx

/-- Closed typing $\vdash N : \star$ for relativized numerals. -/
theorem hasType_extRelNatType {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extRelNatType .star := by
  have hwf1 : WfCtx cfg exactConv [(.ctor, .star)] := .consCtor .nil (.ax .nil)
  have hNat1 := weaken_closed hwf1 (hasType_extNatType (cfg := cfg) (exactConv := exactConv))
  let Γ2 : ExtCtx := [(.term, shiftC1 extNatType), (.ctor, .star)]
  have hwf2 := WfCtx.consTerm hwf1 (by simpa [shiftC1_extNatType] using hNat1)
  have hInd : HasType cfg exactConv Γ2 (shiftC1 (extIndPred (.tvar 0))) .star := by
    simpa [Γ2, shiftC1_def] using hasType_extIndPred (.varTerm (n := 0) hwf2 rfl)
  rw [extRelNatType_def, extDepExists_def]
  exact .piCT (.ax .nil) (hasType_extArr_any (.piTT (by simpa [shiftC1_def] using hNat1)
    (hasType_extArr_any hInd (.varCtor (n := 0) hwf2 rfl))) (.varCtor (n := 0) hwf1 rfl))

/-- Closed typing $\vdash q_{\mathsf{zero}} : \mathsf{Ind}\,\mathsf{zero}$. -/
theorem hasType_extQZero {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extQZero (extIndPred extZero) := by
  have hZ := hasType_extZero (cfg := cfg) (exactConv := exactConv)
  have hwf1 : WfCtx cfg exactConv [(.ctor, extArr extNatType .star)] :=
    .consCtor .nil (hasType_indPred_dom .nil)
  have hPz := hasType_appTerm_star (.cvar 0) extZero (hasType_cvar0_ind hwf1)
    (weaken_closed hwf1 hZ)
  have hS2 : HasType cfg exactConv [(.term, .app (.cvar 0) extZero),
      (.ctor, extArr extNatType .star)] indStepTy .star := by
    simpa [indStepTy, shiftT1_def] using hasType_weakenTerm_star (hasType_indStepTy hwf1) hPz
  rw [extQZero_def]; refine hasType_lam_indPred hZ ?_
  simpa [shiftT1_def, shiftC1_def, ren_extZero] using
    HasType.varTerm (n := 1) (.consTerm (.consTerm hwf1 hPz) hS2) rfl

/-- Closed typing $\vdash q_{\mathsf{succ}} : \Pi x : \mathsf{nat}.\, \mathsf{Ind}\,x \to
\mathsf{Ind}\,(\mathsf{succ}\,x)$. -/
theorem hasType_extQSucc {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extQSucc (.pi .term extNatType
      (extArr (extIndPred (.tvar 0)) (extIndPred (.app extSucc (.tvar 0))))) := by
  have hNat := hasType_extNatType (cfg := cfg) (exactConv := exactConv)
  let Γ1 : ExtCtx := [(.term, extNatType)]; have hwf1 := WfCtx.consTerm .nil hNat
  have hIx1 := hasType_extIndPred (.varTerm (n := 0) hwf1 rfl)
  have hsx1 := hasType_appArr (weaken_closed hwf1 hasType_extSucc) (.varTerm (n := 0) hwf1 rfl)
  let Γ2 := (.term, extIndPred (.tvar 0)) :: Γ1; have hwf2 := WfCtx.consTerm hwf1 hIx1
  have hsx2 := hasType_appArr (weaken_closed hwf2 hasType_extSucc) (.varTerm (n := 1) hwf2 rfl)
  let Γ3 := (.ctor, extArr extNatType .star) :: Γ2
  have hwf3 := WfCtx.consCtor hwf2 (hasType_indPred_dom hwf2)
  have hPz3 := hasType_appTerm_star (.cvar 0) extZero (hasType_cvar0_ind hwf3)
    (weaken_closed hwf3 hasType_extZero)
  have hS4 : HasType cfg exactConv ((.term, .app (.cvar 0) extZero) :: Γ3) indStepTy .star := by
    simpa [indStepTy, shiftT1_def] using hasType_weakenTerm_star (hasType_indStepTy hwf3) hPz3
  let Γ5 := (.term, indStepTy) :: (.term, .app (.cvar 0) extZero) :: Γ3
  have hwf5 := WfCtx.consTerm (.consTerm hwf3 hPz3) hS4
  have hp5 : HasType cfg exactConv Γ5 (.tvar 2) (extIndPred (.tvar 3)) :=
    .varTerm (n := 2) hwf5 (by simp [Γ5, Γ3, Γ2, Γ1, shiftT1_def, shiftC1_def])
  have hs5 : HasType cfg exactConv Γ5 (.tvar 0) indStepTy := .varTerm (n := 0) hwf5 rfl
  have hsx5 : HasType cfg exactConv Γ5 (.app (.tvar 0) (.tvar 3))
      (extArr (.app (.cvar 0) (.tvar 3)) (.app (.cvar 0) (.app extSucc (.tvar 3)))) := by
    simpa [indStepTy, substT0_def, shiftT1_def] using
      HasType.appTerm (hasType_cast hs5 rfl) (.varTerm (n := 3) hwf5 rfl)
  have hpP5 : HasType cfg exactConv Γ5 (.app (.tvar 2) (.cvar 0))
      (extArr (.app (.cvar 0) extZero) (extArr indStepTy (.app (.cvar 0) (.tvar 3)))) := by
    simpa [indStepTy, substC0_def, shiftC1_def, shiftT1_def, subst_extArr, subst_app, subst_cvar,
      subst_pi_term, liftSubstT_zero] using
      HasType.appCtor (hasType_cast hp5 (extIndPred_def _)) (.varCtor (n := 0) hwf5 rfl)
  rw [extQSucc_def]; refine .lamTerm (.inl rfl) (.piTT hNat (hasType_extArr_any hIx1
    (hasType_extIndPred hsx1))) (hasType_lamArrTT hIx1 (hasType_extIndPred hsx1) ?_)
  simpa [indStepTy, shiftT1_def, shiftC1_def] using hasType_lam_indPred hsx2 (by
    simpa [shiftT1_def, shiftC1_def] using hasType_appArr hsx5
      (hasType_appArr (hasType_appArr hpP5 (.varTerm (n := 1) hwf5 rfl)) hs5))

/-- Closed typing $\vdash \underline{\mathsf{0}} : N$. -/
theorem hasType_extRelZero {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extRelZero extRelNatType := by
  have hwf1 : WfCtx cfg exactConv [(.ctor, .star)] := .consCtor .nil (.ax .nil)
  have hwf2 := WfCtx.consTerm hwf1 (hasType_relHTy hwf1)
  have hRN0 := hasType_extRelNatType (cfg := cfg) (exactConv := exactConv)
  rw [extRelNatType_def, extDepExists_def] at hRN0
  simp only [shiftC1_def, ren_extNatType, ren_extIndPred, ren_tvar] at hRN0
  rw [extRelZero_def]
  exact hasType_lam_extRelNat .nil hRN0 (hasType_appArr (hasType_app_relHTy hwf2
    (weaken_closed hwf2 hasType_extZero)) (weaken_closed hwf2 hasType_extQZero))

/-- Closed typing $\vdash \underline{\mathsf{succ}} : N \to N$. -/
theorem hasType_extRelSucc {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extRelSucc (extArr extRelNatType extRelNatType) := by
  have hRN := hasType_extRelNatType (cfg := cfg) (exactConv := exactConv)
  let Γ1 : ExtCtx := [(.term, extRelNatType)]; have hwf1 := WfCtx.consTerm .nil hRN
  have hnRN : HasType cfg exactConv Γ1 (.app (.tvar 0) extRelNatType)
      (extArr (.pi .term extNatType (extArr (extIndPred (.tvar 0)) extRelNatType))
        extRelNatType) := by
    have h0 := HasType.appCtor (hasType_cast (.varTerm (n := 0) hwf1 rfl :
      HasType cfg exactConv Γ1 (.tvar 0) extRelNatType)
        (by rw [extRelNatType_def, extDepExists_def]))
      (weaken_closed hwf1 hRN)
    rwa [substC0_def, subst_extArr, ← substC0_def] at h0
  let Γ2 := (.term, extNatType) :: Γ1
  have hwf2 := WfCtx.consTerm hwf1 (weaken_closed hwf1 hasType_extNatType)
  have hIx2 := hasType_extIndPred (.varTerm (n := 0) hwf2 rfl)
  let Γ3 := (.term, extIndPred (.tvar 0)) :: Γ2; have hwf3 := WfCtx.consTerm hwf2 hIx2
  have hwf4 := WfCtx.consCtor hwf3 (.ax hwf3)
  have hwf5 := WfCtx.consTerm hwf4 (hasType_relHTy hwf4)
  let Γ5 := (.term, relHTy) :: (.ctor, .star) :: Γ3
  have hx5 : HasType cfg exactConv Γ5 (.tvar 2) extNatType := .varTerm (n := 2) hwf5 rfl
  have hqsp : HasType cfg exactConv Γ5 (.app (.app extQSucc (.tvar 2)) (.tvar 1))
      (extIndPred (.app extSucc (.tvar 2))) := by
    simpa [substT0_def] using hasType_appArr
      (HasType.appTerm (weaken_closed hwf5 hasType_extQSucc) hx5) (.varTerm (n := 1) hwf5 rfl)
  have hRN2 := weaken_closed hwf2 hRN; have hRN3 := weaken_closed hwf3 hRN
  rw [extRelNatType_def, extDepExists_def] at hRN3
  simp only [shiftC1_def, ren_extNatType, ren_extIndPred, ren_tvar] at hRN3
  have hBody := hasType_appArr hnRN (.lamTerm (.inl rfl)
    (.piTT (weaken_closed hwf1 hasType_extNatType)
      (hasType_extArr_any hIx2 (by simpa [shiftT1_def] using hRN2)))
    (hasType_lamArrTT hIx2 (by simpa [shiftT1_def] using hRN2) (hasType_lam_extRelNat hwf3 hRN3
      (hasType_appArr (hasType_app_relHTy hwf5
        (hasType_appArr (weaken_closed hwf5 hasType_extSucc) hx5)) hqsp))))
  rw [extRelSucc_def]; exact hasType_lamArrTT hRN hRN (by simpa [shiftT1_def, relHTy] using hBody)

/-- Closed formation $\vdash \mathsf{ind}_{\mathsf{relNat}} : \star$. -/
theorem hasType_extIndRelNatType {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extIndRelNatType .star :=
  hasType_extIndNatFor hasType_extRelNatType hasType_extRelZero hasType_extRelSucc

private theorem evalExtTerm_extRelZero_mul (ρ : ℕ → LambdaId) (h : LambdaId) :
    evalExtTerm extRelZero ρ * h = h * evalExtTerm extZero ρ * evalExtTerm extQZero ρ := by
  rw [extRelZero_def, evalExtTerm_lam_ctor, evalExtTerm_lam_term_mul (by rfl),
    evalExtTerm_app_term rfl headClass_extQZero, evalExtTerm_app_term rfl headClass_extZero,
    evalExtTerm_tvar, consVal_zero, ← evalExtTerm_shiftT1 extZero h ρ,
    ← evalExtTerm_shiftT1 extQZero h ρ]; rfl
private def relStepTerm : ExtTerm :=
  .lam .term extNatType (.lam .term (extIndPred (.tvar 0)) (.lam .ctor .star (.lam .term relHTy
    (.app (.app (.tvar 0) (.app extSucc (.tvar 2))) (.app (.app extQSucc (.tvar 2)) (.tvar 1))))))
private theorem relStepTerm_mul (ρ : ℕ → LambdaId) (x p h : LambdaId) :
    evalExtTerm relStepTerm ρ * x * p * h =
      h * (evalExtTerm extSucc ρ * x) * (evalExtTerm extQSucc ρ * x * p) := by
  rw [relStepTerm, evalExtTerm_lam_term_mul (by rfl), evalExtTerm_lam_term_mul (by rfl),
    evalExtTerm_lam_ctor, evalExtTerm_lam_term_mul (by rfl), evalExtTerm_app_term rfl (by simp),
    evalExtTerm_app_term rfl (by simp), evalExtTerm_app_term headClass_extSucc rfl,
    evalExtTerm_app_term rfl rfl, evalExtTerm_app_term headClass_extQSucc rfl]
  simp only [evalExtTerm_tvar, consVal_zero, consVal_succ,
    evalExtTerm_consVal_of_shiftT1 (M := extSucc) rfl,
    evalExtTerm_consVal_of_shiftT1 (M := extQSucc) rfl]
private theorem evalExtTerm_extRelSucc_mul (ρ : ℕ → LambdaId) (m : LambdaId) :
    evalExtTerm extRelSucc ρ * m = m * evalExtTerm relStepTerm ρ := by
  rw [extRelSucc_def, evalExtTerm_lam_term_mul (by rfl), evalExtTerm_app_term rfl rfl,
    evalExtTerm_app_nonTerm (by simp), evalExtTerm_tvar, consVal_zero]
  exact congrArg (m * ·) (evalExtTerm_consVal_of_shiftT1 (M := relStepTerm) rfl m ρ)
private def relQSeq (ρ : ℕ → LambdaId) : ℕ → LambdaId
  | 0 => evalExtTerm extQZero ρ
  | n + 1 => evalExtTerm extQSucc ρ *
      ((fun x ↦ evalExtTerm extSucc ρ * x)^[n] (evalExtTerm extZero ρ)) * relQSeq ρ n
private theorem relNat_orbit_invariant (ρ : ℕ → LambdaId) (n : ℕ) (h : LambdaId) :
    ((fun y ↦ evalExtTerm extRelSucc ρ * y)^[n] (evalExtTerm extRelZero ρ)) * h =
      h * ((fun x ↦ evalExtTerm extSucc ρ * x)^[n] (evalExtTerm extZero ρ)) * relQSeq ρ n := by
  induction n generalizing h with
  | zero => simp only [Function.iterate_zero, id_eq, relQSeq, evalExtTerm_extRelZero_mul]
  | succ k ih => rw [Function.iterate_succ_apply', evalExtTerm_extRelSucc_mul,
      ih (evalExtTerm relStepTerm ρ), relStepTerm_mul, Function.iterate_succ_apply', relQSeq]

/-- **Lemma 5.10 (relativized numerals, semantic)** (`\label{lem.no-ind}`,
`SBpaper.tex:1498-1507`). -/
theorem evalExtCtor_extIndRelNatType_genIdRefl_eq_empty (ξ : ℕ → ConstructorVal LambdaId)
    (ρ : ℕ → LambdaId) : (evalExtCtor genIdRefl extIndRelNatType ξ ρ).toSet = ∅ := by
  let hTerm : ExtTerm :=
    .lam .term .star (.lam .term .star (.app (.app (.tvar 1) (.tvar 4)) (.tvar 3)))
  let iter := evalExtTerm
    (.lam .term .star (.lam .term .star (.lam .term .star (.app (.tvar 0) hTerm)))) ρ
  let hv a f m := evalExtTerm hTerm (consVal m (consVal f (consVal a ρ)))
  have hIter1 : ∀ a f m : LambdaId, iter * a * f * m = m * hv a f m := fun a f m ↦ by
    rw [evalExtTerm_lam_term_mul (by rfl), evalExtTerm_lam_term_mul (by rfl),
      evalExtTerm_lam_term_mul (by rfl), evalExtTerm_app_term rfl rfl,
      evalExtTerm_tvar, consVal_zero]
  have hIter2 : ∀ a f m x q : LambdaId, hv a f m * x * q = x * a * f := fun a f m x q ↦ by
    rw [evalExtTerm_lam_term_mul (by rfl), evalExtTerm_lam_term_mul (by rfl),
      evalExtTerm_app_term rfl rfl, evalExtTerm_app_term rfl rfl]
    simp only [evalExtTerm_tvar, consVal_zero, consVal_succ]
  rw [extIndRelNatType_def]
  refine evalExtCtor_extIndNatFor_eq_empty_of_not_range hasType_extRelNatType hasType_extRelZero
    hasType_extRelSucc ξ ρ fun ⟨n, hn⟩ ↦ LambdaId.ne_reflVal_of_iterator _ _ iter
      (fun a f ↦ by rw [hIter1, evalExtTerm_extRelZero_mul, hIter2, evalExtTerm_extZero_mul_mul])
      (fun a f k ↦ by rw [hIter1, hIter1, relNat_orbit_invariant, relNat_orbit_invariant, hIter2,
        hIter2, Function.iterate_succ_apply', evalExtTerm_extSucc_mul_mul_mul]) n hn

/-- **Lemma 5.10 (relativized numerals, syntactic)** (`\label{lem.no-ind}`,
`SBpaper.tex:1498-1507`). -/
theorem not_exists_hasType_extIndRelNatType (exactConv : Bool) :
    ¬ ∃ M : ExtTerm, HasType cfgIdUIP exactConv [] M extIndRelNatType :=
  not_exists_hasType_of_empty exactConv hasType_extIndRelNatType (fun _ ↦ .polyset ∅)
    (fun _ ↦ LambdaId.reflVal) (evalExtCtor_extIndRelNatType_genIdRefl_eq_empty _ _)
end RelativizedNat

section Theorem5_11
/-- Polymorphic iterator type over a representation `N`. -/
def natIterType (N : ExtTerm) : ExtTerm := .pi .ctor .star
  (extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0)) (extArr (shiftC1 N) (.cvar 0))))
theorem natIterType_def (N : ExtTerm) : natIterType N = .pi .ctor .star
    (extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0)) (extArr (shiftC1 N) (.cvar 0)))) :=
  by rfl
@[simp, grind =] theorem headClass_natIterType (N : ExtTerm) :
    headClass (natIterType N) = .ctor := by rfl

/-- Propositional zero-equation type for an iterator `iter`. -/
def natIterZeroEqType (z iter : ExtTerm) : ExtTerm :=
  .pi .ctor .star (.pi .term (.cvar 0) (.pi .term (extArr (.cvar 0) (.cvar 0)) (.idTy (.cvar 0)
    (.app (.app (.app (.app (shiftT1 (shiftT1 (shiftC1 iter))) (.cvar 0)) (.tvar 1)) (.tvar 0))
      (shiftT1 (shiftT1 (shiftC1 z)))) (.tvar 1))))
theorem natIterZeroEqType_def (z iter : ExtTerm) : natIterZeroEqType z iter =
    .pi .ctor .star (.pi .term (.cvar 0) (.pi .term (extArr (.cvar 0) (.cvar 0)) (.idTy (.cvar 0)
      (.app (.app (.app (.app (shiftT1 (shiftT1 (shiftC1 iter))) (.cvar 0)) (.tvar 1)) (.tvar 0))
        (shiftT1 (shiftT1 (shiftC1 z)))) (.tvar 1)))) := by rfl
@[simp, grind =] theorem headClass_natIterZeroEqType (z iter : ExtTerm) :
    headClass (natIterZeroEqType z iter) = .ctor := by rfl

/-- Propositional successor-equation type for an iterator `iter`. -/
def natIterSuccEqType (N s iter : ExtTerm) : ExtTerm :=
  .pi .ctor .star (.pi .term (.cvar 0) (.pi .term (extArr (.cvar 0) (.cvar 0))
    (.pi .term (shiftT1 (shiftT1 (shiftC1 N))) (.idTy (.cvar 0)
      (.app (.app (.app (.app (shiftT1 (shiftT1 (shiftT1 (shiftC1 iter)))) (.cvar 0)) (.tvar 2))
        (.tvar 1)) (.app (shiftT1 (shiftT1 (shiftT1 (shiftC1 s)))) (.tvar 0)))
      (.app (.tvar 1) (.app (.app (.app (.app (shiftT1 (shiftT1 (shiftT1 (shiftC1 iter))))
        (.cvar 0)) (.tvar 2)) (.tvar 1)) (.tvar 0)))))))
theorem natIterSuccEqType_def (N s iter : ExtTerm) : natIterSuccEqType N s iter =
    .pi .ctor .star (.pi .term (.cvar 0) (.pi .term (extArr (.cvar 0) (.cvar 0))
      (.pi .term (shiftT1 (shiftT1 (shiftC1 N))) (.idTy (.cvar 0)
        (.app (.app (.app (.app (shiftT1 (shiftT1 (shiftT1 (shiftC1 iter)))) (.cvar 0)) (.tvar 2))
          (.tvar 1)) (.app (shiftT1 (shiftT1 (shiftT1 (shiftC1 s)))) (.tvar 0)))
        (.app (.tvar 1) (.app (.app (.app (.app (shiftT1 (shiftT1 (shiftT1 (shiftC1 iter))))
          (.cvar 0)) (.tvar 2)) (.tvar 1)) (.tvar 0))))))) := by rfl
@[simp, grind =] theorem headClass_natIterSuccEqType (N s iter : ExtTerm) :
    headClass (natIterSuccEqType N s iter) = .ctor := by rfl

/-- Well-formedness of `natIterType N : ⋆`. -/
theorem hasType_natIterType {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx} {N : ExtTerm}
    (hN : HasType cfg exactConv Γ N .star) : HasType cfg exactConv Γ (natIterType N) .star := by
  have hc0 : HasType cfg exactConv ((.ctor, .star) :: Γ) (.cvar 0) .star :=
    .varCtor (n := 0) (.consCtor hN.wfCtx (.ax hN.wfCtx)) rfl
  rw [natIterType_def]
  exact .piCT (.ax hN.wfCtx) (hasType_extArr_any hc0 (hasType_extArr_any
    (hasType_extArr_any hc0 hc0)
    (hasType_extArr_any (hasType_weakenCtor_star hN (.ax hN.wfCtx)) hc0)))

private theorem hasType_natIterApp3 {cfg exactConv Γ N iter} (hN : HasType cfg exactConv Γ N .star)
    (hiter : HasType cfg exactConv Γ iter (natIterType N)) : HasType cfg exactConv (iterCtx Γ)
      (.app (.app (.app (shiftT1 (shiftT1 (shiftC1 iter))) (.cvar 0)) (.tvar 1)) (.tvar 0))
      (extArr (shiftT1 (shiftT1 (shiftC1 N))) (.cvar 0)) := by
  have hiter3 : HasType cfg exactConv (iterCtx Γ) (shiftT1 (shiftT1 (shiftC1 iter)))
      (ren (Nat.succ ∘ Nat.succ) id (shiftC1 (natIterType N))) := by
    simpa [shiftT1_def, ren_comp] using weakenIterCtx hN.wfCtx hiter
  have hTy : ren (Nat.succ ∘ Nat.succ) id (shiftC1 (natIterType N)) = .pi .ctor .star
      (ren (Nat.succ ∘ Nat.succ) (liftRen id) (ren id (liftRen Nat.succ) (extArr (.cvar 0)
        (extArr (extArr (.cvar 0) (.cvar 0)) (extArr (shiftC1 N) (.cvar 0)))))) := by
    rw [natIterType_def, shiftC1_def, ren_pi_ctor, ren_star, ren_pi_ctor, ren_star]
  have h0 := HasType.appCtor (hasType_cast hiter3 hTy)
    (.varCtor (n := 0) (wfCtx_iterCtx hN.wfCtx) rfl)
  have hEq : substC0 (.cvar 0) (ren (Nat.succ ∘ Nat.succ) (liftRen id) (ren id (liftRen Nat.succ)
      (extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0)) (extArr (shiftC1 N) (.cvar 0)))))) =
      extArr (.cvar 0) (extArr (extArr (.cvar 0) (.cvar 0))
        (extArr (shiftT1 (shiftT1 (shiftC1 N))) (.cvar 0))) := by
    simp only [ren_extArr, ren_cvar, liftRen_zero, liftRen_id, substC0_def, subst_extArr,
      subst_cvar, shiftT1_def, shiftC1_def, ren_comp, subst_ren]
    congr 4; rw [ren_eq_subst]; exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) N
  rw [hEq] at h0; have hwf3 := h0.wfCtx
  exact hasType_appArr (hasType_appArr h0 (.varTerm (n := 1) hwf3 (by simp [iterCtx, shiftT1_def])))
    (.varTerm (n := 0) hwf3 (by simp [iterCtx, shiftT1_def]))

/-- Well-formedness of `natIterZeroEqType z iter : ⋆` when `cfg.hasId = true`. -/
theorem hasType_natIterZeroEqType {cfg : ExtConfig} {exactConv : Bool} (hid : cfg.hasId = true)
    {Γ : ExtCtx} {N z iter : ExtTerm} (hN : HasType cfg exactConv Γ N .star)
    (hz : HasType cfg exactConv Γ z N) (hiter : HasType cfg exactConv Γ iter (natIterType N)) :
    HasType cfg exactConv Γ (natIterZeroEqType z iter) .star := by
  have hApp := hasType_natIterApp3 hN hiter; rw [natIterZeroEqType_def]
  exact hasType_pi_iterCtx hN.wfCtx (.idForm hid (.varCtor (n := 0) hApp.wfCtx rfl)
    (hasType_appArr hApp (weakenIterCtx hN.wfCtx hz))
    (.varTerm (n := 1) hApp.wfCtx (by simp [iterCtx, shiftT1_def])))

/-- Well-formedness of `natIterSuccEqType N s iter : ⋆` when `cfg.hasId = true`. -/
theorem hasType_natIterSuccEqType {cfg : ExtConfig} {exactConv : Bool} (hid : cfg.hasId = true)
    {Γ : ExtCtx} {N s iter : ExtTerm} (hN : HasType cfg exactConv Γ N .star)
    (hs : HasType cfg exactConv Γ s (extArr N N))
    (hiter : HasType cfg exactConv Γ iter (natIterType N)) :
    HasType cfg exactConv Γ (natIterSuccEqType N s iter) .star := by
  have hN3 := weakenIterCtx hN.wfCtx hN
  let N3 := shiftT1 (shiftT1 (shiftC1 N)); let Γ4 : ExtCtx := (.term, N3) :: iterCtx Γ
  have hs4 : HasType cfg exactConv Γ4 (shiftT1 (shiftT1 (shiftT1 (shiftC1 s))))
      (extArr (shiftT1 N3) (shiftT1 N3)) := by
    simpa [N3, shiftT1_extArr, shiftC1_extArr] using
      hasType_weakenTerm_any (weakenIterCtx hN.wfCtx hs) hN3
  have hApp4 : HasType cfg exactConv Γ4 (.app (.app (.app (shiftT1 (shiftT1 (shiftT1 (shiftC1
      iter)))) (.cvar 0)) (.tvar 2)) (.tvar 1)) (extArr (shiftT1 N3) (.cvar 0)) := by
    simpa [N3, shiftT1_extArr, shiftT1_cvar, shiftT1_app, shiftT1_tvar] using
      hasType_weakenTerm_any (hasType_natIterApp3 hN hiter) hN3
  have hwf4 := hApp4.wfCtx
  have hf4 : HasType cfg exactConv Γ4 (.tvar 1) (extArr (.cvar 0) (.cvar 0)) :=
    .varTerm (n := 1) hwf4 (by simp [Γ4, iterCtx, shiftT1_def])
  have hn4 : HasType cfg exactConv Γ4 (.tvar 0) (shiftT1 N3) := .varTerm (n := 0) hwf4 rfl
  rw [natIterSuccEqType_def]
  exact hasType_pi_iterCtx hN.wfCtx (.piTT hN3 (.idForm hid (.varCtor (n := 0) hwf4 rfl)
    (hasType_appArr hApp4 (hasType_appArr hs4 hn4))
    (hasType_appArr hf4 (hasType_appArr hApp4 hn4))))

/-- A closed data-type representation `(N, z, s)` of $\mathbb{N}$ in
$\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ (`cfgIdUIP`) with a verified polymorphic iterator
(`SBpaper.tex:1509-1515`). -/
structure HasNatIterator (N z s : ExtTerm) where
  /-- Formation judgement `[] ⊢ N : ⋆`. -/
  N_ty : HasType cfgIdUIP false [] N .star
  /-- Typing judgement `[] ⊢ z : N` for zero. -/
  z_ty : HasType cfgIdUIP false [] z N
  /-- Typing judgement `[] ⊢ s : N → N` for successor. -/
  s_ty : HasType cfgIdUIP false [] s (extArr N N)
  /-- Polymorphic iterator term over `N`. -/
  iter : ExtTerm
  /-- Typing judgement `[] ⊢ iter : natIterType N`. -/
  iter_ty : HasType cfgIdUIP false [] iter (natIterType N)
  /-- Proof term witnessing `iter α a f z =^α a`. -/
  zeroEqProof : ExtTerm
  /-- Typing judgement `[] ⊢ zeroEqProof : natIterZeroEqType z iter`. -/
  zeroEq_ty : HasType cfgIdUIP false [] zeroEqProof (natIterZeroEqType z iter)
  /-- Proof term witnessing `iter α a f (s n) =^α f (iter α a f n)`. -/
  succEqProof : ExtTerm
  /-- Typing judgement `[] ⊢ succEqProof : natIterSuccEqType N s iter`. -/
  succEq_ty : HasType cfgIdUIP false [] succEqProof (natIterSuccEqType N s iter)

private lemma eval_iterEq_univ {M B ξ ρ} (a f : LambdaId)
    (hM : evalExtTerm M ρ ∈ (evalExtCtor genIdRefl (.pi .ctor .star
      (.pi .term (.cvar 0) (.pi .term (extArr (.cvar 0) (.cvar 0)) B))) ξ ρ).toSet) :
    evalExtTerm M ρ * a * f ∈ (evalExtCtor genIdRefl B
      (consVal (.polyset Set.univ) ξ) (consVal f (consVal a ρ))).toSet := by
  rw [evalExtCtor_pi_ctor, ConstructorVal.toSet_polyset, evalExtKind_star, Set.mem_iInter] at hM
  have h1 := Set.mem_iInter.mp (hM (.polyset Set.univ))
    ((ConstructorVal.mem_polyset_star_iff genIdRefl Set.univ).mpr genIdRefl.univ_mem)
  rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff] at h1
  have h2 := h1 a (by simp [evalExtCtor_cvar])
  rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff] at h2
  exact h2 f (by simp [evalExtCtor_extArr_toSet, evalExtCtor_cvar, arrowSet_univ_right])

private lemma eval_app4 {f a b c d : ExtTerm} {ρ} (hf : headClass f = .term)
    (ha : headClass a ≠ .term) (hb : headClass b = .term) (hc : headClass c = .term)
    (hd : headClass d = .term) : evalExtTerm (.app (.app (.app (.app f a) b) c) d) ρ =
      evalExtTerm f ρ * evalExtTerm b ρ * evalExtTerm c ρ * evalExtTerm d ρ := by
  rw [evalExtTerm_app_term (by simp [headClass_app, hf]) hd,
    evalExtTerm_app_term (by simp [headClass_app, hf]) hc,
    evalExtTerm_app_term (by simp [headClass_app, hf]) hb, evalExtTerm_app_nonTerm ha]

/-- **Theorem 5.11** (`\label{thm.nonderlampt}`, `SBpaper.tex:1509-1515`): in
$\lambda P2 + \mathrm{Id} + \mathsf{UIP}$, no closed representation `(N, z, s)` equipped with a
propositionally verified iterator admits a closed proof of its induction principle. -/
theorem not_exists_hasType_extIndNatFor_of_iterator (exactConv : Bool) {N z s : ExtTerm}
    (hN : HasNatIterator N z s) :
    ¬ ∃ M : ExtTerm, HasType cfgIdUIP exactConv [] M (extIndNatFor N z s) := by
  let ξ : ℕ → ConstructorVal LambdaId := fun _ ↦ .polyset ∅
  let ρ : ℕ → LambdaId := fun _ ↦ LambdaId.reflVal
  let z' := evalExtTerm z ρ; let s' := evalExtTerm s ρ; let iter' := evalExtTerm hN.iter ρ
  let N' := (evalExtCtor genIdRefl N ξ ρ).toSet
  have hzmem : z' ∈ N' := mem_genIdRefl_of_closed hN.z_ty hN.N_ty (ξ := ξ) (ρ := ρ)
  have hsmem : s' ∈ arrowSet N' N' := by
    have h0 := mem_genIdRefl_of_closed hN.s_ty (hasType_extArr_any hN.N_ty hN.N_ty)
      (ξ := ξ) (ρ := ρ)
    rwa [evalExtCtor_extArr_toSet] at h0
  have hsh {t} (ht : headClass t = .term) : headClass (shiftT1 (shiftT1 (shiftC1 t))) = .term :=
    by simpa [headClass_shiftT1, headClass_shiftC1] using ht
  have hshIter2 := hsh (headClass_term hN.iter_ty (hasType_natIterType hN.N_ty))
  have hshIter3 : headClass (shiftT1 (shiftT1 (shiftT1 (shiftC1 hN.iter)))) = .term := by
    rw [headClass_shiftT1]; exact hshIter2
  have hZeroEq : ∀ a f : LambdaId, iter' * a * f * z' = a := fun a f ↦ by
    have hZ := mem_genIdRefl_of_closed hN.zeroEq_ty
      (hasType_natIterZeroEqType rfl hN.N_ty hN.z_ty hN.iter_ty) (ξ := ξ) (ρ := ρ)
    rw [natIterZeroEqType_def] at hZ; have h3 := eval_iterEq_univ a f hZ
    rw [evalExtCtor_idTy, ConstructorVal.toSet_polyset,
      eval_app4 hshIter2 (by simp) rfl rfl (hsh (headClass_term hN.z_ty hN.N_ty))] at h3
    simp only [evalExtTerm_shiftT1, evalExtTerm_shiftC1, evalExtTerm_tvar, consVal_zero,
      consVal_succ, evalExtCtor_cvar] at h3; exact eq_of_mem_semIdSet h3
  have hSuccEq : ∀ a f x : LambdaId,
      x ∈ N' → iter' * a * f * (s' * x) = f * (iter' * a * f * x) := fun a f x hx ↦ by
    have hS := mem_genIdRefl_of_closed hN.succEq_ty
      (hasType_natIterSuccEqType rfl hN.N_ty hN.s_ty hN.iter_ty) (ξ := ξ) (ρ := ρ)
    rw [natIterSuccEqType_def] at hS; have h3 := eval_iterEq_univ a f hS
    rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff] at h3
    have h4 := h3 x (by rwa [evalExtCtor_shiftT1, evalExtCtor_shiftT1, evalExtCtor_shiftC1])
    have hshS3 : headClass (shiftT1 (shiftT1 (shiftT1 (shiftC1 s)))) = .term := by
      rw [headClass_shiftT1]
      exact hsh (headClass_term hN.s_ty (hasType_extArr_any hN.N_ty hN.N_ty))
    rw [evalExtCtor_idTy, ConstructorVal.toSet_polyset,
      eval_app4 hshIter3 (by simp) rfl rfl (by simp [headClass_app, hshS3]),
      evalExtTerm_app_term hshS3 rfl, evalExtTerm_app_term rfl (by simp [headClass_app, hshIter3]),
      eval_app4 hshIter3 (by simp) rfl rfl rfl] at h4
    simp only [evalExtTerm_shiftT1, evalExtTerm_shiftC1, evalExtTerm_tvar, consVal_zero,
      consVal_succ, evalExtCtor_cvar] at h4; exact eq_of_mem_semIdSet h4
  have hOrbit : ∀ n : ℕ, (fun x ↦ s' * x)^[n] z' ∈ N' := by
    intro n; induction n with
    | zero => exact hzmem
    | succ k ih => rw [Function.iterate_succ_apply']; exact (mem_arrowSet_iff.mp hsmem) _ ih
  exact not_exists_hasType_of_empty exactConv (hasType_extIndNatFor hN.N_ty hN.z_ty hN.s_ty) ξ ρ
    (evalExtCtor_extIndNatFor_eq_empty_of_not_range hN.N_ty hN.z_ty hN.s_ty ξ ρ fun ⟨n, hn⟩ ↦
      LambdaId.ne_reflVal_of_iterator z' s' iter' hZeroEq (fun a f k ↦ by
        rw [Function.iterate_succ_apply']; exact hSuccEq a f _ (hOrbit k)) n hn)

/-- Polymorphic iterator for Church numerals `extNatType`. -/
def extNatIter : ExtTerm :=
  .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0))
    (.lam .term extNatType (.app (.app (.app (.tvar 0) (.cvar 0)) (.tvar 2)) (.tvar 1)))))
theorem extNatIter_def : extNatIter = .lam .ctor .star (.lam .term (.cvar 0) (.lam .term
    (extArr (.cvar 0) (.cvar 0)) (.lam .term extNatType
      (.app (.app (.app (.tvar 0) (.cvar 0)) (.tvar 2)) (.tvar 1))))) := by rfl
@[simp, grind =] theorem headClass_extNatIter : headClass extNatIter = .term := by rfl
@[simp, grind =] theorem ren_extNatIter (rt rc : ℕ → ℕ) : ren rt rc extNatIter = extNatIter :=
  by rfl

/-- Closed typing of `extNatIter : natIterType extNatType`. -/
theorem hasType_extNatIter {cfg : ExtConfig} {exactConv : Bool} :
    HasType cfg exactConv [] extNatIter (natIterType extNatType) := by
  have hNat := hasType_extNatType (cfg := cfg) (exactConv := exactConv)
  have hwf3 := wfCtx_iterCtx (cfg := cfg) (exactConv := exactConv) .nil
  have hc0_1 : HasType cfg exactConv [(.ctor, .star)] (.cvar 0) .star :=
    .varCtor (n := 0) (.consCtor .nil (.ax .nil)) rfl
  have hNat3 := weaken_closed hwf3 hNat; have hwf4 := WfCtx.consTerm hwf3 hNat3
  let Γ4 := (.term, extNatType) :: iterCtx []
  have hnα4 := hasType_natAppCtor0 (.varTerm (n := 0) hwf4 (by simp [Γ4, shiftT1_def]) :
    HasType cfg exactConv Γ4 (.tvar 0) extNatType) (.varCtor (n := 0) hwf4 rfl)
  have hBody := hasType_appArr (hasType_appArr hnα4
    (.varTerm (n := 2) hwf4 (by simp [Γ4, iterCtx, shiftT1_def])))
    (.varTerm (n := 1) hwf4 (by simp [Γ4, iterCtx, shiftT1_def]))
  rw [extNatIter_def, natIterType_def, shiftC1_extNatType]
  exact hasType_lam_iterArr .nil (hasType_extArr_any
    (weaken_closed (.consCtor .nil (.ax .nil)) hNat) hc0_1)
    (by rw [shiftT1_extArr, shiftT1_extNatType, shiftT1_cvar])
    (hasType_lamArrTT hNat3 (.varCtor (n := 0) hwf3 rfl) (by simpa [shiftT1_cvar] using hBody))

private lemma hasType_churchIterApp3 : HasType cfgIdUIP false (iterCtx [])
    (.app (.app (.app extNatIter (.cvar 0)) (.tvar 1)) (.tvar 0))
    (extArr extNatType (.cvar 0)) := by
  simpa [shiftT1_def, shiftC1_def] using
    hasType_natIterApp3 (cfg := cfgIdUIP) (exactConv := false) hasType_extNatType hasType_extNatIter

private theorem extConv_extNatIter_app4 (i j : ℕ) (x : ExtTerm) :
    ExtConv (.app (.app (.app (.app extNatIter (.cvar 0)) (.tvar i)) (.tvar j)) x)
      (.app (.app (.app x (.cvar 0)) (.tvar i)) (.tvar j)) := by
  have h1 : ExtConv (.app extNatIter (.cvar 0)) (.lam .term (.cvar 0)
      (.lam .term (extArr (.cvar 0) (.cvar 0)) (.lam .term extNatType
        (.app (.app (.app (.tvar 0) (.cvar 0)) (.tvar 2)) (.tvar 1))))) := by
    rw [extNatIter_def]; exact extBetaC rfl
  exact (extConv_appLeft x ((extConv_appLeft (.tvar j) ((extConv_appLeft (.tvar i) h1).trans
    (extBetaT rfl))).trans (extBetaT rfl))).trans (extBetaT rfl)

/-- Non-vacuity witness for Theorem 5.11: Church numerals inhabit `HasNatIterator`. -/
def churchNatIterator : HasNatIterator extNatType extZero extSucc where
  N_ty := hasType_extNatType; z_ty := hasType_extZero; s_ty := hasType_extSucc
  iter := extNatIter; iter_ty := hasType_extNatIter
  zeroEqProof := .lam .ctor .star
    (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0)) .refl))
  zeroEq_ty := by
    have hwf3 := wfCtx_iterCtx (cfg := cfgIdUIP) (exactConv := false) .nil
    have hRefl : HasType cfgIdUIP false (iterCtx []) .refl (.idTy (.cvar 0) (.tvar 1) (.tvar 1)) :=
      .reflIntro rfl (.varCtor (n := 0) hwf3 rfl)
        (.varTerm (n := 1) hwf3 (by simp [iterCtx, shiftT1_def]))
    have h5 : ExtConv (.app extZero (.cvar 0))
        (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0)) (.tvar 1))) := by
      rw [extZero_def]; exact extBetaC rfl
    have hConv := (extConv_extNatIter_app4 1 0 extZero).trans
      ((extConv_appLeft (.tvar 0) ((extConv_appLeft (.tvar 1) h5).trans
        (extBetaT rfl))).trans (extBetaT rfl))
    have hB3 := HasType.idForm (cfg := cfgIdUIP) (exactConv := false) rfl
      (.varCtor (n := 0) hwf3 rfl)
      (hasType_appArr hasType_churchIterApp3 (weakenIterCtx .nil hasType_extZero))
      (.varTerm (n := 1) hwf3 (by simp [iterCtx, shiftT1_def]))
    rw [natIterZeroEqType_def]; simp only [shiftT1_def, shiftC1_def, ren_extNatIter, ren_extZero]
    exact hasType_lam_iterCtx .nil hB3
      (.conv (.inl rfl) hRefl hB3 (.idTy (.refl _) hConv.symm (.refl _)))
  succEqProof := .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (extArr (.cvar 0) (.cvar 0))
    (.lam .term extNatType .refl)))
  succEq_ty := by
    have hwf3 := wfCtx_iterCtx (cfg := cfgIdUIP) (exactConv := false) .nil
    let Γ4 := (.term, extNatType) :: iterCtx []
    have hwf4 := WfCtx.consTerm hwf3 (weaken_closed hwf3 hasType_extNatType)
    have hn4 : HasType cfgIdUIP false Γ4 (.tvar 0) extNatType :=
      .varTerm (n := 0) hwf4 (by simp [Γ4, shiftT1_def])
    have hnα4 := hasType_natAppCtor0 hn4 (.varCtor (n := 0) hwf4 rfl)
    let mid := ExtTerm.app (.tvar 1) (.app (.app (.app (.tvar 0) (.cvar 0)) (.tvar 2)) (.tvar 1))
    have hf4 : HasType cfgIdUIP false Γ4 (.tvar 1) (extArr (.cvar 0) (.cvar 0)) :=
      .varTerm (n := 1) hwf4 (by simp [Γ4, iterCtx, shiftT1_def])
    have hRefl : HasType cfgIdUIP false Γ4 .refl (.idTy (.cvar 0) mid mid) :=
      .reflIntro rfl (.varCtor (n := 0) hwf4 rfl) (hasType_appArr hf4 (hasType_appArr
        (hasType_appArr hnα4 (.varTerm (n := 2) hwf4 (by simp [Γ4, iterCtx, shiftT1_def]))) hf4))
    have h1 : ExtConv (.app extSucc (.tvar 0)) (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term
        (extArr (.cvar 0) (.cvar 0)) (.app (.tvar 0)
          (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0)))))) := by
      rw [extSucc_def]; exact extBetaT rfl
    have hLHS : ExtConv (.app (.app (.app (.app extNatIter (.cvar 0)) (.tvar 2)) (.tvar 1))
        (.app extSucc (.tvar 0))) mid :=
      (extConv_extNatIter_app4 2 1 (.app extSucc (.tvar 0))).trans ((extConv_appLeft (.tvar 1)
        ((extConv_appLeft (.tvar 2) ((extConv_appLeft (.cvar 0) h1).trans (extBetaC rfl))).trans
          (extBetaT rfl))).trans (extBetaT rfl))
    have hApp4 : HasType cfgIdUIP false Γ4 (.app (.app (.app extNatIter (.cvar 0)) (.tvar 2))
        (.tvar 1)) (extArr extNatType (.cvar 0)) := by
      simpa [shiftT1_def, shiftC1_def] using
        hasType_weakenTerm_any hasType_churchIterApp3 (weaken_closed hwf3 hasType_extNatType)
    have hB4 := HasType.idForm rfl (.varCtor (n := 0) hwf4 rfl)
      (hasType_appArr hApp4 (hasType_appArr (weaken_closed hwf4 hasType_extSucc) hn4))
      (hasType_appArr hf4 (hasType_appArr hApp4 hn4))
    have hB3 := HasType.piTT (weaken_closed hwf3 hasType_extNatType) hB4
    rw [natIterSuccEqType_def]
    simp only [shiftT1_def, shiftC1_def, ren_extNatType, ren_extNatIter, ren_extSucc]
    exact hasType_lam_iterCtx .nil hB3 (.lamTerm (.inl rfl) hB3 (.conv (.inl rfl) hRefl hB4
      (.idTy (.refl _) hLHS.symm
        (extConv_appRight (.tvar 1) (extConv_extNatIter_app4 2 1 (.tvar 0)).symm))))
end Theorem5_11

end LambdaP2Ext
end Papers.arxiv_2603_04014
