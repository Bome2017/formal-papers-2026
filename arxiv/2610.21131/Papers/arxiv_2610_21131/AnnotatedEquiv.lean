module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SubstEquiv

/-!
# Enriched Mutual Induction with Domain-Annotated Application Congruence

This module proves `judge_mutual_ind_with_app_wf` for `(CtxWf, Typing, Subtyping, TermEq)` of
Jason Z. S. Hu, *"Normalization by Evaluation with Substitutions as Operations"*
(`arXiv:2610.21131v1`), under standard Lean axioms. Annotating two-premise `App-Cong`
(`sec_rules.tex:318–320`) with `Γ ⊢ S : Ty_i` and `Γ, x : S ⊢ T : Ty_i` yields an equivalent
judgment system via presupposition and `Π`-inversion, supplying induction
hypotheses `P_ty Γ S (.ty i)` and `P_ty (S :: Γ) T (.ty i)` for `\label{lem:fund-app}`.

## Main declarations

* `judge_mutual_ind_with_app_wf`: mutual induction principle on `(CtxWf, Typing, Subtyping,
  TermEq)` providing typing derivations and induction hypotheses for `S` and `T` in `appCong`.

## Source correspondence

* Two-premise `App-Cong` and presupposition bridge: `sec_rules.tex:318–320` (`TermEq.appCong`),
  `\label{lem:presup}` (`TermEq.presup`), `\label{lem:fund-app}` (`sec_comp.tex:3540–3544`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

mutual
private inductive CtxWf₄ : Ctx → Prop where
  | emp : CtxWf₄ []
  | ext {Γ S i} : CtxWf₄ Γ → Typing₄ Γ S (.ty i) → CtxWf₄ (S :: Γ)

private inductive Typing₄ : Ctx → Exp → Exp → Prop where
  | uWf {Γ} (i : ℕ) : CtxWf₄ Γ → Typing₄ Γ (.ty i) (.ty (i + 1))
  | nWf {Γ} : CtxWf₄ Γ → Typing₄ Γ .nat (.ty 0)
  | piWf {Γ S T i} : Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) → Typing₄ Γ (.pi S T) (.ty i)
  | var {Γ x T} : CtxWf₄ Γ → CtxLookup x T Γ → Typing₄ Γ (.var x) T
  | zeI {Γ} : CtxWf₄ Γ → Typing₄ Γ .ze .nat
  | suI {Γ t} : Typing₄ Γ t .nat → Typing₄ Γ (.su t) .nat
  | lamI {Γ S t T i} : Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) t T → Typing₄ Γ (.lam t) (.pi S T)
  | lamE {Γ S T r s i} : Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) →
      Typing₄ Γ r (.pi S T) → Typing₄ Γ s S → Typing₄ Γ (.app r s) (T.subst (substSingle s))
  | nE {Γ T z s t i} : Typing₄ (.nat :: Γ) T (.ty i) → Typing₄ Γ z (T.subst (substSingle .ze)) →
      Typing₄ (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → Typing₄ Γ t .nat →
      Typing₄ Γ (.elimN T z s t) (T.subst (substSingle t))
  | subsump {Γ t S T i} :
      Typing₄ Γ T (.ty i) → Typing₄ Γ t S → Subtyping₄ Γ S T → Typing₄ Γ t T

private inductive Subtyping₄ : Ctx → Exp → Exp → Prop where
  | subUniv {Γ i j} : CtxWf₄ Γ → i ≤ j → Subtyping₄ Γ (.ty i) (.ty j)
  | subTrans {Γ S T U} : Subtyping₄ Γ S T → Subtyping₄ Γ T U → Subtyping₄ Γ S U
  | subEq {Γ S T i} : Typing₄ Γ T (.ty i) → TermEq₄ Γ S T (.ty i) → Subtyping₄ Γ S T
  | subPi {Γ S S' T T' i} : Typing₄ Γ S (.ty i) → Typing₄ Γ S' (.ty i) → TermEq₄ Γ S S' (.ty i) →
      Typing₄ (S :: Γ) T (.ty i) → Typing₄ (S' :: Γ) T' (.ty i) → Subtyping₄ (S :: Γ) T T' →
      Subtyping₄ Γ (.pi S T) (.pi S' T')

private inductive TermEq₄ : Ctx → Exp → Exp → Exp → Prop where
  | tmSym {Γ t t' T} : TermEq₄ Γ t t' T → TermEq₄ Γ t' t T
  | tmTrans {Γ t t' t'' T} : TermEq₄ Γ t t' T → TermEq₄ Γ t' t'' T → TermEq₄ Γ t t'' T
  | tmSubsump {Γ t t' S T i} :
      Typing₄ Γ T (.ty i) → TermEq₄ Γ t t' S → Subtyping₄ Γ S T → TermEq₄ Γ t t' T
  | varCong {Γ x T} : CtxWf₄ Γ → CtxLookup x T Γ → TermEq₄ Γ (.var x) (.var x) T
  | uCong {Γ} (i : ℕ) : CtxWf₄ Γ → TermEq₄ Γ (.ty i) (.ty i) (.ty (i + 1))
  | nCong {Γ} : CtxWf₄ Γ → TermEq₄ Γ .nat .nat (.ty 0)
  | piCong {Γ S S' T T' i} : TermEq₄ Γ S S' (.ty i) → TermEq₄ (S :: Γ) T T' (.ty i) →
      TermEq₄ Γ (.pi S T) (.pi S' T') (.ty i)
  | zeCong {Γ} : CtxWf₄ Γ → TermEq₄ Γ .ze .ze .nat
  | suCong {Γ t t'} : TermEq₄ Γ t t' .nat → TermEq₄ Γ (.su t) (.su t') .nat
  | lamCong {Γ S t t' T i} :
      Typing₄ Γ S (.ty i) → TermEq₄ (S :: Γ) t t' T → TermEq₄ Γ (.lam t) (.lam t') (.pi S T)
  | appCong {Γ S T r r' s s' i} : Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) →
      TermEq₄ Γ r r' (.pi S T) → TermEq₄ Γ s s' S →
      TermEq₄ Γ (.app r s) (.app r' s') (T.subst (substSingle s))
  | recCong {Γ T T' z z' s s' t t' i} :
      TermEq₄ (.nat :: Γ) T T' (.ty i) → TermEq₄ Γ z z' (T.subst (substSingle .ze)) →
      TermEq₄ (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) → TermEq₄ Γ t t' .nat →
      TermEq₄ Γ (.elimN T z s t) (.elimN T' z' s' t') (T.subst (substSingle t))
  | piBeta {Γ S T t s i} :
      Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) → Typing₄ (S :: Γ) t T → Typing₄ Γ s S →
      TermEq₄ Γ (.app (.lam t) s) (t.subst (substSingle s)) (T.subst (substSingle s))
  | nBetaZe {Γ T z s i} : Typing₄ (.nat :: Γ) T (.ty i) → Typing₄ Γ z (T.subst (substSingle .ze)) →
      Typing₄ (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      TermEq₄ Γ (.elimN T z s .ze) z (T.subst (substSingle .ze))
  | nBetaSu {Γ T z s t i} :
      Typing₄ (.nat :: Γ) T (.ty i) → Typing₄ Γ z (T.subst (substSingle .ze)) →
      Typing₄ (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → Typing₄ Γ t .nat →
      TermEq₄ Γ (.elimN T z s (.su t))
        (s.subst (substDouble t (.elimN T z s t))) (T.subst (substSingle (.su t)))
  | piEta {Γ S T t i} : Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) → Typing₄ Γ t (.pi S T) →
      TermEq₄ Γ t (.lam (.app (t.wk wkShift) (.var 0))) (.pi S T)
end

private theorem judge₄_mutual_ind (P_ctx : Ctx → Prop) (P_ty : Ctx → Exp → Exp → Prop)
    (P_sub : Ctx → Exp → Exp → Prop) (P_eq : Ctx → Exp → Exp → Exp → Prop) (h_emp : P_ctx [])
    (h_ext : ∀ {Γ S i}, CtxWf₄ Γ → Typing₄ Γ S (.ty i) →
      P_ctx Γ → P_ty Γ S (.ty i) → P_ctx (S :: Γ))
    (h_uWf : ∀ {Γ} (i : ℕ), CtxWf₄ Γ → P_ctx Γ → P_ty Γ (.ty i) (.ty (i + 1)))
    (h_nWf : ∀ {Γ}, CtxWf₄ Γ → P_ctx Γ → P_ty Γ .nat (.ty 0))
    (h_piWf : ∀ {Γ S T i}, Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) →
      P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) → P_ty Γ (.pi S T) (.ty i))
    (h_var : ∀ {Γ x T}, CtxWf₄ Γ → CtxLookup x T Γ → P_ctx Γ → P_ty Γ (.var x) T)
    (h_zeI : ∀ {Γ}, CtxWf₄ Γ → P_ctx Γ → P_ty Γ .ze .nat)
    (h_suI : ∀ {Γ t}, Typing₄ Γ t .nat → P_ty Γ t .nat → P_ty Γ (.su t) .nat)
    (h_lamI : ∀ {Γ S t T i}, Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) t T →
      P_ty Γ S (.ty i) → P_ty (S :: Γ) t T → P_ty Γ (.lam t) (.pi S T))
    (h_lamE : ∀ {Γ S T r s i}, Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) →
      Typing₄ Γ r (.pi S T) → Typing₄ Γ s S → P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) →
      P_ty Γ r (.pi S T) → P_ty Γ s S → P_ty Γ (.app r s) (T.subst (substSingle s)))
    (h_nE : ∀ {Γ T z s t i}, Typing₄ (.nat :: Γ) T (.ty i) →
      Typing₄ Γ z (T.subst (substSingle .ze)) →
      Typing₄ (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → Typing₄ Γ t .nat →
      P_ty (.nat :: Γ) T (.ty i) → P_ty Γ z (T.subst (substSingle .ze)) →
      P_ty (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → P_ty Γ t .nat →
      P_ty Γ (.elimN T z s t) (T.subst (substSingle t)))
    (h_subsump : ∀ {Γ t S T i}, Typing₄ Γ T (.ty i) → Typing₄ Γ t S → Subtyping₄ Γ S T →
      P_ty Γ T (.ty i) → P_ty Γ t S → P_sub Γ S T → P_ty Γ t T)
    (h_subUniv : ∀ {Γ i j}, CtxWf₄ Γ → i ≤ j → P_ctx Γ → P_sub Γ (.ty i) (.ty j))
    (h_subTrans : ∀ {Γ S T U}, Subtyping₄ Γ S T → Subtyping₄ Γ T U →
      P_sub Γ S T → P_sub Γ T U → P_sub Γ S U)
    (h_subEq : ∀ {Γ S T i}, Typing₄ Γ T (.ty i) → TermEq₄ Γ S T (.ty i) →
      P_ty Γ T (.ty i) → P_eq Γ S T (.ty i) → P_sub Γ S T)
    (h_subPi : ∀ {Γ S S' T T' i}, Typing₄ Γ S (.ty i) → Typing₄ Γ S' (.ty i) →
      TermEq₄ Γ S S' (.ty i) → Typing₄ (S :: Γ) T (.ty i) → Typing₄ (S' :: Γ) T' (.ty i) →
      Subtyping₄ (S :: Γ) T T' → P_ty Γ S (.ty i) → P_ty Γ S' (.ty i) → P_eq Γ S S' (.ty i) →
      P_ty (S :: Γ) T (.ty i) → P_ty (S' :: Γ) T' (.ty i) → P_sub (S :: Γ) T T' →
      P_sub Γ (.pi S T) (.pi S' T'))
    (h_tmSym : ∀ {Γ t t' T}, TermEq₄ Γ t t' T → P_eq Γ t t' T → P_eq Γ t' t T)
    (h_tmTrans : ∀ {Γ t t' t'' T}, TermEq₄ Γ t t' T → TermEq₄ Γ t' t'' T →
      P_eq Γ t t' T → P_eq Γ t' t'' T → P_eq Γ t t'' T)
    (h_tmSubsump : ∀ {Γ t t' S T i}, Typing₄ Γ T (.ty i) → TermEq₄ Γ t t' S → Subtyping₄ Γ S T →
      P_ty Γ T (.ty i) → P_eq Γ t t' S → P_sub Γ S T → P_eq Γ t t' T)
    (h_varCong : ∀ {Γ x T}, CtxWf₄ Γ → CtxLookup x T Γ → P_ctx Γ → P_eq Γ (.var x) (.var x) T)
    (h_uCong : ∀ {Γ} (i : ℕ), CtxWf₄ Γ → P_ctx Γ → P_eq Γ (.ty i) (.ty i) (.ty (i + 1)))
    (h_nCong : ∀ {Γ}, CtxWf₄ Γ → P_ctx Γ → P_eq Γ .nat .nat (.ty 0))
    (h_piCong : ∀ {Γ S S' T T' i}, TermEq₄ Γ S S' (.ty i) → TermEq₄ (S :: Γ) T T' (.ty i) →
      P_eq Γ S S' (.ty i) → P_eq (S :: Γ) T T' (.ty i) → P_eq Γ (.pi S T) (.pi S' T') (.ty i))
    (h_zeCong : ∀ {Γ}, CtxWf₄ Γ → P_ctx Γ → P_eq Γ .ze .ze .nat)
    (h_suCong : ∀ {Γ t t'}, TermEq₄ Γ t t' .nat → P_eq Γ t t' .nat → P_eq Γ (.su t) (.su t') .nat)
    (h_lamCong : ∀ {Γ S t t' T i}, Typing₄ Γ S (.ty i) → TermEq₄ (S :: Γ) t t' T →
      P_ty Γ S (.ty i) → P_eq (S :: Γ) t t' T → P_eq Γ (.lam t) (.lam t') (.pi S T))
    (h_appCong : ∀ {Γ S T r r' s s' i}, Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) →
      TermEq₄ Γ r r' (.pi S T) → TermEq₄ Γ s s' S → P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) →
      P_eq Γ r r' (.pi S T) → P_eq Γ s s' S →
      P_eq Γ (.app r s) (.app r' s') (T.subst (substSingle s)))
    (h_recCong : ∀ {Γ T T' z z' s s' t t' i}, TermEq₄ (.nat :: Γ) T T' (.ty i) →
      TermEq₄ Γ z z' (T.subst (substSingle .ze)) →
      TermEq₄ (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) → TermEq₄ Γ t t' .nat →
      P_eq (.nat :: Γ) T T' (.ty i) → P_eq Γ z z' (T.subst (substSingle .ze)) →
      P_eq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) → P_eq Γ t t' .nat →
      P_eq Γ (.elimN T z s t) (.elimN T' z' s' t') (T.subst (substSingle t)))
    (h_piBeta : ∀ {Γ S T t s i}, Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) →
      Typing₄ (S :: Γ) t T → Typing₄ Γ s S → P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) →
      P_ty (S :: Γ) t T → P_ty Γ s S →
      P_eq Γ (.app (.lam t) s) (t.subst (substSingle s)) (T.subst (substSingle s)))
    (h_nBetaZe : ∀ {Γ T z s i}, Typing₄ (.nat :: Γ) T (.ty i) →
      Typing₄ Γ z (T.subst (substSingle .ze)) →
      Typing₄ (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → P_ty (.nat :: Γ) T (.ty i) →
      P_ty Γ z (T.subst (substSingle .ze)) → P_ty (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      P_eq Γ (.elimN T z s .ze) z (T.subst (substSingle .ze)))
    (h_nBetaSu : ∀ {Γ T z s t i}, Typing₄ (.nat :: Γ) T (.ty i) →
      Typing₄ Γ z (T.subst (substSingle .ze)) →
      Typing₄ (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → Typing₄ Γ t .nat →
      P_ty (.nat :: Γ) T (.ty i) → P_ty Γ z (T.subst (substSingle .ze)) →
      P_ty (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → P_ty Γ t .nat →
      P_eq Γ (.elimN T z s (.su t))
        (s.subst (substDouble t (.elimN T z s t))) (T.subst (substSingle (.su t))))
    (h_piEta : ∀ {Γ S T t i}, Typing₄ Γ S (.ty i) → Typing₄ (S :: Γ) T (.ty i) →
      Typing₄ Γ t (.pi S T) → P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) → P_ty Γ t (.pi S T) →
      P_eq Γ t (.lam (.app (t.wk wkShift) (.var 0))) (.pi S T)) :
    (∀ {Γ}, CtxWf₄ Γ → P_ctx Γ) ∧ (∀ {Γ t T}, Typing₄ Γ t T → P_ty Γ t T) ∧
    (∀ {Γ S T}, Subtyping₄ Γ S T → P_sub Γ S T) ∧
    (∀ {Γ t t' T}, TermEq₄ Γ t t' T → P_eq Γ t t' T) :=
  let mC : ∀ Γ, CtxWf₄ Γ → Prop := fun Γ _ => P_ctx Γ
  let mT : ∀ Γ t T, Typing₄ Γ t T → Prop := fun Γ t T _ => P_ty Γ t T
  let mS : ∀ Γ S T, Subtyping₄ Γ S T → Prop := fun Γ S T _ => P_sub Γ S T
  let mE : ∀ Γ t t' T, TermEq₄ Γ t t' T → Prop := fun Γ t t' T _ => P_eq Γ t t' T
  ⟨fun h => @CtxWf₄.rec mC mT mS mE h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI h_lamE
      h_nE h_subsump h_subUniv h_subTrans h_subEq h_subPi h_tmSym h_tmTrans h_tmSubsump h_varCong
      h_uCong h_nCong h_piCong h_zeCong h_suCong h_lamCong h_appCong h_recCong h_piBeta h_nBetaZe
      h_nBetaSu h_piEta _ h,
   fun h => @Typing₄.rec mC mT mS mE h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI h_lamE
      h_nE h_subsump h_subUniv h_subTrans h_subEq h_subPi h_tmSym h_tmTrans h_tmSubsump h_varCong
      h_uCong h_nCong h_piCong h_zeCong h_suCong h_lamCong h_appCong h_recCong h_piBeta h_nBetaZe
      h_nBetaSu h_piEta _ _ _ h,
   fun h => @Subtyping₄.rec mC mT mS mE h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI
      h_lamE h_nE h_subsump h_subUniv h_subTrans h_subEq h_subPi h_tmSym h_tmTrans h_tmSubsump
      h_varCong h_uCong h_nCong h_piCong h_zeCong h_suCong h_lamCong h_appCong h_recCong h_piBeta
      h_nBetaZe h_nBetaSu h_piEta _ _ _ h,
   fun h => @TermEq₄.rec mC mT mS mE h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI h_lamE
      h_nE h_subsump h_subUniv h_subTrans h_subEq h_subPi h_tmSym h_tmTrans h_tmSubsump h_varCong
      h_uCong h_nCong h_piCong h_zeCong h_suCong h_lamCong h_appCong h_recCong h_piBeta h_nBetaZe
      h_nBetaSu h_piEta _ _ _ _ h⟩

@[elab_as_elim]
private theorem Typing₄.ind_only {motive : ∀ (Γ : Ctx) (t T : Exp), Typing₄ Γ t T → Prop}
    (uWf : ∀ {Γ} (i : ℕ) (hΓ : CtxWf₄ Γ), motive Γ (.ty i) (.ty (i + 1)) (.uWf i hΓ))
    (nWf : ∀ {Γ} (hΓ : CtxWf₄ Γ), motive Γ .nat (.ty 0) (.nWf hΓ))
    (piWf : ∀ {Γ S T i} (hS : Typing₄ Γ S (.ty i)) (hT : Typing₄ (S :: Γ) T (.ty i)),
      motive Γ S (.ty i) hS → motive (S :: Γ) T (.ty i) hT →
      motive Γ (.pi S T) (.ty i) (.piWf hS hT))
    (var : ∀ {Γ x T} (hΓ : CtxWf₄ Γ) (hx : CtxLookup x T Γ), motive Γ (.var x) T (.var hΓ hx))
    (zeI : ∀ {Γ} (hΓ : CtxWf₄ Γ), motive Γ .ze .nat (.zeI hΓ))
    (suI : ∀ {Γ t} (ht : Typing₄ Γ t .nat), motive Γ t .nat ht → motive Γ (.su t) .nat (.suI ht))
    (lamI : ∀ {Γ S t T i} (hS : Typing₄ Γ S (.ty i)) (ht : Typing₄ (S :: Γ) t T),
      motive Γ S (.ty i) hS → motive (S :: Γ) t T ht → motive Γ (.lam t) (.pi S T) (.lamI hS ht))
    (lamE : ∀ {Γ S T r s i} (hS : Typing₄ Γ S (.ty i)) (hT : Typing₄ (S :: Γ) T (.ty i))
      (hr : Typing₄ Γ r (.pi S T)) (hs : Typing₄ Γ s S),
      motive Γ S (.ty i) hS → motive (S :: Γ) T (.ty i) hT → motive Γ r (.pi S T) hr →
      motive Γ s S hs → motive Γ (.app r s) (T.subst (substSingle s)) (.lamE hS hT hr hs))
    (nE : ∀ {Γ T z s t i} (hT : Typing₄ (.nat :: Γ) T (.ty i))
      (hz : Typing₄ Γ z (T.subst (substSingle .ze)))
      (hs : Typing₄ (T :: .nat :: Γ) s (T.subst recStepMotiveSubst)) (ht : Typing₄ Γ t .nat),
      motive (.nat :: Γ) T (.ty i) hT → motive Γ z (T.subst (substSingle .ze)) hz →
      motive (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) hs → motive Γ t .nat ht →
      motive Γ (.elimN T z s t) (T.subst (substSingle t)) (.nE hT hz hs ht))
    (subsump : ∀ {Γ t S T i} (hT : Typing₄ Γ T (.ty i)) (ht : Typing₄ Γ t S)
      (hsub : Subtyping₄ Γ S T),
      motive Γ T (.ty i) hT → motive Γ t S ht → motive Γ t T (.subsump hT ht hsub))
    {Γ : Ctx} {t T : Exp} (h : Typing₄ Γ t T) : motive Γ t T h :=
  @Typing₄.rec (fun _ _ => True) motive (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)
    trivial (fun _ _ _ _ => trivial) (fun i hΓ _ => uWf i hΓ) (fun hΓ _ => nWf hΓ) piWf
    (fun hΓ hx _ => var hΓ hx) (fun hΓ _ => zeI hΓ) suI lamI lamE nE
    (fun hT ht hsub ihT iht _ => subsump hT ht hsub ihT iht)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) Γ t T h

private theorem judge₄_to_orig :
    (∀ {Γ}, CtxWf₄ Γ → CtxWf Γ) ∧ (∀ {Γ t T}, Typing₄ Γ t T → Typing Γ t T) ∧
    (∀ {Γ S T}, Subtyping₄ Γ S T → Subtyping Γ S T) ∧
    (∀ {Γ t t' T}, TermEq₄ Γ t t' T → TermEq Γ t t' T) :=
  judge₄_mutual_ind CtxWf Typing Subtyping TermEq CtxWf.emp
    (fun _ _ ihΓ ihS => .ext ihΓ ihS) (fun i _ ihΓ => .uWf i ihΓ) (fun _ ihΓ => .nWf ihΓ)
    (fun _ _ ihS ihT => .piWf ihS ihT) (fun _ hx ihΓ => .var ihΓ hx) (fun _ ihΓ => .zeI ihΓ)
    (fun _ iht => .suI iht) (fun _ _ ihS iht => .lamI ihS iht)
    (fun _ _ _ _ ihS ihT ihr ihs => .lamE ihS ihT ihr ihs)
    (fun _ _ _ _ ihT ihz ihs iht => .nE ihT ihz ihs iht)
    (fun _ _ _ ihT iht ihsub => .subsump ihT iht ihsub)
    (fun _ hij ihΓ => .subUniv ihΓ hij) (fun _ _ ih1 ih2 => .subTrans ih1 ih2)
    (fun _ _ ihT ihEq => .subEq ihT ihEq)
    (fun _ _ _ _ _ _ ihS ihS' ihEqS ihT ihT' ihsubT => .subPi ihS ihS' ihEqS ihT ihT' ihsubT)
    (fun _ ih1 => .tmSym ih1) (fun _ _ ih1 ih2 => .tmTrans ih1 ih2)
    (fun _ _ _ ihT ihEq ihsub => .tmSubsump ihT ihEq ihsub) (fun _ hx ihΓ => .varCong ihΓ hx)
    (fun i _ ihΓ => .uCong i ihΓ) (fun _ ihΓ => .nCong ihΓ) (fun _ _ ihS ihT => .piCong ihS ihT)
    (fun _ ihΓ => .zeCong ihΓ) (fun _ iht => .suCong iht) (fun _ _ ihS iht => .lamCong ihS iht)
    (fun _ _ _ _ _ _ ihr ihs => .appCong ihr ihs)
    (fun _ _ _ _ ihT ihz ihs iht => .recCong ihT ihz ihs iht)
    (fun _ _ _ _ ihS ihT iht ihs => .piBeta ihS ihT iht ihs)
    (fun _ _ _ ihT ihz ihs => .nBetaZe ihT ihz ihs)
    (fun _ _ _ _ ihT ihz ihs iht => .nBetaSu ihT ihz ihs iht)
    (fun _ _ _ ihS ihT iht => .piEta ihS ihT iht)

private theorem Typing₄.refl₄ {Γ t T} (h : Typing₄ Γ t T) : TermEq₄ Γ t t T :=
  h.ind_only (fun i hΓ => .uCong i hΓ) (fun hΓ => .nCong hΓ) (fun _ _ ihS ihT => .piCong ihS ihT)
    (fun hΓ hx => .varCong hΓ hx) (fun hΓ => .zeCong hΓ) (fun _ iht => .suCong iht)
    (fun hS _ _ iht => .lamCong hS iht) (fun hS hT _ _ _ _ ihr ihs => .appCong hS hT ihr ihs)
    (fun _ _ _ _ ihT ihz ihs iht => .recCong ihT ihz ihs iht)
    (fun hT _ hsub _ iht => .tmSubsump hT iht hsub)

private theorem Typing₄.ctxWf₄ {Γ t T} (h : Typing₄ Γ t T) : CtxWf₄ Γ :=
  (judge₄_mutual_ind CtxWf₄ (fun Γ _ _ => CtxWf₄ Γ)
    (fun Γ _ _ => CtxWf₄ Γ) (fun Γ _ _ _ => CtxWf₄ Γ) CtxWf₄.emp (fun hΓ hS _ _ => .ext hΓ hS)
    (fun _ hΓ _ => hΓ) (fun hΓ _ => hΓ) (fun _ _ ihS _ => ihS) (fun hΓ _ _ => hΓ)
    (fun hΓ _ => hΓ) (fun _ iht => iht) (fun _ _ ihS _ => ihS) (fun _ _ _ _ ihS _ _ _ => ihS)
    (fun _ _ _ _ _ _ _ iht => iht) (fun _ _ _ ihT _ _ => ihT)
    (fun hΓ _ _ => hΓ) (fun _ _ ih1 _ => ih1) (fun _ _ ihT _ => ihT)
    (fun _ _ _ _ _ _ ihS _ _ _ _ _ => ihS) (fun _ ih1 => ih1) (fun _ _ ih1 _ => ih1)
    (fun _ _ _ ihT _ _ => ihT) (fun hΓ _ _ => hΓ) (fun _ hΓ _ => hΓ) (fun hΓ _ => hΓ)
    (fun _ _ ihS _ => ihS) (fun hΓ _ => hΓ) (fun _ iht => iht) (fun _ _ ihS _ => ihS)
    (fun _ _ _ _ _ _ ihr _ => ihr) (fun _ _ _ _ _ _ _ iht => iht)
    (fun _ _ _ _ ihS _ _ _ => ihS) (fun _ _ _ _ ihz _ => ihz)
    (fun _ _ _ _ _ _ _ iht => iht) (fun _ _ _ ihS _ _ => ihS)).2.1 h

private def WkTyping₄ (Γ : Ctx) (φ : Wk) (Δ : Ctx) : Prop :=
  CtxWf₄ Γ ∧ CtxWf₄ Δ ∧ ∀ x T, CtxLookup x T Δ → CtxLookup (φ x) (T.wk φ) Γ

private theorem wkTyping₄_shift {Γ S i} (hΓ : CtxWf₄ Γ) (hS : Typing₄ Γ S (.ty i)) :
    WkTyping₄ (S :: Γ) wkShift Γ := ⟨.ext hΓ hS, hΓ, fun _ _ hx => .there S hx⟩

private theorem wkTyping₄_comp {Γ Δ Θ φ ψ} (hψ : WkTyping₄ Γ ψ Δ) (hφ : WkTyping₄ Δ φ Θ) :
    WkTyping₄ Γ (wkComp φ ψ) Θ := by
  refine ⟨hψ.1, hφ.2.1, fun x T hx => ?_⟩
  rw [wkComp_apply, ← T.wk_wk φ ψ]; exact hψ.2.2 (φ x) (T.wk φ) (hφ.2.2 x T hx)

private theorem wk₄_ze_eq (T : Exp) (ψ : Wk) :
    (T.subst (substSingle .ze)).wk ψ = (T.wk (wkQ ψ)).subst (substSingle .ze) := by
  rw [← T.wk_substSingle_comm ψ .ze, Exp.wk_ze]

private theorem wk₄_step_eq (T : Exp) (Ξ : Ctx) (φ : Wk) :
    (T.subst recStepMotiveSubst).wk (wkQN (T :: .nat :: Ξ).length φ) =
      (T.wk (wkQ (wkQN Ξ.length φ))).subst recStepMotiveSubst := by
  rw [List.length_cons, List.length_cons, wkQN_succ, wkQN_succ,
    ← T.wk_wkQ_recStepMotiveSubst (wkQN Ξ.length φ)]

private theorem subst₄_ze_eq (T : Exp) (τ : Subst) :
    (T.subst (substSingle .ze)).subst τ = (T.subst (substQ τ)).subst (substSingle .ze) := by
  rw [← T.subst_ext_comm τ .ze, Exp.subst_ze]

private theorem subst₄_step_eq (T : Exp) (Ξ : Ctx) (σ : Subst) :
    (T.subst recStepMotiveSubst).subst (substQN (T :: .nat :: Ξ).length σ) =
      (T.subst (substQ (substQN Ξ.length σ))).subst recStepMotiveSubst := by
  rw [List.length_cons, List.length_cons, substQN_succ, substQN_succ,
    ← T.subst_substQ_recStepMotiveSubst (substQN Ξ.length σ)]

private theorem wk₄_telescope_mutual {Γ Δ φ} (hφ : WkTyping₄ Γ φ Δ) :
    (∀ {Δ'}, CtxWf₄ Δ' → ∀ Ξ, Δ' = Ξ ++ Δ → CtxWf₄ (wkCtx φ Ξ ++ Γ)) ∧
    (∀ {Δ' t T}, Typing₄ Δ' t T → ∀ Ξ, Δ' = Ξ ++ Δ →
      Typing₄ (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ))) ∧
    (∀ {Δ' S T}, Subtyping₄ Δ' S T → ∀ Ξ, Δ' = Ξ ++ Δ →
      Subtyping₄ (wkCtx φ Ξ ++ Γ) (S.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ))) ∧
    (∀ {Δ' t t' T}, TermEq₄ Δ' t t' T → ∀ Ξ, Δ' = Ξ ++ Δ →
      TermEq₄ (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ))
        (t'.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ))) :=
  judge₄_mutual_ind
    (fun Δ' => ∀ Ξ, Δ' = Ξ ++ Δ → CtxWf₄ (wkCtx φ Ξ ++ Γ))
    (fun Δ' t T => ∀ Ξ, Δ' = Ξ ++ Δ →
      Typing₄ (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ)))
    (fun Δ' S T => ∀ Ξ, Δ' = Ξ ++ Δ →
      Subtyping₄ (wkCtx φ Ξ ++ Γ) (S.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ)))
    (fun Δ' t t' T => ∀ Ξ, Δ' = Ξ ++ Δ →
      TermEq₄ (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ))
        (t'.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ)))
    (fun Ξ hΞ => by cases Ξ <;> [exact hφ.1; cases hΞ])
    (fun _ _ ihΔ₀ ihS Ξ hΞ => by
      cases Ξ <;> [exact hφ.1; (rename_i Ξ'; cases hΞ; exact .ext (ihΔ₀ Ξ' rfl) (ihS Ξ' rfl))])
    (fun i _ ihΓ Ξ hΞ => .uWf i (ihΓ Ξ hΞ)) (fun _ ihΓ Ξ hΞ => .nWf (ihΓ Ξ hΞ))
    (fun _ _ ihS ihT Ξ hΞ => .piWf (ihS Ξ hΞ) (ihT (_ :: Ξ) (by simp [hΞ])))
    (fun _ hx ihΓ Ξ hΞ => by
      have hWf := ihΓ Ξ hΞ; subst hΞ; exact .var hWf (ctxLookup_wkCtx hφ.2.2 Ξ _ _ hx))
    (fun _ ihΓ Ξ hΞ => .zeI (ihΓ Ξ hΞ)) (fun _ iht Ξ hΞ => .suI (iht Ξ hΞ))
    (fun _ _ ihS iht Ξ hΞ => .lamI (ihS Ξ hΞ) (iht (_ :: Ξ) (by simp [hΞ])))
    (fun {_ S T _ s _} _ _ _ _ ihS ihT ihr ihs Ξ hΞ => by
      rw [Exp.wk_app, ← T.wk_substSingle_comm (wkQN Ξ.length φ) s]
      exact .lamE (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (ihr Ξ hΞ) (ihs Ξ hΞ))
    (fun {_ T _ _ t _} _ _ _ _ ihT ihz ihs iht Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [wk₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [wk₄_step_eq T Ξ φ] at hs'
      rw [Exp.wk_elimN, ← T.wk_substSingle_comm (wkQN Ξ.length φ) t]
      exact .nE (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs' (iht Ξ hΞ))
    (fun _ _ _ ihT iht ihsub Ξ hΞ => .subsump (ihT Ξ hΞ) (iht Ξ hΞ) (ihsub Ξ hΞ))
    (fun _ hij ihΓ Ξ hΞ => .subUniv (ihΓ Ξ hΞ) hij)
    (fun _ _ ih1 ih2 Ξ hΞ => .subTrans (ih1 Ξ hΞ) (ih2 Ξ hΞ))
    (fun _ _ ihT ihEq Ξ hΞ => .subEq (ihT Ξ hΞ) (ihEq Ξ hΞ))
    (fun _ _ _ _ _ _ ihS ihS' ihEqS ihT ihT' ihsubT Ξ hΞ =>
      .subPi (ihS Ξ hΞ) (ihS' Ξ hΞ) (ihEqS Ξ hΞ) (ihT (_ :: Ξ) (by simp [hΞ]))
        (ihT' (_ :: Ξ) (by simp [hΞ])) (ihsubT (_ :: Ξ) (by simp [hΞ])))
    (fun _ ih1 Ξ hΞ => .tmSym (ih1 Ξ hΞ)) (fun _ _ ih1 ih2 Ξ hΞ => .tmTrans (ih1 Ξ hΞ) (ih2 Ξ hΞ))
    (fun _ _ _ ihT ihEq ihsub Ξ hΞ => .tmSubsump (ihT Ξ hΞ) (ihEq Ξ hΞ) (ihsub Ξ hΞ))
    (fun _ hx ihΓ Ξ hΞ => by
      have hWf := ihΓ Ξ hΞ; subst hΞ; exact .varCong hWf (ctxLookup_wkCtx hφ.2.2 Ξ _ _ hx))
    (fun i _ ihΓ Ξ hΞ => .uCong i (ihΓ Ξ hΞ)) (fun _ ihΓ Ξ hΞ => .nCong (ihΓ Ξ hΞ))
    (fun _ _ ihS ihT Ξ hΞ => .piCong (ihS Ξ hΞ) (ihT (_ :: Ξ) (by simp [hΞ])))
    (fun _ ihΓ Ξ hΞ => .zeCong (ihΓ Ξ hΞ)) (fun _ iht Ξ hΞ => .suCong (iht Ξ hΞ))
    (fun _ _ ihS iht Ξ hΞ => .lamCong (ihS Ξ hΞ) (iht (_ :: Ξ) (by simp [hΞ])))
    (fun {_ S T _ _ s _ _} _ _ _ _ ihS ihT ihr ihs Ξ hΞ => by
      rw [Exp.wk_app, Exp.wk_app, ← T.wk_substSingle_comm (wkQN Ξ.length φ) s]
      exact .appCong (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (ihr Ξ hΞ) (ihs Ξ hΞ))
    (fun {_ T _ _ _ _ _ t _ _} _ _ _ _ ihT ihz ihs iht Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [wk₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [wk₄_step_eq T Ξ φ] at hs'
      rw [Exp.wk_elimN, Exp.wk_elimN, ← T.wk_substSingle_comm (wkQN Ξ.length φ) t]
      exact .recCong (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs' (iht Ξ hΞ))
    (fun {_ S T t s _} _ _ _ _ ihS ihT iht ihs Ξ hΞ => by
      rw [Exp.wk_app, Exp.wk_lam, ← t.wk_substSingle_comm (wkQN Ξ.length φ) s,
        ← T.wk_substSingle_comm (wkQN Ξ.length φ) s]
      exact .piBeta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
        (iht (S :: Ξ) (by simp [hΞ])) (ihs Ξ hΞ))
    (fun {_ T _ _ _} _ _ _ ihT ihz ihs Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [wk₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [wk₄_step_eq T Ξ φ] at hs'
      rw [Exp.wk_elimN, Exp.wk_ze, wk₄_ze_eq]
      exact .nBetaZe (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs')
    (fun {_ T z s t _} _ _ _ _ ihT ihz ihs iht Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [wk₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [wk₄_step_eq T Ξ φ] at hs'
      rw [Exp.wk_elimN, Exp.wk_su, ← s.wk_wkQ_wkQ_substDouble (wkQN Ξ.length φ) t (.elimN T z s t),
        ← T.wk_substSingle_comm (wkQN Ξ.length φ) (.su t), Exp.wk_su]
      exact .nBetaSu (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs' (iht Ξ hΞ))
    (fun {_ S _ t _} _ _ _ ihS ihT iht Ξ hΞ => by
      have hcomm : (t.wk wkShift).wk (wkQ (wkQN Ξ.length φ)) =
          (t.wk (wkQN Ξ.length φ)).wk wkShift := by rw [Exp.wk_wk, Exp.wk_wk]; rfl
      rw [Exp.wk_lam, Exp.wk_app, Exp.wk_var, wkQ_zero, hcomm, Exp.wk_pi]
      exact .piEta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (iht Ξ hΞ))

private theorem Typing₄.wk₄ {Γ Δ t T φ} (h : Typing₄ Γ t T) (hφ : WkTyping₄ Δ φ Γ) :
    Typing₄ Δ (t.wk φ) (T.wk φ) := (wk₄_telescope_mutual hφ).2.1 h [] rfl

private theorem TermEq₄.wk₄ {Γ Δ t t' T φ} (h : TermEq₄ Γ t t' T) (hφ : WkTyping₄ Δ φ Γ) :
    TermEq₄ Δ (t.wk φ) (t'.wk φ) (T.wk φ) := (wk₄_telescope_mutual hφ).2.2.2 h [] rfl

private theorem wkTyping₄_q {Γ Δ φ S i} (hφ : WkTyping₄ Γ φ Δ) (hS : Typing₄ Δ S (.ty i)) :
    WkTyping₄ (S.wk φ :: Γ) (wkQ φ) (S :: Δ) :=
  ⟨.ext hφ.1 (hS.wk₄ hφ), .ext hφ.2.1 hS, ctxLookup_wkQ S hφ.2.2⟩

private def SubstTyping₄ (Γ : Ctx) (σ : Subst) (Δ : Ctx) : Prop :=
  CtxWf₄ Γ ∧ CtxWf₄ Δ ∧ ∀ x T, CtxLookup x T Δ → Typing₄ Γ (σ x) (T.subst σ)

private theorem substTyping₄_id {Γ} (hΓ : CtxWf₄ Γ) : SubstTyping₄ Γ substId Γ := by
  refine ⟨hΓ, hΓ, fun x T hx => ?_⟩; rw [substId_apply, T.subst_id]; exact .var hΓ hx

private theorem substTyping₄_ext {Γ Δ σ S s i}
    (hσ : SubstTyping₄ Γ σ Δ) (hS : Typing₄ Δ S (.ty i)) (hs : Typing₄ Γ s (S.subst σ)) :
    SubstTyping₄ Γ (substExt σ s) (S :: Δ) := by
  refine ⟨hσ.1, .ext hσ.2.1 hS, fun y T hy => ?_⟩
  cases hy with
  | here _ S => rw [substExt_zero, S.wk_subst, substComp_shift_ext]; exact hs
  | there _ hy' =>
    rename_i z T'; rw [substExt_succ, T'.wk_subst, substComp_shift_ext]; exact hσ.2.2 z T' hy'

private theorem substTyping₄_single {Γ S s i}
    (hΓ : CtxWf₄ Γ) (hS : Typing₄ Γ S (.ty i)) (hs : Typing₄ Γ s S) :
    SubstTyping₄ Γ (substSingle s) (S :: Γ) :=
  substTyping₄_ext (substTyping₄_id hΓ) hS (by rwa [S.subst_id])

private theorem substTyping₄_wk {Γ Γ' Δ σ φ}
    (hσ : SubstTyping₄ Γ σ Δ) (hφ : WkTyping₄ Γ' φ Γ) : SubstTyping₄ Γ' (substWk σ φ) Δ := by
  refine ⟨hφ.1, hσ.2.1, fun x T hx => ?_⟩
  rw [substWk_apply, ← T.subst_wk σ φ]; exact (hσ.2.2 x T hx).wk₄ hφ

private theorem ctxLookup_substCtx₄ {Γ Δ σ}
    (hσ : ∀ x T, CtxLookup x T Δ → Typing₄ Γ (σ x) (T.subst σ)) (Ξ : Ctx)
    (hWf : CtxWf₄ (substCtx σ Ξ ++ Γ)) :
    ∀ x T, CtxLookup x T (Ξ ++ Δ) →
      Typing₄ (substCtx σ Ξ ++ Γ) (substQN Ξ.length σ x) (T.subst (substQN Ξ.length σ)) := by
  induction Ξ with
  | nil => exact hσ
  | cons S Ξ ih =>
    intro x T hx; cases hWf with
    | ext hWf' hSσ =>
      cases hx with
      | here _ S =>
        rw [List.length_cons, substQN_succ, substQ_zero, S.wk_shift_subst_q]
        exact .var (.ext hWf' hSσ) (.here (substCtx σ Ξ ++ Γ) (S.subst (substQN Ξ.length σ)))
      | there _ hx' =>
        rename_i z T'; rw [List.length_cons, substQN_succ, substQ_succ, T'.wk_shift_subst_q]
        exact (ih hWf' z T' hx').wk₄ (wkTyping₄_shift hWf' hSσ)

private theorem subst₄_telescope_mutual {Γ Δ σ} (hσ : SubstTyping₄ Γ σ Δ) :
    (∀ {Δ'}, CtxWf₄ Δ' → ∀ Ξ, Δ' = Ξ ++ Δ → CtxWf₄ (substCtx σ Ξ ++ Γ)) ∧
    (∀ {Δ' t T}, Typing₄ Δ' t T → ∀ Ξ, Δ' = Ξ ++ Δ →
      Typing₄ (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ))) ∧
    (∀ {Δ' S T}, Subtyping₄ Δ' S T → ∀ Ξ, Δ' = Ξ ++ Δ →
      Subtyping₄ (substCtx σ Ξ ++ Γ) (S.subst (substQN Ξ.length σ))
        (T.subst (substQN Ξ.length σ))) ∧
    (∀ {Δ' t t' T}, TermEq₄ Δ' t t' T → ∀ Ξ, Δ' = Ξ ++ Δ →
      TermEq₄ (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ))
        (t'.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ))) :=
  judge₄_mutual_ind
    (fun Δ' => ∀ Ξ, Δ' = Ξ ++ Δ → CtxWf₄ (substCtx σ Ξ ++ Γ))
    (fun Δ' t T => ∀ Ξ, Δ' = Ξ ++ Δ →
      Typing₄ (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ)))
    (fun Δ' S T => ∀ Ξ, Δ' = Ξ ++ Δ →
      Subtyping₄ (substCtx σ Ξ ++ Γ) (S.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ)))
    (fun Δ' t t' T => ∀ Ξ, Δ' = Ξ ++ Δ →
      TermEq₄ (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ))
        (t'.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ)))
    (fun Ξ hΞ => by cases Ξ <;> [exact hσ.1; cases hΞ])
    (fun _ _ ihΔ₀ ihS Ξ hΞ => by
      cases Ξ <;> [exact hσ.1; (rename_i Ξ'; cases hΞ; exact .ext (ihΔ₀ Ξ' rfl) (ihS Ξ' rfl))])
    (fun i _ ihΓ Ξ hΞ => .uWf i (ihΓ Ξ hΞ)) (fun _ ihΓ Ξ hΞ => .nWf (ihΓ Ξ hΞ))
    (fun _ _ ihS ihT Ξ hΞ => .piWf (ihS Ξ hΞ) (ihT (_ :: Ξ) (by simp [hΞ])))
    (fun _ hx ihΓ Ξ hΞ => by
      have hWf := ihΓ Ξ hΞ; subst hΞ; exact ctxLookup_substCtx₄ hσ.2.2 Ξ hWf _ _ hx)
    (fun _ ihΓ Ξ hΞ => .zeI (ihΓ Ξ hΞ)) (fun _ iht Ξ hΞ => .suI (iht Ξ hΞ))
    (fun _ _ ihS iht Ξ hΞ => .lamI (ihS Ξ hΞ) (iht (_ :: Ξ) (by simp [hΞ])))
    (fun {_ S T _ s _} _ _ _ _ ihS ihT ihr ihs Ξ hΞ => by
      rw [Exp.subst_app, ← T.subst_ext_comm (substQN Ξ.length σ) s]
      exact .lamE (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (ihr Ξ hΞ) (ihs Ξ hΞ))
    (fun {_ T _ _ t _} _ _ _ _ ihT ihz ihs iht Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [subst₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [subst₄_step_eq T Ξ σ] at hs'
      rw [Exp.subst_elimN, ← T.subst_ext_comm (substQN Ξ.length σ) t]
      exact .nE (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs' (iht Ξ hΞ))
    (fun _ _ _ ihT iht ihsub Ξ hΞ => .subsump (ihT Ξ hΞ) (iht Ξ hΞ) (ihsub Ξ hΞ))
    (fun _ hij ihΓ Ξ hΞ => .subUniv (ihΓ Ξ hΞ) hij)
    (fun _ _ ih1 ih2 Ξ hΞ => .subTrans (ih1 Ξ hΞ) (ih2 Ξ hΞ))
    (fun _ _ ihT ihEq Ξ hΞ => .subEq (ihT Ξ hΞ) (ihEq Ξ hΞ))
    (fun _ _ _ _ _ _ ihS ihS' ihEqS ihT ihT' ihsubT Ξ hΞ =>
      .subPi (ihS Ξ hΞ) (ihS' Ξ hΞ) (ihEqS Ξ hΞ) (ihT (_ :: Ξ) (by simp [hΞ]))
        (ihT' (_ :: Ξ) (by simp [hΞ])) (ihsubT (_ :: Ξ) (by simp [hΞ])))
    (fun _ ih1 Ξ hΞ => .tmSym (ih1 Ξ hΞ)) (fun _ _ ih1 ih2 Ξ hΞ => .tmTrans (ih1 Ξ hΞ) (ih2 Ξ hΞ))
    (fun _ _ _ ihT ihEq ihsub Ξ hΞ => .tmSubsump (ihT Ξ hΞ) (ihEq Ξ hΞ) (ihsub Ξ hΞ))
    (fun _ hx ihΓ Ξ hΞ => by
      have hWf := ihΓ Ξ hΞ; subst hΞ; exact (ctxLookup_substCtx₄ hσ.2.2 Ξ hWf _ _ hx).refl₄)
    (fun i _ ihΓ Ξ hΞ => .uCong i (ihΓ Ξ hΞ)) (fun _ ihΓ Ξ hΞ => .nCong (ihΓ Ξ hΞ))
    (fun _ _ ihS ihT Ξ hΞ => .piCong (ihS Ξ hΞ) (ihT (_ :: Ξ) (by simp [hΞ])))
    (fun _ ihΓ Ξ hΞ => .zeCong (ihΓ Ξ hΞ)) (fun _ iht Ξ hΞ => .suCong (iht Ξ hΞ))
    (fun _ _ ihS iht Ξ hΞ => .lamCong (ihS Ξ hΞ) (iht (_ :: Ξ) (by simp [hΞ])))
    (fun {_ S T _ _ s _ _} _ _ _ _ ihS ihT ihr ihs Ξ hΞ => by
      rw [Exp.subst_app, Exp.subst_app, ← T.subst_ext_comm (substQN Ξ.length σ) s]
      exact .appCong (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (ihr Ξ hΞ) (ihs Ξ hΞ))
    (fun {_ T _ _ _ _ _ t _ _} _ _ _ _ ihT ihz ihs iht Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [subst₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [subst₄_step_eq T Ξ σ] at hs'
      rw [Exp.subst_elimN, Exp.subst_elimN, ← T.subst_ext_comm (substQN Ξ.length σ) t]
      exact .recCong (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs' (iht Ξ hΞ))
    (fun {_ S T t s _} _ _ _ _ ihS ihT iht ihs Ξ hΞ => by
      rw [Exp.subst_app, Exp.subst_lam, ← t.subst_ext_comm (substQN Ξ.length σ) s,
        ← T.subst_ext_comm (substQN Ξ.length σ) s]
      exact .piBeta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
        (iht (S :: Ξ) (by simp [hΞ])) (ihs Ξ hΞ))
    (fun {_ T _ _ _} _ _ _ ihT ihz ihs Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [subst₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [subst₄_step_eq T Ξ σ] at hs'
      rw [Exp.subst_elimN, Exp.subst_ze, subst₄_ze_eq]
      exact .nBetaZe (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs')
    (fun {_ T z s t _} _ _ _ _ ihT ihz ihs iht Ξ hΞ => by
      have hz' := ihz Ξ hΞ; rw [subst₄_ze_eq] at hz'
      have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ]); rw [subst₄_step_eq T Ξ σ] at hs'
      rw [Exp.subst_elimN, Exp.subst_su,
        ← s.subst_substQ_substQ_substDouble (substQN Ξ.length σ) t (.elimN T z s t),
        ← T.subst_ext_comm (substQN Ξ.length σ) (.su t), Exp.subst_su]
      exact .nBetaSu (ihT (.nat :: Ξ) (by simp [hΞ])) hz' hs' (iht Ξ hΞ))
    (fun {_ S _ _ _} _ _ _ ihS ihT iht Ξ hΞ => by
      simp only [Exp.subst_lam, Exp.subst_app, Exp.subst_var, substQ_zero,
        Exp.wk_shift_subst_q, Exp.subst_pi]
      exact .piEta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (iht Ξ hΞ))

private theorem Typing₄.subst₄ {Γ Δ t T σ} (h : Typing₄ Δ t T) (hσ : SubstTyping₄ Γ σ Δ) :
    Typing₄ Γ (t.subst σ) (T.subst σ) := (subst₄_telescope_mutual hσ).2.1 h [] rfl

private theorem TermEq₄.subst₄ {Γ Δ t t' T σ} (h : TermEq₄ Δ t t' T) (hσ : SubstTyping₄ Γ σ Δ) :
    TermEq₄ Γ (t.subst σ) (t'.subst σ) (T.subst σ) := (subst₄_telescope_mutual hσ).2.2.2 h [] rfl

private theorem Subtyping₄.subst₄ {Γ Δ S T σ} (h : Subtyping₄ Δ S T) (hσ : SubstTyping₄ Γ σ Δ) :
    Subtyping₄ Γ (S.subst σ) (T.subst σ) := (subst₄_telescope_mutual hσ).2.2.1 h [] rfl

private theorem substTyping₄_q {Γ Δ σ S i} (hσ : SubstTyping₄ Γ σ Δ) (hS : Typing₄ Δ S (.ty i)) :
    SubstTyping₄ (S.subst σ :: Γ) (substQ σ) (S :: Δ) := by
  have hSσ := hS.subst₄ hσ; have hΓext := CtxWf₄.ext hσ.1 hSσ
  refine ⟨hΓext, .ext hσ.2.1 hS, fun y T hy => ?_⟩
  cases hy with
  | here _ S => rw [substQ_zero, S.wk_shift_subst_q]; exact .var hΓext (.here Γ (S.subst σ))
  | there _ hy' =>
    rename_i z T'; rw [substQ_succ, T'.wk_shift_subst_q]
    exact (hσ.2.2 z T' hy').wk₄ (wkTyping₄_shift hσ.1 hSσ)

private theorem substTyping₄_comp {Γ Γ' Δ σ τ}
    (hσ : SubstTyping₄ Γ σ Δ) (hτ : SubstTyping₄ Γ' τ Γ) : SubstTyping₄ Γ' (substComp σ τ) Δ := by
  refine ⟨hτ.1, hσ.2.1, fun x T hx => ?_⟩
  rw [substComp_apply, ← T.subst_subst σ τ]; exact (hσ.2.2 x T hx).subst₄ hτ

private theorem Typing₄.substSingle₄ {Γ S t T s}
    (ht : Typing₄ (S :: Γ) t T) (hs : Typing₄ Γ s S) :
    Typing₄ Γ (t.subst (substSingle s)) (T.subst (substSingle s)) := by
  cases ht.ctxWf₄ with | ext hΓ hS => exact ht.subst₄ (substTyping₄_single hΓ hS hs)

private theorem substTyping₄_id_conv {Γ S S' i}
    (hS : Typing₄ Γ S (.ty i)) (hS' : Typing₄ Γ S' (.ty i)) (hEq : TermEq₄ Γ S S' (.ty i)) :
    SubstTyping₄ (S' :: Γ) substId (S :: Γ) := by
  have hΓ := hS.ctxWf₄; have hΓS' := CtxWf₄.ext hΓ hS'; have hwk := wkTyping₄_shift hΓ hS'
  refine ⟨hΓS', .ext hΓ hS, fun y T hy => ?_⟩; rw [substId_apply, T.subst_id]
  cases hy with
  | here _ S =>
    exact .subsump (hS.wk₄ hwk) (.var hΓS' (.here Γ S'))
      (.subEq (hS.wk₄ hwk) ((TermEq₄.tmSym hEq).wk₄ hwk))
  | there _ hy' => exact .var hΓS' (.there S' hy')

private def SubstEquiv₄ (Γ : Ctx) (σ σ' : Subst) (Δ : Ctx) : Prop :=
  SubstTyping₄ Γ σ Δ ∧ SubstTyping₄ Γ σ' Δ ∧
    ∀ x T, CtxLookup x T Δ → TermEq₄ Γ (σ x) (σ' x) (T.subst σ)

private theorem substEquiv₄_id {Γ} (hΓ : CtxWf₄ Γ) : SubstEquiv₄ Γ substId substId Γ :=
  ⟨substTyping₄_id hΓ, substTyping₄_id hΓ, fun x T hx => ((substTyping₄_id hΓ).2.2 x T hx).refl₄⟩

private theorem substEquiv₄_ext {Γ Δ σ σ' S s s' i} (hσσ' : SubstEquiv₄ Γ σ σ' Δ)
    (hS : Typing₄ Δ S (.ty i)) (hs : Typing₄ Γ s (S.subst σ)) (hs' : Typing₄ Γ s' (S.subst σ'))
    (hss' : TermEq₄ Γ s s' (S.subst σ)) :
    SubstEquiv₄ Γ (substExt σ s) (substExt σ' s') (S :: Δ) := by
  refine ⟨substTyping₄_ext hσσ'.1 hS hs, substTyping₄_ext hσσ'.2.1 hS hs', fun y T hy => ?_⟩
  cases hy with
  | here _ S => rw [substExt_zero, substExt_zero, S.wk_subst, substComp_shift_ext]; exact hss'
  | there _ hy' =>
    rename_i z T'; rw [substExt_succ, substExt_succ, T'.wk_subst, substComp_shift_ext]
    exact hσσ'.2.2 z T' hy'

private theorem substEquiv₄_q_aux {Γ Δ σ σ' S i} (hσσ' : SubstEquiv₄ Γ σ σ' Δ)
    (hS : Typing₄ Δ S (.ty i)) (hSEq : TermEq₄ Γ (S.subst σ) (S.subst σ') (.ty i)) :
    SubstEquiv₄ (S.subst σ :: Γ) (substQ σ) (substQ σ') (S :: Δ) := by
  have hSσ := hS.subst₄ hσσ'.1; have hqσ := substTyping₄_q hσσ'.1 hS
  have hqσ' : SubstTyping₄ (S.subst σ :: Γ) (substQ σ') (S :: Δ) := by
    simpa [substComp_id_right] using substTyping₄_comp (substTyping₄_q hσσ'.2.1 hS)
      (substTyping₄_id_conv (hS.subst₄ hσσ'.2.1) hSσ (.tmSym hSEq))
  refine ⟨hqσ, hqσ', fun y T hy => ?_⟩
  cases hy with
  | here _ S =>
    rw [substQ_zero, substQ_zero, S.wk_shift_subst_q]; exact .varCong hqσ.1 (.here Γ (S.subst σ))
  | there _ hy' =>
    rename_i z T'; rw [substQ_succ, substQ_succ, T'.wk_shift_subst_q]
    exact (hσσ'.2.2 z T' hy').wk₄ (wkTyping₄_shift hσσ'.1.1 hSσ)

private theorem Typing₄.substEquiv₄ {Γ Δ t T σ σ'}
    (h : Typing₄ Δ t T) (hσσ' : SubstEquiv₄ Γ σ σ' Δ) :
    TermEq₄ Γ (t.subst σ) (t.subst σ') (T.subst σ) := by
  induction h using Typing₄.ind_only generalizing Γ σ σ' with
  | uWf i _ => exact .uCong i hσσ'.1.1
  | nWf _ => exact .nCong hσσ'.1.1
  | piWf hS _ ihS ihT => exact .piCong (ihS hσσ') (ihT (substEquiv₄_q_aux hσσ' hS (ihS hσσ')))
  | var _ hx => exact hσσ'.2.2 _ _ hx
  | zeI _ => exact .zeCong hσσ'.1.1
  | suI _ iht => exact .suCong (iht hσσ')
  | lamI hS _ ihS iht =>
    exact .lamCong (hS.subst₄ hσσ'.1) (iht (substEquiv₄_q_aux hσσ' hS (ihS hσσ')))
  | @lamE _ S T _ s _ hS hT _ _ _ _ ihr ihs =>
    rw [Exp.subst_app, Exp.subst_app, ← T.subst_ext_comm σ s]
    exact .appCong (hS.subst₄ hσσ'.1) (hT.subst₄ (substTyping₄_q hσσ'.1 hS)) (ihr hσσ') (ihs hσσ')
  | @nE _ T _ _ t _ hT _ _ _ ihT ihz ihs iht =>
    have hq1 := substEquiv₄_q_aux hσσ' (.nWf hσσ'.1.2.1) (.nCong hσσ'.1.1)
    have hTEq := ihT hq1; have hzEq := ihz hσσ'; rw [subst₄_ze_eq] at hzEq
    have hsEq := ihs (substEquiv₄_q_aux hq1 hT hTEq)
    rw [← T.subst_substQ_recStepMotiveSubst σ] at hsEq
    rw [Exp.subst_elimN, Exp.subst_elimN, ← T.subst_ext_comm σ t]
    exact .recCong hTEq hzEq hsEq (iht hσσ')
  | subsump hT _ hsub _ iht => exact .tmSubsump (hT.subst₄ hσσ'.1) (iht hσσ') (hsub.subst₄ hσσ'.1)

private theorem Typing₄.liftUniv₄ {Γ T i j} (hT : Typing₄ Γ T (.ty i)) (hij : i ≤ j) :
    Typing₄ Γ T (.ty j) := .subsump (.uWf j hT.ctxWf₄) hT (.subUniv hT.ctxWf₄ hij)

private theorem CtxLookup.typing₄ {Γ x T} (hΓ : CtxWf₄ Γ) (hx : CtxLookup x T Γ) :
    ∃ i, Typing₄ Γ T (.ty i) := by
  induction hx with
  | here _ _ => cases hΓ with | ext hΓ₀ hT₀ => exact ⟨_, hT₀.wk₄ (wkTyping₄_shift hΓ₀ hT₀)⟩
  | there _ _ ih =>
    cases hΓ with
    | ext hΓ₀ hT₀ => rcases ih hΓ₀ with ⟨i, hS⟩; exact ⟨i, hS.wk₄ (wkTyping₄_shift hΓ₀ hT₀)⟩

private theorem presup₄_recCong {Γ T₁ T₂ z₁ z₂ s₁ s₂ t₁ t₂ i}
    (hT : TermEq₄ (.nat :: Γ) T₁ T₂ (.ty i)) (ht : TermEq₄ Γ t₁ t₂ .nat)
    (hΓNat : CtxWf₄ (.nat :: Γ)) (hΓ : CtxWf₄ Γ)
    (hT1 : Typing₄ (.nat :: Γ) T₁ (.ty i)) (hT2 : Typing₄ (.nat :: Γ) T₂ (.ty i))
    (hz1 : Typing₄ Γ z₁ (T₁.subst (substSingle .ze)))
    (hz2 : Typing₄ Γ z₂ (T₁.subst (substSingle .ze)))
    (hs1 : Typing₄ (T₁ :: .nat :: Γ) s₁ (T₁.subst recStepMotiveSubst))
    (hs2 : Typing₄ (T₁ :: .nat :: Γ) s₂ (T₁.subst recStepMotiveSubst))
    (ht1 : Typing₄ Γ t₁ .nat) (ht2 : Typing₄ Γ t₂ .nat) :
    CtxWf₄ Γ ∧ Typing₄ Γ (.elimN T₁ z₁ s₁ t₁) (T₁.subst (substSingle t₁)) ∧
      Typing₄ Γ (.elimN T₂ z₂ s₂ t₂) (T₁.subst (substSingle t₁)) ∧
      ∃ j, Typing₄ Γ (T₁.subst (substSingle t₁)) (.ty j) := by
  have hT2ze := hT2.substSingle₄ (.zeI hΓ)
  have hz2_T2 := Typing₄.subsump hT2ze hz2
    (.subEq hT2ze (hT.subst₄ (substTyping₄_single hΓ (.nWf hΓ) (.zeI hΓ))))
  have hs2_ctx : Typing₄ (T₂ :: .nat :: Γ) s₂ (T₁.subst recStepMotiveSubst) := by
    simpa using hs2.subst₄ (substTyping₄_id_conv hT1 hT2 hT)
  have hStepSub : SubstTyping₄ (T₂ :: .nat :: Γ) recStepMotiveSubst (.nat :: Γ) := by
    have hwk2 := wkTyping₄_comp (wkTyping₄_shift hΓNat hT2) (wkTyping₄_shift hΓ (.nWf hΓ))
    exact substTyping₄_ext (substTyping₄_wk (substTyping₄_id hΓ) hwk2) (.nWf hΓ)
      (.suI (.var (.ext hΓNat hT2) (.there T₂ (.here Γ .nat))))
  have hT2Step := hT2.subst₄ hStepSub
  have hs2_T2 := Typing₄.subsump hT2Step hs2_ctx (.subEq hT2Step (hT.subst₄ hStepSub))
  have hT1t1 := hT1.substSingle₄ ht1
  have hT2t2_eq_T2t1 := hT2.substEquiv₄
    (substEquiv₄_ext (substEquiv₄_id hΓ) (.nWf hΓ) ht2 ht1 (.tmSym ht))
  have hT2t1_eq_T1t1 := (TermEq₄.tmSym hT).subst₄ (substTyping₄_single hΓ (.nWf hΓ) ht1)
  exact ⟨hΓ, .nE hT1 hz1 hs1 ht1, .subsump hT1t1 (.nE hT2 hz2_T2 hs2_T2 ht2)
    (.subEq hT1t1 (.tmTrans hT2t2_eq_T2t1 hT2t1_eq_T1t1)), i, hT1t1⟩

private theorem presup₄_mutual :
    (∀ {Γ}, CtxWf₄ Γ → CtxWf₄ Γ) ∧
    (∀ {Γ t T}, Typing₄ Γ t T → CtxWf₄ Γ ∧ ∃ i, Typing₄ Γ T (.ty i)) ∧
    (∀ {Γ S T}, Subtyping₄ Γ S T → CtxWf₄ Γ ∧ ∃ i, Typing₄ Γ S (.ty i) ∧ Typing₄ Γ T (.ty i)) ∧
    (∀ {Γ t t' T}, TermEq₄ Γ t t' T →
      CtxWf₄ Γ ∧ Typing₄ Γ t T ∧ Typing₄ Γ t' T ∧ ∃ i, Typing₄ Γ T (.ty i)) :=
  judge₄_mutual_ind CtxWf₄ (fun Γ _ T => CtxWf₄ Γ ∧ ∃ i, Typing₄ Γ T (.ty i))
    (fun Γ S T => CtxWf₄ Γ ∧ ∃ i, Typing₄ Γ S (.ty i) ∧ Typing₄ Γ T (.ty i))
    (fun Γ t t' T => CtxWf₄ Γ ∧ Typing₄ Γ t T ∧ Typing₄ Γ t' T ∧ ∃ i, Typing₄ Γ T (.ty i))
    .emp (fun hΓ hS _ _ => .ext hΓ hS)
    (fun i hΓ _ => ⟨hΓ, i + 2, .uWf (i + 1) hΓ⟩) (fun hΓ _ => ⟨hΓ, 1, .uWf 0 hΓ⟩)
    (fun {_ _ _ i} hS _ _ _ => ⟨hS.ctxWf₄, i + 1, .uWf i hS.ctxWf₄⟩)
    (fun hΓ hx _ => ⟨hΓ, hx.typing₄ hΓ⟩) (fun hΓ _ => ⟨hΓ, 0, .nWf hΓ⟩)
    (fun ht _ => ⟨ht.ctxWf₄, 0, .nWf ht.ctxWf₄⟩)
    (fun {_ _ _ _ i} hS _ _ ⟨_, j, hT⟩ => ⟨hS.ctxWf₄, max i j,
      .piWf (hS.liftUniv₄ (Nat.le_max_left i j)) (hT.liftUniv₄ (Nat.le_max_right i j))⟩)
    (fun {_ _ _ _ _ i} hS hT _ hs _ _ _ _ => ⟨hS.ctxWf₄, i, hT.substSingle₄ hs⟩)
    (fun {_ _ _ _ _ i} hT _ _ ht _ _ _ _ => ⟨ht.ctxWf₄, i, hT.substSingle₄ ht⟩)
    (fun {_ _ _ _ i} hT _ _ _ _ _ => ⟨hT.ctxWf₄, i, hT⟩)
    (fun {_ i j} hΓ hij _ =>
      ⟨hΓ, j + 1, (Typing₄.uWf i hΓ).liftUniv₄ (Nat.add_le_add_right hij 1), .uWf j hΓ⟩)
    (fun _ _ ⟨hΓ, i, hS, _⟩ ⟨_, j, _, hU⟩ =>
      ⟨hΓ, max i j, hS.liftUniv₄ (Nat.le_max_left i j), hU.liftUniv₄ (Nat.le_max_right i j)⟩)
    (fun {_ _ _ i} hT _ _ ⟨hΓ, hS, _, _⟩ => ⟨hΓ, i, hS, hT⟩)
    (fun {_ _ _ _ _ i} hS hS' _ hT hT' _ _ _ _ _ _ _ =>
      ⟨hS.ctxWf₄, i, .piWf hS hT, .piWf hS' hT'⟩)
    (fun _ ⟨hΓ, ht, ht', hT⟩ => ⟨hΓ, ht', ht, hT⟩)
    (fun _ _ ⟨hΓ, ht, _, hT⟩ ⟨_, _, ht'', _⟩ => ⟨hΓ, ht, ht'', hT⟩)
    (fun {_ _ _ _ _ i} hT _ hsub _ ⟨hΓ, ht, ht', _⟩ _ =>
      ⟨hΓ, .subsump hT ht hsub, .subsump hT ht' hsub, i, hT⟩)
    (fun hΓ hx _ => ⟨hΓ, .var hΓ hx, .var hΓ hx, hx.typing₄ hΓ⟩)
    (fun i hΓ _ => ⟨hΓ, .uWf i hΓ, .uWf i hΓ, i + 2, .uWf (i + 1) hΓ⟩)
    (fun hΓ _ => ⟨hΓ, .nWf hΓ, .nWf hΓ, 1, .uWf 0 hΓ⟩)
    (fun {Γ _ S' _ T' i} hS _ ⟨hΓ, hS1, hS2, _⟩ ⟨_, hT1, hT2, _⟩ => by
      have hT2' : Typing₄ (S' :: Γ) T' (.ty i) := by
        simpa using hT2.subst₄ (substTyping₄_id_conv hS1 hS2 hS)
      exact ⟨hΓ, .piWf hS1 hT1, .piWf hS2 hT2', i + 1, .uWf i hΓ⟩)
    (fun hΓ _ => ⟨hΓ, .zeI hΓ, .zeI hΓ, 0, .nWf hΓ⟩)
    (fun _ ⟨hΓ, ht1, ht2, _⟩ => ⟨hΓ, .suI ht1, .suI ht2, 0, .nWf hΓ⟩)
    (fun {_ _ _ _ _ i} hS _ _ ⟨_, ht1, ht2, j, hT₀⟩ =>
      ⟨hS.ctxWf₄, .lamI hS ht1, .lamI hS ht2, max i j,
        .piWf (hS.liftUniv₄ (Nat.le_max_left i j)) (hT₀.liftUniv₄ (Nat.le_max_right i j))⟩)
    (fun {Γ S T₀ _ _ s₁ s₂ i} hS hT₀ _ hs _ _ ⟨_, hr1, hr2, _⟩ ⟨_, hs1, hs2, _⟩ => by
      have hΓ := hS.ctxWf₄; have hTs1 := hT₀.substSingle₄ hs1
      have hs2' : Typing₄ Γ s₂ (S.subst substId) := by rwa [S.subst_id]
      have hs1' : Typing₄ Γ s₁ (S.subst substId) := by rwa [S.subst_id]
      have hss' : TermEq₄ Γ s₂ s₁ (S.subst substId) := by rw [S.subst_id]; exact .tmSym hs
      have hTEq : TermEq₄ Γ (T₀.subst (substSingle s₂)) (T₀.subst (substSingle s₁)) (.ty i) :=
        hT₀.substEquiv₄ (substEquiv₄_ext (substEquiv₄_id hΓ) hS hs2' hs1' hss')
      exact ⟨hΓ, .lamE hS hT₀ hr1 hs1, .subsump hTs1 (.lamE hS hT₀ hr2 hs2) (.subEq hTs1 hTEq),
        i, hTs1⟩)
    (fun hT _ _ ht ⟨hΓNat, hT1, hT2, _⟩ ⟨hΓ, hz1, hz2, _⟩ ⟨_, hs1, hs2, _⟩ ⟨_, ht1, ht2, _⟩ =>
      presup₄_recCong hT ht hΓNat hΓ hT1 hT2 hz1 hz2 hs1 hs2 ht1 ht2)
    (fun {_ _ _ _ _ i} hS hT ht hs _ _ _ _ =>
      ⟨hS.ctxWf₄, .lamE hS hT (.lamI hS ht) hs, ht.substSingle₄ hs, i, hT.substSingle₄ hs⟩)
    (fun {_ _ _ _ i} hT hz hs _ _ _ =>
      ⟨hz.ctxWf₄, .nE hT hz hs (.zeI hz.ctxWf₄), hz, i, hT.substSingle₄ (.zeI hz.ctxWf₄)⟩)
    (fun {Γ T₀ z₀ s₀ t₀ i} hT hz hs ht _ _ _ _ => by
      have hdouble := substTyping₄_ext
        (substTyping₄_single ht.ctxWf₄ (.nWf ht.ctxWf₄) ht) hT (.nE hT hz hs ht)
      have hrhs : Typing₄ Γ (s₀.subst (substDouble t₀ (.elimN T₀ z₀ s₀ t₀)))
          (T₀.subst (substSingle (.su t₀))) := by
        rw [← T₀.subst_recStepMotiveSubst_substDouble t₀ (.elimN T₀ z₀ s₀ t₀)]
        exact hs.subst₄ hdouble
      exact ⟨ht.ctxWf₄, .nE hT hz hs (.suI ht), hrhs, i, hT.substSingle₄ (.suI ht)⟩)
    (fun {Γ S T₀ t₀ i} hS hT ht _ _ _ => by
      have hΓ := hS.ctxWf₄; have hwk := wkTyping₄_shift hΓ hS
      have happ : Typing₄ (S :: Γ) (.app (t₀.wk wkShift) (.var 0)) T₀ := by
        simpa [Exp.wk_wkQ_shift_substSingle_var_zero] using
          Typing₄.lamE (hS.wk₄ hwk) (hT.wk₄ (wkTyping₄_q hwk hS)) (ht.wk₄ hwk)
            (.var (.ext hΓ hS) (.here Γ S))
      exact ⟨hΓ, ht, .lamI hS happ, i, .piWf hS hT⟩)

private theorem Typing₄.pi_inv₄ {Γ S T U} (h : Typing₄ Γ (.pi S T) U) :
    ∃ i, Typing₄ Γ S (.ty i) ∧ Typing₄ (S :: Γ) T (.ty i) := by
  generalize hE : Exp.pi S T = E at h
  induction h using Typing₄.ind_only generalizing S T with
  | piWf hS hT => cases hE; exact ⟨_, hS, hT⟩
  | subsump _ _ _ _ ih => exact ih hE
  | _ => cases hE

private theorem orig_to_judge₄ :
    (∀ {Γ}, CtxWf Γ → CtxWf₄ Γ) ∧ (∀ {Γ t T}, Typing Γ t T → Typing₄ Γ t T) ∧
    (∀ {Γ S T}, Subtyping Γ S T → Subtyping₄ Γ S T) ∧
    (∀ {Γ t t' T}, TermEq Γ t t' T → TermEq₄ Γ t t' T) :=
  judge_mutual_ind
    (fun {Γ} _ => CtxWf₄ Γ) (fun {Γ t T} _ => Typing₄ Γ t T)
    (fun {Γ S T} _ => Subtyping₄ Γ S T) (fun {Γ t t' T} _ => TermEq₄ Γ t t' T) CtxWf₄.emp
    (fun _ _ ihΓ ihS => .ext ihΓ ihS) (fun i _ ihΓ => .uWf i ihΓ) (fun _ ihΓ => .nWf ihΓ)
    (fun _ _ ihS ihT => .piWf ihS ihT) (fun _ hx ihΓ => .var ihΓ hx) (fun _ ihΓ => .zeI ihΓ)
    (fun _ iht => .suI iht) (fun _ _ ihS iht => .lamI ihS iht)
    (fun _ _ _ _ ihS ihT ihr ihs => .lamE ihS ihT ihr ihs)
    (fun _ _ _ _ ihT ihz ihs iht => .nE ihT ihz ihs iht)
    (fun _ _ _ ihT iht ihsub => .subsump ihT iht ihsub)
    (fun _ hij ihΓ => .subUniv ihΓ hij) (fun _ _ ih1 ih2 => .subTrans ih1 ih2)
    (fun _ _ ihT ihEq => .subEq ihT ihEq)
    (fun _ _ _ _ _ _ ihS ihS' ihEqS ihT ihT' ihsubT => .subPi ihS ihS' ihEqS ihT ihT' ihsubT)
    (fun _ ih1 => .tmSym ih1) (fun _ _ ih1 ih2 => .tmTrans ih1 ih2)
    (fun _ _ _ ihT ihEq ihsub => .tmSubsump ihT ihEq ihsub) (fun _ hx ihΓ => .varCong ihΓ hx)
    (fun i _ ihΓ => .uCong i ihΓ) (fun _ ihΓ => .nCong ihΓ) (fun _ _ ihS ihT => .piCong ihS ihT)
    (fun _ ihΓ => .zeCong ihΓ) (fun _ iht => .suCong iht) (fun _ _ ihS iht => .lamCong ihS iht)
    (fun _ _ ihr ihs => by
      rcases (presup₄_mutual.2.2.2 ihr).2.2.2 with ⟨_, hPi₄⟩
      rcases hPi₄.pi_inv₄ with ⟨_, hS₄, hT₄⟩; exact .appCong hS₄ hT₄ ihr ihs)
    (fun _ _ _ _ ihT ihz ihs iht => .recCong ihT ihz ihs iht)
    (fun _ _ _ _ ihS ihT iht ihs => .piBeta ihS ihT iht ihs)
    (fun _ _ _ ihT ihz ihs => .nBetaZe ihT ihz ihs)
    (fun _ _ _ _ ihT ihz ihs iht => .nBetaSu ihT ihz ihs iht)
    (fun _ _ _ ihS ihT iht => .piEta ihS ihT iht)

/-- Enriched mutual induction principle for `(CtxWf, Typing, Subtyping, TermEq)` in which the
application congruence case (`TermEq.appCong`) additionally provides typing derivations and
induction hypotheses `P_ty Γ S (.ty i)` and `P_ty (S :: Γ) T (.ty i)` for the domain and codomain
of `Π(x:S). T`. -/
theorem judge_mutual_ind_with_app_wf
    (P_ctx : Ctx → Prop) (P_ty : Ctx → Exp → Exp → Prop)
    (P_sub : Ctx → Exp → Exp → Prop) (P_eq : Ctx → Exp → Exp → Exp → Prop) (h_emp : P_ctx [])
    (h_ext : ∀ {Γ S i}, CtxWf Γ → Typing Γ S (.ty i) →
      P_ctx Γ → P_ty Γ S (.ty i) → P_ctx (S :: Γ))
    (h_uWf : ∀ {Γ} (i : ℕ), CtxWf Γ → P_ctx Γ → P_ty Γ (.ty i) (.ty (i + 1)))
    (h_nWf : ∀ {Γ}, CtxWf Γ → P_ctx Γ → P_ty Γ .nat (.ty 0))
    (h_piWf : ∀ {Γ S T i}, Typing Γ S (.ty i) → Typing (S :: Γ) T (.ty i) →
      P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) → P_ty Γ (.pi S T) (.ty i))
    (h_var : ∀ {Γ x T}, CtxWf Γ → CtxLookup x T Γ → P_ctx Γ → P_ty Γ (.var x) T)
    (h_zeI : ∀ {Γ}, CtxWf Γ → P_ctx Γ → P_ty Γ .ze .nat)
    (h_suI : ∀ {Γ t}, Typing Γ t .nat → P_ty Γ t .nat → P_ty Γ (.su t) .nat)
    (h_lamI : ∀ {Γ S t T i}, Typing Γ S (.ty i) → Typing (S :: Γ) t T →
      P_ty Γ S (.ty i) → P_ty (S :: Γ) t T → P_ty Γ (.lam t) (.pi S T))
    (h_lamE : ∀ {Γ S T r s i}, Typing Γ S (.ty i) → Typing (S :: Γ) T (.ty i) →
      Typing Γ r (.pi S T) → Typing Γ s S → P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) →
      P_ty Γ r (.pi S T) → P_ty Γ s S → P_ty Γ (.app r s) (T.subst (substSingle s)))
    (h_nE : ∀ {Γ T z s t i}, Typing (.nat :: Γ) T (.ty i) →
      Typing Γ z (T.subst (substSingle .ze)) →
      Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → Typing Γ t .nat →
      P_ty (.nat :: Γ) T (.ty i) → P_ty Γ z (T.subst (substSingle .ze)) →
      P_ty (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → P_ty Γ t .nat →
      P_ty Γ (.elimN T z s t) (T.subst (substSingle t)))
    (h_subsump : ∀ {Γ t S T i}, Typing Γ T (.ty i) → Typing Γ t S → Subtyping Γ S T →
      P_ty Γ T (.ty i) → P_ty Γ t S → P_sub Γ S T → P_ty Γ t T)
    (h_subUniv : ∀ {Γ i j}, CtxWf Γ → i ≤ j → P_ctx Γ → P_sub Γ (.ty i) (.ty j))
    (h_subTrans : ∀ {Γ S T U}, Subtyping Γ S T → Subtyping Γ T U →
      P_sub Γ S T → P_sub Γ T U → P_sub Γ S U)
    (h_subEq : ∀ {Γ S T i}, Typing Γ T (.ty i) → TermEq Γ S T (.ty i) →
      P_ty Γ T (.ty i) → P_eq Γ S T (.ty i) → P_sub Γ S T)
    (h_subPi : ∀ {Γ S S' T T' i}, Typing Γ S (.ty i) → Typing Γ S' (.ty i) →
      TermEq Γ S S' (.ty i) → Typing (S :: Γ) T (.ty i) → Typing (S' :: Γ) T' (.ty i) →
      Subtyping (S :: Γ) T T' → P_ty Γ S (.ty i) → P_ty Γ S' (.ty i) → P_eq Γ S S' (.ty i) →
      P_ty (S :: Γ) T (.ty i) → P_ty (S' :: Γ) T' (.ty i) → P_sub (S :: Γ) T T' →
      P_sub Γ (.pi S T) (.pi S' T'))
    (h_tmSym : ∀ {Γ t t' T}, TermEq Γ t t' T → P_eq Γ t t' T → P_eq Γ t' t T)
    (h_tmTrans : ∀ {Γ t t' t'' T}, TermEq Γ t t' T → TermEq Γ t' t'' T →
      P_eq Γ t t' T → P_eq Γ t' t'' T → P_eq Γ t t'' T)
    (h_tmSubsump : ∀ {Γ t t' S T i}, Typing Γ T (.ty i) → TermEq Γ t t' S → Subtyping Γ S T →
      P_ty Γ T (.ty i) → P_eq Γ t t' S → P_sub Γ S T → P_eq Γ t t' T)
    (h_varCong : ∀ {Γ x T}, CtxWf Γ → CtxLookup x T Γ → P_ctx Γ → P_eq Γ (.var x) (.var x) T)
    (h_uCong : ∀ {Γ} (i : ℕ), CtxWf Γ → P_ctx Γ → P_eq Γ (.ty i) (.ty i) (.ty (i + 1)))
    (h_nCong : ∀ {Γ}, CtxWf Γ → P_ctx Γ → P_eq Γ .nat .nat (.ty 0))
    (h_piCong : ∀ {Γ S S' T T' i}, TermEq Γ S S' (.ty i) → TermEq (S :: Γ) T T' (.ty i) →
      P_eq Γ S S' (.ty i) → P_eq (S :: Γ) T T' (.ty i) → P_eq Γ (.pi S T) (.pi S' T') (.ty i))
    (h_zeCong : ∀ {Γ}, CtxWf Γ → P_ctx Γ → P_eq Γ .ze .ze .nat)
    (h_suCong : ∀ {Γ t t'}, TermEq Γ t t' .nat → P_eq Γ t t' .nat → P_eq Γ (.su t) (.su t') .nat)
    (h_lamCong : ∀ {Γ S t t' T i}, Typing Γ S (.ty i) → TermEq (S :: Γ) t t' T →
      P_ty Γ S (.ty i) → P_eq (S :: Γ) t t' T → P_eq Γ (.lam t) (.lam t') (.pi S T))
    (h_appCong : ∀ {Γ S T r r' s s' i}, Typing Γ S (.ty i) → Typing (S :: Γ) T (.ty i) →
      TermEq Γ r r' (.pi S T) → TermEq Γ s s' S → P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) →
      P_eq Γ r r' (.pi S T) → P_eq Γ s s' S →
      P_eq Γ (.app r s) (.app r' s') (T.subst (substSingle s)))
    (h_recCong : ∀ {Γ T T' z z' s s' t t' i},
      TermEq (.nat :: Γ) T T' (.ty i) → TermEq Γ z z' (T.subst (substSingle .ze)) →
      TermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) → TermEq Γ t t' .nat →
      P_eq (.nat :: Γ) T T' (.ty i) → P_eq Γ z z' (T.subst (substSingle .ze)) →
      P_eq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) → P_eq Γ t t' .nat →
      P_eq Γ (.elimN T z s t) (.elimN T' z' s' t') (T.subst (substSingle t)))
    (h_piBeta : ∀ {Γ S T t s i},
      Typing Γ S (.ty i) → Typing (S :: Γ) T (.ty i) → Typing (S :: Γ) t T → Typing Γ s S →
      P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) → P_ty (S :: Γ) t T → P_ty Γ s S →
      P_eq Γ (.app (.lam t) s) (t.subst (substSingle s)) (T.subst (substSingle s)))
    (h_nBetaZe : ∀ {Γ T z s i},
      Typing (.nat :: Γ) T (.ty i) → Typing Γ z (T.subst (substSingle .ze)) →
      Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → P_ty (.nat :: Γ) T (.ty i) →
      P_ty Γ z (T.subst (substSingle .ze)) → P_ty (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      P_eq Γ (.elimN T z s .ze) z (T.subst (substSingle .ze)))
    (h_nBetaSu : ∀ {Γ T z s t i},
      Typing (.nat :: Γ) T (.ty i) → Typing Γ z (T.subst (substSingle .ze)) →
      Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → Typing Γ t .nat →
      P_ty (.nat :: Γ) T (.ty i) → P_ty Γ z (T.subst (substSingle .ze)) →
      P_ty (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) → P_ty Γ t .nat →
      P_eq Γ (.elimN T z s (.su t))
        (s.subst (substDouble t (.elimN T z s t))) (T.subst (substSingle (.su t))))
    (h_piEta : ∀ {Γ S T t i},
      Typing Γ S (.ty i) → Typing (S :: Γ) T (.ty i) → Typing Γ t (.pi S T) →
      P_ty Γ S (.ty i) → P_ty (S :: Γ) T (.ty i) → P_ty Γ t (.pi S T) →
      P_eq Γ t (.lam (.app (t.wk wkShift) (.var 0))) (.pi S T)) :
    (∀ {Γ}, CtxWf Γ → P_ctx Γ) ∧ (∀ {Γ t T}, Typing Γ t T → P_ty Γ t T) ∧
    (∀ {Γ S T}, Subtyping Γ S T → P_sub Γ S T) ∧
    (∀ {Γ t t' T}, TermEq Γ t t' T → P_eq Γ t t' T) := by
  have o := judge₄_to_orig
  have h₄ := judge₄_mutual_ind P_ctx P_ty P_sub P_eq h_emp
    (fun hΓ hS => h_ext (o.1 hΓ) (o.2.1 hS)) (fun i hΓ => h_uWf i (o.1 hΓ))
    (fun hΓ => h_nWf (o.1 hΓ)) (fun hS hT => h_piWf (o.2.1 hS) (o.2.1 hT))
    (fun hΓ hx => h_var (o.1 hΓ) hx) (fun hΓ => h_zeI (o.1 hΓ)) (fun ht => h_suI (o.2.1 ht))
    (fun hS ht => h_lamI (o.2.1 hS) (o.2.1 ht))
    (fun hS hT hr hs => h_lamE (o.2.1 hS) (o.2.1 hT) (o.2.1 hr) (o.2.1 hs))
    (fun hT hz hs ht => h_nE (o.2.1 hT) (o.2.1 hz) (o.2.1 hs) (o.2.1 ht))
    (fun hT ht hsub => h_subsump (o.2.1 hT) (o.2.1 ht) (o.2.2.1 hsub))
    (fun hΓ hij => h_subUniv (o.1 hΓ) hij) (fun h1 h2 => h_subTrans (o.2.2.1 h1) (o.2.2.1 h2))
    (fun hT hEq => h_subEq (o.2.1 hT) (o.2.2.2 hEq))
    (fun hS hS' hEqS hT hT' hsubT =>
      h_subPi (o.2.1 hS) (o.2.1 hS') (o.2.2.2 hEqS) (o.2.1 hT) (o.2.1 hT') (o.2.2.1 hsubT))
    (fun h1 => h_tmSym (o.2.2.2 h1)) (fun h1 h2 => h_tmTrans (o.2.2.2 h1) (o.2.2.2 h2))
    (fun hT hEq hsub => h_tmSubsump (o.2.1 hT) (o.2.2.2 hEq) (o.2.2.1 hsub))
    (fun hΓ hx => h_varCong (o.1 hΓ) hx) (fun i hΓ => h_uCong i (o.1 hΓ))
    (fun hΓ => h_nCong (o.1 hΓ)) (fun hS hT => h_piCong (o.2.2.2 hS) (o.2.2.2 hT))
    (fun hΓ => h_zeCong (o.1 hΓ)) (fun ht => h_suCong (o.2.2.2 ht))
    (fun hS ht => h_lamCong (o.2.1 hS) (o.2.2.2 ht))
    (fun hS hT hr hs => h_appCong (o.2.1 hS) (o.2.1 hT) (o.2.2.2 hr) (o.2.2.2 hs))
    (fun hT hz hs ht => h_recCong (o.2.2.2 hT) (o.2.2.2 hz) (o.2.2.2 hs) (o.2.2.2 ht))
    (fun hS hT ht hs => h_piBeta (o.2.1 hS) (o.2.1 hT) (o.2.1 ht) (o.2.1 hs))
    (fun hT hz hs => h_nBetaZe (o.2.1 hT) (o.2.1 hz) (o.2.1 hs))
    (fun hT hz hs ht => h_nBetaSu (o.2.1 hT) (o.2.1 hz) (o.2.1 hs) (o.2.1 ht))
    (fun hS hT ht => h_piEta (o.2.1 hS) (o.2.1 hT) (o.2.1 ht))
  have to4 := orig_to_judge₄
  exact ⟨fun h => h₄.1 (to4.1 h), fun h => h₄.2.1 (to4.2.1 h),
    fun h => h₄.2.2.1 (to4.2.2.1 h), fun h => h₄.2.2.2 (to4.2.2.2 h)⟩

end Papers.arxiv_2610_21131
