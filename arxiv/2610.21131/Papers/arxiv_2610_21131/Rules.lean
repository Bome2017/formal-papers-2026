module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SyntaxOps

/-!
# Typing Rules, Equational Theory, and Mutual Induction (`sec_rules.tex`)

This module formalizes Section 3 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms. Weakening typing and weakening preservation reside in `RulesWk.lean`.

## Main declarations

* `CtxLookup`, `ctxLookup_append`: context variable lookup with weakening shifts.
* `CtxWf`, `Typing`, `Subtyping`, `TermEq`: mutual judgment system for MLTT with cumulative
  Russell universes and `Nat`.
* `judge_mutual_ind`, `Typing.ind_only`: mutual and standalone induction principles.
* `Typing.refl`, `Typing.subRefl`, `Typing.ctxWf`, `Subtyping.ctxWf`, `TermEq.ctxWf`,
  `Typing.pi_inv`, `TermEq.recCongSame`: structural properties of the syntactic judgments.

## Source correspondence

* Judgment forms and lookup: `\label{def:judgments}` (`CtxWf`, `Typing`, `Subtyping`, `TermEq`),
  `sec_rules.tex:48` (`ctxLookup_append`), `\label{sec:syn:subtyping}` (`Subtyping`),
  `\label{sec:syn:eq}` (`TermEq`).

## Formalization Notes

* In `arXiv:2610.21131v1` (`sec_rules.tex:322–329`, rule `Rec-Cong`), the displayed rule writes a
  single motive `T` on both sides, whereas `\label{lem:subst-equiv-preserves}`
  (`sec_props.tex:969, 1003`), `\label{lem:sem-rec-subst}` (`sec_comp.tex:4096`), and
  `\label{lem:fund-sound-rec-helper}` (`sec_sound.tex:3717, 3767`) require congruence across
  judgmentally equal motives `T ≈ T' : Ty_i` (`TermEq.recCong`; same-motive specialization
  `TermEq.recCongSame`). A counterexample showing that restricting `Rec-Cong` to identical
  motives refutes `\label{thm:soundness}` is proved in `SameMotiveCounterexample.lean`
  (`sameMotive_soundness_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Context Lookup (`sec_rules.tex:37–51`) -/

/-- Variable lookup `x : T ∈ Γ` in a typing context.
The returned type `T` is weakened to account for all bindings between the variable's
declaration and the head of `Γ`. -/
inductive CtxLookup : ℕ → Exp → Ctx → Prop where
  /-- Rule for index `0`: `x_0 : T[⇑] ∈ (Γ, x_0 : T)`. -/
  | here (Γ : Ctx) (T : Exp) : CtxLookup 0 (T.wk wkShift) (T :: Γ)
  /-- Rule for index `1 + y`: if `y : S ∈ Γ`, then `1 + y : S[⇑] ∈ (Γ, x : T)`. -/
  | there {y : ℕ} {S : Exp} {Γ : Ctx} (T : Exp) :
      CtxLookup y S Γ → CtxLookup (y + 1) (S.wk wkShift) (T :: Γ)

/-- `x_{|Γ|} : T[⇑^{1 + |Γ|}] ∈ Δ, x : T, Γ`. -/
theorem ctxLookup_append (Γ Δ : Ctx) (T : Exp) :
    CtxLookup Γ.length (T.wk (wkShiftN (Γ.length + 1))) (Γ ++ T :: Δ) := by
  induction Γ with
  | nil =>
    simpa [wkShiftN_zero, wkShiftN_succ, Exp.wk_wk] using CtxLookup.here Δ T
  | cons S Γ ih =>
    have hstep := CtxLookup.there S ih
    simpa [List.length_cons, wkShiftN_succ, Exp.wk_wk] using hstep

/-! ## Typing, Subtyping, and Equational Judgments -/

mutual

/-- Context well-formedness judgment `⊢ Γ`. -/
inductive CtxWf : Ctx → Prop where
  /-- Rule `Ctx-Emp`: `⊢ ·`. -/
  | emp : CtxWf []
  /-- Rule `Ctx-Ext`: if `⊢ Γ` and `Γ ⊢ S : Ty_i`, then `⊢ Γ, x_0 : S`. -/
  | ext {Γ : Ctx} {S : Exp} {i : ℕ} :
      CtxWf Γ → Typing Γ S (.ty i) → CtxWf (S :: Γ)

/-- Term typing judgment `Γ ⊢ t : T`. -/
inductive Typing : Ctx → Exp → Exp → Prop where
  /-- Rule `U-Wf`: `⊢ Γ ⟹ Γ ⊢ Ty_i : Ty_{1+i}`. -/
  | uWf {Γ : Ctx} (i : ℕ) :
      CtxWf Γ → Typing Γ (.ty i) (.ty (i + 1))
  /-- Rule `N-Wf`: `⊢ Γ ⟹ Γ ⊢ Nat : Ty_0`. -/
  | nWf {Γ : Ctx} :
      CtxWf Γ → Typing Γ .nat (.ty 0)
  /-- Rule `Π-Wf`: `Γ ⊢ S : Ty_i` and `Γ, x : S ⊢ T : Ty_i ⟹ Γ ⊢ Π(x:S). T : Ty_i`. -/
  | piWf {Γ : Ctx} {S T : Exp} {i : ℕ} :
      Typing Γ S (.ty i) → Typing (S :: Γ) T (.ty i) → Typing Γ (.pi S T) (.ty i)
  /-- Rule `Var`: `⊢ Γ` and `x : T ∈ Γ ⟹ Γ ⊢ x : T`. -/
  | var {Γ : Ctx} {x : ℕ} {T : Exp} :
      CtxWf Γ → CtxLookup x T Γ → Typing Γ (.var x) T
  /-- Rule `Ze-I`: `⊢ Γ ⟹ Γ ⊢ ze : Nat`. -/
  | zeI {Γ : Ctx} :
      CtxWf Γ → Typing Γ .ze .nat
  /-- Rule `Su-I`: `Γ ⊢ t : Nat ⟹ Γ ⊢ su(t) : Nat`. -/
  | suI {Γ : Ctx} {t : Exp} :
      Typing Γ t .nat → Typing Γ (.su t) .nat
  /-- Rule `λ-I`: `Γ ⊢ S : Ty_i` and `Γ, x : S ⊢ t : T ⟹ Γ ⊢ λ x. t : Π(x:S). T`. -/
  | lamI {Γ : Ctx} {S t T : Exp} {i : ℕ} :
      Typing Γ S (.ty i) → Typing (S :: Γ) t T → Typing Γ (.lam t) (.pi S T)
  /-- Rule `λ-E`: `Γ ⊢ S : Ty_i`, `Γ, x : S ⊢ T : Ty_i`, `Γ ⊢ r : Π(x:S). T`,
  `Γ ⊢ s : S ⟹ Γ ⊢ r s : T[s/x]`. -/
  | lamE {Γ : Ctx} {S T r s : Exp} {i : ℕ} :
      Typing Γ S (.ty i) →
      Typing (S :: Γ) T (.ty i) →
      Typing Γ r (.pi S T) →
      Typing Γ s S →
      Typing Γ (.app r s) (T.subst (substSingle s))
  /-- Rule `N-E`: dependent eliminator for `Nat`. -/
  | nE {Γ : Ctx} {T z s t : Exp} {i : ℕ} :
      Typing (.nat :: Γ) T (.ty i) →
      Typing Γ z (T.subst (substSingle .ze)) →
      Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      Typing Γ t .nat →
      Typing Γ (.elimN T z s t) (T.subst (substSingle t))
  /-- Rule `Subsump`: `Γ ⊢ T : Ty_i`, `Γ ⊢ t : S`, `Γ ⊢ S ≲ T ⟹ Γ ⊢ t : T`. -/
  | subsump {Γ : Ctx} {t S T : Exp} {i : ℕ} :
      Typing Γ T (.ty i) → Typing Γ t S → Subtyping Γ S T → Typing Γ t T

/-- Subtyping judgment `Γ ⊢ S ≲ T`. -/
inductive Subtyping : Ctx → Exp → Exp → Prop where
  /-- Rule `Sub-Univ`: `⊢ Γ` and `i ≤ j ⟹ Γ ⊢ Ty_i ≲ Ty_j`. -/
  | subUniv {Γ : Ctx} {i j : ℕ} :
      CtxWf Γ → i ≤ j → Subtyping Γ (.ty i) (.ty j)
  /-- Rule `Sub-Trans`: `Γ ⊢ S ≲ T` and `Γ ⊢ T ≲ U ⟹ Γ ⊢ S ≲ U`. -/
  | subTrans {Γ : Ctx} {S T U : Exp} :
      Subtyping Γ S T → Subtyping Γ T U → Subtyping Γ S U
  /-- Rule `Sub-Eq`: `Γ ⊢ T : Ty_i` and `Γ ⊢ S ≈ T : Ty_i ⟹ Γ ⊢ S ≲ T`. -/
  | subEq {Γ : Ctx} {S T : Exp} {i : ℕ} :
      Typing Γ T (.ty i) → TermEq Γ S T (.ty i) → Subtyping Γ S T
  /-- Rule `Sub-Pi`: covariant subtyping on `Π`-types with equal domains. -/
  | subPi {Γ : Ctx} {S S' T T' : Exp} {i : ℕ} :
      Typing Γ S (.ty i) →
      Typing Γ S' (.ty i) →
      TermEq Γ S S' (.ty i) →
      Typing (S :: Γ) T (.ty i) →
      Typing (S' :: Γ) T' (.ty i) →
      Subtyping (S :: Γ) T T' →
      Subtyping Γ (.pi S T) (.pi S' T')

/-- Judgmental term equality `Γ ⊢ t ≈ t' : T`. -/
inductive TermEq : Ctx → Exp → Exp → Exp → Prop where
  /-- Rule `Tm-Sym`: `Γ ⊢ t ≈ t' : T ⟹ Γ ⊢ t' ≈ t : T`. -/
  | tmSym {Γ : Ctx} {t t' T : Exp} :
      TermEq Γ t t' T → TermEq Γ t' t T
  /-- Rule `Tm-Trans`: `Γ ⊢ t ≈ t' : T` and `Γ ⊢ t' ≈ t'' : T ⟹ Γ ⊢ t ≈ t'' : T`. -/
  | tmTrans {Γ : Ctx} {t t' t'' T : Exp} :
      TermEq Γ t t' T → TermEq Γ t' t'' T → TermEq Γ t t'' T
  /-- Rule `Tm-Subsump`: `Γ ⊢ T : Ty_i`, `Γ ⊢ t ≈ t' : S`, `Γ ⊢ S ≲ T ⟹ Γ ⊢ t ≈ t' : T`. -/
  | tmSubsump {Γ : Ctx} {t t' S T : Exp} {i : ℕ} :
      Typing Γ T (.ty i) → TermEq Γ t t' S → Subtyping Γ S T → TermEq Γ t t' T
  /-- Rule `Var-Cong`: `⊢ Γ` and `x : T ∈ Γ ⟹ Γ ⊢ x ≈ x : T`. -/
  | varCong {Γ : Ctx} {x : ℕ} {T : Exp} :
      CtxWf Γ → CtxLookup x T Γ → TermEq Γ (.var x) (.var x) T
  /-- Rule `U-Cong`: `⊢ Γ ⟹ Γ ⊢ Ty_i ≈ Ty_i : Ty_{1+i}`. -/
  | uCong {Γ : Ctx} (i : ℕ) :
      CtxWf Γ → TermEq Γ (.ty i) (.ty i) (.ty (i + 1))
  /-- Rule `N-Cong`: `⊢ Γ ⟹ Γ ⊢ Nat ≈ Nat : Ty_0`. -/
  | nCong {Γ : Ctx} :
      CtxWf Γ → TermEq Γ .nat .nat (.ty 0)
  /-- Rule `Π-Cong`: `Γ ⊢ S ≈ S' : Ty_i` and `Γ, x : S ⊢ T ≈ T' : Ty_i ⟹
  Γ ⊢ Π(x:S). T ≈ Π(x:S'). T' : Ty_i`. -/
  | piCong {Γ : Ctx} {S S' T T' : Exp} {i : ℕ} :
      TermEq Γ S S' (.ty i) →
      TermEq (S :: Γ) T T' (.ty i) →
      TermEq Γ (.pi S T) (.pi S' T') (.ty i)
  /-- Rule `Ze-Cong`: `⊢ Γ ⟹ Γ ⊢ ze ≈ ze : Nat`. -/
  | zeCong {Γ : Ctx} :
      CtxWf Γ → TermEq Γ .ze .ze .nat
  /-- Rule `Su-Cong`: `Γ ⊢ t ≈ t' : Nat ⟹ Γ ⊢ su(t) ≈ su(t') : Nat`. -/
  | suCong {Γ : Ctx} {t t' : Exp} :
      TermEq Γ t t' .nat → TermEq Γ (.su t) (.su t') .nat
  /-- Rule `λ-Cong`: `Γ ⊢ S : Ty_i` and `Γ, x : S ⊢ t ≈ t' : T ⟹
  Γ ⊢ λ x. t ≈ λ x. t' : Π(x:S). T`. -/
  | lamCong {Γ : Ctx} {S t t' T : Exp} {i : ℕ} :
      Typing Γ S (.ty i) →
      TermEq (S :: Γ) t t' T →
      TermEq Γ (.lam t) (.lam t') (.pi S T)
  /-- Rule `App-Cong`: `Γ ⊢ r ≈ r' : Π(x:S). T` and `Γ ⊢ s ≈ s' : S ⟹
  Γ ⊢ r s ≈ r' s' : T[s/x]`. -/
  | appCong {Γ : Ctx} {S T r r' s s' : Exp} :
      TermEq Γ r r' (.pi S T) →
      TermEq Γ s s' S →
      TermEq Γ (.app r s) (.app r' s') (T.subst (substSingle s))
  /-- Rule `Rec-Cong`. -/
  | recCong {Γ : Ctx} {T T' z z' s s' t t' : Exp} {i : ℕ} :
      TermEq (.nat :: Γ) T T' (.ty i) →
      TermEq Γ z z' (T.subst (substSingle .ze)) →
      TermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) →
      TermEq Γ t t' .nat →
      TermEq Γ (.elimN T z s t) (.elimN T' z' s' t') (T.subst (substSingle t))
  /-- Rule `Π-β`: `(λ x. t) s ≈ t[s/x] : T[s/x]`. -/
  | piBeta {Γ : Ctx} {S T t s : Exp} {i : ℕ} :
      Typing Γ S (.ty i) →
      Typing (S :: Γ) T (.ty i) →
      Typing (S :: Γ) t T →
      Typing Γ s S →
      TermEq Γ (.app (.lam t) s) (t.subst (substSingle s)) (T.subst (substSingle s))
  /-- Rule `N-β-Ze`: `elim_N(x.T, z, x y.s, ze) ≈ z : T[ze/x]`. -/
  | nBetaZe {Γ : Ctx} {T z s : Exp} {i : ℕ} :
      Typing (.nat :: Γ) T (.ty i) →
      Typing Γ z (T.subst (substSingle .ze)) →
      Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      TermEq Γ (.elimN T z s .ze) z (T.subst (substSingle .ze))
  /-- Rule `N-β-Su`:
  `elim_N(x.T, z, x y.s, su(t)) ≈ s[t/x, elim_N(x.T, z, x y.s, t)/y] : T[su(t)/x]`. -/
  | nBetaSu {Γ : Ctx} {T z s t : Exp} {i : ℕ} :
      Typing (.nat :: Γ) T (.ty i) →
      Typing Γ z (T.subst (substSingle .ze)) →
      Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      Typing Γ t .nat →
      TermEq Γ (.elimN T z s (.su t))
        (s.subst (substDouble t (.elimN T z s t)))
        (T.subst (substSingle (.su t)))
  /-- Rule `Π-η`: `t ≈ λ x. (t[⇑] x) : Π(x:S). T`. -/
  | piEta {Γ : Ctx} {S T t : Exp} {i : ℕ} :
      Typing Γ S (.ty i) →
      Typing (S :: Γ) T (.ty i) →
      Typing Γ t (.pi S T) →
      TermEq Γ t (.lam (.app (t.wk wkShift) (.var 0))) (.pi S T)

end

/-! ## Mutual and Single-Judgment Induction Principles -/

/-- Combined mutual induction principle for `(CtxWf, Typing, Subtyping, TermEq)`. -/
theorem judge_mutual_ind
    (P_ctx : ∀ {Γ : Ctx}, CtxWf Γ → Prop)
    (P_ty : ∀ {Γ : Ctx} {t T : Exp}, Typing Γ t T → Prop)
    (P_sub : ∀ {Γ : Ctx} {S T : Exp}, Subtyping Γ S T → Prop)
    (P_eq : ∀ {Γ : Ctx} {t t' T : Exp}, TermEq Γ t t' T → Prop)
    (h_emp : P_ctx CtxWf.emp)
    (h_ext : ∀ {Γ S i} (hΓ : CtxWf Γ) (hS : Typing Γ S (.ty i)),
      P_ctx hΓ → P_ty hS → P_ctx (CtxWf.ext hΓ hS))
    (h_uWf : ∀ {Γ} (i : ℕ) (hΓ : CtxWf Γ), P_ctx hΓ → P_ty (Typing.uWf i hΓ))
    (h_nWf : ∀ {Γ} (hΓ : CtxWf Γ), P_ctx hΓ → P_ty (Typing.nWf hΓ))
    (h_piWf : ∀ {Γ S T i} (hS : Typing Γ S (.ty i)) (hT : Typing (S :: Γ) T (.ty i)),
      P_ty hS → P_ty hT → P_ty (Typing.piWf hS hT))
    (h_var : ∀ {Γ x T} (hΓ : CtxWf Γ) (hx : CtxLookup x T Γ),
      P_ctx hΓ → P_ty (Typing.var hΓ hx))
    (h_zeI : ∀ {Γ} (hΓ : CtxWf Γ), P_ctx hΓ → P_ty (Typing.zeI hΓ))
    (h_suI : ∀ {Γ t} (ht : Typing Γ t .nat), P_ty ht → P_ty (Typing.suI ht))
    (h_lamI : ∀ {Γ S t T i} (hS : Typing Γ S (.ty i)) (ht : Typing (S :: Γ) t T),
      P_ty hS → P_ty ht → P_ty (Typing.lamI hS ht))
    (h_lamE : ∀ {Γ S T r s i} (hS : Typing Γ S (.ty i)) (hT : Typing (S :: Γ) T (.ty i))
      (hr : Typing Γ r (.pi S T)) (hs : Typing Γ s S),
      P_ty hS → P_ty hT → P_ty hr → P_ty hs → P_ty (Typing.lamE hS hT hr hs))
    (h_nE : ∀ {Γ T z s t i} (hT : Typing (.nat :: Γ) T (.ty i))
      (hz : Typing Γ z (T.subst (substSingle .ze)))
      (hs : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst)) (ht : Typing Γ t .nat),
      P_ty hT → P_ty hz → P_ty hs → P_ty ht → P_ty (Typing.nE hT hz hs ht))
    (h_subsump : ∀ {Γ t S T i} (hT : Typing Γ T (.ty i)) (ht : Typing Γ t S)
      (hsub : Subtyping Γ S T),
      P_ty hT → P_ty ht → P_sub hsub → P_ty (Typing.subsump hT ht hsub))
    (h_subUniv : ∀ {Γ i j} (hΓ : CtxWf Γ) (hij : i ≤ j),
      P_ctx hΓ → P_sub (Subtyping.subUniv hΓ hij))
    (h_subTrans : ∀ {Γ S T U} (h1 : Subtyping Γ S T) (h2 : Subtyping Γ T U),
      P_sub h1 → P_sub h2 → P_sub (Subtyping.subTrans h1 h2))
    (h_subEq : ∀ {Γ S T i} (hT : Typing Γ T (.ty i)) (hEq : TermEq Γ S T (.ty i)),
      P_ty hT → P_eq hEq → P_sub (Subtyping.subEq hT hEq))
    (h_subPi : ∀ {Γ S S' T T' i} (hS : Typing Γ S (.ty i)) (hS' : Typing Γ S' (.ty i))
      (hEqS : TermEq Γ S S' (.ty i)) (hT : Typing (S :: Γ) T (.ty i))
      (hT' : Typing (S' :: Γ) T' (.ty i)) (hsubT : Subtyping (S :: Γ) T T'),
      P_ty hS → P_ty hS' → P_eq hEqS → P_ty hT → P_ty hT' → P_sub hsubT →
      P_sub (Subtyping.subPi hS hS' hEqS hT hT' hsubT))
    (h_tmSym : ∀ {Γ t t' T} (h1 : TermEq Γ t t' T), P_eq h1 → P_eq (TermEq.tmSym h1))
    (h_tmTrans : ∀ {Γ t t' t'' T} (h1 : TermEq Γ t t' T) (h2 : TermEq Γ t' t'' T),
      P_eq h1 → P_eq h2 → P_eq (TermEq.tmTrans h1 h2))
    (h_tmSubsump : ∀ {Γ t t' S T i} (hT : Typing Γ T (.ty i)) (hEq : TermEq Γ t t' S)
      (hsub : Subtyping Γ S T),
      P_ty hT → P_eq hEq → P_sub hsub → P_eq (TermEq.tmSubsump hT hEq hsub))
    (h_varCong : ∀ {Γ x T} (hΓ : CtxWf Γ) (hx : CtxLookup x T Γ),
      P_ctx hΓ → P_eq (TermEq.varCong hΓ hx))
    (h_uCong : ∀ {Γ} (i : ℕ) (hΓ : CtxWf Γ), P_ctx hΓ → P_eq (TermEq.uCong i hΓ))
    (h_nCong : ∀ {Γ} (hΓ : CtxWf Γ), P_ctx hΓ → P_eq (TermEq.nCong hΓ))
    (h_piCong : ∀ {Γ S S' T T' i} (hS : TermEq Γ S S' (.ty i))
      (hT : TermEq (S :: Γ) T T' (.ty i)),
      P_eq hS → P_eq hT → P_eq (TermEq.piCong hS hT))
    (h_zeCong : ∀ {Γ} (hΓ : CtxWf Γ), P_ctx hΓ → P_eq (TermEq.zeCong hΓ))
    (h_suCong : ∀ {Γ t t'} (ht : TermEq Γ t t' .nat), P_eq ht → P_eq (TermEq.suCong ht))
    (h_lamCong : ∀ {Γ S t t' T i} (hS : Typing Γ S (.ty i)) (ht : TermEq (S :: Γ) t t' T),
      P_ty hS → P_eq ht → P_eq (TermEq.lamCong hS ht))
    (h_appCong : ∀ {Γ S T r r' s s'} (hr : TermEq Γ r r' (.pi S T)) (hs : TermEq Γ s s' S),
      P_eq hr → P_eq hs → P_eq (TermEq.appCong hr hs))
    (h_recCong : ∀ {Γ T T' z z' s s' t t' i} (hT : TermEq (.nat :: Γ) T T' (.ty i))
      (hz : TermEq Γ z z' (T.subst (substSingle .ze)))
      (hs : TermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
      (ht : TermEq Γ t t' .nat),
      P_eq hT → P_eq hz → P_eq hs → P_eq ht → P_eq (TermEq.recCong hT hz hs ht))
    (h_piBeta : ∀ {Γ S T t s i} (hS : Typing Γ S (.ty i)) (hT : Typing (S :: Γ) T (.ty i))
      (ht : Typing (S :: Γ) t T) (hs : Typing Γ s S),
      P_ty hS → P_ty hT → P_ty ht → P_ty hs → P_eq (TermEq.piBeta hS hT ht hs))
    (h_nBetaZe : ∀ {Γ T z s i} (hT : Typing (.nat :: Γ) T (.ty i))
      (hz : Typing Γ z (T.subst (substSingle .ze)))
      (hs : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst)),
      P_ty hT → P_ty hz → P_ty hs → P_eq (TermEq.nBetaZe hT hz hs))
    (h_nBetaSu : ∀ {Γ T z s t i} (hT : Typing (.nat :: Γ) T (.ty i))
      (hz : Typing Γ z (T.subst (substSingle .ze)))
      (hs : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst)) (ht : Typing Γ t .nat),
      P_ty hT → P_ty hz → P_ty hs → P_ty ht → P_eq (TermEq.nBetaSu hT hz hs ht))
    (h_piEta : ∀ {Γ S T t i} (hS : Typing Γ S (.ty i)) (hT : Typing (S :: Γ) T (.ty i))
      (ht : Typing Γ t (.pi S T)),
      P_ty hS → P_ty hT → P_ty ht → P_eq (TermEq.piEta hS hT ht)) :
    (∀ {Γ : Ctx} (h : CtxWf Γ), P_ctx h) ∧
    (∀ {Γ : Ctx} {t T : Exp} (h : Typing Γ t T), P_ty h) ∧
    (∀ {Γ : Ctx} {S T : Exp} (h : Subtyping Γ S T), P_sub h) ∧
    (∀ {Γ : Ctx} {t t' T : Exp} (h : TermEq Γ t t' T), P_eq h) :=
  ⟨fun h => @CtxWf.rec (@P_ctx) (@P_ty) (@P_sub) (@P_eq)
      h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI h_lamE h_nE h_subsump
      h_subUniv h_subTrans h_subEq h_subPi
      h_tmSym h_tmTrans h_tmSubsump h_varCong h_uCong h_nCong h_piCong h_zeCong h_suCong
      h_lamCong h_appCong h_recCong h_piBeta h_nBetaZe h_nBetaSu h_piEta _ h,
   fun h => @Typing.rec (@P_ctx) (@P_ty) (@P_sub) (@P_eq)
      h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI h_lamE h_nE h_subsump
      h_subUniv h_subTrans h_subEq h_subPi
      h_tmSym h_tmTrans h_tmSubsump h_varCong h_uCong h_nCong h_piCong h_zeCong h_suCong
      h_lamCong h_appCong h_recCong h_piBeta h_nBetaZe h_nBetaSu h_piEta _ _ _ h,
   fun h => @Subtyping.rec (@P_ctx) (@P_ty) (@P_sub) (@P_eq)
      h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI h_lamE h_nE h_subsump
      h_subUniv h_subTrans h_subEq h_subPi
      h_tmSym h_tmTrans h_tmSubsump h_varCong h_uCong h_nCong h_piCong h_zeCong h_suCong
      h_lamCong h_appCong h_recCong h_piBeta h_nBetaZe h_nBetaSu h_piEta _ _ _ h,
   fun h => @TermEq.rec (@P_ctx) (@P_ty) (@P_sub) (@P_eq)
      h_emp h_ext h_uWf h_nWf h_piWf h_var h_zeI h_suI h_lamI h_lamE h_nE h_subsump
      h_subUniv h_subTrans h_subEq h_subPi
      h_tmSym h_tmTrans h_tmSubsump h_varCong h_uCong h_nCong h_piCong h_zeCong h_suCong
      h_lamCong h_appCong h_recCong h_piBeta h_nBetaZe h_nBetaSu h_piEta _ _ _ _ h⟩

/-- Standalone induction principle on `Typing` derivations. -/
theorem Typing.ind_only
    {motive : ∀ (Γ : Ctx) (t T : Exp), Typing Γ t T → Prop}
    (uWf : ∀ {Γ : Ctx} (i : ℕ) (hΓ : CtxWf Γ), motive Γ (.ty i) (.ty (i + 1)) (Typing.uWf i hΓ))
    (nWf : ∀ {Γ : Ctx} (hΓ : CtxWf Γ), motive Γ .nat (.ty 0) (Typing.nWf hΓ))
    (piWf : ∀ {Γ S T i} (hS : Typing Γ S (.ty i)) (hT : Typing (S :: Γ) T (.ty i)),
      motive Γ S (.ty i) hS → motive (S :: Γ) T (.ty i) hT →
      motive Γ (.pi S T) (.ty i) (Typing.piWf hS hT))
    (var : ∀ {Γ x T} (hΓ : CtxWf Γ) (hx : CtxLookup x T Γ),
      motive Γ (.var x) T (Typing.var hΓ hx))
    (zeI : ∀ {Γ} (hΓ : CtxWf Γ), motive Γ .ze .nat (Typing.zeI hΓ))
    (suI : ∀ {Γ t} (ht : Typing Γ t .nat),
      motive Γ t .nat ht → motive Γ (.su t) .nat (Typing.suI ht))
    (lamI : ∀ {Γ S t T i} (hS : Typing Γ S (.ty i)) (ht : Typing (S :: Γ) t T),
      motive Γ S (.ty i) hS → motive (S :: Γ) t T ht →
      motive Γ (.lam t) (.pi S T) (Typing.lamI hS ht))
    (lamE : ∀ {Γ S T r s i} (hS : Typing Γ S (.ty i)) (hT : Typing (S :: Γ) T (.ty i))
      (hr : Typing Γ r (.pi S T)) (hs : Typing Γ s S),
      motive Γ S (.ty i) hS → motive (S :: Γ) T (.ty i) hT →
      motive Γ r (.pi S T) hr → motive Γ s S hs →
      motive Γ (.app r s) (T.subst (substSingle s)) (Typing.lamE hS hT hr hs))
    (nE : ∀ {Γ T z s t i} (hT : Typing (.nat :: Γ) T (.ty i))
      (hz : Typing Γ z (T.subst (substSingle .ze)))
      (hs : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst)) (ht : Typing Γ t .nat),
      motive (.nat :: Γ) T (.ty i) hT → motive Γ z (T.subst (substSingle .ze)) hz →
      motive (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) hs → motive Γ t .nat ht →
      motive Γ (.elimN T z s t) (T.subst (substSingle t)) (Typing.nE hT hz hs ht))
    (subsump : ∀ {Γ t S T i} (hT : Typing Γ T (.ty i)) (ht : Typing Γ t S)
      (hsub : Subtyping Γ S T),
      motive Γ T (.ty i) hT → motive Γ t S ht →
      motive Γ t T (Typing.subsump hT ht hsub))
    {Γ : Ctx} {t T : Exp} (h : Typing Γ t T) : motive Γ t T h :=
  (judge_mutual_ind (fun _ => True) (fun {Γ t T} h => motive Γ t T h)
    (fun _ => True) (fun _ => True)
    trivial (fun _ _ _ _ => trivial)
    (fun i hΓ _ => uWf i hΓ) (fun hΓ _ => nWf hΓ)
    (fun hS hT ihS ihT => piWf hS hT ihS ihT) (fun hΓ hx _ => var hΓ hx)
    (fun hΓ _ => zeI hΓ) (fun ht iht => suI ht iht)
    (fun hS ht ihS iht => lamI hS ht ihS iht)
    (fun hS hT hr hs ihS ihT ihr ihs => lamE hS hT hr hs ihS ihT ihr ihs)
    (fun hT hz hs ht ihT ihz ihs iht => nE hT hz hs ht ihT ihz ihs iht)
    (fun hT ht hsub ihT iht _ => subsump hT ht hsub ihT iht)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)).2.1 h

/-- Reflexivity of judgmental equality on well-typed terms:
`Γ ⊢ t : T ⟹ Γ ⊢ t ≈ t : T`. -/
theorem Typing.refl {Γ : Ctx} {t T : Exp} (h : Typing Γ t T) : TermEq Γ t t T := by
  induction h using Typing.ind_only with
  | uWf i hΓ => exact TermEq.uCong i hΓ
  | nWf hΓ => exact TermEq.nCong hΓ
  | piWf _ _ ihS ihT => exact TermEq.piCong ihS ihT
  | var hΓ hx => exact TermEq.varCong hΓ hx
  | zeI hΓ => exact TermEq.zeCong hΓ
  | suI _ iht => exact TermEq.suCong iht
  | lamI hS _ _ iht => exact TermEq.lamCong hS iht
  | lamE _ _ _ _ _ _ ihr ihs => exact TermEq.appCong ihr ihs
  | nE _ _ _ _ ihT ihz ihs iht => exact TermEq.recCong ihT ihz ihs iht
  | subsump hT _ hsub _ iht => exact TermEq.tmSubsump hT iht hsub

/-- Same-motive specialization of `Rec-Cong`. -/
theorem TermEq.recCongSame {Γ : Ctx} {T z z' s s' t t' : Exp} {i : ℕ}
    (hT : Typing (.nat :: Γ) T (.ty i))
    (hz : TermEq Γ z z' (T.subst (substSingle .ze)))
    (hs : TermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
    (ht : TermEq Γ t t' .nat) :
    TermEq Γ (.elimN T z s t) (.elimN T z' s' t') (T.subst (substSingle t)) :=
  TermEq.recCong hT.refl hz hs ht

/-- Reflexivity of subtyping on well-formed types: `Γ ⊢ T : Ty_i ⟹ Γ ⊢ T ≲ T`. -/
theorem Typing.subRefl {Γ : Ctx} {T : Exp} {i : ℕ} (hT : Typing Γ T (.ty i)) :
    Subtyping Γ T T :=
  Subtyping.subEq hT hT.refl

/-! ## Extracting Context Well-Formedness from Any Judgment -/

/-- Mutual proof that every judgment in `Γ` entails `⊢ Γ`. -/
theorem judge_ctxWf_mutual :
    (∀ {Γ : Ctx} (_ : CtxWf Γ), CtxWf Γ) ∧
    (∀ {Γ : Ctx} {t T : Exp} (_ : Typing Γ t T), CtxWf Γ) ∧
    (∀ {Γ : Ctx} {S T : Exp} (_ : Subtyping Γ S T), CtxWf Γ) ∧
    (∀ {Γ : Ctx} {t t' T : Exp} (_ : TermEq Γ t t' T), CtxWf Γ) :=
  judge_mutual_ind
    (fun {Γ} _ => CtxWf Γ) (fun {Γ _ _} _ => CtxWf Γ)
    (fun {Γ _ _} _ => CtxWf Γ) (fun {Γ _ _ _} _ => CtxWf Γ)
    CtxWf.emp (fun hΓ hS _ _ => CtxWf.ext hΓ hS)
    (fun _ hΓ _ => hΓ) (fun hΓ _ => hΓ) (fun _ _ ihS _ => ihS) (fun hΓ _ _ => hΓ)
    (fun hΓ _ => hΓ) (fun _ iht => iht) (fun _ _ ihS _ => ihS) (fun _ _ _ _ ihS _ _ _ => ihS)
    (fun _ _ _ _ _ _ _ iht => iht) (fun _ _ _ ihT _ _ => ihT)
    (fun hΓ _ _ => hΓ) (fun _ _ ih1 _ => ih1) (fun _ _ ihT _ => ihT)
    (fun _ _ _ _ _ _ ihS _ _ _ _ _ => ihS)
    (fun _ ih1 => ih1) (fun _ _ ih1 _ => ih1) (fun _ _ _ ihT _ _ => ihT)
    (fun hΓ _ _ => hΓ) (fun _ hΓ _ => hΓ) (fun hΓ _ => hΓ) (fun _ _ ihS _ => ihS)
    (fun hΓ _ => hΓ) (fun _ iht => iht) (fun _ _ ihS _ => ihS) (fun _ _ ihr _ => ihr)
    (fun _ _ _ _ _ _ _ iht => iht) (fun _ _ _ _ ihS _ _ _ => ihS) (fun _ _ _ _ ihz _ => ihz)
    (fun _ _ _ _ _ _ _ iht => iht) (fun _ _ _ ihS _ _ => ihS)

/-- Every derivable typing judgment `Γ ⊢ t : T` implies `⊢ Γ`. -/
theorem Typing.ctxWf {Γ : Ctx} {t T : Exp} (h : Typing Γ t T) : CtxWf Γ :=
  judge_ctxWf_mutual.2.1 h

/-- Every derivable subtyping judgment `Γ ⊢ S ≲ T` implies `⊢ Γ`. -/
theorem Subtyping.ctxWf {Γ : Ctx} {S T : Exp} (h : Subtyping Γ S T) : CtxWf Γ :=
  judge_ctxWf_mutual.2.2.1 h

/-- Every derivable term-equality judgment `Γ ⊢ t ≈ t' : T` implies `⊢ Γ`. -/
theorem TermEq.ctxWf {Γ : Ctx} {t t' T : Exp} (h : TermEq Γ t t' T) : CtxWf Γ :=
  judge_ctxWf_mutual.2.2.2 h

/-- Inversion of `Π`-type formation: if `Γ ⊢ Π(x:S). T : U`, then there exists a universe
level `i` such that `Γ ⊢ S : Ty_i` and `Γ, x : S ⊢ T : Ty_i`. -/
theorem Typing.pi_inv {Γ : Ctx} {S T U : Exp} (h : Typing Γ (.pi S T) U) :
    ∃ i, Typing Γ S (.ty i) ∧ Typing (S :: Γ) T (.ty i) := by
  generalize hE : Exp.pi S T = E at h
  induction h using Typing.ind_only generalizing S T with
  | uWf => cases hE
  | nWf => cases hE
  | piWf hS hT =>
    cases hE
    exact ⟨_, hS, hT⟩
  | var => cases hE
  | zeI => cases hE
  | suI => cases hE
  | lamI => cases hE
  | lamE => cases hE
  | nE => cases hE
  | subsump _ _ _ _ ih => exact ih hE

end Papers.arxiv_2610_21131
