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

public import Papers.arxiv_2603_04014.Typing

/-!
# Impredicative Data Types, Connectives, and Encodings in $\lambda P2$

This module formalizes the impredicative logical connectives, Church and relativized inductive
data-type encodings, Leibniz equality, and second-order existential types in $\lambda P2$ under
standard Lean axioms, following Sections 1 and 2.1 of Herman Geuvers, *Non-Derivability Results in
Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2`.

## Main declarations

* `LambdaP2.arr`, `LambdaP2.idTerm`, `LambdaP2.topType`, `LambdaP2.topIntro`,
  `LambdaP2.prodType`, `LambdaP2.prodPair`, `LambdaP2.prodFst`, `LambdaP2.prodSnd`,
  `LambdaP2.andType`, `LambdaP2.orType`, `LambdaP2.orInl`, `LambdaP2.orInr`, `LambdaP2.orElim`:
  non-dependent arrows, unit, products, conjunctions, and disjunctions.
* `LambdaP2.natType`, `LambdaP2.zeroTerm`, `LambdaP2.succTerm`, `LambdaP2.indNatFor`,
  `LambdaP2.indNatType`: Church numerals and the induction formula (Example 2.3(1)).
* `LambdaP2.boolType`, `LambdaP2.trueTerm`, `LambdaP2.falseTerm`, `LambdaP2.negTerm`,
  `LambdaP2.indBoolType`: Church booleans, negation, and boolean induction (Example 2.3(2)).
* `LambdaP2.leibnizEq`, `LambdaP2.leibnizRefl`, `LambdaP2.leibnizSymm`, `LambdaP2.leibnizTrans`,
  `LambdaP2.leibnizCongr`: Leibniz equality and its equivalence/congruence API (Example 2.3(3)).
* `LambdaP2.indPred`, `LambdaP2.depExistsType`, `LambdaP2.relNatType`, `LambdaP2.qZeroTerm`,
  `LambdaP2.qSuccTerm`, `LambdaP2.relZeroTerm`, `LambdaP2.relSuccTerm`: Section 1 relativized
  inductive numerals.
* `LambdaP2.existsType`, `LambdaP2.packTerm`, `LambdaP2.recExistsTerm`: second-order existential
  types and their $\beta$-computation rule (Example 2.4).

## Source correspondence

- `arXiv:2603.04014` (v1), Section 1 (`SBpaper.tex`, lines 382–404):
  `LambdaP2.indPred`, `LambdaP2.depExistsType`, `LambdaP2.relNatType`, `LambdaP2.relZeroTerm`,
  `LambdaP2.relSuccTerm`.
- `arXiv:2603.04014` (v1), Section 2.1, Example 2.3 (`SBpaper.tex`, lines 681–716):
  `LambdaP2.natType`, `LambdaP2.indNatType`, `LambdaP2.boolType`, `LambdaP2.indBoolType`,
  `LambdaP2.leibnizEq`.
- `arXiv:2603.04014` (v1), Section 2.1, Example 2.4 (`SBpaper.tex`, lines 720–751):
  `LambdaP2.existsType`, `LambdaP2.packTerm`, `LambdaP2.recExistsTerm`, `LambdaP2.prodType`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2

open PTerm

section ArrowsAndConnectives

private lemma subst_eq_ren {σt σc : ℕ → PTerm} {ft fc : ℕ → ℕ}
    (ht : ∀ n, σt n = .tvar (ft n)) (hc : ∀ n, σc n = .cvar (fc n)) (M : PTerm) :
    M.subst σt σc = M.ren ft fc := by
  have h1 : σt = fun n ↦ (PTerm.tvar n).ren ft fc := funext ht
  have h2 : σc = fun n ↦ (PTerm.cvar n).ren ft fc := funext hc
  rw [h1, h2, ← ren_subst, subst_id]
private lemma subst_eq_self {σt σc : ℕ → PTerm}
    (ht : ∀ n, σt n = .tvar n) (hc : ∀ n, σc n = .cvar n) (M : PTerm) : M.subst σt σc = M := by
  rw [subst_eq_ren (ft := id) (fc := id) ht hc M, ren_id]
private lemma betaTerm_eq {U b a R : PTerm} (h : PTerm.substT0 a b = R) :
    BetaConv (.app (.lam .term U b) a) R := h ▸ (BetaStep.betaTerm U b a).toBetaConv
private lemma betaCtor_eq {U b P R : PTerm} (h : PTerm.substC0 P b = R) :
    BetaConv (.app (.lam .ctor U b) P) R := h ▸ (BetaStep.betaCtor U b P).toBetaConv
private lemma stepT {U b a R : PTerm} (k : BetaConv (PTerm.substT0 a b) R) :
    BetaConv (.app (.lam .term U b) a) R := (BetaStep.betaTerm U b a).toBetaConv.trans k
private lemma stepC {U b P R : PTerm} (k : BetaConv (PTerm.substC0 P b) R) :
    BetaConv (.app (.lam .ctor U b) P) R := (BetaStep.betaCtor U b P).toBetaConv.trans k
private lemma stepApp1 {f f' a R : PTerm} (hf : BetaConv f f') (k : BetaConv (.app f' a) R) :
    BetaConv (.app f a) R := (BetaConv.app hf (.refl a)).trans k
/-- Any closed typing derivation `⊢ M : T` weakens to every well-formed context `Γ`. -/
theorem WfCtx.hasType_of_nil {Γ : Ctx} {M T : PTerm} (hΓ : WfCtx Γ) (h : HasType [] M T) :
    HasType Γ M T := by
  simpa only [ren_id] using h.ren (ft := id) (fc := id) hΓ
    (fun _ _ hk ↦ nomatch hk) (fun _ _ hk ↦ nomatch hk)
/-- Non-dependent function/kind arrow $A \to B$, encoded as $\Pi x : A.\, B$ with $x$ unused. -/
def arr (A B : PTerm) : PTerm := .pi .term A B.shiftT1
theorem arr_def (A B : PTerm) : arr A B = .pi .term A B.shiftT1 := rfl
@[simp, grind =] theorem ren_arr (ft fc : ℕ → ℕ) (A B : PTerm) :
    (arr A B).ren ft fc = arr (A.ren ft fc) (B.ren ft fc) := by
  simp only [arr_def, ren_pi_term, shiftT1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_arr (A B : PTerm) : (arr A B).shiftT1 = arr A.shiftT1 B.shiftT1 :=
  ren_arr Nat.succ id A B
@[simp, grind =] theorem shiftC1_arr (A B : PTerm) : (arr A B).shiftC1 = arr A.shiftC1 B.shiftC1 :=
  ren_arr id Nat.succ A B
@[simp, grind =] theorem subst_arr (σt σc : ℕ → PTerm) (A B : PTerm) :
    (arr A B).subst σt σc = arr (A.subst σt σc) (B.subst σt σc) := by
  simp only [arr_def, subst_pi_term, shiftT1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substT0_arr (a A B : PTerm) :
    PTerm.substT0 a (arr A B) = arr (PTerm.substT0 a A) (PTerm.substT0 a B) := by
  rw [substT0_def, subst_arr, ← substT0_def, ← substT0_def]
@[simp, grind =] theorem substC0_arr (P A B : PTerm) :
    PTerm.substC0 P (arr A B) = arr (PTerm.substC0 P A) (PTerm.substC0 P B) := by
  rw [substC0_def, subst_arr, ← substC0_def, ← substC0_def]
@[simp, grind =] theorem headClass_arr (A B : PTerm) :
    (arr A B).headClass = if B.headClass = .kind then .kind else .ctor := by
  simp only [arr_def, headClass_pi, shiftT1_def, headClass_ren]
/-- Congruence of `BetaConv` for `arr`. -/
theorem BetaConv.arr {A A' B B' : PTerm} (hA : BetaConv A A') (hB : BetaConv B B') :
    BetaConv (arr A B) (arr A' B') := BetaConv.pi hA hB.shiftT1
/-- Formation of a non-dependent function type $A \to B : \star$. -/
theorem HasType.arrTT {Γ : Ctx} {A B : PTerm} (hA : HasType Γ A .star) (hB : HasType Γ B .star) :
    HasType Γ (arr A B) .star :=
  .piTT hA (by simpa only [shiftT1_star] using HasType.weakTerm hB hA)
/-- Formation of a non-dependent constructor kind $A \to B : \mathsf{Kind}$. -/
theorem HasType.arrTK {Γ : Ctx} {A B : PTerm} (hA : HasType Γ A .star) (hB : HasType Γ B .box) :
    HasType Γ (arr A B) .box := .piTK hA (by simpa only [shiftT1_box] using HasType.weakTerm hB hA)
/-- Elimination of a non-dependent arrow $f : A \to B$ at $a : A$. -/
theorem HasType.app_arr {Γ : Ctx} {f A B a : PTerm}
    (hf : HasType Γ f (arr A B)) (ha : HasType Γ a A) : HasType Γ (.app f a) B := by
  simpa only [substT0_shiftT1] using HasType.appTerm hf ha
/-- Non-dependent term abstraction $\lambda x : A.\, b : A \to B$ when $A, B : \star$. -/
theorem HasType.lam_arrTT {Γ : Ctx} {A B b : PTerm} (hA : HasType Γ A .star)
    (hB : HasType Γ B .star) (hb : HasType ((.term, A) :: Γ) b B.shiftT1) :
    HasType Γ (.lam .term A b) (arr A B) := .lamTerm (.arrTT hA hB) isSort_star hb
/-- Non-dependent constructor abstraction $\lambda x : A.\, b : A \to B$ ($B : \mathsf{Kind}$). -/
theorem HasType.lam_arrTK {Γ : Ctx} {A B b : PTerm} (hA : HasType Γ A .star)
    (hB : HasType Γ B .box) (hb : HasType ((.term, A) :: Γ) b B.shiftT1) :
    HasType Γ (.lam .term A b) (arr A B) := .lamTerm (.arrTK hA hB) isSort_box hb
/-- Polymorphic identity term $\mathsf{I}_\sigma := \lambda x : \sigma.\, x$. -/
def idTerm (σ : PTerm) : PTerm := .lam .term σ (.tvar 0)
theorem idTerm_def (σ : PTerm) : idTerm σ = .lam .term σ (.tvar 0) := rfl
@[simp, grind =] theorem ren_idTerm (ft fc : ℕ → ℕ) (σ : PTerm) :
    (idTerm σ).ren ft fc = idTerm (σ.ren ft fc) := rfl
@[simp, grind =] theorem subst_idTerm (σt σc : ℕ → PTerm) (σ : PTerm) :
    (idTerm σ).subst σt σc = idTerm (σ.subst σt σc) := rfl
/-- Typing of `idTerm`: $\Gamma \vdash \mathsf{I}_\sigma : \sigma \to \sigma$. -/
theorem hasType_idTerm {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (idTerm σ) (arr σ σ) := .lam_arrTT hσ hσ (.varTerm hσ)
/-- One-step $\beta$-reduction $(\mathsf{I}_\sigma\ a) \to_\beta a$. -/
theorem betaStep_app_idTerm (σ a : PTerm) : BetaStep (.app (idTerm σ) a) a :=
  BetaStep.betaTerm σ (.tvar 0) a
/-- $\beta$-conversion $(\mathsf{I}_\sigma\ a) =_\beta a$. -/
theorem betaConv_app_idTerm (σ a : PTerm) : BetaConv (.app (idTerm σ) a) a :=
  (betaStep_app_idTerm σ a).toBetaConv
/-- Impredicative truth / unit type $\top := \Pi \beta : \star.\, \beta \to \beta$. -/
def topType : PTerm := .pi .ctor .star (arr (.cvar 0) (.cvar 0))
theorem topType_def : topType = .pi .ctor .star (arr (.cvar 0) (.cvar 0)) := rfl
/-- Canonical inhabitant of $\top$, $\lambda \beta : \star.\, \lambda x : \beta.\, x$. -/
def topIntro : PTerm := .lam .ctor .star (.lam .term (.cvar 0) (.tvar 0))
theorem topIntro_def : topIntro = .lam .ctor .star (.lam .term (.cvar 0) (.tvar 0)) := rfl
@[simp, grind =] theorem ren_topType (ft fc : ℕ → ℕ) : topType.ren ft fc = topType := rfl
@[simp, grind =] theorem shiftT1_topType : topType.shiftT1 = topType := rfl
@[simp, grind =] theorem shiftC1_topType : topType.shiftC1 = topType := rfl
@[simp, grind =] theorem subst_topType (σt σc : ℕ → PTerm) : topType.subst σt σc = topType := rfl
@[simp, grind =] theorem substT0_topType (a : PTerm) : PTerm.substT0 a topType = topType := rfl
@[simp, grind =] theorem substC0_topType (P : PTerm) : PTerm.substC0 P topType = topType := rfl
@[simp, grind =] theorem ren_topIntro (ft fc : ℕ → ℕ) : topIntro.ren ft fc = topIntro := rfl
@[simp, grind =] theorem shiftT1_topIntro : topIntro.shiftT1 = topIntro := rfl
@[simp, grind =] theorem shiftC1_topIntro : topIntro.shiftC1 = topIntro := rfl
@[simp, grind =] theorem subst_topIntro (σt σc : ℕ → PTerm) : topIntro.subst σt σc = topIntro := rfl
/-- Closed typing $\vdash \top : \star$. -/
theorem hasType_topType : HasType [] topType .star :=
  .piCT .ax (.arrTT (.varCtor .ax) (.varCtor .ax))
/-- In any well-formed context, $\Gamma \vdash \top : \star$. -/
theorem WfCtx.hasType_topType {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ topType .star :=
  hΓ.hasType_of_nil LambdaP2.hasType_topType
/-- Closed typing $\vdash \mathsf{topIntro} : \top$. -/
theorem hasType_topIntro : HasType [] topIntro topType :=
  .lamCtor hasType_topType isSort_star (.lam_arrTT (.varCtor .ax) (.varCtor .ax)
    (.varTerm (.varCtor .ax)))
/-- In any well-formed context, $\Gamma \vdash \mathsf{topIntro} : \top$. -/
theorem WfCtx.hasType_topIntro {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ topIntro topType :=
  hΓ.hasType_of_nil LambdaP2.hasType_topIntro
/-- Impredicative binary product / conjunction
$\sigma \times \tau := \Pi \alpha : \star.\, (\sigma \to \tau \to \alpha) \to \alpha$. -/
def prodType (σ τ : PTerm) : PTerm :=
  .pi .ctor .star (arr (arr σ.shiftC1 (arr τ.shiftC1 (.cvar 0))) (.cvar 0))
theorem prodType_def (σ τ : PTerm) :
    prodType σ τ = .pi .ctor .star (arr (arr σ.shiftC1 (arr τ.shiftC1 (.cvar 0))) (.cvar 0)) := rfl
/-- Impredicative conjunction $A \wedge B$, identical to `prodType A B`. -/
abbrev andType (A B : PTerm) : PTerm := prodType A B
@[simp, grind =] theorem ren_prodType (ft fc : ℕ → ℕ) (σ τ : PTerm) :
    (prodType σ τ).ren ft fc = prodType (σ.ren ft fc) (τ.ren ft fc) := by
  simp only [prodType_def, ren_pi_ctor, ren_star, ren_arr, ren_cvar, liftRen_zero, shiftC1_def,
    ren_comp]; rfl
@[simp, grind =] theorem shiftT1_prodType (σ τ : PTerm) :
    (prodType σ τ).shiftT1 = prodType σ.shiftT1 τ.shiftT1 := ren_prodType Nat.succ id σ τ
@[simp, grind =] theorem shiftC1_prodType (σ τ : PTerm) :
    (prodType σ τ).shiftC1 = prodType σ.shiftC1 τ.shiftC1 := ren_prodType id Nat.succ σ τ
@[simp, grind =] theorem subst_prodType (σt σc : ℕ → PTerm) (σ τ : PTerm) :
    (prodType σ τ).subst σt σc = prodType (σ.subst σt σc) (τ.subst σt σc) := by
  simp only [prodType_def, subst_pi_ctor, subst_star, subst_arr, subst_cvar, liftSubstC_zero,
    shiftC1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substT0_prodType (a σ τ : PTerm) :
    PTerm.substT0 a (prodType σ τ) = prodType (PTerm.substT0 a σ) (PTerm.substT0 a τ) := by
  rw [substT0_def, subst_prodType, ← substT0_def, ← substT0_def]
@[simp, grind =] theorem substC0_prodType (P σ τ : PTerm) :
    PTerm.substC0 P (prodType σ τ) = prodType (PTerm.substC0 P σ) (PTerm.substC0 P τ) := by
  rw [substC0_def, subst_prodType, ← substC0_def, ← substC0_def]
/-- Formation of $\sigma \times \tau : \star$. -/
theorem hasType_prodType {Γ : Ctx} {σ τ : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) : HasType Γ (prodType σ τ) .star := by
  have hs := hσ.wfCtx.hasType_star
  exact .piCT hs (.arrTT (.arrTT (.weakCtor hσ hs) (.arrTT (.weakCtor hτ hs) (.varCtor hs)))
    (.varCtor hs))
/-- Pairing constructor $\mathsf{prodPair}\ \sigma\ \tau : \sigma \to \tau \to \sigma \times \tau$.
-/
def prodPair (σ τ : PTerm) : PTerm := .lam .term σ (.lam .term τ.shiftT1 (.lam .ctor .star
    (.lam .term (arr σ.shiftT1.shiftT1.shiftC1 (arr τ.shiftT1.shiftT1.shiftC1 (.cvar 0)))
      (.app (.app (.tvar 0) (.tvar 2)) (.tvar 1)))))
theorem prodPair_def (σ τ : PTerm) :
    prodPair σ τ = .lam .term σ (.lam .term τ.shiftT1 (.lam .ctor .star
      (.lam .term (arr σ.shiftT1.shiftT1.shiftC1 (arr τ.shiftT1.shiftT1.shiftC1 (.cvar 0)))
        (.app (.app (.tvar 0) (.tvar 2)) (.tvar 1))))) := rfl
/-- Impredicative conjunction introduction, identical to `prodPair`. -/
abbrev andIntro (A B : PTerm) : PTerm := prodPair A B
/-- First projection $\pi_1 : \sigma \times \tau \to \sigma$. -/
def prodFst (σ τ : PTerm) : PTerm := .lam .term (prodType σ τ) (.app (.app (.tvar 0) σ.shiftT1)
    (.lam .term σ.shiftT1 (.lam .term τ.shiftT1.shiftT1 (.tvar 1))))
theorem prodFst_def (σ τ : PTerm) :
    prodFst σ τ = .lam .term (prodType σ τ) (.app (.app (.tvar 0) σ.shiftT1)
      (.lam .term σ.shiftT1 (.lam .term τ.shiftT1.shiftT1 (.tvar 1)))) := rfl
/-- Impredicative first conjunction projection, identical to `prodFst`. -/
abbrev andFst (A B : PTerm) : PTerm := prodFst A B
/-- Second projection $\pi_2 : \sigma \times \tau \to \tau$. -/
def prodSnd (σ τ : PTerm) : PTerm := .lam .term (prodType σ τ) (.app (.app (.tvar 0) τ.shiftT1)
    (.lam .term σ.shiftT1 (.lam .term τ.shiftT1.shiftT1 (.tvar 0))))
theorem prodSnd_def (σ τ : PTerm) :
    prodSnd σ τ = .lam .term (prodType σ τ) (.app (.app (.tvar 0) τ.shiftT1)
      (.lam .term σ.shiftT1 (.lam .term τ.shiftT1.shiftT1 (.tvar 0)))) := rfl
/-- Impredicative second conjunction projection, identical to `prodSnd`. -/
abbrev andSnd (A B : PTerm) : PTerm := prodSnd A B
private abbrev Γ₀_two : Ctx := [(.ctor, .star), (.ctor, .star)]
private lemma wf_two : WfCtx Γ₀_two := .consCtor (.weakCtor .ax .ax)
private lemma hc1_two : HasType Γ₀_two (.cvar 1) .star := .var_lookupCtor wf_two rfl
private lemma hc0_two : HasType Γ₀_two (.cvar 0) .star := .var_lookupCtor wf_two rfl
private lemma inst_two_ctors {Γ : Ctx} {M T σ τ : PTerm}
    (h0 : HasType Γ₀_two M T) (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) :
    HasType Γ (M.subst tvar (fun | 0 => τ | _ => σ)) (T.subst tvar (fun | 0 => τ | _ => σ)) :=
  h0.subst hσ.wfCtx (fun _ _ hk ↦ by cases hk) (fun n A hk ↦ by
    match n with
    | 0 => simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hk; subst hk; exact hτ
    | 1 => simp only [lookupCtor_cons_ctor_succ, lookupCtor_cons_ctor_zero, Option.map_some,
        Option.some.injEq] at hk; subst hk; exact hσ
    | _ + 2 => cases hk)
/-- Typing of `prodPair`: $\Gamma \vdash \mathsf{prodPair}\ \sigma\ \tau :
\sigma \to \tau \to \sigma \times \tau$. -/
theorem hasType_prodPair {Γ : Ctx} {σ τ : PTerm} (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) :
    HasType Γ (prodPair σ τ) (arr σ (arr τ (prodType σ τ))) := by
  have hP0 : HasType Γ₀_two (prodType (.cvar 1) (.cvar 0)) .star := hasType_prodType hc1_two hc0_two
  let Γ₂ : Ctx := (.term, .cvar 0) :: (.term, .cvar 1) :: Γ₀_two
  have hΓ₂ : WfCtx Γ₂ := .consTerm (.weakTerm hc0_two hc1_two)
  have hP2 : HasType Γ₂ (prodType (.cvar 1) (.cvar 0)) .star :=
    hasType_prodType (.var_lookupCtor hΓ₂ rfl) (.var_lookupCtor hΓ₂ rfl)
  let Γ₃ : Ctx := (.ctor, .star) :: Γ₂
  have hΓ₃ : WfCtx Γ₃ := .consCtor hΓ₂.hasType_star
  have hK : HasType Γ₃ (arr (.cvar 2) (arr (.cvar 1) (.cvar 0))) .star :=
    .arrTT (.var_lookupCtor hΓ₃ rfl) (.arrTT (.var_lookupCtor hΓ₃ rfl) (.var_lookupCtor hΓ₃ rfl))
  have hΓ₄ : WfCtx ((.term, arr (.cvar 2) (arr (.cvar 1) (.cvar 0))) :: Γ₃) := .consTerm hK
  have happ : HasType ((.term, arr (.cvar 2) (arr (.cvar 1) (.cvar 0))) :: Γ₃)
      (.app (.app (.tvar 0) (.tvar 2)) (.tvar 1)) (.cvar 0) :=
    HasType.app_arr (HasType.app_arr (.var_lookupTerm hΓ₄ rfl) (.var_lookupTerm hΓ₄ rfl))
      (.var_lookupTerm hΓ₄ rfl)
  have h0 : HasType Γ₀_two (prodPair (.cvar 1) (.cvar 0))
      (arr (.cvar 1) (arr (.cvar 0) (prodType (.cvar 1) (.cvar 0)))) :=
    .lam_arrTT hc1_two (.arrTT hc0_two hP0) (.lam_arrTT (.weakTerm hc0_two hc1_two)
      (.weakTerm hP0 hc1_two) (.lamCtor hP2 isSort_star (.lam_arrTT hK
        (.var_lookupCtor hΓ₃ rfl) happ)))
  simpa only [prodPair_def, subst_lam_term, subst_lam_ctor, subst_star, subst_arr, subst_prodType,
    subst_app, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero,
    liftSubstC_succ, shiftT1_cvar, shiftC1_cvar, shiftT1_tvar, shiftC1_tvar] using
    inst_two_ctors h0 hσ hτ
/-- Applied pairing: $\Gamma \vdash \mathsf{prodPair}\ \sigma\ \tau\ a\ b : \sigma \times \tau$. -/
theorem hasType_app_prodPair {Γ : Ctx} {σ τ a b : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star)
    (ha : HasType Γ a σ) (hb : HasType Γ b τ) :
    HasType Γ (.app (.app (prodPair σ τ) a) b) (prodType σ τ) :=
  HasType.app_arr (HasType.app_arr (hasType_prodPair hσ hτ) ha) hb
/-- Typing of `prodFst`: $\Gamma \vdash \pi_1 : \sigma \times \tau \to \sigma$. -/
theorem hasType_prodFst {Γ : Ctx} {σ τ : PTerm} (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) :
    HasType Γ (prodFst σ τ) (arr (prodType σ τ) σ) := by
  have hP : HasType Γ₀_two (prodType (.cvar 1) (.cvar 0)) .star := hasType_prodType hc1_two hc0_two
  let Γ₁ : Ctx := (.term, prodType (.cvar 1) (.cvar 0)) :: Γ₀_two
  have hΓ₁ : WfCtx Γ₁ := .consTerm hP
  have hc1_1 : HasType Γ₁ (.cvar 1) .star := .var_lookupCtor hΓ₁ rfl
  have hc0_1 : HasType Γ₁ (.cvar 0) .star := .var_lookupCtor hΓ₁ rfl
  have hpσ : HasType Γ₁ (.app (.tvar 0) (.cvar 1)) (arr (arr (.cvar 1) (arr (.cvar 0) (.cvar 1)))
      (.cvar 1)) := HasType.appCtor (.varTerm hP) hc1_1
  have hΓ₃ : WfCtx ((.term, .cvar 0) :: (.term, .cvar 1) :: Γ₁) := .consTerm (.weakTerm hc0_1 hc1_1)
  have h0 : HasType Γ₀_two (prodFst (.cvar 1) (.cvar 0))
      (arr (prodType (.cvar 1) (.cvar 0)) (.cvar 1)) :=
    .lam_arrTT hP hc1_two (.app_arr hpσ (.lam_arrTT hc1_1 (.arrTT hc0_1 hc1_1)
      (.lam_arrTT (.weakTerm hc0_1 hc1_1) (.weakTerm hc1_1 hc1_1) (.var_lookupTerm hΓ₃ rfl))))
  exact inst_two_ctors h0 hσ hτ
/-- Typing of `prodSnd`: $\Gamma \vdash \pi_2 : \sigma \times \tau \to \tau$. -/
theorem hasType_prodSnd {Γ : Ctx} {σ τ : PTerm} (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) :
    HasType Γ (prodSnd σ τ) (arr (prodType σ τ) τ) := by
  have hP : HasType Γ₀_two (prodType (.cvar 1) (.cvar 0)) .star := hasType_prodType hc1_two hc0_two
  let Γ₁ : Ctx := (.term, prodType (.cvar 1) (.cvar 0)) :: Γ₀_two
  have hΓ₁ : WfCtx Γ₁ := .consTerm hP
  have hc1_1 : HasType Γ₁ (.cvar 1) .star := .var_lookupCtor hΓ₁ rfl
  have hc0_1 : HasType Γ₁ (.cvar 0) .star := .var_lookupCtor hΓ₁ rfl
  have hpτ : HasType Γ₁ (.app (.tvar 0) (.cvar 0)) (arr (arr (.cvar 1) (arr (.cvar 0) (.cvar 0)))
      (.cvar 0)) := HasType.appCtor (.varTerm hP) hc0_1
  have hc0_2 : HasType ((.term, .cvar 1) :: Γ₁) (.cvar 0) .star := .weakTerm hc0_1 hc1_1
  have h0 : HasType Γ₀_two (prodSnd (.cvar 1) (.cvar 0))
      (arr (prodType (.cvar 1) (.cvar 0)) (.cvar 0)) :=
    .lam_arrTT hP hc0_two (.app_arr hpτ (.lam_arrTT hc1_1 (.arrTT hc0_1 hc0_1)
      (.lam_arrTT hc0_2 hc0_2 (.varTerm hc0_2))))
  exact inst_two_ctors h0 hσ hτ
/-- $\beta$-reduction $\pi_1\ \langle a, b \rangle =_\beta a$ (`SBpaper.tex`, line 745). -/
theorem betaConv_prodFst_prodPair (σ τ a b : PTerm) :
    BetaConv (.app (prodFst σ τ) (.app (.app (prodPair σ τ) a) b)) a := by
  have h0 : BetaConv (.app (prodFst (.cvar 0) (.cvar 1))
      (.app (.app (prodPair (.cvar 0) (.cvar 1)) (.tvar 0)) (.tvar 1))) (.tvar 0) :=
    stepT (stepApp1 (stepApp1 (stepApp1 (stepT (.refl _)) (stepT (.refl _))) (stepC (.refl _)))
      (stepT (stepApp1 (stepT (.refl _)) (stepT (.refl _)))))
  exact h0.subst (σt := fun | 0 => a | _ => b) (σc := fun | 0 => σ | _ => τ)
    (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- $\beta$-reduction $\pi_2\ \langle a, b \rangle =_\beta b$ (`SBpaper.tex`, line 746). -/
theorem betaConv_prodSnd_prodPair (σ τ a b : PTerm) :
    BetaConv (.app (prodSnd σ τ) (.app (.app (prodPair σ τ) a) b)) b := by
  have h0 : BetaConv (.app (prodSnd (.cvar 0) (.cvar 1))
      (.app (.app (prodPair (.cvar 0) (.cvar 1)) (.tvar 0)) (.tvar 1))) (.tvar 1) :=
    stepT (stepApp1 (stepApp1 (stepApp1 (stepT (.refl _)) (stepT (.refl _))) (stepC (.refl _)))
      (stepT (stepApp1 (stepT (.refl _)) (stepT (.refl _)))))
  exact h0.subst (σt := fun | 0 => a | _ => b) (σc := fun | 0 => σ | _ => τ)
    (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- Impredicative disjunction
$A \vee B := \Pi \alpha : \star.\, (A \to \alpha) \to (B \to \alpha) \to \alpha$. -/
def orType (A B : PTerm) : PTerm :=
  .pi .ctor .star (arr (arr A.shiftC1 (.cvar 0)) (arr (arr B.shiftC1 (.cvar 0)) (.cvar 0)))
theorem orType_def (A B : PTerm) : orType A B = .pi .ctor .star
      (arr (arr A.shiftC1 (.cvar 0)) (arr (arr B.shiftC1 (.cvar 0)) (.cvar 0))) := rfl
@[simp, grind =] theorem ren_orType (ft fc : ℕ → ℕ) (A B : PTerm) :
    (orType A B).ren ft fc = orType (A.ren ft fc) (B.ren ft fc) := by
  simp only [orType_def, ren_pi_ctor, ren_star, ren_arr, ren_cvar, liftRen_zero, shiftC1_def,
    ren_comp]; rfl
@[simp, grind =] theorem shiftT1_orType (A B : PTerm) :
    (orType A B).shiftT1 = orType A.shiftT1 B.shiftT1 := ren_orType Nat.succ id A B
@[simp, grind =] theorem shiftC1_orType (A B : PTerm) :
    (orType A B).shiftC1 = orType A.shiftC1 B.shiftC1 := ren_orType id Nat.succ A B
@[simp, grind =] theorem subst_orType (σt σc : ℕ → PTerm) (A B : PTerm) :
    (orType A B).subst σt σc = orType (A.subst σt σc) (B.subst σt σc) := by
  simp only [orType_def, subst_pi_ctor, subst_star, subst_arr, subst_cvar, liftSubstC_zero,
    shiftC1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substT0_orType (a A B : PTerm) :
    PTerm.substT0 a (orType A B) = orType (PTerm.substT0 a A) (PTerm.substT0 a B) := by
  rw [substT0_def, subst_orType, ← substT0_def, ← substT0_def]
@[simp, grind =] theorem substC0_orType (P A B : PTerm) :
    PTerm.substC0 P (orType A B) = orType (PTerm.substC0 P A) (PTerm.substC0 P B) := by
  rw [substC0_def, subst_orType, ← substC0_def, ← substC0_def]
/-- Formation of $A \vee B : \star$. -/
theorem hasType_orType {Γ : Ctx} {A B : PTerm}
    (hA : HasType Γ A .star) (hB : HasType Γ B .star) : HasType Γ (orType A B) .star := by
  have hs := hA.wfCtx.hasType_star; have hc0 : HasType ((.ctor, .star) :: Γ) (.cvar 0) .star :=
    .varCtor hs
  exact .piCT hs (.arrTT (.arrTT (.weakCtor hA hs) hc0) (.arrTT (.arrTT (.weakCtor hB hs) hc0) hc0))
/-- Left injection $\mathsf{orInl}\ A\ B : A \to A \vee B$. -/
def orInl (A B : PTerm) : PTerm :=
  .lam .term A (.lam .ctor .star (.lam .term (arr A.shiftT1.shiftC1 (.cvar 0))
    (.lam .term (arr B.shiftT1.shiftC1.shiftT1 (.cvar 0)) (.app (.tvar 1) (.tvar 2)))))
theorem orInl_def (A B : PTerm) :
    orInl A B = .lam .term A (.lam .ctor .star (.lam .term (arr A.shiftT1.shiftC1 (.cvar 0))
      (.lam .term (arr B.shiftT1.shiftC1.shiftT1 (.cvar 0)) (.app (.tvar 1) (.tvar 2))))) := rfl
/-- Right injection $\mathsf{orInr}\ A\ B : B \to A \vee B$. -/
def orInr (A B : PTerm) : PTerm :=
  .lam .term B (.lam .ctor .star (.lam .term (arr A.shiftT1.shiftC1 (.cvar 0))
    (.lam .term (arr B.shiftT1.shiftC1.shiftT1 (.cvar 0)) (.app (.tvar 0) (.tvar 2)))))
theorem orInr_def (A B : PTerm) :
    orInr A B = .lam .term B (.lam .ctor .star (.lam .term (arr A.shiftT1.shiftC1 (.cvar 0))
      (.lam .term (arr B.shiftT1.shiftC1.shiftT1 (.cvar 0)) (.app (.tvar 0) (.tvar 2))))) := rfl
/-- Disjunction eliminator
$\mathsf{orElim}\ A\ B : \Pi \alpha : \star.\, (A \vee B) \to (A \to \alpha) \to (B \to \alpha)
\to \alpha$. -/
def orElim (A B : PTerm) : PTerm :=
  .lam .ctor .star (.lam .term (orType A B).shiftC1 (.lam .term (arr A.shiftC1.shiftT1 (.cvar 0))
    (.lam .term (arr B.shiftC1.shiftT1.shiftT1 (.cvar 0))
      (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0)))))
theorem orElim_def (A B : PTerm) : orElim A B = .lam .ctor .star (.lam .term (orType A B).shiftC1
      (.lam .term (arr A.shiftC1.shiftT1 (.cvar 0))
        (.lam .term (arr B.shiftC1.shiftT1.shiftT1 (.cvar 0))
          (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0))))) := rfl
/-- Typing of `orInl`: $\Gamma \vdash \mathsf{orInl}\ A\ B : A \to A \vee B$. -/
theorem hasType_orInl {Γ : Ctx} {A B : PTerm} (hA : HasType Γ A .star) (hB : HasType Γ B .star) :
    HasType Γ (orInl A B) (arr A (orType A B)) := by
  have hOr : HasType Γ₀_two (orType (.cvar 1) (.cvar 0)) .star := hasType_orType hc1_two hc0_two
  let Γ₂ : Ctx := (.ctor, .star) :: (.term, .cvar 1) :: Γ₀_two
  have hΓ₂ : WfCtx Γ₂ := .consCtor (WfCtx.consTerm hc1_two).hasType_star
  have hKA : HasType Γ₂ (arr (.cvar 2) (.cvar 0)) .star :=
    .arrTT (.var_lookupCtor hΓ₂ rfl) (.var_lookupCtor hΓ₂ rfl)
  have hKB : HasType Γ₂ (arr (.cvar 1) (.cvar 0)) .star :=
    .arrTT (.var_lookupCtor hΓ₂ rfl) (.var_lookupCtor hΓ₂ rfl)
  have hKB3 : HasType ((.term, arr (.cvar 2) (.cvar 0)) :: Γ₂) (arr (.cvar 1) (.cvar 0)) .star :=
    .weakTerm hKB hKA
  have hc0_3 : HasType ((.term, arr (.cvar 2) (.cvar 0)) :: Γ₂) (.cvar 0) .star :=
    .weakTerm (.var_lookupCtor (n := 0) hΓ₂ rfl) hKA
  have hΓ₄ : WfCtx ((.term, arr (.cvar 1) (.cvar 0)) :: (.term, arr (.cvar 2) (.cvar 0)) :: Γ₂) :=
    .consTerm hKB3
  have h0 : HasType Γ₀_two (orInl (.cvar 1) (.cvar 0)) (arr (.cvar 1) (orType (.cvar 1) (.cvar 0)))
    := .lam_arrTT hc1_two hOr (.lamCtor (.weakTerm hOr hc1_two) isSort_star
      (.lam_arrTT hKA (.arrTT hKB (.var_lookupCtor (n := 0) hΓ₂ rfl)) (.lam_arrTT hKB3 hc0_3
        (HasType.app_arr (.var_lookupTerm (n := 1) hΓ₄ rfl) (.var_lookupTerm (n := 2) hΓ₄ rfl)))))
  simpa only [orInl_def, subst_lam_term, subst_lam_ctor, subst_star, subst_arr, subst_orType,
    subst_app, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero,
    liftSubstC_succ, shiftT1_cvar, shiftC1_cvar, shiftT1_tvar, shiftC1_tvar] using
    inst_two_ctors h0 hA hB
/-- Typing of `orInr`: $\Gamma \vdash \mathsf{orInr}\ A\ B : B \to A \vee B$. -/
theorem hasType_orInr {Γ : Ctx} {A B : PTerm} (hA : HasType Γ A .star) (hB : HasType Γ B .star) :
    HasType Γ (orInr A B) (arr B (orType A B)) := by
  have hOr : HasType Γ₀_two (orType (.cvar 1) (.cvar 0)) .star := hasType_orType hc1_two hc0_two
  let Γ₂ : Ctx := (.ctor, .star) :: (.term, .cvar 0) :: Γ₀_two
  have hΓ₂ : WfCtx Γ₂ := .consCtor (WfCtx.consTerm hc0_two).hasType_star
  have hKA : HasType Γ₂ (arr (.cvar 2) (.cvar 0)) .star :=
    .arrTT (.var_lookupCtor hΓ₂ rfl) (.var_lookupCtor hΓ₂ rfl)
  have hKB : HasType Γ₂ (arr (.cvar 1) (.cvar 0)) .star :=
    .arrTT (.var_lookupCtor hΓ₂ rfl) (.var_lookupCtor hΓ₂ rfl)
  have hKB3 : HasType ((.term, arr (.cvar 2) (.cvar 0)) :: Γ₂) (arr (.cvar 1) (.cvar 0)) .star :=
    .weakTerm hKB hKA
  have hc0_3 : HasType ((.term, arr (.cvar 2) (.cvar 0)) :: Γ₂) (.cvar 0) .star :=
    .weakTerm (.var_lookupCtor (n := 0) hΓ₂ rfl) hKA
  have hΓ₄ : WfCtx ((.term, arr (.cvar 1) (.cvar 0)) :: (.term, arr (.cvar 2) (.cvar 0)) :: Γ₂) :=
    .consTerm hKB3
  have h0 : HasType Γ₀_two (orInr (.cvar 1) (.cvar 0)) (arr (.cvar 0) (orType (.cvar 1) (.cvar 0)))
    := .lam_arrTT hc0_two hOr (.lamCtor (.weakTerm hOr hc0_two) isSort_star
      (.lam_arrTT hKA (.arrTT hKB (.var_lookupCtor (n := 0) hΓ₂ rfl)) (.lam_arrTT hKB3 hc0_3
        (HasType.app_arr (.var_lookupTerm (n := 0) hΓ₄ rfl) (.var_lookupTerm (n := 2) hΓ₄ rfl)))))
  simpa only [orInr_def, subst_lam_term, subst_lam_ctor, subst_star, subst_arr, subst_orType,
    subst_app, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero,
    liftSubstC_succ, shiftT1_cvar, shiftC1_cvar, shiftT1_tvar, shiftC1_tvar] using
    inst_two_ctors h0 hA hB
/-- Elimination rule for `orType`: from $h : A \vee B$, $f : A \to C$, $g : B \to C$, get
$h\ C\ f\ g : C$. -/
theorem hasType_orElim_app {Γ : Ctx} {A B C h f g : PTerm}
    (hh : HasType Γ h (orType A B)) (hC : HasType Γ C .star)
    (hf : HasType Γ f (arr A C)) (hg : HasType Γ g (arr B C)) :
    HasType Γ (.app (.app (.app h C) f) g) C := by
  have hhC : HasType Γ (.app h C) (arr (arr A C) (arr (arr B C) C)) := by
    simpa only [orType_def, substC0_arr, substC0_shiftC1, substC0_cvar_zero] using
      HasType.appCtor hh hC
  exact HasType.app_arr (HasType.app_arr hhC hf) hg
/-- Typing of `orElim`: $\Gamma \vdash \mathsf{orElim}\ A\ B :
\Pi \alpha : \star.\, (A \vee B) \to (A \to \alpha) \to (B \to \alpha) \to \alpha$. -/
theorem hasType_orElim {Γ : Ctx} {A B : PTerm} (hA : HasType Γ A .star) (hB : HasType Γ B .star) :
    HasType Γ (orElim A B) (.pi .ctor .star (arr (orType A B).shiftC1
      (arr (arr A.shiftC1 (.cvar 0)) (arr (arr B.shiftC1 (.cvar 0)) (.cvar 0))))) := by
  let Γ₁ : Ctx := (.ctor, .star) :: Γ₀_two
  have hΓ₁ : WfCtx Γ₁ := .consCtor wf_two.hasType_star
  have hc0 : HasType Γ₁ (.cvar 0) .star := .var_lookupCtor hΓ₁ rfl
  have hOr1 : HasType Γ₁ (orType (.cvar 2) (.cvar 1)) .star :=
    hasType_orType (.var_lookupCtor hΓ₁ rfl) (.var_lookupCtor hΓ₁ rfl)
  have hKA : HasType Γ₁ (arr (.cvar 2) (.cvar 0)) .star := .arrTT (.var_lookupCtor hΓ₁ rfl) hc0
  have hKB : HasType Γ₁ (arr (.cvar 1) (.cvar 0)) .star := .arrTT (.var_lookupCtor hΓ₁ rfl) hc0
  have hKA2 : HasType ((.term, orType (.cvar 2) (.cvar 1)) :: Γ₁) (arr (.cvar 2) (.cvar 0)) .star :=
    .weakTerm hKA hOr1
  have hKB2 : HasType ((.term, orType (.cvar 2) (.cvar 1)) :: Γ₁) (arr (.cvar 1) (.cvar 0)) .star :=
    .weakTerm hKB hOr1
  have hc0_2 : HasType ((.term, orType (.cvar 2) (.cvar 1)) :: Γ₁) (.cvar 0) .star :=
    .weakTerm hc0 hOr1
  have hKB3 : HasType ((.term, arr (.cvar 2) (.cvar 0)) :: (.term, orType (.cvar 2) (.cvar 1)) ::
      Γ₁) (arr (.cvar 1) (.cvar 0)) .star := .weakTerm hKB2 hKA2
  have hc0_3 : HasType ((.term, arr (.cvar 2) (.cvar 0)) :: (.term, orType (.cvar 2) (.cvar 1)) ::
      Γ₁) (.cvar 0) .star := .weakTerm hc0_2 hKA2
  let Γ₄ : Ctx := (.term, arr (.cvar 1) (.cvar 0)) :: (.term, arr (.cvar 2) (.cvar 0)) ::
    (.term, orType (.cvar 2) (.cvar 1)) :: Γ₁
  have hΓ₄ : WfCtx Γ₄ := .consTerm hKB3
  have happ : HasType Γ₄ (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0)) (.cvar 0) :=
    hasType_orElim_app (.var_lookupTerm (n := 2) hΓ₄ rfl) (.var_lookupCtor (n := 0) hΓ₄ rfl)
      (.var_lookupTerm (n := 1) hΓ₄ rfl) (.var_lookupTerm (n := 0) hΓ₄ rfl)
  have h0 : HasType Γ₀_two (orElim (.cvar 1) (.cvar 0))
      (.pi .ctor .star (arr (orType (.cvar 2) (.cvar 1))
        (arr (arr (.cvar 2) (.cvar 0)) (arr (arr (.cvar 1) (.cvar 0)) (.cvar 0))))) :=
    .lamCtor (.piCT wf_two.hasType_star (.arrTT hOr1 (.arrTT hKA (.arrTT hKB hc0)))) isSort_star
      (.lam_arrTT hOr1 (.arrTT hKA (.arrTT hKB hc0))
        (.lam_arrTT hKA2 (.arrTT hKB2 hc0_2) (.lam_arrTT hKB3 hc0_3 happ)))
  simpa only [orElim_def, subst_lam_ctor, subst_lam_term, subst_pi_ctor, subst_star, subst_arr,
    subst_orType, subst_app, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ,
    liftSubstC_zero, liftSubstC_succ, shiftC1_orType, shiftT1_cvar, shiftC1_cvar, shiftT1_tvar,
    shiftC1_tvar] using inst_two_ctors h0 hA hB
/-- $\beta$-reduction $(\mathsf{orInl}\ A\ B\ a)\ C\ f\ g =_\beta f\ a$. -/
theorem betaConv_app_orInl (A B C a f g : PTerm) :
    BetaConv (.app (.app (.app (.app (orInl A B) a) C) f) g) (.app f a) := by
  have h0 : BetaConv (.app (.app (.app (.app (orInl (.cvar 0) (.cvar 1)) (.tvar 0)) (.cvar 2))
      (.tvar 1)) (.tvar 2)) (.app (.tvar 1) (.tvar 0)) :=
    stepApp1 (stepApp1 (stepApp1 (stepT (.refl _)) (stepC (.refl _))) (stepT (.refl _)))
      (stepT (.refl _))
  exact h0.subst (σt := fun | 0 => a | 1 => f | _ => g) (σc := fun | 0 => A | 1 => B | _ => C)
    (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- $\beta$-reduction $(\mathsf{orInr}\ A\ B\ b)\ C\ f\ g =_\beta g\ b$. -/
theorem betaConv_app_orInr (A B C b f g : PTerm) :
    BetaConv (.app (.app (.app (.app (orInr A B) b) C) f) g) (.app g b) := by
  have h0 : BetaConv (.app (.app (.app (.app (orInr (.cvar 0) (.cvar 1)) (.tvar 0)) (.cvar 2))
      (.tvar 1)) (.tvar 2)) (.app (.tvar 2) (.tvar 0)) :=
    stepApp1 (stepApp1 (stepApp1 (stepT (.refl _)) (stepC (.refl _))) (stepT (.refl _)))
      (stepT (.refl _))
  exact h0.subst (σt := fun | 0 => b | 1 => f | _ => g) (σc := fun | 0 => A | 1 => B | _ => C)
    (fun _ ↦ .refl _) (fun _ ↦ .refl _)

end ArrowsAndConnectives

section Example2_3

/-- Church natural-number type
$\mathsf{nat} := \Pi \alpha : \star.\, \alpha \to (\alpha \to \alpha) \to \alpha$
(Example 2.3(1), `SBpaper.tex`, lines 683–684). -/
def natType : PTerm := .pi .ctor .star (arr (.cvar 0) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 0)))
theorem natType_def :
    natType = .pi .ctor .star (arr (.cvar 0) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 0))) := rfl
/-- Church zero $\mathsf{zero} := \lambda \alpha : \star.\, \lambda x : \alpha.\,
\lambda f : \alpha \to \alpha.\, x$ (`SBpaper.tex`, lines 687–688). -/
def zeroTerm : PTerm :=
  .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) (.cvar 0)) (.tvar 1)))
theorem zeroTerm_def : zeroTerm = .lam .ctor .star
      (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) (.cvar 0)) (.tvar 1))) := rfl
/-- Church successor $\mathsf{succ} := \lambda n : \mathsf{nat}.\, \lambda \alpha : \star.\,
\lambda x : \alpha.\, \lambda f : \alpha \to \alpha.\, f\ (n\ \alpha\ x\ f)$
(`SBpaper.tex`, lines 689–691). -/
def succTerm : PTerm :=
  .lam .term natType (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) (.cvar 0))
    (.app (.tvar 0) (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0))))))
theorem succTerm_def : succTerm = .lam .term natType (.lam .ctor .star (.lam .term (.cvar 0)
      (.lam .term (arr (.cvar 0) (.cvar 0))
        (.app (.tvar 0) (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0)))))) := rfl
@[simp, grind =] theorem ren_natType (ft fc : ℕ → ℕ) : natType.ren ft fc = natType := rfl
@[simp, grind =] theorem shiftT1_natType : natType.shiftT1 = natType := rfl
@[simp, grind =] theorem shiftC1_natType : natType.shiftC1 = natType := rfl
@[simp, grind =] theorem subst_natType (σt σc : ℕ → PTerm) : natType.subst σt σc = natType := rfl
@[simp, grind =] theorem substT0_natType (a : PTerm) : PTerm.substT0 a natType = natType := rfl
@[simp, grind =] theorem substC0_natType (P : PTerm) : PTerm.substC0 P natType = natType := rfl
@[simp, grind =] theorem ren_zeroTerm (ft fc : ℕ → ℕ) : zeroTerm.ren ft fc = zeroTerm := rfl
@[simp, grind =] theorem shiftT1_zeroTerm : zeroTerm.shiftT1 = zeroTerm := rfl
@[simp, grind =] theorem shiftC1_zeroTerm : zeroTerm.shiftC1 = zeroTerm := rfl
@[simp, grind =] theorem subst_zeroTerm (σt σc : ℕ → PTerm) : zeroTerm.subst σt σc = zeroTerm := rfl
@[simp, grind =] theorem substT0_zeroTerm (a : PTerm) : PTerm.substT0 a zeroTerm = zeroTerm := rfl
@[simp, grind =] theorem ren_succTerm (ft fc : ℕ → ℕ) : succTerm.ren ft fc = succTerm := rfl
@[simp, grind =] theorem shiftT1_succTerm : succTerm.shiftT1 = succTerm := rfl
@[simp, grind =] theorem shiftC1_succTerm : succTerm.shiftC1 = succTerm := rfl
@[simp, grind =] theorem subst_succTerm (σt σc : ℕ → PTerm) : succTerm.subst σt σc = succTerm := rfl
@[simp, grind =] theorem substT0_succTerm (a : PTerm) : PTerm.substT0 a succTerm = succTerm := rfl
/-- Closed typing $\vdash \mathsf{nat} : \star$. -/
theorem hasType_natType : HasType [] natType .star :=
  have hc0 : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax
  .piCT .ax (.arrTT hc0 (.arrTT (.arrTT hc0 hc0) hc0))
/-- In any well-formed context, $\Gamma \vdash \mathsf{nat} : \star$. -/
theorem WfCtx.hasType_natType {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ natType .star :=
  hΓ.hasType_of_nil LambdaP2.hasType_natType
/-- Closed typing $\vdash \mathsf{zero} : \mathsf{nat}$. -/
theorem hasType_zeroTerm : HasType [] zeroTerm natType := by
  have hc0 : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax
  have hc0_1 : HasType [(.term, .cvar 0), (.ctor, .star)] (.cvar 0) .star := .weakTerm hc0 hc0
  exact .lamCtor hasType_natType isSort_star (.lam_arrTT hc0 (.arrTT (.arrTT hc0 hc0) hc0)
    (.lam_arrTT (.arrTT hc0_1 hc0_1) hc0_1 (.weakTerm (.varTerm hc0) (.arrTT hc0_1 hc0_1))))
/-- In any well-formed context, $\Gamma \vdash \mathsf{zero} : \mathsf{nat}$. -/
theorem WfCtx.hasType_zeroTerm {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ zeroTerm natType :=
  hΓ.hasType_of_nil LambdaP2.hasType_zeroTerm
/-- Closed typing $\vdash \mathsf{succ} : \mathsf{nat} \to \mathsf{nat}$. -/
theorem hasType_succTerm : HasType [] succTerm (arr natType natType) := by
  let Γ₂ : Ctx := [(.ctor, .star), (.term, natType)]
  have hc0 : HasType Γ₂ (.cvar 0) .star := .varCtor (WfCtx.consTerm hasType_natType).hasType_star
  have hc0_3 : HasType ((.term, .cvar 0) :: Γ₂) (.cvar 0) .star := .weakTerm hc0 hc0
  have hF3 : HasType ((.term, .cvar 0) :: Γ₂) (arr (.cvar 0) (.cvar 0)) .star := .arrTT hc0_3 hc0_3
  have hΓ₄ : WfCtx ((.term, arr (.cvar 0) (.cvar 0)) :: (.term, .cvar 0) :: Γ₂) := .consTerm hF3
  have hnα : HasType ((.term, arr (.cvar 0) (.cvar 0)) :: (.term, .cvar 0) :: Γ₂)
      (.app (.tvar 2) (.cvar 0)) (arr (.cvar 0) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 0))) :=
    HasType.appCtor (.var_lookupTerm (n := 2) hΓ₄ rfl) (.var_lookupCtor (n := 0) hΓ₄ rfl)
  exact .lam_arrTT hasType_natType hasType_natType (.lamCtor
    (.weakTerm hasType_natType hasType_natType) isSort_star
    (.lam_arrTT hc0 (.arrTT (.arrTT hc0 hc0) hc0) (.lam_arrTT hF3 hc0_3
      (HasType.app_arr (.var_lookupTerm (n := 0) hΓ₄ rfl)
        (HasType.app_arr (HasType.app_arr hnα (.var_lookupTerm (n := 1) hΓ₄ rfl))
          (.var_lookupTerm (n := 0) hΓ₄ rfl))))))
/-- In any well-formed context, $\Gamma \vdash \mathsf{succ} : \mathsf{nat} \to \mathsf{nat}$. -/
theorem WfCtx.hasType_succTerm {Γ : Ctx} (hΓ : WfCtx Γ) :
    HasType Γ succTerm (arr natType natType) := hΓ.hasType_of_nil LambdaP2.hasType_succTerm
/-- General second-order induction formula for a triple $(N, z, s)$:
$\Pi P : N \to \star.\, P\ z \to (\Pi y : N.\, P\ y \to P\ (s\ y)) \to \Pi x : N.\, P\ x$
(`SBpaper.tex`, lines 694–695). -/
def indNatFor (N z s : PTerm) : PTerm := .pi .ctor (arr N .star) (arr (.app (.cvar 0) z.shiftC1)
    (arr (.pi .term N.shiftC1
        (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app s.shiftC1.shiftT1 (.tvar 0)))))
      (.pi .term N.shiftC1 (.app (.cvar 0) (.tvar 0)))))
theorem indNatFor_def (N z s : PTerm) :
    indNatFor N z s = .pi .ctor (arr N .star) (arr (.app (.cvar 0) z.shiftC1)
      (arr (.pi .term N.shiftC1
          (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app s.shiftC1.shiftT1 (.tvar 0)))))
        (.pi .term N.shiftC1 (.app (.cvar 0) (.tvar 0))))) := rfl
/-- Induction principle $\mathsf{ind}_{\mathsf{nat}}$ for Church numerals (`SBpaper.tex`, line 694).
-/
def indNatType : PTerm := indNatFor natType zeroTerm succTerm
theorem indNatType_def : indNatType = indNatFor natType zeroTerm succTerm := rfl
/-- Formation of `indNatFor N z s : ⋆` when $\Gamma \vdash N : \star$, $z : N$, $s : N \to N$. -/
theorem hasType_indNatFor {Γ : Ctx} {N z s : PTerm}
    (hN : HasType Γ N .star) (hz : HasType Γ z N) (hs : HasType Γ s (arr N N)) :
    HasType Γ (indNatFor N z s) .star := by
  have hk : HasType Γ (arr N .star) .box := .arrTK hN hN.wfCtx.hasType_star
  have hP : HasType ((.ctor, arr N .star) :: Γ) (.cvar 0) (arr N.shiftC1 .star) := by
    simpa only [shiftC1_arr, shiftC1_star] using HasType.varCtor hk
  have hN1 : HasType ((.ctor, arr N .star) :: Γ) N.shiftC1 .star := .weakCtor hN hk
  have hP2 : HasType ((.term, N.shiftC1) :: (.ctor, arr N .star) :: Γ) (.cvar 0)
      (arr N.shiftC1.shiftT1 .star) := by
    simpa only [shiftT1_cvar, shiftT1_arr, shiftT1_star] using HasType.weakTerm hP hN1
  have hs2 : HasType ((.term, N.shiftC1) :: (.ctor, arr N .star) :: Γ) s.shiftC1.shiftT1
      (arr N.shiftC1.shiftT1 N.shiftC1.shiftT1) := by
    simpa only [shiftC1_arr, shiftT1_arr] using HasType.weakTerm (.weakCtor hs hk) hN1
  have hPy : HasType ((.term, N.shiftC1) :: (.ctor, arr N .star) :: Γ) (.app (.cvar 0) (.tvar 0))
      .star := HasType.app_arr hP2 (.varTerm hN1)
  exact .piCT hk (.arrTT (HasType.app_arr hP (.weakCtor hz hk))
    (.arrTT (.piTT hN1 (.arrTT hPy (HasType.app_arr hP2 (HasType.app_arr hs2 (.varTerm hN1)))))
      (.piTT hN1 hPy)))
/-- Closed typing $\vdash \mathsf{ind}_{\mathsf{nat}} : \star$. -/
theorem hasType_indNatType : HasType [] indNatType .star :=
  hasType_indNatFor hasType_natType hasType_zeroTerm hasType_succTerm
/-- Church boolean type $\mathsf{bool} := \Pi \alpha : \star.\, \alpha \to \alpha \to \alpha$
(Example 2.3(2), `SBpaper.tex`, lines 696–697). -/
def boolType : PTerm := .pi .ctor .star (arr (.cvar 0) (arr (.cvar 0) (.cvar 0)))
theorem boolType_def : boolType = .pi .ctor .star (arr (.cvar 0) (arr (.cvar 0) (.cvar 0))) := rfl
/-- Boolean `true` $:= \lambda \alpha : \star.\, \lambda x, y : \alpha.\, x$
(`SBpaper.tex`, line 699). -/
def trueTerm : PTerm := .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 1)))
theorem trueTerm_def :
    trueTerm = .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 1))) := rfl
/-- Boolean `false` $:= \lambda \alpha : \star.\, \lambda x, y : \alpha.\, y$
(`SBpaper.tex`, line 700). -/
def falseTerm : PTerm := .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 0)))
theorem falseTerm_def :
    falseTerm = .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 0))) := rfl
/-- Boolean negation $\mathsf{neg} := \lambda b : \mathsf{bool}.\, b\ \mathsf{bool}\ \mathsf{false}\
\mathsf{true}$ (`SBpaper.tex`, lines 1264–1265). -/
def negTerm : PTerm :=
  .lam .term boolType (.app (.app (.app (.tvar 0) boolType) falseTerm) trueTerm)
theorem negTerm_def :
    negTerm = .lam .term boolType (.app (.app (.app (.tvar 0) boolType) falseTerm) trueTerm) := rfl
/-- Boolean induction principle $\mathsf{ind}_{\mathsf{bool}}$ (`SBpaper.tex`, lines 703–705). -/
def indBoolType : PTerm := .pi .ctor (arr boolType .star) (arr (.app (.cvar 0) trueTerm)
    (arr (.app (.cvar 0) falseTerm) (.pi .term boolType (.app (.cvar 0) (.tvar 0)))))
theorem indBoolType_def :
    indBoolType = .pi .ctor (arr boolType .star) (arr (.app (.cvar 0) trueTerm)
      (arr (.app (.cvar 0) falseTerm) (.pi .term boolType (.app (.cvar 0) (.tvar 0))))) := rfl
@[simp, grind =] theorem ren_boolType (ft fc : ℕ → ℕ) : boolType.ren ft fc = boolType := rfl
@[simp, grind =] theorem shiftT1_boolType : boolType.shiftT1 = boolType := rfl
@[simp, grind =] theorem shiftC1_boolType : boolType.shiftC1 = boolType := rfl
@[simp, grind =] theorem subst_boolType (σt σc : ℕ → PTerm) : boolType.subst σt σc = boolType := rfl
@[simp, grind =] theorem substT0_boolType (a : PTerm) : PTerm.substT0 a boolType = boolType := rfl
@[simp, grind =] theorem substC0_boolType (P : PTerm) : PTerm.substC0 P boolType = boolType := rfl
@[simp, grind =] theorem ren_trueTerm (ft fc : ℕ → ℕ) : trueTerm.ren ft fc = trueTerm := rfl
@[simp, grind =] theorem shiftT1_trueTerm : trueTerm.shiftT1 = trueTerm := rfl
@[simp, grind =] theorem shiftC1_trueTerm : trueTerm.shiftC1 = trueTerm := rfl
@[simp, grind =] theorem subst_trueTerm (σt σc : ℕ → PTerm) : trueTerm.subst σt σc = trueTerm := rfl
@[simp, grind =] theorem substT0_trueTerm (a : PTerm) : PTerm.substT0 a trueTerm = trueTerm := rfl
@[simp, grind =] theorem substC0_trueTerm (P : PTerm) : PTerm.substC0 P trueTerm = trueTerm := rfl
@[simp, grind =] theorem ren_falseTerm (ft fc : ℕ → ℕ) : falseTerm.ren ft fc = falseTerm := rfl
@[simp, grind =] theorem shiftT1_falseTerm : falseTerm.shiftT1 = falseTerm := rfl
@[simp, grind =] theorem shiftC1_falseTerm : falseTerm.shiftC1 = falseTerm := rfl
@[simp, grind =]
theorem subst_falseTerm (σt σc : ℕ → PTerm) : falseTerm.subst σt σc = falseTerm := rfl
@[simp, grind =]
theorem substT0_falseTerm (a : PTerm) : PTerm.substT0 a falseTerm = falseTerm := rfl
@[simp, grind =]
theorem substC0_falseTerm (P : PTerm) : PTerm.substC0 P falseTerm = falseTerm := rfl
@[simp, grind =] theorem ren_negTerm (ft fc : ℕ → ℕ) : negTerm.ren ft fc = negTerm := rfl
@[simp, grind =] theorem shiftT1_negTerm : negTerm.shiftT1 = negTerm := rfl
@[simp, grind =] theorem shiftC1_negTerm : negTerm.shiftC1 = negTerm := rfl
@[simp, grind =] theorem subst_negTerm (σt σc : ℕ → PTerm) : negTerm.subst σt σc = negTerm := rfl
@[simp, grind =] theorem substT0_negTerm (a : PTerm) : PTerm.substT0 a negTerm = negTerm := rfl
@[simp, grind =] theorem substC0_negTerm (P : PTerm) : PTerm.substC0 P negTerm = negTerm := rfl
/-- Closed typing $\vdash \mathsf{bool} : \star$. -/
theorem hasType_boolType : HasType [] boolType .star :=
  have hc0 : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax
  .piCT .ax (.arrTT hc0 (.arrTT hc0 hc0))
/-- In any well-formed context, $\Gamma \vdash \mathsf{bool} : \star$. -/
theorem WfCtx.hasType_boolType {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ boolType .star :=
  hΓ.hasType_of_nil LambdaP2.hasType_boolType
/-- Closed typing $\vdash \mathsf{true} : \mathsf{bool}$. -/
theorem hasType_trueTerm : HasType [] trueTerm boolType := by
  have hc0 : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax
  have hc0_1 : HasType [(.term, .cvar 0), (.ctor, .star)] (.cvar 0) .star := .weakTerm hc0 hc0
  exact .lamCtor hasType_boolType isSort_star
    (.lam_arrTT hc0 (.arrTT hc0 hc0) (.lam_arrTT hc0_1 hc0_1 (.weakTerm (.varTerm hc0) hc0_1)))
/-- In any well-formed context, $\Gamma \vdash \mathsf{true} : \mathsf{bool}$. -/
theorem WfCtx.hasType_trueTerm {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ trueTerm boolType :=
  hΓ.hasType_of_nil LambdaP2.hasType_trueTerm
/-- Closed typing $\vdash \mathsf{false} : \mathsf{bool}$. -/
theorem hasType_falseTerm : HasType [] falseTerm boolType := by
  have hc0 : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax
  have hc0_1 : HasType [(.term, .cvar 0), (.ctor, .star)] (.cvar 0) .star := .weakTerm hc0 hc0
  exact .lamCtor hasType_boolType isSort_star
    (.lam_arrTT hc0 (.arrTT hc0 hc0) (.lam_arrTT hc0_1 hc0_1 (.varTerm hc0_1)))
/-- In any well-formed context, $\Gamma \vdash \mathsf{false} : \mathsf{bool}$. -/
theorem WfCtx.hasType_falseTerm {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ falseTerm boolType :=
  hΓ.hasType_of_nil LambdaP2.hasType_falseTerm
/-- Closed typing $\vdash \mathsf{neg} : \mathsf{bool} \to \mathsf{bool}$. -/
theorem hasType_negTerm : HasType [] negTerm (arr boolType boolType) := by
  have hΓ₁ : WfCtx [(.term, boolType)] := .consTerm hasType_boolType
  have hbB : HasType [(.term, boolType)] (.app (.tvar 0) boolType)
      (arr boolType (arr boolType boolType)) :=
    HasType.appCtor (.varTerm hasType_boolType) hΓ₁.hasType_boolType
  exact .lam_arrTT hasType_boolType hasType_boolType
    (HasType.app_arr (HasType.app_arr hbB hΓ₁.hasType_falseTerm) hΓ₁.hasType_trueTerm)
/-- In any well-formed context, $\Gamma \vdash \mathsf{neg} : \mathsf{bool} \to \mathsf{bool}$. -/
theorem WfCtx.hasType_negTerm {Γ : Ctx} (hΓ : WfCtx Γ) :
    HasType Γ negTerm (arr boolType boolType) := hΓ.hasType_of_nil LambdaP2.hasType_negTerm
/-- Closed typing $\vdash \mathsf{ind}_{\mathsf{bool}} : \star$. -/
theorem hasType_indBoolType : HasType [] indBoolType .star := by
  have hk : HasType [] (arr boolType .star) .box := .arrTK hasType_boolType .ax
  have hΓ₁ : WfCtx [(.ctor, arr boolType .star)] := .consCtor hk
  have hP : HasType [(.ctor, arr boolType .star)] (.cvar 0) (arr boolType .star) := .varCtor hk
  exact .piCT hk (.arrTT (HasType.app_arr hP hΓ₁.hasType_trueTerm)
    (.arrTT (HasType.app_arr hP hΓ₁.hasType_falseTerm) (.piTT hΓ₁.hasType_boolType
      (HasType.app_arr (.weakTerm hP hΓ₁.hasType_boolType) (.varTerm hΓ₁.hasType_boolType)))))
/-- $\beta$-reduction $\mathsf{true}\ \tau\ a\ b =_\beta a$. -/
theorem betaConv_app_trueTerm (τ a b : PTerm) : BetaConv (.app (.app (.app trueTerm τ) a) b) a := by
  have h0 : BetaConv (.app (.app (.app trueTerm (.cvar 0)) (.tvar 0)) (.tvar 1)) (.tvar 0) :=
    stepApp1 (stepApp1 (stepC (.refl _)) (stepT (.refl _))) (stepT (.refl _))
  exact h0.subst (σt := fun | 0 => a | _ => b) (σc := fun _ ↦ τ) (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- $\beta$-reduction $\mathsf{false}\ \tau\ a\ b =_\beta b$. -/
theorem betaConv_app_falseTerm (τ a b : PTerm) :
    BetaConv (.app (.app (.app falseTerm τ) a) b) b := by
  have h0 : BetaConv (.app (.app (.app falseTerm (.cvar 0)) (.tvar 0)) (.tvar 1)) (.tvar 1) :=
    stepApp1 (stepApp1 (stepC (.refl _)) (stepT (.refl _))) (stepT (.refl _))
  exact h0.subst (σt := fun | 0 => a | _ => b) (σc := fun _ ↦ τ) (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- $\beta$-conversion $\mathsf{neg}\ \mathsf{true} =_\beta \mathsf{false}$ (`SBpaper.tex`, 1266).
-/
theorem betaConv_app_negTerm_trueTerm : BetaConv (.app negTerm trueTerm) falseTerm :=
  stepT (betaConv_app_trueTerm boolType falseTerm trueTerm)
/-- $\beta$-conversion $\mathsf{neg}\ \mathsf{false} =_\beta \mathsf{true}$ (`SBpaper.tex`, 1267).
-/
theorem betaConv_app_negTerm_falseTerm : BetaConv (.app negTerm falseTerm) trueTerm :=
  stepT (betaConv_app_falseTerm boolType falseTerm trueTerm)
/-- $\beta$-conversion $\mathsf{neg}\ (\mathsf{neg}\ \mathsf{true}) =_\beta \mathsf{true}$. -/
theorem betaConv_app_negTerm_app_negTerm_trueTerm :
    BetaConv (.app negTerm (.app negTerm trueTerm)) trueTerm :=
  (BetaConv.app (.refl negTerm) betaConv_app_negTerm_trueTerm).trans betaConv_app_negTerm_falseTerm
/-- $\beta$-conversion $\mathsf{neg}\ (\mathsf{neg}\ \mathsf{false}) =_\beta \mathsf{false}$. -/
theorem betaConv_app_negTerm_app_negTerm_falseTerm :
    BetaConv (.app negTerm (.app negTerm falseTerm)) falseTerm :=
  (BetaConv.app (.refl negTerm) betaConv_app_negTerm_falseTerm).trans betaConv_app_negTerm_trueTerm
/-- Leibniz equality $t =_\sigma q := \Pi P : \sigma \to \star.\, P\ t \to P\ q$
(Example 2.3(3), `SBpaper.tex`, lines 708–709). -/
def leibnizEq (σ t q : PTerm) : PTerm :=
  .pi .ctor (arr σ .star) (arr (.app (.cvar 0) t.shiftC1) (.app (.cvar 0) q.shiftC1))
theorem leibnizEq_def (σ t q : PTerm) : leibnizEq σ t q =
      .pi .ctor (arr σ .star) (arr (.app (.cvar 0) t.shiftC1) (.app (.cvar 0) q.shiftC1)) := rfl
@[simp, grind =] theorem ren_leibnizEq (ft fc : ℕ → ℕ) (σ t q : PTerm) :
    (leibnizEq σ t q).ren ft fc = leibnizEq (σ.ren ft fc) (t.ren ft fc) (q.ren ft fc) := by
  simp only [leibnizEq_def, ren_pi_ctor, ren_arr, ren_star, ren_app, ren_cvar, liftRen_zero,
    shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_leibnizEq (σ t q : PTerm) :
    (leibnizEq σ t q).shiftT1 = leibnizEq σ.shiftT1 t.shiftT1 q.shiftT1 :=
  ren_leibnizEq Nat.succ id σ t q
@[simp, grind =] theorem shiftC1_leibnizEq (σ t q : PTerm) :
    (leibnizEq σ t q).shiftC1 = leibnizEq σ.shiftC1 t.shiftC1 q.shiftC1 :=
  ren_leibnizEq id Nat.succ σ t q
@[simp, grind =] theorem subst_leibnizEq (σt σc : ℕ → PTerm) (σ t q : PTerm) :
    (leibnizEq σ t q).subst σt σc =
      leibnizEq (σ.subst σt σc) (t.subst σt σc) (q.subst σt σc) := by
  simp only [leibnizEq_def, subst_pi_ctor, subst_arr, subst_star, subst_app, subst_cvar,
    liftSubstC_zero, shiftC1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substT0_leibnizEq (a σ t q : PTerm) : PTerm.substT0 a (leibnizEq σ t q) =
      leibnizEq (PTerm.substT0 a σ) (PTerm.substT0 a t) (PTerm.substT0 a q) := by
  rw [substT0_def, subst_leibnizEq, ← substT0_def, ← substT0_def, ← substT0_def]
@[simp, grind =] theorem substC0_leibnizEq (P σ t q : PTerm) : PTerm.substC0 P (leibnizEq σ t q) =
      leibnizEq (PTerm.substC0 P σ) (PTerm.substC0 P t) (PTerm.substC0 P q) := by
  rw [substC0_def, subst_leibnizEq, ← substC0_def, ← substC0_def, ← substC0_def]
/-- Congruence of `BetaConv` for `leibnizEq`. -/
theorem BetaConv.leibnizEq {σ σ' t t' q q' : PTerm}
    (hσ : BetaConv σ σ') (ht : BetaConv t t') (hq : BetaConv q q') :
    BetaConv (LambdaP2.leibnizEq σ t q) (LambdaP2.leibnizEq σ' t' q') := .pi (.arr hσ (.refl .star))
    (.arr (.app (.refl (.cvar 0)) ht.shiftC1) (.app (.refl (.cvar 0)) hq.shiftC1))
/-- Formation of Leibniz equality: $\Gamma \vdash t =_\sigma q : \star$. -/
theorem hasType_leibnizEq {Γ : Ctx} {σ t q : PTerm}
    (hσ : HasType Γ σ .star) (ht : HasType Γ t σ) (hq : HasType Γ q σ) :
    HasType Γ (leibnizEq σ t q) .star := by
  have hk : HasType Γ (arr σ .star) .box := .arrTK hσ hσ.wfCtx.hasType_star
  have hP : HasType ((.ctor, arr σ .star) :: Γ) (.cvar 0) (arr σ.shiftC1 .star) := by
    simpa only [shiftC1_arr, shiftC1_star] using HasType.varCtor hk
  exact .piCT hk (.arrTT (HasType.app_arr hP (.weakCtor ht hk))
    (HasType.app_arr hP (.weakCtor hq hk)))
/-- Reflexivity witness $\mathsf{leibnizRefl}\ \sigma\ t := \lambda P : \sigma \to \star.\,
\lambda h : P\ t.\, h$. -/
def leibnizRefl (σ t : PTerm) : PTerm :=
  .lam .ctor (arr σ .star) (.lam .term (.app (.cvar 0) t.shiftC1) (.tvar 0))
theorem leibnizRefl_def (σ t : PTerm) : leibnizRefl σ t =
      .lam .ctor (arr σ .star) (.lam .term (.app (.cvar 0) t.shiftC1) (.tvar 0)) := rfl
/-- Reflexivity of Leibniz equality: $\Gamma \vdash \mathsf{leibnizRefl}\ \sigma\ t : t =_\sigma t$.
-/
theorem hasType_leibnizRefl {Γ : Ctx} {σ t : PTerm} (hσ : HasType Γ σ .star) (ht : HasType Γ t σ) :
    HasType Γ (leibnizRefl σ t) (leibnizEq σ t t) := by
  have hk : HasType Γ (arr σ .star) .box := .arrTK hσ hσ.wfCtx.hasType_star
  have hP : HasType ((.ctor, arr σ .star) :: Γ) (.cvar 0) (arr σ.shiftC1 .star) := by
    simpa only [shiftC1_arr, shiftC1_star] using HasType.varCtor hk
  have hPt : HasType ((.ctor, arr σ .star) :: Γ) (.app (.cvar 0) t.shiftC1) .star :=
    HasType.app_arr hP (.weakCtor ht hk)
  exact .lamCtor (hasType_leibnizEq hσ ht ht) isSort_star (.lam_arrTT hPt hPt (.varTerm hPt))
/-- Any $\beta$-conversion $t =_\beta q$ between terms of type $\sigma$ yields $t =_\sigma q$. -/
theorem leibnizOfBetaConv {Γ : Ctx} {σ t q : PTerm}
    (hσ : HasType Γ σ .star) (ht : HasType Γ t σ) (hq : HasType Γ q σ) (hconv : BetaConv t q) :
    HasType Γ (leibnizRefl σ t) (leibnizEq σ t q) :=
  .conv (hasType_leibnizRefl hσ ht) (hasType_leibnizEq hσ ht hq) isSort_star
    (.leibnizEq (.refl σ) (.refl t) hconv)
/-- Symmetry proof term for Leibniz equality. -/
def leibnizSymm (σ t p : PTerm) : PTerm :=
  .app (.app p (.lam .term σ (leibnizEq σ.shiftT1 (.tvar 0) t.shiftT1))) (leibnizRefl σ t)
theorem leibnizSymm_def (σ t p : PTerm) : leibnizSymm σ t p =
      .app (.app p (.lam .term σ (leibnizEq σ.shiftT1 (.tvar 0) t.shiftT1)))
        (leibnizRefl σ t) := rfl
/-- Typing of `leibnizSymm`: from $p : t =_\sigma q$ derive $q =_\sigma t$. -/
theorem hasType_leibnizSymm {Γ : Ctx} {σ t q p : PTerm}
    (hσ : HasType Γ σ .star) (ht : HasType Γ t σ) (hq : HasType Γ q σ)
    (hp : HasType Γ p (leibnizEq σ t q)) : HasType Γ (leibnizSymm σ t p) (leibnizEq σ q t) := by
  let P : PTerm := .lam .term σ (leibnizEq σ.shiftT1 (.tvar 0) t.shiftT1)
  have hP : HasType Γ P (arr σ .star) := .lam_arrTK hσ hσ.wfCtx.hasType_star
    (by simpa only [shiftT1_star] using
      hasType_leibnizEq (.weakTerm hσ hσ) (.varTerm hσ) (.weakTerm ht hσ))
  have hpP : HasType Γ (.app p P) (arr (.app P t) (.app P q)) := by
    simpa only [leibnizEq_def, substC0_arr, substC0_app, substC0_cvar_zero, substC0_shiftC1] using
      HasType.appCtor hp hP
  have hrefl' : HasType Γ (leibnizRefl σ t) (.app P t) := .conv (hasType_leibnizRefl hσ ht)
    (HasType.app_arr hP ht) isSort_star
    ((betaTerm_eq (by simp only [substT0_leibnizEq, substT0_shiftT1, substT0_tvar_zero])).symm)
  exact .conv (HasType.app_arr hpP hrefl') (hasType_leibnizEq hσ hq ht) isSort_star
    (betaTerm_eq (by simp only [substT0_leibnizEq, substT0_shiftT1, substT0_tvar_zero]))
/-- Transitivity proof term for Leibniz equality. -/
def leibnizTrans (σ t p₁ p₂ : PTerm) : PTerm :=
  .lam .ctor (arr σ .star) (.lam .term (.app (.cvar 0) t.shiftC1)
    (.app (.app p₂.shiftC1.shiftT1 (.cvar 0)) (.app (.app p₁.shiftC1.shiftT1 (.cvar 0)) (.tvar 0))))
theorem leibnizTrans_def (σ t p₁ p₂ : PTerm) :
    leibnizTrans σ t p₁ p₂ = .lam .ctor (arr σ .star) (.lam .term (.app (.cvar 0) t.shiftC1)
      (.app (.app p₂.shiftC1.shiftT1 (.cvar 0))
        (.app (.app p₁.shiftC1.shiftT1 (.cvar 0)) (.tvar 0)))) := rfl
/-- Typing of `leibnizTrans`: from $p_1 : t =_\sigma q$ and $p_2 : q =_\sigma r$ derive
$t =_\sigma r$. -/
theorem hasType_leibnizTrans {Γ : Ctx} {σ t q r p₁ p₂ : PTerm}
    (hσ : HasType Γ σ .star) (ht : HasType Γ t σ) (hr : HasType Γ r σ)
    (hp₁ : HasType Γ p₁ (leibnizEq σ t q)) (hp₂ : HasType Γ p₂ (leibnizEq σ q r)) :
    HasType Γ (leibnizTrans σ t p₁ p₂) (leibnizEq σ t r) := by
  have hk : HasType Γ (arr σ .star) .box := .arrTK hσ hσ.wfCtx.hasType_star
  let Γ₁ : Ctx := (.ctor, arr σ .star) :: Γ
  have hP : HasType Γ₁ (.cvar 0) (arr σ.shiftC1 .star) := by
    simpa only [shiftC1_arr, shiftC1_star] using HasType.varCtor hk
  have hPt : HasType Γ₁ (.app (.cvar 0) t.shiftC1) .star := HasType.app_arr hP (.weakCtor ht hk)
  have hPr : HasType Γ₁ (.app (.cvar 0) r.shiftC1) .star := HasType.app_arr hP (.weakCtor hr hk)
  let Γ₂ : Ctx := (.term, .app (.cvar 0) t.shiftC1) :: Γ₁
  have hP2 : HasType Γ₂ (.cvar 0) (arr σ.shiftC1.shiftT1 .star) := by
    simpa only [shiftT1_cvar, shiftT1_arr, shiftT1_star] using HasType.weakTerm hP hPt
  have hp₁P : HasType Γ₂ (.app p₁.shiftC1.shiftT1 (.cvar 0))
      (arr (.app (.cvar 0) t.shiftC1.shiftT1) (.app (.cvar 0) q.shiftC1.shiftT1)) := by
    have hp₁' : HasType Γ₂ p₁.shiftC1.shiftT1
        (leibnizEq σ.shiftC1.shiftT1 t.shiftC1.shiftT1 q.shiftC1.shiftT1) := by
      simpa only [shiftC1_leibnizEq, shiftT1_leibnizEq] using
        HasType.weakTerm (.weakCtor hp₁ hk) hPt
    simpa only [leibnizEq_def, substC0_arr, substC0_app, substC0_cvar_zero, substC0_shiftC1] using
      HasType.appCtor hp₁' hP2
  have hp₂P : HasType Γ₂ (.app p₂.shiftC1.shiftT1 (.cvar 0))
      (arr (.app (.cvar 0) q.shiftC1.shiftT1) (.app (.cvar 0) r.shiftC1.shiftT1)) := by
    have hp₂' : HasType Γ₂ p₂.shiftC1.shiftT1
        (leibnizEq σ.shiftC1.shiftT1 q.shiftC1.shiftT1 r.shiftC1.shiftT1) := by
      simpa only [shiftC1_leibnizEq, shiftT1_leibnizEq] using
        HasType.weakTerm (.weakCtor hp₂ hk) hPt
    simpa only [leibnizEq_def, substC0_arr, substC0_app, substC0_cvar_zero, substC0_shiftC1] using
      HasType.appCtor hp₂' hP2
  have hh : HasType Γ₂ (.tvar 0) (.app (.cvar 0) t.shiftC1.shiftT1) := by
    simpa only [shiftT1_app, shiftT1_cvar] using HasType.varTerm hPt
  exact .lamCtor (hasType_leibnizEq hσ ht hr) isSort_star (.lam_arrTT hPt hPr
    (by simpa only [shiftT1_app, shiftT1_cvar] using hp₂P.app_arr (hp₁P.app_arr hh)))
/-- Congruence proof term for Leibniz equality under $f : \sigma \to \tau$. -/
def leibnizCongr (σ τ f t p : PTerm) : PTerm :=
  .lam .ctor (arr τ .star) (.lam .term (.app (.cvar 0) (.app f.shiftC1 t.shiftC1))
    (.app (.app p.shiftC1.shiftT1 (.lam .term σ.shiftC1.shiftT1
      (.app (.cvar 0) (.app f.shiftC1.shiftT1.shiftT1 (.tvar 0))))) (.tvar 0)))
theorem leibnizCongr_def (σ τ f t p : PTerm) : leibnizCongr σ τ f t p =
      .lam .ctor (arr τ .star) (.lam .term (.app (.cvar 0) (.app f.shiftC1 t.shiftC1))
        (.app (.app p.shiftC1.shiftT1 (.lam .term σ.shiftC1.shiftT1
          (.app (.cvar 0) (.app f.shiftC1.shiftT1.shiftT1 (.tvar 0))))) (.tvar 0))) := rfl
/-- Typing of `leibnizCongr`: from $f : \sigma \to \tau$ and $p : t =_\sigma q$ derive
$f\ t =_\tau f\ q$. -/
theorem hasType_leibnizCongr {Γ : Ctx} {σ τ f t q p : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) (hf : HasType Γ f (arr σ τ))
    (ht : HasType Γ t σ) (hq : HasType Γ q σ) (hp : HasType Γ p (leibnizEq σ t q)) :
    HasType Γ (leibnizCongr σ τ f t p) (leibnizEq τ (.app f t) (.app f q)) := by
  have hft : HasType Γ (.app f t) τ := HasType.app_arr hf ht
  have hfq : HasType Γ (.app f q) τ := HasType.app_arr hf hq
  have hk : HasType Γ (arr τ .star) .box := .arrTK hτ hτ.wfCtx.hasType_star
  let Γ₁ : Ctx := (.ctor, arr τ .star) :: Γ
  have hQ : HasType Γ₁ (.cvar 0) (arr τ.shiftC1 .star) := by
    simpa only [shiftC1_arr, shiftC1_star] using HasType.varCtor hk
  have hQft : HasType Γ₁ (.app (.cvar 0) (.app f.shiftC1 t.shiftC1)) .star :=
    HasType.app_arr hQ (by simpa only [shiftC1_app] using HasType.weakCtor hft hk)
  have hQfq : HasType Γ₁ (.app (.cvar 0) (.app f.shiftC1 q.shiftC1)) .star :=
    HasType.app_arr hQ (by simpa only [shiftC1_app] using HasType.weakCtor hfq hk)
  let Γ₂ : Ctx := (.term, .app (.cvar 0) (.app f.shiftC1 t.shiftC1)) :: Γ₁
  have hσ2 : HasType Γ₂ σ.shiftC1.shiftT1 .star := .weakTerm (.weakCtor hσ hk) hQft
  have hQ2 : HasType Γ₂ (.cvar 0) (arr τ.shiftC1.shiftT1 .star) := by
    simpa only [shiftT1_cvar, shiftT1_arr, shiftT1_star] using HasType.weakTerm hQ hQft
  have hf2 : HasType Γ₂ f.shiftC1.shiftT1 (arr σ.shiftC1.shiftT1 τ.shiftC1.shiftT1) := by
    simpa only [shiftC1_arr, shiftT1_arr] using HasType.weakTerm (.weakCtor hf hk) hQft
  let P : PTerm := .lam .term σ.shiftC1.shiftT1
    (.app (.cvar 0) (.app f.shiftC1.shiftT1.shiftT1 (.tvar 0)))
  have hP : HasType Γ₂ P (arr σ.shiftC1.shiftT1 .star) := by
    have hQ3 : HasType ((.term, σ.shiftC1.shiftT1) :: Γ₂) (.cvar 0)
        (arr τ.shiftC1.shiftT1.shiftT1 .star) := by
      simpa only [shiftT1_cvar, shiftT1_arr, shiftT1_star] using HasType.weakTerm hQ2 hσ2
    have hf3 : HasType ((.term, σ.shiftC1.shiftT1) :: Γ₂) f.shiftC1.shiftT1.shiftT1
        (arr σ.shiftC1.shiftT1.shiftT1 τ.shiftC1.shiftT1.shiftT1) := by
      simpa only [shiftT1_arr] using HasType.weakTerm hf2 hσ2
    exact .lam_arrTK hσ2 hσ2.wfCtx.hasType_star
      (by simpa only [shiftT1_star] using HasType.app_arr hQ3 (HasType.app_arr hf3 (.varTerm hσ2)))
  have hpP : HasType Γ₂ (.app p.shiftC1.shiftT1 P)
      (arr (.app P t.shiftC1.shiftT1) (.app P q.shiftC1.shiftT1)) := by
    have hp2 : HasType Γ₂ p.shiftC1.shiftT1
        (leibnizEq σ.shiftC1.shiftT1 t.shiftC1.shiftT1 q.shiftC1.shiftT1) := by
      simpa only [shiftC1_leibnizEq, shiftT1_leibnizEq] using
        HasType.weakTerm (.weakCtor hp hk) hQft
    simpa only [leibnizEq_def, substC0_arr, substC0_app, substC0_cvar_zero, substC0_shiftC1] using
      HasType.appCtor hp2 hP
  have hh0 : HasType Γ₂ (.tvar 0) (.app P t.shiftC1.shiftT1) :=
    .conv (by simpa only [shiftT1_app, shiftT1_cvar] using HasType.varTerm hQft)
      (HasType.app_arr hP (.weakTerm (.weakCtor ht hk) hQft)) isSort_star
      ((betaTerm_eq (by simp only [substT0_app, substT0_cvar, substT0_shiftT1,
        substT0_tvar_zero])).symm)
  have hQfq2 : HasType Γ₂ ((PTerm.app (.cvar 0) (.app f.shiftC1 q.shiftC1)).shiftT1) .star := by
    simpa only [shiftT1_star] using HasType.weakTerm hQfq hQft
  exact .lamCtor (hasType_leibnizEq hτ hft hfq) isSort_star (.lam_arrTT hQft hQfq
    (.conv (HasType.app_arr hpP hh0) hQfq2 isSort_star (by
      simpa only [shiftC1_app, shiftT1_app, shiftT1_cvar] using
        betaTerm_eq (U := σ.shiftC1.shiftT1) (a := q.shiftC1.shiftT1)
          (by simp only [substT0_app, substT0_cvar, substT0_shiftT1, substT0_tvar_zero]))))

end Example2_3

section RelativizedNat

/-- Dedekind/impredicative inductiveness predicate on Church numerals,
$\mathsf{Ind}\ x := \Pi P : \mathsf{nat} \to \star.\, P\ \mathsf{zero} \to
(\Pi y : \mathsf{nat}.\, P\ y \to P\ (\mathsf{succ}\ y)) \to P\ x$
(`SBpaper.tex`, lines 383–384). -/
def indPred (x : PTerm) : PTerm := .pi .ctor (arr natType .star) (arr (.app (.cvar 0) zeroTerm)
    (arr (.pi .term natType
        (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0)))))
      (.app (.cvar 0) x.shiftC1)))
theorem indPred_def (x : PTerm) :
    indPred x = .pi .ctor (arr natType .star) (arr (.app (.cvar 0) zeroTerm)
      (arr (.pi .term natType
          (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0)))))
        (.app (.cvar 0) x.shiftC1))) := rfl
@[simp, grind =] theorem ren_indPred (ft fc : ℕ → ℕ) (x : PTerm) :
    (indPred x).ren ft fc = indPred (x.ren ft fc) := by
  simp only [indPred_def, ren_pi_ctor, ren_arr, ren_natType, ren_star, ren_app, ren_cvar,
    liftRen_zero, ren_zeroTerm, ren_pi_term, ren_tvar, ren_succTerm, shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_indPred (x : PTerm) : (indPred x).shiftT1 = indPred x.shiftT1 :=
  ren_indPred Nat.succ id x
@[simp, grind =] theorem shiftC1_indPred (x : PTerm) : (indPred x).shiftC1 = indPred x.shiftC1 :=
  ren_indPred id Nat.succ x
@[simp, grind =] theorem subst_indPred (σt σc : ℕ → PTerm) (x : PTerm) :
    (indPred x).subst σt σc = indPred (x.subst σt σc) := by
  simp only [indPred_def, subst_pi_ctor, subst_arr, subst_natType, subst_star, subst_app,
    subst_cvar, liftSubstC_zero, subst_zeroTerm, subst_pi_term, subst_tvar, liftSubstT_zero,
    subst_succTerm, shiftT1_cvar, shiftC1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substT0_indPred (a x : PTerm) :
    PTerm.substT0 a (indPred x) = indPred (PTerm.substT0 a x) := by
  rw [substT0_def, subst_indPred, ← substT0_def]
/-- Formation of `indPred`: if $\Gamma \vdash x : \mathsf{nat}$, then
$\Gamma \vdash \mathsf{Ind}\ x : \star$. -/
theorem hasType_indPred {Γ : Ctx} {x : PTerm} (hx : HasType Γ x natType) :
    HasType Γ (indPred x) .star := by
  have hΓ := hx.wfCtx
  have hk : HasType Γ (arr natType .star) .box := .arrTK hΓ.hasType_natType hΓ.hasType_star
  let Γ₁ : Ctx := (.ctor, arr natType .star) :: Γ
  have hΓ₁ : WfCtx Γ₁ := .consCtor hk
  have hP : HasType Γ₁ (.cvar 0) (arr natType .star) := .varCtor hk
  have hN1 : HasType Γ₁ natType .star := hΓ₁.hasType_natType
  have hΓ₂ : WfCtx ((.term, natType) :: Γ₁) := .consTerm hN1
  have hP2 : HasType ((.term, natType) :: Γ₁) (.cvar 0) (arr natType .star) := .weakTerm hP hN1
  exact .piCT hk (.arrTT (HasType.app_arr hP hΓ₁.hasType_zeroTerm)
    (.arrTT (.piTT hN1 (.arrTT (HasType.app_arr hP2 (.varTerm hN1))
        (HasType.app_arr hP2 (HasType.app_arr hΓ₂.hasType_succTerm (.varTerm hN1)))))
      (HasType.app_arr hP (.weakCtor hx hk))))
/-- Impredicative dependent term-existential
$\exists x : \sigma.\, \tau := \Pi \alpha : \star.\, (\Pi x : \sigma.\, \tau \to \alpha) \to \alpha$
(`SBpaper.tex`, lines 389–390), where $\tau$ binds `tvar 0 : σ`. -/
def depExistsType (σ τ : PTerm) : PTerm :=
  .pi .ctor .star (arr (.pi .term σ.shiftC1 (arr τ.shiftC1 (.cvar 0))) (.cvar 0))
theorem depExistsType_def (σ τ : PTerm) : depExistsType σ τ =
      .pi .ctor .star (arr (.pi .term σ.shiftC1 (arr τ.shiftC1 (.cvar 0))) (.cvar 0)) := rfl
private lemma weakCtor_under_term {Γ : Ctx} {U W M T : PTerm}
    (h : HasType ((.term, U) :: Γ) M T) (hW : HasType Γ W .box) :
    HasType ((.term, U.shiftC1) :: (.ctor, W) :: Γ) M.shiftC1 T.shiftC1 := by
  have hU : HasType Γ U .star := by cases h.wfCtx with | consTerm hU₀ => exact hU₀
  have hren := h.ren (ft := id) (fc := Nat.succ) (.consTerm (.weakCtor hU hW)) (fun n V hlook ↦ by
      cases n with
      | zero =>
        simp only [lookupTerm_cons_term_zero, Option.some.injEq] at hlook; subst hlook
        simp only [id_eq, lookupTerm_cons_term_zero, shiftT1_def, shiftC1_def, ren_comp]; rfl
      | succ k =>
        simp only [lookupTerm_cons_term_succ, Option.map_eq_some_iff] at hlook
        rcases hlook with ⟨_, hk, rfl⟩
        simp only [id_eq, lookupTerm_cons_term_succ, lookupTerm_cons_ctor, hk, Option.map_some,
          shiftT1_def, shiftC1_def, ren_comp]; rfl)
    (fun n A hlook ↦ by
      simp only [lookupCtor_cons_term, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨_, hk, rfl⟩
      simp only [lookupCtor_cons_term, lookupCtor_cons_ctor_succ, hk, Option.map_some, shiftT1_def,
        shiftC1_def, ren_comp]; rfl)
  simpa only [shiftC1_def, liftRen_id] using hren
/-- Formation of `depExistsType`: if $\Gamma \vdash \sigma : \star$ and
$\Gamma, x : \sigma \vdash \tau : \star$, then $\Gamma \vdash \exists x : \sigma.\, \tau : \star$.
-/
theorem hasType_depExistsType {Γ : Ctx} {σ τ : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType ((.term, σ) :: Γ) τ .star) :
    HasType Γ (depExistsType σ τ) .star := by
  have hs := hσ.wfCtx.hasType_star
  exact .piCT hs (.arrTT (.piTT (.weakCtor hσ hs)
    (.arrTT (weakCtor_under_term hτ hs) (.weakTerm (.varCtor hs) (.weakCtor hσ hs)))) (.varCtor hs))
/-- Relativized natural-number type $N := \exists x : \mathsf{nat}.\, \mathsf{Ind}\ x$
(`SBpaper.tex`, lines 385–386). -/
def relNatType : PTerm := depExistsType natType (indPred (.tvar 0))
theorem relNatType_def : relNatType = depExistsType natType (indPred (.tvar 0)) := rfl
@[simp, grind =] theorem ren_relNatType (ft fc : ℕ → ℕ) : relNatType.ren ft fc = relNatType := rfl
@[simp, grind =] theorem shiftT1_relNatType : relNatType.shiftT1 = relNatType := rfl
@[simp, grind =] theorem shiftC1_relNatType : relNatType.shiftC1 = relNatType := rfl
@[simp, grind =]
theorem subst_relNatType (σt σc : ℕ → PTerm) : relNatType.subst σt σc = relNatType := rfl
/-- Closed typing $\vdash N : \star$ for $N = \mathsf{relNatType}$. -/
theorem hasType_relNatType : HasType [] relNatType .star :=
  hasType_depExistsType hasType_natType (hasType_indPred (.varTerm hasType_natType))
/-- In any well-formed context, $\Gamma \vdash N : \star$ for $N = \mathsf{relNatType}$. -/
theorem WfCtx.hasType_relNatType {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ relNatType .star :=
  hΓ.hasType_of_nil LambdaP2.hasType_relNatType
/-- Proof term $q_{\mathsf{zero}} : \mathsf{Ind}\ \mathsf{zero}$ (`SBpaper.tex`, line 401). -/
def qZeroTerm : PTerm := .lam .ctor (arr natType .star) (.lam .term (.app (.cvar 0) zeroTerm)
    (.lam .term (.pi .term natType
        (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0))))) (.tvar 1)))
theorem qZeroTerm_def :
    qZeroTerm = .lam .ctor (arr natType .star) (.lam .term (.app (.cvar 0) zeroTerm)
      (.lam .term (.pi .term natType
          (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0)))))
        (.tvar 1))) := rfl
/-- Closed typing $\vdash q_{\mathsf{zero}} : \mathsf{Ind}\ \mathsf{zero}$. -/
theorem hasType_qZeroTerm : HasType [] qZeroTerm (indPred zeroTerm) := by
  have hk : HasType [] (arr natType .star) .box := .arrTK hasType_natType .ax
  let Γ₁ : Ctx := [(.ctor, arr natType .star)]
  have hΓ₁ : WfCtx Γ₁ := .consCtor hk
  have hP : HasType Γ₁ (.cvar 0) (arr natType .star) := .varCtor hk
  have hPz : HasType Γ₁ (.app (.cvar 0) zeroTerm) .star := HasType.app_arr hP hΓ₁.hasType_zeroTerm
  have hN1 : HasType Γ₁ natType .star := hΓ₁.hasType_natType
  have hΓ₂ : WfCtx ((.term, natType) :: Γ₁) := .consTerm hN1
  have hStep : HasType Γ₁ (.pi .term natType
      (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0))))) .star :=
    .piTT hN1 (.arrTT (HasType.app_arr (.weakTerm hP hN1) (.varTerm hN1))
      (HasType.app_arr (.weakTerm hP hN1) (HasType.app_arr hΓ₂.hasType_succTerm (.varTerm hN1))))
  exact .lamCtor (hasType_indPred hasType_zeroTerm) isSort_star (.lam_arrTT hPz (.arrTT hStep hPz)
    (.lam_arrTT (.weakTerm hStep hPz) (.weakTerm hPz hPz)
      (.weakTerm (.varTerm hPz) (.weakTerm hStep hPz))))
/-- In any well-formed context, $\Gamma \vdash q_{\mathsf{zero}} : \mathsf{Ind}\ \mathsf{zero}$. -/
theorem WfCtx.hasType_qZeroTerm {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ qZeroTerm (indPred zeroTerm) :=
  hΓ.hasType_of_nil LambdaP2.hasType_qZeroTerm
/-- Proof term $q_{\mathsf{succ}} : \Pi x : \mathsf{nat}.\, \mathsf{Ind}\ x \to
\mathsf{Ind}\ (\mathsf{succ}\ x)$ (`SBpaper.tex`, lines 402–403). -/
def qSuccTerm : PTerm :=
  .lam .term natType (.lam .term (indPred (.tvar 0)) (.lam .ctor (arr natType .star)
    (.lam .term (.app (.cvar 0) zeroTerm) (.lam .term (.pi .term natType
        (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0)))))
      (.app (.app (.tvar 0) (.tvar 3))
        (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0)))))))
theorem qSuccTerm_def :
    qSuccTerm = .lam .term natType (.lam .term (indPred (.tvar 0)) (.lam .ctor (arr natType .star)
      (.lam .term (.app (.cvar 0) zeroTerm) (.lam .term (.pi .term natType
          (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0)))))
        (.app (.app (.tvar 0) (.tvar 3))
          (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0))))))) := rfl
/-- Closed typing $\vdash q_{\mathsf{succ}} :
\Pi x : \mathsf{nat}.\, \mathsf{Ind}\ x \to \mathsf{Ind}\ (\mathsf{succ}\ x)$. -/
theorem hasType_qSuccTerm : HasType [] qSuccTerm
      (.pi .term natType (arr (indPred (.tvar 0)) (indPred (.app succTerm (.tvar 0))))) := by
  let Γ₁ : Ctx := [(.term, natType)]
  have hΓ₁ : WfCtx Γ₁ := .consTerm hasType_natType
  have hIx : HasType Γ₁ (indPred (.tvar 0)) .star := hasType_indPred (.varTerm hasType_natType)
  have hIsx : HasType Γ₁ (indPred (.app succTerm (.tvar 0))) .star :=
    hasType_indPred (HasType.app_arr hΓ₁.hasType_succTerm (.varTerm hasType_natType))
  let Γ₂ : Ctx := (.term, indPred (.tvar 0)) :: Γ₁
  have hΓ₂ : WfCtx Γ₂ := .consTerm hIx
  have hk : HasType Γ₂ (arr natType .star) .box := .arrTK hΓ₂.hasType_natType hΓ₂.hasType_star
  let Γ₃ : Ctx := (.ctor, arr natType .star) :: Γ₂
  have hΓ₃ : WfCtx Γ₃ := .consCtor hk
  have hP : HasType Γ₃ (.cvar 0) (arr natType .star) := .varCtor hk
  have hPz : HasType Γ₃ (.app (.cvar 0) zeroTerm) .star := HasType.app_arr hP hΓ₃.hasType_zeroTerm
  let S : PTerm := .pi .term natType
    (arr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.app succTerm (.tvar 0))))
  have hS : HasType Γ₃ S .star := by
    have hΔ : WfCtx ((.term, natType) :: Γ₃) := .consTerm hΓ₃.hasType_natType
    have hP' : HasType ((.term, natType) :: Γ₃) (.cvar 0) (arr natType .star) :=
      .weakTerm hP hΓ₃.hasType_natType
    exact .piTT hΓ₃.hasType_natType (.arrTT (HasType.app_arr hP' (.varTerm hΓ₃.hasType_natType))
      (HasType.app_arr hP' (HasType.app_arr hΔ.hasType_succTerm (.varTerm hΓ₃.hasType_natType))))
  have hPsx : HasType Γ₃ (.app (.cvar 0) (.app succTerm (.tvar 1))) .star :=
    HasType.app_arr hP (HasType.app_arr hΓ₃.hasType_succTerm (.var_lookupTerm hΓ₃ rfl))
  let Γ₅ : Ctx := (.term, S) :: (.term, .app (.cvar 0) zeroTerm) :: Γ₃
  have hS4 : HasType ((.term, .app (.cvar 0) zeroTerm) :: Γ₃) S .star := .weakTerm hS hPz
  have hPsx4 : HasType ((.term, .app (.cvar 0) zeroTerm) :: Γ₃)
      (.app (.cvar 0) (.app succTerm (.tvar 2))) .star := .weakTerm hPsx hPz
  have hΓ₅ : WfCtx Γ₅ := .consTerm hS4
  have hs : HasType Γ₅ (.tvar 0) S := .varTerm hS4
  have hx : HasType Γ₅ (.tvar 3) natType := .var_lookupTerm hΓ₅ rfl
  have hp : HasType Γ₅ (.tvar 2) (indPred (.tvar 3)) := .var_lookupTerm hΓ₅ rfl
  have hsx : HasType Γ₅ (.app (.tvar 0) (.tvar 3))
      (arr (.app (.cvar 0) (.tvar 3)) (.app (.cvar 0) (.app succTerm (.tvar 3)))) := by
    simpa only [S, substT0_arr, substT0_app, substT0_cvar, substT0_tvar_zero, substT0_succTerm]
      using HasType.appTerm hs hx
  have hpP : HasType Γ₅ (.app (.tvar 2) (.cvar 0))
      (arr (.app (.cvar 0) zeroTerm) (arr S (.app (.cvar 0) (.tvar 3)))) :=
    HasType.appCtor hp (.var_lookupCtor (n := 0) hΓ₅ rfl)
  have hpPzs : HasType Γ₅ (.app (.app (.app (.tvar 2) (.cvar 0)) (.tvar 1)) (.tvar 0))
      (.app (.cvar 0) (.tvar 3)) :=
    HasType.app_arr (HasType.app_arr hpP (.var_lookupTerm (n := 1) hΓ₅ rfl)) hs
  have hIsx2 : HasType Γ₂ (indPred (.app succTerm (.tvar 1))) .star :=
    hasType_indPred (HasType.app_arr hΓ₂.hasType_succTerm (.var_lookupTerm (n := 1) hΓ₂ rfl))
  exact .lamTerm (.piTT hasType_natType (.arrTT hIx hIsx)) isSort_star (.lam_arrTT hIx hIsx
    (.lamCtor hIsx2 isSort_star (.lam_arrTT hPz (.arrTT hS hPsx)
      (.lam_arrTT hS4 hPsx4 (HasType.app_arr hsx hpPzs)))))
/-- In any well-formed context, $\Gamma \vdash q_{\mathsf{succ}} :
\Pi x : \mathsf{nat}.\, \mathsf{Ind}\ x \to \mathsf{Ind}\ (\mathsf{succ}\ x)$. -/
theorem WfCtx.hasType_qSuccTerm {Γ : Ctx} (hΓ : WfCtx Γ) : HasType Γ qSuccTerm
      (.pi .term natType (arr (indPred (.tvar 0)) (indPred (.app succTerm (.tvar 0))))) :=
  hΓ.hasType_of_nil LambdaP2.hasType_qSuccTerm
/-- Relativized zero $\underline{\mathsf{O}}$ (`SBpaper.tex`, lines 394–395). -/
def relZeroTerm : PTerm :=
  .lam .ctor .star (.lam .term (.pi .term natType (arr (indPred (.tvar 0)) (.cvar 0)))
    (.app (.app (.tvar 0) zeroTerm) qZeroTerm))
theorem relZeroTerm_def :
    relZeroTerm = .lam .ctor .star (.lam .term (.pi .term natType (arr (indPred (.tvar 0))
      (.cvar 0))) (.app (.app (.tvar 0) zeroTerm) qZeroTerm)) := rfl
/-- Closed typing $\vdash \underline{\mathsf{O}} : N$ (`SBpaper.tex`, lines 394–395). -/
theorem hasType_relZeroTerm : HasType [] relZeroTerm relNatType := by
  have hc0 : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax
  have hN1 : HasType [(.ctor, .star)] natType .star := hc0.wfCtx.hasType_natType
  let H : PTerm := .pi .term natType (arr (indPred (.tvar 0)) (.cvar 0))
  have hH : HasType [(.ctor, .star)] H .star :=
    .piTT hN1 (.arrTT (hasType_indPred (.varTerm hN1)) (.weakTerm hc0 hN1))
  have hΓ₂ : WfCtx ((.term, H) :: [(.ctor, .star)]) := .consTerm hH
  have hh : HasType ((.term, H) :: [(.ctor, .star)]) (.tvar 0) H := .varTerm hH
  have hhz : HasType ((.term, H) :: [(.ctor, .star)]) (.app (.tvar 0) zeroTerm)
      (arr (indPred zeroTerm) (.cvar 0)) := by
    simpa only [H, substT0_arr, substT0_indPred, substT0_tvar_zero, substT0_cvar] using
      HasType.appTerm hh hΓ₂.hasType_zeroTerm
  exact .lamCtor hasType_relNatType isSort_star
    (.lam_arrTT hH hc0 (HasType.app_arr hhz hΓ₂.hasType_qZeroTerm))
/-- Relativized successor $\underline{\mathsf{succ}} : N \to N$ (`SBpaper.tex`, lines 396–399). -/
def relSuccTerm : PTerm :=
  .lam .term relNatType (.app (.app (.tvar 0) relNatType) (.lam .term natType
    (.lam .term (indPred (.tvar 0)) (.lam .ctor .star
      (.lam .term (.pi .term natType (arr (indPred (.tvar 0)) (.cvar 0)))
        (.app (.app (.tvar 0) (.app succTerm (.tvar 2)))
          (.app (.app qSuccTerm (.tvar 2)) (.tvar 1))))))))
theorem relSuccTerm_def :
    relSuccTerm = .lam .term relNatType (.app (.app (.tvar 0) relNatType) (.lam .term natType
      (.lam .term (indPred (.tvar 0)) (.lam .ctor .star
        (.lam .term (.pi .term natType (arr (indPred (.tvar 0)) (.cvar 0)))
          (.app (.app (.tvar 0) (.app succTerm (.tvar 2)))
            (.app (.app qSuccTerm (.tvar 2)) (.tvar 1)))))))) := rfl
/-- Closed typing $\vdash \underline{\mathsf{succ}} : N \to N$ (`SBpaper.tex`, lines 396–399). -/
theorem hasType_relSuccTerm : HasType [] relSuccTerm (arr relNatType relNatType) := by
  have hRN : HasType [] relNatType .star := hasType_relNatType
  let Γ₁ : Ctx := [(.term, relNatType)]
  have hΓ₁ : WfCtx Γ₁ := .consTerm hRN
  have hnRN : HasType Γ₁ (.app (.tvar 0) relNatType)
      (arr (.pi .term natType (arr (indPred (.tvar 0)) relNatType)) relNatType) :=
    HasType.appCtor (.varTerm hRN) hΓ₁.hasType_relNatType
  let Γ₂ : Ctx := (.term, natType) :: Γ₁
  have hΓ₂ : WfCtx Γ₂ := .consTerm hΓ₁.hasType_natType
  have hIx : HasType Γ₂ (indPred (.tvar 0)) .star := hasType_indPred (.varTerm hΓ₁.hasType_natType)
  let Γ₃ : Ctx := (.term, indPred (.tvar 0)) :: Γ₂
  have hΓ₃ : WfCtx Γ₃ := .consTerm hIx
  let Γ₄ : Ctx := (.ctor, .star) :: Γ₃
  have hc0 : HasType Γ₄ (.cvar 0) .star := .varCtor hΓ₃.hasType_star
  let H : PTerm := .pi .term natType (arr (indPred (.tvar 0)) (.cvar 0))
  have hH : HasType Γ₄ H .star := .piTT hc0.wfCtx.hasType_natType
    (.arrTT (hasType_indPred (.varTerm hc0.wfCtx.hasType_natType))
      (.weakTerm hc0 hc0.wfCtx.hasType_natType))
  let Γ₅ : Ctx := (.term, H) :: Γ₄
  have hΓ₅ : WfCtx Γ₅ := .consTerm hH
  have hh : HasType Γ₅ (.tvar 0) H := .varTerm hH
  have hx : HasType Γ₅ (.tvar 2) natType := .var_lookupTerm hΓ₅ rfl
  have hqsp : HasType Γ₅ (.app (.app qSuccTerm (.tvar 2)) (.tvar 1))
      (indPred (.app succTerm (.tvar 2))) := by
    have h0' : HasType Γ₅ (.app qSuccTerm (.tvar 2))
        (arr (indPred (.tvar 2)) (indPred (.app succTerm (.tvar 2)))) := by
      simpa only [substT0_arr, substT0_indPred, substT0_app, substT0_tvar_zero, substT0_succTerm]
        using HasType.appTerm hΓ₅.hasType_qSuccTerm hx
    exact HasType.app_arr h0' (.var_lookupTerm (n := 1) hΓ₅ rfl)
  have hhsx : HasType Γ₅ (.app (.tvar 0) (.app succTerm (.tvar 2)))
      (arr (indPred (.app succTerm (.tvar 2))) (.cvar 0)) := by
    simpa only [H, substT0_arr, substT0_indPred, substT0_tvar_zero, substT0_cvar] using
      HasType.appTerm hh (HasType.app_arr hΓ₅.hasType_succTerm hx)
  exact .lam_arrTT hRN hRN (HasType.app_arr hnRN (.lamTerm
    (.piTT hΓ₁.hasType_natType (.arrTT hIx hΓ₂.hasType_relNatType)) isSort_star
    (.lam_arrTT hIx hΓ₂.hasType_relNatType (.lamCtor hΓ₃.hasType_relNatType isSort_star
      (.lam_arrTT hH hc0 (HasType.app_arr hhsx hqsp))))))
/-- Closed typing of `indNatFor relNatType relZeroTerm relSuccTerm : ⋆` (`SBpaper.tex`, 403–404). -/
theorem hasType_indRelNatType : HasType [] (indNatFor relNatType relZeroTerm relSuccTerm) .star :=
  hasType_indNatFor hasType_relNatType hasType_relZeroTerm hasType_relSuccTerm

end RelativizedNat

section Example2_4

/-- Impredicative second-order type existential
$\exists \alpha : \star.\, \sigma := \Pi \beta : \star.\, (\Pi \alpha : \star.\, \sigma \to \beta)
\to \beta$ (Example 2.4, `SBpaper.tex`, lines 721–723), where $\sigma$ binds `cvar 0 : ⋆`. -/
def existsType (σ : PTerm) : PTerm :=
  .pi .ctor .star (arr (.pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1))) (.cvar 0))
theorem existsType_def (σ : PTerm) : existsType σ = .pi .ctor .star
      (arr (.pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1))) (.cvar 0)) := rfl
@[simp, grind =] theorem ren_existsType (ft fc : ℕ → ℕ) (σ : PTerm) :
    (existsType σ).ren ft fc = existsType (σ.ren ft (liftRen fc)) := by
  simp only [existsType_def, ren_pi_ctor, ren_star, ren_arr, ren_cvar, liftRen_zero, liftRen_succ,
    ren_comp]
  have h1 : (ft ∘ id) = (id ∘ ft) := rfl
  have h2 : (liftRen (liftRen fc) ∘ liftRen Nat.succ) = (liftRen Nat.succ ∘ liftRen fc) := by
    funext n; cases n <;> rfl
  rw [h1, h2]
@[simp, grind =] theorem shiftT1_existsType (σ : PTerm) :
    (existsType σ).shiftT1 = existsType σ.shiftT1 := by
  simp only [shiftT1_def, ren_existsType, liftRen_id]
@[simp, grind =] theorem shiftC1_existsType (σ : PTerm) :
    (existsType σ).shiftC1 = existsType (σ.ren id (liftRen Nat.succ)) :=
  ren_existsType id Nat.succ σ
@[simp, grind =] theorem subst_existsType (σt σc : ℕ → PTerm) (σ : PTerm) :
    (existsType σ).subst σt σc =
      existsType (σ.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc)) := by
  simp only [existsType_def, subst_pi_ctor, subst_star, subst_arr, subst_cvar, liftSubstC_zero,
    liftSubstC_succ, shiftC1_def, subst_ren, ren_subst]
  have h1 : ((fun n ↦ PTerm.ren id Nat.succ (PTerm.ren id Nat.succ (σt n))) ∘ id) =
      fun n ↦ PTerm.ren id (liftRen Nat.succ) (PTerm.ren id Nat.succ (σt n)) := by
    funext n; simp only [Function.comp_apply, ren_comp]; rfl
  have h2 : (liftSubstC (liftSubstC σc) ∘ liftRen Nat.succ) =
      fun n ↦ PTerm.ren id (liftRen Nat.succ) (liftSubstC σc n) := by
    funext n; cases n with
    | zero => rfl
    | succ k =>
      simp only [Function.comp_apply, liftRen_succ, liftSubstC_succ, shiftC1_def, ren_comp]; rfl
  rw [h1, h2]; rfl
private lemma weakCtor_under_ctor {Γ : Ctx} {A W M T : PTerm}
    (h : HasType ((.ctor, A) :: Γ) M T) (hW : HasType Γ W .box) :
    HasType ((.ctor, A.shiftC1) :: (.ctor, W) :: Γ)
      (M.ren id (liftRen Nat.succ)) (T.ren id (liftRen Nat.succ)) := by
  have hA : HasType Γ A .box := by cases h.wfCtx with | consCtor hA₀ => exact hA₀
  refine h.ren (.consCtor (.weakCtor hA hW)) (fun n V hlook ↦ ?_) (fun n B hlook ↦ ?_)
  · simp only [lookupTerm_cons_ctor, Option.map_eq_some_iff] at hlook
    rcases hlook with ⟨_, hk, rfl⟩
    simp only [id_eq, lookupTerm_cons_ctor, hk, Option.map_some, shiftC1_def, ren_comp]; rfl
  · cases n with
    | zero =>
      simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hlook; subst hlook
      simp only [liftRen_zero, lookupCtor_cons_ctor_zero, shiftC1_def, ren_comp]; rfl
    | succ k =>
      simp only [lookupCtor_cons_ctor_succ, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨_, hk, rfl⟩
      simp only [liftRen_succ, lookupCtor_cons_ctor_succ, hk, Option.map_some, shiftC1_def,
        ren_comp]; rfl
private lemma weakTerm_under_ctor {Γ : Ctx} {A W M T : PTerm}
    (h : HasType ((.ctor, A) :: Γ) M T) (hW : HasType Γ W .star) :
    HasType ((.ctor, A.shiftT1) :: (.term, W) :: Γ) M.shiftT1 T.shiftT1 := by
  have hA : HasType Γ A .box := by cases h.wfCtx with | consCtor hA₀ => exact hA₀
  have hren := h.ren (ft := Nat.succ) (fc := id) (.consCtor (.weakTerm hA hW)) (fun n V hlook ↦ by
      simp only [lookupTerm_cons_ctor, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨_, hk, rfl⟩
      simp only [lookupTerm_cons_ctor, lookupTerm_cons_term_succ, hk, Option.map_some,
        shiftT1_def, shiftC1_def, ren_comp]; rfl)
    (fun n B hlook ↦ by
      cases n with
      | zero =>
        simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hlook; subst hlook
        simp only [id_eq, lookupCtor_cons_ctor_zero, shiftT1_def, shiftC1_def, ren_comp]; rfl
      | succ k =>
        simp only [lookupCtor_cons_ctor_succ, Option.map_eq_some_iff] at hlook
        rcases hlook with ⟨_, hk, rfl⟩
        simp only [id_eq, lookupCtor_cons_ctor_succ, lookupCtor_cons_term, hk, Option.map_some,
          shiftT1_def, shiftC1_def, ren_comp]; rfl)
  simpa only [shiftT1_def, liftRen_id] using hren
/-- Formation of `existsType`: if $\Gamma, \alpha : \star \vdash \sigma : \star$, then
$\Gamma \vdash \exists \alpha : \star.\, \sigma : \star$. -/
theorem hasType_existsType {Γ : Ctx} {σ : PTerm}
    (hσ : HasType ((.ctor, .star) :: Γ) σ .star) : HasType Γ (existsType σ) .star := by
  have hs : HasType Γ .star .box := by cases hσ.wfCtx with | consCtor h => exact h
  have hc0 : HasType ((.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor hs
  have hs₁ : HasType ((.ctor, .star) :: Γ) .star .box := hc0.wfCtx.hasType_star
  have hσ2 : HasType ((.ctor, .star) :: (.ctor, .star) :: Γ) (σ.ren id (liftRen Nat.succ)) .star :=
    by simpa only [shiftC1_star, ren_star] using weakCtor_under_ctor hσ hs
  exact .piCT hs (.arrTT (.piCT hs₁ (.arrTT hσ2 (.weakCtor hc0 hs₁))) hc0)
/-- Existential introduction term $\mathsf{pack}$ (Example 2.4, `SBpaper.tex`, lines 726–729). -/
def packTerm (σ : PTerm) : PTerm := .lam .ctor .star (.lam .term σ (.lam .ctor .star (.lam .term
    (.pi .ctor .star (arr ((σ.ren id (liftRen Nat.succ)).ren Nat.succ (liftRen Nat.succ))
      (.cvar 1))) (.app (.app (.tvar 0) (.cvar 1)) (.tvar 1)))))
theorem packTerm_def (σ : PTerm) :
    packTerm σ = .lam .ctor .star (.lam .term σ (.lam .ctor .star (.lam .term
      (.pi .ctor .star (arr ((σ.ren id (liftRen Nat.succ)).ren Nat.succ (liftRen Nat.succ))
        (.cvar 1))) (.app (.app (.tvar 0) (.cvar 1)) (.tvar 1))))) := rfl
/-- Existential elimination term $\mathsf{Rec}^{\exists}$ (Example 2.4, `SBpaper.tex`, 734–737). -/
def recExistsTerm (σ : PTerm) : PTerm :=
  .lam .ctor .star (.lam .term (.pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1)))
    (.lam .term (existsType σ).shiftC1.shiftT1 (.app (.app (.tvar 0) (.cvar 0)) (.tvar 1))))
theorem recExistsTerm_def (σ : PTerm) : recExistsTerm σ = .lam .ctor .star
      (.lam .term (.pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1)))
        (.lam .term (existsType σ).shiftC1.shiftT1 (.app (.app (.tvar 0) (.cvar 0)) (.tvar 1)))) :=
  rfl
/-- Typing of `packTerm`:
$\Gamma \vdash \mathsf{pack} : \Pi \beta : \star.\, \sigma \to (\exists \alpha : \star.\, \sigma)$.
-/
theorem hasType_packTerm {Γ : Ctx} {σ : PTerm} (hσ : HasType ((.ctor, .star) :: Γ) σ .star) :
    HasType Γ (packTerm σ) (.pi .ctor .star (arr σ (existsType σ).shiftC1)) := by
  have hs : HasType Γ .star .box := by cases hσ.wfCtx with | consCtor h => exact h
  let Γ₁ : Ctx := (.ctor, .star) :: Γ
  have hEx1 : HasType Γ₁ (existsType σ).shiftC1 .star := .weakCtor (hasType_existsType hσ) hs
  let Γ₂ : Ctx := (.term, σ) :: Γ₁
  have hEx2 : HasType Γ₂ (existsType σ).shiftC1.shiftT1 .star := .weakTerm hEx1 hσ
  let Γ₃ : Ctx := (.ctor, .star) :: Γ₂
  have hc0 : HasType Γ₃ (.cvar 0) .star := .varCtor hEx2.wfCtx.hasType_star
  let σ₁ := σ.ren id (liftRen Nat.succ)
  have hσ₁ : HasType ((.ctor, .star) :: Γ₁) σ₁ .star := by
    simpa only [shiftC1_star, ren_star] using weakCtor_under_ctor hσ hs
  have hσ_in : HasType ((.ctor, .star) :: Γ₃) (σ₁.ren Nat.succ (liftRen Nat.succ)) .star := by
    have h1 : HasType ((.ctor, .star) :: Γ₂) σ₁.shiftT1 .star := by
      simpa only [shiftT1_star] using weakTerm_under_ctor hσ₁ hσ
    have heq : σ₁.shiftT1.ren id (liftRen Nat.succ) = σ₁.ren Nat.succ (liftRen Nat.succ) := by
      simp only [shiftT1_def, ren_comp]; rfl
    simpa only [shiftC1_star, ren_star, heq] using weakCtor_under_ctor h1 hEx2.wfCtx.hasType_star
  let K : PTerm := .pi .ctor .star (arr (σ₁.ren Nat.succ (liftRen Nat.succ)) (.cvar 1))
  have hK : HasType Γ₃ K .star :=
    .piCT hc0.wfCtx.hasType_star (.arrTT hσ_in (.weakCtor hc0 hc0.wfCtx.hasType_star))
  let Γ₄ : Ctx := (.term, K) :: Γ₃
  have hΓ₄ : WfCtx Γ₄ := .consTerm hK
  have hk : HasType Γ₄ (.tvar 0) (.pi .ctor .star
      (arr ((σ₁.ren Nat.succ (liftRen Nat.succ)).shiftT1) (.cvar 1))) := by
    have h0 := HasType.varTerm hK
    have hk_ty : K.shiftT1 = .pi .ctor .star
        (arr ((σ₁.ren Nat.succ (liftRen Nat.succ)).shiftT1) (.cvar 1)) := by
      simp only [K, shiftT1_def, ren_pi_ctor, ren_star, ren_arr, ren_cvar, liftRen_id]; rfl
    rwa [hk_ty] at h0
  have hc1 : HasType Γ₄ (.cvar 1) .star := .var_lookupCtor hΓ₄ (by
    simp only [Γ₄, Γ₃, Γ₂, Γ₁, lookupCtor_cons_term, lookupCtor_cons_ctor_succ,
      lookupCtor_cons_ctor_zero, Option.map_some, shiftT1_star, shiftC1_star])
  have hx : HasType Γ₄ (.tvar 1) σ.shiftT1.shiftC1.shiftT1 := .var_lookupTerm hΓ₄ (by
    simp only [Γ₄, Γ₃, Γ₂, lookupTerm_cons_term_succ, lookupTerm_cons_ctor,
      lookupTerm_cons_term_zero, Option.map_some])
  have hkγ : HasType Γ₄ (.app (.tvar 0) (.cvar 1)) (arr σ.shiftT1.shiftC1.shiftT1 (.cvar 0)) := by
    have hsub : PTerm.substC0 (.cvar 1) ((σ₁.ren Nat.succ (liftRen Nat.succ)).shiftT1) =
        σ.shiftT1.shiftC1.shiftT1 := by
      simp only [σ₁, substC0_def, shiftT1_def, shiftC1_def, ren_comp, subst_ren]
      exact subst_eq_ren (fun _ ↦ rfl) (fun n ↦ by cases n <;> rfl) σ
    simpa only [substC0_arr, hsub, substC0_cvar_succ] using HasType.appCtor hk hc1
  have hEx2_eq : (existsType σ).shiftC1.shiftT1 = .pi .ctor .star (arr K (.cvar 0)) := by
    rw [shiftC1_existsType, shiftT1_existsType]
    simp only [σ₁, K, existsType_def, shiftT1_def, ren_comp]; rfl
  have hlamC : HasType Γ₂ (.lam .ctor .star (.lam .term K (.app (.app (.tvar 0) (.cvar 1))
      (.tvar 1)))) (existsType σ).shiftC1.shiftT1 := by
    rw [hEx2_eq] at hEx2 ⊢
    exact .lamCtor hEx2 isSort_star (.lam_arrTT hK hc0 (HasType.app_arr hkγ hx))
  exact .lamCtor (.piCT hs (.arrTT hσ hEx1)) isSort_star (.lam_arrTT hσ hEx1 hlamC)
/-- Applied existential introduction rule: $\Gamma \vdash \mathsf{pack}\ \rho\ f :
\exists \alpha : \star.\, \sigma$. -/
theorem hasType_app_packTerm {Γ : Ctx} {σ ρTy f : PTerm}
    (hσ : HasType ((.ctor, .star) :: Γ) σ .star)
    (hρ : HasType Γ ρTy .star) (hf : HasType Γ f (PTerm.substC0 ρTy σ)) :
    HasType Γ (.app (.app (packTerm σ) ρTy) f) (existsType σ) := by
  have h0' : HasType Γ (.app (packTerm σ) ρTy) (arr (PTerm.substC0 ρTy σ) (existsType σ)) := by
    simpa only [substC0_arr, substC0_shiftC1] using HasType.appCtor (hasType_packTerm hσ) hρ
  exact HasType.app_arr h0' hf
/-- Typing of `recExistsTerm`:
$\Gamma \vdash \mathsf{Rec}^{\exists} : \Pi \beta : \star.\,
(\Pi \alpha : \star.\, \sigma \to \beta) \to (\exists \alpha : \star.\, \sigma) \to \beta$. -/
theorem hasType_recExistsTerm {Γ : Ctx} {σ : PTerm} (hσ : HasType ((.ctor, .star) :: Γ) σ .star) :
    HasType Γ (recExistsTerm σ) (.pi .ctor .star
      (arr (.pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1)))
        (arr (existsType σ).shiftC1 (.cvar 0)))) := by
  have hs : HasType Γ .star .box := by cases hσ.wfCtx with | consCtor h => exact h
  let Γ₁ : Ctx := (.ctor, .star) :: Γ
  have hc0 : HasType Γ₁ (.cvar 0) .star := .varCtor hs
  have hEx1 : HasType Γ₁ (existsType σ).shiftC1 .star := .weakCtor (hasType_existsType hσ) hs
  let G : PTerm := .pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1))
  have hσ2 : HasType ((.ctor, .star) :: Γ₁) (σ.ren id (liftRen Nat.succ)) .star := by
    simpa only [shiftC1_star, ren_star] using weakCtor_under_ctor hσ hs
  have hG : HasType Γ₁ G .star :=
    .piCT hc0.wfCtx.hasType_star (.arrTT hσ2 (.weakCtor hc0 hc0.wfCtx.hasType_star))
  let Γ₂ : Ctx := (.term, G) :: Γ₁
  have hEx2 : HasType Γ₂ (existsType σ).shiftC1.shiftT1 .star := .weakTerm hEx1 hG
  have hc0_2 : HasType Γ₂ (.cvar 0) .star := .weakTerm hc0 hG
  let Γ₃ : Ctx := (.term, (existsType σ).shiftC1.shiftT1) :: Γ₂
  have hc0_3 : HasType Γ₃ (.cvar 0) .star := .weakTerm hc0_2 hEx2
  have hg : HasType Γ₃ (.tvar 1) G.shiftT1.shiftT1 := .weakTerm (.varTerm hG) hEx2
  have ht' : HasType Γ₃ (.tvar 0)
      (.pi .ctor .star (arr (G.shiftT1.shiftT1.ren id (liftRen Nat.succ)) (.cvar 0))) := by
    have ht := HasType.varTerm hEx2
    have heq : (existsType σ).shiftC1.shiftT1.shiftT1 =
        .pi .ctor .star (arr (G.shiftT1.shiftT1.ren id (liftRen Nat.succ)) (.cvar 0)) := by
      rw [shiftC1_existsType, shiftT1_existsType, shiftT1_existsType]
      simp only [G, existsType_def, shiftT1_def, ren_pi_ctor, ren_star, ren_arr, ren_cvar, ren_comp,
        liftRen_id]
      have hfn : (liftRen Nat.succ ∘ id ∘ id ∘ liftRen Nat.succ) =
          (liftRen (liftRen Nat.succ) ∘ id ∘ id ∘ liftRen Nat.succ) := by funext n; cases n <;> rfl
      rw [hfn]; rfl
    rwa [heq] at ht
  have htβ : HasType Γ₃ (.app (.tvar 0) (.cvar 0)) (arr G.shiftT1.shiftT1 (.cvar 0)) := by
    have hsub : PTerm.substC0 (.cvar 0) (G.shiftT1.shiftT1.ren id (liftRen Nat.succ)) =
        G.shiftT1.shiftT1 := by
      simp only [substC0_def, subst_ren]
      exact subst_eq_self (fun _ ↦ rfl) (fun n ↦ by cases n <;> rfl) _
    simpa only [substC0_arr, hsub, substC0_cvar_zero] using HasType.appCtor ht' hc0_3
  have happ : HasType Γ₃ (.app (.app (.tvar 0) (.cvar 0)) (.tvar 1)) ((.cvar 0 : PTerm).shiftT1) :=
    HasType.app_arr htβ hg
  have hlam2 : HasType Γ₂ (.lam .term (existsType σ).shiftC1.shiftT1
      (.app (.app (.tvar 0) (.cvar 0)) (.tvar 1))) (arr (existsType σ).shiftC1 (.cvar 0)).shiftT1 :=
    by simpa only [shiftT1_arr, shiftT1_cvar] using HasType.lam_arrTT hEx2 hc0_2 happ
  exact .lamCtor (.piCT hs (.arrTT hG (.arrTT hEx1 hc0))) isSort_star
    (.lam_arrTT hG (.arrTT hEx1 hc0) hlam2)
/-- Applied existential elimination rule: $\Gamma \vdash \mathsf{Rec}^{\exists}\ \tau\ g\ t : \tau$
(`SBpaper.tex`, lines 730–733). -/
theorem hasType_app_recExistsTerm {Γ : Ctx} {σ τ g t : PTerm}
    (hσ : HasType ((.ctor, .star) :: Γ) σ .star) (hτ : HasType Γ τ .star)
    (hg : HasType Γ g (.pi .ctor .star (arr σ τ.shiftC1))) (ht : HasType Γ t (existsType σ)) :
    HasType Γ (.app (.app (.app (recExistsTerm σ) τ) g) t) τ := by
  have hsub : PTerm.substC0 τ (.pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1))) =
      .pi .ctor .star (arr σ τ.shiftC1) := by
    simp only [substC0_def, subst_pi_ctor, subst_star, subst_arr, subst_cvar, liftSubstC_succ,
      substC0Env_zero, subst_ren]
    have hσ' : PTerm.subst ((fun n ↦ (tvar n).shiftC1) ∘ id)
        (liftSubstC (substC0Env τ) ∘ liftRen Nat.succ) σ = σ :=
      subst_eq_self (fun _ ↦ rfl) (fun n ↦ by cases n <;> rfl) σ
    rw [hσ']
  have h0' : HasType Γ (.app (recExistsTerm σ) τ)
      (arr (.pi .ctor .star (arr σ τ.shiftC1)) (arr (existsType σ) τ)) := by
    simpa only [substC0_arr, hsub, substC0_shiftC1, substC0_cvar_zero] using
      HasType.appCtor (hasType_recExistsTerm hσ) hτ
  exact HasType.app_arr (HasType.app_arr h0' hg) ht
/-- $\beta$-computation rule $\mathsf{Rec}^{\exists}\ \tau\ g\ (\mathsf{pack}\ \rho\ f) =_\beta
g\ \rho\ f$ (Example 2.4, `SBpaper.tex`, lines 726–737). -/
theorem betaConv_recExistsTerm_packTerm (σ τ g ρTy f : PTerm) :
    BetaConv (.app (.app (.app (recExistsTerm σ) τ) g) (.app (.app (packTerm σ) ρTy) f))
      (.app (.app g ρTy) f) := by
  let t := PTerm.app (.app (packTerm σ) ρTy) f
  have hrec : BetaConv (.app (.app (.app (recExistsTerm σ) τ) g) t) (.app (.app t τ) g) := by
    have h1 := (BetaStep.betaCtor .star
      (.lam .term (.pi .ctor .star (arr (σ.ren id (liftRen Nat.succ)) (.cvar 1)))
        (.lam .term (existsType σ).shiftC1.shiftT1 (.app (.app (.tvar 0) (.cvar 0)) (.tvar 1))))
      τ).toBetaConv
    rw [substC0_def, subst_lam_term, subst_lam_term] at h1
    have h2 := (BetaConv.app h1 (.refl g)).trans (BetaStep.betaTerm _ _ g).toBetaConv
    rw [substT0_def, subst_lam_term] at h2
    refine (BetaConv.app h2 (.refl t)).trans (betaTerm_eq ?_)
    simp only [Function.comp_apply, substT0_def, subst_app, subst_tvar, subst_cvar, liftSubstT_zero,
      liftSubstT_succ, substC0Env_zero, substT0Env_zero, shiftT1_def, subst_ren, subst_subst]
    congr 1
    · congr 1; exact subst_eq_self (fun _ ↦ rfl) (fun _ ↦ rfl) τ
    · exact subst_eq_self (fun _ ↦ rfl) (fun _ ↦ rfl) g
  have hp1 := (BetaStep.betaCtor .star (.lam .term σ (.lam .ctor .star (.lam .term
    (.pi .ctor .star (arr ((σ.ren id (liftRen Nat.succ)).ren Nat.succ (liftRen Nat.succ))
      (.cvar 1))) (.app (.app (.tvar 0) (.cvar 1)) (.tvar 1))))) ρTy).toBetaConv
  rw [substC0_def, subst_lam_term, subst_lam_ctor, subst_lam_term] at hp1
  have hp2 := (BetaConv.app hp1 (.refl f)).trans (BetaStep.betaTerm _ _ f).toBetaConv
  rw [substT0_def, subst_lam_ctor, subst_lam_term] at hp2
  have hp3 := (BetaConv.app hp2 (.refl τ)).trans (BetaStep.betaCtor _ _ τ).toBetaConv
  rw [substC0_def, subst_lam_term] at hp3
  refine hrec.trans ((BetaConv.app hp3 (.refl g)).trans (betaTerm_eq ?_))
  simp only [Function.comp_apply, substT0_def, subst_app, subst_tvar, subst_cvar, liftSubstT_zero,
    liftSubstT_succ, liftSubstC_succ, substC0Env_zero, substT0Env_zero, shiftT1_def, shiftC1_def,
    subst_ren, subst_subst]
  congr 1
  · congr 1; exact subst_eq_self (fun _ ↦ rfl) (fun _ ↦ rfl) ρTy
  · exact subst_eq_self (fun _ ↦ rfl) (fun _ ↦ rfl) f
end Example2_4

end LambdaP2

end Papers.arxiv_2603_04014
