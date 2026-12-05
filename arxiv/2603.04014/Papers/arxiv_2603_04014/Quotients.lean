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

public import Papers.arxiv_2603_04014.Streams

/-!
# Quotient Specifications and Non-Parametric Quotients in $\lambda P2$

This module formalizes definable polymorphic quotients, parametric and strong parametric quotient
specifications, and the non-parametric effective strong quotient of Church numerals modulo
Leibniz equality in $\lambda P2$ under standard Lean axioms, following Section 2.2 of Herman
Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1;
EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2`.

## Main declarations

* `LambdaP2.relType`, `LambdaP2.respType`, `LambdaP2.polymQuotType`, `LambdaP2.polymClsTerm`,
  `LambdaP2.polymRecQuotTerm`: definable polymorphic quotients (Definition 2.6).
* `LambdaP2.substQuotEnv`, `LambdaP2.substQuot`, `LambdaP2.ParametricQuotientSpec`,
  `LambdaP2.StrongParametricQuotientSpec`: parametric and strong parametric quotient specifications
  (Definition 2.7).
* `LambdaP2.NonParametricEffectiveStrongQuotient`, `LambdaP2.natLeibnizRel`,
  `LambdaP2.trivNatQuotient`: non-parametric effective strong quotient of `natType` modulo Leibniz
  equality (Example 2.8).

## Source correspondence

- `arXiv:2603.04014` (v1), Section 2.2, Definitions 2.6–2.7 & Example 2.8 (`SBpaper.tex`,
  lines 790–902): `LambdaP2.polymQuotType`, `LambdaP2.ParametricQuotientSpec`,
  `LambdaP2.StrongParametricQuotientSpec`, `LambdaP2.trivNatQuotient`.

## Formalization notes

In `arXiv:2603.04014` (v1, Definition 2.7, item 6, `SBpaper.tex`, line 852), the conclusion of
$\mathsf{Ind}^{\mathsf{Quot}}$ is printed with a period as $\Pi y : \sigma.\ R.\ P\ y$ instead of
$\Pi y : \sigma / R.\, P\ y$ (cf. `SBpaper.tex`, line 898); `StrongParametricQuotientSpec` uses the
well-typed domain $\sigma / R$.
-/


namespace Papers.arxiv_2603_04014

namespace LambdaP2

open PTerm

public section

private lemma stepT {U b a R : PTerm} (k : BetaConv (PTerm.substT0 a b) R) :
    BetaConv (.app (.lam .term U b) a) R := (BetaStep.betaTerm U b a).toBetaConv.trans k
private lemma stepC {U b P R : PTerm} (k : BetaConv (PTerm.substC0 P b) R) :
    BetaConv (.app (.lam .ctor U b) P) R := (BetaStep.betaCtor U b P).toBetaConv.trans k
private lemma stepApp1 {f f' a R : PTerm} (hf : BetaConv f f') (k : BetaConv (.app f' a) R) :
    BetaConv (.app f a) R := (BetaConv.app hf (.refl a)).trans k
private lemma subst_shiftC1_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc) = (M.subst σt σc).shiftC1 := by
  simp only [shiftC1_def, subst_ren, ren_subst]; congr 1
private lemma subst_shiftC1_shiftT1_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.shiftT1.subst (liftSubstT fun n ↦ (σt n).shiftC1)
        (fun n ↦ (liftSubstC σc n).shiftT1) = (M.subst σt σc).shiftC1.shiftT1 := by
  simp only [shiftT1_def, shiftC1_def, subst_ren, ren_subst]; congr 1
private lemma subst_shiftC1_shiftT2_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.shiftT1.shiftT1.subst (liftSubstT (liftSubstT fun n ↦ (σt n).shiftC1))
        (fun n ↦ (liftSubstC σc n).shiftT1.shiftT1) = (M.subst σt σc).shiftC1.shiftT1.shiftT1 := by
  simp only [shiftT1_def, shiftC1_def, subst_ren, ren_subst]; congr 1
private lemma hc0_one : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax

section Quotients

/-- Binary relation kind $\sigma \to \sigma \to \star$ (`SBpaper.tex`, line 791). -/
@[expose] def relType (σ : PTerm) : PTerm := arr σ (arr σ .star)
theorem relType_def (σ : PTerm) : relType σ = arr σ (arr σ .star) := rfl
@[simp, grind =] theorem ren_relType (ft fc : ℕ → ℕ) (σ : PTerm) :
    (relType σ).ren ft fc = relType (σ.ren ft fc) := by
  simp only [relType_def, ren_arr, ren_star]
@[simp, grind =] theorem shiftT1_relType (σ : PTerm) : (relType σ).shiftT1 = relType σ.shiftT1 :=
  ren_relType Nat.succ id σ
@[simp, grind =] theorem shiftC1_relType (σ : PTerm) : (relType σ).shiftC1 = relType σ.shiftC1 :=
  ren_relType id Nat.succ σ
@[simp, grind =] theorem subst_relType (σt σc : ℕ → PTerm) (σ : PTerm) :
    (relType σ).subst σt σc = relType (σ.subst σt σc) := by
  simp only [relType_def, subst_arr, subst_star]
@[simp, grind =] theorem substT0_relType (a σ : PTerm) :
    PTerm.substT0 a (relType σ) = relType (PTerm.substT0 a σ) := by
  rw [substT0_def, subst_relType, ← substT0_def]
@[simp, grind =] theorem substC0_relType (P σ : PTerm) :
    PTerm.substC0 P (relType σ) = relType (PTerm.substC0 P σ) := by
  rw [substC0_def, subst_relType, ← substC0_def]
/-- Kind formation $\Gamma \vdash \sigma \to \sigma \to \star : \mathsf{Kind}$. -/
theorem hasType_relType {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (relType σ) .box := .arrTK hσ (.arrTK hσ hσ.wfCtx.hasType_star)

/-- Relation-respecting predicate $\mathsf{Resp}\ f\ R := \Pi x, y : \sigma.\, R\ x\ y \to
f\ x =_\tau f\ y$ (Definition 2.6, `SBpaper.tex`, line 791). -/
@[expose] def respType (σ τ f R : PTerm) : PTerm :=
  .pi .term σ (.pi .term σ.shiftT1 (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
    (leibnizEq τ.shiftT1.shiftT1 (.app f.shiftT1.shiftT1 (.tvar 1))
      (.app f.shiftT1.shiftT1 (.tvar 0)))))
theorem respType_def (σ τ f R : PTerm) : respType σ τ f R =
    .pi .term σ (.pi .term σ.shiftT1 (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
      (leibnizEq τ.shiftT1.shiftT1 (.app f.shiftT1.shiftT1 (.tvar 1))
        (.app f.shiftT1.shiftT1 (.tvar 0))))) := rfl
@[simp, grind =] theorem ren_respType (ft fc : ℕ → ℕ) (σ τ f R : PTerm) :
    (respType σ τ f R).ren ft fc =
      respType (σ.ren ft fc) (τ.ren ft fc) (f.ren ft fc) (R.ren ft fc) := by
  simp only [respType_def, ren_pi_term, ren_arr, ren_app, ren_leibnizEq, ren_tvar, liftRen_zero,
    liftRen_succ, shiftT1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_respType (σ τ f R : PTerm) :
    (respType σ τ f R).shiftT1 = respType σ.shiftT1 τ.shiftT1 f.shiftT1 R.shiftT1 :=
  ren_respType Nat.succ id σ τ f R
@[simp, grind =] theorem shiftC1_respType (σ τ f R : PTerm) :
    (respType σ τ f R).shiftC1 = respType σ.shiftC1 τ.shiftC1 f.shiftC1 R.shiftC1 :=
  ren_respType id Nat.succ σ τ f R
@[simp, grind =] theorem subst_respType (σt σc : ℕ → PTerm) (σ τ f R : PTerm) :
    (respType σ τ f R).subst σt σc =
      respType (σ.subst σt σc) (τ.subst σt σc) (f.subst σt σc) (R.subst σt σc) := by
  simp only [respType_def, subst_pi_term, subst_arr, subst_app, subst_leibnizEq, subst_tvar,
    liftSubstT_zero, liftSubstT_succ, shiftT1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substT0_respType (a σ τ f R : PTerm) :
    PTerm.substT0 a (respType σ τ f R) =
      respType (PTerm.substT0 a σ) (PTerm.substT0 a τ) (PTerm.substT0 a f) (PTerm.substT0 a R) :=
  by rw [substT0_def, subst_respType, ← substT0_def, ← substT0_def, ← substT0_def, ← substT0_def]
@[simp, grind =] theorem substC0_respType (P σ τ f R : PTerm) :
    PTerm.substC0 P (respType σ τ f R) =
      respType (PTerm.substC0 P σ) (PTerm.substC0 P τ) (PTerm.substC0 P f) (PTerm.substC0 P R) :=
  by rw [substC0_def, subst_respType, ← substC0_def, ← substC0_def, ← substC0_def, ← substC0_def]
/-- Formation of `respType σ τ f R : ⋆`. -/
theorem hasType_respType {Γ : Ctx} {σ τ f R : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) (hf : HasType Γ f (arr σ τ))
    (hR : HasType Γ R (relType σ)) : HasType Γ (respType σ τ f R) .star := by
  have hσ1 := HasType.weakTerm hσ hσ
  have hx := HasType.weakTerm (.varTerm hσ) hσ1; have hy := HasType.varTerm hσ1
  have hf2 : HasType ((.term, σ.shiftT1) :: (.term, σ) :: Γ) f.shiftT1.shiftT1
      (arr σ.shiftT1.shiftT1 τ.shiftT1.shiftT1) := by
    simpa only [shiftT1_arr] using HasType.weakTerm (.weakTerm hf hσ) hσ1
  have hR2 : HasType ((.term, σ.shiftT1) :: (.term, σ) :: Γ) R.shiftT1.shiftT1
      (arr σ.shiftT1.shiftT1 (arr σ.shiftT1.shiftT1 .star)) := by
    simpa only [relType_def, shiftT1_arr, shiftT1_star] using HasType.weakTerm (.weakTerm hR hσ) hσ1
  exact .piTT hσ (.piTT hσ1 (.arrTT (HasType.app_arr (HasType.app_arr hR2 hx) hy)
    (hasType_leibnizEq (.weakTerm (.weakTerm hτ hσ) hσ1) (HasType.app_arr hf2 hx)
      (HasType.app_arr hf2 hy))))

/-- Definable polymorphic quotient type
$\mathsf{quot}\ \sigma\ R := \Pi C : \star.\, \Pi f : \sigma \to C.\, \mathsf{Resp}\ f\ R \to C$
(Definition 2.6, `SBpaper.tex`, line 793). -/
@[expose] def polymQuotType (σ R : PTerm) : PTerm :=
  .pi .ctor .star (.pi .term (arr σ.shiftC1 (.cvar 0))
    (arr (respType σ.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftC1.shiftT1) (.cvar 0)))
theorem polymQuotType_def (σ R : PTerm) : polymQuotType σ R =
    .pi .ctor .star (.pi .term (arr σ.shiftC1 (.cvar 0))
      (arr (respType σ.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftC1.shiftT1) (.cvar 0))) := rfl
@[simp, grind =] theorem ren_polymQuotType (ft fc : ℕ → ℕ) (σ R : PTerm) :
    (polymQuotType σ R).ren ft fc = polymQuotType (σ.ren ft fc) (R.ren ft fc) := by
  simp only [polymQuotType_def, ren_pi_ctor, ren_pi_term, ren_star, ren_arr, ren_respType,
    ren_cvar, ren_tvar, liftRen_zero, shiftT1_def, shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_polymQuotType (σ R : PTerm) :
    (polymQuotType σ R).shiftT1 = polymQuotType σ.shiftT1 R.shiftT1 :=
  ren_polymQuotType Nat.succ id σ R
@[simp, grind =] theorem shiftC1_polymQuotType (σ R : PTerm) :
    (polymQuotType σ R).shiftC1 = polymQuotType σ.shiftC1 R.shiftC1 :=
  ren_polymQuotType id Nat.succ σ R
@[simp, grind =] theorem subst_polymQuotType (σt σc : ℕ → PTerm) (σ R : PTerm) :
    (polymQuotType σ R).subst σt σc = polymQuotType (σ.subst σt σc) (R.subst σt σc) := by
  simp only [polymQuotType_def, subst_pi_ctor, subst_pi_term, subst_star, subst_arr,
    subst_respType, subst_cvar, subst_tvar, liftSubstT_zero, liftSubstC_zero,
    shiftT1_def, shiftC1_def, subst_ren, ren_subst]; rfl

/-- Polymorphic quotient class constructor
$\mathsf{cls} := \lambda d : \sigma.\, \lambda C : \star.\, \lambda f : \sigma \to C.\,
\lambda H : \mathsf{Resp}\ f\ R.\, f\ d$ (Definition 2.6, `SBpaper.tex`, line 795). -/
@[expose] def polymClsTerm (σ R : PTerm) : PTerm :=
  .lam .term σ (.lam .ctor .star (.lam .term (arr σ.shiftT1.shiftC1 (.cvar 0))
    (.lam .term (respType σ.shiftT1.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftT1.shiftC1.shiftT1)
      (.app (.tvar 1) (.tvar 2)))))
theorem polymClsTerm_def (σ R : PTerm) : polymClsTerm σ R =
    .lam .term σ (.lam .ctor .star (.lam .term (arr σ.shiftT1.shiftC1 (.cvar 0))
      (.lam .term (respType σ.shiftT1.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftT1.shiftC1.shiftT1)
        (.app (.tvar 1) (.tvar 2))))) := rfl
@[simp, grind =] theorem subst_polymClsTerm (σt σc : ℕ → PTerm) (σ R : PTerm) :
    (polymClsTerm σ R).subst σt σc = polymClsTerm (σ.subst σt σc) (R.subst σt σc) := by
  simp only [polymClsTerm_def, subst_lam_term, subst_lam_ctor, subst_star, subst_arr,
    subst_respType, subst_app, subst_cvar, subst_tvar, liftSubstT_zero, liftSubstT_succ,
    liftSubstC_zero, shiftT1_def, shiftC1_def, subst_ren, ren_subst]; rfl

/-- Polymorphic quotient recursor
$\mathsf{Rec}^{\mathsf{Quot}} := \lambda C : \star.\, \lambda f : \sigma \to C.\,
\lambda H : \mathsf{Resp}\ f\ R.\, \lambda q : \sigma / R.\, q\ C\ f\ H$
(Definition 2.6, `SBpaper.tex`, line 801). -/
@[expose] def polymRecQuotTerm (σ R : PTerm) : PTerm :=
  .lam .ctor .star (.lam .term (arr σ.shiftC1 (.cvar 0))
    (.lam .term (respType σ.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftC1.shiftT1)
      (.lam .term (polymQuotType σ R).shiftC1.shiftT1.shiftT1
        (.app (.app (.app (.tvar 0) (.cvar 0)) (.tvar 2)) (.tvar 1)))))
theorem polymRecQuotTerm_def (σ R : PTerm) : polymRecQuotTerm σ R =
    .lam .ctor .star (.lam .term (arr σ.shiftC1 (.cvar 0))
      (.lam .term (respType σ.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftC1.shiftT1)
        (.lam .term (polymQuotType σ R).shiftC1.shiftT1.shiftT1
          (.app (.app (.app (.tvar 0) (.cvar 0)) (.tvar 2)) (.tvar 1))))) := rfl
@[simp, grind =] theorem subst_polymRecQuotTerm (σt σc : ℕ → PTerm) (σ R : PTerm) :
    (polymRecQuotTerm σ R).subst σt σc = polymRecQuotTerm (σ.subst σt σc) (R.subst σt σc) := by
  rw [polymRecQuotTerm_def, polymRecQuotTerm_def, shiftC1_polymQuotType, shiftT1_polymQuotType,
    shiftT1_polymQuotType]
  simp only [subst_lam_ctor, subst_lam_term, subst_star, subst_arr, subst_respType,
    subst_polymQuotType, subst_app, subst_cvar, subst_tvar, liftSubstT_zero, liftSubstT_succ,
    liftSubstC_zero, shiftT1_cvar, shiftT1_tvar]
  have h1 := subst_shiftC1_under σt σc σ
  have h2 := subst_shiftC1_shiftT1_under σt σc σ
  have h3 := subst_shiftC1_shiftT1_under σt σc R
  have h4 := subst_shiftC1_shiftT2_under σt σc σ
  have h5 := subst_shiftC1_shiftT2_under σt σc R
  rw [h1, h2, h3, h4, h5, shiftC1_polymQuotType, shiftT1_polymQuotType, shiftT1_polymQuotType]

/-- Simultaneous constructor substitution environment mapping `cvar 0 ↦ R` and `cvar 1 ↦ σ`. -/
@[expose] def substQuotEnv (σ R : PTerm) : ℕ → PTerm
  | 0 => R
  | 1 => σ
  | n + 2 => .cvar n

@[simp, grind =] theorem substQuotEnv_zero (σ R : PTerm) : substQuotEnv σ R 0 = R := rfl
@[simp, grind =] theorem substQuotEnv_one (σ R : PTerm) : substQuotEnv σ R 1 = σ := rfl
@[simp, grind =] theorem substQuotEnv_add_two (σ R : PTerm) (n : ℕ) :
    substQuotEnv σ R (n + 2) = .cvar n := rfl

/-- Instantiates a parametric quotient body `quotBody` (typed in
`[(.ctor, relType (.cvar 0)), (.ctor, .star)]`) at type `σ` and relation `R`. -/
@[expose] def substQuot (quotBody σ R : PTerm) : PTerm := quotBody.subst tvar (substQuotEnv σ R)
theorem substQuot_def (quotBody σ R : PTerm) :
    substQuot quotBody σ R = quotBody.subst tvar (substQuotEnv σ R) := rfl

private abbrev Γ₀_rel : Ctx := [(.ctor, relType (.cvar 0)), (.ctor, .star)]
private lemma wf_rel : WfCtx Γ₀_rel := .consCtor (hasType_relType hc0_one)
private lemma hσ_rel : HasType Γ₀_rel (.cvar 1) .star := .var_lookupCtor wf_rel rfl
private lemma hR_rel : HasType Γ₀_rel (.cvar 0) (relType (.cvar 1)) := .var_lookupCtor wf_rel rfl
private lemma inst_ctor_rel {Γ : Ctx} {M T σ R : PTerm}
    (h0 : HasType Γ₀_rel M T) (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ)) :
    HasType Γ (M.subst tvar (substQuotEnv σ R)) (T.subst tvar (substQuotEnv σ R)) :=
  h0.subst hσ.wfCtx (fun _ _ hk ↦ nomatch hk) (fun n A hk ↦ by
    match n with
    | 0 => simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hk; subst hk; exact hR
    | 1 => simp only [lookupCtor_cons_ctor_succ, lookupCtor_cons_ctor_zero, Option.map_some,
        Option.some.injEq] at hk; subst hk; exact hσ
    | _ + 2 => cases hk)

/-- Formation of `polymQuotType σ R : ⋆`. -/
theorem hasType_polymQuotType {Γ : Ctx} {σ R : PTerm}
    (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ)) :
    HasType Γ (polymQuotType σ R) .star := by
  let Γ₁ : Ctx := (.ctor, .star) :: Γ₀_rel
  have hΓ₁ : WfCtx Γ₁ := .consCtor wf_rel.hasType_star
  have hc0 : HasType Γ₁ (.cvar 0) .star := .var_lookupCtor hΓ₁ rfl
  have hc2 : HasType Γ₁ (.cvar 2) .star := .var_lookupCtor hΓ₁ rfl
  have hF : HasType Γ₁ (arr (.cvar 2) (.cvar 0)) .star := .arrTT hc2 hc0
  have hΓ₂ : WfCtx ((.term, arr (.cvar 2) (.cvar 0)) :: Γ₁) := .consTerm hF
  have h0 : HasType Γ₀_rel (polymQuotType (.cvar 1) (.cvar 0)) .star :=
    .piCT wf_rel.hasType_star (.piTT hF (.arrTT (hasType_respType (.weakTerm hc2 hF)
      (.weakTerm hc0 hF) (.varTerm hF) (.var_lookupCtor (n := 1) hΓ₂ rfl)) (.weakTerm hc0 hF)))
  simpa only [subst_polymQuotType, subst_cvar, subst_star, substQuotEnv_zero, substQuotEnv_one]
    using inst_ctor_rel h0 hσ hR

/-- Typing of `polymClsTerm`: $\Gamma \vdash \mathsf{cls} : \sigma \to \mathsf{quot}\ \sigma\ R$. -/
theorem hasType_polymClsTerm {Γ : Ctx} {σ R : PTerm}
    (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ)) :
    HasType Γ (polymClsTerm σ R) (arr σ (polymQuotType σ R)) := by
  have hQ := hasType_polymQuotType hσ_rel hR_rel
  let Γ₂ : Ctx := (.ctor, .star) :: (.term, .cvar 1) :: Γ₀_rel
  have hΓ₂ : WfCtx Γ₂ := .consCtor (WfCtx.consTerm hσ_rel).hasType_star
  have hc0 : HasType Γ₂ (.cvar 0) .star := .var_lookupCtor hΓ₂ rfl
  have hF : HasType Γ₂ (arr (.cvar 2) (.cvar 0)) .star :=
    .arrTT (.var_lookupCtor hΓ₂ rfl) hc0
  let Γ₃ : Ctx := (.term, arr (.cvar 2) (.cvar 0)) :: Γ₂
  have hΓ₃ : WfCtx Γ₃ := .consTerm hF
  have hResp := hasType_respType (.var_lookupCtor (n := 2) hΓ₃ rfl) (.weakTerm hc0 hF)
    (.varTerm hF) (.var_lookupCtor (n := 1) hΓ₃ rfl)
  have hΓ₄ : WfCtx ((.term, respType (.cvar 2) (.cvar 0) (.tvar 0) (.cvar 1)) :: Γ₃) :=
    .consTerm hResp
  have h0 : HasType Γ₀_rel (polymClsTerm (.cvar 1) (.cvar 0))
      (arr (.cvar 1) (polymQuotType (.cvar 1) (.cvar 0))) :=
    .lam_arrTT hσ_rel hQ (.lamCtor (.weakTerm hQ hσ_rel) isSort_star
      (.lamTerm (.piTT hF (.arrTT hResp (.weakTerm hc0 hF))) isSort_star
        (.lam_arrTT hResp (.weakTerm hc0 hF) (HasType.app_arr (.var_lookupTerm (n := 1) hΓ₄ rfl)
          (.var_lookupTerm (n := 2) hΓ₄ rfl)))))
  simpa only [subst_polymClsTerm, subst_arr, subst_polymQuotType, subst_cvar, substQuotEnv_zero,
    substQuotEnv_one] using inst_ctor_rel h0 hσ hR

/-- Typing of `polymRecQuotTerm`: $\Gamma \vdash \mathsf{Rec}^{\mathsf{Quot}} :
\Pi C : \star.\, \Pi f : \sigma \to C.\, \mathsf{Resp}\ f\ R \to \mathsf{quot}\ \sigma\ R \to C$. -/
theorem hasType_polymRecQuotTerm {Γ : Ctx} {σ R : PTerm}
    (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ)) :
    HasType Γ (polymRecQuotTerm σ R) (.pi .ctor .star (.pi .term (arr σ.shiftC1 (.cvar 0))
      (arr (respType σ.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftC1.shiftT1)
        (arr (polymQuotType σ R).shiftC1.shiftT1 (.cvar 0))))) := by
  let Γ₁ : Ctx := (.ctor, .star) :: Γ₀_rel
  have hΓ₁ : WfCtx Γ₁ := .consCtor wf_rel.hasType_star
  have hc0 : HasType Γ₁ (.cvar 0) .star := .var_lookupCtor hΓ₁ rfl
  have hc2 : HasType Γ₁ (.cvar 2) .star := .var_lookupCtor hΓ₁ rfl
  have hQ1 := hasType_polymQuotType hc2 (.var_lookupCtor (n := 1) hΓ₁ rfl)
  have hF := HasType.arrTT hc2 hc0
  let Γ₂ : Ctx := (.term, arr (.cvar 2) (.cvar 0)) :: Γ₁
  have hΓ₂ : WfCtx Γ₂ := .consTerm hF
  have hc0_2 := HasType.weakTerm hc0 hF; have hQ2 := HasType.weakTerm hQ1 hF
  have hResp := hasType_respType (.weakTerm hc2 hF) hc0_2 (.varTerm hF)
    (.var_lookupCtor (n := 1) hΓ₂ rfl)
  have hQ3 := HasType.weakTerm hQ2 hResp; have hc0_3 := HasType.weakTerm hc0_2 hResp
  let Γ₄ : Ctx := (.term, polymQuotType (.cvar 2) (.cvar 1)) ::
    (.term, respType (.cvar 2) (.cvar 0) (.tvar 0) (.cvar 1)) :: Γ₂
  have hΓ₄ : WfCtx Γ₄ := .consTerm hQ3
  have hqC : HasType Γ₄ (.app (.tvar 0) (.cvar 0)) (.pi .term (arr (.cvar 2) (.cvar 0))
      (arr (respType (.cvar 2) (.cvar 0) (.tvar 0) (.cvar 1)) (.cvar 0))) :=
    HasType.appCtor (.varTerm hQ3) (.var_lookupCtor (n := 0) hΓ₄ rfl)
  have hqCf : HasType Γ₄ (.app (.app (.tvar 0) (.cvar 0)) (.tvar 2))
      (arr (respType (.cvar 2) (.cvar 0) (.tvar 2) (.cvar 1)) (.cvar 0)) := by
    simpa only [substT0_arr, substT0_respType, substT0_cvar, substT0_tvar_zero] using
      HasType.appTerm hqC (.var_lookupTerm (n := 2) hΓ₄ rfl)
  have h0 : HasType Γ₀_rel (polymRecQuotTerm (.cvar 1) (.cvar 0))
      (.pi .ctor .star (.pi .term (arr (.cvar 2) (.cvar 0))
        (arr (respType (.cvar 2) (.cvar 0) (.tvar 0) (.cvar 1))
          (arr (polymQuotType (.cvar 2) (.cvar 1)) (.cvar 0))))) :=
    .lamCtor (.piCT wf_rel.hasType_star (.piTT hF (.arrTT hResp (.arrTT hQ2 hc0_2)))) isSort_star
      (.lamTerm (.piTT hF (.arrTT hResp (.arrTT hQ2 hc0_2))) isSort_star
        (.lam_arrTT hResp (.arrTT hQ2 hc0_2) (.lam_arrTT hQ3 hc0_3
          (HasType.app_arr hqCf (.var_lookupTerm (n := 1) hΓ₄ rfl)))))
  simpa only [subst_polymRecQuotTerm, subst_pi_ctor, subst_pi_term, subst_star, subst_arr,
    subst_respType, subst_polymQuotType, subst_cvar, subst_tvar, liftSubstT_zero, liftSubstC_zero,
    liftSubstC_succ, shiftT1_polymQuotType, shiftC1_polymQuotType, shiftT1_cvar, substQuotEnv_zero,
    substQuotEnv_one] using inst_ctor_rel h0 hσ hR

/-- $\beta$-rule $\mathsf{Rec}^{\mathsf{Quot}}\ C\ f\ H\ (\mathsf{cls}\ d) =_\beta f\ d$
(Definition 2.6, `SBpaper.tex`, line 804). -/
theorem betaConv_polymRecQuotTerm_polymClsTerm (σ R C f H d : PTerm) :
    BetaConv (.app (.app (.app (.app (polymRecQuotTerm σ R) C) f) H) (.app (polymClsTerm σ R) d))
      (.app f d) := by
  have h0 : BetaConv (.app (.app (.app (.app (polymRecQuotTerm (.cvar 0) (.cvar 1)) (.cvar 2))
      (.tvar 0)) (.tvar 1)) (.app (polymClsTerm (.cvar 0) (.cvar 1)) (.tvar 2)))
      (.app (.tvar 0) (.tvar 2)) :=
    stepApp1 (stepApp1 (stepApp1 (stepC (.refl _)) (stepT (.refl _))) (stepT (.refl _)))
      (stepT (stepApp1 (stepApp1 (stepApp1 (stepT (.refl _)) (stepC (.refl _)))
        (stepT (.refl _))) (stepT (.refl _))))
  simpa only [subst_app, subst_polymRecQuotTerm, subst_polymClsTerm, subst_cvar, subst_tvar] using
    h0.subst (σt := fun | 0 => f | 1 => H | _ => d) (σc := fun | 0 => σ | 1 => R | _ => C)
      (fun _ ↦ .refl _) (fun _ ↦ .refl _)

/-- **Parametric quotient specification** in $\lambda P2$ (Definition 2.7, items 1–5,
`SBpaper.tex`, lines 832–845). Note that $R : \alpha \to \alpha \to \star$ has sort
$\mathsf{Kind}$, so $\alpha$ and $R$ are constructor variables (`cvar 1` and `cvar 0`). -/
structure ParametricQuotientSpec : Type where
  /-- Item 1: open quotient type expression $\alpha / R$ in context $\alpha : \star, R :
  \alpha \to \alpha \to \star$. -/
  quotBody : PTerm
  quotBody_ty : HasType [(.ctor, relType (.cvar 0)), (.ctor, .star)] quotBody .star
  /-- Item 2: polymorphic class constructor $\mathsf{cls} : \Pi \alpha : \star.\,
  \Pi R : (\alpha \to \alpha \to \star).\, \alpha \to \alpha / R$. -/
  clsTerm : PTerm
  clsTerm_ty : HasType [] clsTerm
    (.pi .ctor .star (.pi .ctor (relType (.cvar 0)) (arr (.cvar 1) quotBody)))
  /-- Item 3: related elements map to Leibniz-equal classes. -/
  cls_eq : ∀ (Γ : Ctx) (σ R : PTerm), HasType Γ σ .star → HasType Γ R (relType σ) →
    ∃ eqProof : PTerm, HasType Γ eqProof (.pi .term σ (.pi .term σ.shiftT1
      (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
        (leibnizEq ((substQuot quotBody σ R).shiftT1.shiftT1)
          (.app (.app (.app clsTerm σ.shiftT1.shiftT1) R.shiftT1.shiftT1) (.tvar 1))
          (.app (.app (.app clsTerm σ.shiftT1.shiftT1) R.shiftT1.shiftT1) (.tvar 0))))))
  /-- Item 4: quotient recursor $\mathsf{Rec}^{\mathsf{Quot}}$. -/
  recQuot : Ctx → PTerm → PTerm → PTerm → PTerm → PTerm → PTerm
  recQuot_ty : ∀ (Γ : Ctx) (σ R τ f p : PTerm),
    HasType Γ σ .star → HasType Γ R (relType σ) → HasType Γ τ .star →
    HasType Γ f (arr σ τ) → HasType Γ p (respType σ τ f R) →
    HasType Γ (recQuot Γ σ R τ f p) (arr (substQuot quotBody σ R) τ)
  /-- Item 5: quotient $\beta$-rule $\widehat{f}\ (\mathsf{cls}\ \sigma\ R\ x) =_\beta f\ x$. -/
  recQuot_beta : ∀ (Γ : Ctx) (σ R τ f p x : PTerm),
    HasType Γ σ .star → HasType Γ R (relType σ) → HasType Γ τ .star →
    HasType Γ f (arr σ τ) → HasType Γ p (respType σ τ f R) → HasType Γ x σ →
    BetaConv (.app (recQuot Γ σ R τ f p) (.app (.app (.app clsTerm σ) R) x)) (.app f x)

/-- **Strong parametric quotient specification** in $\lambda P2$ (Definition 2.7, items 1–6,
`SBpaper.tex`, lines 846–854). -/
structure StrongParametricQuotientSpec : Type extends ParametricQuotientSpec where
  /-- Item 6: dependent quotient induction operator $\mathsf{Ind}^{\mathsf{Quot}}$. -/
  indQuot : Ctx → PTerm → PTerm → PTerm → PTerm → PTerm
  indQuot_ty : ∀ (Γ : Ctx) (σ R P t : PTerm),
    HasType Γ σ .star → HasType Γ R (relType σ) →
    HasType Γ P (arr (substQuot quotBody σ R) .star) →
    HasType Γ t (.pi .term σ (.app P.shiftT1
      (.app (.app (.app clsTerm σ.shiftT1) R.shiftT1) (.tvar 0)))) →
    HasType Γ (indQuot Γ σ R P t) (.pi .term (substQuot quotBody σ R) (.app P.shiftT1 (.tvar 0)))

/-- Instantiating `Q.quotBody` at well-typed `(σ, R)` yields a well-formed type `σ / R : ⋆`. -/
theorem ParametricQuotientSpec.hasType_substQuot (Q : ParametricQuotientSpec) {Γ : Ctx}
    {σ R : PTerm} (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ)) :
    HasType Γ (substQuot Q.quotBody σ R) .star := inst_ctor_rel Q.quotBody_ty hσ hR

/-- `Q.clsTerm` is closed under simultaneous substitution. -/
theorem ParametricQuotientSpec.subst_clsTerm (Q : ParametricQuotientSpec) (σt σc : ℕ → PTerm) :
    Q.clsTerm.subst σt σc = Q.clsTerm := by
  rw [Q.clsTerm_ty.subst_congr_lookup (σt₂ := tvar) (σc₂ := cvar)
    (fun _ _ hk ↦ nomatch hk) (fun _ _ hk ↦ nomatch hk), subst_id]

/-- `Q.clsTerm` is closed under renaming. -/
theorem ParametricQuotientSpec.ren_clsTerm (Q : ParametricQuotientSpec) (ft fc : ℕ → ℕ) :
    Q.clsTerm.ren ft fc = Q.clsTerm := by
  rw [← subst_id Q.clsTerm, ren_subst, Q.subst_clsTerm, subst_id]

/-- `substQuot Q.quotBody` commutes with simultaneous substitution. -/
theorem ParametricQuotientSpec.subst_substQuot (Q : ParametricQuotientSpec)
    (τt τc : ℕ → PTerm) (σ R : PTerm) :
    (substQuot Q.quotBody σ R).subst τt τc = substQuot Q.quotBody (σ.subst τt τc) (R.subst τt τc) :=
  by
    rw [substQuot_def, substQuot_def, subst_subst]
    exact Q.quotBody_ty.subst_congr_lookup (fun _ _ hk ↦ nomatch hk)
      (fun | 0, _, _ => rfl | 1, _, _ => rfl | _ + 2, _, hk => nomatch hk)

/-- `substQuot Q.quotBody` commutes with renaming. -/
theorem ParametricQuotientSpec.ren_substQuot (Q : ParametricQuotientSpec)
    (ft fc : ℕ → ℕ) (σ R : PTerm) :
    (substQuot Q.quotBody σ R).ren ft fc = substQuot Q.quotBody (σ.ren ft fc) (R.ren ft fc) := by
  rw [← subst_id (substQuot Q.quotBody σ R), ren_subst, Q.subst_substQuot]
  simp only [← ren_subst, subst_id]

/-- Applying `Q.clsTerm` to `σ` and `R` yields a term of type `arr σ (substQuot Q.quotBody σ R)`. -/
theorem ParametricQuotientSpec.hasType_app_clsTerm (Q : ParametricQuotientSpec) {Γ : Ctx}
    {σ R : PTerm} (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ)) :
    HasType Γ (.app (.app Q.clsTerm σ) R) (arr σ (substQuot Q.quotBody σ R)) := by
  have h1 : HasType Γ (.app Q.clsTerm σ) (.pi .ctor (relType σ)
      (arr σ.shiftC1 (Q.quotBody.subst (fun n ↦ (tvar n).shiftC1) (liftSubstC (substC0Env σ))))) :=
    by simpa only [substC0_def, subst_pi_ctor, subst_relType, subst_arr, subst_cvar,
      substC0Env_zero, liftSubstC_succ] using
      HasType.appCtor (hσ.wfCtx.hasType_of_nil Q.clsTerm_ty) hσ
  have hsub : PTerm.substC0 R
      (Q.quotBody.subst (fun n ↦ (tvar n).shiftC1) (liftSubstC (substC0Env σ))) =
      substQuot Q.quotBody σ R := by
    rw [substC0_def, subst_subst, substQuot_def]
    exact Q.quotBody_ty.subst_congr_lookup (fun _ _ hk ↦ nomatch hk)
      (fun | 0, _, _ => rfl | 1, _, _ => by simp only [liftSubstC_succ, substC0Env_zero,
          ← substC0_def, substC0_shiftC1, substQuotEnv_one] | _ + 2, _, hk => nomatch hk)
  simpa only [substC0_arr, substC0_shiftC1, hsub] using HasType.appCtor h1 hR

/-- Non-vacuity of items (1) and (2) of Definition 2.7: `polymQuotType (.cvar 1) (.cvar 0)` is
well-typed in `[(.ctor, relType (.cvar 0)), (.ctor, .star)]`. -/
theorem polymQuotBody_hasType : HasType [(.ctor, relType (.cvar 0)), (.ctor, .star)]
    (polymQuotType (.cvar 1) (.cvar 0)) .star :=
  hasType_polymQuotType hσ_rel hR_rel

/-- Non-vacuity of item (2) of Definition 2.7: the polymorphic class constructor for
`polymQuotType` inhabits `.pi .ctor .star (.pi .ctor (relType (.cvar 0)) (arr (.cvar 1) ...))`. -/
theorem polymClsPoly_hasType : HasType []
    (.lam .ctor .star (.lam .ctor (relType (.cvar 0)) (polymClsTerm (.cvar 1) (.cvar 0))))
    (.pi .ctor .star (.pi .ctor (relType (.cvar 0))
      (arr (.cvar 1) (polymQuotType (.cvar 1) (.cvar 0))))) :=
  .lamCtor (.piCT .ax (.piCT (hasType_relType hc0_one) (.arrTT hσ_rel polymQuotBody_hasType)))
    isSort_star (.lamCtor (.piCT (hasType_relType hc0_one) (.arrTT hσ_rel polymQuotBody_hasType))
      isSort_star (hasType_polymClsTerm hσ_rel hR_rel))

/-- **Non-parametric effective strong quotient** for a fixed closed carrier `σ` and relation `R`
(Example 2.8, `SBpaper.tex`, lines 889–902). -/
structure NonParametricEffectiveStrongQuotient (σ R : PTerm) : Type where
  /-- Well-formedness of carrier type `σ : ⋆`. -/
  σ_ty : HasType [] σ .star
  /-- Well-formedness of relation `R : σ → σ → ⋆`. -/
  R_ty : HasType [] R (relType σ)
  /-- Quotient type `σ / R : ⋆`. -/
  quot : PTerm
  quot_ty : HasType [] quot .star
  /-- Class map `cls : σ → σ / R`. -/
  cls : PTerm
  cls_ty : HasType [] cls (arr σ quot)
  /-- Proof term witnessing `R x y → cls x =_{σ / R} cls y`. -/
  clsEqTerm : PTerm
  cls_eq : HasType [] clsEqTerm (.pi .term σ (.pi .term σ.shiftT1
    (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
      (leibnizEq quot.shiftT1.shiftT1 (.app cls.shiftT1.shiftT1 (.tvar 1))
        (.app cls.shiftT1.shiftT1 (.tvar 0))))))
  /-- Recursor term `Rec^Quot` for lifting relation-respecting functions. -/
  recQuotTerm : PTerm
  recQuot_ty : HasType [] recQuotTerm (.pi .ctor .star (.pi .term (arr σ.shiftC1 (.cvar 0))
    (arr (respType σ.shiftC1.shiftT1 (.cvar 0) (.tvar 0) R.shiftC1.shiftT1)
      (arr quot.shiftC1.shiftT1 (.cvar 0)))))
  recQuot_beta : ∀ (τ f p x : PTerm),
    BetaConv (.app (.app (.app (.app recQuotTerm τ) f) p) (.app cls x)) (.app f x)
  /-- Dependent quotient induction term `Ind^Quot`. -/
  indQuotTerm : PTerm
  indQuot_ty : HasType [] indQuotTerm (.pi .ctor (arr quot .star)
    (arr (.pi .term σ.shiftC1 (.app (.cvar 0) (.app cls.shiftC1 (.tvar 0))))
      (.pi .term quot.shiftC1 (.app (.cvar 0) (.tvar 0)))))
  /-- Effectiveness witness `cls x =_{σ / R} cls y → R x y`. -/
  effectiveTerm : PTerm
  effective : HasType [] effectiveTerm (.pi .term σ (.pi .term σ.shiftT1
    (arr (leibnizEq quot.shiftT1.shiftT1 (.app cls.shiftT1.shiftT1 (.tvar 1))
        (.app cls.shiftT1.shiftT1 (.tvar 0)))
      (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0)))))

/-- Leibniz equality relation $\lambda x, y : \mathsf{nat}.\, x =_{\mathsf{nat}} y$ on Church
numerals (Example 2.8, `SBpaper.tex`, line 890). -/
@[expose] def natLeibnizRel : PTerm :=
  .lam .term natType (.lam .term natType (leibnizEq natType (.tvar 1) (.tvar 0)))
theorem natLeibnizRel_def :
    natLeibnizRel = .lam .term natType (.lam .term natType (leibnizEq natType (.tvar 1) (.tvar 0)))
    := rfl

private lemma hasType_natLeibnizRel : HasType [] natLeibnizRel (relType natType) := by
  have hN := hasType_natType; have hN1 := HasType.weakTerm hN hN
  exact .lam_arrTK hN (.arrTK hN .ax) (.lam_arrTK hN1 (WfCtx.consTerm hN).hasType_star
    (hasType_leibnizEq (.weakTerm hN1 hN1) (.weakTerm (.varTerm hN) hN1) (.varTerm hN1)))

private lemma betaConv_natLeibnizRel_id (x y : PTerm) :
    BetaConv (.app (.app natLeibnizRel x) y)
      (leibnizEq natType (.app (idTerm natType) x) (.app (idTerm natType) y)) := by
  have h0 : BetaConv (.app (.app natLeibnizRel (.tvar 0)) (.tvar 1))
      (leibnizEq natType (.tvar 0) (.tvar 1)) := stepApp1 (stepT (.refl _)) (stepT (.refl _))
  have h1 : BetaConv (.app (.app natLeibnizRel x) y) (leibnizEq natType x y) := by
    simpa only [natLeibnizRel_def, subst_app, subst_lam_term, subst_leibnizEq, subst_natType,
      subst_tvar, liftSubstT_zero, liftSubstT_succ, shiftT1_tvar] using
      h0.subst (σt := fun | 0 => x | _ => y) (σc := cvar) (fun _ ↦ .refl _) (fun _ ↦ .refl _)
  exact h1.trans (.leibnizEq (.refl natType) (betaConv_app_idTerm natType x).symm
    (betaConv_app_idTerm natType y).symm)

private lemma substT0_idTerm (a σ : PTerm) :
    PTerm.substT0 a (idTerm σ) = idTerm (PTerm.substT0 a σ) := by
  rw [substT0_def, subst_idTerm, ← substT0_def]

/-- **Example 2.8** (`SBpaper.tex`, lines 889–902): `natType` modulo `natLeibnizRel` with
$\mathsf{cls} := \mathsf{I}_{\mathsf{nat}}$ is a non-parametric effective strong quotient in
$\lambda P2$. -/
def trivNatQuotient : NonParametricEffectiveStrongQuotient natType natLeibnizRel where
  σ_ty := hasType_natType
  R_ty := hasType_natLeibnizRel
  quot := natType
  quot_ty := hasType_natType
  cls := idTerm natType
  cls_ty := hasType_idTerm hasType_natType
  clsEqTerm := .lam .term natType (.lam .term natType
    (.lam .term (.app (.app natLeibnizRel (.tvar 1)) (.tvar 0)) (.tvar 0)))
  cls_eq := by
    have hN := hasType_natType; have hN1 := HasType.weakTerm hN hN
    let Γ₂ : Ctx := [(.term, natType), (.term, natType)]
    have hΓ₂ : WfCtx Γ₂ := .consTerm hN1
    have hx := HasType.weakTerm (.varTerm hN) hN1; have hy := HasType.varTerm hN1
    have hRxy := HasType.app_arr (HasType.app_arr (hΓ₂.hasType_of_nil hasType_natLeibnizRel) hx) hy
    have hId := hasType_idTerm hΓ₂.hasType_natType
    have hEq := hasType_leibnizEq hΓ₂.hasType_natType (HasType.app_arr hId hx)
      (HasType.app_arr hId hy)
    exact .lamTerm (.piTT hN (.piTT hN1 (.arrTT hRxy hEq))) isSort_star
      (.lamTerm (.piTT hN1 (.arrTT hRxy hEq)) isSort_star (.lam_arrTT hRxy hEq
        (.conv (.varTerm hRxy) (.weakTerm hEq hRxy) isSort_star
          (betaConv_natLeibnizRel_id (.tvar 2) (.tvar 1)))))
  recQuotTerm := .lam .ctor .star (.lam .term (arr natType (.cvar 0))
    (.lam .term (respType natType (.cvar 0) (.tvar 0) natLeibnizRel) (.tvar 1)))
  recQuot_ty := by
    have hc0 : HasType [(.ctor, .star)] (.cvar 0) .star := .varCtor .ax
    have hF := HasType.arrTT hc0.wfCtx.hasType_natType hc0
    have hΓ₂ : WfCtx [(.term, arr natType (.cvar 0)), (.ctor, .star)] := .consTerm hF
    have hResp := hasType_respType hΓ₂.hasType_natType (.weakTerm hc0 hF) (.varTerm hF)
      (hΓ₂.hasType_of_nil hasType_natLeibnizRel)
    exact .lamCtor (.piCT .ax (.piTT hF (.arrTT hResp (.weakTerm hF hF)))) isSort_star
      (.lamTerm (.piTT hF (.arrTT hResp (.weakTerm hF hF))) isSort_star
        (.lam_arrTT hResp (.weakTerm hF hF) (.weakTerm (.varTerm hF) hResp)))
  recQuot_beta τ f p x := by
    have h0 : BetaConv (.app (.app (.app (.app (.lam .ctor .star (.lam .term (arr natType (.cvar 0))
        (.lam .term (respType natType (.cvar 0) (.tvar 0) natLeibnizRel) (.tvar 1)))) (.cvar 0))
        (.tvar 0)) (.tvar 1)) (.app (idTerm natType) (.tvar 2))) (.app (.tvar 0) (.tvar 2)) :=
      (BetaConv.app (stepApp1 (stepApp1 (stepC (.refl _)) (stepT (.refl _))) (stepT (.refl _)))
        (betaConv_app_idTerm natType (.tvar 2)))
    simpa only [natLeibnizRel_def, subst_app, subst_lam_ctor, subst_lam_term, subst_star, subst_arr,
      subst_respType, subst_leibnizEq, subst_idTerm, subst_natType, subst_cvar, subst_tvar,
      liftSubstT_zero, liftSubstT_succ, liftSubstC_zero, shiftT1_cvar, shiftT1_tvar] using
      h0.subst (σt := fun | 0 => f | 1 => p | _ => x) (σc := fun _ ↦ τ)
        (fun _ ↦ .refl _) (fun _ ↦ .refl _)
  indQuotTerm := .lam .ctor (arr natType .star)
    (.lam .term (.pi .term natType (.app (.cvar 0) (.app (idTerm natType) (.tvar 0))))
      (.lam .term natType (.app (.tvar 1) (.tvar 0))))
  indQuot_ty := by
    have hk : HasType [] (arr natType .star) .box := .arrTK hasType_natType .ax
    let Γ₁ : Ctx := [(.ctor, arr natType .star)]
    have hΓ₁ : WfCtx Γ₁ := .consCtor hk
    have hP : HasType Γ₁ (.cvar 0) (arr natType .star) := .varCtor hk
    have hN1 := hΓ₁.hasType_natType
    have hP2 : HasType ((.term, natType) :: Γ₁) (.cvar 0) (arr natType .star) :=
      by simpa only [shiftT1_cvar, shiftT1_arr, shiftT1_natType, shiftT1_star] using
        HasType.weakTerm hP hN1
    let hHypTy : PTerm := .pi .term natType (.app (.cvar 0) (.app (idTerm natType) (.tvar 0)))
    have hHyp : HasType Γ₁ hHypTy .star := HasType.piTT hN1 (HasType.app_arr hP2
      (HasType.app_arr (hasType_idTerm (WfCtx.consTerm hN1).hasType_natType) (.varTerm hN1)))
    have hGoal := HasType.piTT hN1 (HasType.app_arr hP2 (.varTerm hN1))
    have hN2 := (WfCtx.consTerm hHyp).hasType_natType
    have hΓ₃ : WfCtx ((.term, natType) :: (.term, hHypTy) :: Γ₁) := .consTerm hN2
    have hHyp_shift : hHypTy.shiftT1.shiftT1 = hHypTy := by
      simp only [hHypTy, shiftT1_def, ren_pi_term, ren_natType, ren_app, ren_cvar, ren_idTerm,
        ren_tvar, liftRen_zero, id_eq]
    have ht : HasType ((.term, natType) :: (.term, hHypTy) :: Γ₁) (.tvar 1) hHypTy := by
      simpa only [hHyp_shift] using HasType.var_lookupTerm (n := 1) hΓ₃ rfl
    have hy : HasType ((.term, natType) :: (.term, hHypTy) :: Γ₁) (.tvar 0) natType := .varTerm hN2
    have hty : HasType ((.term, natType) :: (.term, hHypTy) :: Γ₁) (.app (.tvar 1) (.tvar 0))
        (.app (.cvar 0) (.app (idTerm natType) (.tvar 0))) := by
      simpa only [substT0_app, substT0_cvar, substT0_tvar_zero, substT0_idTerm, substT0_natType]
        using HasType.appTerm ht hy
    have hP3 : HasType ((.term, natType) :: (.term, hHypTy) :: Γ₁) (.cvar 0) (arr natType .star) :=
      by simpa only [shiftT1_cvar, shiftT1_arr, shiftT1_natType, shiftT1_star] using
        HasType.weakTerm (HasType.weakTerm hP hHyp) hN2
    have hPy := HasType.app_arr hP3 hy
    simpa only [shiftC1_natType, shiftC1_def, ren_idTerm, ren_natType] using
      HasType.lamCtor (.piCT hk (.arrTT hHyp hGoal)) isSort_star (.lam_arrTT hHyp hGoal
        (.lamTerm (.weakTerm hGoal hHyp) isSort_star
          (.conv hty hPy isSort_star (.app (.refl _) (betaConv_app_idTerm natType (.tvar 0))))))
  effectiveTerm := .lam .term natType (.lam .term natType (.lam .term
    (leibnizEq natType (.app (idTerm natType) (.tvar 1)) (.app (idTerm natType) (.tvar 0)))
    (.tvar 0)))
  effective := by
    have hN := hasType_natType; have hN1 := HasType.weakTerm hN hN
    let Γ₂ : Ctx := [(.term, natType), (.term, natType)]
    have hΓ₂ : WfCtx Γ₂ := .consTerm hN1
    have hx := HasType.weakTerm (.varTerm hN) hN1; have hy := HasType.varTerm hN1
    have hRxy := HasType.app_arr (HasType.app_arr (hΓ₂.hasType_of_nil hasType_natLeibnizRel) hx) hy
    have hId := hasType_idTerm hΓ₂.hasType_natType
    have hEq := hasType_leibnizEq hΓ₂.hasType_natType (HasType.app_arr hId hx)
      (HasType.app_arr hId hy)
    exact .lamTerm (.piTT hN (.piTT hN1 (.arrTT hEq hRxy))) isSort_star
      (.lamTerm (.piTT hN1 (.arrTT hEq hRxy)) isSort_star (.lam_arrTT hEq hRxy
        (.conv (.varTerm hEq) (.weakTerm hRxy hEq) isSort_star
          (betaConv_natLeibnizRel_id (.tvar 2) (.tvar 1)).symm)))

end Quotients


end

end LambdaP2

end Papers.arxiv_2603_04014
