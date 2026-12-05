module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SoundnessGluing
import Papers.arxiv_2610_21131.SubstEquiv

/-!
# Context Gluing and Core Gluing Properties (`sec_sound.tex:294–1120`)

This module formalizes Section 7.4 and the core monotonicity, PER-projection, syntactic-escape,
and functionality theorems of Section 7.5 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `SbPred`, `SbPredEquiv`, `CtxConsPred`, `CtxGluing`, `SemCtxGluing`: context gluing `Γ ↘ Sb`
  and semantic context well-formedness `⊩ Γ`.
* `UnivGluing.mono_both`, `UnivGluing.mono_ty`, `UnivGluing.mono_tm`, `CtxGluing.mono`: Kripke
  monotonicity for type, term, and context gluing.
* `UnivGluing.implies_per`, `NatValPred.implies_perNat`, `UnivGluing.tm_implies_per`,
  `UnivPer.pi_codomain_eval`: PER projection and `Π`-codomain witness extraction.
* `UnivGluingWithoutPerNeAt`, `UnivGluingWithoutPerNe`, `gNeWithoutPerNe_not_implies_per`:
  counterexample proving `PerNe e e` is necessary in `G-Ne`.
* `UnivGluing.typ_escape`, `NatValPred.typing`, `UnivGluing.trm_escape`, `UnivGluing.functional`:
  syntactic escape and functionality of `𝒰_i^*`.

## Source correspondence

* Context gluing: `\label{def:ctx-gluing}` (`CtxConsPred`, `CtxGluing`),
  `\label{def:sound-semctx}` (`SemCtxGluing`), `\label{lem:vdash-implies-wf}`
  (`CtxGluing.ctxWf`, `SemCtxGluing.ctxWf`).
* Core gluing properties: `\label{thm:monotonicity}` (`UnivGluing.mono_ty`,
  `UnivGluing.mono_tm`), `\label{cor:ctx-mono}` (`CtxGluing.mono`),
  `\label{lem:gluing-implies-per}` (`UnivGluing.implies_per`, `UnivGluing.tm_implies_per`),
  `\label{lem:gluing-typ-escape}` (`UnivGluing.typ_escape`), `\label{lem:gluing-trm-escape}`
  (`UnivGluing.trm_escape`), `\label{lem:gluing-functional}` (`UnivGluing.functional`).

## Formalization Notes

* In `arXiv:2610.21131v1` (`sec_sound.tex:104–108`, rule `G-Ne`), the
  displayed rule omits the neutral self-relatedness premise `e ≈ e ∈ Ne` (`PerNe e e`) that the
  proof of `\label{lem:gluing-implies-per}` (`sec_sound.tex:792–793`) invokes as an implicit
  assumption of `𝒰_i^*`. Without `PerNe e e`, `\label{lem:gluing-implies-per}` fails on neutral
  recursors whose motive evaluation is stuck, witnessed by `UnivGluingWithoutPerNe` and
  `gNeWithoutPerNe_not_implies_per`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Section 7.4: Context Gluing Model
(`\label{sec:sound:ctx-gluing}`, `sec_sound.tex:294–387`) -/

/-- Substitution-environment gluing predicates over `(Δ, σ, ρ)`. -/
abbrev SbPred : Type := Ctx → Subst → Env → Prop

/-- Pointwise logical equivalence of substitution-environment gluing predicates. -/
def SbPredEquiv (Sb₁ Sb₂ : SbPred) : Prop :=
  ∀ Δ σ ρ, Sb₁ Δ σ ρ ↔ Sb₂ Δ σ ρ

@[simp]
theorem sbPredEquiv_iff {Sb₁ Sb₂ : SbPred} :
    SbPredEquiv Sb₁ Sb₂ ↔ ∀ Δ σ ρ, Sb₁ Δ σ ρ ↔ Sb₂ Δ σ ρ :=
  Iff.rfl

/-- Pointwise elimination of `SbPredEquiv`. -/
theorem SbPredEquiv.iff {Sb₁ Sb₂ : SbPred} (h : SbPredEquiv Sb₁ Sb₂)
    (Δ : Ctx) (σ : Subst) (ρ : Env) : Sb₁ Δ σ ρ ↔ Sb₂ Δ σ ρ :=
  h Δ σ ρ

/-- Forward implication of `SbPredEquiv`. -/
theorem SbPredEquiv.mp {Sb₁ Sb₂ : SbPred} (h : SbPredEquiv Sb₁ Sb₂)
    {Δ : Ctx} {σ : Subst} {ρ : Env} : Sb₁ Δ σ ρ → Sb₂ Δ σ ρ :=
  (h Δ σ ρ).mp

/-- Backward implication of `SbPredEquiv`. -/
theorem SbPredEquiv.mpr {Sb₁ Sb₂ : SbPred} (h : SbPredEquiv Sb₁ Sb₂)
    {Δ : Ctx} {σ : Subst} {ρ : Env} : Sb₂ Δ σ ρ → Sb₁ Δ σ ρ :=
  (h Δ σ ρ).mpr

/-- Reflexivity of `SbPredEquiv`. -/
@[refl]
theorem SbPredEquiv.refl (Sb : SbPred) : SbPredEquiv Sb Sb :=
  fun _ _ _ => Iff.rfl

/-- Symmetry of `SbPredEquiv`. -/
@[symm]
theorem SbPredEquiv.symm {Sb₁ Sb₂ : SbPred} (h : SbPredEquiv Sb₁ Sb₂) : SbPredEquiv Sb₂ Sb₁ :=
  fun Δ σ ρ => (h Δ σ ρ).symm

/-- Transitivity of `SbPredEquiv`. -/
@[trans]
theorem SbPredEquiv.trans {Sb₁ Sb₂ Sb₃ : SbPred}
    (h1 : SbPredEquiv Sb₁ Sb₂) (h2 : SbPredEquiv Sb₂ Sb₃) : SbPredEquiv Sb₁ Sb₃ :=
  fun Δ σ ρ => (h1 Δ σ ρ).trans (h2 Δ σ ρ)

/-- Extended context gluing predicate `Cons_i(Γ, S, Sb_T)` relating `Δ ⊢ σ : (Γ, x : S)` and `ρ`
at universe level `i`. -/
def CtxConsPred (i : ℕ) (Γ : Ctx) (S : Exp) (Sb_T : SbPred) : SbPred :=
  fun Δ σ ρ =>
    SubstTyping Δ σ (S :: Γ) ∧
    Sb_T Δ (substComp (wkToSubst wkShift) σ) (envDrop ρ) ∧
    ∃ (a : D) (P : TyPred) (El : TmPred),
      Eval S (envDrop ρ) a ∧
      UnivGluing i a P El ∧
      P Δ (S.subst (substComp (wkToSubst wkShift) σ)) ∧
      El Δ (σ 0) (S.subst (substComp (wkToSubst wkShift) σ)) (ρ 0)

@[simp]
theorem ctxConsPred_iff {i : ℕ} {Γ : Ctx} {S : Exp} {Sb_T : SbPred}
    {Δ : Ctx} {σ : Subst} {ρ : Env} :
    CtxConsPred i Γ S Sb_T Δ σ ρ ↔
      (SubstTyping Δ σ (S :: Γ) ∧
        Sb_T Δ (substComp (wkToSubst wkShift) σ) (envDrop ρ) ∧
        ∃ (a : D) (P : TyPred) (El : TmPred),
          Eval S (envDrop ρ) a ∧
          UnivGluing i a P El ∧
          P Δ (S.subst (substComp (wkToSubst wkShift) σ)) ∧
          El Δ (σ 0) (S.subst (substComp (wkToSubst wkShift) σ)) (ρ 0)) :=
  Iff.rfl

/-- Inductive context gluing judgment `Γ ↘ Sb`. -/
inductive CtxGluing : Ctx → SbPred → Prop where
  /-- Empty context gluing `· ↘ Sb` with `Sb(Δ, σ, ρ) ↔ (Δ ⊢ σ : ·)`. -/
  | emp {Sb : SbPred} :
      SbPredEquiv Sb (fun Δ σ _ => SubstTyping Δ σ []) →
      CtxGluing [] Sb
  /-- Extended context gluing `(Γ, x : S) ↘ Sb` at universe level `i`. -/
  | ext {Γ : Ctx} {S : Exp} {i : ℕ} {Sb_T Sb : SbPred} :
      CtxGluing Γ Sb_T →
      Typing Γ S (.ty i) →
      (∀ {Δ' : Ctx} {σ_T : Subst} {ρ_T : Env},
        Sb_T Δ' σ_T ρ_T →
        ∃ (a : D) (P : TyPred) (El : TmPred),
          Eval S ρ_T a ∧ UnivGluing i a P El ∧ P Δ' (S.subst σ_T)) →
      SbPredEquiv Sb (CtxConsPred i Γ S Sb_T) →
      CtxGluing (S :: Γ) Sb

/-- Right-equivalence invariance of `CtxGluing` under `SbPredEquiv`. -/
theorem CtxGluing.sbPredEquiv {Γ : Ctx} {Sb₁ Sb₂ : SbPred}
    (h : CtxGluing Γ Sb₁) (hEq : SbPredEquiv Sb₁ Sb₂) : CtxGluing Γ Sb₂ := by
  cases h with
  | emp h0 => exact CtxGluing.emp (hEq.symm.trans h0)
  | ext hΓ hS hUniv h0 => exact CtxGluing.ext hΓ hS hUniv (hEq.symm.trans h0)

/-- Every substitution-environment pair in `Sb` for `Γ ↘ Sb` satisfies `Δ ⊢ σ : Γ`. -/
theorem CtxGluing.substTyping {Γ Δ : Ctx} {Sb : SbPred} {σ : Subst} {ρ : Env}
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ) : SubstTyping Δ σ Γ := by
  cases hΓ with
  | emp hEq => exact hEq.mp hSb
  | ext _ _ _ hEq => exact (ctxConsPred_iff.mp (hEq.mp hSb)).1

/-- Semantic context well-formedness `⊩ Γ` in the gluing model. -/
def SemCtxGluing (Γ : Ctx) : Prop :=
  ∃ Sb : SbPred, CtxGluing Γ Sb

@[simp]
theorem semCtxGluing_iff {Γ : Ctx} :
    SemCtxGluing Γ ↔ ∃ Sb : SbPred, CtxGluing Γ Sb :=
  Iff.rfl

/-- Every glued context `Γ ↘ Sb` is syntactically well-formed (`⊢ Γ`). -/
theorem CtxGluing.ctxWf {Γ : Ctx} {Sb : SbPred} (h : CtxGluing Γ Sb) : CtxWf Γ := by
  induction h with
  | emp _ => exact CtxWf.emp
  | ext _ hS _ _ ih => exact CtxWf.ext ih hS

/-- Semantic context well-formedness `⊩ Γ` implies syntactic context well-formedness `⊢ Γ`. -/
theorem SemCtxGluing.ctxWf {Γ : Ctx} (h : SemCtxGluing Γ) : CtxWf Γ :=
  let ⟨_, hSb⟩ := semCtxGluing_iff.mp h
  hSb.ctxWf

/-! ## Section 7.5 (Part 1): Core Gluing Properties
(`\label{sec:sound:gluing-props}`, `sec_sound.tex:393–1120`) -/

/-- Kripke monotonicity of `NePred`. -/
theorem NePred.wk {Δ Δ' : Ctx} {ψ : Wk} {t S : Exp} {w : Dn}
    (h : NePred Δ t S w) (hψ : KripkeWk Δ' ψ Δ) :
    NePred Δ' (t.wk ψ) (S.wk ψ) w := by
  rcases nePred_iff.mp h with ⟨ht, hw, hK⟩
  refine nePred_iff.mpr ⟨ht.wk hψ.wkTyping, hw, fun hφ => ?_⟩
  rcases hK (hψ.comp hφ) with ⟨u, hu, htu⟩
  rw [← t.wk_wk ψ, ← S.wk_wk ψ] at htu
  exact ⟨u, hu, htu⟩

/-- Kripke monotonicity of `NatValPred`. -/
theorem NatValPred.wk {Δ Δ' : Ctx} {ψ : Wk} {t S : Exp} {b : D}
    (h : NatValPred Δ S t b) (hψ : KripkeWk Δ' ψ Δ) :
    NatValPred Δ' (S.wk ψ) (t.wk ψ) b := by
  induction h with
  | ze hEq =>
    exact NatValPred.ze (hEq.wk hψ.wkTyping)
  | su _ hEq ih =>
    exact NatValPred.su ih (hEq.wk hψ.wkTyping)
  | ne hNe =>
    exact NatValPred.ne (hNe.wk hψ)

/-- Simultaneous Kripke monotonicity of type and term predicates in `𝒰_i^*`. -/
theorem UnivGluing.mono_both {i : ℕ} :
    ∀ {a : D} {P : TyPred} {El : TmPred}, UnivGluing i a P El →
      (∀ {Δ Δ' : Ctx} {ψ : Wk} {S : Exp},
        P Δ S → KripkeWk Δ' ψ Δ → P Δ' (S.wk ψ)) ∧
      (∀ {Δ Δ' : Ctx} {ψ : Wk} {t S : Exp} {b : D},
        El Δ t S b → KripkeWk Δ' ψ Δ → El Δ' (t.wk ψ) (S.wk ψ) b) := by
  induction i using Nat.strongRecOn with
  | ind i ih_lvl =>
    intro a P El h
    induction h using UnivGluing.ind with
    | gNe A e he hP hEl =>
      have hTyMono : ∀ {Δ Δ' : Ctx} {ψ : Wk} {S : Exp},
          NeuTypePred i e Δ S → KripkeWk Δ' ψ Δ → NeuTypePred i e Δ' (S.wk ψ) := by
        intro Δ Δ' ψ S hS hψ
        rcases neuTypePred_iff.mp hS with ⟨hSTy, hK⟩
        refine neuTypePred_iff.mpr ⟨hSTy.wk hψ.wkTyping, fun {_ _} hφ => ?_⟩
        rcases hK (hψ.comp hφ) with ⟨u, hu, hSu⟩
        rw [← S.wk_wk ψ] at hSu
        exact ⟨u, hu, hSu⟩
      refine ⟨fun {_ _ _ _} hS hψ => hP.mpr (hTyMono (hP.mp hS) hψ),
        fun {_ _ _ _ _ _} ht hψ => ?_⟩
      rcases neuTermPred_iff.mp (hEl.mp ht) with ⟨hS, A₀, w, rfl, hNe⟩
      exact hEl.mpr (neuTermPred_iff.mpr ⟨hTyMono hS hψ, A₀, w, rfl, hNe.wk hψ⟩)
    | gNat hP hEl =>
      refine ⟨fun {_ _ _ _} hS hψ =>
          hP.mpr (natTypePred_iff.mpr ((natTypePred_iff.mp (hP.mp hS)).wk hψ.wkTyping)),
        fun {_ _ _ _ _ _} ht hψ => ?_⟩
      rcases natTermPred_iff.mp (hEl.mp ht) with ⟨hS, hVal⟩
      exact hEl.mpr (natTermPred_iff.mpr
        ⟨natTypePred_iff.mpr ((natTypePred_iff.mp hS).wk hψ.wkTyping), hVal.wk hψ⟩)
    | @gUniv j _ _ hj hP hEl =>
      refine ⟨fun {_ _ _ _} hS hψ =>
          hP.mpr (univTypePred_iff.mpr ((univTypePred_iff.mp (hP.mp hS)).wk hψ.wkTyping)),
        fun {_ _ _ _ _ _} ht hψ => ?_⟩
      rcases univTermPred_iff.mp (hEl.mp ht) with ⟨htTy, hSEq, P_b, El_b, hGb, hPb⟩
      exact hEl.mpr (univTermPred_iff.mpr
        ⟨htTy.wk hψ.wkTyping, hSEq.wk hψ.wkTyping,
          P_b, El_b, hGb, (ih_lvl j hj hGb).1 hPb hψ⟩)
    | gPi _ _ _ _ hP hEl _ _ =>
      refine ⟨fun {Δ Δ' ψ S} hS hψ => ?_, fun {Δ Δ' ψ t S f} ht hψ => ?_⟩
      · rcases piTypePred_iff.mp (hP.mp hS) with ⟨S₁, S₂, hEq, hDom, hCod⟩
        refine hP.mpr (piTypePred_iff.mpr ⟨S₁.wk ψ, S₂.wk (wkQ ψ), hEq.wk hψ.wkTyping,
          fun {_ φ} hφ => ?_, fun {_ φ} hφ {s _} hb hs => ?_⟩)
        · rw [S₁.wk_wk]; exact hDom (hψ.comp hφ)
        · rw [S₁.wk_wk] at hs
          rw [S₂.wk_wkQ_subst_ext_wkToSubst]
          exact hCod (hψ.comp hφ) hb hs
      · rcases piTermPred_iff.mp (hEl.mp ht) with
          ⟨htTy, hf, S₁, S₂, hEq, hDom, hCod, hApp⟩
        refine hEl.mpr (piTermPred_iff.mpr
          ⟨htTy.wk hψ.wkTyping, hf, S₁.wk ψ, S₂.wk (wkQ ψ),
            hEq.wk hψ.wkTyping, fun {_ φ} hφ => ?_,
            fun {_ φ} hφ {s _} hb hs => ?_, fun {_ φ} hφ {s _} hb hs => ?_⟩)
        · rw [S₁.wk_wk]; exact hDom (hψ.comp hφ)
        · rw [S₁.wk_wk] at hs
          rw [S₂.wk_wkQ_subst_ext_wkToSubst]
          exact hCod (hψ.comp hφ) hb hs
        · rw [S₁.wk_wk] at hs
          rcases hApp (hψ.comp hφ) hb hs with ⟨c, hfc, hElc⟩
          rw [← t.wk_wk ψ, ← S₂.wk_wkQ_subst_ext_wkToSubst] at hElc
          exact ⟨c, hfc, hElc⟩

/-- Kripke monotonicity of type gluing predicates: if `a ∈ 𝒰_i^* ↘ P ↘ El`, `P Δ S`, and
`Δ' ⊢_k ψ : Δ`, then `P Δ' (S[ψ])`. -/
theorem UnivGluing.mono_ty {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Δ Δ' : Ctx} {ψ : Wk} {S : Exp}
    (h : UnivGluing i a P El) (hS : P Δ S) (hψ : KripkeWk Δ' ψ Δ) :
    P Δ' (S.wk ψ) :=
  h.mono_both.1 hS hψ

/-- Kripke monotonicity of term gluing predicates: if `a ∈ 𝒰_i^* ↘ P ↘ El`, `El Δ t S b`, and
`Δ' ⊢_k ψ : Δ`, then `El Δ' (t[ψ]) (S[ψ]) b`. -/
theorem UnivGluing.mono_tm {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Δ Δ' : Ctx} {ψ : Wk} {t S : Exp} {b : D}
    (h : UnivGluing i a P El) (ht : El Δ t S b) (hψ : KripkeWk Δ' ψ Δ) :
    El Δ' (t.wk ψ) (S.wk ψ) b :=
  h.mono_both.2 ht hψ

/-- Kripke monotonicity of context gluing: if `Γ ↘ Sb`, `Sb Δ σ ρ`, and `Δ' ⊢_k ψ : Δ`, then
`Sb Δ' (σ[ψ]) ρ`. -/
theorem CtxGluing.mono {Γ Δ Δ' : Ctx} {Sb : SbPred} {σ : Subst} {ρ : Env} {ψ : Wk}
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ) (hψ : KripkeWk Δ' ψ Δ) :
    Sb Δ' (substWk σ ψ) ρ := by
  induction hΓ generalizing Δ Δ' σ ρ ψ with
  | emp hEq =>
    exact hEq.mpr (substTyping_wk (hEq.mp hSb) hψ.wkTyping)
  | @ext Γ₀ S i Sb_T Sb₀ _ _ _ hEq ih =>
    rcases ctxConsPred_iff.mp (hEq.mp hSb) with ⟨hσ, hTail, a, P, El, hEv, hG, hPS, hEl0⟩
    refine hEq.mpr (ctxConsPred_iff.mpr
      ⟨substTyping_wk hσ hψ.wkTyping, ?_, a, P, El, hEv, hG, ?_, ?_⟩)
    · rw [← substWk_substComp_right]
      exact ih hTail hψ
    · rw [← substWk_substComp_right, ← S.subst_wk]
      exact hG.mono_ty hPS hψ
    · rw [substWk_apply, ← substWk_substComp_right, ← S.subst_wk]
      exact hG.mono_tm hEl0 hψ

/-- Every glued semantic type `a ∈ 𝒰_i^* ↘ P ↘ El` is self-related in the universe PER `𝒰_i`. -/
theorem UnivGluing.implies_per {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    (h : UnivGluing i a P El) : ∃ R : D → D → Prop, UnivPer i a a R := by
  induction h using UnivGluing.ind with
  | gNe A _ he _ _ => exact ⟨PerNeu, UnivPer.uNe A A he (RelEquiv.refl PerNeu)⟩
  | gNat _ _ => exact ⟨PerNat, UnivPer.uNat (RelEquiv.refl PerNat)⟩
  | @gUniv j _ _ hj _ _ => exact ⟨UnivElem j, UnivPer.uUniv hj (RelEquiv.refl (UnivElem j))⟩
  | gPi _ _ _ hR _ _ _ _ => exact ⟨_, hR⟩

/-- Every glued natural-number value `NatValPred Γ S t b` is self-related in `PerNat`. -/
theorem NatValPred.implies_perNat {Γ : Ctx} {S t : Exp} {b : D}
    (h : NatValPred Γ S t b) : PerNat b b := by
  induction h with
  | ze _ => exact PerNat.ze
  | su _ _ ih => exact PerNat.su ih
  | ne hNe => exact PerNat.ne (nePred_iff.mp hNe).2.1

/-- Every glued semantic value `El Γ t S b` at `a ∈ 𝒰_i^* ↘ P ↘ El` is self-related in any PER
`R` witnessing `a ≈ a ∈ 𝒰_i ↘ R`. -/
theorem UnivGluing.tm_implies_per {i : ℕ} {a b : D} {P : TyPred} {El : TmPred}
    {R : D → D → Prop} {Γ : Ctx} {t S : Exp}
    (hG : UnivGluing i a P El) (hU : UnivPer i a a R) (hEl : El Γ t S b) : R b b := by
  induction hG using UnivGluing.ind with
  | gNe A e he _ hElEq =>
    rcases neuTermPred_iff.mp (hElEq.mp hEl) with ⟨_, A₀, w, rfl, hNe⟩
    have hUNe : UnivPer i (.up A e) (.up A e) PerNeu :=
      UnivPer.uNe A A he (RelEquiv.refl PerNeu)
    exact ((UnivPer.functional hUNe hU).iff _ _).mp (PerNeu.mk A₀ A₀ (nePred_iff.mp hNe).2.1)
  | gNat _ hElEq =>
    rcases natTermPred_iff.mp (hElEq.mp hEl) with ⟨_, hVal⟩
    have hUNat : UnivPer i .n .n PerNat := UnivPer.uNat (RelEquiv.refl PerNat)
    exact ((UnivPer.functional hUNat hU).iff _ _).mp hVal.implies_perNat
  | @gUniv j _ _ hj _ hElEq =>
    rcases univTermPred_iff.mp (hElEq.mp hEl) with ⟨_, _, _, _, hGb, _⟩
    have hUUniv : UnivPer i (.u j) (.u j) (UnivElem j) :=
      UnivPer.uUniv hj (RelEquiv.refl (UnivElem j))
    exact ((UnivPer.functional hUUniv hU).iff _ _).mp (univElem_iff.mpr hGb.implies_per)
  | gPi _ _ _ hR' _ hElEq _ _ =>
    rcases piTermPred_iff.mp (hElEq.mp hEl) with ⟨_, hbR', _⟩
    exact ((UnivPer.functional hR' hU).iff _ _).mp hbR'

/-- Codomain evaluation and PER witness extraction from `Π(a, T, ρ) ≈ Π(a', T', ρ') ∈ 𝒰_i ↘ R`. -/
theorem UnivPer.pi_codomain_eval {i : ℕ} {a a' : D} {T T' : Exp} {ρ ρ' : Env}
    {R R_I : D → D → Prop} {b b' : D}
    (hPi : UnivPer i (.pi a T ρ) (.pi a' T' ρ') R)
    (hA : UnivPer i a a' R_I) (hb : R_I b b') :
    ∃ (c c' : D) (R_c : D → D → Prop),
      Eval T (envExt ρ b) c ∧ Eval T' (envExt ρ' b') c' ∧ UnivPer i c c' R_c := by
  cases univPer_iff.mp hPi with
  | @uPi _ _ _ _ _ _ R_I0 B₀ B₀' R_O _ hA0 _ hBT0 hBT0' hCod0 _ =>
    have hb0 : R_I0 b b' :=
      ((UnivPer.functional hA (univPer_iff.mpr hA0)).iff b b').mp hb
    exact ⟨B₀ hb0, B₀' hb0, R_O hb0, hBT0 hb0, hBT0' hb0, univPer_iff.mpr (hCod0 hb0)⟩

/-! ### Unconstrained `G-Ne` Variant Witnessing the Need for `PerNe e e` -/

/-- Single-level variant of `UnivGluingAt` omitting the neutral self-relatedness premise
`PerNe e e` in the neutral type rule. -/
inductive UnivGluingWithoutPerNeAt (i : ℕ)
    (G_lt : ∀ j < i, D → TyPred → TmPred → Prop) : D → TyPred → TmPred → Prop where
  /-- Neutral type gluing rule omitting `PerNe e e`. -/
  | gNe (A : D) {e : Dn} {P : TyPred} {El : TmPred} :
      TyPredEquiv P (NeuTypePred i e) → TmPredEquiv El (NeuTermPred i e) →
      UnivGluingWithoutPerNeAt i G_lt (.up A e) P El
  /-- Natural number type gluing rule. -/
  | gNat {P : TyPred} {El : TmPred} :
      TyPredEquiv P (NatTypePred i) → TmPredEquiv El (NatTermPred i) →
      UnivGluingWithoutPerNeAt i G_lt .n P El
  /-- Universe code gluing rule. -/
  | gUniv {j : ℕ} {P : TyPred} {El : TmPred} (hj : j < i) :
      TyPredEquiv P (UnivTypePred i j) → TmPredEquiv El (UnivTermPredAt i j (G_lt j hj)) →
      UnivGluingWithoutPerNeAt i G_lt (.u j) P El
  /-- Dependent product type gluing rule. -/
  | gPi {a : D} {T : Exp} {ρ : Env} {R_I R : D → D → Prop}
      {P_I : TyPred} {El_I : TmPred} {P_O : ∀ {b : D}, R_I b b → TyPred}
      {El_O : ∀ {b : D}, R_I b b → TmPred} {P : TyPred} {El : TmPred} :
      UnivGluingWithoutPerNeAt i G_lt a P_I El_I → UnivPer i a a R_I →
      (∀ {b : D} (hb : R_I b b) {c : D},
        Eval T (envExt ρ b) c → UnivGluingWithoutPerNeAt i G_lt c (P_O hb) (El_O hb)) →
      UnivPer i (.pi a T ρ) (.pi a T ρ) R →
      TyPredEquiv P (PiTypePred i R_I P_I El_I P_O) →
      TmPredEquiv El (PiTermPred i R R_I P_I El_I P_O El_O) →
      UnivGluingWithoutPerNeAt i G_lt (.pi a T ρ) P El

/-- Stratified variant of `UnivGluing` omitting `PerNe e e` in the neutral type rule. -/
def UnivGluingWithoutPerNe (i : ℕ) : D → TyPred → TmPred → Prop :=
  fun a P El => UnivGluingWithoutPerNeAt i (fun j _ => UnivGluingWithoutPerNe j) a P El
termination_by i

/-- Unfolding characterization of `UnivGluingWithoutPerNe`. -/
@[simp]
theorem univGluingWithoutPerNe_iff {i : ℕ} {a : D} {P : TyPred} {El : TmPred} :
    UnivGluingWithoutPerNe i a P El ↔
      UnivGluingWithoutPerNeAt i (fun j _ => UnivGluingWithoutPerNe j) a P El := by
  conv_lhs => rw [UnivGluingWithoutPerNe]

/-- Witness showing that omitting `PerNe e e` in neutral type gluing allows a stuck neutral
recursor `↑^N(e)` to inhabit `UnivGluingWithoutPerNe 0` while admitting no PER `R` with
`UnivPer 0 (↑^N(e)) (↑^N(e)) R`. -/
theorem gNeWithoutPerNe_not_implies_per :
    ∃ (a : D) (P : TyPred) (El : TmPred),
      UnivGluingWithoutPerNe 0 a P El ∧ ¬ ∃ R, UnivPer 0 a a R := by
  let e : Dn := .recN (.app .ze .ze) .ze .ze (fun _ => .ze) (.var 0)
  refine ⟨.up .n e, NeuTypePred 0 e, NeuTermPred 0 e, ?_, ?_⟩
  · rw [univGluingWithoutPerNe_iff]
    exact UnivGluingWithoutPerNeAt.gNe .n (TyPredEquiv.refl _) (TmPredEquiv.refl _)
  · rintro ⟨R, hU⟩
    cases univPer_iff.mp hU with
    | uNe _ _ he _ =>
      rcases perNe_iff.mp he 0 with ⟨u, hu, _⟩
      dsimp only [e] at hu
      cases hu with
      | recN _ _ hAz _ _ _ _ _ =>
        cases hAz with
        | app hr _ happ =>
          cases hr
          cases happ

/-! ### Syntactic Escape and Functionality -/

/-- Type-predicate syntactic escape: if `a ∈ 𝒰_i^* ↘ P ↘ El` and `P Γ S`, then `Γ ⊢ S : Ty_i`. -/
theorem UnivGluing.typ_escape {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {S : Exp} (h : UnivGluing i a P El) (hS : P Γ S) :
    Typing Γ S (.ty i) := by
  induction h using UnivGluing.ind with
  | gNe _ _ _ hP _ => exact (neuTypePred_iff.mp (hP.mp hS)).1
  | gNat hP _ => exact (natTypePred_iff.mp (hP.mp hS)).presup.2.1
  | gUniv _ hP _ => exact (univTypePred_iff.mp (hP.mp hS)).presup.2.1
  | gPi _ _ _ _ hP _ _ _ =>
    rcases piTypePred_iff.mp (hP.mp hS) with ⟨_, _, hEq, _, _⟩
    exact hEq.presup.2.1

/-- Every glued natural-number value `NatValPred Γ S t b` is syntactically well-typed
(`Γ ⊢ t : S`). -/
theorem NatValPred.typing {Γ : Ctx} {S t : Exp} {b : D}
    (h : NatValPred Γ S t b) : Typing Γ t S := by
  cases h with
  | ze hEq => exact hEq.presup.2.1
  | su _ hEq => exact hEq.presup.2.1
  | ne hNe => exact (nePred_iff.mp hNe).1

/-- Term-predicate syntactic escape: if `a ∈ 𝒰_i^* ↘ P ↘ El` and `El Γ t S b`, then `Γ ⊢ t : S`
and `P Γ S`. -/
theorem UnivGluing.trm_escape {i : ℕ} {a b : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {t S : Exp} (h : UnivGluing i a P El) (ht : El Γ t S b) :
    Typing Γ t S ∧ P Γ S := by
  induction h using UnivGluing.ind with
  | gNe _ _ _ hP hEl =>
    rcases neuTermPred_iff.mp (hEl.mp ht) with ⟨hS, _, _, _, hNe⟩
    exact ⟨(nePred_iff.mp hNe).1, hP.mpr hS⟩
  | gNat hP hEl =>
    rcases natTermPred_iff.mp (hEl.mp ht) with ⟨hS, hVal⟩
    exact ⟨hVal.typing, hP.mpr hS⟩
  | gUniv _ hP hEl =>
    rcases univTermPred_iff.mp (hEl.mp ht) with ⟨htTy, hS, _⟩
    exact ⟨htTy, hP.mpr (univTypePred_iff.mpr hS)⟩
  | gPi _ _ _ _ hP hEl _ _ =>
    rcases piTermPred_iff.mp (hEl.mp ht) with ⟨htTy, _, S₁, S₂, hEq, hDom, hCod, _⟩
    exact ⟨htTy, hP.mpr (piTypePred_iff.mpr ⟨S₁, S₂, hEq, hDom, hCod⟩)⟩

/-- Functionality (uniqueness up to equivalence) of the type gluing model `𝒰_i^*`: if
`a ∈ 𝒰_i^* ↘ P₁ ↘ El₁` and `a ∈ 𝒰_i^* ↘ P₂ ↘ El₂`, then `P₁ ⇔ P₂` and `El₁ ⇔ El₂`. -/
theorem UnivGluing.functional {i : ℕ} {a : D} {P₁ P₂ : TyPred} {El₁ El₂ : TmPred}
    (h1 : UnivGluing i a P₁ El₁) (h2 : UnivGluing i a P₂ El₂) :
    TyPredEquiv P₁ P₂ ∧ TmPredEquiv El₁ El₂ := by
  induction h1 using UnivGluing.ind generalizing P₂ El₂ with
  | gNe _ _ _ hP1 hEl1 =>
    rcases univGluing_up_iff.mp h2 with ⟨_, hP2, hEl2⟩
    exact ⟨hP1.trans hP2.symm, hEl1.trans hEl2.symm⟩
  | gNat hP1 hEl1 =>
    rcases univGluing_nat_iff.mp h2 with ⟨hP2, hEl2⟩
    exact ⟨hP1.trans hP2.symm, hEl1.trans hEl2.symm⟩
  | gUniv _ hP1 hEl1 =>
    rcases univGluing_univ_iff.mp h2 with ⟨_, hP2, hEl2⟩
    exact ⟨hP1.trans hP2.symm, hEl1.trans hEl2.symm⟩
  | @gPi a₀ T ρ R_I1 R1 P_I1 El_I1 P_O1 El_O1 _ _ _ hRI1 _ hR1 hP1 hEl1 ihA ihCod =>
    rcases h2.pi_inv with
      ⟨R_I2, R2, P_I2, El_I2, P_O2, El_O2, hA2, hRI2, hCod2, hR2, hP2, hEl2⟩
    rcases ihA hA2 with ⟨hEqPI, hEqElI⟩
    have hEqRI : RelEquiv R_I1 R_I2 := UnivPer.functional hRI1 hRI2
    have hEqR : RelEquiv R1 R2 := UnivPer.functional hR1 hR2
    have hEqCod : ∀ {b : D} (hb1 : R_I1 b b) (hb2 : R_I2 b b),
        TyPredEquiv (P_O1 hb1) (P_O2 hb2) ∧ TmPredEquiv (El_O1 hb1) (El_O2 hb2) := by
      intro b hb1 hb2
      rcases hR1.pi_codomain_eval hRI1 hb1 with ⟨c, _, _, hc, _, _⟩
      exact ihCod hb1 hc (hCod2 hb2 hc)
    have hPiP : TyPredEquiv (PiTypePred i R_I1 P_I1 El_I1 P_O1)
        (PiTypePred i R_I2 P_I2 El_I2 P_O2) := by
      refine tyPredEquiv_iff.mpr fun Γ S => ?_
      rw [piTypePred_iff, piTypePred_iff]
      constructor
      · rintro ⟨S₁, S₂, hEq, hDom, hCodP⟩
        refine ⟨S₁, S₂, hEq, fun {_ _} hφ => hEqPI.mp (hDom hφ),
          fun {_ _} hφ {_ b} hb2 hs2 => ?_⟩
        have hb1 : R_I1 b b := (hEqRI.iff b b).mpr hb2
        exact (hEqCod hb1 hb2).1.mp (hCodP hφ hb1 (hEqElI.mpr hs2))
      · rintro ⟨S₁, S₂, hEq, hDom, hCodP⟩
        refine ⟨S₁, S₂, hEq, fun {_ _} hφ => hEqPI.mpr (hDom hφ),
          fun {_ _} hφ {_ b} hb1 hs1 => ?_⟩
        have hb2 : R_I2 b b := (hEqRI.iff b b).mp hb1
        exact (hEqCod hb1 hb2).1.mpr (hCodP hφ hb2 (hEqElI.mp hs1))
    have hPiEl : TmPredEquiv (PiTermPred i R1 R_I1 P_I1 El_I1 P_O1 El_O1)
        (PiTermPred i R2 R_I2 P_I2 El_I2 P_O2 El_O2) := by
      refine tmPredEquiv_iff.mpr fun Γ t S f => ?_
      rw [piTermPred_iff, piTermPred_iff]
      constructor
      · rintro ⟨ht, hf, S₁, S₂, hEq, hDom, hCodP, hApp⟩
        refine ⟨ht, (hEqR.iff f f).mp hf, S₁, S₂, hEq,
          fun {_ _} hφ => hEqPI.mp (hDom hφ),
          fun {_ _} hφ {_ b} hb2 hs2 => ?_, fun {_ _} hφ {_ b} hb2 hs2 => ?_⟩
        · have hb1 : R_I1 b b := (hEqRI.iff b b).mpr hb2
          exact (hEqCod hb1 hb2).1.mp (hCodP hφ hb1 (hEqElI.mpr hs2))
        · have hb1 : R_I1 b b := (hEqRI.iff b b).mpr hb2
          rcases hApp hφ hb1 (hEqElI.mpr hs2) with ⟨c, hfc, hElc⟩
          exact ⟨c, hfc, (hEqCod hb1 hb2).2.mp hElc⟩
      · rintro ⟨ht, hf, S₁, S₂, hEq, hDom, hCodP, hApp⟩
        refine ⟨ht, (hEqR.iff f f).mpr hf, S₁, S₂, hEq,
          fun {_ _} hφ => hEqPI.mpr (hDom hφ),
          fun {_ _} hφ {_ b} hb1 hs1 => ?_, fun {_ _} hφ {_ b} hb1 hs1 => ?_⟩
        · have hb2 : R_I2 b b := (hEqRI.iff b b).mp hb1
          exact (hEqCod hb1 hb2).1.mpr (hCodP hφ hb2 (hEqElI.mp hs1))
        · have hb2 : R_I2 b b := (hEqRI.iff b b).mp hb1
          rcases hApp hφ hb2 (hEqElI.mp hs1) with ⟨c, hfc, hElc⟩
          exact ⟨c, hfc, (hEqCod hb1 hb2).2.mpr hElc⟩
    exact ⟨hP1.trans (hPiP.trans hP2.symm), hEl1.trans (hPiEl.trans hEl2.symm)⟩

end Papers.arxiv_2610_21131
