module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berardi, Ugo de' Liguoro, Daisuke
   Kimura, Daniel Osorio-Valencia, "An Infinitary Lambda Calculus with Global Trace Condition
   (Extended Abstract)", arXiv:2606.23573, https://arxiv.org/abs/2606.23573. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23573.Typing
import Mathlib.Data.Finset.Union

/-!
# Structural Operations on Derivations and Proofs

This module formalizes simultaneous variable renaming/contraction (`PreDeriv.renameMap`,
`Proof.weaken`, `Proof.substVar`) and context restriction to free variables (`PreDeriv.restrictFV`,
`Proof.restrictFV`), proving that both preserve rule validity, no-infinite-`wk`, and the Global
Trace Condition.

## Main definitions

- `PreDeriv.renameMap`, `Derivation.renameMap`, `Proof.renameMap`: simultaneous variable
  renaming and contraction on derivations and proofs.
- `Proof.weaken`, `Proof.substVar`: weakening/exchange and single-variable contraction on proofs.
- `PreDeriv.restrictFV`, `Proof.restrictFV`: context restriction to free variables.
-/

namespace Papers.arxiv_2606_23573

public section

/-- Smart `Proof` constructor for the `var` rule. -/
def Proof.mkVar (Γ : Ctx) (x : Var) (A : SimpleType) (h : (x, A) ∈ Γ.bindings) : Proof where
  tree := PreDeriv.var Γ x A
  valid := PreDeriv.valid_of_root_and_children (by simpa [PreDeriv.validRoot_iff] using h)
    (fun _ _ hc => by simp [PreDeriv.child_iff] at hc)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by simp at hd))
    (fun _ _ hc => by simp [PreDeriv.child_iff] at hc)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by simp [PreDeriv.child_iff] at hc)

/-- Smart `Proof` constructor for the `zero` rule. -/
def Proof.mkZero (Γ : Ctx) : Proof where
  tree := PreDeriv.zero Γ
  valid := PreDeriv.valid_of_root_and_children (by simp [PreDeriv.validRoot_iff])
    (fun _ _ hc => by simp [PreDeriv.child_iff] at hc)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by simp at hd))
    (fun _ _ hc => by simp [PreDeriv.child_iff] at hc)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by simp [PreDeriv.child_iff] at hc)

/-- Smart `Proof` constructor for the `succ` rule. -/
def Proof.mkSucc (Γ : Ctx) (t : Term) (P : Proof)
    (hctx : P.ctx = Γ) (ht : P.term = t) (hty : P.ty = .nat) : Proof where
  tree := PreDeriv.succ Γ t P.tree
  valid := PreDeriv.valid_of_root_and_children
    (by simp [PreDeriv.validRoot_iff, hctx, ht, hty])
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_succ] at hc; rw [hc.2]; exact P.valid)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by simp at hd))
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_succ] at hc; rw [hc.2]; exact P.noInfWk)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by
    simp only [PreDeriv.child_iff, PreDeriv.destView_succ] at hc; rw [hc.2]; exact P.gtc)

/-- Smart `Proof` constructor for the `wk` rule. -/
def Proof.mkWk (Γ : Ctx) (t : Term) (A : SimpleType) (P : Proof)
    (hsub : P.ctx.Subset Γ) (ht : P.term = t) (hty : P.ty = A) : Proof where
  tree := PreDeriv.wk Γ t A P.tree
  valid := PreDeriv.valid_of_root_and_children
    (by rw [PreDeriv.validRoot_iff, PreDeriv.destView_wk]; exact ⟨hsub, ht, hty⟩)
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_wk] at hc; rw [hc.2]; exact P.valid)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by
      simp only [PreDeriv.destView_wk, DerivView.wk.injEq] at hd
      rw [← hd.2.2.2]; exact P.noInfWk.root))
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_wk] at hc; rw [hc.2]; exact P.noInfWk)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by
    simp only [PreDeriv.child_iff, PreDeriv.destView_wk] at hc; rw [hc.2]; exact P.gtc)

/-- Smart `Proof` constructor for the `abs` rule. -/
def Proof.mkAbs (Γ : Ctx) (x : Var) (A B : SimpleType) (body : Term) (P : Proof)
    (hx : x ∉ Γ.dom) (hctx : P.ctx = Γ.cons x A hx)
    (ht : P.term = body) (hty : P.ty = B) : Proof where
  tree := PreDeriv.abs Γ x A B body P.tree
  valid := PreDeriv.valid_of_root_and_children
    (by simp only [PreDeriv.validRoot_iff, PreDeriv.destView_abs]; exact ⟨hx, hctx, ht, hty⟩)
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_abs] at hc; rw [hc.2]; exact P.valid)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by simp at hd))
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_abs] at hc; rw [hc.2]; exact P.noInfWk)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by
    simp only [PreDeriv.child_iff, PreDeriv.destView_abs] at hc; rw [hc.2]; exact P.gtc)

/-- Smart `Proof` constructor for the `apVar` rule. -/
def Proof.mkApVar (Γ : Ctx) (t : Term) (x : Var) (A B : SimpleType) (P : Proof)
    (hx : (x, A) ∈ Γ.bindings) (hctx : P.ctx = Γ) (ht : P.term = t)
    (hty : P.ty = .arrow A B) : Proof where
  tree := PreDeriv.apVar Γ t x A B P.tree
  valid := PreDeriv.valid_of_root_and_children
    (by simp [PreDeriv.validRoot_iff, hx, hctx, ht, hty])
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_apVar] at hc; rw [hc.2]; exact P.valid)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by simp at hd))
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_apVar] at hc; rw [hc.2]; exact P.noInfWk)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by
    simp only [PreDeriv.child_iff, PreDeriv.destView_apVar] at hc; rw [hc.2]; exact P.gtc)

/-- Smart `Proof` constructor for the `apNotVar` rule. -/
def Proof.mkApNotVar (Γ : Ctx) (t s : Term) (B C : SimpleType) (PL PR : Proof)
    (hns : ¬ s.isVar) (hctxL : PL.ctx = Γ) (ht : PL.term = t) (htyL : PL.ty = .arrow B C)
    (hctxR : PR.ctx = Γ) (hs : PR.term = s) (htyR : PR.ty = B) : Proof where
  tree := PreDeriv.apNotVar Γ t s B C PL.tree PR.tree
  valid := PreDeriv.valid_of_root_and_children
    (by simp [PreDeriv.validRoot_iff, hns, hctxL, ht, htyL, hctxR, hs, htyR])
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_apNotVar] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact PL.valid
      · exact PR.valid)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by simp at hd))
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_apNotVar] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact PL.noInfWk
      · exact PR.noInfWk)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by
    simp only [PreDeriv.child_iff, PreDeriv.destView_apNotVar] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact PL.gtc
    · exact PR.gtc)

/-- Smart `Proof` constructor for the `cond` rule. -/
def Proof.mkCond (Γ : Ctx) (t s : Term) (B : SimpleType) (PL PR : Proof)
    (hctxL : PL.ctx = Γ) (ht : PL.term = t) (htyL : PL.ty = B)
    (hctxR : PR.ctx = Γ) (hs : PR.term = s) (htyR : PR.ty = .arrow .nat B) : Proof where
  tree := PreDeriv.cond Γ t s B PL.tree PR.tree
  valid := PreDeriv.valid_of_root_and_children
    (by simp [PreDeriv.validRoot_iff, hctxL, ht, htyL, hctxR, hs, htyR])
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_cond] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact PL.valid
      · exact PR.valid)
  noInfWk := PreDeriv.noInfWk_of_root_and_children
    (Acc.intro _ (fun _ ⟨_, _, _, hd⟩ => by simp at hd))
    (fun _ _ hc => by
      simp only [PreDeriv.child_iff, PreDeriv.destView_cond] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact PL.noInfWk
      · exact PR.noInfWk)
  gtc := PreDeriv.gtc_of_children (fun _ _ hc => by
    simp only [PreDeriv.child_iff, PreDeriv.destView_cond] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact PL.gtc
    · exact PR.gtc)

@[simp] theorem Proof.ctx_mkVar (Γ : Ctx) (x : Var) (A : SimpleType) (h) :
    (Proof.mkVar Γ x A h).ctx = Γ := by simp [Proof.mkVar, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkVar (Γ : Ctx) (x : Var) (A : SimpleType) (h) :
    (Proof.mkVar Γ x A h).term = Term.var x := by simp [Proof.mkVar, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkVar (Γ : Ctx) (x : Var) (A : SimpleType) (h) :
    (Proof.mkVar Γ x A h).ty = A := by simp [Proof.mkVar, PreDeriv.ty_eq]

@[simp] theorem Proof.ctx_mkZero (Γ : Ctx) :
    (Proof.mkZero Γ).ctx = Γ := by simp [Proof.mkZero, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkZero (Γ : Ctx) :
    (Proof.mkZero Γ).term = Term.zero := by simp [Proof.mkZero, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkZero (Γ : Ctx) :
    (Proof.mkZero Γ).ty = .nat := by simp [Proof.mkZero, PreDeriv.ty_eq]

@[simp] theorem Proof.ctx_mkSucc (Γ : Ctx) (t : Term) (P : Proof) (h1 h2 h3) :
    (Proof.mkSucc Γ t P h1 h2 h3).ctx = Γ := by simp [Proof.mkSucc, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkSucc (Γ : Ctx) (t : Term) (P : Proof) (h1 h2 h3) :
    (Proof.mkSucc Γ t P h1 h2 h3).term = Term.succ t := by simp [Proof.mkSucc, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkSucc (Γ : Ctx) (t : Term) (P : Proof) (h1 h2 h3) :
    (Proof.mkSucc Γ t P h1 h2 h3).ty = .nat := by simp [Proof.mkSucc, PreDeriv.ty_eq]

@[simp] theorem Proof.ctx_mkWk (Γ : Ctx) (t : Term) (A : SimpleType) (P : Proof) (h1 h2 h3) :
    (Proof.mkWk Γ t A P h1 h2 h3).ctx = Γ := by simp [Proof.mkWk, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkWk (Γ : Ctx) (t : Term) (A : SimpleType) (P : Proof) (h1 h2 h3) :
    (Proof.mkWk Γ t A P h1 h2 h3).term = t := by simp [Proof.mkWk, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkWk (Γ : Ctx) (t : Term) (A : SimpleType) (P : Proof) (h1 h2 h3) :
    (Proof.mkWk Γ t A P h1 h2 h3).ty = A := by simp [Proof.mkWk, PreDeriv.ty_eq]

@[simp] theorem Proof.ctx_mkAbs (Γ : Ctx) (x : Var) (A B : SimpleType) (body : Term)
    (P : Proof) (hx h1 h2 h3) :
    (Proof.mkAbs Γ x A B body P hx h1 h2 h3).ctx = Γ := by simp [Proof.mkAbs, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkAbs (Γ : Ctx) (x : Var) (A B : SimpleType) (body : Term)
    (P : Proof) (hx h1 h2 h3) :
    (Proof.mkAbs Γ x A B body P hx h1 h2 h3).term = Term.abs x A body := by
  simp [Proof.mkAbs, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkAbs (Γ : Ctx) (x : Var) (A B : SimpleType) (body : Term)
    (P : Proof) (hx h1 h2 h3) :
    (Proof.mkAbs Γ x A B body P hx h1 h2 h3).ty = .arrow A B := by
  simp [Proof.mkAbs, PreDeriv.ty_eq]

@[simp] theorem Proof.ctx_mkApVar (Γ : Ctx) (t : Term) (x : Var) (A B : SimpleType)
    (P : Proof) (hx h1 h2 h3) :
    (Proof.mkApVar Γ t x A B P hx h1 h2 h3).ctx = Γ := by simp [Proof.mkApVar, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkApVar (Γ : Ctx) (t : Term) (x : Var) (A B : SimpleType)
    (P : Proof) (hx h1 h2 h3) :
    (Proof.mkApVar Γ t x A B P hx h1 h2 h3).term = Term.app t (Term.var x) := by
  simp [Proof.mkApVar, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkApVar (Γ : Ctx) (t : Term) (x : Var) (A B : SimpleType)
    (P : Proof) (hx h1 h2 h3) :
    (Proof.mkApVar Γ t x A B P hx h1 h2 h3).ty = B := by simp [Proof.mkApVar, PreDeriv.ty_eq]

@[simp] theorem Proof.ctx_mkApNotVar (Γ : Ctx) (t s : Term) (B C : SimpleType)
    (PL PR : Proof) (hns h1 h2 h3 h4 h5 h6) :
    (Proof.mkApNotVar Γ t s B C PL PR hns h1 h2 h3 h4 h5 h6).ctx = Γ := by
  simp [Proof.mkApNotVar, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkApNotVar (Γ : Ctx) (t s : Term) (B C : SimpleType)
    (PL PR : Proof) (hns h1 h2 h3 h4 h5 h6) :
    (Proof.mkApNotVar Γ t s B C PL PR hns h1 h2 h3 h4 h5 h6).term = Term.app t s := by
  simp [Proof.mkApNotVar, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkApNotVar (Γ : Ctx) (t s : Term) (B C : SimpleType)
    (PL PR : Proof) (hns h1 h2 h3 h4 h5 h6) :
    (Proof.mkApNotVar Γ t s B C PL PR hns h1 h2 h3 h4 h5 h6).ty = C := by
  simp [Proof.mkApNotVar, PreDeriv.ty_eq]

@[simp] theorem Proof.ctx_mkCond (Γ : Ctx) (t s : Term) (B : SimpleType)
    (PL PR : Proof) (h1 h2 h3 h4 h5 h6) :
    (Proof.mkCond Γ t s B PL PR h1 h2 h3 h4 h5 h6).ctx = Γ := by
  simp [Proof.mkCond, PreDeriv.ctx_eq]

@[simp] theorem Proof.term_mkCond (Γ : Ctx) (t s : Term) (B : SimpleType)
    (PL PR : Proof) (h1 h2 h3 h4 h5 h6) :
    (Proof.mkCond Γ t s B PL PR h1 h2 h3 h4 h5 h6).term = Term.cond t s := by
  simp [Proof.mkCond, PreDeriv.term_eq]

@[simp] theorem Proof.ty_mkCond (Γ : Ctx) (t s : Term) (B : SimpleType)
    (PL PR : Proof) (h1 h2 h3 h4 h5 h6) :
    (Proof.mkCond Γ t s B PL PR h1 h2 h3 h4 h5 h6).ty = .arrow .nat B := by
  simp [Proof.mkCond, PreDeriv.ty_eq]

/-! ### Variable Renaming / Contraction on Derivations and Proofs -/

namespace PreDeriv

private noncomputable def renameFresh (Δ : Ctx) (body : Term) (ρ : Var → Var) : Var :=
  firstFresh (Δ.dom ∪ body.fvFinset ∪ body.fvFinset.image ρ)

private lemma renameFresh_not_dom (Δ : Ctx) (body : Term) (ρ : Var → Var) :
    renameFresh Δ body ρ ∉ Δ.dom := fun h =>
  firstFresh_not_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))

private lemma renameFresh_not_fv (Δ : Ctx) (body : Term) (ρ : Var → Var) :
    renameFresh Δ body ρ ∉ body.fv := fun h =>
  firstFresh_not_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Term.mem_fvFinset.2 h)))

private lemma renameFresh_ne_map (Δ : Ctx) (body : Term) (ρ : Var → Var)
    {w : Var} (hw : w ∈ body.fv) : renameFresh Δ body ρ ≠ ρ w := fun h =>
  firstFresh_not_mem _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨w, Term.mem_fvFinset.2 hw, h.symm⟩))

private noncomputable def renameStep :
    (Var → Var) × Ctx × PreDeriv → DerivView ((Var → Var) × Ctx × PreDeriv)
  | (ρ, Δ, d) =>
    match d.destView with
    | .wk _ t A sub => .wk Δ (t.simulSubst (fun x => Term.var (ρ x))) A (ρ, Δ, sub)
    | .var _ x A => .var Δ (ρ x) A
    | .abs _ x A B body sub =>
      .abs Δ (renameFresh Δ body ρ) A B
        (body.simulSubst (fun w => Term.var (Function.update ρ x (renameFresh Δ body ρ) w)))
        (Function.update ρ x (renameFresh Δ body ρ),
          Δ.cons (renameFresh Δ body ρ) A (renameFresh_not_dom Δ body ρ), sub)
    | .apVar _ t x A B sub =>
      .apVar Δ (t.simulSubst (fun w => Term.var (ρ w))) (ρ x) A B (ρ, Δ, sub)
    | .apNotVar _ t u B C subL subR =>
      .apNotVar Δ (t.simulSubst (fun w => Term.var (ρ w)))
        (u.simulSubst (fun w => Term.var (ρ w))) B C (ρ, Δ, subL) (ρ, Δ, subR)
    | .zero _ => .zero Δ
    | .succ _ t sub => .succ Δ (t.simulSubst (fun w => Term.var (ρ w))) (ρ, Δ, sub)
    | .cond _ t u B subL subR =>
      .cond Δ (t.simulSubst (fun w => Term.var (ρ w)))
        (u.simulSubst (fun w => Term.var (ρ w))) B (ρ, Δ, subL) (ρ, Δ, subR)

/-- Corecursive simultaneous variable renaming / contraction on `PreDeriv`: given `ρ : Var → Var`
and a target context `Δ` with `Ctx.MapsVia ρ d.ctx Δ`, produces a derivation of
`Δ ⊢ d.term.simulSubst (Term.var ∘ ρ) : d.ty` with identical tree structure, `wk` depth, and
trace coloring. -/
noncomputable def renameMap (ρ : Var → Var) (Δ : Ctx) (d : PreDeriv) : PreDeriv :=
  corec renameStep (ρ, Δ, d)

private lemma destView_renameMap (ρ : Var → Var) (Δ : Ctx) (d : PreDeriv) :
    (d.renameMap ρ Δ).destView =
      match d.destView with
      | .wk _ t A sub => .wk Δ (t.simulSubst (fun x => Term.var (ρ x))) A (sub.renameMap ρ Δ)
      | .var _ x A => .var Δ (ρ x) A
      | .abs _ x A B body sub =>
        .abs Δ (renameFresh Δ body ρ) A B
          (body.simulSubst (fun w => Term.var (Function.update ρ x (renameFresh Δ body ρ) w)))
          (sub.renameMap (Function.update ρ x (renameFresh Δ body ρ))
            (Δ.cons (renameFresh Δ body ρ) A (renameFresh_not_dom Δ body ρ)))
      | .apVar _ t x A B sub =>
        .apVar Δ (t.simulSubst (fun w => Term.var (ρ w))) (ρ x) A B (sub.renameMap ρ Δ)
      | .apNotVar _ t u B C subL subR =>
        .apNotVar Δ (t.simulSubst (fun w => Term.var (ρ w)))
          (u.simulSubst (fun w => Term.var (ρ w))) B C
          (subL.renameMap ρ Δ) (subR.renameMap ρ Δ)
      | .zero _ => .zero Δ
      | .succ _ t sub => .succ Δ (t.simulSubst (fun w => Term.var (ρ w))) (sub.renameMap ρ Δ)
      | .cond _ t u B subL subR =>
        .cond Δ (t.simulSubst (fun w => Term.var (ρ w)))
          (u.simulSubst (fun w => Term.var (ρ w))) B
          (subL.renameMap ρ Δ) (subR.renameMap ρ Δ) := by
  unfold renameMap
  rw [destView_corec]
  simp only [renameStep]
  cases d.destView <;> rfl

theorem ctx_renameMap (ρ : Var → Var) (Δ : Ctx) (d : PreDeriv) :
    (d.renameMap ρ Δ).ctx = Δ := by
  rw [ctx_eq, destView_renameMap]
  cases d.destView <;> rfl

theorem ty_renameMap (ρ : Var → Var) (Δ : Ctx) (d : PreDeriv) :
    (d.renameMap ρ Δ).ty = d.ty := by
  rw [ty_eq, ty_eq, destView_renameMap]
  cases d.destView <;> rfl

theorem term_renameMap (ρ : Var → Var) (Δ : Ctx) (d : PreDeriv) :
    (d.renameMap ρ Δ).term = d.term.simulSubst (fun x => Term.var (ρ x)) := by
  rw [term_eq, term_eq, destView_renameMap]
  cases d.destView with
  | wk _ t _ _ => rfl
  | var _ x _ => simp
  | abs _ x A _ body _ =>
    let z := renameFresh Δ body ρ
    have hz_t : z ∉ body.fv \ {x} := fun h => renameFresh_not_fv Δ body ρ h.1
    have hz_σ : ∀ w ∈ body.fv, w ≠ x → z ∉ (Term.var (ρ w)).fv := by
      intro w hw _ hmem
      simp only [Term.fv_var, Set.mem_singleton_iff] at hmem
      exact renameFresh_ne_map Δ body ρ hw hmem
    rw [Term.simulSubst_abs (fun w => Term.var (ρ w)) x z A body hz_t hz_σ]
    dsimp only
    congr 1
    apply Term.simulSubst_eq_of_eqOn
    intro w _
    by_cases hwx : w = x <;> simp [hwx, z]
  | apVar _ t x _ _ _ => simp
  | apNotVar _ t u _ _ _ _ => simp
  | zero _ => simp
  | succ _ t _ => simp
  | cond _ t u _ _ _ => simp

private lemma not_isVar_simulSubst_var {u : Term} {ρ : Var → Var} (h : ¬ u.isVar) :
    ¬ (u.simulSubst (fun x => Term.var (ρ x))).isVar := by
  rcases Term.cases_term u with ⟨x, rfl⟩ | ⟨x, A, b, rfl⟩ | ⟨a, b, rfl⟩ | rfl |
      ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact (h (Term.isVar_var x)).elim
  · let z := renameFresh Ctx.empty b ρ
    have hz1 : z ∉ b.fv \ {x} := fun hm => renameFresh_not_fv Ctx.empty b ρ hm.1
    have hz2 : ∀ w ∈ b.fv, w ≠ x → z ∉ (Term.var (ρ w)).fv := fun w hw _ hm =>
      renameFresh_ne_map Ctx.empty b ρ hw (by simpa using hm)
    rw [Term.simulSubst_abs _ x z A b hz1 hz2]
    exact Term.not_isVar_abs _ _ _
  · rw [Term.simulSubst_app]; exact Term.not_isVar_app _ _
  · rw [Term.simulSubst_zero]; exact Term.not_isVar_zero
  · rw [Term.simulSubst_succ]; exact Term.not_isVar_succ _
  · rw [Term.simulSubst_cond]; exact Term.not_isVar_cond _ _

/-- `renameMap` preserves local and global rule validity. -/
theorem valid_renameMap {ρ : Var → Var} {Δ : Ctx} {d : PreDeriv}
    (hv : d.Valid) (hmap : Ctx.MapsVia ρ d.ctx Δ) :
    (d.renameMap ρ Δ).Valid := by
  unfold renameMap
  refine valid_corec renameStep (fun s => s.2.2.Valid ∧ Ctx.MapsVia s.1 s.2.2.ctx s.2.1) ?_
    ⟨hv, hmap⟩
  rintro ⟨ρ', Δ', e⟩ ⟨he_v, he_map⟩
  have hvr := he_v.root
  rw [validRoot_iff] at hvr
  rw [ctx_eq] at he_map
  constructor
  · change (e.renameMap ρ' Δ').ValidRoot
    rw [validRoot_iff, destView_renameMap]
    cases he : e.destView <;> rw [he] at hvr he_map
    · refine ⟨by rw [ctx_renameMap]; exact Ctx.subset_refl Δ', ?_, ?_⟩
      · exact (term_renameMap ρ' Δ' _).trans (by rw [hvr.2.1])
      · exact (ty_renameMap ρ' Δ' _).trans hvr.2.2
    · exact he_map _ _ hvr
    · rename_i Γ x A B body sub
      rcases hvr with ⟨hx, hctx, hbody, hty⟩
      refine ⟨renameFresh_not_dom Δ' body ρ', ?_, ?_, ?_⟩
      · exact ctx_renameMap _ _ _
      · exact (term_renameMap _ _ _).trans (by rw [hbody])
      · exact (ty_renameMap _ _ _).trans hty
    · rename_i Γ t x A B sub
      rcases hvr with ⟨hxA, hctx, ht, hty⟩
      refine ⟨he_map _ _ hxA, ctx_renameMap _ _ _, ?_, ?_⟩
      · exact (term_renameMap _ _ _).trans (by rw [ht])
      · exact (ty_renameMap _ _ _).trans hty
    · rename_i Γ t u B C subL subR
      rcases hvr with ⟨hnu, hctxL, ht, htyL, hctxR, hu, htyR⟩
      refine ⟨not_isVar_simulSubst_var hnu, ctx_renameMap _ _ _,
        (term_renameMap _ _ _).trans (by rw [ht]), (ty_renameMap _ _ _).trans htyL,
        ctx_renameMap _ _ _, (term_renameMap _ _ _).trans (by rw [hu]),
        (ty_renameMap _ _ _).trans htyR⟩
    · trivial
    · rename_i Γ t sub
      rcases hvr with ⟨hctx, ht, hty⟩
      exact ⟨ctx_renameMap _ _ _, (term_renameMap _ _ _).trans (by rw [ht]),
        (ty_renameMap _ _ _).trans hty⟩
    · rename_i Γ t u B subL subR
      rcases hvr with ⟨hctxL, ht, htyL, hctxR, hu, htyR⟩
      exact ⟨ctx_renameMap _ _ _, (term_renameMap _ _ _).trans (by rw [ht]),
        (ty_renameMap _ _ _).trans htyL, ctx_renameMap _ _ _,
        (term_renameMap _ _ _).trans (by rw [hu]), (ty_renameMap _ _ _).trans htyR⟩
  · simp only [renameStep]
    cases he : e.destView <;> rw [he] at hvr he_map
    · rename_i Γ t A sub
      have hch : e.Child false sub := by rw [child_iff, he]; exact ⟨rfl, rfl⟩
      exact ⟨he_v.child hch, Ctx.mapsVia_of_subset_left hvr.1 he_map⟩
    · trivial
    · rename_i Γ x A B body sub
      rcases hvr with ⟨hx, hctx, _, _⟩
      have hch : e.Child false sub := by rw [child_iff]; rw [he]; exact ⟨rfl, rfl⟩
      refine ⟨he_v.child hch, ?_⟩
      rw [hctx]
      exact Ctx.mapsVia_cons he_map hx (renameFresh_not_dom Δ' body ρ')
    · rename_i Γ t x A B sub
      have hch : e.Child false sub := by rw [child_iff]; rw [he]; exact ⟨rfl, rfl⟩
      exact ⟨he_v.child hch, hvr.2.1.symm ▸ he_map⟩
    · rename_i Γ t u B C subL subR
      have hchL : e.Child false subL := by rw [child_iff]; rw [he]; exact Or.inl ⟨rfl, rfl⟩
      have hchR : e.Child true subR := by rw [child_iff]; rw [he]; exact Or.inr ⟨rfl, rfl⟩
      exact ⟨⟨he_v.child hchL, hvr.2.1.symm ▸ he_map⟩,
        ⟨he_v.child hchR, hvr.2.2.2.2.1.symm ▸ he_map⟩⟩
    · trivial
    · rename_i Γ t sub
      have hch : e.Child false sub := by rw [child_iff]; rw [he]; exact ⟨rfl, rfl⟩
      exact ⟨he_v.child hch, hvr.1.symm ▸ he_map⟩
    · rename_i Γ t u B subL subR
      have hchL : e.Child false subL := by rw [child_iff]; rw [he]; exact Or.inl ⟨rfl, rfl⟩
      have hchR : e.Child true subR := by rw [child_iff]; rw [he]; exact Or.inr ⟨rfl, rfl⟩
      exact ⟨⟨he_v.child hchL, hvr.1.symm ▸ he_map⟩,
        ⟨he_v.child hchR, hvr.2.2.2.1.symm ▸ he_map⟩⟩

private lemma child_renameMap_inv {ρ : Var → Var} {Δ : Ctx} {d e : PreDeriv} {dir : Bool}
    (hc : (d.renameMap ρ Δ).Child dir e) :
    ∃ ρ' Δ' d', d.Child dir d' ∧ e = d'.renameMap ρ' Δ' ∧
      (Ctx.MapsVia ρ d.ctx Δ → d.ValidRoot → Ctx.MapsVia ρ' d'.ctx Δ') ∧
      (∀ col p q, TraceStep d dir col p q → Ctx.MapsVia ρ d.ctx Δ → d.ValidRoot →
        TraceStep (d.renameMap ρ Δ) dir col (p.mapVar ρ) (q.mapVar ρ')) := by
  rw [child_iff, destView_renameMap] at hc
  cases hd : d.destView <;> rw [hd] at hc
  · rename_i Γ t A sub
    rcases hc with ⟨rfl, rfl⟩
    refine ⟨ρ, Δ, sub, by rw [child_iff]; rw [hd]; exact ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
    · intro hmap hvr
      rw [validRoot_iff] at hvr; rw [hd] at hvr
      rw [ctx_eq, hd] at hmap
      exact Ctx.mapsVia_of_subset_left hvr.1 hmap
    · intro col p q htr hmap hvr
      rw [traceStep_iff, hd] at htr
      rw [validRoot_iff] at hvr; rw [hd] at hvr
      rw [ctx_eq, hd] at hmap
      rw [traceStep_iff]; rw [destView_renameMap, hd]
      rcases htr with ⟨_, rfl, ⟨x, rfl, rfl, hx⟩ | ⟨i, hi, rfl, rfl⟩⟩
      · refine ⟨rfl, rfl, Or.inl ⟨ρ x, rfl, rfl, ?_⟩⟩
        rw [ctx_renameMap]
        obtain ⟨B, hB⟩ := Ctx.mem_dom_iff.1 hx
        exact Ctx.mem_dom_iff.2 ⟨B, hmap x B (hvr.1 _ hB)⟩
      · exact ⟨rfl, rfl, Or.inr ⟨i, hi, rfl, rfl⟩⟩
  · exact hc.elim
  · rename_i Γ x A B body sub
    rcases hc with ⟨rfl, rfl⟩
    let z := renameFresh Δ body ρ
    let hz := renameFresh_not_dom Δ body ρ
    let ρ' := Function.update ρ x z
    refine ⟨ρ', Δ.cons z A hz, sub, by rw [child_iff]; rw [hd]; exact ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
    · intro hmap hvr
      rw [validRoot_iff] at hvr; rw [hd] at hvr
      rw [ctx_eq, hd] at hmap
      rcases hvr with ⟨hx, hctx, _, _⟩
      rw [hctx]; exact Ctx.mapsVia_cons hmap hx hz
    · intro col p q htr hmap hvr
      rw [traceStep_iff, hd] at htr
      rw [validRoot_iff] at hvr; rw [hd] at hvr
      rw [ctx_eq, hd] at hmap
      rcases hvr with ⟨hx, _, _, _⟩
      rw [traceStep_iff]; rw [destView_renameMap, hd]
      rcases htr with ⟨_, rfl, ⟨y, rfl, rfl, hy⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩⟩
      · have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
        refine ⟨rfl, rfl, Or.inl ⟨ρ y, rfl, ?_, ?_⟩⟩
        · simp only [TracePos.mapVar_var, ρ', Function.update_of_ne hyx]
        · obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hy
          exact Ctx.mem_dom_iff.2 ⟨C, hmap y C hC⟩
      · refine ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        simp only [TracePos.mapVar_var, ρ', Function.update_self, z]
      · exact ⟨rfl, rfl, Or.inr (Or.inr ⟨i, hi, rfl, rfl⟩)⟩
  · rename_i Γ t x A B sub
    rcases hc with ⟨rfl, rfl⟩
    refine ⟨ρ, Δ, sub, by rw [child_iff]; rw [hd]; exact ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
    · intro hmap hvr
      rw [validRoot_iff] at hvr; rw [hd] at hvr
      rw [ctx_eq, hd] at hmap
      exact hvr.2.1.symm ▸ hmap
    · intro col p q htr hmap _
      rw [traceStep_iff, hd] at htr
      rw [ctx_eq, hd] at hmap
      rw [traceStep_iff]; rw [destView_renameMap, hd]
      rcases htr with ⟨_, rfl, ⟨y, rfl, rfl, hy⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩⟩
      · obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hy
        exact ⟨rfl, rfl, Or.inl ⟨ρ y, rfl, rfl, Ctx.mem_dom_iff.2 ⟨C, hmap y C hC⟩⟩⟩
      · exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨rfl, rfl, Or.inr (Or.inr ⟨i, hi, rfl, rfl⟩)⟩
  · rename_i Γ t u B C subL subR
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨ρ, Δ, subL, by rw [child_iff]; rw [hd]; exact Or.inl ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro hmap hvr
        rw [validRoot_iff] at hvr; rw [hd] at hvr
        rw [ctx_eq, hd] at hmap
        exact hvr.2.1.symm ▸ hmap
      · intro col p q htr hmap _
        rw [traceStep_iff, hd] at htr
        rw [ctx_eq, hd] at hmap
        rw [traceStep_iff]; rw [destView_renameMap, hd]
        rcases htr with ⟨rfl, ⟨y, rfl, rfl, hy⟩ | ⟨i, hi, rfl, rfl⟩⟩
        · obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hy
          exact ⟨rfl, Or.inl ⟨ρ y, rfl, rfl, Ctx.mem_dom_iff.2 ⟨D, hmap y D hD⟩⟩⟩
        · exact ⟨rfl, Or.inr ⟨i, hi, rfl, rfl⟩⟩
    · refine ⟨ρ, Δ, subR, by rw [child_iff]; rw [hd]; exact Or.inr ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro hmap hvr
        rw [validRoot_iff] at hvr; rw [hd] at hvr
        rw [ctx_eq, hd] at hmap
        exact hvr.2.2.2.2.1.symm ▸ hmap
      · intro col p q htr hmap _
        rw [traceStep_iff, hd] at htr
        rw [ctx_eq, hd] at hmap
        rw [traceStep_iff]; rw [destView_renameMap, hd]
        rcases htr with ⟨rfl, y, rfl, rfl, hy⟩
        obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hy
        exact ⟨rfl, ρ y, rfl, rfl, Ctx.mem_dom_iff.2 ⟨D, hmap y D hD⟩⟩
  · exact hc.elim
  · rename_i Γ t sub
    rcases hc with ⟨rfl, rfl⟩
    refine ⟨ρ, Δ, sub, by rw [child_iff]; rw [hd]; exact ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
    · intro hmap hvr
      rw [validRoot_iff] at hvr; rw [hd] at hvr
      rw [ctx_eq, hd] at hmap
      exact hvr.1.symm ▸ hmap
    · intro col p q htr hmap _
      rw [traceStep_iff, hd] at htr
      rw [ctx_eq, hd] at hmap
      rw [traceStep_iff]; rw [destView_renameMap, hd]
      rcases htr with ⟨_, rfl, y, rfl, rfl, hy⟩
      obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hy
      exact ⟨rfl, rfl, ρ y, rfl, rfl, Ctx.mem_dom_iff.2 ⟨D, hmap y D hD⟩⟩
  · rename_i Γ t u B subL subR
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨ρ, Δ, subL, by rw [child_iff]; rw [hd]; exact Or.inl ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro hmap hvr
        rw [validRoot_iff] at hvr; rw [hd] at hvr
        rw [ctx_eq, hd] at hmap
        exact hvr.1.symm ▸ hmap
      · intro col p q htr hmap _
        rw [traceStep_iff, hd] at htr
        rw [ctx_eq, hd] at hmap
        rw [traceStep_iff]; rw [destView_renameMap, hd]
        rcases htr with ⟨rfl, ⟨y, rfl, rfl, hy⟩ | ⟨i, hi, rfl, rfl⟩⟩
        · obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hy
          exact ⟨rfl, Or.inl ⟨ρ y, rfl, rfl, Ctx.mem_dom_iff.2 ⟨D, hmap y D hD⟩⟩⟩
        · exact ⟨rfl, Or.inr ⟨i, hi, rfl, rfl⟩⟩
    · refine ⟨ρ, Δ, subR, by rw [child_iff]; rw [hd]; exact Or.inr ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
      · intro hmap hvr
        rw [validRoot_iff] at hvr; rw [hd] at hvr
        rw [ctx_eq, hd] at hmap
        exact hvr.2.2.2.1.symm ▸ hmap
      · intro col p q htr hmap _
        rw [traceStep_iff, hd] at htr
        rw [ctx_eq, hd] at hmap
        rw [traceStep_iff]; rw [destView_renameMap, hd]
        rcases htr with ⟨rfl, y, rfl, rfl, hy⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, i, hi, rfl, rfl⟩
        · obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hy
          exact Or.inl ⟨rfl, ρ y, rfl, rfl, Ctx.mem_dom_iff.2 ⟨D, hmap y D hD⟩⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, i, hi, rfl, rfl⟩)

/-- `renameMap` preserves `NoInfWk`. -/
theorem noInfWk_renameMap {ρ : Var → Var} {Δ : Ctx} {d : PreDeriv} (hwk : d.NoInfWk) :
    (d.renameMap ρ Δ).NoInfWk := by
  intro e hreach
  suffices hinv : ∃ ρ' Δ' d', d.Reachable d' ∧ e = d'.renameMap ρ' Δ' by
    obtain ⟨ρ', Δ', d', hd', rfl⟩ := hinv
    have hacc := hwk d' hd'
    clear hd' hreach
    induction hacc generalizing ρ' Δ' with
    | intro x _ ih =>
      refine Acc.intro _ (fun y hy => ?_)
      rcases hy with ⟨Γ', t', A', hdest⟩
      rw [destView_renameMap] at hdest
      cases hx : x.destView <;> rw [hx] at hdest
      · rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
        exact ih _ ⟨_, _, _, hx⟩ ρ' Δ'
      all_goals exact nomatch hdest
  induction hreach with
  | refl => exact ⟨ρ, Δ, d, reachable_refl d, rfl⟩
  | tail _ hch ih =>
    obtain ⟨ρ', Δ', d', hd', rfl⟩ := ih
    obtain ⟨dir, hc⟩ := hch
    obtain ⟨ρ'', Δ'', d'', hd'', rfl, _, _⟩ := child_renameMap_inv hc
    exact ⟨ρ'', Δ'', d'', reachable_trans hd' (reachable_child hd''), rfl⟩

/-- `renameMap` preserves the Global Trace Condition. -/
theorem gtc_renameMap {ρ : Var → Var} {Δ : Ctx} {d : PreDeriv}
    (hv : d.Valid) (hmap : Ctx.MapsVia ρ d.ctx Δ) (hgtc : d.SatisfiesGTC) :
    (d.renameMap ρ Δ).SatisfiesGTC := by
  classical
  intro π
  let S (k : ℕ) := { s : (Var → Var) × Ctx × PreDeriv //
      π.node k = s.2.2.renameMap s.1 s.2.1 ∧
      d.Reachable s.2.2 ∧ Ctx.MapsVia s.1 s.2.2.ctx s.2.1 }
  let build : ∀ k : ℕ, S k := Nat.rec
    ⟨(ρ, Δ, d), π.root, reachable_refl d, hmap⟩
    (fun k prev =>
      have hc : (prev.1.2.2.renameMap prev.1.1 prev.1.2.1).Child (π.dir k) (π.node (k + 1)) :=
        prev.2.1 ▸ π.step k
      have hex := child_renameMap_inv hc
      let ρ' := Classical.choose hex
      have hex1 := Classical.choose_spec hex
      let Δ' := Classical.choose hex1
      have hex2 := Classical.choose_spec hex1
      let d' := Classical.choose hex2
      have hspec := Classical.choose_spec hex2
      ⟨(ρ', Δ', d'), hspec.2.1,
        reachable_trans prev.2.2.1 (reachable_child hspec.1),
        hspec.2.2.1 prev.2.2.2 (hv prev.1.2.2 prev.2.2.1)⟩)
  let π₀ : InfBranch d :=
    { node := fun k => (build k).1.2.2
      dir := π.dir
      root := rfl
      step := fun k => by
        exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (child_renameMap_inv ((build k).2.1 ▸ π.step k))))).1 }
  obtain ⟨k₀, pos, col, htr⟩ := hgtc π₀
  refine ⟨k₀, fun k => (pos k).mapVar (build (k₀ + k)).1.1, col, ?_, htr.2⟩
  intro k
  have hs := htr.1 k
  have heq_node : π.node (k₀ + k) =
      (build (k₀ + k)).1.2.2.renameMap (build (k₀ + k)).1.1 (build (k₀ + k)).1.2.1 :=
    (build (k₀ + k)).2.1
  rw [heq_node]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (child_renameMap_inv ((build (k₀ + k)).2.1 ▸ π.step (k₀ + k)))))
  have htr_map := hspec.2.2.2 (col k) (pos k) (pos (k + 1)) hs (build (k₀ + k)).2.2.2
    (hv (build (k₀ + k)).1.2.2 (build (k₀ + k)).2.2.1)
  have hnext : (build (k₀ + (k + 1))).1.1 =
      Classical.choose (child_renameMap_inv ((build (k₀ + k)).2.1 ▸ π.step (k₀ + k))) := by
    have hidx : k₀ + (k + 1) = (k₀ + k) + 1 := by omega
    rw [hidx]
  dsimp only
  rw [hnext]
  exact htr_map

end PreDeriv

/-- Variable renaming / contraction on `Derivation`. -/
noncomputable def Derivation.renameMap (P : Derivation) (ρ : Var → Var) (Δ : Ctx)
    (hmap : Ctx.MapsVia ρ P.ctx Δ) : Derivation where
  tree := P.tree.renameMap ρ Δ
  valid := PreDeriv.valid_renameMap P.valid hmap
  noInfWk := PreDeriv.noInfWk_renameMap P.noInfWk

/-- Variable renaming / contraction on `Proof` (preserving GTC). -/
noncomputable def Proof.renameMap (P : Proof) (ρ : Var → Var) (Δ : Ctx)
    (hmap : Ctx.MapsVia ρ P.ctx Δ) : Proof where
  toDerivation := P.toDerivation.renameMap ρ Δ hmap
  gtc := PreDeriv.gtc_renameMap P.valid hmap P.gtc

/-- Weakening / exchange on `Proof`. -/
noncomputable def Proof.weaken (P : Proof) {Δ : Ctx} (hsub : P.ctx.Subset Δ) : Proof :=
  P.renameMap id Δ (Ctx.mapsVia_id_of_subset hsub)

theorem Proof.ctx_weaken (P : Proof) {Δ : Ctx} (hsub : P.ctx.Subset Δ) :
    (P.weaken hsub).ctx = Δ :=
  PreDeriv.ctx_renameMap id Δ P.tree

theorem Proof.term_weaken (P : Proof) {Δ : Ctx} (hsub : P.ctx.Subset Δ) :
    (P.weaken hsub).term = P.term := by
  change (P.tree.renameMap id Δ).term = P.tree.term
  rw [PreDeriv.term_renameMap]
  exact Term.simulSubst_var_id _

theorem Proof.ty_weaken (P : Proof) {Δ : Ctx} (hsub : P.ctx.Subset Δ) :
    (P.weaken hsub).ty = P.ty :=
  PreDeriv.ty_renameMap id Δ P.tree

/-- Weakening / exchange preserves `Provable`. -/
theorem Provable.weaken {Γ Δ : Ctx} {t : Term} {A : SimpleType}
    (hp : Provable Γ t A) (hsub : Γ.Subset Δ) : Provable Δ t A := by
  obtain ⟨P, rfl, rfl, rfl⟩ := hp
  exact ⟨P.weaken hsub, P.ctx_weaken hsub, P.term_weaken hsub, P.ty_weaken hsub⟩

/-- Single variable substitution / contraction on `Proof`: replacing `x` by `y` (when `(y, A) ∈ Δ`
and `Γ.erase x ⊆ Δ`). -/
noncomputable def Proof.substVar (P : Proof) {x y : Var} {A : SimpleType} {Δ : Ctx}
    (hx : ∀ B, (x, B) ∈ P.ctx.bindings → B = A)
    (hy : (y, A) ∈ Δ.bindings)
    (hrest : (P.ctx.erase x).Subset Δ) : Proof :=
  P.renameMap (Function.update id x y) Δ (by
    intro w B hw
    by_cases hwx : w = x
    · subst hwx
      rw [Function.update_self, hx B hw]
      exact hy
    · rw [Function.update_of_ne hwx]
      exact hrest _ (Ctx.mem_erase_iff.2 ⟨hw, hwx⟩))

theorem Proof.term_substVar (P : Proof) {x y : Var} {A : SimpleType} {Δ : Ctx}
    (hx : ∀ B, (x, B) ∈ P.ctx.bindings → B = A)
    (hy : (y, A) ∈ Δ.bindings)
    (hrest : (P.ctx.erase x).Subset Δ) :
    (P.substVar hx hy hrest).term = P.term.subst x (Term.var y) := by
  change (P.tree.renameMap (Function.update id x y) Δ).term = P.tree.term.subst x (Term.var y)
  rw [PreDeriv.term_renameMap, Term.subst_eq_simulSubst]
  apply Term.simulSubst_eq_of_eqOn
  intro w _
  by_cases hwx : w = x <;> simp [hwx]

/-! ### Context Restriction to Free Variables (`Proof.restrictFV`) -/

namespace PreDeriv

private noncomputable def absRestrictCtx (Γ : Ctx) (x : Var) (A : SimpleType) (body : Term) : Ctx :=
  (Γ.restrict (Term.abs x A body).fv).cons x A (by
    intro hm
    obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hm
    rcases Ctx.mem_restrict_iff.1 hC with ⟨_, hfv⟩
    rw [Term.fv_abs] at hfv
    exact hfv.2 rfl)

private noncomputable def restrictFVStep :
    Option Ctx × PreDeriv → DerivView (Option Ctx × PreDeriv)
  | (some Δ, e) => .wk Δ e.term e.ty (none, e)
  | (none, e) =>
    match e.destView with
    | .wk _ t A sub => .wk (e.ctx.restrict e.term.fv) t A (none, sub)
    | .var _ x A => .var (e.ctx.restrict e.term.fv) x A
    | .abs Γ x A B body sub =>
      .abs (Γ.restrict (Term.abs x A body).fv) x A B body
        (some (absRestrictCtx Γ x A body), sub)
    | .apVar _ t x A B sub =>
      .apVar (e.ctx.restrict e.term.fv) t x A B (some (e.ctx.restrict e.term.fv), sub)
    | .apNotVar _ t u B C subL subR =>
      .apNotVar (e.ctx.restrict e.term.fv) t u B C
        (some (e.ctx.restrict e.term.fv), subL) (some (e.ctx.restrict e.term.fv), subR)
    | .zero _ => .zero (e.ctx.restrict e.term.fv)
    | .succ _ t sub => .succ (e.ctx.restrict e.term.fv) t (none, sub)
    | .cond _ t u B subL subR =>
      .cond (e.ctx.restrict e.term.fv) t u B
        (some (e.ctx.restrict e.term.fv), subL) (some (e.ctx.restrict e.term.fv), subR)

private noncomputable def restrictFVState (s : Option Ctx × PreDeriv) : PreDeriv :=
  corec restrictFVStep s

/-- Corecursively restrict every node's context to the free variables of its subject term,
inserting at most one `wk` node after each branching/binding step. -/
noncomputable def restrictFV (d : PreDeriv) : PreDeriv :=
  restrictFVState (none, d)

private lemma destView_restrictFVState_some (Δ : Ctx) (e : PreDeriv) :
    (restrictFVState (some Δ, e)).destView = .wk Δ e.term e.ty (restrictFVState (none, e)) := by
  unfold restrictFVState; rw [destView_corec]; rfl

private lemma destView_restrictFVState_none (e : PreDeriv) :
    (restrictFVState (none, e)).destView =
      match e.destView with
      | .wk _ t A sub => .wk (e.ctx.restrict e.term.fv) t A (restrictFVState (none, sub))
      | .var _ x A => .var (e.ctx.restrict e.term.fv) x A
      | .abs Γ x A B body sub =>
        .abs (Γ.restrict (Term.abs x A body).fv) x A B body
          (restrictFVState (some (absRestrictCtx Γ x A body), sub))
      | .apVar _ t x A B sub =>
        .apVar (e.ctx.restrict e.term.fv) t x A B
          (restrictFVState (some (e.ctx.restrict e.term.fv), sub))
      | .apNotVar _ t u B C subL subR =>
        .apNotVar (e.ctx.restrict e.term.fv) t u B C
          (restrictFVState (some (e.ctx.restrict e.term.fv), subL))
          (restrictFVState (some (e.ctx.restrict e.term.fv), subR))
      | .zero _ => .zero (e.ctx.restrict e.term.fv)
      | .succ _ t sub => .succ (e.ctx.restrict e.term.fv) t (restrictFVState (none, sub))
      | .cond _ t u B subL subR =>
        .cond (e.ctx.restrict e.term.fv) t u B
          (restrictFVState (some (e.ctx.restrict e.term.fv), subL))
          (restrictFVState (some (e.ctx.restrict e.term.fv), subR)) := by
  unfold restrictFVState; rw [destView_corec]; simp only [restrictFVStep]
  cases e.destView <;> rfl

private lemma ctx_restrictFVState_some (Δ : Ctx) (e : PreDeriv) :
    (restrictFVState (some Δ, e)).ctx = Δ := by
  rw [ctx_eq, destView_restrictFVState_some]

private lemma term_restrictFVState_some (Δ : Ctx) (e : PreDeriv) :
    (restrictFVState (some Δ, e)).term = e.term := by
  rw [term_eq, destView_restrictFVState_some]

private lemma ty_restrictFVState_some (Δ : Ctx) (e : PreDeriv) :
    (restrictFVState (some Δ, e)).ty = e.ty := by
  rw [ty_eq, destView_restrictFVState_some]

private lemma ctx_restrictFVState_none (e : PreDeriv) :
    (restrictFVState (none, e)).ctx = e.ctx.restrict e.term.fv := by
  rw [ctx_eq, destView_restrictFVState_none]
  rw [ctx_eq, term_eq]
  cases e.destView <;> rfl

private lemma term_restrictFVState_none (e : PreDeriv) :
    (restrictFVState (none, e)).term = e.term := by
  rw [term_eq, destView_restrictFVState_none]
  rw [term_eq]
  cases e.destView <;> rfl

private lemma ty_restrictFVState_none (e : PreDeriv) :
    (restrictFVState (none, e)).ty = e.ty := by
  rw [ty_eq, destView_restrictFVState_none]
  rw [ty_eq]
  cases e.destView <;> rfl

theorem ctx_restrictFV (d : PreDeriv) : d.restrictFV.ctx = d.ctx.restrict d.term.fv :=
  ctx_restrictFVState_none d

theorem term_restrictFV (d : PreDeriv) : d.restrictFV.term = d.term :=
  term_restrictFVState_none d

theorem ty_restrictFV (d : PreDeriv) : d.restrictFV.ty = d.ty :=
  ty_restrictFVState_none d

/-- `restrictFV` preserves `Valid`. -/
theorem valid_restrictFV {d : PreDeriv} (hv : d.Valid) : d.restrictFV.Valid := by
  unfold restrictFV restrictFVState
  let I : Option Ctx × PreDeriv → Prop := fun s =>
    s.2.Valid ∧ match s.1 with
      | none => True
      | some Δ => (s.2.ctx.restrict s.2.term.fv).Subset Δ
  refine valid_corec restrictFVStep I ?_ ⟨hv, trivial⟩
  rintro ⟨opt, e⟩ ⟨hev, hopt⟩
  cases opt with
  | some Δ =>
    refine ⟨?_, hev, trivial⟩
    change (restrictFVState (some Δ, e)).ValidRoot
    rw [validRoot_iff, destView_restrictFVState_some]
    exact ⟨by rw [ctx_restrictFVState_none]; exact hopt,
      term_restrictFVState_none e, ty_restrictFVState_none e⟩
  | none =>
    have hvr := hev.root
    rw [validRoot_iff] at hvr
    constructor
    · change (restrictFVState (none, e)).ValidRoot
      rw [validRoot_iff, destView_restrictFVState_none]
      cases he : e.destView <;> rw [he] at hvr
      · rename_i Γ t A sub
        refine ⟨?_, term_restrictFVState_none sub |>.trans hvr.2.1,
          ty_restrictFVState_none sub |>.trans hvr.2.2⟩
        rw [ctx_restrictFVState_none, hvr.2.1]
        have he_ctx : e.ctx = Γ := by rw [ctx_eq, he]
        have he_term : e.term = t := by rw [term_eq, he]
        rw [he_ctx, he_term]
        exact Ctx.restrict_subset_restrict hvr.1 Set.Subset.rfl
      · rename_i Γ x A
        have he_ctx : e.ctx = Γ := by rw [ctx_eq, he]
        have he_term : e.term = Term.var x := by rw [term_eq, he]
        rw [he_ctx, he_term]
        exact Ctx.mem_restrict_iff.2 ⟨hvr, by simp⟩
      · rename_i Γ x A B body sub
        rcases hvr with ⟨hx, _, hbody, hty⟩
        refine ⟨by
          intro hm; obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hm
          rcases Ctx.mem_restrict_iff.1 hC with ⟨_, hfv⟩
          rw [Term.fv_abs] at hfv; exact hfv.2 rfl, ?_, ?_, ?_⟩
        · exact ctx_restrictFVState_some _ sub
        · exact (term_restrictFVState_some _ sub).trans hbody
        · exact (ty_restrictFVState_some _ sub).trans hty
      · rename_i Γ t x A B sub
        rcases hvr with ⟨hxA, _, ht, hty⟩
        have he_ctx : e.ctx = Γ := by rw [ctx_eq, he]
        have he_term : e.term = Term.app t (Term.var x) := by rw [term_eq, he]
        refine ⟨?_, ctx_restrictFVState_some _ sub,
          (term_restrictFVState_some _ sub).trans ht, (ty_restrictFVState_some _ sub).trans hty⟩
        rw [he_ctx, he_term]
        exact Ctx.mem_restrict_iff.2 ⟨hxA, by simp⟩
      · rename_i Γ t u B C subL subR
        rcases hvr with ⟨hnu, _, ht, htyL, _, hu, htyR⟩
        exact ⟨hnu, ctx_restrictFVState_some _ subL,
          (term_restrictFVState_some _ subL).trans ht, (ty_restrictFVState_some _ subL).trans htyL,
          ctx_restrictFVState_some _ subR, (term_restrictFVState_some _ subR).trans hu,
          (ty_restrictFVState_some _ subR).trans htyR⟩
      · trivial
      · rename_i Γ t sub
        rcases hvr with ⟨hctx, ht, hty⟩
        have he_ctx : e.ctx = Γ := by rw [ctx_eq, he]
        have he_term : e.term = Term.succ t := by rw [term_eq, he]
        refine ⟨?_, (term_restrictFVState_none sub).trans ht,
          (ty_restrictFVState_none sub).trans hty⟩
        rw [ctx_restrictFVState_none, hctx, ht, he_ctx, he_term, Term.fv_succ]
      · rename_i Γ t u B subL subR
        rcases hvr with ⟨_, ht, htyL, _, hu, htyR⟩
        exact ⟨ctx_restrictFVState_some _ subL,
          (term_restrictFVState_some _ subL).trans ht, (ty_restrictFVState_some _ subL).trans htyL,
          ctx_restrictFVState_some _ subR, (term_restrictFVState_some _ subR).trans hu,
          (ty_restrictFVState_some _ subR).trans htyR⟩
    · simp only [restrictFVStep]
      cases he : e.destView <;> rw [he] at hvr
      · rename_i Γ t A sub
        have hch : e.Child false sub := by rw [child_iff, he]; exact ⟨rfl, rfl⟩
        exact ⟨hev.child hch, trivial⟩
      · trivial
      · rename_i Γ x A B body sub
        rcases hvr with ⟨hx, hctx, hbody, _⟩
        have hch : e.Child false sub := by rw [child_iff]; rw [he]; exact ⟨rfl, rfl⟩
        refine ⟨hev.child hch, ?_⟩
        rw [hctx, hbody]
        simpa [absRestrictCtx, Term.fv_abs] using Ctx.restrict_cons_subset Γ x A hx body.fv
      · rename_i Γ t x A B sub
        rcases hvr with ⟨_, hctx, ht, _⟩
        have hch : e.Child false sub := by rw [child_iff]; rw [he]; exact ⟨rfl, rfl⟩
        have he_ctx : e.ctx = Γ := by rw [ctx_eq, he]
        have he_term : e.term = Term.app t (Term.var x) := by rw [term_eq, he]
        refine ⟨hev.child hch, ?_⟩
        rw [hctx, ht, he_ctx, he_term, Term.fv_app]
        exact Ctx.restrict_subset_restrict (Ctx.subset_refl Γ) Set.subset_union_left
      · rename_i Γ t u B C subL subR
        rcases hvr with ⟨_, hctxL, ht, _, hctxR, hu, _⟩
        have hchL : e.Child false subL := by rw [child_iff]; rw [he]; exact Or.inl ⟨rfl, rfl⟩
        have hchR : e.Child true subR := by rw [child_iff]; rw [he]; exact Or.inr ⟨rfl, rfl⟩
        have he_ctx : e.ctx = Γ := by rw [ctx_eq, he]
        have he_term : e.term = Term.app t u := by rw [term_eq, he]
        refine ⟨⟨hev.child hchL, ?_⟩, ⟨hev.child hchR, ?_⟩⟩
        · rw [hctxL, ht, he_ctx, he_term, Term.fv_app]
          exact Ctx.restrict_subset_restrict (Ctx.subset_refl Γ) Set.subset_union_left
        · rw [hctxR, hu, he_ctx, he_term, Term.fv_app]
          exact Ctx.restrict_subset_restrict (Ctx.subset_refl Γ) Set.subset_union_right
      · trivial
      · rename_i Γ t sub
        have hch : e.Child false sub := by rw [child_iff]; rw [he]; exact ⟨rfl, rfl⟩
        exact ⟨hev.child hch, trivial⟩
      · rename_i Γ t u B subL subR
        rcases hvr with ⟨hctxL, ht, _, hctxR, hu, _⟩
        have hchL : e.Child false subL := by rw [child_iff]; rw [he]; exact Or.inl ⟨rfl, rfl⟩
        have hchR : e.Child true subR := by rw [child_iff]; rw [he]; exact Or.inr ⟨rfl, rfl⟩
        have he_ctx : e.ctx = Γ := by rw [ctx_eq, he]
        have he_term : e.term = Term.cond t u := by rw [term_eq, he]
        refine ⟨⟨hev.child hchL, ?_⟩, ⟨hev.child hchR, ?_⟩⟩
        · rw [hctxL, ht, he_ctx, he_term, Term.fv_cond]
          exact Ctx.restrict_subset_restrict (Ctx.subset_refl Γ) Set.subset_union_left
        · rw [hctxR, hu, he_ctx, he_term, Term.fv_cond]
          exact Ctx.restrict_subset_restrict (Ctx.subset_refl Γ) Set.subset_union_right

private lemma child_restrictFVState_some {Δ : Ctx} {e f : PreDeriv} {dir : Bool}
    (hc : (restrictFVState (some Δ, e)).Child dir f) :
    dir = false ∧ f = restrictFVState (none, e) := by
  rw [child_iff, destView_restrictFVState_some] at hc
  exact hc

private lemma child_restrictFVState_none {e f : PreDeriv} {dir : Bool}
    (hc : (restrictFVState (none, e)).Child dir f) :
    ∃ opt e', e.Child dir e' ∧ f = restrictFVState (opt, e') := by
  rw [child_iff, destView_restrictFVState_none] at hc
  cases he : e.destView <;> rw [he] at hc
  · exact ⟨none, _, by rw [child_iff]; rw [he]; exact ⟨hc.1, rfl⟩, hc.2⟩
  · exact hc.elim
  · exact ⟨some _, _, by rw [child_iff]; rw [he]; exact ⟨hc.1, rfl⟩, hc.2⟩
  · exact ⟨some _, _, by rw [child_iff]; rw [he]; exact ⟨hc.1, rfl⟩, hc.2⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨some _, _, by rw [child_iff]; rw [he]; exact Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨some _, _, by rw [child_iff]; rw [he]; exact Or.inr ⟨rfl, rfl⟩, rfl⟩
  · exact hc.elim
  · exact ⟨none, _, by rw [child_iff]; rw [he]; exact ⟨hc.1, rfl⟩, hc.2⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨some _, _, by rw [child_iff]; rw [he]; exact Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨some _, _, by rw [child_iff]; rw [he]; exact Or.inr ⟨rfl, rfl⟩, rfl⟩

/-- `restrictFV` preserves `NoInfWk`. -/
theorem noInfWk_restrictFV {d : PreDeriv} (hwk : d.NoInfWk) : d.restrictFV.NoInfWk := by
  have hacc_none : ∀ e, d.Reachable e →
      Acc (fun y x => x.WkStep y) (restrictFVState (none, e)) := by
    intro e he
    have hacc := hwk e he
    clear he
    induction hacc with
    | intro x _ ih =>
      refine Acc.intro _ (fun y hy => ?_)
      rcases hy with ⟨Γ', t', A', hdest⟩
      rw [destView_restrictFVState_none] at hdest
      cases hx : x.destView <;> rw [hx] at hdest
      · rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
        exact ih _ ⟨_, _, _, hx⟩
      all_goals exact nomatch hdest
  have hacc_some : ∀ Δ e, d.Reachable e →
      Acc (fun y x => x.WkStep y) (restrictFVState (some Δ, e)) := by
    intro Δ e he
    refine Acc.intro _ (fun y hy => ?_)
    rcases hy with ⟨Γ', t', A', hdest⟩
    rw [destView_restrictFVState_some] at hdest
    rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
    exact hacc_none e he
  intro f hreach
  suffices hinv : ∃ opt e, d.Reachable e ∧ f = restrictFVState (opt, e) by
    obtain ⟨opt, e, he, rfl⟩ := hinv
    cases opt with
    | none => exact hacc_none e he
    | some Δ => exact hacc_some Δ e he
  induction hreach with
  | refl => exact ⟨none, d, reachable_refl d, rfl⟩
  | tail _ hch ih =>
    obtain ⟨opt, e, he, rfl⟩ := ih
    obtain ⟨dir, hc⟩ := hch
    cases opt with
    | some Δ =>
      rcases child_restrictFVState_some hc with ⟨_, rfl⟩
      exact ⟨none, e, he, rfl⟩
    | none =>
      obtain ⟨opt', e', he', rfl⟩ := child_restrictFVState_none hc
      exact ⟨opt', e', reachable_trans he (reachable_child he'), rfl⟩

/-- `restrictFV` preserves the Global Trace Condition: every infinitely progressing trace in `d`
never leaves `term.fv` (`var_mem_fv_of_infProgressing`) and therefore maps directly through the
restricted contexts and inserted single-step `wk` wrappers. -/
theorem gtc_restrictFV {d : PreDeriv} (hv : d.Valid) (hgtc : d.SatisfiesGTC) :
    d.restrictFV.SatisfiesGTC := by
  classical
  intro π
  let ST (k : ℕ) := { s : Option Ctx × PreDeriv //
      π.node k = restrictFVState s ∧ d.Reachable s.2 }
  let stepST (k : ℕ) (prev : ST k) : ST (k + 1) :=
    match prev with
    | ⟨(some Δ, e), hEq, hreach⟩ =>
      have hc : (restrictFVState (some Δ, e)).Child (π.dir k) (π.node (k + 1)) :=
        hEq ▸ π.step k
      ⟨(none, e), (child_restrictFVState_some hc).2, hreach⟩
    | ⟨(none, e), hEq, hreach⟩ =>
      have hc : (restrictFVState (none, e)).Child (π.dir k) (π.node (k + 1)) :=
        hEq ▸ π.step k
      have hex := child_restrictFVState_none hc
      let opt' := Classical.choose hex
      have hex1 := Classical.choose_spec hex
      let e' := Classical.choose hex1
      have hspec := Classical.choose_spec hex1
      ⟨(opt', e'), hspec.2, reachable_trans hreach (reachable_child hspec.1)⟩
  let stateOf : ∀ k : ℕ, ST k := Nat.rec ⟨(none, d), π.root, reachable_refl d⟩ stepST
  -- Every `some` state at `k` transitions immediately to `none` at `k + 1`
  have hnext_of_some : ∀ k, (stateOf k).1.1.isSome = true →
      (stateOf (k + 1)).1.1 = none ∧ (stateOf (k + 1)).1.2 = (stateOf k).1.2 := by
    intro k hs
    have hstep : stateOf (k + 1) = stepST k (stateOf k) := rfl
    rw [hstep]
    rcases hsk : stateOf k with ⟨⟨opt, e⟩, hEq, hreach⟩
    cases opt with
    | none => rw [hsk] at hs; simp at hs
    | some Δ => exact ⟨rfl, rfl⟩
  -- Define strictly increasing index map `idx : ℕ → ℕ` picking out all `none` steps
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ k =>
    if ((stateOf (k + 1)).1.1).isNone = true then k + 1 else k + 2)
  have hidx_succ : ∀ m, idx (m + 1) =
      if ((stateOf (idx m + 1)).1.1).isNone = true then idx m + 1 else idx m + 2 := fun _ => rfl
  have hidx_none : ∀ m, (stateOf (idx m)).1.1 = none := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      by_cases h : ((stateOf (idx m + 1)).1.1).isNone = true
      · have hEq : idx (m + 1) = idx m + 1 := by rw [hidx_succ, ite_eq_left h]
        rw [hEq]
        cases hopt : (stateOf (idx m + 1)).1.1 <;> simp_all
      · have hEq : idx (m + 1) = idx m + 2 := by rw [hidx_succ, ite_eq_right h]
        rw [hEq]
        have hs : (stateOf (idx m + 1)).1.1.isSome = true := by
          cases hopt : (stateOf (idx m + 1)).1.1 <;> simp_all
        exact (hnext_of_some (idx m + 1) hs).1
  have hidx_step : ∀ m,
      ((stateOf (idx m)).1.2).Child (π.dir (idx m)) ((stateOf (idx (m + 1))).1.2) := by
    intro m
    have hnone := hidx_none m
    have hch1 : ((stateOf (idx m)).1.2).Child (π.dir (idx m)) ((stateOf (idx m + 1)).1.2) := by
      have hstep : stateOf (idx m + 1) = stepST (idx m) (stateOf (idx m)) := rfl
      rw [hstep]
      rcases hsm : stateOf (idx m) with ⟨⟨opt, e⟩, hEq, hreach⟩
      cases opt with
      | some Δ => rw [hsm] at hnone; exact nomatch hnone
      | none =>
        exact (Classical.choose_spec (Classical.choose_spec
          (child_restrictFVState_none (hEq ▸ π.step (idx m))))).1
    by_cases h : ((stateOf (idx m + 1)).1.1).isNone = true
    · have hEq : idx (m + 1) = idx m + 1 := by rw [hidx_succ, ite_eq_left h]
      rw [hEq]; exact hch1
    · have hEq : idx (m + 1) = idx m + 2 := by rw [hidx_succ, ite_eq_right h]
      rw [hEq]
      have hs : (stateOf (idx m + 1)).1.1.isSome = true := by
        cases hopt : (stateOf (idx m + 1)).1.1 <;> simp_all
      rw [(hnext_of_some (idx m + 1) hs).2]
      exact hch1
  let π₀ : InfBranch d :=
    { node := fun m => (stateOf (idx m)).1.2
      dir := fun m => π.dir (idx m)
      root := rfl
      step := hidx_step }
  obtain ⟨m₀, pos, col, htr⟩ := hgtc π₀
  -- Map `k ≥ idx m₀` to its stage `stage k ≥ m₀` with `idx (stage k) ≤ k < idx (stage k + 1)`
  have hidx_mono : ∀ m, idx m < idx (m + 1) := by
    intro m; rw [hidx_succ]; split <;> omega
  have hidx_step_le : ∀ m, idx (m + 1) ≤ idx m + 2 := by
    intro m; rw [hidx_succ]; split <;> omega
  have hex_stage : ∀ j : ℕ, ∃ m : ℕ, idx (m₀ + m) ≤ idx m₀ + j ∧ idx m₀ + j < idx (m₀ + m + 1) := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp, by simpa using hidx_mono m₀⟩
    | succ j ih =>
      obtain ⟨m, h1, h2⟩ := ih
      by_cases hlt : idx m₀ + (j + 1) < idx (m₀ + m + 1)
      · exact ⟨m, by omega, hlt⟩
      · have hEq : idx m₀ + (j + 1) = idx (m₀ + m + 1) := by omega
        refine ⟨m + 1, ?_, ?_⟩
        · have h1' : m₀ + (m + 1) = m₀ + m + 1 := by omega
          rw [h1']; omega
        · have := hidx_mono (m₀ + m + 1)
          have h1' : m₀ + (m + 1) + 1 = m₀ + m + 1 + 1 := by omega
          rw [h1']; omega
  let stage : ℕ → ℕ := fun j => Classical.choose (hex_stage j)
  have hstage_spec : ∀ j, idx (m₀ + stage j) ≤ idx m₀ + j ∧
      idx m₀ + j < idx (m₀ + stage j + 1) := fun j => Classical.choose_spec (hex_stage j)
  have hidx_le : ∀ a b, a ≤ b → idx a ≤ idx b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih' => exact ih'.trans (Nat.le_of_lt (hidx_mono _))
  have hstage_unique : ∀ j r, idx (m₀ + r) ≤ idx m₀ + j → idx m₀ + j < idx (m₀ + r + 1) →
      stage j = r := by
    intro j r hr1 hr2
    have ⟨hs1, hs2⟩ := hstage_spec j
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hidx_le (m₀ + stage j + 1) (m₀ + r) (by omega); omega
    · have := hidx_le (m₀ + r + 1) (m₀ + stage j) (by omega); omega
  -- At `idx (m₀ + m)` the position is `pos m`; at an intermediate `some` node `idx (m₀ + m) + 1`
  -- the position is `pos (m + 1)` (about to cross the inserted `wk` wrapper via a blue step).
  let pos' : ℕ → TracePos := fun j =>
    bif (idx m₀ + j == idx (m₀ + stage j)) then pos (stage j) else pos (stage j + 1)
  let col' : ℕ → TraceColor := fun j =>
    bif (idx m₀ + j == idx (m₀ + stage j)) then col (stage j) else .blue
  refine ⟨idx m₀, pos', col', ?_, ?_⟩
  · intro j
    generalize hm : stage j = m
    have ⟨hs1, hs2⟩ := hstage_spec j
    rw [hm] at hs1 hs2
    have hst_j : idx m₀ + j = idx (m₀ + m) ∨ idx m₀ + j = idx (m₀ + m) + 1 := by
      have := hidx_step_le (m₀ + m); omega
    rcases hst_j with heq | heq
    · -- Case 1: `idx m₀ + j = idx (m₀ + m)` (a `none` node corresponding to `π₀.node (m₀ + m)`)
      have hposj : pos' j = pos m := by simp [pos', hm, heq]
      have hcolj : col' j = col m := by simp [col', hm, heq]
      have hposj1 : pos' (j + 1) = pos (m + 1) := by
        by_cases hstep1 : idx (m₀ + m + 1) = idx (m₀ + m) + 1
        · have hst' : stage (j + 1) = m + 1 := by
            apply hstage_unique (j + 1) (m + 1)
            · rw [show m₀ + (m + 1) = m₀ + m + 1 from by omega]; omega
            · have := hidx_mono (m₀ + m + 1)
              rw [show m₀ + (m + 1) + 1 = m₀ + m + 1 + 1 from by omega]; omega
          have heq' : idx m₀ + (j + 1) = idx (m₀ + (m + 1)) := by
            rw [show m₀ + (m + 1) = m₀ + m + 1 from by omega]; omega
          simp [pos', hst', heq']
        · have hstep2 : idx (m₀ + m + 1) = idx (m₀ + m) + 2 := by
            have := hidx_step_le (m₀ + m); have := hidx_mono (m₀ + m); omega
          have hst' : stage (j + 1) = m := hstage_unique (j + 1) m (by omega) (by omega)
          have hne_eq : idx m₀ + (j + 1) ≠ idx (m₀ + m) := by omega
          simp [pos', hst', hne_eq]
      rw [hposj, hcolj, hposj1, heq]
      have htrm := htr.1 m
      have hnone := hidx_none (m₀ + m)
      have hnode := (stateOf (idx (m₀ + m))).2.1
      rw [hnode]
      have hpair : (stateOf (idx (m₀ + m))).1 = (none, π₀.node (m₀ + m)) :=
        Prod.ext hnone rfl
      rw [hpair]
      -- Verify `TraceStep` on `restrictFVState (none, e)` using `var_mem_fv_of_infProgressing`
      have hfv_var : ∀ y, pos m = .var y → y ∈ (π₀.node (m₀ + m)).term.fv :=
        fun y hy => var_mem_fv_of_infProgressing hv htr hy
      have hvr := hv (π₀.node (m₀ + m)) (π₀.reachable (m₀ + m))
      rw [traceStep_iff] at htrm; rw [traceStep_iff]
      rw [destView_restrictFVState_none]
      rw [validRoot_iff] at hvr
      cases hd_e : (π₀.node (m₀ + m)).destView <;> rw [hd_e] at htrm hvr
      · rename_i Γ t A sub
        rcases htrm with ⟨hdir, hcol, ⟨x, hpx, hqx, hxdom⟩ | ⟨i, hi, hpi, hqi⟩⟩
        · refine ⟨hdir, hcol, Or.inl ⟨x, hpx, hqx, ?_⟩⟩
          rw [ctx_restrictFVState_none]
          obtain ⟨B, hB⟩ := Ctx.mem_dom_iff.1 hxdom
          have hxfv : x ∈ (π₀.node (m₀ + m)).term.fv := hfv_var x hpx
          rw [term_eq, hd_e] at hxfv
          exact Ctx.mem_dom_iff.2 ⟨B, Ctx.mem_restrict_iff.2 ⟨hB, hvr.2.1.symm ▸ hxfv⟩⟩
        · exact ⟨hdir, hcol, Or.inr ⟨i, hi, hpi, hqi⟩⟩
      · exact htrm.elim
      · rename_i Γ x A B body sub
        rcases htrm with ⟨hdir, hcol, ⟨y, hpy, hqy, hydom⟩ | ⟨hp0, hqx⟩ | ⟨i, hi, hpi, hqi⟩⟩
        · refine ⟨hdir, hcol, Or.inl ⟨y, hpy, hqy, ?_⟩⟩
          obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hydom
          have hyfv : y ∈ (π₀.node (m₀ + m)).term.fv := hfv_var y hpy
          rw [term_eq, hd_e] at hyfv
          exact Ctx.mem_dom_iff.2 ⟨C, Ctx.mem_restrict_iff.2 ⟨hC, hyfv⟩⟩
        · exact ⟨hdir, hcol, Or.inr (Or.inl ⟨hp0, hqx⟩)⟩
        · exact ⟨hdir, hcol, Or.inr (Or.inr ⟨i, hi, hpi, hqi⟩)⟩
      · rename_i Γ t x A B sub
        rcases htrm with ⟨hdir, hcol, ⟨y, hpy, hqy, hydom⟩ | ⟨hpx, hq0⟩ | ⟨i, hi, hpi, hqi⟩⟩
        · refine ⟨hdir, hcol, Or.inl ⟨y, hpy, hqy, ?_⟩⟩
          obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hydom
          have hyfv : y ∈ (π₀.node (m₀ + m)).term.fv := hfv_var y hpy
          have he_ctx : (π₀.node (m₀ + m)).ctx = Γ := by rw [ctx_eq, hd_e]
          rw [he_ctx]
          exact Ctx.mem_dom_iff.2 ⟨C, Ctx.mem_restrict_iff.2 ⟨hC, hyfv⟩⟩
        · exact ⟨hdir, hcol, Or.inr (Or.inl ⟨hpx, hq0⟩)⟩
        · exact ⟨hdir, hcol, Or.inr (Or.inr ⟨i, hi, hpi, hqi⟩)⟩
      · rename_i Γ t u B C subL subR
        have he_ctx : (π₀.node (m₀ + m)).ctx = Γ := by rw [ctx_eq, hd_e]
        cases hdir : π.dir (idx (m₀ + m)) <;> rw [hdir] at htrm
        · rcases htrm with ⟨hcol, ⟨y, hpy, hqy, hydom⟩ | ⟨i, hi, hpi, hqi⟩⟩
          · refine ⟨hcol, Or.inl ⟨y, hpy, hqy, ?_⟩⟩
            obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hydom
            rw [he_ctx]
            exact Ctx.mem_dom_iff.2 ⟨D, Ctx.mem_restrict_iff.2 ⟨hD, hfv_var y hpy⟩⟩
          · exact ⟨hcol, Or.inr ⟨i, hi, hpi, hqi⟩⟩
        · rcases htrm with ⟨hcol, y, hpy, hqy, hydom⟩
          obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hydom
          rw [he_ctx]
          exact ⟨hcol, y, hpy, hqy,
            Ctx.mem_dom_iff.2 ⟨D, Ctx.mem_restrict_iff.2 ⟨hD, hfv_var y hpy⟩⟩⟩
      · exact htrm.elim
      · rename_i Γ t sub
        have he_ctx : (π₀.node (m₀ + m)).ctx = Γ := by rw [ctx_eq, hd_e]
        rcases htrm with ⟨hdir, hcol, y, hpy, hqy, hydom⟩
        obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hydom
        rw [he_ctx]
        exact ⟨hdir, hcol, y, hpy, hqy,
          Ctx.mem_dom_iff.2 ⟨D, Ctx.mem_restrict_iff.2 ⟨hD, hfv_var y hpy⟩⟩⟩
      · rename_i Γ t u B subL subR
        have he_ctx : (π₀.node (m₀ + m)).ctx = Γ := by rw [ctx_eq, hd_e]
        cases hdir : π.dir (idx (m₀ + m)) <;> rw [hdir] at htrm
        · rcases htrm with ⟨hcol, ⟨y, hpy, hqy, hydom⟩ | ⟨i, hi, hpi, hqi⟩⟩
          · refine ⟨hcol, Or.inl ⟨y, hpy, hqy, ?_⟩⟩
            obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hydom
            rw [he_ctx]
            exact Ctx.mem_dom_iff.2 ⟨D, Ctx.mem_restrict_iff.2 ⟨hD, hfv_var y hpy⟩⟩
          · exact ⟨hcol, Or.inr ⟨i, hi, hpi, hqi⟩⟩
        · rcases htrm with ⟨hcol, y, hpy, hqy, hydom⟩ | ⟨hcol, hp0, hq0⟩ |
              ⟨hcol, i, hi, hpi, hqi⟩
          · obtain ⟨D, hD⟩ := Ctx.mem_dom_iff.1 hydom
            rw [he_ctx]
            exact Or.inl ⟨hcol, y, hpy, hqy,
              Ctx.mem_dom_iff.2 ⟨D, Ctx.mem_restrict_iff.2 ⟨hD, hfv_var y hpy⟩⟩⟩
          · exact Or.inr (Or.inl ⟨hcol, hp0, hq0⟩)
          · exact Or.inr (Or.inr ⟨hcol, i, hi, hpi, hqi⟩)
    · -- Case 2: `idx m₀ + j = idx (m₀ + m) + 1` (an inserted `some Δ` `wk` wrapper!)
      have hne_eq : idx m₀ + j ≠ idx (m₀ + m) := by omega
      have hposj : pos' j = pos (m + 1) := by simp [pos', hm, hne_eq]
      have hcolj : col' j = .blue := by simp [col', hm, hne_eq]
      have hstep2 : idx (m₀ + m + 1) = idx (m₀ + m) + 2 := by
        have := hidx_step_le (m₀ + m); omega
      have hst' : stage (j + 1) = m + 1 := by
        apply hstage_unique (j + 1) (m + 1)
        · rw [show m₀ + (m + 1) = m₀ + m + 1 from by omega]; omega
        · have := hidx_mono (m₀ + m + 1)
          rw [show m₀ + (m + 1) + 1 = m₀ + m + 1 + 1 from by omega]; omega
      have hposj1 : pos' (j + 1) = pos (m + 1) := by
        have hEq' : idx m₀ + (j + 1) = idx (m₀ + (m + 1)) := by
          rw [show m₀ + (m + 1) = m₀ + m + 1 from by omega]; omega
        simp [pos', hst', hEq']
      rw [hposj, hcolj, hposj1]
      -- The node at `idx m₀ + j` is `restrictFVState (some Δ, e')` with `e' = π₀.node (m₀+m+1)`
      have hsome : (stateOf (idx m₀ + j)).1.1.isSome = true := by
        have hdef : idx (m₀ + m + 1) =
            if ((stateOf (idx (m₀ + m) + 1)).1.1).isNone then idx (m₀ + m) + 1
            else idx (m₀ + m) + 2 := rfl
        rw [heq]
        cases hopt : (stateOf (idx (m₀ + m) + 1)).1.1 with
        | none => simp [hopt] at hdef; omega
        | some Δ => rfl
      obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.1 hsome
      have he'_eq : (stateOf (idx m₀ + j)).1.2 = π₀.node (m₀ + (m + 1)) := by
        have hnxt := (hnext_of_some (idx m₀ + j) hsome).2
        have hidx1 : idx m₀ + j + 1 = idx (m₀ + (m + 1)) := by
          rw [show m₀ + (m + 1) = m₀ + m + 1 from by omega]; omega
        rw [← hnxt, hidx1]
      have hnode := (stateOf (idx m₀ + j)).2.1
      have hpair : (stateOf (idx m₀ + j)).1 = (some Δ, π₀.node (m₀ + (m + 1))) :=
        Prod.ext hΔ he'_eq
      rw [hpair] at hnode
      have hch_j := π.step (idx m₀ + j)
      rw [hnode] at hch_j
      have hdir_f : π.dir (idx m₀ + j) = false := (child_restrictFVState_some hch_j).1
      rw [hnode, hdir_f]
      rw [traceStep_iff, destView_restrictFVState_some]
      refine ⟨rfl, rfl, ?_⟩
      cases hp1 : pos (m + 1) with
      | var y =>
        left
        refine ⟨y, rfl, rfl, ?_⟩
        rw [ctx_restrictFVState_none]
        have hyfv := var_mem_fv_of_infProgressing hv htr hp1
        have hydom : y ∈ (π₀.node (m₀ + (m + 1))).ctx.dom := by
          have htr1 := htr.1 (m + 1)
          rw [hp1] at htr1
          have hvr1 := hv (π₀.node (m₀ + (m + 1))) (π₀.reachable (m₀ + (m + 1)))
          rw [traceStep_iff] at htr1; rw [validRoot_iff] at hvr1; rw [ctx_eq]
          cases hd1 : (π₀.node (m₀ + (m + 1))).destView <;> rw [hd1] at htr1 hvr1
          · rcases htr1 with ⟨_, _, ⟨z, h1, _, hz⟩ | ⟨_, _, h1, _⟩⟩
            · cases h1; exact Ctx.dom_subset_of_subset hvr1.1 hz
            · simp at h1
          · exact htr1.elim
          · rcases htr1 with ⟨_, _, ⟨z, h1, _, hz⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩⟩
            · cases h1; exact hz
            · simp at h1
            · simp at h1
          · rcases htr1 with ⟨_, _, ⟨z, h1, _, hz⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩⟩
            · cases h1; exact hz
            · cases h1; exact Ctx.mem_dom_iff.2 ⟨_, hvr1.1⟩
            · simp at h1
          · cases hdir1 : π₀.dir (m₀ + (m + 1)) <;> rw [hdir1] at htr1
            · rcases htr1 with ⟨_, ⟨z, h1, _, hz⟩ | ⟨_, _, h1, _⟩⟩
              · cases h1; exact hz
              · simp at h1
            · rcases htr1 with ⟨_, z, h1, _, hz⟩; cases h1; exact hz
          · exact htr1.elim
          · rcases htr1 with ⟨_, _, z, h1, _, hz⟩; cases h1; exact hz
          · cases hdir1 : π₀.dir (m₀ + (m + 1)) <;> rw [hdir1] at htr1
            · rcases htr1 with ⟨_, ⟨z, h1, _, hz⟩ | ⟨_, _, h1, _⟩⟩
              · cases h1; exact hz
              · simp at h1
            · rcases htr1 with ⟨_, z, h1, _, hz⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, h1, _⟩
              · cases h1; exact hz
              · simp at h1
              · simp at h1
        obtain ⟨B, hB⟩ := Ctx.mem_dom_iff.1 hydom
        exact Ctx.mem_dom_iff.2 ⟨B, Ctx.mem_restrict_iff.2 ⟨hB, hyfv⟩⟩
      | arg i =>
        right
        refine ⟨i, ?_, rfl, rfl⟩
        -- Show `i < (π₀.node (m₀ + (m + 1))).ty.argTypes.length` from `htr.1 (m + 1)`
        have htr1 := htr.1 (m + 1)
        rw [hp1] at htr1
        rw [traceStep_iff] at htr1; rw [ty_eq]
        cases hd1 : (π₀.node (m₀ + (m + 1))).destView <;> rw [hd1] at htr1
        · rcases htr1 with ⟨_, _, ⟨_, h1, _, _⟩ | ⟨j, hj, h1, _⟩⟩
          · simp at h1
          · cases h1; exact hj
        · exact htr1.elim
        · rcases htr1 with ⟨_, _, ⟨_, h1, _, _⟩ | ⟨h1, _⟩ | ⟨j, hj, h1, _⟩⟩
          · simp at h1
          · cases h1; simp [SimpleType.argTypes_arrow]
          · cases h1; simp [SimpleType.argTypes_arrow]; omega
        · rcases htr1 with ⟨_, _, ⟨_, h1, _, _⟩ | ⟨h1, _⟩ | ⟨j, hj, h1, _⟩⟩
          · simp at h1
          · simp at h1
          · cases h1; exact hj
        · cases hdir1 : π₀.dir (m₀ + (m + 1)) <;> rw [hdir1] at htr1
          · rcases htr1 with ⟨_, ⟨_, h1, _, _⟩ | ⟨j, hj, h1, _⟩⟩
            · simp at h1
            · cases h1; exact hj
          · rcases htr1 with ⟨_, _, h1, _, _⟩; simp at h1
        · exact htr1.elim
        · rcases htr1 with ⟨_, _, _, h1, _, _⟩; simp at h1
        · cases hdir1 : π₀.dir (m₀ + (m + 1)) <;> rw [hdir1] at htr1
          · rcases htr1 with ⟨_, ⟨_, h1, _, _⟩ | ⟨j, hj, h1, _⟩⟩
            · simp at h1
            · cases h1; simp [SimpleType.argTypes_arrow]; omega
          · rcases htr1 with ⟨_, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, j, hj, h1, _⟩
            · simp at h1
            · cases h1; simp [SimpleType.argTypes_arrow]
            · cases h1; simp [SimpleType.argTypes_arrow]; omega
  · intro N
    obtain ⟨m, hm, hred⟩ := htr.2 N
    have hge : idx m₀ ≤ idx (m₀ + m) := by
      have hmono : ∀ a b, a ≤ b → idx a ≤ idx b := by
        intro a b hab
        induction hab with
        | refl => exact Nat.le_refl _
        | step _ ih' => exact ih'.trans (Nat.le_of_lt (hidx_mono _))
      exact hmono m₀ (m₀ + m) (Nat.le_add_right _ _)
    let j := idx (m₀ + m) - idx m₀
    have hj_eq : idx m₀ + j = idx (m₀ + m) := by omega
    have hj_ge : N ≤ j := by
      have hstep_ge : ∀ a b, a ≤ b → b - a ≤ idx b - idx a := by
        intro a b hab
        induction hab with
        | refl => simp
        | @step k hk ih' =>
          have h1 := hidx_mono k
          have h2 := hidx_le a k hk
          have h3 : a ≤ k := hk
          change k + 1 - a ≤ idx (k + 1) - idx a
          omega
      have := hstep_ge m₀ (m₀ + m) (Nat.le_add_right _ _)
      omega
    have hst : stage j = m :=
      hstage_unique j m (by omega) (by have := hidx_mono (m₀ + m); omega)
    refine ⟨j, hj_ge, ?_⟩
    simp [col', hst, hj_eq, hred]

end PreDeriv

/-- Restrict a proof's context to the free variables of its subject term, preserving GTC. -/
noncomputable def Proof.restrictFV (P : Proof) : Proof where
  tree := P.tree.restrictFV
  valid := PreDeriv.valid_restrictFV P.valid
  noInfWk := PreDeriv.noInfWk_restrictFV P.noInfWk
  gtc := PreDeriv.gtc_restrictFV P.valid P.gtc

theorem Proof.ctx_restrictFV (P : Proof) : P.restrictFV.ctx = P.ctx.restrict P.term.fv :=
  PreDeriv.ctx_restrictFV P.tree

theorem Proof.term_restrictFV (P : Proof) : P.restrictFV.term = P.term :=
  PreDeriv.term_restrictFV P.tree

theorem Proof.ty_restrictFV (P : Proof) : P.restrictFV.ty = P.ty :=
  PreDeriv.ty_restrictFV P.tree

end

end Papers.arxiv_2606_23573
