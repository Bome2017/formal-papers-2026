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

public import Papers.arxiv_2606_23573.TypingOps
import Mathlib.Data.Finset.Union

/-!
# Subject Reduction (Theorem 1.2)

This module proves Theorem 1.2 (`thr:Uniqueness-SR` part 2 / `thr:SR`) of `arXiv:2606.23573`:
provability in `GTC` is preserved under one-step (`Reduces`) and multi-step (`ReducesStar`)
reduction.

## Main definitions

- `PreDeriv.SubstMap`, `Proof.substNonVar`: cut / simultaneous non-variable substitution on proofs.
- `Proof.stripWk`, `Proof.child`, `Provable.mkApp`: structural proof utilities.

## Main results

- `subject_reduction_at`: position-tracked Subject Reduction (`ReducesAt`).
- `subject_reduction`: Theorem 1.2 (`thr:SR`), one-step Subject Reduction (`Reduces`).
- `subject_reduction_star`: multi-step Subject Reduction (`ReducesStar`).
-/

namespace Papers.arxiv_2606_23573

public section

/-! ### Reachability Utilities on Proofs -/

namespace PreDeriv

theorem Valid.reachable {d e : PreDeriv} (hv : d.Valid) (hr : d.Reachable e) : e.Valid :=
  fun f hf => hv f (reachable_trans hr hf)

theorem NoInfWk.reachable {d e : PreDeriv} (hwk : d.NoInfWk) (hr : d.Reachable e) : e.NoInfWk :=
  fun f hf => hwk f (reachable_trans hr hf)

end PreDeriv

/-- Strip all leading `wk` rules from a `Proof`, returning a non-`wk` `Proof` with subset context
and identical subject term and type. -/
theorem Proof.stripWk (P : Proof) :
    ∃ P' : Proof, P'.ctx.Subset P.ctx ∧ P'.term = P.term ∧ P'.ty = P.ty ∧
      ∀ Γ t A sub, P'.tree.destView ≠ .wk Γ t A sub := by
  obtain ⟨d, hr, hsub, hterm, hty, hnonwk⟩ := PreDeriv.stripWk P.valid P.noInfWk
  exact ⟨⟨⟨d, P.valid.reachable hr, P.noInfWk.reachable hr⟩, P.gtc.reachable hr⟩,
    hsub, hterm, hty, hnonwk⟩

/-- Extract a child `Proof` along an edge `P.tree.Child dir sub`. -/
@[expose] def Proof.child (P : Proof) {dir : Bool} {sub : PreDeriv} (hc : P.tree.Child dir sub) :
    Proof where
  tree := sub
  valid := P.valid.child hc
  noInfWk := P.noInfWk.child hc
  gtc := P.gtc.child hc

/-! ### Simultaneous Non-Variable Substitution (`substNonVar`) -/

private lemma not_isVar_simulSubst {s : Term} (hns : ¬ s.isVar) (σ : Var → Term) :
    ¬ (s.simulSubst σ).isVar := by
  rcases Term.cases_term s with ⟨x, rfl⟩ | ⟨x, A, b, rfl⟩ | ⟨a, b, rfl⟩ | rfl |
      ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact (hns (Term.isVar_var x)).elim
  · let z := firstFresh (b.fvFinset ∪ b.fvFinset.biUnion (fun w => (σ w).fvFinset))
    have hz : z ∉ b.fvFinset ∪ b.fvFinset.biUnion (fun w => (σ w).fvFinset) :=
      firstFresh_not_mem _
    simp only [Finset.mem_union, Term.mem_fvFinset, Finset.mem_biUnion, not_or,
      not_exists, not_and] at hz
    rw [Term.simulSubst_abs σ x z A b (fun h => hz.1 h.1) (fun w hw _ => hz.2 w hw)]
    exact Term.not_isVar_abs _ _ _
  · rw [Term.simulSubst_app]; exact Term.not_isVar_app _ _
  · rw [Term.simulSubst_zero]; exact Term.not_isVar_zero
  · rw [Term.simulSubst_succ]; exact Term.not_isVar_succ _
  · rw [Term.simulSubst_cond]; exact Term.not_isVar_cond _ _

namespace PreDeriv

/-- Substitution environment turning `ρ : Var → Option Var` into `Var → Term`, sending `none` to
the fixed non-variable term `u` and `some w` to `Term.var w`. -/
def substEnvOf (u : Term) (ρ : Var → Option Var) (v : Var) : Term :=
  match ρ v with
  | none => u
  | some w => Term.var w

@[simp]
theorem substEnvOf_none (u : Term) (ρ : Var → Option Var) {v : Var} (h : ρ v = none) :
    substEnvOf u ρ v = u := by simp [substEnvOf, h]

@[simp]
theorem substEnvOf_some (u : Term) (ρ : Var → Option Var) {v w : Var} (h : ρ v = some w) :
    substEnvOf u ρ v = Term.var w := by simp [substEnvOf, h]

theorem substEnvOf_update_some (u : Term) (ρ : Var → Option Var) (y z : Var) :
    substEnvOf u (Function.update ρ y (some z)) =
      Function.update (substEnvOf u ρ) y (Term.var z) := by
  funext w
  by_cases hwy : w = y
  · subst hwy; simp [substEnvOf]
  · simp [substEnvOf, hwy]

/-- Context compatibility for simultaneous substitution of `none`-variables by a term of type `B`
and renaming of `some w`-variables into `Δ`. -/
abbrev SubstMap (B : SimpleType) (ρ : Var → Option Var) (Γ Δ : Ctx) : Prop :=
  ∀ v C, (v, C) ∈ Γ.bindings →
    match ρ v with
    | none => C = B
    | some w => (w, C) ∈ Δ.bindings

private lemma substMap_sub_left {B : SimpleType} {ρ : Var → Option Var} {Γ₁ Γ₂ Δ : Ctx}
    (hsub : Γ₁.Subset Γ₂) (hmap : SubstMap B ρ Γ₂ Δ) : SubstMap B ρ Γ₁ Δ :=
  fun v C hv => hmap v C (hsub (v, C) hv)

private noncomputable def substFresh (u : Term) (Δ : Ctx) (body : Term)
    (ρ : Var → Option Var) : Var :=
  firstFresh (Δ.dom ∪ body.fvFinset ∪ u.fvFinset ∪
    body.fvFinset.image (fun w => (ρ w).getD 0))

private lemma substFresh_not_dom (u : Term) (Δ : Ctx) (body : Term) (ρ : Var → Option Var) :
    substFresh u Δ body ρ ∉ Δ.dom := fun h =>
  firstFresh_not_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h)))

private lemma substFresh_not_body (u : Term) (Δ : Ctx) (body : Term) (ρ : Var → Option Var) :
    substFresh u Δ body ρ ∉ body.fv := fun h =>
  firstFresh_not_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Term.mem_fvFinset.2 h))))

private lemma substFresh_not_u (u : Term) (Δ : Ctx) (body : Term) (ρ : Var → Option Var) :
    substFresh u Δ body ρ ∉ u.fv := fun h =>
  firstFresh_not_mem _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Term.mem_fvFinset.2 h)))

private lemma substFresh_ne_some (u : Term) (Δ : Ctx) (body : Term) (ρ : Var → Option Var)
    {w v : Var} (hw : w ∈ body.fv) (hρ : ρ w = some v) :
    substFresh u Δ body ρ ≠ v := fun h => by
  apply firstFresh_not_mem
    (Δ.dom ∪ body.fvFinset ∪ u.fvFinset ∪ body.fvFinset.image (fun w => (ρ w).getD 0))
  refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, Term.mem_fvFinset.2 hw, ?_⟩)
  rw [hρ]; exact h.symm

private lemma substFresh_not_fv_env (u : Term) (Δ : Ctx) (body : Term) (ρ : Var → Option Var)
    {w : Var} (hw : w ∈ body.fv) : substFresh u Δ body ρ ∉ (substEnvOf u ρ w).fv := by
  cases hρ : ρ w with
  | none =>
    rw [substEnvOf_none u ρ hρ]
    exact substFresh_not_u u Δ body ρ
  | some v =>
    rw [substEnvOf_some u ρ hρ, Term.fv_var, Set.mem_singleton_iff]
    exact substFresh_ne_some u Δ body ρ hw hρ

private abbrev SubstState : Type :=
  (Option Ctx × PreDeriv) ⊕ ((Var → Option Var) × Ctx × PreDeriv)

private noncomputable def substStep (Q : Proof) : SubstState → DerivView SubstState
  | .inl (none, e) =>
    match e.destView with
    | .wk Γ t A sub => .wk Γ t A (.inl (none, sub))
    | .var Γ x A => .var Γ x A
    | .abs Γ x A B body sub => .abs Γ x A B body (.inl (none, sub))
    | .apVar Γ t x A B sub => .apVar Γ t x A B (.inl (none, sub))
    | .apNotVar Γ t s B C subL subR =>
      .apNotVar Γ t s B C (.inl (none, subL)) (.inl (none, subR))
    | .zero Γ => .zero Γ
    | .succ Γ t sub => .succ Γ t (.inl (none, sub))
    | .cond Γ t s B subL subR =>
      .cond Γ t s B (.inl (none, subL)) (.inl (none, subR))
  | .inl (some Δ, e) => .wk Δ e.term e.ty (.inl (none, e))
  | .inr (ρ, Δ, e) =>
    match e.destView with
    | .wk _ t A sub => .wk Δ (t.simulSubst (substEnvOf Q.term ρ)) A (.inr (ρ, Δ, sub))
    | .var _ v C =>
      match ρ v with
      | none => .wk Δ Q.term C (.inl (none, Q.tree))
      | some w => .var Δ w C
    | .abs _ y C D body sub =>
      let z := substFresh Q.term Δ body ρ
      .abs Δ z C D (body.simulSubst (substEnvOf Q.term (Function.update ρ y (some z))))
        (.inr (Function.update ρ y (some z), Δ.cons z C (substFresh_not_dom Q.term Δ body ρ), sub))
    | .apVar _ t v C D sub =>
      match ρ v with
      | none =>
        .apNotVar Δ (t.simulSubst (substEnvOf Q.term ρ)) Q.term C D
          (.inr (ρ, Δ, sub)) (.inl (some Δ, Q.tree))
      | some w =>
        .apVar Δ (t.simulSubst (substEnvOf Q.term ρ)) w C D (.inr (ρ, Δ, sub))
    | .apNotVar _ t s C D subL subR =>
      .apNotVar Δ (t.simulSubst (substEnvOf Q.term ρ)) (s.simulSubst (substEnvOf Q.term ρ)) C D
        (.inr (ρ, Δ, subL)) (.inr (ρ, Δ, subR))
    | .zero _ => .zero Δ
    | .succ _ t sub => .succ Δ (t.simulSubst (substEnvOf Q.term ρ)) (.inr (ρ, Δ, sub))
    | .cond _ t s C subL subR =>
      .cond Δ (t.simulSubst (substEnvOf Q.term ρ)) (s.simulSubst (substEnvOf Q.term ρ)) C
        (.inr (ρ, Δ, subL)) (.inr (ρ, Δ, subR))

private noncomputable def substNode (Q : Proof) (st : SubstState) : PreDeriv :=
  corec (substStep Q) st

private lemma destView_substNode_inl_none (Q : Proof) (e : PreDeriv) :
    (substNode Q (.inl (none, e))).destView =
      match e.destView with
      | .wk Γ t A sub => .wk Γ t A (substNode Q (.inl (none, sub)))
      | .var Γ x A => .var Γ x A
      | .abs Γ x A B body sub => .abs Γ x A B body (substNode Q (.inl (none, sub)))
      | .apVar Γ t x A B sub => .apVar Γ t x A B (substNode Q (.inl (none, sub)))
      | .apNotVar Γ t s B C subL subR =>
        .apNotVar Γ t s B C (substNode Q (.inl (none, subL))) (substNode Q (.inl (none, subR)))
      | .zero Γ => .zero Γ
      | .succ Γ t sub => .succ Γ t (substNode Q (.inl (none, sub)))
      | .cond Γ t s B subL subR =>
        .cond Γ t s B (substNode Q (.inl (none, subL))) (substNode Q (.inl (none, subR))) := by
  unfold substNode; rw [destView_corec]; simp only [substStep]
  cases e.destView <;> rfl

private lemma destView_substNode_inl_some (Q : Proof) (Δ : Ctx) (e : PreDeriv) :
    (substNode Q (.inl (some Δ, e))).destView =
      .wk Δ e.term e.ty (substNode Q (.inl (none, e))) := by
  unfold substNode; rw [destView_corec]; rfl

private lemma ctx_substNode_inl_none (Q : Proof) (e : PreDeriv) :
    (substNode Q (.inl (none, e))).ctx = e.ctx := by
  rw [ctx_eq, ctx_eq, destView_substNode_inl_none]; cases e.destView <;> rfl

private lemma term_substNode_inl_none (Q : Proof) (e : PreDeriv) :
    (substNode Q (.inl (none, e))).term = e.term := by
  rw [term_eq, term_eq, destView_substNode_inl_none]; cases e.destView <;> rfl

private lemma ty_substNode_inl_none (Q : Proof) (e : PreDeriv) :
    (substNode Q (.inl (none, e))).ty = e.ty := by
  rw [ty_eq, ty_eq, destView_substNode_inl_none]; cases e.destView <;> rfl

private lemma destView_substNode_inr (Q : Proof) (ρ : Var → Option Var) (Δ : Ctx) (e : PreDeriv) :
    (substNode Q (.inr (ρ, Δ, e))).destView =
      match e.destView with
      | .wk _ t A sub =>
        .wk Δ (t.simulSubst (substEnvOf Q.term ρ)) A (substNode Q (.inr (ρ, Δ, sub)))
      | .var _ v C =>
        match ρ v with
        | none => .wk Δ Q.term C (substNode Q (.inl (none, Q.tree)))
        | some w => .var Δ w C
      | .abs _ y C D body sub =>
        let z := substFresh Q.term Δ body ρ
        .abs Δ z C D (body.simulSubst (substEnvOf Q.term (Function.update ρ y (some z))))
          (substNode Q (.inr (Function.update ρ y (some z),
            Δ.cons z C (substFresh_not_dom Q.term Δ body ρ), sub)))
      | .apVar _ t v C D sub =>
        match ρ v with
        | none =>
          .apNotVar Δ (t.simulSubst (substEnvOf Q.term ρ)) Q.term C D
            (substNode Q (.inr (ρ, Δ, sub))) (substNode Q (.inl (some Δ, Q.tree)))
        | some w =>
          .apVar Δ (t.simulSubst (substEnvOf Q.term ρ)) w C D (substNode Q (.inr (ρ, Δ, sub)))
      | .apNotVar _ t s C D subL subR =>
        .apNotVar Δ (t.simulSubst (substEnvOf Q.term ρ)) (s.simulSubst (substEnvOf Q.term ρ)) C D
          (substNode Q (.inr (ρ, Δ, subL))) (substNode Q (.inr (ρ, Δ, subR)))
      | .zero _ => .zero Δ
      | .succ _ t sub =>
        .succ Δ (t.simulSubst (substEnvOf Q.term ρ)) (substNode Q (.inr (ρ, Δ, sub)))
      | .cond _ t s C subL subR =>
        .cond Δ (t.simulSubst (substEnvOf Q.term ρ)) (s.simulSubst (substEnvOf Q.term ρ)) C
          (substNode Q (.inr (ρ, Δ, subL))) (substNode Q (.inr (ρ, Δ, subR))) := by
  unfold substNode; rw [destView_corec]; simp only [substStep]
  cases e.destView with
  | var _ v _ => dsimp only; cases ρ v <;> rfl
  | apVar _ _ v _ _ _ => dsimp only; cases ρ v <;> rfl
  | _ => rfl

private lemma ctx_substNode_inr (Q : Proof) (ρ : Var → Option Var) (Δ : Ctx) (e : PreDeriv) :
    (substNode Q (.inr (ρ, Δ, e))).ctx = Δ := by
  rw [ctx_eq, destView_substNode_inr]
  cases e.destView <;> simp only
  · cases ρ _ <;> rfl
  · cases ρ _ <;> rfl

private lemma ty_substNode_inr (Q : Proof) (ρ : Var → Option Var) (Δ : Ctx) (e : PreDeriv) :
    (substNode Q (.inr (ρ, Δ, e))).ty = e.ty := by
  rw [ty_eq, ty_eq, destView_substNode_inr]
  cases e.destView <;> simp only
  · cases ρ _ <;> rfl
  · cases ρ _ <;> rfl

private lemma term_substNode_inr (Q : Proof) (ρ : Var → Option Var) (Δ : Ctx) (e : PreDeriv) :
    (substNode Q (.inr (ρ, Δ, e))).term = e.term.simulSubst (substEnvOf Q.term ρ) := by
  rw [term_eq, term_eq, destView_substNode_inr]
  cases e.destView <;> simp only [Term.simulSubst_var, Term.simulSubst_app,
    Term.simulSubst_zero, Term.simulSubst_succ, Term.simulSubst_cond]
  · rename_i Γ v C
    cases hρ : ρ v <;> simp [substEnvOf, hρ]
  · rename_i Γ y C D body sub
    rw [substEnvOf_update_some]
    exact (Term.simulSubst_abs (substEnvOf Q.term ρ) y (substFresh Q.term Δ body ρ) C body
      (fun h => substFresh_not_body Q.term Δ body ρ h.1)
      (fun w hw _ => substFresh_not_fv_env Q.term Δ body ρ hw)).symm
  · rename_i Γ t v C D sub
    cases hρ : ρ v <;> simp [substEnvOf, hρ]

private lemma valid_substNode (Q : Proof) (hns : ¬ Q.term.isVar)
    {ρ : Var → Option Var} {Δ : Ctx} {d : PreDeriv}
    (hv : d.Valid) (hQsub : Q.ctx.Subset Δ) (hmap : SubstMap Q.ty ρ d.ctx Δ) :
    (substNode Q (.inr (ρ, Δ, d))).Valid := by
  let I : SubstState → Prop
    | .inl (none, e) => e.Valid
    | .inl (some Δ', e) => e.Valid ∧ e.ctx.Subset Δ'
    | .inr (ρ', Δ', e) => e.Valid ∧ Q.ctx.Subset Δ' ∧ SubstMap Q.ty ρ' e.ctx Δ'
  apply valid_corec (substStep Q) I _ (a := .inr (ρ, Δ, d)) ⟨hv, hQsub, hmap⟩
  intro st hI
  rcases st with ⟨opt, e⟩ | ⟨ρ', Δ', e⟩
  · cases opt with
    | none =>
      have hvr := hI.root
      rw [validRoot_iff] at hvr
      constructor
      · change (substNode Q (.inl (none, e))).ValidRoot
        rw [validRoot_iff, destView_substNode_inl_none]
        cases he : e.destView with
        | wk Γ t A sub =>
          rw [he] at hvr; dsimp only at hvr ⊢
          exact ⟨by rw [ctx_substNode_inl_none]; exact hvr.1,
            (term_substNode_inl_none Q _).trans hvr.2.1,
            (ty_substNode_inl_none Q _).trans hvr.2.2⟩
        | var Γ x A => rw [he] at hvr; exact hvr
        | abs Γ x A B body sub =>
          rw [he] at hvr; dsimp only at hvr ⊢
          rcases hvr with ⟨hx, hc, ht, hty⟩
          exact ⟨hx, (ctx_substNode_inl_none Q _).trans hc,
            (term_substNode_inl_none Q _).trans ht, (ty_substNode_inl_none Q _).trans hty⟩
        | apVar Γ t x A B sub =>
          rw [he] at hvr; dsimp only at hvr ⊢
          rcases hvr with ⟨hx, hc, ht, hty⟩
          exact ⟨hx, (ctx_substNode_inl_none Q _).trans hc,
            (term_substNode_inl_none Q _).trans ht, (ty_substNode_inl_none Q _).trans hty⟩
        | apNotVar Γ t s B C sL sR =>
          rw [he] at hvr; dsimp only at hvr ⊢
          rcases hvr with ⟨hns', hcL, htL, htyL, hcR, htR, htyR⟩
          exact ⟨hns', (ctx_substNode_inl_none Q _).trans hcL,
            (term_substNode_inl_none Q _).trans htL, (ty_substNode_inl_none Q _).trans htyL,
            (ctx_substNode_inl_none Q _).trans hcR,
            (term_substNode_inl_none Q _).trans htR, (ty_substNode_inl_none Q _).trans htyR⟩
        | zero Γ => trivial
        | succ Γ t sub =>
          rw [he] at hvr; dsimp only at hvr ⊢
          exact ⟨(ctx_substNode_inl_none Q _).trans hvr.1,
            (term_substNode_inl_none Q _).trans hvr.2.1,
            (ty_substNode_inl_none Q _).trans hvr.2.2⟩
        | cond Γ t s B sL sR =>
          rw [he] at hvr; dsimp only at hvr ⊢
          rcases hvr with ⟨hcL, htL, htyL, hcR, htR, htyR⟩
          exact ⟨(ctx_substNode_inl_none Q _).trans hcL,
            (term_substNode_inl_none Q _).trans htL, (ty_substNode_inl_none Q _).trans htyL,
            (ctx_substNode_inl_none Q _).trans hcR,
            (term_substNode_inl_none Q _).trans htR, (ty_substNode_inl_none Q _).trans htyR⟩
      · simp only [substStep]
        cases he : e.destView with
        | wk _ _ _ sub => exact hI.child (by rw [child_iff, he]; exact ⟨rfl, rfl⟩)
        | var _ _ _ => trivial
        | abs _ _ _ _ _ sub => exact hI.child (by rw [child_iff, he]; exact ⟨rfl, rfl⟩)
        | apVar _ _ _ _ _ sub => exact hI.child (by rw [child_iff, he]; exact ⟨rfl, rfl⟩)
        | apNotVar _ _ _ _ _ sL sR =>
          exact ⟨hI.child (by rw [child_iff, he]; exact Or.inl ⟨rfl, rfl⟩),
            hI.child (by rw [child_iff, he]; exact Or.inr ⟨rfl, rfl⟩)⟩
        | zero _ => trivial
        | succ _ _ sub => exact hI.child (by rw [child_iff, he]; exact ⟨rfl, rfl⟩)
        | cond _ _ _ _ sL sR =>
          exact ⟨hI.child (by rw [child_iff, he]; exact Or.inl ⟨rfl, rfl⟩),
            hI.child (by rw [child_iff, he]; exact Or.inr ⟨rfl, rfl⟩)⟩
    | some Δ' =>
      refine ⟨?_, hI.1⟩
      change (substNode Q (.inl (some Δ', e))).ValidRoot
      rw [validRoot_iff, destView_substNode_inl_some]
      exact ⟨by rw [ctx_substNode_inl_none]; exact hI.2,
        term_substNode_inl_none Q e, ty_substNode_inl_none Q e⟩
  · rcases hI with ⟨hev, hQsub', hmap'⟩
    have hvr := hev.root
    rw [validRoot_iff] at hvr
    have he_ctx := ctx_eq e
    constructor
    · change (substNode Q (.inr (ρ', Δ', e))).ValidRoot
      rw [validRoot_iff, destView_substNode_inr]
      cases he : e.destView with
      | wk Γ t A sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        exact ⟨by rw [ctx_substNode_inr]; exact Ctx.subset_refl Δ',
          (term_substNode_inr Q ρ' Δ' sub).trans (congrArg _ hvr.2.1),
          (ty_substNode_inr Q ρ' Δ' sub).trans hvr.2.2⟩
      | var Γ v C =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        have hv_mem := hmap' v C (he_ctx ▸ hvr)
        cases hρ : ρ' v with
        | none =>
          rw [hρ] at hv_mem; dsimp only at hv_mem ⊢
          exact ⟨by rw [ctx_substNode_inl_none]; exact hQsub',
            term_substNode_inl_none Q Q.tree, (ty_substNode_inl_none Q Q.tree).trans hv_mem.symm⟩
        | some w =>
          rw [hρ] at hv_mem; exact hv_mem
      | abs Γ y C D body sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        rcases hvr with ⟨hy, _, hbody, hty⟩
        let z := substFresh Q.term Δ' body ρ'
        let ρ'' := Function.update ρ' y (some z)
        let Δ'' := Δ'.cons z C (substFresh_not_dom Q.term Δ' body ρ')
        refine ⟨substFresh_not_dom Q.term Δ' body ρ', ctx_substNode_inr Q ρ'' Δ'' sub,
          (term_substNode_inr Q ρ'' Δ'' sub).trans (congrArg _ hbody),
          (ty_substNode_inr Q ρ'' Δ'' sub).trans hty⟩
      | apVar Γ t v C D sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        rcases hvr with ⟨hv_mem, _, ht, hty⟩
        have hv_map := hmap' v C (he_ctx ▸ hv_mem)
        cases hρ : ρ' v with
        | none =>
          rw [hρ] at hv_map; dsimp only at hv_map ⊢
          refine ⟨hns, ctx_substNode_inr Q ρ' Δ' sub,
            (term_substNode_inr Q ρ' Δ' sub).trans (congrArg _ ht),
            (ty_substNode_inr Q ρ' Δ' sub).trans hty, ?_, ?_, ?_⟩
          · rw [ctx_eq, destView_substNode_inl_some]
          · rw [term_eq, destView_substNode_inl_some]
          · rw [ty_eq, destView_substNode_inl_some]; exact hv_map.symm
        | some w =>
          rw [hρ] at hv_map; dsimp only at hv_map ⊢
          exact ⟨hv_map, ctx_substNode_inr Q ρ' Δ' sub,
            (term_substNode_inr Q ρ' Δ' sub).trans (congrArg _ ht),
            (ty_substNode_inr Q ρ' Δ' sub).trans hty⟩
      | apNotVar Γ t s C D subL subR =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        rcases hvr with ⟨hns_s, _, ht, htyL, _, hs, htyR⟩
        exact ⟨not_isVar_simulSubst hns_s _,
          ctx_substNode_inr Q ρ' Δ' subL,
          (term_substNode_inr Q ρ' Δ' subL).trans (congrArg _ ht),
          (ty_substNode_inr Q ρ' Δ' subL).trans htyL,
          ctx_substNode_inr Q ρ' Δ' subR,
          (term_substNode_inr Q ρ' Δ' subR).trans (congrArg _ hs),
          (ty_substNode_inr Q ρ' Δ' subR).trans htyR⟩
      | zero Γ => trivial
      | succ Γ t sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        exact ⟨ctx_substNode_inr Q ρ' Δ' sub,
          (term_substNode_inr Q ρ' Δ' sub).trans (congrArg _ hvr.2.1),
          (ty_substNode_inr Q ρ' Δ' sub).trans hvr.2.2⟩
      | cond Γ t s C subL subR =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        rcases hvr with ⟨_, ht, htyL, _, hs, htyR⟩
        exact ⟨ctx_substNode_inr Q ρ' Δ' subL,
          (term_substNode_inr Q ρ' Δ' subL).trans (congrArg _ ht),
          (ty_substNode_inr Q ρ' Δ' subL).trans htyL,
          ctx_substNode_inr Q ρ' Δ' subR,
          (term_substNode_inr Q ρ' Δ' subR).trans (congrArg _ hs),
          (ty_substNode_inr Q ρ' Δ' subR).trans htyR⟩
    · simp only [substStep]
      cases he : e.destView with
      | wk Γ t A sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        have hch : e.Child false sub := by rw [child_iff, he]; exact ⟨rfl, rfl⟩
        exact ⟨hev.child hch, hQsub', substMap_sub_left (he_ctx ▸ hvr.1) hmap'⟩
      | var Γ v C =>
        dsimp only
        cases ρ' v with
        | none => exact Q.valid
        | some w => trivial
      | abs Γ y C D body sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        rcases hvr with ⟨hy, hctx_sub, _, _⟩
        have hch : e.Child false sub := by rw [child_iff, he]; exact ⟨rfl, rfl⟩
        let z := substFresh Q.term Δ' body ρ'
        refine ⟨hev.child hch, Ctx.subset_trans hQsub' (Ctx.subset_cons z C Δ' _), ?_⟩
        intro v E hv'
        rw [hctx_sub, Ctx.bindings_cons] at hv'
        rcases List.mem_cons.1 hv' with hEq | hv''
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp only [Function.update_self, Ctx.bindings_cons]
          exact List.mem_cons_self
        · have hvy : v ≠ y := fun h => hy (Ctx.mem_dom_iff.2 ⟨E, h ▸ hv''⟩)
          simp only [Function.update_of_ne hvy]
          have hm := hmap' v E (he_ctx ▸ hv'')
          cases hρv : ρ' v <;> rw [hρv] at hm
          · exact hm
          · exact Ctx.subset_cons z C Δ' _ _ hm
      | apVar Γ t v C D sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        have hch : e.Child false sub := by rw [child_iff, he]; exact ⟨rfl, rfl⟩
        have hmap_sub : SubstMap Q.ty ρ' sub.ctx Δ' := by
          rw [hvr.2.1, ← he_ctx]; exact hmap'
        cases ρ' v with
        | none => exact ⟨⟨hev.child hch, hQsub', hmap_sub⟩, ⟨Q.valid, hQsub'⟩⟩
        | some w => exact ⟨hev.child hch, hQsub', hmap_sub⟩
      | apNotVar Γ t s C D subL subR =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        have hchL : e.Child false subL := by rw [child_iff, he]; exact Or.inl ⟨rfl, rfl⟩
        have hchR : e.Child true subR := by rw [child_iff, he]; exact Or.inr ⟨rfl, rfl⟩
        exact ⟨⟨hev.child hchL, hQsub', by rw [hvr.2.1, ← he_ctx]; exact hmap'⟩,
          ⟨hev.child hchR, hQsub', by rw [hvr.2.2.2.2.1, ← he_ctx]; exact hmap'⟩⟩
      | zero Γ => trivial
      | succ Γ t sub =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        have hch : e.Child false sub := by rw [child_iff, he]; exact ⟨rfl, rfl⟩
        exact ⟨hev.child hch, hQsub', by rw [hvr.1, ← he_ctx]; exact hmap'⟩
      | cond Γ t s C subL subR =>
        rw [he] at hvr he_ctx; dsimp only at hvr he_ctx ⊢
        have hchL : e.Child false subL := by rw [child_iff, he]; exact Or.inl ⟨rfl, rfl⟩
        have hchR : e.Child true subR := by rw [child_iff, he]; exact Or.inr ⟨rfl, rfl⟩
        exact ⟨⟨hev.child hchL, hQsub', by rw [hvr.1, ← he_ctx]; exact hmap'⟩,
          ⟨hev.child hchR, hQsub', by rw [hvr.2.2.2.1, ← he_ctx]; exact hmap'⟩⟩

private lemma child_substNode_inv (Q : Proof) {st : SubstState} {f : PreDeriv} {dir : Bool}
    (hc : (substNode Q st).Child dir f) :
    match st with
    | .inl (none, e) => ∃ e', e.Child dir e' ∧ f = substNode Q (.inl (none, e'))
    | .inl (some _, e) => dir = false ∧ f = substNode Q (.inl (none, e))
    | .inr (ρ, Δ, e) =>
      (∃ ρ' Δ' e', e.Child dir e' ∧ f = substNode Q (.inr (ρ', Δ', e')) ∧
        ((ρ' = ρ ∧ Δ' = Δ ∧ ∀ Γ y C D body sub, e.destView ≠ .abs Γ y C D body sub) ∨
         ∃ Γ y C D body sub, e.destView = .abs Γ y C D body sub ∧
           ρ' = Function.update ρ y (some (substFresh Q.term Δ body ρ)) ∧
           Δ' = Δ.cons (substFresh Q.term Δ body ρ) C (substFresh_not_dom Q.term Δ body ρ))) ∨
      (f = substNode Q (.inl (none, Q.tree)) ∨ f = substNode Q (.inl (some Δ, Q.tree))) := by
  rcases st with ⟨opt, e⟩ | ⟨ρ, Δ, e⟩
  · cases opt with
    | none =>
      rw [child_iff, destView_substNode_inl_none] at hc
      cases he : e.destView with
      | wk _ _ _ _ | abs _ _ _ _ _ _ | apVar _ _ _ _ _ _ | succ _ _ _ =>
        rw [he] at hc; dsimp only at hc
        exact ⟨_, by rw [child_iff, he]; exact ⟨hc.1, rfl⟩, hc.2⟩
      | var _ _ _ | zero _ => rw [he] at hc; exact hc.elim
      | apNotVar _ _ _ _ _ _ _ | cond _ _ _ _ _ _ =>
        rw [he] at hc; dsimp only at hc
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, by rw [child_iff, he]; exact Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨_, by rw [child_iff, he]; exact Or.inr ⟨rfl, rfl⟩, rfl⟩
    | some Δ' =>
      rw [child_iff, destView_substNode_inl_some] at hc
      exact hc
  · rw [child_iff, destView_substNode_inr] at hc
    cases he : e.destView with
    | wk _ _ _ _ =>
      rw [he] at hc; dsimp only at hc
      exact Or.inl ⟨ρ, Δ, _, by rw [child_iff, he]; exact ⟨hc.1, rfl⟩, hc.2,
        Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩
    | var Γ v C =>
      rw [he] at hc; dsimp only at hc
      cases hρ : ρ v with
      | none => rw [hρ] at hc; dsimp only at hc; exact Or.inr (Or.inl hc.2)
      | some w => rw [hρ] at hc; exact hc.elim
    | abs Γ y C D body sub =>
      rw [he] at hc; dsimp only at hc
      exact Or.inl ⟨_, _, sub, by rw [child_iff, he]; exact ⟨hc.1, rfl⟩, hc.2,
        Or.inr ⟨Γ, y, C, D, body, sub, he, rfl, rfl⟩⟩
    | apVar Γ t v C D sub =>
      rw [he] at hc; dsimp only at hc
      cases hρ : ρ v with
      | none =>
        rw [hρ] at hc; dsimp only at hc
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨ρ, Δ, sub, by rw [child_iff, he]; exact ⟨rfl, rfl⟩, rfl,
            Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩
        · exact Or.inr (Or.inr rfl)
      | some w =>
        rw [hρ] at hc; dsimp only at hc
        exact Or.inl ⟨ρ, Δ, sub, by rw [child_iff, he]; exact ⟨hc.1, rfl⟩, hc.2,
          Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩
    | apNotVar _ _ _ _ _ _ _ =>
      rw [he] at hc; dsimp only at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ρ, Δ, _, by rw [child_iff, he]; exact Or.inl ⟨rfl, rfl⟩, rfl,
          Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩
      · exact Or.inl ⟨ρ, Δ, _, by rw [child_iff, he]; exact Or.inr ⟨rfl, rfl⟩, rfl,
          Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩
    | zero _ => rw [he] at hc; exact hc.elim
    | succ _ _ _ =>
      rw [he] at hc; dsimp only at hc
      exact Or.inl ⟨ρ, Δ, _, by rw [child_iff, he]; exact ⟨hc.1, rfl⟩, hc.2,
        Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩
    | cond _ _ _ _ _ _ =>
      rw [he] at hc; dsimp only at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ρ, Δ, _, by rw [child_iff, he]; exact Or.inl ⟨rfl, rfl⟩, rfl,
          Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩
      · exact Or.inl ⟨ρ, Δ, _, by rw [child_iff, he]; exact Or.inr ⟨rfl, rfl⟩, rfl,
          Or.inl ⟨rfl, rfl, fun _ _ _ _ _ _ h => by rw [he] at h; exact nomatch h⟩⟩

private lemma noInfWk_substNode (Q : Proof) {ρ : Var → Option Var} {Δ : Ctx} {d : PreDeriv}
    (hwk : d.NoInfWk) : (substNode Q (.inr (ρ, Δ, d))).NoInfWk := by
  have hacc_inl_none : ∀ e, Q.tree.Reachable e →
      Acc (fun y x => x.WkStep y) (substNode Q (.inl (none, e))) := by
    intro e he
    have hacc := Q.noInfWk e he
    clear he
    induction hacc with
    | intro x _ ih =>
      refine Acc.intro _ (fun y hy => ?_)
      rcases hy with ⟨_, _, _, hdest⟩
      rw [destView_substNode_inl_none] at hdest
      cases hx : x.destView <;> rw [hx] at hdest <;> dsimp only at hdest
      · rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
        exact ih _ ⟨_, _, _, hx⟩
      all_goals exact nomatch hdest
  have hacc_inl_some : ∀ Δ' e, Q.tree.Reachable e →
      Acc (fun y x => x.WkStep y) (substNode Q (.inl (some Δ', e))) := by
    intro Δ' e he
    refine Acc.intro _ (fun y hy => ?_)
    rcases hy with ⟨_, _, _, hdest⟩
    rw [destView_substNode_inl_some] at hdest
    rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
    exact hacc_inl_none e he
  have hacc_inr : ∀ ρ' Δ' e, d.Reachable e →
      Acc (fun y x => x.WkStep y) (substNode Q (.inr (ρ', Δ', e))) := by
    intro ρ' Δ' e he
    have hacc := hwk e he
    clear he
    induction hacc generalizing ρ' Δ' with
    | intro x _ ih =>
      refine Acc.intro _ (fun y hy => ?_)
      rcases hy with ⟨_, _, _, hdest⟩
      rw [destView_substNode_inr] at hdest
      cases hx : x.destView <;> rw [hx] at hdest <;> dsimp only at hdest
      · rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
        exact ih _ ⟨_, _, _, hx⟩ ρ' Δ'
      · rename_i Γ v C
        cases hρ : ρ' v <;> rw [hρ] at hdest <;> dsimp only at hdest
        · rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
          exact hacc_inl_none Q.tree (reachable_refl Q.tree)
        · exact nomatch hdest
      · exact nomatch hdest
      · rename_i Γ t v C D sub
        cases hρ : ρ' v <;> rw [hρ] at hdest <;> dsimp only at hdest <;> exact nomatch hdest
      · exact nomatch hdest
      · exact nomatch hdest
      · exact nomatch hdest
      · exact nomatch hdest
  intro f hreach
  suffices hinv : (∃ opt e, Q.tree.Reachable e ∧ f = substNode Q (.inl (opt, e))) ∨
      (∃ ρ' Δ' e, d.Reachable e ∧ f = substNode Q (.inr (ρ', Δ', e))) by
    rcases hinv with ⟨opt, e, he, rfl⟩ | ⟨ρ', Δ', e, he, rfl⟩
    · cases opt with
      | none => exact hacc_inl_none e he
      | some Δ' => exact hacc_inl_some Δ' e he
    · exact hacc_inr ρ' Δ' e he
  induction hreach with
  | refl => exact Or.inr ⟨ρ, Δ, d, reachable_refl d, rfl⟩
  | tail _ hch ih =>
    obtain ⟨dir, hc⟩ := hch
    rcases ih with ⟨opt, e, he, rfl⟩ | ⟨ρ', Δ', e, he, rfl⟩
    · cases opt with
      | none =>
        obtain ⟨e', hce', rfl⟩ := child_substNode_inv Q hc
        exact Or.inl ⟨none, e', reachable_trans he (reachable_child hce'), rfl⟩
      | some Δ' =>
        obtain ⟨_, rfl⟩ := child_substNode_inv Q hc
        exact Or.inl ⟨none, e, he, rfl⟩
    · rcases child_substNode_inv Q hc with
        ⟨ρ'', Δ'', e', hce', rfl, _⟩ | (rfl | rfl)
      · exact Or.inr ⟨ρ'', Δ'', e', reachable_trans he (reachable_child hce'), rfl⟩
      · exact Or.inl ⟨none, Q.tree, reachable_refl Q.tree, rfl⟩
      · exact Or.inl ⟨some Δ', Q.tree, reachable_refl Q.tree, rfl⟩

private lemma gtc_substNode_inl_none (Q : Proof) {e : PreDeriv} (he : e.SatisfiesGTC) :
    (substNode Q (.inl (none, e))).SatisfiesGTC := by
  classical
  intro π
  let ST (k : ℕ) := { x : PreDeriv // π.node k = substNode Q (.inl (none, x)) }
  have hnext : ∀ k (prev : ST k), ∃ x' : PreDeriv,
      prev.1.Child (π.dir k) x' ∧ π.node (k + 1) = substNode Q (.inl (none, x')) := by
    intro k ⟨x, hx⟩
    exact child_substNode_inv Q (hx ▸ π.step k)
  let xOf : ∀ k : ℕ, ST k :=
    Nat.rec ⟨e, π.root⟩ (fun k prev =>
      ⟨Classical.choose (hnext k prev), (Classical.choose_spec (hnext k prev)).2⟩)
  let π₀ : InfBranch e :=
    { node := fun k => (xOf k).1
      dir := π.dir
      root := rfl
      step := fun k => (Classical.choose_spec (hnext k (xOf k))).1 }
  obtain ⟨k₀, pos, col, htr⟩ := he π₀
  refine ⟨k₀, pos, col, ?_, htr.2⟩
  intro j
  have h1 := htr.1 j
  rw [(xOf (k₀ + j)).2, traceStep_iff, destView_substNode_inl_none]
  rw [traceStep_iff] at h1
  cases hd : (xOf (k₀ + j)).1.destView with
  | wk _ _ _ _ =>
    rw [hd] at h1; dsimp only at h1 ⊢
    rcases h1 with ⟨hdir, hcol, ⟨v, hp, hq, hvdom⟩ | ⟨i, hi, hp, hq⟩⟩
    · exact ⟨hdir, hcol, Or.inl ⟨v, hp, hq, by rw [ctx_substNode_inl_none]; exact hvdom⟩⟩
    · exact ⟨hdir, hcol, Or.inr ⟨i, hi, hp, hq⟩⟩
  | _ => rw [hd] at h1; exact h1

private lemma gtc_substNode (Q : Proof) {ρ : Var → Option Var} {Δ : Ctx} {d : PreDeriv}
    (hv : d.Valid) (hmap : SubstMap Q.ty ρ d.ctx Δ) (hgtc : d.SatisfiesGTC) :
    (substNode Q (.inr (ρ, Δ, d))).SatisfiesGTC := by
  classical
  intro π
  let Good (st : SubstState) : Prop :=
    match st with
    | .inl (_, e) => Q.tree.Reachable e
    | .inr (ρ', Δ', e) => d.Reachable e ∧ SubstMap Q.ty ρ' e.ctx Δ'
  let ST (k : ℕ) := { st : SubstState // π.node k = substNode Q st ∧ Good st }
  have hstep_good : ∀ k (prev : ST k), ∃ st' : SubstState,
      π.node (k + 1) = substNode Q st' ∧ Good st' ∧
      (∀ ρ' Δ' e ρ'' Δ'' e', prev.1 = .inr (ρ', Δ', e) → st' = .inr (ρ'', Δ'', e') →
        e.Child (π.dir k) e' ∧
        ((ρ'' = ρ' ∧ Δ'' = Δ' ∧ ∀ Γ y C D body sub, e.destView ≠ .abs Γ y C D body sub) ∨
         ∃ Γ y C D body sub, e.destView = .abs Γ y C D body sub ∧
           ρ'' = Function.update ρ' y (some (substFresh Q.term Δ' body ρ')) ∧
           Δ'' = Δ'.cons (substFresh Q.term Δ' body ρ') C
             (substFresh_not_dom Q.term Δ' body ρ'))) := by
    intro k ⟨st, hEq, hgood⟩
    have hc : (substNode Q st).Child (π.dir k) (π.node (k + 1)) := hEq ▸ π.step k
    rcases st with ⟨opt, e⟩ | ⟨ρ', Δ', e⟩
    · cases opt with
      | none =>
        obtain ⟨e', hce', hEq'⟩ := child_substNode_inv Q hc
        exact ⟨.inl (none, e'), hEq', reachable_trans hgood (reachable_child hce'),
          fun _ _ _ _ _ _ h => nomatch h⟩
      | some Δ' =>
        obtain ⟨_, hEq'⟩ := child_substNode_inv Q hc
        exact ⟨.inl (none, e), hEq', hgood, fun _ _ _ _ _ _ h => nomatch h⟩
    · rcases child_substNode_inv Q hc with
        ⟨ρ'', Δ'', e', hce', hEq', hupd⟩ | (hEq' | hEq')
      · have hmap' : SubstMap Q.ty ρ'' e'.ctx Δ'' := by
          have hvr := hv e hgood.1
          rw [validRoot_iff] at hvr
          have he_ctx := ctx_eq e
          rw [child_iff] at hce'
          rcases hupd with ⟨rfl, rfl, hnotabs⟩ | ⟨Γ, y, C, D, body, sub, he, rfl, rfl⟩
          · cases he : e.destView with
            | wk _ _ _ _ =>
              rw [he] at hvr he_ctx hce'; dsimp only at hvr he_ctx hce'
              rw [hce'.2]; exact substMap_sub_left (he_ctx ▸ hvr.1) hgood.2
            | var _ _ _ => rw [he] at hce'; exact hce'.elim
            | abs _ _ _ _ _ _ => exact (hnotabs _ _ _ _ _ _ he).elim
            | apVar _ _ _ _ _ _ =>
              rw [he] at hvr he_ctx hce'; dsimp only at hvr he_ctx hce'
              rw [hce'.2, hvr.2.1, ← he_ctx]; exact hgood.2
            | apNotVar _ _ _ _ _ _ _ =>
              rw [he] at hvr he_ctx hce'; dsimp only at hvr he_ctx hce'
              rcases hce' with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · rw [hvr.2.1, ← he_ctx]; exact hgood.2
              · rw [hvr.2.2.2.2.1, ← he_ctx]; exact hgood.2
            | zero _ => rw [he] at hce'; exact hce'.elim
            | succ _ _ _ =>
              rw [he] at hvr he_ctx hce'; dsimp only at hvr he_ctx hce'
              rw [hce'.2, hvr.1, ← he_ctx]; exact hgood.2
            | cond _ _ _ _ _ _ =>
              rw [he] at hvr he_ctx hce'; dsimp only at hvr he_ctx hce'
              rcases hce' with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · rw [hvr.1, ← he_ctx]; exact hgood.2
              · rw [hvr.2.2.2.1, ← he_ctx]; exact hgood.2
          · rw [he] at hvr he_ctx hce'; dsimp only at hvr he_ctx hce'
            rcases hvr with ⟨hy, hctx_sub, _, _⟩
            rw [hce'.2]
            intro v E hv'
            rw [hctx_sub, Ctx.bindings_cons] at hv'
            rcases List.mem_cons.1 hv' with hEqv | hv''
            · rcases Prod.mk.inj hEqv with ⟨rfl, rfl⟩
              simp only [Function.update_self, Ctx.bindings_cons]
              exact List.mem_cons_self
            · have hvy : v ≠ y := fun h => hy (Ctx.mem_dom_iff.2 ⟨E, h ▸ hv''⟩)
              simp only [Function.update_of_ne hvy]
              have hm := hgood.2 v E (he_ctx ▸ hv'')
              cases hρv : ρ' v <;> rw [hρv] at hm
              · exact hm
              · exact Ctx.subset_cons _ C Δ' _ _ hm
        refine ⟨.inr (ρ'', Δ'', e'), hEq',
          ⟨reachable_trans hgood.1 (reachable_child hce'), hmap'⟩, ?_⟩
        intro a b c d1 e1 f1 h1 h2
        rcases Sum.inr.inj h1 with h1'
        rcases Sum.inr.inj h2 with h2'
        rcases Prod.mk.inj h1' with ⟨rfl, h1''⟩; rcases Prod.mk.inj h1'' with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2' with ⟨rfl, h2''⟩; rcases Prod.mk.inj h2'' with ⟨rfl, rfl⟩
        exact ⟨hce', hupd⟩
      · exact ⟨.inl (none, Q.tree), hEq', reachable_refl Q.tree, fun _ _ _ _ _ _ _ h => nomatch h⟩
      · exact ⟨.inl (some Δ', Q.tree), hEq', reachable_refl Q.tree,
          fun _ _ _ _ _ _ _ h => nomatch h⟩
  let stateOf : ∀ k : ℕ, ST k :=
    Nat.rec ⟨.inr (ρ, Δ, d), π.root, ⟨reachable_refl d, hmap⟩⟩
      (fun k prev =>
        let hex := hstep_good k prev
        ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩)
  by_cases hhit : ∃ k : ℕ, (stateOf k).1.isLeft = true
  · obtain ⟨k, hk⟩ := hhit
    have hshift : ∃ m e, Q.tree.Reachable e ∧ π.node m = substNode Q (.inl (none, e)) := by
      have hEq := (stateOf k).2.1
      have hgd := (stateOf k).2.2
      cases hs : (stateOf k).1 with
      | inr _ => simp [hs] at hk
      | inl p =>
        rw [hs] at hEq hgd
        rcases p with ⟨opt, e⟩
        cases opt with
        | none => exact ⟨k, e, hgd, hEq⟩
        | some Δ' =>
          have hch : (substNode Q (.inl (some Δ', e))).Child (π.dir k) (π.node (k + 1)) :=
            hEq ▸ π.step k
          obtain ⟨_, hEq1⟩ := child_substNode_inv Q hch
          exact ⟨k + 1, e, hgd, hEq1⟩
    obtain ⟨m, e, hre, hnm⟩ := hshift
    let π' : InfBranch (substNode Q (.inl (none, e))) :=
      { node := fun j => π.node (m + j)
        dir := fun j => π.dir (m + j)
        root := by simpa using hnm
        step := fun j => π.step (m + j) }
    obtain ⟨k₀, pos, col, htr⟩ := gtc_substNode_inl_none Q (Q.gtc.reachable hre) π'
    refine ⟨m + k₀, pos, col, ?_, htr.2⟩
    intro j
    have h1 := htr.1 j
    have hadd : m + (k₀ + j) = m + k₀ + j := by omega
    simpa [π', hadd] using h1
  · have hinr : ∀ k : ℕ, ∃ ρk Δk ek, (stateOf k).1 = .inr (ρk, Δk, ek) := by
      intro k
      cases hs : (stateOf k).1 with
      | inl _ => exact absurd (by simp [hs]) (not_exists.1 hhit k)
      | inr p => exact ⟨p.1, p.2.1, p.2.2, rfl⟩
    let ρOf : ℕ → Var → Option Var := fun k => Classical.choose (hinr k)
    let ΔOf : ℕ → Ctx := fun k => Classical.choose (Classical.choose_spec (hinr k))
    let eOf : ℕ → PreDeriv := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hinr k)))
    have hst_eq : ∀ k, (stateOf k).1 = .inr (ρOf k, ΔOf k, eOf k) :=
      fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hinr k)))
    have he0 : eOf 0 = d := by
      have h0 := hst_eq 0
      change (Sum.inr (ρ, Δ, d) : SubstState) = Sum.inr (ρOf 0, ΔOf 0, eOf 0) at h0
      exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h0)).2).2.symm
    have hstep_inr : ∀ k, (eOf k).Child (π.dir k) (eOf (k + 1)) ∧
        ((ρOf (k + 1) = ρOf k ∧ ΔOf (k + 1) = ΔOf k ∧
          ∀ Γ y C D body sub, (eOf k).destView ≠ .abs Γ y C D body sub) ∨
         ∃ Γ y C D body sub, (eOf k).destView = .abs Γ y C D body sub ∧
           ρOf (k + 1) = Function.update (ρOf k) y (some (substFresh Q.term (ΔOf k) body (ρOf k))) ∧
           ΔOf (k + 1) = (ΔOf k).cons (substFresh Q.term (ΔOf k) body (ρOf k)) C
             (substFresh_not_dom Q.term (ΔOf k) body (ρOf k))) := by
      intro k
      have hspec := Classical.choose_spec (hstep_good k (stateOf k))
      exact hspec.2.2 (ρOf k) (ΔOf k) (eOf k) (ρOf (k + 1)) (ΔOf (k + 1)) (eOf (k + 1))
        (hst_eq k) (hst_eq (k + 1))
    let π₀ : InfBranch d :=
      { node := eOf
        dir := π.dir
        root := he0
        step := fun k => (hstep_inr k).1 }
    obtain ⟨k₀, pos, col, htr⟩ := hgtc π₀
    obtain ⟨m₁, _, hred₁⟩ := htr.2 0
    have hpos_m1 : pos m₁ = .arg 0 := by
      have hs := htr.1 m₁
      rw [hred₁, traceStep_red_iff] at hs
      exact hs.2.2.1
    have hsome_var : ∀ j v, pos (m₁ + j) = .var v →
        ∃ w, ρOf (k₀ + m₁ + j) v = some w := by
      intro j
      induction j with
      | zero =>
        intro v hv_eq
        rw [Nat.add_zero, hpos_m1] at hv_eq
        exact nomatch hv_eq
      | succ j ih =>
        intro v hv_eq
        have hstep := htr.1 (m₁ + j)
        have hadd1 : m₁ + (j + 1) = (m₁ + j) + 1 := by omega
        have hadd2 : k₀ + (m₁ + j) = k₀ + m₁ + j := by omega
        have hadd3 : k₀ + m₁ + (j + 1) = (k₀ + m₁ + j) + 1 := by omega
        rw [hadd1] at hv_eq
        rw [hv_eq, hadd2] at hstep
        rw [hadd3]
        have hupd := (hstep_inr (k₀ + m₁ + j)).2
        rw [traceStep_iff] at hstep
        rcases hupd with ⟨hρeq, _, hnotabs⟩ | ⟨Γ, y, C, D, body, sub, he, hρeq, _⟩
        · rw [hρeq]
          cases hd : (eOf (k₀ + m₁ + j)).destView with
          | wk _ _ _ _ =>
            rw [hd] at hstep; dsimp only at hstep
            rcases hstep with ⟨_, _, ⟨x, hpx, hqx, _⟩ | ⟨_, _, _, hqx⟩⟩
            · cases hqx; exact ih v hpx
            · exact nomatch hqx
          | var _ _ _ => rw [hd] at hstep; exact hstep.elim
          | abs _ _ _ _ _ _ => exact (hnotabs _ _ _ _ _ _ hd).elim
          | apVar _ _ _ _ _ _ =>
            rw [hd] at hstep; dsimp only at hstep
            rcases hstep with ⟨_, _, ⟨x, hpx, hqx, _⟩ | ⟨_, hqx⟩ | ⟨_, _, _, hqx⟩⟩
            · cases hqx; exact ih v hpx
            · exact nomatch hqx
            · exact nomatch hqx
          | apNotVar _ _ _ _ _ _ _ =>
            rw [hd] at hstep; dsimp only at hstep
            cases hdir : π.dir (k₀ + m₁ + j) <;> rw [hdir] at hstep
            · rcases hstep with ⟨_, ⟨x, hpx, hqx, _⟩ | ⟨_, _, _, hqx⟩⟩
              · cases hqx; exact ih v hpx
              · exact nomatch hqx
            · rcases hstep with ⟨_, x, hpx, hqx, _⟩; cases hqx; exact ih v hpx
          | zero _ => rw [hd] at hstep; exact hstep.elim
          | succ _ _ _ =>
            rw [hd] at hstep; dsimp only at hstep
            rcases hstep with ⟨_, _, x, hpx, hqx, _⟩; cases hqx; exact ih v hpx
          | cond _ _ _ _ _ _ =>
            rw [hd] at hstep; dsimp only at hstep
            cases hdir : π.dir (k₀ + m₁ + j) <;> rw [hdir] at hstep
            · rcases hstep with ⟨_, ⟨x, hpx, hqx, _⟩ | ⟨_, _, _, hqx⟩⟩
              · cases hqx; exact ih v hpx
              · exact nomatch hqx
            · rcases hstep with ⟨_, x, hpx, hqx, _⟩ | ⟨_, _, hqx⟩ | ⟨_, _, _, _, hqx⟩
              · cases hqx; exact ih v hpx
              · exact nomatch hqx
              · exact nomatch hqx
        · rw [he] at hstep; dsimp only at hstep
          rw [hρeq]
          rcases hstep with ⟨_, _, ⟨x, hpx, hqx, hxdom⟩ | ⟨_, hqx⟩ | ⟨_, _, _, hqx⟩⟩
          · cases hqx
            have hvr := hv (eOf (k₀ + m₁ + j)) (π₀.reachable (k₀ + m₁ + j))
            rw [validRoot_iff, he] at hvr; dsimp only at hvr
            have hvy : v ≠ y := fun h => hvr.1 (h ▸ hxdom)
            rw [Function.update_of_ne hvy]
            exact ih v hpx
          · cases hqx
            exact ⟨_, Function.update_self v _ _⟩
          · exact nomatch hqx
    let pos' : ℕ → TracePos := fun j =>
      match pos (m₁ + j) with
      | .var v => .var ((ρOf (k₀ + m₁ + j) v).getD 0)
      | .arg i => .arg i
    let col' : ℕ → TraceColor := fun j => col (m₁ + j)
    refine ⟨k₀ + m₁, pos', col', ?_, ?_⟩
    · intro j
      have htrj := htr.1 (m₁ + j)
      have hadd1 : m₁ + (j + 1) = (m₁ + j) + 1 := by omega
      have hadd2 : k₀ + (m₁ + j) = k₀ + m₁ + j := by omega
      have hadd3 : k₀ + m₁ + (j + 1) = (k₀ + m₁ + j) + 1 := by omega
      have hnode := (stateOf (k₀ + m₁ + j)).2.1
      rw [hst_eq] at hnode
      rw [hnode, traceStep_iff, destView_substNode_inr]
      rw [hadd2] at htrj
      rw [traceStep_iff] at htrj
      have hgood_j := (stateOf (k₀ + m₁ + j)).2.2
      rw [hst_eq] at hgood_j
      have hmap_j : SubstMap Q.ty (ρOf (k₀ + m₁ + j)) (eOf (k₀ + m₁ + j)).ctx (ΔOf (k₀ + m₁ + j)) :=
        hgood_j.2
      have hupd := (hstep_inr (k₀ + m₁ + j)).2
      have hpos'_var : ∀ v w, pos (m₁ + j) = .var v → ρOf (k₀ + m₁ + j) v = some w →
          pos' j = .var w := fun v w hp hρ => by simp [pos', hp, hρ]
      have hpos'_arg : ∀ i, pos (m₁ + j) = .arg i → pos' j = .arg i :=
        fun i hp => by simp [pos', hp]
      have hpos'1_var : ∀ v w, pos (m₁ + j + 1) = .var v → ρOf (k₀ + m₁ + j + 1) v = some w →
          pos' (j + 1) = .var w := fun v w hp hρ => by
        simp only [pos', hadd1, hp, hadd3, hρ, Option.getD_some]
      have hpos'1_arg : ∀ i, pos (m₁ + j + 1) = .arg i → pos' (j + 1) = .arg i :=
        fun i hp => by simp only [pos', hadd1, hp]
      have hcol' : col' j = col (m₁ + j) := rfl
      rw [hcol']
      have hvr := hv (eOf (k₀ + m₁ + j)) (π₀.reachable (k₀ + m₁ + j))
      rw [validRoot_iff] at hvr
      have hρ_nonabs : (∀ Γ y C D body sub, (eOf (k₀ + m₁ + j)).destView ≠
          .abs Γ y C D body sub) → ρOf (k₀ + m₁ + j + 1) = ρOf (k₀ + m₁ + j) := by
        intro hna
        rcases hupd with ⟨h1, _, _⟩ | ⟨_, _, _, _, _, _, he, _, _⟩
        · exact h1
        · exact (hna _ _ _ _ _ _ he).elim
      have hdom_map : ∀ u w, u ∈ (eOf (k₀ + m₁ + j)).ctx.dom →
          ρOf (k₀ + m₁ + j) u = some w → w ∈ (ΔOf (k₀ + m₁ + j)).dom := by
        intro u w hudom hw
        obtain ⟨E, hE⟩ := Ctx.mem_dom_iff.1 hudom
        have hm := hmap_j u E hE
        rw [hw] at hm
        exact Ctx.mem_dom_iff.2 ⟨E, hm⟩
      cases hd : (eOf (k₀ + m₁ + j)).destView with
      | wk Γ t A sub =>
        rw [hd] at htrj hvr; dsimp only at htrj hvr ⊢
        have hρeq := hρ_nonabs (by rw [hd]; intro _ _ _ _ _ _ h; exact nomatch h)
        rcases htrj with ⟨hdir, hcol, ⟨v, hp, hq, hvdom⟩ | ⟨i, hi, hp, hq⟩⟩
        · obtain ⟨w, hw⟩ := hsome_var j v hp
          refine ⟨hdir, hcol,
            Or.inl ⟨w, hpos'_var v w hp hw, hpos'1_var v w hq (hρeq.symm ▸ hw), ?_⟩⟩
          rw [ctx_substNode_inr]
          exact hdom_map v w (by rw [ctx_eq, hd]; exact Ctx.dom_subset_of_subset hvr.1 hvdom) hw
        · exact ⟨hdir, hcol, Or.inr ⟨i, hi, hpos'_arg i hp, hpos'1_arg i hq⟩⟩
      | var _ _ _ => rw [hd] at htrj; exact htrj.elim
      | abs Γ y C D body sub =>
        rw [hd] at htrj hvr; dsimp only at htrj hvr ⊢
        have hρeq : ρOf (k₀ + m₁ + j + 1) =
            Function.update (ρOf (k₀ + m₁ + j)) y
              (some (substFresh Q.term (ΔOf (k₀ + m₁ + j)) body (ρOf (k₀ + m₁ + j)))) := by
          rcases hupd with ⟨_, _, hnotabs⟩ | ⟨Γ', y', C', D', body', sub', he, h1, _⟩
          · exact (hnotabs _ _ _ _ _ _ hd).elim
          · rw [hd] at he; rcases DerivView.abs.inj he with ⟨_, rfl, _, _, rfl, _⟩; exact h1
        rcases htrj with ⟨hdir, hcol, ⟨u, hp, hq, hudom⟩ | ⟨hp, hq⟩ | ⟨i, hi, hp, hq⟩⟩
        · obtain ⟨w, hw⟩ := hsome_var j u hp
          have huy : u ≠ y := fun h => hvr.1 (h ▸ hudom)
          have hw1 : ρOf (k₀ + m₁ + j + 1) u = some w := by
            rw [hρeq, Function.update_of_ne huy]; exact hw
          exact ⟨hdir, hcol, Or.inl ⟨w, hpos'_var u w hp hw, hpos'1_var u w hq hw1,
            hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩⟩
        · have hzy : ρOf (k₀ + m₁ + j + 1) y =
              some (substFresh Q.term (ΔOf (k₀ + m₁ + j)) body (ρOf (k₀ + m₁ + j))) := by
            rw [hρeq, Function.update_self]
          exact ⟨hdir, hcol, Or.inr (Or.inl ⟨hpos'_arg 0 hp, hpos'1_var y _ hq hzy⟩)⟩
        · exact ⟨hdir, hcol, Or.inr (Or.inr ⟨i, hi, hpos'_arg (i + 1) hp, hpos'1_arg i hq⟩)⟩
      | apVar Γ t v C D sub =>
        rw [hd] at htrj hvr; dsimp only at htrj hvr ⊢
        have hρeq := hρ_nonabs (by rw [hd]; intro _ _ _ _ _ _ h; exact nomatch h)
        cases hρv : ρOf (k₀ + m₁ + j) v with
        | none =>
          rcases htrj with ⟨hdir, hcol, ⟨u, hp, hq, hudom⟩ | ⟨hp, hq⟩ | ⟨i, hi, hp, hq⟩⟩
          · rw [hdir]
            obtain ⟨w, hw⟩ := hsome_var j u hp
            exact ⟨hcol, Or.inl ⟨w, hpos'_var u w hp hw, hpos'1_var u w hq (hρeq.symm ▸ hw),
              hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩⟩
          · exfalso; obtain ⟨w, hw⟩ := hsome_var j v hp; rw [hρv] at hw; exact nomatch hw
          · rw [hdir]; exact ⟨hcol, Or.inr ⟨i, hi, hpos'_arg i hp, hpos'1_arg (i + 1) hq⟩⟩
        | some wv =>
          rcases htrj with ⟨hdir, hcol, ⟨u, hp, hq, hudom⟩ | ⟨hp, hq⟩ | ⟨i, hi, hp, hq⟩⟩
          · obtain ⟨w, hw⟩ := hsome_var j u hp
            exact ⟨hdir, hcol, Or.inl ⟨w, hpos'_var u w hp hw,
              hpos'1_var u w hq (hρeq.symm ▸ hw),
              hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩⟩
          · exact ⟨hdir, hcol, Or.inr (Or.inl ⟨hpos'_var v wv hp hρv, hpos'1_arg 0 hq⟩)⟩
          · exact ⟨hdir, hcol, Or.inr (Or.inr ⟨i, hi, hpos'_arg i hp, hpos'1_arg (i + 1) hq⟩)⟩
      | apNotVar Γ t s C D subL subR =>
        rw [hd] at htrj hvr; dsimp only at htrj hvr ⊢
        have hρeq := hρ_nonabs (by rw [hd]; intro _ _ _ _ _ _ h; exact nomatch h)
        cases hdir : π.dir (k₀ + m₁ + j) <;> rw [hdir] at htrj
        · rcases htrj with ⟨hcol, ⟨u, hp, hq, hudom⟩ | ⟨i, hi, hp, hq⟩⟩
          · obtain ⟨w, hw⟩ := hsome_var j u hp
            exact ⟨hcol, Or.inl ⟨w, hpos'_var u w hp hw, hpos'1_var u w hq (hρeq.symm ▸ hw),
              hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩⟩
          · exact ⟨hcol, Or.inr ⟨i, hi, hpos'_arg i hp, hpos'1_arg (i + 1) hq⟩⟩
        · rcases htrj with ⟨hcol, u, hp, hq, hudom⟩
          obtain ⟨w, hw⟩ := hsome_var j u hp
          exact ⟨hcol, w, hpos'_var u w hp hw, hpos'1_var u w hq (hρeq.symm ▸ hw),
            hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩
      | zero _ => rw [hd] at htrj; exact htrj.elim
      | succ Γ t sub =>
        rw [hd] at htrj hvr; dsimp only at htrj hvr ⊢
        have hρeq := hρ_nonabs (by rw [hd]; intro _ _ _ _ _ _ h; exact nomatch h)
        rcases htrj with ⟨hdir, hcol, u, hp, hq, hudom⟩
        obtain ⟨w, hw⟩ := hsome_var j u hp
        exact ⟨hdir, hcol, w, hpos'_var u w hp hw, hpos'1_var u w hq (hρeq.symm ▸ hw),
          hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩
      | cond Γ t s C subL subR =>
        rw [hd] at htrj hvr; dsimp only at htrj hvr ⊢
        have hρeq := hρ_nonabs (by rw [hd]; intro _ _ _ _ _ _ h; exact nomatch h)
        cases hdir : π.dir (k₀ + m₁ + j) <;> rw [hdir] at htrj
        · rcases htrj with ⟨hcol, ⟨u, hp, hq, hudom⟩ | ⟨i, hi, hp, hq⟩⟩
          · obtain ⟨w, hw⟩ := hsome_var j u hp
            exact ⟨hcol, Or.inl ⟨w, hpos'_var u w hp hw, hpos'1_var u w hq (hρeq.symm ▸ hw),
              hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩⟩
          · exact ⟨hcol, Or.inr ⟨i, hi, hpos'_arg (i + 1) hp, hpos'1_arg i hq⟩⟩
        · rcases htrj with ⟨hcol, u, hp, hq, hudom⟩ | ⟨hcol, hp, hq⟩ | ⟨hcol, i, hi, hp, hq⟩
          · obtain ⟨w, hw⟩ := hsome_var j u hp
            exact Or.inl ⟨hcol, w, hpos'_var u w hp hw, hpos'1_var u w hq (hρeq.symm ▸ hw),
              hdom_map u w (by rw [ctx_eq, hd]; exact hudom) hw⟩
          · exact Or.inr (Or.inl ⟨hcol, hpos'_arg 0 hp, hpos'1_arg 0 hq⟩)
          · exact Or.inr (Or.inr ⟨hcol, i, hi, hpos'_arg (i + 1) hp, hpos'1_arg (i + 1) hq⟩)
    · intro N
      obtain ⟨m, hm, hred⟩ := htr.2 (m₁ + N)
      refine ⟨m - m₁, by omega, ?_⟩
      simpa [col', show m₁ + (m - m₁) = m by omega] using hred

end PreDeriv

/-- Simultaneous cut / non-variable substitution on a `Proof`, preserving GTC. -/
noncomputable def Proof.substNonVar (Q : Proof) (hns : ¬ Q.term.isVar)
    (ρ : Var → Option Var) (Δ : Ctx) (P : Proof)
    (hQsub : Q.ctx.Subset Δ) (hmap : PreDeriv.SubstMap Q.ty ρ P.ctx Δ) : Proof where
  tree := PreDeriv.substNode Q (.inr (ρ, Δ, P.tree))
  valid := PreDeriv.valid_substNode Q hns P.valid hQsub hmap
  noInfWk := PreDeriv.noInfWk_substNode Q P.noInfWk
  gtc := PreDeriv.gtc_substNode Q P.valid hmap P.gtc

@[simp]
theorem Proof.ctx_substNonVar (Q : Proof) (hns : ¬ Q.term.isVar)
    (ρ : Var → Option Var) (Δ : Ctx) (P : Proof) (hQsub hmap) :
    (Proof.substNonVar Q hns ρ Δ P hQsub hmap).ctx = Δ :=
  PreDeriv.ctx_substNode_inr Q ρ Δ P.tree

@[simp]
theorem Proof.term_substNonVar (Q : Proof) (hns : ¬ Q.term.isVar)
    (ρ : Var → Option Var) (Δ : Ctx) (P : Proof) (hQsub hmap) :
    (Proof.substNonVar Q hns ρ Δ P hQsub hmap).term =
      P.term.simulSubst (PreDeriv.substEnvOf Q.term ρ) :=
  PreDeriv.term_substNode_inr Q ρ Δ P.tree

@[simp]
theorem Proof.ty_substNonVar (Q : Proof) (hns : ¬ Q.term.isVar)
    (ρ : Var → Option Var) (Δ : Ctx) (P : Proof) (hQsub hmap) :
    (Proof.substNonVar Q hns ρ Δ P hQsub hmap).ty = P.ty :=
  PreDeriv.ty_substNode_inr Q ρ Δ P.tree

/-! ### Theorem 1.2: Subject Reduction (`thr:Uniqueness-SR` part 2 / `thr:SR`) -/

private lemma abs_subst_eq_of_abs_eq {x₁ x₂ : Var} {A : SimpleType} {b₁ b₂ u : Term}
    (h : Term.abs x₁ A b₁ = Term.abs x₂ A b₂) :
    b₁.subst x₁ u = b₂.subst x₂ u := by
  let z := firstFresh ({x₁, x₂} ∪ b₁.fvFinset ∪ b₂.fvFinset ∪ u.fvFinset)
  have hz : z ∉ ({x₁, x₂} ∪ b₁.fvFinset ∪ b₂.fvFinset ∪ u.fvFinset : Finset Var) :=
    firstFresh_not_mem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Term.mem_fvFinset,
    not_or] at hz
  have hz1 : z ∉ b₁.fv \ {x₁} := fun hm => hz.1.1.2 hm.1
  have hz2 : z ∉ b₂.fv \ {x₂} := fun hm => hz.1.2 hm.1
  have habs_z : Term.abs z A (b₁.subst x₁ (Term.var z)) =
      Term.abs z A (b₂.subst x₂ (Term.var z)) := by
    rw [← Term.abs_alpha_rename hz1, ← Term.abs_alpha_rename hz2, h]
  have hbody_z : b₁.subst x₁ (Term.var z) = b₂.subst x₂ (Term.var z) :=
    ((Term.abs_eq_abs_same_iff z A A _ _).1 habs_z).2
  have hsub1 : (b₁.subst x₁ (Term.var z)).subst z u = b₁.subst x₁ u := by
    conv_lhs => arg 1; rw [Term.subst_eq_simulSubst]
    conv_rhs => rw [Term.subst_eq_simulSubst]
    exact Term.simulSubst_update_subst Term.var x₁ z b₁ u hz1 (fun w hw _ => by
      rw [Term.fv_var, Set.mem_singleton_iff]
      intro heq; exact hz.1.1.2 (heq ▸ hw))
  have hsub2 : (b₂.subst x₂ (Term.var z)).subst z u = b₂.subst x₂ u := by
    conv_lhs => arg 1; rw [Term.subst_eq_simulSubst]
    conv_rhs => rw [Term.subst_eq_simulSubst]
    exact Term.simulSubst_update_subst Term.var x₂ z b₂ u hz2 (fun w hw _ => by
      rw [Term.fv_var, Set.mem_singleton_iff]
      intro heq; exact hz.1.2 (heq ▸ hw))
  rw [← hsub1, ← hsub2, hbody_z]

private lemma provable_stripWk_nonWk {Γ : Ctx} {t : Term} {A : SimpleType}
    (hp : Provable Γ t A) :
    ∃ P' : Proof, P'.ctx.Subset Γ ∧ P'.tree.ValidRoot ∧ P'.tree.term = t ∧ P'.tree.ty = A ∧
      ∀ Γ' t' A' sub, P'.tree.destView ≠ .wk Γ' t' A' sub := by
  obtain ⟨P, hctx, hterm, hty⟩ := hp
  obtain ⟨P', hsub, hterm', hty', hnonwk⟩ := P.stripWk
  exact ⟨P', hctx ▸ hsub, P'.valid.root, hterm'.trans hterm, hty'.trans hty, hnonwk⟩

private lemma inv_var_mem {Γ : Ctx} {y : Var} {A : SimpleType}
    (hp : Provable Γ (Term.var y) A) : (y, A) ∈ Γ.bindings := by
  obtain ⟨P', hsub, hvr, ht, hA, hnonwk⟩ := provable_stripWk_nonWk hp
  rw [PreDeriv.validRoot_iff] at hvr; rw [PreDeriv.term_eq] at ht; rw [PreDeriv.ty_eq] at hA
  cases hd : P'.tree.destView <;> rw [hd] at hvr ht hA <;> dsimp only at hvr ht hA
  · exact (hnonwk _ _ _ _ hd).elim
  · rename_i Γ' x' A'
    have hxy := Term.var_injective ht
    subst hxy; subst hA
    have hctx' : P'.ctx = Γ' := by change P'.tree.ctx = Γ'; rw [PreDeriv.ctx_eq, hd]
    exact hsub (x', A') (by rw [hctx']; exact hvr)
  · exact (Term.var_ne_abs ht.symm).elim
  · exact (Term.var_ne_app ht.symm).elim
  · exact (Term.var_ne_app ht.symm).elim
  · exact (Term.var_ne_zero ht.symm).elim
  · exact (Term.var_ne_succ ht.symm).elim
  · exact (Term.var_ne_cond ht.symm).elim

private lemma inv_abs {Γ : Ctx} {x : Var} {A B : SimpleType} {body : Term}
    (hp : Provable Γ (Term.abs x A body) B) :
    ∃ (Γ₁ : Ctx) (x₁ : Var) (C : SimpleType) (body₁ : Term) (hx₁ : x₁ ∉ Γ₁.dom),
      Γ₁.Subset Γ ∧ B = .arrow A C ∧ Term.abs x₁ A body₁ = Term.abs x A body ∧
      Provable (Γ₁.cons x₁ A hx₁) body₁ C := by
  obtain ⟨P', hsub, hvr, ht, hB, hnonwk⟩ := provable_stripWk_nonWk hp
  rw [PreDeriv.validRoot_iff] at hvr; rw [PreDeriv.term_eq] at ht; rw [PreDeriv.ty_eq] at hB
  cases hd : P'.tree.destView <;> rw [hd] at hvr ht hB <;> dsimp only at hvr ht hB
  · exact (hnonwk _ _ _ _ hd).elim
  · exact (Term.var_ne_abs ht).elim
  · rename_i Γ₁ x₁ A₁ C body₁ sub
    have hA : A₁ = A := by
      have h1 := congrArg (Term.trunc 1) ht
      simp only [Term.trunc_succ_abs] at h1
      exact (LNBotTerm.abs.inj h1).1
    subst hA
    rcases hvr with ⟨hx₁, hctx_s, hbody_s, hty_s⟩
    have hch : P'.tree.Child false sub := by rw [PreDeriv.child_iff, hd]; exact ⟨rfl, rfl⟩
    have hΓ₁_sub : Γ₁.Subset Γ := by
      have hctx' : P'.ctx = Γ₁ := by change P'.tree.ctx = Γ₁; rw [PreDeriv.ctx_eq, hd]
      rwa [hctx'] at hsub
    exact ⟨Γ₁, x₁, C, body₁, hx₁, hΓ₁_sub, hB.symm, ht,
      ⟨P'.child hch, hctx_s, hbody_s, hty_s⟩⟩
  · exact (Term.abs_ne_app ht.symm).elim
  · exact (Term.abs_ne_app ht.symm).elim
  · exact (Term.abs_ne_zero ht.symm).elim
  · exact (Term.abs_ne_succ ht.symm).elim
  · exact (Term.abs_ne_cond ht.symm).elim

private lemma inv_cond {Γ : Ctx} {u f : Term} {A : SimpleType}
    (hp : Provable Γ (Term.cond u f) A) :
    ∃ (B : SimpleType), A = .arrow .nat B ∧ Provable Γ u B ∧ Provable Γ f (.arrow .nat B) := by
  obtain ⟨P', hsub, hvr, ht, hA, hnonwk⟩ := provable_stripWk_nonWk hp
  rw [PreDeriv.validRoot_iff] at hvr; rw [PreDeriv.term_eq] at ht; rw [PreDeriv.ty_eq] at hA
  cases hd : P'.tree.destView <;> rw [hd] at hvr ht hA <;> dsimp only at hvr ht hA
  · exact (hnonwk _ _ _ _ hd).elim
  · exact (Term.var_ne_cond ht).elim
  · exact (Term.abs_ne_cond ht).elim
  · exact (Term.app_ne_cond ht).elim
  · exact (Term.app_ne_cond ht).elim
  · exact (Term.zero_ne_cond ht).elim
  · exact (Term.succ_ne_cond ht).elim
  · rename_i Γ₁ t₁ s₁ B subL subR
    rcases Term.cond_injective ht with ⟨rfl, rfl⟩
    rcases hvr with ⟨hctxL, htL, htyL, hctxR, hsR, htyR⟩
    have hchL : P'.tree.Child false subL := by rw [PreDeriv.child_iff, hd]; exact Or.inl ⟨rfl, rfl⟩
    have hchR : P'.tree.Child true subR := by rw [PreDeriv.child_iff, hd]; exact Or.inr ⟨rfl, rfl⟩
    have hΓ₁_sub : Γ₁.Subset Γ := by
      have hctx' : P'.ctx = Γ₁ := by change P'.tree.ctx = Γ₁; rw [PreDeriv.ctx_eq, hd]
      rwa [hctx'] at hsub
    exact ⟨B, hA.symm,
      Provable.weaken ⟨P'.child hchL, hctxL, htL, htyL⟩ hΓ₁_sub,
      Provable.weaken ⟨P'.child hchR, hctxR, hsR, htyR⟩ hΓ₁_sub⟩

private lemma inv_succ {Γ : Ctx} {t : Term} {A : SimpleType}
    (hp : Provable Γ (Term.succ t) A) : A = .nat ∧ Provable Γ t .nat := by
  obtain ⟨P', hsub, hvr, ht, hA, hnonwk⟩ := provable_stripWk_nonWk hp
  rw [PreDeriv.validRoot_iff] at hvr; rw [PreDeriv.term_eq] at ht; rw [PreDeriv.ty_eq] at hA
  cases hd : P'.tree.destView <;> rw [hd] at hvr ht hA <;> dsimp only at hvr ht hA
  · exact (hnonwk _ _ _ _ hd).elim
  · exact (Term.var_ne_succ ht).elim
  · exact (Term.abs_ne_succ ht).elim
  · exact (Term.app_ne_succ ht).elim
  · exact (Term.app_ne_succ ht).elim
  · exact (Term.zero_ne_succ ht).elim
  · rename_i Γ₁ t₁ sub
    have ht1 := Term.succ_injective ht
    subst ht1
    rcases hvr with ⟨hctx_s, ht_s, hty_s⟩
    have hch : P'.tree.Child false sub := by rw [PreDeriv.child_iff, hd]; exact ⟨rfl, rfl⟩
    have hΓ₁_sub : Γ₁.Subset Γ := by
      have hctx' : P'.ctx = Γ₁ := by change P'.tree.ctx = Γ₁; rw [PreDeriv.ctx_eq, hd]
      rwa [hctx'] at hsub
    exact ⟨hA.symm, Provable.weaken ⟨P'.child hch, hctx_s, ht_s, hty_s⟩ hΓ₁_sub⟩
  · exact (Term.succ_ne_cond ht.symm).elim

private lemma inv_app {Γ : Ctx} {t u : Term} {C : SimpleType}
    (hp : Provable Γ (Term.app t u) C) :
    ∃ B : SimpleType, Provable Γ t (.arrow B C) ∧ Provable Γ u B := by
  obtain ⟨P, hctx, hterm, hty⟩ := hp
  obtain ⟨P', hsub, hterm', hty', hnonwk⟩ := P.stripWk
  have hvr := P'.valid.root
  have ht : P'.tree.term = Term.app t u := hterm'.trans hterm
  have hC : P'.tree.ty = C := hty'.trans hty
  rw [PreDeriv.validRoot_iff] at hvr
  rw [PreDeriv.term_eq] at ht
  rw [PreDeriv.ty_eq] at hC
  cases hd : P'.tree.destView <;> rw [hd] at hvr ht hC <;> dsimp only at hvr ht hC
  · exact (hnonwk _ _ _ _ hd).elim
  · exact (Term.var_ne_app ht).elim
  · exact (Term.abs_ne_app ht).elim
  · rename_i Γ₁ t₁ x₁ B C₁ sub
    rcases Term.app_injective ht with ⟨rfl, rfl⟩
    subst hC
    rcases hvr with ⟨hx₁, hctx_s, ht_s, hty_s⟩
    have hch : P'.tree.Child false sub := by rw [PreDeriv.child_iff, hd]; exact ⟨rfl, rfl⟩
    have hΓ₁_sub : Γ₁.Subset Γ := by
      have hctx' : P'.ctx = Γ₁ := by change P'.tree.ctx = Γ₁; rw [PreDeriv.ctx_eq, hd]
      rw [← hctx', ← hctx]; exact hsub
    refine ⟨B,
      Provable.weaken ⟨P'.child hch, hctx_s, ht_s, hty_s⟩ hΓ₁_sub,
      ⟨Proof.mkVar Γ x₁ B (hΓ₁_sub (x₁, B) hx₁),
        Proof.ctx_mkVar .., Proof.term_mkVar .., Proof.ty_mkVar ..⟩⟩
  · rename_i Γ₁ t₁ s₁ B C₁ subL subR
    rcases Term.app_injective ht with ⟨rfl, rfl⟩
    subst hC
    rcases hvr with ⟨_, hctxL, htL, htyL, hctxR, hsR, htyR⟩
    have hchL : P'.tree.Child false subL := by rw [PreDeriv.child_iff, hd]; exact Or.inl ⟨rfl, rfl⟩
    have hchR : P'.tree.Child true subR := by rw [PreDeriv.child_iff, hd]; exact Or.inr ⟨rfl, rfl⟩
    have hΓ₁_sub : Γ₁.Subset Γ := by
      have hctx' : P'.ctx = Γ₁ := by change P'.tree.ctx = Γ₁; rw [PreDeriv.ctx_eq, hd]
      rw [← hctx', ← hctx]; exact hsub
    exact ⟨B,
      Provable.weaken ⟨P'.child hchL, hctxL, htL, htyL⟩ hΓ₁_sub,
      Provable.weaken ⟨P'.child hchR, hctxR, hsR, htyR⟩ hΓ₁_sub⟩
  · exact (Term.app_ne_zero ht.symm).elim
  · exact (Term.app_ne_succ ht.symm).elim
  · exact (Term.app_ne_cond ht.symm).elim

/-- Smart application constructor on `Provable` (automatically selects `apVar` or `apNotVar`). -/
theorem Provable.mkApp {Γ : Ctx} {t u : Term} {B C : SimpleType}
    (ht : Provable Γ t (.arrow B C)) (hu : Provable Γ u B) :
    Provable Γ (Term.app t u) C := by
  by_cases hvar : u.isVar
  · obtain ⟨y, rfl⟩ := hvar
    have hy : (y, B) ∈ Γ.bindings := inv_var_mem hu
    obtain ⟨Pt, hctx, hterm, hty⟩ := ht
    exact ⟨Proof.mkApVar Γ t y B C Pt hy hctx hterm hty,
      Proof.ctx_mkApVar .., Proof.term_mkApVar .., Proof.ty_mkApVar ..⟩
  · obtain ⟨Pt, hctxL, htL, htyL⟩ := ht
    obtain ⟨Pu, hctxR, huR, htyR⟩ := hu
    exact ⟨Proof.mkApNotVar Γ t u B C Pt Pu hvar hctxL htL htyL hctxR huR htyR,
      Proof.ctx_mkApNotVar .., Proof.term_mkApNotVar .., Proof.ty_mkApNotVar ..⟩

private lemma subject_reduction_root {Γ : Ctx} {t t' : Term} {A : SimpleType}
    (hp : Provable Γ t A) (hr : RootReduces t t') : Provable Γ t' A := by
  rcases hr with ⟨x, B, body, u⟩ | hcond
  · obtain ⟨B', hfun, hu⟩ := inv_app hp
    obtain ⟨Γ₁, x₁, C₁, body₁, hx₁, hΓ₁_sub, hEqty, habs, hbody₁⟩ := inv_abs hfun
    rcases SimpleType.arrow.inj hEqty with ⟨hB, hA⟩
    subst hB; subst hA
    rw [← abs_subst_eq_of_abs_eq habs]
    by_cases hvar : u.isVar
    · obtain ⟨y, rfl⟩ := hvar
      have hy : (y, B') ∈ Γ.bindings := inv_var_mem hu
      obtain ⟨Pb, hctxb, htermb, htyb⟩ := hbody₁
      let ρ : Var → Var := Function.update id x₁ y
      have hmap : Ctx.MapsVia ρ Pb.ctx Γ := by
        intro v D hv
        rw [hctxb, Ctx.bindings_cons] at hv
        rcases List.mem_cons.1 hv with hEq | hv'
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp only [ρ, Function.update_self]; exact hy
        · have hvx : v ≠ x₁ := fun h => hx₁ (Ctx.mem_dom_iff.2 ⟨D, h ▸ hv'⟩)
          simp only [ρ, Function.update_of_ne hvx, id]
          exact hΓ₁_sub (v, D) hv'
      let Pr : Proof :=
        { tree := Pb.tree.renameMap ρ Γ
          valid := PreDeriv.valid_renameMap Pb.valid hmap
          noInfWk := PreDeriv.noInfWk_renameMap Pb.noInfWk
          gtc := PreDeriv.gtc_renameMap Pb.valid hmap Pb.gtc }
      refine ⟨Pr, PreDeriv.ctx_renameMap ρ Γ Pb.tree, ?_,
        (PreDeriv.ty_renameMap ρ Γ Pb.tree).trans htyb⟩
      change (Pb.tree.renameMap ρ Γ).term = body₁.subst x₁ (Term.var y)
      change Pb.tree.term = body₁ at htermb
      rw [PreDeriv.term_renameMap, htermb, Term.subst_eq_simulSubst]
      apply Term.simulSubst_eq_of_eqOn
      intro v _
      by_cases hv : v = x₁ <;> simp [ρ, hv]
    · obtain ⟨Pb, hctxb, htermb, htyb⟩ := hbody₁
      obtain ⟨Pu, hctxu, htermu, htyu⟩ := hu
      let ρ : Var → Option Var := fun v => if v = x₁ then none else some v
      have hmap : PreDeriv.SubstMap Pu.ty ρ Pb.ctx Γ := by
        intro v D hv
        rw [hctxb, Ctx.bindings_cons] at hv
        rcases List.mem_cons.1 hv with hEq | hv'
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp only [ρ, ↓reduceIte]; exact htyu.symm
        · have hvx : v ≠ x₁ := fun h => hx₁ (Ctx.mem_dom_iff.2 ⟨D, h ▸ hv'⟩)
          simp only [ρ, hvx, ↓reduceIte]
          exact hΓ₁_sub (v, D) hv'
      have hQsub : Pu.ctx.Subset Γ := by rw [hctxu]; exact Ctx.subset_refl Γ
      refine ⟨Proof.substNonVar Pu (htermu.symm ▸ hvar) ρ Γ Pb hQsub hmap,
        Proof.ctx_substNonVar .., ?_, (Proof.ty_substNonVar ..).trans htyb⟩
      rw [Proof.term_substNonVar, htermb, htermu, Term.subst_eq_simulSubst]
      apply Term.simulSubst_eq_of_eqOn
      intro v _
      by_cases hv : v = x₁ <;> simp [PreDeriv.substEnvOf, ρ, hv]
  · cases hcond with
    | zero u f =>
      obtain ⟨B, hfun, _⟩ := inv_app hp
      obtain ⟨C, hEqty, hu, _⟩ := inv_cond hfun
      rcases SimpleType.arrow.inj hEqty with ⟨_, hA⟩
      subst hA
      exact hu
    | succ u f a =>
      obtain ⟨B, hfun, ha⟩ := inv_app hp
      obtain ⟨C, hEqty, _, hf⟩ := inv_cond hfun
      rcases SimpleType.arrow.inj hEqty with ⟨hB, hA⟩
      subst hB; subst hA
      obtain ⟨_, ha'⟩ := inv_succ ha
      exact Provable.mkApp hf ha'

/-- Position-tracked Subject Reduction (`ReducesAt`). -/
theorem subject_reduction_at {Γ : Ctx} {t t' : Term} {p : Pos} {A : SimpleType}
    (hp : Provable Γ t A) (hr : ReducesAt t p t') : Provable Γ t' A := by
  induction p generalizing Γ t t' A with
  | nil =>
    cases hr with
    | root hroot => exact subject_reduction_root hp hroot
  | cons dir q ih =>
    cases hr with
    | @abs x B body body' _ hsub =>
      obtain ⟨Γ₁, x₁, C, body₁, hx₁, hΓ₁_sub, rfl, habs, hbody₁⟩ := inv_abs hp
      let z := firstFresh (Γ₁.dom ∪ {x, x₁} ∪ body.fvFinset ∪ body'.fvFinset ∪ body₁.fvFinset)
      have hz : z ∉ (Γ₁.dom ∪ {x, x₁} ∪ body.fvFinset ∪ body'.fvFinset ∪
          body₁.fvFinset : Finset Var) := firstFresh_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Term.mem_fvFinset,
        not_or] at hz
      have hzΓ₁ : z ∉ Γ₁.dom := hz.1.1.1.1
      have hzbody' : z ∉ body'.fv \ {x} := fun h => hz.1.2 h.1
      obtain ⟨Pb, hctxb, htermb, htyb⟩ := hbody₁
      let ρ : Var → Var := Function.update id x₁ z
      let Γ₁z : Ctx := Γ₁.cons z B hzΓ₁
      have hmap : Ctx.MapsVia ρ Pb.ctx Γ₁z := by
        intro v D hv
        rw [hctxb, Ctx.bindings_cons] at hv
        rcases List.mem_cons.1 hv with hEq | hv'
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp only [ρ, Function.update_self, Γ₁z, Ctx.bindings_cons]
          exact List.mem_cons_self
        · have hvx : v ≠ x₁ := fun h => hx₁ (Ctx.mem_dom_iff.2 ⟨D, h ▸ hv'⟩)
          simp only [ρ, Function.update_of_ne hvx, id]
          exact Ctx.subset_cons z B Γ₁ hzΓ₁ (v, D) hv'
      let Prz : Proof :=
        { tree := Pb.tree.renameMap ρ Γ₁z
          valid := PreDeriv.valid_renameMap Pb.valid hmap
          noInfWk := PreDeriv.noInfWk_renameMap Pb.noInfWk
          gtc := PreDeriv.gtc_renameMap Pb.valid hmap Pb.gtc }
      have hterm_z : Prz.term = body.subst x (Term.var z) := by
        change (Pb.tree.renameMap ρ Γ₁z).term = body.subst x (Term.var z)
        change Pb.tree.term = body₁ at htermb
        rw [PreDeriv.term_renameMap, htermb]
        have h1 : body₁.simulSubst (fun w => Term.var (ρ w)) = body₁.subst x₁ (Term.var z) := by
          rw [Term.subst_eq_simulSubst]
          apply Term.simulSubst_eq_of_eqOn
          intro v _; by_cases hv : v = x₁ <;> simp [ρ, hv]
        rw [h1, abs_subst_eq_of_abs_eq habs]
      have hpz : Provable Γ₁z (body.subst x (Term.var z)) C :=
        ⟨Prz, PreDeriv.ctx_renameMap ρ Γ₁z Pb.tree, hterm_z,
          (PreDeriv.ty_renameMap ρ Γ₁z Pb.tree).trans htyb⟩
      have hpz' : Provable Γ₁z (body'.subst x (Term.var z)) C :=
        ih hpz (hsub.subst x (Term.var z))
      obtain ⟨Pb', hctx', hterm', hty'⟩ := hpz'
      have hp_abs : Provable Γ₁ (Term.abs z B (body'.subst x (Term.var z))) (.arrow B C) :=
        ⟨Proof.mkAbs Γ₁ z B C (body'.subst x (Term.var z)) Pb' hzΓ₁ hctx' hterm' hty',
          Proof.ctx_mkAbs .., Proof.term_mkAbs .., Proof.ty_mkAbs ..⟩
      rw [← Term.abs_alpha_rename hzbody'] at hp_abs
      exact hp_abs.weaken hΓ₁_sub
    | appL hsub =>
      obtain ⟨B, hf, ha⟩ := inv_app hp
      exact Provable.mkApp (ih hf hsub) ha
    | appR hsub =>
      obtain ⟨B, hf, ha⟩ := inv_app hp
      exact Provable.mkApp hf (ih ha hsub)
    | succ hsub =>
      obtain ⟨rfl, ha⟩ := inv_succ hp
      obtain ⟨Pa', hctx, ht, hty⟩ := ih ha hsub
      exact ⟨Proof.mkSucc Γ _ Pa' hctx ht hty,
        Proof.ctx_mkSucc .., Proof.term_mkSucc .., Proof.ty_mkSucc ..⟩
    | condL hsub =>
      obtain ⟨B, rfl, hl, hr'⟩ := inv_cond hp
      obtain ⟨Pl', hctxL, htL, htyL⟩ := ih hl hsub
      obtain ⟨Pr, hctxR, hsR, htyR⟩ := hr'
      exact ⟨Proof.mkCond Γ _ _ B Pl' Pr hctxL htL htyL hctxR hsR htyR,
        Proof.ctx_mkCond .., Proof.term_mkCond .., Proof.ty_mkCond ..⟩
    | condR hsub =>
      obtain ⟨B, rfl, hl, hr'⟩ := inv_cond hp
      obtain ⟨Pl, hctxL, htL, htyL⟩ := hl
      obtain ⟨Pr', hctxR, hsR, htyR⟩ := ih hr' hsub
      exact ⟨Proof.mkCond Γ _ _ B Pl Pr' hctxL htL htyL hctxR hsR htyR,
        Proof.ctx_mkCond .., Proof.term_mkCond .., Proof.ty_mkCond ..⟩

/-- **Theorem 1.2 (Subject Reduction, `thr:Uniqueness-SR` part 2 / `thr:SR`)**:
if `Γ ⊢ t : A` is provable (satisfies GTC) and `t ↦ t'`, then `Γ ⊢ t' : A` is provable. -/
theorem subject_reduction {Γ : Ctx} {t t' : Term} {A : SimpleType}
    (hp : Provable Γ t A) (hr : Reduces t t') : Provable Γ t' A := by
  obtain ⟨p, hp'⟩ := hr
  exact subject_reduction_at hp hp'

/-- Multi-step Subject Reduction corollary (`t ↦* t'`). -/
theorem subject_reduction_star {Γ : Ctx} {t t' : Term} {A : SimpleType}
    (hp : Provable Γ t A) (hr : ReducesStar t t') : Provable Γ t' A := by
  induction hr with
  | refl => exact hp
  | tail _ hstep ih => exact subject_reduction ih hstep

end

end Papers.arxiv_2606_23573
