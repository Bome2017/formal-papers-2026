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
import Mathlib.Tactic.IntervalCases

/-!
# Uniqueness of Types, Closed Existence, and Concrete Examples

This module proves Theorem 1.1 (`thr:Uniqueness-SR` / `theorem-uniqueness-typing`) of
`arXiv:2606.23573`: uniqueness of types for proofs in `GTC` under compatible contexts, existence
and uniqueness for closed terms in `GTC` under arbitrary contexts, concrete counterexamples for
open terms, the Figure 2 regular summation proof (`fig:sum-proof`), and `WTyped \ GTC` witnesses
(`omegaApp`, `infSucc`).

## Main definitions

- `sumRaw`, `sumTerm`, `sumProof`: the regular summation term
  `Sum = λ x : N. cond(x, λ y : N. succ (Sum x y))` and its cyclic proof (Figure 2).
- `omegaApp`: the closed family `t_n = t_{n+1} 0` typable at every type `N^n → A`.
- `infSucc`: the closed regular term `t = succ(t)`.

## Main results

- `uniqueness_of_types`, `uniqueness_of_types_same_ctx`: uniqueness of types in `GTC`.
- `existsUnique_type_of_closed`: closed terms in `GTC` have a unique provable type in every `Γ`.
- `uniqueness_open_empty_ctx_counterexample`, `uniqueness_open_typed_ctx_counterexample`:
  disproofs of the literal unqualified open-term existence wording.
- `sumRaw_isRegular`, `sumTerm_inGTC`, `sumTerm_eval_numeral`: verification of Figure 2.
- `omegaApp_derivable`, `omegaApp_wTyped`, `omegaApp_not_inGTC`,
  `infSucc_wTyped`, `infSucc_not_inGTC`: separation `GTC ⊊ WTyped`.
-/

namespace Papers.arxiv_2606_23573

public section

/-! ### Theorem 1.1 (`thr:Uniqueness-SR` / `theorem-uniqueness-typing`) -/

private structure BadPair where
  d₁ : PreDeriv
  d₂ : PreDeriv
  v₁ : d₁.Valid
  wk₁ : d₁.NoInfWk
  v₂ : d₂.Valid
  wk₂ : d₂.NoInfWk
  term_eq : d₁.term = d₂.term
  compat : d₁.ctx.Compatible d₂.ctx
  ty_ne : d₁.ty ≠ d₂.ty

private lemma badPair_abs_step {Γ₁ Γ₂ : Ctx} {x₁ x₂ : Var} {A B₁ B₂ : SimpleType}
    {body₁ body₂ : Term} {sub₁ sub₂ : PreDeriv}
    (hv₁ : sub₁.Valid) (hwk₁ : sub₁.NoInfWk)
    (hv₂ : sub₂.Valid) (hwk₂ : sub₂.NoInfWk)
    (hx₁ : x₁ ∉ Γ₁.dom) (hx₂ : x₂ ∉ Γ₂.dom)
    (hctx₁ : sub₁.ctx = Γ₁.cons x₁ A hx₁) (hctx₂ : sub₂.ctx = Γ₂.cons x₂ A hx₂)
    (hterm₁ : sub₁.term = body₁) (hterm₂ : sub₂.term = body₂)
    (hty₁ : sub₁.ty = B₁) (hty₂ : sub₂.ty = B₂)
    (habs : Term.abs x₁ A body₁ = Term.abs x₂ A body₂)
    (hcompat : Γ₁.Compatible Γ₂) (hne : B₁ ≠ B₂) :
    ∃ bp : BadPair, bp.d₁ = sub₁ := by
  classical
  let w := firstFresh ({x₁, x₂} ∪ Γ₁.dom ∪ Γ₂.dom ∪ body₁.fvFinset ∪ body₂.fvFinset)
  have hw_all :
      w ∉ ({x₁, x₂} ∪ Γ₁.dom ∪ Γ₂.dom ∪ body₁.fvFinset ∪ body₂.fvFinset : Finset Var) :=
    firstFresh_not_mem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Term.mem_fvFinset,
    not_or] at hw_all
  have hwx₁ : w ≠ x₁ := hw_all.1.1.1.1.1
  have hwΓ₁ : w ∉ Γ₁.dom := hw_all.1.1.1.2
  have hwΓ₂ : w ∉ Γ₂.dom := hw_all.1.1.2
  let Γ₂e := Γ₂.erase x₁
  have hw_e : w ∉ Γ₂e.dom := fun hm => by
    obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hm
    exact hwΓ₂ (Ctx.mem_dom_iff.2 ⟨C, (Ctx.mem_erase_iff.1 hC).1⟩)
  let Γ₂m : Ctx := match Γ₂.lookup x₁ with
    | none => Γ₂e
    | some C => Γ₂e.cons w C hw_e
  have hx₁_m : x₁ ∉ Γ₂m.dom := by
    intro hm
    dsimp only [Γ₂m] at hm
    cases hlu : Γ₂.lookup x₁ with
    | none => simp only [hlu] at hm; exact Ctx.not_mem_dom_erase Γ₂ x₁ hm
    | some C =>
      simp only [hlu, Ctx.dom_cons, Finset.mem_insert] at hm
      rcases hm with hEq | hm'
      · exact hwx₁ hEq.symm
      · exact Ctx.not_mem_dom_erase Γ₂ x₁ hm'
  let Δ₂ : Ctx := Γ₂m.cons x₁ A hx₁_m
  let ρ : Var → Var := fun v => if v = x₂ then x₁ else if v = x₁ then w else v
  have hmap : Ctx.MapsVia ρ sub₂.ctx Δ₂ := by
    intro v C hv
    rw [hctx₂, Ctx.bindings_cons] at hv
    rcases List.mem_cons.1 hv with hEq | hv'
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp only [ρ, ↓reduceIte, Δ₂, Ctx.bindings_cons]
      exact List.mem_cons_self
    · have hvx₂ : v ≠ x₂ := fun heq => hx₂ (Ctx.mem_dom_iff.2 ⟨C, heq ▸ hv'⟩)
      simp only [ρ, hvx₂, ↓reduceIte]
      by_cases hvx₁ : v = x₁
      · subst hvx₁
        simp only [↓reduceIte, Δ₂, Ctx.bindings_cons]
        apply List.mem_cons_of_mem
        dsimp only [Γ₂m]
        rw [Ctx.lookup_eq_some_iff.2 hv', Ctx.bindings_cons]
        exact List.mem_cons_self
      · simp only [hvx₁, ↓reduceIte, Δ₂, Ctx.bindings_cons]
        apply List.mem_cons_of_mem
        have hv_e : (v, C) ∈ Γ₂e.bindings := Ctx.mem_erase_iff.2 ⟨hv', hvx₁⟩
        dsimp only [Γ₂m]
        cases hlu : Γ₂.lookup x₁ with
        | none => exact hv_e
        | some D => rw [Ctx.bindings_cons]; exact List.mem_cons_of_mem _ hv_e
  have hx₁_not_fv₂ : x₁ ∉ body₂.fv \ {x₂} := by
    intro hm
    have h1 : x₁ ∈ (Term.abs x₂ A body₂).fv := by rw [Term.fv_abs]; exact hm
    rw [← habs, Term.fv_abs] at h1
    exact h1.2 rfl
  have hterm_eq : (sub₂.renameMap ρ Δ₂).term = body₁ := by
    rw [PreDeriv.term_renameMap, hterm₂]
    have hsubst_eq :
        body₂.simulSubst (fun v => Term.var (ρ v)) = body₂.subst x₂ (Term.var x₁) := by
      rw [Term.subst_eq_simulSubst]
      apply Term.simulSubst_eq_of_eqOn
      intro v hv
      by_cases hvx₂ : v = x₂
      · subst hvx₂; simp [ρ]
      · have hvx₁ : v ≠ x₁ := fun h => hx₁_not_fv₂ ⟨h ▸ hv, h ▸ hvx₂⟩
        simp [ρ, hvx₂, hvx₁]
    rw [hsubst_eq]
    have habs' : Term.abs x₁ A body₁ = Term.abs x₁ A (body₂.subst x₂ (Term.var x₁)) := by
      rw [habs, Term.abs_alpha_rename hx₁_not_fv₂]
    exact ((Term.abs_eq_abs_same_iff x₁ A A _ _).1 habs').2.symm
  have hcompat' : sub₁.ctx.Compatible (sub₂.renameMap ρ Δ₂).ctx := by
    rw [hctx₁, PreDeriv.ctx_renameMap]
    intro v C₁ C₂ h1 h2
    rw [Ctx.bindings_cons] at h1
    rw [show Δ₂ = Γ₂m.cons x₁ A hx₁_m from rfl, Ctx.bindings_cons] at h2
    rcases List.mem_cons.1 h1 with h1' | h1' <;> rcases List.mem_cons.1 h2 with h2' | h2'
    · exact (Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm
    · exfalso
      have hvx₁ : v = x₁ := (Prod.mk.inj h1').1
      exact hx₁_m (Ctx.mem_dom_iff.2 ⟨C₂, hvx₁ ▸ h2'⟩)
    · exfalso
      have hvx₁ : v = x₁ := (Prod.mk.inj h2').1
      exact hx₁ (Ctx.mem_dom_iff.2 ⟨C₁, hvx₁ ▸ h1'⟩)
    · dsimp only [Γ₂m] at h2'
      cases hlu : Γ₂.lookup x₁ with
      | none =>
        simp only [hlu] at h2'
        exact hcompat v C₁ C₂ h1' (Ctx.mem_erase_iff.1 h2').1
      | some D =>
        simp only [hlu, Ctx.bindings_cons, List.mem_cons] at h2'
        rcases h2' with hEq | h2''
        · exfalso
          have hvw : v = w := (Prod.mk.inj hEq).1
          exact hwΓ₁ (Ctx.mem_dom_iff.2 ⟨C₁, hvw ▸ h1'⟩)
        · exact hcompat v C₁ C₂ h1' (Ctx.mem_erase_iff.1 h2'').1
  refine ⟨⟨sub₁, sub₂.renameMap ρ Δ₂, hv₁, hwk₁,
    PreDeriv.valid_renameMap hv₂ hmap, PreDeriv.noInfWk_renameMap hwk₂,
    hterm₁.trans hterm_eq.symm, hcompat', ?_⟩, rfl⟩
  rw [hty₁, PreDeriv.ty_renameMap, hty₂]
  exact hne

private lemma badPair_next_nonWk (bp : BadPair)
    (hnonwk₁ : ∀ Γ t A s, bp.d₁.destView ≠ .wk Γ t A s) :
    ∃ bp' : BadPair, bp.d₁.Child false bp'.d₁ := by
  obtain ⟨d₂', hreach₂, hsub₂, hterm₂, hty₂, hnonwk₂⟩ := PreDeriv.stripWk bp.v₂ bp.wk₂
  have hv₂' : d₂'.Valid := fun e he => bp.v₂ e (PreDeriv.reachable_trans hreach₂ he)
  have hwk₂' : d₂'.NoInfWk := fun e he => bp.wk₂ e (PreDeriv.reachable_trans hreach₂ he)
  have hvr₁ := bp.v₁.root
  have hvr₂ := hv₂'.root
  have hterm_eq : bp.d₁.term = d₂'.term := bp.term_eq.trans hterm₂.symm
  have hcompat : bp.d₁.ctx.Compatible d₂'.ctx := Ctx.compatible_sub_right hsub₂ bp.compat
  have hty_ne : bp.d₁.ty ≠ d₂'.ty := hty₂.symm ▸ bp.ty_ne
  rw [PreDeriv.validRoot_iff] at hvr₁ hvr₂
  rw [PreDeriv.term_eq, PreDeriv.term_eq] at hterm_eq
  rw [PreDeriv.ctx_eq, PreDeriv.ctx_eq] at hcompat
  rw [PreDeriv.ty_eq, PreDeriv.ty_eq] at hty_ne
  cases hd₁ : bp.d₁.destView <;> rw [hd₁] at hvr₁ hterm_eq hcompat hty_ne
  · exact (hnonwk₁ _ _ _ _ hd₁).elim
  all_goals
    cases hd₂ : d₂'.destView <;> rw [hd₂] at hvr₂ hterm_eq hcompat hty_ne
  all_goals
    try
      first
      | exact (hnonwk₂ _ _ _ _ hd₂).elim
      | exact (Term.var_ne_abs hterm_eq).elim
      | exact (Term.var_ne_app hterm_eq).elim
      | exact (Term.var_ne_zero hterm_eq).elim
      | exact (Term.var_ne_succ hterm_eq).elim
      | exact (Term.var_ne_cond hterm_eq).elim
      | exact (Term.var_ne_abs hterm_eq.symm).elim
      | exact (Term.var_ne_app hterm_eq.symm).elim
      | exact (Term.var_ne_zero hterm_eq.symm).elim
      | exact (Term.var_ne_succ hterm_eq.symm).elim
      | exact (Term.var_ne_cond hterm_eq.symm).elim
      | exact (Term.abs_ne_app hterm_eq).elim
      | exact (Term.abs_ne_zero hterm_eq).elim
      | exact (Term.abs_ne_succ hterm_eq).elim
      | exact (Term.abs_ne_cond hterm_eq).elim
      | exact (Term.abs_ne_app hterm_eq.symm).elim
      | exact (Term.abs_ne_zero hterm_eq.symm).elim
      | exact (Term.abs_ne_succ hterm_eq.symm).elim
      | exact (Term.abs_ne_cond hterm_eq.symm).elim
      | exact (Term.app_ne_zero hterm_eq).elim
      | exact (Term.app_ne_succ hterm_eq).elim
      | exact (Term.app_ne_cond hterm_eq).elim
      | exact (Term.app_ne_zero hterm_eq.symm).elim
      | exact (Term.app_ne_succ hterm_eq.symm).elim
      | exact (Term.app_ne_cond hterm_eq.symm).elim
      | exact (Term.zero_ne_succ hterm_eq).elim
      | exact (Term.zero_ne_cond hterm_eq).elim
      | exact (Term.zero_ne_succ hterm_eq.symm).elim
      | exact (Term.zero_ne_cond hterm_eq.symm).elim
      | exact (Term.succ_ne_cond hterm_eq).elim
      | exact (Term.succ_ne_cond hterm_eq.symm).elim
      | exact (hty_ne rfl).elim
  · have hxeq := Term.var_injective hterm_eq
    subst hxeq
    exact (hty_ne (hcompat _ _ _ hvr₁ hvr₂)).elim
  · rename_i Γ₁ x₁ A₁ B₁ body₁ sub₁ Γ₂ x₂ A₂ B₂ body₂ sub₂
    have hA : A₁ = A₂ := by
      have h1 := congrArg (Term.trunc 1) hterm_eq
      simp only [Term.trunc_succ_abs] at h1
      exact (LNBotTerm.abs.inj h1).1
    subst hA
    have hB : B₁ ≠ B₂ := fun h => hty_ne (by rw [h])
    rcases hvr₁ with ⟨hx₁, hctx₁, hbody₁, hty₁⟩
    rcases hvr₂ with ⟨hx₂, hctx₂, hbody₂, hty₂⟩
    have hch₁ : bp.d₁.Child false sub₁ := by rw [PreDeriv.child_iff, hd₁]; exact ⟨rfl, rfl⟩
    have hch₂ : d₂'.Child false sub₂ := by rw [PreDeriv.child_iff, hd₂]; exact ⟨rfl, rfl⟩
    obtain ⟨bp', hbp'⟩ := badPair_abs_step (bp.v₁.child hch₁) (bp.wk₁.child hch₁)
      (hv₂'.child hch₂) (hwk₂'.child hch₂) hx₁ hx₂ hctx₁ hctx₂ hbody₁ hbody₂ hty₁ hty₂
      hterm_eq hcompat hB
    exact ⟨bp', hbp'.symm ▸ hch₁⟩
  · rename_i Γ₁ t₁ x₁ A₁ B₁ sub₁ Γ₂ t₂ x₂ A₂ B₂ sub₂
    rcases Term.app_injective hterm_eq with ⟨ht, hx⟩
    have hxeq := Term.var_injective hx
    subst hxeq
    have hA : A₁ = A₂ := hcompat _ _ _ hvr₁.1 hvr₂.1
    subst hA
    have hch₁ : bp.d₁.Child false sub₁ := by rw [PreDeriv.child_iff, hd₁]; exact ⟨rfl, rfl⟩
    have hch₂ : d₂'.Child false sub₂ := by rw [PreDeriv.child_iff, hd₂]; exact ⟨rfl, rfl⟩
    exact ⟨⟨sub₁, sub₂, bp.v₁.child hch₁, bp.wk₁.child hch₁,
      hv₂'.child hch₂, hwk₂'.child hch₂,
      by rw [hvr₁.2.2.1, hvr₂.2.2.1, ht], by rw [hvr₁.2.1, hvr₂.2.1]; exact hcompat,
      by rw [hvr₁.2.2.2, hvr₂.2.2.2]; intro h; exact hty_ne (SimpleType.arrow.inj h).2⟩, hch₁⟩
  · rcases Term.app_injective hterm_eq with ⟨_, hs⟩
    exact (hvr₂.1 (hs.symm ▸ Term.isVar_var _)).elim
  · rcases Term.app_injective hterm_eq with ⟨_, hs⟩
    exact (hvr₁.1 (hs ▸ Term.isVar_var _)).elim
  · rename_i Γ₁ t₁ s₁ B₁ C₁ subL₁ subR₁ Γ₂ t₂ s₂ B₂ C₂ subL₂ subR₂
    rcases Term.app_injective hterm_eq with ⟨ht, _⟩
    have hch₁ : bp.d₁.Child false subL₁ := by
      rw [PreDeriv.child_iff, hd₁]; exact Or.inl ⟨rfl, rfl⟩
    have hch₂ : d₂'.Child false subL₂ := by
      rw [PreDeriv.child_iff, hd₂]; exact Or.inl ⟨rfl, rfl⟩
    exact ⟨⟨subL₁, subL₂, bp.v₁.child hch₁, bp.wk₁.child hch₁,
      hv₂'.child hch₂, hwk₂'.child hch₂,
      by rw [hvr₁.2.2.1, hvr₂.2.2.1, ht], by rw [hvr₁.2.1, hvr₂.2.1]; exact hcompat,
      by rw [hvr₁.2.2.2.1, hvr₂.2.2.2.1]; intro h; exact hty_ne (SimpleType.arrow.inj h).2⟩,
      hch₁⟩
  · rename_i Γ₁ t₁ s₁ B₁ subL₁ subR₁ Γ₂ t₂ s₂ B₂ subL₂ subR₂
    rcases Term.cond_injective hterm_eq with ⟨ht, _⟩
    have hB : B₁ ≠ B₂ := fun h => hty_ne (by rw [h])
    have hch₁ : bp.d₁.Child false subL₁ := by
      rw [PreDeriv.child_iff, hd₁]; exact Or.inl ⟨rfl, rfl⟩
    have hch₂ : d₂'.Child false subL₂ := by
      rw [PreDeriv.child_iff, hd₂]; exact Or.inl ⟨rfl, rfl⟩
    exact ⟨⟨subL₁, subL₂, bp.v₁.child hch₁, bp.wk₁.child hch₁,
      hv₂'.child hch₂, hwk₂'.child hch₂,
      by rw [hvr₁.2.1, hvr₂.2.1, ht], by rw [hvr₁.1, hvr₂.1]; exact hcompat,
      by rw [hvr₁.2.2.1, hvr₂.2.2.1]; exact hB⟩, hch₁⟩

private lemma badPair_next (bp : BadPair) :
    ∃ bp' : BadPair, bp.d₁.Child false bp'.d₁ := by
  by_cases hwk : ∃ Γ₁ t A₁ sub₁, bp.d₁.destView = .wk Γ₁ t A₁ sub₁
  · obtain ⟨Γ₁, t, A₁, sub₁, hd₁⟩ := hwk
    have hvr₁ := bp.v₁.root
    rw [PreDeriv.validRoot_iff, hd₁] at hvr₁
    have hch : bp.d₁.Child false sub₁ := by rw [PreDeriv.child_iff, hd₁]; exact ⟨rfl, rfl⟩
    have hctx₁ : bp.d₁.ctx = Γ₁ := by rw [PreDeriv.ctx_eq, hd₁]
    have hterm₁ : bp.d₁.term = t := by rw [PreDeriv.term_eq, hd₁]
    have hty₁ : bp.d₁.ty = A₁ := by rw [PreDeriv.ty_eq, hd₁]
    exact ⟨⟨sub₁, bp.d₂, bp.v₁.child hch, bp.wk₁.child hch, bp.v₂, bp.wk₂,
      hvr₁.2.1.trans (hterm₁.symm.trans bp.term_eq),
      Ctx.compatible_sub_left hvr₁.1 (hctx₁ ▸ bp.compat),
      by rw [hvr₁.2.2, ← hty₁]; exact bp.ty_ne⟩, hch⟩
  · exact badPair_next_nonWk bp (fun Γ t A s h => hwk ⟨Γ, t, A, s, h⟩)

/-- **Theorem 1.1 (Uniqueness of Types, `thr:Uniqueness-SR` / `theorem-uniqueness-typing`)**:
if `Γ₁ ⊢ t : A₁` is provable (satisfies GTC) and `Γ₂ ⊢ t : A₂` is derivable under compatible
contexts `Γ₁, Γ₂`, then `A₁ = A₂`. -/
theorem uniqueness_of_types {Γ₁ Γ₂ : Ctx} {t : Term} {A₁ A₂ : SimpleType}
    (hp : Provable Γ₁ t A₁) (hd : Derivable Γ₂ t A₂) (hcompat : Γ₁.Compatible Γ₂) :
    A₁ = A₂ := by
  classical
  by_contra hne
  obtain ⟨P₁, rfl, rfl, rfl⟩ := hp
  obtain ⟨P₂, rfl, hterm, rfl⟩ := hd
  let bp₀ : BadPair :=
    ⟨P₁.tree, P₂.tree, P₁.valid, P₁.noInfWk, P₂.valid, P₂.noInfWk, hterm.symm, hcompat, hne⟩
  let chain : ℕ → BadPair := Nat.rec bp₀ (fun _ prev => Classical.choose (badPair_next prev))
  let π : PreDeriv.InfBranch P₁.tree :=
    { node := fun k => (chain k).d₁
      dir := fun _ => false
      root := rfl
      step := fun k => Classical.choose_spec (badPair_next (chain k)) }
  obtain ⟨k₀, pos, col, htr⟩ := P₁.gtc π
  obtain ⟨m, _, hred⟩ := htr.2 0
  have hs := htr.1 m
  rw [hred, PreDeriv.traceStep_red_iff] at hs
  exact Bool.false_ne_true hs.2.1

/-- Same-context uniqueness corollary of Theorem 1.1. -/
theorem uniqueness_of_types_same_ctx {Γ : Ctx} {t : Term} {A₁ A₂ : SimpleType}
    (hp : Provable Γ t A₁) (hd : Derivable Γ t A₂) : A₁ = A₂ :=
  uniqueness_of_types hp hd (Ctx.compatible_refl Γ)

/-- **Theorem 1.1 (Closed Existence & Uniqueness, `thr:Uniqueness-SR` /
`theorem-uniqueness-typing`)**: if `t ∈ GTC` is closed (`t.fv = ∅`), then for every context `Γ`
there exists a unique type `A` such that `Γ ⊢ t : A` is provable. -/
theorem existsUnique_type_of_closed {t : Term} (hgtc : InGTC t) (hclosed : t.fv = ∅) (Γ : Ctx) :
    ∃! A : SimpleType, Provable Γ t A := by
  obtain ⟨Γ₀, A, P, rfl, rfl, rfl⟩ := hgtc
  have hclosed' : P.term.fv = ∅ := hclosed
  let P₀ : Proof := P.restrictFV
  have hctx₀ : P₀.ctx = Ctx.empty := by
    rw [Proof.ctx_restrictFV, hclosed', Ctx.restrict_empty]
  have hp_empty : Provable Ctx.empty P.term P.ty :=
    ⟨P₀, hctx₀, P.term_restrictFV, P.ty_restrictFV⟩
  refine ⟨P.ty, hp_empty.weaken (Ctx.empty_subset Γ), ?_⟩
  intro B hB
  exact (uniqueness_of_types_same_ctx (hp_empty.weaken (Ctx.empty_subset Γ)) hB.derivable).symm

/-- Open-term counterexample 1 to the literal unqualified existence reading of Theorem 1.1
(`main.tex:1867–1868`): `x = Term.var 0 ∈ GTC` is provable under `[(0, N)]`, yet under `Γ = []`
no type `A` makes `[] ⊢ x : A` provable. -/
theorem uniqueness_open_empty_ctx_counterexample :
    InGTC (Term.var 0) ∧ ¬ ∃ A : SimpleType, Provable Ctx.empty (Term.var 0) A := by
  let Γ₀ : Ctx := Ctx.empty.cons 0 .nat (by simp)
  have hmem : (0, SimpleType.nat) ∈ Γ₀.bindings := by
    rw [show Γ₀ = Ctx.empty.cons 0 .nat (by simp) from rfl, Ctx.bindings_cons]
    exact List.mem_cons_self
  let P : Proof := Proof.mkVar Γ₀ 0 .nat hmem
  refine ⟨⟨Γ₀, .nat, P, Proof.ctx_mkVar .., Proof.term_mkVar .., Proof.ty_mkVar ..⟩, ?_⟩
  rintro ⟨A, P', hctx, hterm, _⟩
  have hfv := P'.toDerivation.fv_subset_dom 0 (by rw [hterm]; simp)
  rw [hctx] at hfv
  simp at hfv

/-- Open-term counterexample 2 to the literal unqualified existence reading of Theorem 1.1
(`main.tex:1867–1868`), even when `FV(t) ⊆ dom(Γ)`: `succ(x) ∈ GTC`, `FV(succ(x)) ⊆ dom(Γ)` for
`Γ = [x : N → N]`, yet no type `A` makes `Γ ⊢ succ(x) : A` provable. -/
theorem uniqueness_open_typed_ctx_counterexample :
    let Γ : Ctx := Ctx.empty.cons 0 (.arrow .nat .nat) (by simp)
    InGTC (Term.succ (Term.var 0)) ∧
    (Term.succ (Term.var 0)).fv ⊆ (Γ.dom : Set Var) ∧
    ¬ ∃ A : SimpleType, Provable Γ (Term.succ (Term.var 0)) A := by
  dsimp only
  let Γ₀ : Ctx := Ctx.empty.cons 0 .nat (by simp)
  let Γ : Ctx := Ctx.empty.cons 0 (.arrow .nat .nat) (by simp)
  have hmem₀ : (0, SimpleType.nat) ∈ Γ₀.bindings := by
    rw [show Γ₀ = Ctx.empty.cons 0 .nat (by simp) from rfl, Ctx.bindings_cons]
    exact List.mem_cons_self
  let Pv : Proof := Proof.mkVar Γ₀ 0 .nat hmem₀
  let P₀ : Proof := Proof.mkSucc Γ₀ (Term.var 0) Pv
    (Proof.ctx_mkVar ..) (Proof.term_mkVar ..) (Proof.ty_mkVar ..)
  refine ⟨⟨Γ₀, .nat, P₀, Proof.ctx_mkSucc .., Proof.term_mkSucc .., Proof.ty_mkSucc ..⟩, ?_, ?_⟩
  · intro x hx
    simp only [Term.fv_succ, Term.fv_var, Set.mem_singleton_iff] at hx
    subst hx
    simp
  · rintro ⟨A, P', hctx, hterm, _⟩
    obtain ⟨d₁, hreach₁, hsub₁, hterm₁, _, hnonwk₁⟩ := PreDeriv.stripWk P'.valid P'.noInfWk
    have hv₁ : d₁.Valid := fun e he => P'.valid e (PreDeriv.reachable_trans hreach₁ he)
    have hwk₁ : d₁.NoInfWk := fun e he => P'.noInfWk e (PreDeriv.reachable_trans hreach₁ he)
    have hvr₁ := hv₁.root
    have ht₁ : d₁.term = Term.succ (Term.var 0) := hterm₁.trans hterm
    rw [PreDeriv.validRoot_iff] at hvr₁
    rw [PreDeriv.term_eq] at ht₁
    cases hd₁ : d₁.destView <;> rw [hd₁] at hvr₁ ht₁
    · exact hnonwk₁ _ _ _ _ hd₁
    · exact Term.var_ne_succ ht₁
    · exact Term.abs_ne_succ ht₁
    · exact Term.app_ne_succ ht₁
    · exact Term.app_ne_succ ht₁
    · exact Term.zero_ne_succ ht₁
    · rename_i Γ₁ t₁ sub
      have ht₁' : t₁ = Term.var 0 := Term.succ_injective ht₁
      have hch₁ : d₁.Child false sub := by rw [PreDeriv.child_iff, hd₁]; exact ⟨rfl, rfl⟩
      have hv_sub : sub.Valid := hv₁.child hch₁
      have hwk_sub : sub.NoInfWk := hwk₁.child hch₁
      obtain ⟨d₂, hreach₂, hsub₂, hterm₂, hty₂, hnonwk₂⟩ := PreDeriv.stripWk hv_sub hwk_sub
      have hv₂ : d₂.Valid := fun e he => hv_sub e (PreDeriv.reachable_trans hreach₂ he)
      have hvr₂ := hv₂.root
      have ht₂ : d₂.term = Term.var 0 := hterm₂.trans (hvr₁.2.1.trans ht₁')
      have hA₂ : d₂.ty = .nat := hty₂.trans hvr₁.2.2
      rw [PreDeriv.validRoot_iff] at hvr₂
      rw [PreDeriv.term_eq] at ht₂
      rw [PreDeriv.ty_eq] at hA₂
      cases hd₂ : d₂.destView <;> rw [hd₂] at hvr₂ ht₂ hA₂
      · exact hnonwk₂ _ _ _ _ hd₂
      · rename_i Γ₂ x₂ A₂
        have hx₂ : x₂ = 0 := Term.var_injective ht₂
        subst hx₂; subst hA₂
        have hsub₁' : d₁.ctx.Subset Γ := by
          change d₁.ctx.Subset P'.ctx at hsub₁
          rw [hctx] at hsub₁
          exact hsub₁
        have hΓ₂_sub : Γ₂.Subset Γ := by
          have hd₂_ctx : d₂.ctx = Γ₂ := by rw [PreDeriv.ctx_eq, hd₂]
          have hd₁_ctx : d₁.ctx = Γ₁ := by rw [PreDeriv.ctx_eq, hd₁]
          rw [← hd₂_ctx]
          exact Ctx.subset_trans hsub₂ (by rw [hvr₁.1, ← hd₁_ctx]; exact hsub₁')
        have hmem := hΓ₂_sub (0, SimpleType.nat) hvr₂
        simp only [Γ, Ctx.bindings_cons, Ctx.bindings_empty, List.mem_singleton] at hmem
        exact SimpleType.noConfusion (Prod.mk.inj hmem).2
      · exact Term.var_ne_abs ht₂.symm
      · exact Term.var_ne_app ht₂.symm
      · exact Term.var_ne_app ht₂.symm
      · exact Term.var_ne_zero ht₂.symm
      · exact Term.var_ne_succ ht₂.symm
      · exact Term.var_ne_cond ht₂.symm
    · exact Term.succ_ne_cond ht₁.symm

/-! ### Helper Lemma for Regular Coinductive Terms -/

/-- Every term built by `RowTerm.corec` over a finite state space is regular. -/
theorem RowTerm.isRegular_corec {α : Type} [Finite α] (g : α → RowView α) (a : α) :
    (RowTerm.corec g a).IsRegular := by
  have hsub : ∀ p (a : α) u, RowTerm.subterm (RowTerm.corec g a) p = some u →
      ∃ b : α, u = RowTerm.corec g b := by
    intro p
    induction p with
    | nil =>
      intro a u hu
      simp only [RowTerm.subterm_nil, Option.some.injEq] at hu
      exact ⟨a, hu.symm⟩
    | cons b bs ih =>
      intro a u hu
      rw [RowTerm.subterm_cons, RowTerm.destView_corec] at hu
      cases hga : g a <;> rw [hga] at hu <;> cases b <;> simp only at hu
      · exact nomatch hu
      · exact nomatch hu
      · exact ih _ _ hu
      · exact nomatch hu
      · exact ih _ _ hu
      · exact ih _ _ hu
      · exact nomatch hu
      · exact nomatch hu
      · exact ih _ _ hu
      · exact nomatch hu
      · exact ih _ _ hu
      · exact ih _ _ hu
  rw [RowTerm.isRegular_iff]
  refine (Set.finite_range (RowTerm.corec g)).subset ?_
  rintro u ⟨p, hp⟩
  obtain ⟨b, rfl⟩ := hsub p a u hp
  exact ⟨b, rfl⟩

/-! ### Figure 2: Regular Summation Term and Cyclic Proof (`fig:sum-proof`) -/

private def sumCoalg : Fin 8 → RowView (Fin 8)
  | ⟨0, _⟩ => .abs 0 .nat ⟨1, by omega⟩
  | ⟨1, _⟩ => .cond ⟨2, by omega⟩ ⟨3, by omega⟩
  | ⟨2, _⟩ => .var 0
  | ⟨3, _⟩ => .abs 1 .nat ⟨4, by omega⟩
  | ⟨4, _⟩ => .succ ⟨5, by omega⟩
  | ⟨5, _⟩ => .app ⟨6, by omega⟩ ⟨7, by omega⟩
  | ⟨6, _⟩ => .app ⟨0, by omega⟩ ⟨2, by omega⟩
  | ⟨7, _⟩ => .var 1

/-- Raw regular summation term `Sum = λ x : N. cond(x, λ y : N. succ (Sum x y))`
(Figure 2, `main.tex:1827`). -/
def sumRaw : RowTerm := RowTerm.corec sumCoalg ⟨0, by omega⟩

/-- `sumRaw` is a regular infinitary term (`Sum ∈ Reg-Λ^∞_T`). -/
theorem sumRaw_isRegular : sumRaw.IsRegular :=
  RowTerm.isRegular_corec sumCoalg ⟨0, by omega⟩

private def sumLNCoalg : Fin 9 → LNView (Fin 9)
  | ⟨0, _⟩ => .abs .nat ⟨1, by omega⟩
  | ⟨1, _⟩ => .cond ⟨2, by omega⟩ ⟨3, by omega⟩
  | ⟨2, _⟩ => .bvar 0
  | ⟨3, _⟩ => .abs .nat ⟨4, by omega⟩
  | ⟨4, _⟩ => .succ ⟨5, by omega⟩
  | ⟨5, _⟩ => .app ⟨6, by omega⟩ ⟨7, by omega⟩
  | ⟨6, _⟩ => .app ⟨0, by omega⟩ ⟨8, by omega⟩
  | ⟨7, _⟩ => .bvar 0
  | ⟨8, _⟩ => .bvar 1

private def sumLNNode (i : Fin 9) : LNRowTerm := LNRowTerm.corec sumLNCoalg i

private lemma destView_sumLNNode (i : Fin 9) :
    (sumLNNode i).destView =
      match sumLNCoalg i with
      | .bvar k => .bvar k
      | .fvar x => .fvar x
      | .abs A b => .abs A (sumLNNode b)
      | .app a b => .app (sumLNNode a) (sumLNNode b)
      | .zero => .zero
      | .succ a => .succ (sumLNNode a)
      | .cond a b => .cond (sumLNNode a) (sumLNNode b) := by
  unfold sumLNNode
  rw [LNRowTerm.destView_corec]
  cases sumLNCoalg i <;> rfl

private lemma lnBot_lcAt_mono {k m : ℕ} {t : LNBotTerm} (h : t.LCAt k) (hkm : k ≤ m) :
    t.LCAt m := by
  induction t generalizing k m with
  | bot => simp
  | bvar j => simp only [LNBotTerm.lcAt_bvar] at h ⊢; omega
  | fvar _ => simp
  | abs A b ih =>
    simp only [LNBotTerm.lcAt_abs] at h ⊢
    exact ih h (Nat.add_le_add_right hkm 1)
  | app a b iha ihb =>
    rw [LNBotTerm.lcAt_app_iff] at h ⊢
    exact ⟨iha h.1 hkm, ihb h.2 hkm⟩
  | zero => simp
  | succ a ih =>
    simp only [LNBotTerm.lcAt_succ] at h ⊢
    exact ih h hkm
  | cond a b iha ihb =>
    rw [LNBotTerm.lcAt_cond_iff] at h ⊢
    exact ⟨iha h.1 hkm, ihb h.2 hkm⟩

private def sumLNDepth : Fin 9 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 1
  | _ => 2

private lemma sumLNNode_lcAt_depth (i : Fin 9) : (sumLNNode i).LCAt (sumLNDepth i) := by
  rw [LNRowTerm.lcAt_iff]
  intro n
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [LNRowTerm.trunc_succ, destView_sumLNNode]
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp only [sumLNCoalg, sumLNDepth, LNBotTerm.lcAt_abs,
      LNBotTerm.lcAt_cond_iff, LNBotTerm.lcAt_bvar, LNBotTerm.lcAt_succ, LNBotTerm.lcAt_app_iff]
    · exact ih ⟨1, by omega⟩
    · exact ⟨ih ⟨2, by omega⟩, ih ⟨3, by omega⟩⟩
    · omega
    · exact ih ⟨4, by omega⟩
    · exact ih ⟨5, by omega⟩
    · exact ⟨ih ⟨6, by omega⟩, ih ⟨7, by omega⟩⟩
    · exact ⟨lnBot_lcAt_mono (ih ⟨0, by omega⟩) (Nat.zero_le 2), ih ⟨8, by omega⟩⟩
    · omega
    · omega

private lemma sumLNNode_fv_empty (i : Fin 9) : (sumLNNode i).fv = ∅ := by
  ext x
  simp only [LNRowTerm.mem_fv_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro n
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [LNRowTerm.trunc_succ, destView_sumLNNode]
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp only [sumLNCoalg, LNBotTerm.fv_abs, LNBotTerm.fv_cond,
      LNBotTerm.fv_bvar, LNBotTerm.fv_succ, LNBotTerm.fv_app, Finset.mem_union,
      Finset.notMem_empty, not_or, not_false_eq_true]
    · exact ih ⟨1, by omega⟩
    · exact ⟨ih ⟨2, by omega⟩, ih ⟨3, by omega⟩⟩
    · exact ih ⟨4, by omega⟩
    · exact ih ⟨5, by omega⟩
    · exact ⟨ih ⟨6, by omega⟩, ih ⟨7, by omega⟩⟩
    · exact ⟨ih ⟨0, by omega⟩, ih ⟨8, by omega⟩⟩

/-- The `α`-equivalence class `Sum ∈ Term` of Figure 2 (`fig:sum-proof`). -/
def sumTerm : Term where
  ln := sumLNNode ⟨0, by omega⟩
  lc := sumLNNode_lcAt_depth ⟨0, by omega⟩
  fv_finite := by rw [sumLNNode_fv_empty]; exact Set.finite_empty

/-- `sumTerm` is closed (`FV(Sum) = ∅`). -/
theorem sumTerm_fv : sumTerm.fv = ∅ := by
  ext x
  rw [Term.mem_fv_iff]
  simp_rw [Term.trunc_eq_ln_trunc]
  rw [← LNRowTerm.mem_fv_iff]
  change x ∈ (sumLNNode ⟨0, by omega⟩).fv ↔ x ∈ (∅ : Set Var)
  rw [sumLNNode_fv_empty]

private lemma closeRec_of_fv_empty (k : ℕ) (x : Var) {t : LNRowTerm}
    (hlc : t.LCAt k) (hfv : t.fv = ∅) : LNRowTerm.closeRec k x t = t := by
  have hx : x ∉ t.fv := by rw [hfv]; exact Set.notMem_empty x
  have h1 := LNRowTerm.closeRec_openRec_fvar (k := k) (x := x) hx
  have h2 : LNRowTerm.openRec k (LNRowTerm.fvar x) t = t := by
    clear hfv hx h1
    apply LNRowTerm.ext_trunc
    intro n
    induction n generalizing k t with
    | zero => simp
    | succ n ih =>
      have hmk := LNRowTerm.mkView_destView t
      cases hdt : t.destView with
      | bvar i =>
        have ht : t = LNRowTerm.bvar i := by rw [← hmk, hdt]; simp
        subst ht
        rw [LNRowTerm.lcAt_bvar] at hlc
        rw [LNRowTerm.openRec_bvar_ne (Nat.ne_of_lt hlc)]
      | fvar y =>
        have ht : t = LNRowTerm.fvar y := by rw [← hmk, hdt]; simp
        subst ht; simp
      | abs A b =>
        have ht : t = LNRowTerm.abs A b := by rw [← hmk, hdt]; simp
        subst ht
        rw [LNRowTerm.lcAt_abs] at hlc
        rw [LNRowTerm.openRec_abs, LNRowTerm.trunc_succ_abs, LNRowTerm.trunc_succ_abs,
          ih (k + 1) hlc]
      | app a b =>
        have ht : t = LNRowTerm.app a b := by rw [← hmk, hdt]; simp
        subst ht
        rw [LNRowTerm.lcAt_app_iff] at hlc
        rw [LNRowTerm.openRec_app, LNRowTerm.trunc_succ_app, LNRowTerm.trunc_succ_app,
          ih k hlc.1, ih k hlc.2]
      | zero =>
        have ht : t = LNRowTerm.zero := by rw [← hmk, hdt]; simp
        subst ht; simp
      | succ a =>
        have ht : t = LNRowTerm.succ a := by rw [← hmk, hdt]; simp
        subst ht
        rw [LNRowTerm.lcAt_succ] at hlc
        rw [LNRowTerm.openRec_succ, LNRowTerm.trunc_succ_succ, LNRowTerm.trunc_succ_succ,
          ih k hlc]
      | cond a b =>
        have ht : t = LNRowTerm.cond a b := by rw [← hmk, hdt]; simp
        subst ht
        rw [LNRowTerm.lcAt_cond_iff] at hlc
        rw [LNRowTerm.openRec_cond, LNRowTerm.trunc_succ_cond, LNRowTerm.trunc_succ_cond,
          ih k hlc.1, ih k hlc.2]
  rw [h2] at h1
  exact h1

/-- Recursive unfolding equation of `sumTerm` (Figure 2, `main.tex:1827`). -/
theorem sumTerm_eq :
    sumTerm = Term.abs 0 .nat (Term.cond (Term.var 0)
      (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1))))) := by
  have hstep : ∀ i : Fin 9, sumLNNode i = LNRowTerm.mkView (sumLNNode i).destView :=
    fun i => (LNRowTerm.mkView_destView _).symm
  have hcl : ∀ (k : ℕ) (x : Var), LNRowTerm.closeRec k x sumTerm.ln = sumTerm.ln :=
    fun k x => closeRec_of_fv_empty k x (LNRowTerm.lcAt_mono (Nat.zero_le k) sumTerm.lc)
      (sumLNNode_fv_empty ⟨0, by omega⟩)
  apply Term.ext
  rw [Term.ln_abs, Term.ln_cond, Term.ln_var, Term.ln_abs, Term.ln_succ, Term.ln_app,
    Term.ln_app, Term.ln_var, Term.ln_var]
  simp only [LNRowTerm.closeRec_cond, LNRowTerm.closeRec_fvar, LNRowTerm.closeRec_abs,
    LNRowTerm.closeRec_succ, LNRowTerm.closeRec_app, hcl, ↓reduceIte,
    show (0 : Var) ≠ 1 by decide, LNRowTerm.closeRec_bvar]
  change sumLNNode ⟨0, by omega⟩ =
    LNRowTerm.abs .nat (LNRowTerm.cond (LNRowTerm.bvar 0)
      (LNRowTerm.abs .nat (LNRowTerm.succ
        (LNRowTerm.app (LNRowTerm.app (sumLNNode ⟨0, by omega⟩) (LNRowTerm.bvar 1))
          (LNRowTerm.bvar 0)))))
  conv_lhs =>
    rw [hstep ⟨0, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_abs]
    rw [hstep ⟨1, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_cond]
    rw [hstep ⟨2, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_bvar]
    rw [hstep ⟨3, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_abs]
    rw [hstep ⟨4, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_succ]
    rw [hstep ⟨5, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_app]
    rw [hstep ⟨6, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_app]
    rw [hstep ⟨7, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_bvar]
    rw [hstep ⟨8, by omega⟩, destView_sumLNNode]
    simp only [sumLNCoalg, LNRowTerm.mkView_bvar]

/-- The raw regular tree `sumRaw` encodes to `sumTerm.ln`. -/
theorem sumRaw_toLNInf : sumRaw.toLNInf [] = sumTerm.ln := by
  have hpair : ∀ (n : ℕ) (extra : List Var),
      ((RowTerm.corec sumCoalg ⟨0, by omega⟩).toLNInf extra).trunc n =
        (sumLNNode ⟨0, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨1, by omega⟩).toLNInf (0 :: extra)).trunc n =
        (sumLNNode ⟨1, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨2, by omega⟩).toLNInf (0 :: extra)).trunc n =
        (sumLNNode ⟨2, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨3, by omega⟩).toLNInf (0 :: extra)).trunc n =
        (sumLNNode ⟨3, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨4, by omega⟩).toLNInf (1 :: 0 :: extra)).trunc n =
        (sumLNNode ⟨4, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨5, by omega⟩).toLNInf (1 :: 0 :: extra)).trunc n =
        (sumLNNode ⟨5, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨6, by omega⟩).toLNInf (1 :: 0 :: extra)).trunc n =
        (sumLNNode ⟨6, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨7, by omega⟩).toLNInf (1 :: 0 :: extra)).trunc n =
        (sumLNNode ⟨7, by omega⟩).trunc n ∧
      ((RowTerm.corec sumCoalg ⟨2, by omega⟩).toLNInf (1 :: 0 :: extra)).trunc n =
        (sumLNNode ⟨8, by omega⟩).trunc n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro extra
      have h0 := (ih (1 :: 0 :: extra)).1
      rcases ih extra with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_abs]
        rw [← RowTerm.trunc_toLNInf, h1]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_cond]
        rw [← RowTerm.trunc_toLNInf, ← RowTerm.trunc_toLNInf, h2, h3]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_var, BotTerm.lookupEnv_cons, ↓reduceIte]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_abs]
        rw [← RowTerm.trunc_toLNInf, h4]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_succ]
        rw [← RowTerm.trunc_toLNInf, h5]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_app]
        rw [← RowTerm.trunc_toLNInf, ← RowTerm.trunc_toLNInf, h6, h7]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_app]
        rw [← RowTerm.trunc_toLNInf, ← RowTerm.trunc_toLNInf, h0, h8]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_var, BotTerm.lookupEnv_cons, ↓reduceIte]
      · rw [RowTerm.trunc_toLNInf, RowTerm.trunc_succ, RowTerm.destView_corec,
          LNRowTerm.trunc_succ, destView_sumLNNode]
        simp only [sumCoalg, sumLNCoalg, BotTerm.toLN_var, BotTerm.lookupEnv_cons,
          show (0 : Var) ≠ 1 by decide, ↓reduceIte]
  apply LNRowTerm.ext_trunc
  intro n
  exact (hpair n []).1

/-- Context `x : N` used inside Figure 2. -/
private def sumCtx1 : Ctx := Ctx.empty.cons 0 .nat (by simp)

/-- Context `y : N, x : N` used inside Figure 2. -/
private def sumCtx2 : Ctx := sumCtx1.cons 1 .nat (by simp [sumCtx1])

private def sumProofCoalg : Fin 8 → DerivView (Fin 8)
  | ⟨0, _⟩ =>
    .abs Ctx.empty 0 .nat (.arrow .nat .nat)
      (Term.cond (Term.var 0)
        (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1)))))
      ⟨1, by omega⟩
  | ⟨1, _⟩ =>
    .cond sumCtx1 (Term.var 0)
      (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1))))
      .nat ⟨7, by omega⟩ ⟨2, by omega⟩
  | ⟨2, _⟩ =>
    .abs sumCtx1 1 .nat .nat
      (Term.succ (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1)))
      ⟨3, by omega⟩
  | ⟨3, _⟩ =>
    .succ sumCtx2 (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1)) ⟨4, by omega⟩
  | ⟨4, _⟩ =>
    .apVar sumCtx2 (Term.app sumTerm (Term.var 0)) 1 .nat .nat ⟨5, by omega⟩
  | ⟨5, _⟩ =>
    .apVar sumCtx2 sumTerm 0 .nat (.arrow .nat .nat) ⟨6, by omega⟩
  | ⟨6, _⟩ =>
    .wk sumCtx2 sumTerm (.arrow .nat (.arrow .nat .nat)) ⟨0, by omega⟩
  | ⟨7, _⟩ =>
    .var sumCtx1 0 .nat

private def sumNode (i : Fin 8) : PreDeriv := PreDeriv.corec sumProofCoalg i

private lemma destView_sumNode (i : Fin 8) :
    (sumNode i).destView =
      match sumProofCoalg i with
      | .wk Γ t A s => .wk Γ t A (sumNode s)
      | .var Γ x A => .var Γ x A
      | .abs Γ x A B b s => .abs Γ x A B b (sumNode s)
      | .apVar Γ t x A B s => .apVar Γ t x A B (sumNode s)
      | .apNotVar Γ t u B C l r => .apNotVar Γ t u B C (sumNode l) (sumNode r)
      | .zero Γ => .zero Γ
      | .succ Γ t s => .succ Γ t (sumNode s)
      | .cond Γ t u B l r => .cond Γ t u B (sumNode l) (sumNode r) := by
  unfold sumNode
  rw [PreDeriv.destView_corec]
  cases sumProofCoalg i <;> rfl

/-- Cyclic proof of `[] ⊢ Sum : N → N → N` (Figure 2, `fig:sum-proof`). -/
def sumProof : Proof where
  tree := sumNode ⟨0, by omega⟩
  valid := by
    have hvr : ∀ i : Fin 8, (sumNode i).ValidRoot := by
      intro ⟨i, hi⟩
      rw [PreDeriv.validRoot_iff, destView_sumNode]
      interval_cases i
      · refine ⟨by simp, ?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
        · rw [PreDeriv.term_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
        · rw [PreDeriv.term_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
        · rw [PreDeriv.term_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
      · refine ⟨by simp [sumCtx1], ?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
        · rw [PreDeriv.term_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
      · refine ⟨?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
        · rw [PreDeriv.term_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
      · refine ⟨by rw [sumCtx2, Ctx.bindings_cons]; exact List.mem_cons_self, ?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
        · rw [PreDeriv.term_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
      · refine ⟨by
          rw [sumCtx2, Ctx.bindings_cons, sumCtx1, Ctx.bindings_cons]
          exact List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
        · rw [PreDeriv.term_eq, destView_sumNode]; rfl
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
      · refine ⟨?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, destView_sumNode]; exact Ctx.empty_subset sumCtx2
        · rw [PreDeriv.term_eq, destView_sumNode]; exact sumTerm_eq.symm
        · rw [PreDeriv.ty_eq, destView_sumNode]; rfl
      · simp only [sumProofCoalg]; rw [sumCtx1, Ctx.bindings_cons]; exact List.mem_cons_self
    have hreach_mem : ∀ d, (sumNode ⟨0, by omega⟩).Reachable d → ∃ i : Fin 8, d = sumNode i := by
      intro d hd
      induction hd with
      | refl => exact ⟨⟨0, by omega⟩, rfl⟩
      | tail _ hch ih =>
        obtain ⟨⟨i, hi⟩, rfl⟩ := ih
        obtain ⟨dir, hc⟩ := hch
        rw [PreDeriv.child_iff, destView_sumNode] at hc
        interval_cases i <;> simp only [sumProofCoalg] at hc
        · exact ⟨⟨1, by omega⟩, hc.2⟩
        · rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨⟨7, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
        · exact ⟨⟨3, by omega⟩, hc.2⟩
        · exact ⟨⟨4, by omega⟩, hc.2⟩
        · exact ⟨⟨5, by omega⟩, hc.2⟩
        · exact ⟨⟨6, by omega⟩, hc.2⟩
        · exact ⟨⟨0, by omega⟩, hc.2⟩
    intro d hd
    obtain ⟨i, rfl⟩ := hreach_mem d hd
    exact hvr i
  noInfWk := by
    have hacc_ne6 : ∀ i : Fin 8, i.1 ≠ 6 →
        Acc (fun y x => x.WkStep y) (sumNode i) := by
      intro ⟨i, hi⟩ hne
      refine Acc.intro _ (fun y hy => ?_)
      rcases hy with ⟨Γ, t, A, hdest⟩
      rw [destView_sumNode] at hdest
      interval_cases i <;> simp [sumProofCoalg] at hdest
      exact absurd rfl hne
    have hacc_all : ∀ i : Fin 8, Acc (fun y x => x.WkStep y) (sumNode i) := by
      intro i
      by_cases h6 : i.1 = 6
      · refine Acc.intro _ (fun y hy => ?_)
        rcases hy with ⟨Γ, t, A, hdest⟩
        rw [destView_sumNode] at hdest
        have hi6 : i = ⟨6, by omega⟩ := Fin.ext h6
        rw [hi6] at hdest
        rcases DerivView.wk.inj hdest with ⟨_, _, _, rfl⟩
        exact hacc_ne6 ⟨0, by omega⟩ (by simp)
      · exact hacc_ne6 i h6
    have hreach_mem : ∀ d, (sumNode ⟨0, by omega⟩).Reachable d → ∃ i : Fin 8, d = sumNode i := by
      intro d hd
      induction hd with
      | refl => exact ⟨⟨0, by omega⟩, rfl⟩
      | tail _ hch ih =>
        obtain ⟨⟨i, hi⟩, rfl⟩ := ih
        obtain ⟨dir, hc⟩ := hch
        rw [PreDeriv.child_iff, destView_sumNode] at hc
        interval_cases i <;> simp only [sumProofCoalg] at hc
        · exact ⟨⟨1, by omega⟩, hc.2⟩
        · rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨⟨7, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
        · exact ⟨⟨3, by omega⟩, hc.2⟩
        · exact ⟨⟨4, by omega⟩, hc.2⟩
        · exact ⟨⟨5, by omega⟩, hc.2⟩
        · exact ⟨⟨6, by omega⟩, hc.2⟩
        · exact ⟨⟨0, by omega⟩, hc.2⟩
    intro d hd
    obtain ⟨i, rfl⟩ := hreach_mem d hd
    exact hacc_all i
  gtc := by
    intro π
    have hnode : ∀ k : ℕ, π.node k = sumNode ⟨k % 7, by omega⟩ := by
      intro k
      induction k with
      | zero => exact π.root
      | succ k ih =>
        obtain ⟨r, hr, hkm⟩ : ∃ r < 7, k % 7 = r := ⟨k % 7, Nat.mod_lt k (by decide), rfl⟩
        have hstep := π.step k
        rw [ih, show (⟨k % 7, by omega⟩ : Fin 8) = ⟨r, by omega⟩ from Fin.ext hkm,
          PreDeriv.child_iff, destView_sumNode] at hstep
        interval_cases r
        · simp only [sumProofCoalg] at hstep
          have : (k + 1) % 7 = 1 := by omega
          simpa [this] using hstep.2
        · simp only [sumProofCoalg] at hstep
          rcases hstep with ⟨_, h7⟩ | ⟨_, h2⟩
          · exfalso
            have hstep1 := π.step (k + 1)
            rw [h7, PreDeriv.child_iff, destView_sumNode] at hstep1
            exact hstep1
          · have : (k + 1) % 7 = 2 := by omega
            simpa [this] using h2
        · simp only [sumProofCoalg] at hstep
          have : (k + 1) % 7 = 3 := by omega
          simpa [this] using hstep.2
        · simp only [sumProofCoalg] at hstep
          have : (k + 1) % 7 = 4 := by omega
          simpa [this] using hstep.2
        · simp only [sumProofCoalg] at hstep
          have : (k + 1) % 7 = 5 := by omega
          simpa [this] using hstep.2
        · simp only [sumProofCoalg] at hstep
          have : (k + 1) % 7 = 6 := by omega
          simpa [this] using hstep.2
        · simp only [sumProofCoalg] at hstep
          have : (k + 1) % 7 = 0 := by omega
          simpa [this] using hstep.2
    have hdir : ∀ k : ℕ, π.dir k = decide (k % 7 = 1) := by
      intro k
      obtain ⟨r, hr, hkm⟩ : ∃ r < 7, k % 7 = r := ⟨k % 7, Nat.mod_lt k (by decide), rfl⟩
      have hstep := π.step k
      rw [hnode k, hnode (k + 1),
        show (⟨k % 7, by omega⟩ : Fin 8) = ⟨r, by omega⟩ from Fin.ext hkm,
        PreDeriv.child_iff, destView_sumNode] at hstep
      rw [hkm]
      interval_cases r
      · simp only [sumProofCoalg] at hstep; simpa using hstep.1
      · simp only [sumProofCoalg] at hstep
        rcases hstep with ⟨_, h7⟩ | ⟨hd, _⟩
        · exfalso
          have hstep1 := π.step (k + 1)
          rw [hnode (k + 1), h7, PreDeriv.child_iff, destView_sumNode] at hstep1
          exact hstep1
        · simpa using hd
      · simp only [sumProofCoalg] at hstep; simpa using hstep.1
      · simp only [sumProofCoalg] at hstep; simpa using hstep.1
      · simp only [sumProofCoalg] at hstep; simpa using hstep.1
      · simp only [sumProofCoalg] at hstep; simpa using hstep.1
      · simp only [sumProofCoalg] at hstep; simpa using hstep.1
    let pos : ℕ → PreDeriv.TracePos := fun k =>
      match k % 7 with
      | 0 => .arg 1
      | 1 => .arg 0
      | 2 => .arg 0
      | 3 => .var 1
      | 4 => .var 1
      | 5 => .arg 0
      | _ => .arg 1
    let col : ℕ → PreDeriv.TraceColor := fun k => if k % 7 = 1 then .red else .blue
    refine ⟨0, pos, col, ?_, ?_⟩
    · intro k
      simp only [Nat.zero_add]
      obtain ⟨r, hr, hkm⟩ : ∃ r < 7, k % 7 = r := ⟨k % 7, Nat.mod_lt k (by decide), rfl⟩
      rw [hnode k, hdir k,
        show (⟨k % 7, by omega⟩ : Fin 8) = ⟨r, by omega⟩ from Fin.ext hkm,
        PreDeriv.traceStep_iff, destView_sumNode]
      interval_cases r
      · have hnext : (k + 1) % 7 = 1 := by omega
        simp only [sumProofCoalg, pos, col, hkm, hnext]
        exact ⟨rfl, rfl, Or.inr (Or.inr ⟨0, by simp [SimpleType.argTypes_arrow], rfl, rfl⟩)⟩
      · have hnext : (k + 1) % 7 = 2 := by omega
        simp [sumProofCoalg, pos, col, hkm, hnext]
      · have hnext : (k + 1) % 7 = 3 := by omega
        simp [sumProofCoalg, pos, col, hkm, hnext]
      · have hnext : (k + 1) % 7 = 4 := by omega
        simp only [sumProofCoalg, pos, col, hkm, hnext]
        exact ⟨rfl, rfl, 1, rfl, rfl, by simp [sumCtx2]⟩
      · have hnext : (k + 1) % 7 = 5 := by omega
        simp [sumProofCoalg, pos, col, hkm, hnext]
      · have hnext : (k + 1) % 7 = 6 := by omega
        simp only [sumProofCoalg, pos, col, hkm, hnext]
        exact ⟨rfl, rfl, Or.inr (Or.inr ⟨0, by simp [SimpleType.argTypes_arrow], rfl, rfl⟩)⟩
      · have hnext : (k + 1) % 7 = 0 := by omega
        simp only [sumProofCoalg, pos, col, hkm, hnext]
        exact ⟨rfl, rfl, Or.inr ⟨1, by simp [SimpleType.argTypes_arrow], rfl, rfl⟩⟩
    · intro N
      refine ⟨7 * N + 1, by omega, ?_⟩
      simp [col]

/-- `sumProof` proves `[] ⊢ Sum : N → N → N`. -/
theorem sumProof_judgement :
    sumProof.ctx = Ctx.empty ∧
    sumProof.term = sumTerm ∧
    sumProof.ty = .arrow .nat (.arrow .nat .nat) := by
  refine ⟨?_, ?_, ?_⟩
  · change (sumNode ⟨0, by omega⟩).ctx = Ctx.empty
    rw [PreDeriv.ctx_eq, destView_sumNode]; rfl
  · change (sumNode ⟨0, by omega⟩).term = sumTerm
    rw [PreDeriv.term_eq, destView_sumNode]; exact sumTerm_eq.symm
  · change (sumNode ⟨0, by omega⟩).ty = .arrow .nat (.arrow .nat .nat)
    rw [PreDeriv.ty_eq, destView_sumNode]; rfl

/-- `Sum` belongs to `GTC` (Figure 2, `fig:sum-proof`). -/
theorem sumTerm_inGTC : InGTC sumTerm :=
  ⟨Ctx.empty, .arrow .nat (.arrow .nat .nat), sumProof, sumProof_judgement⟩

/-- Operational verification of Figure 2: `Sum (succ^m 0) (succ^n 0) ↠ succ^{m+n} 0`. -/
theorem sumTerm_eval_numeral (m n : ℕ) :
    ReducesStar (Term.app (Term.app sumTerm (Term.numeral m)) (Term.numeral n))
      (Term.numeral (m + n)) := by
  have hfv_num : ∀ k, (Term.numeral k).fv = ∅ := by
    intro k
    induction k with
    | zero => rw [Term.numeral_zero]; exact Term.fv_zero
    | succ k ih => rw [Term.numeral_succ, Term.fv_succ, ih]
  have hsum_subst : ∀ x u, sumTerm.subst x u = sumTerm := by
    intro x u
    apply Term.subst_of_not_mem_fv
    rw [sumTerm_fv]
    exact Set.notMem_empty x
  have hbeta1 : ∀ k, Reduces (Term.app (Term.app sumTerm (Term.numeral m)) (Term.numeral k))
      (Term.app (Term.cond (Term.numeral m)
        (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.numeral m)) (Term.var 1)))))
        (Term.numeral k)) := by
    intro k
    have hstep_body :
        Term.app (Term.app sumTerm (Term.numeral m)) (Term.numeral k) =
        Term.app (Term.app (Term.abs 0 .nat (Term.cond (Term.var 0)
          (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1))))))
          (Term.numeral m)) (Term.numeral k) := by
      conv_lhs => rw [sumTerm_eq]
    rw [hstep_body]
    refine ⟨[false], ?_⟩
    have hb : BetaReduces
        (Term.app (Term.abs 0 .nat (Term.cond (Term.var 0)
          (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1))))))
          (Term.numeral m))
        (Term.cond (Term.numeral m)
          (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.numeral m))
            (Term.var 1))))) := by
      have hsub : (Term.cond (Term.var 0)
          (Term.abs 1 .nat (Term.succ
            (Term.app (Term.app sumTerm (Term.var 0)) (Term.var 1))))).subst 0 (Term.numeral m) =
          Term.cond (Term.numeral m)
            (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.numeral m))
              (Term.var 1)))) := by
        rw [Term.subst_cond, Term.subst_var_self,
          Term.subst_abs_fresh (by decide) (by rw [hfv_num]; exact Set.notMem_empty 1),
          Term.subst_succ, Term.subst_app, Term.subst_app, hsum_subst, Term.subst_var_self,
          Term.subst_var_ne (by decide)]
      rw [← hsub]
      exact BetaReduces.beta _ _ _ _
    exact ReducesAt.appL (ReducesAt.root (Or.inl hb))
  have hsucc_star :
      ∀ {a b : Term}, ReducesStar a b → ReducesStar (Term.succ a) (Term.succ b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ihs =>
      obtain ⟨p, hp⟩ := hstep
      exact Relation.ReflTransGen.tail ihs ⟨false :: p, ReducesAt.succ hp⟩
  induction n with
  | zero =>
    refine Relation.ReflTransGen.head (hbeta1 0) ?_
    rw [Term.numeral_zero, Nat.add_zero]
    exact Relation.ReflTransGen.single ⟨[], ReducesAt.root (Or.inr (CondReduces.zero _ _))⟩
  | succ n ih =>
    refine Relation.ReflTransGen.head (hbeta1 (n + 1)) ?_
    rw [Term.numeral_succ, show m + (n + 1) = (m + n) + 1 from rfl, Term.numeral_succ]
    have hcond : Reduces
        (Term.app (Term.cond (Term.numeral m)
          (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.numeral m)) (Term.var 1)))))
          (Term.succ (Term.numeral n)))
        (Term.app
          (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.numeral m)) (Term.var 1))))
          (Term.numeral n)) :=
      ⟨[], ReducesAt.root (Or.inr (CondReduces.succ _ _ _))⟩
    have hbeta2 : Reduces
        (Term.app
          (Term.abs 1 .nat (Term.succ (Term.app (Term.app sumTerm (Term.numeral m)) (Term.var 1))))
          (Term.numeral n))
        (Term.succ (Term.app (Term.app sumTerm (Term.numeral m)) (Term.numeral n))) := by
      refine ⟨[], ReducesAt.root (Or.inl ?_)⟩
      have hsub : (Term.succ (Term.app (Term.app sumTerm (Term.numeral m)) (Term.var 1))).subst
          1 (Term.numeral n) =
          Term.succ (Term.app (Term.app sumTerm (Term.numeral m)) (Term.numeral n)) := by
        rw [Term.subst_succ, Term.subst_app, Term.subst_app, hsum_subst,
          Term.subst_of_not_mem_fv (by rw [hfv_num]; exact Set.notMem_empty 1),
          Term.subst_var_self]
      rw [← hsub]
      exact BetaReduces.beta _ _ _ _
    exact Relation.ReflTransGen.head hcond (Relation.ReflTransGen.head hbeta2 (hsucc_star ih))

/-! ### `WTyped \ GTC` Separation Witnesses (`main.tex:1804–1806`) -/

private def omegaAppLNCoalg : Option ℕ → LNView (Option ℕ)
  | none => .zero
  | some n => .app (some (n + 1)) none

private def omegaAppLN (s : Option ℕ) : LNRowTerm := LNRowTerm.corec omegaAppLNCoalg s

private lemma destView_omegaAppLN (s : Option ℕ) :
    (omegaAppLN s).destView =
      match omegaAppLNCoalg s with
      | .zero => .zero
      | .app a b => .app (omegaAppLN a) (omegaAppLN b)
      | _ => .zero := by
  cases s <;> (unfold omegaAppLN; rw [LNRowTerm.destView_corec]; rfl)

private lemma omegaAppLN_lc (s : Option ℕ) : (omegaAppLN s).LCAt 0 := by
  rw [LNRowTerm.lcAt_iff]
  intro k
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [LNRowTerm.trunc_succ, destView_omegaAppLN]
    cases s with
    | none => simp [omegaAppLNCoalg]
    | some n => simp [omegaAppLNCoalg, LNBotTerm.lcAt_app_iff, ih]

private lemma omegaAppLN_fv (s : Option ℕ) : (omegaAppLN s).fv = ∅ := by
  ext x
  simp only [LNRowTerm.mem_fv_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro k
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [LNRowTerm.trunc_succ, destView_omegaAppLN]
    cases s with
    | none => simp [omegaAppLNCoalg]
    | some n => simp [omegaAppLNCoalg, LNBotTerm.fv_app, ih]

/-- The closed family `t_n = t_{n+1} 0` (`main.tex:1804–1805`). -/
def omegaApp (n : ℕ) : Term where
  ln := omegaAppLN (some n)
  lc := omegaAppLN_lc (some n)
  fv_finite := by rw [omegaAppLN_fv]; exact Set.finite_empty

/-- Unfolding equation `t_n = t_{n+1} 0`. -/
theorem omegaApp_eq (n : ℕ) : omegaApp n = Term.app (omegaApp (n + 1)) Term.zero := by
  apply Term.ext
  rw [Term.ln_app, Term.ln_zero]
  change omegaAppLN (some n) = LNRowTerm.app (omegaAppLN (some (n + 1))) LNRowTerm.zero
  have hzero : omegaAppLN none = LNRowTerm.zero := by
    rw [← LNRowTerm.mkView_destView (omegaAppLN none), destView_omegaAppLN]
    simp [omegaAppLNCoalg]
  rw [← hzero]
  conv_lhs => rw [← LNRowTerm.mkView_destView (omegaAppLN (some n)), destView_omegaAppLN]
  simp [omegaAppLNCoalg]

/-- Each `omegaApp n` is closed. -/
theorem omegaApp_fv (n : ℕ) : (omegaApp n).fv = ∅ := by
  ext x
  rw [Term.mem_fv_iff]
  simp_rw [Term.trunc_eq_ln_trunc]
  rw [← LNRowTerm.mem_fv_iff]
  change x ∈ (omegaAppLN (some n)).fv ↔ x ∈ (∅ : Set Var)
  rw [omegaAppLN_fv]

/-- Iterated `N → ⋯ → N → A` type (`N^n → A`) used in `main.tex:1805`. -/
def natArrows : ℕ → SimpleType → SimpleType
  | 0, A => A
  | n + 1, A => .arrow .nat (natArrows n A)

@[simp] theorem natArrows_zero (A : SimpleType) : natArrows 0 A = A := by rfl

@[simp] theorem natArrows_succ (n : ℕ) (A : SimpleType) :
    natArrows (n + 1) A = .arrow .nat (natArrows n A) := by rfl

private def omegaDerivCoalg (A : SimpleType) : Option ℕ → DerivView (Option ℕ)
  | none => .zero Ctx.empty
  | some n =>
    .apNotVar Ctx.empty (omegaApp (n + 1)) Term.zero .nat (natArrows n A) (some (n + 1)) none

/-- For every `n : ℕ` and arbitrary `A : SimpleType`, `[] ⊢ t_n : N^n → A` is derivable
(`main.tex:1805`). -/
theorem omegaApp_derivable (n : ℕ) (A : SimpleType) :
    Derivable Ctx.empty (omegaApp n) (natArrows n A) := by
  let node : Option ℕ → PreDeriv := fun s => PreDeriv.corec (omegaDerivCoalg A) s
  have hdest : ∀ s, (node s).destView =
      match omegaDerivCoalg A s with
      | .zero Γ => .zero Γ
      | .apNotVar Γ t u B C l r => .apNotVar Γ t u B C (node l) (node r)
      | _ => .zero Ctx.empty := by
    intro s
    cases s <;> (unfold node; rw [PreDeriv.destView_corec]; rfl)
  have hreach : ∀ d, (node (some n)).Reachable d → ∃ s, d = node s := by
    intro d hd
    induction hd with
    | refl => exact ⟨some n, rfl⟩
    | tail _ hch ih =>
      obtain ⟨s, rfl⟩ := ih
      obtain ⟨dir, hc⟩ := hch
      rw [PreDeriv.child_iff, hdest s] at hc
      cases s with
      | none => exact hc.elim
      | some k =>
        rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨some (k + 1), rfl⟩
        · exact ⟨none, rfl⟩
  let D : Derivation :=
    { tree := node (some n)
      valid := by
        intro d hd
        obtain ⟨s, rfl⟩ := hreach d hd
        rw [PreDeriv.validRoot_iff, hdest s]
        cases s with
        | none => trivial
        | some k =>
          refine ⟨Term.not_isVar_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [PreDeriv.ctx_eq, hdest (some (k + 1))]; rfl
          · rw [PreDeriv.term_eq, hdest (some (k + 1))]; exact (omegaApp_eq (k + 1)).symm
          · rw [PreDeriv.ty_eq, hdest (some (k + 1))]; rfl
          · rw [PreDeriv.ctx_eq, hdest none]; rfl
          · rw [PreDeriv.term_eq, hdest none]; rfl
          · rw [PreDeriv.ty_eq, hdest none]; rfl
      noInfWk := by
        intro d hd
        obtain ⟨s, rfl⟩ := hreach d hd
        refine Acc.intro _ (fun y hy => ?_)
        rcases hy with ⟨_, _, _, hd'⟩
        rw [hdest s] at hd'
        cases s <;> simp [omegaDerivCoalg] at hd' }
  refine ⟨D, ?_, ?_, ?_⟩
  · change (node (some n)).ctx = Ctx.empty
    rw [PreDeriv.ctx_eq, hdest (some n)]; rfl
  · change (node (some n)).term = omegaApp n
    rw [PreDeriv.term_eq, hdest (some n)]; exact (omegaApp_eq n).symm
  · change (node (some n)).ty = natArrows n A
    rw [PreDeriv.ty_eq, hdest (some n)]; rfl

/-- `omegaApp 0` is well-typed (`WTyped`). -/
theorem omegaApp_wTyped : WTyped (omegaApp 0) :=
  ⟨Ctx.empty, .nat, omegaApp_derivable 0 .nat⟩

/-- `omegaApp 0` does not belong to `GTC` (immediate from Theorem 1.1). -/
theorem omegaApp_not_inGTC : ¬ InGTC (omegaApp 0) := by
  intro hgtc
  obtain ⟨A, hP, _⟩ := existsUnique_type_of_closed hgtc (omegaApp_fv 0) Ctx.empty
  have h1 : A = .nat := uniqueness_of_types_same_ctx hP (omegaApp_derivable 0 .nat)
  have h2 : A = .arrow .nat .nat :=
    uniqueness_of_types_same_ctx hP (omegaApp_derivable 0 (.arrow .nat .nat))
  exact SimpleType.noConfusion (h1.symm.trans h2)

private def infSuccLN : LNRowTerm := LNRowTerm.corec (fun _ : Unit => .succ ()) ()

private lemma destView_infSuccLN : infSuccLN.destView = .succ infSuccLN := by
  unfold infSuccLN; rw [LNRowTerm.destView_corec]

private lemma infSuccLN_lc : infSuccLN.LCAt 0 := by
  rw [LNRowTerm.lcAt_iff]
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [LNRowTerm.trunc_succ, destView_infSuccLN]; simpa using ih

private lemma infSuccLN_fv : infSuccLN.fv = ∅ := by
  ext x
  simp only [LNRowTerm.mem_fv_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [LNRowTerm.trunc_succ, destView_infSuccLN]; simpa using ih

/-- The closed regular term `t = succ(t)` (`main.tex:1806`). -/
def infSucc : Term where
  ln := infSuccLN
  lc := infSuccLN_lc
  fv_finite := by rw [infSuccLN_fv]; exact Set.finite_empty

/-- Unfolding equation `infSucc = succ(infSucc)`. -/
theorem infSucc_eq : infSucc = Term.succ infSucc := by
  apply Term.ext
  rw [Term.ln_succ]
  change infSuccLN = LNRowTerm.succ infSuccLN
  conv_lhs => rw [← LNRowTerm.mkView_destView infSuccLN, destView_infSuccLN]
  simp

/-- `infSucc` is well-typed (`[] ⊢ infSucc : N` is derivable). -/
theorem infSucc_wTyped : WTyped infSucc := by
  let node : PreDeriv := PreDeriv.corec (fun _ : Unit => .succ Ctx.empty infSucc ()) ()
  have hdest : node.destView = .succ Ctx.empty infSucc node := by
    unfold node; rw [PreDeriv.destView_corec]
  have hreach : ∀ d, node.Reachable d → d = node := by
    intro d hd
    induction hd with
    | refl => rfl
    | tail _ hch ih =>
      subst ih
      obtain ⟨dir, hc⟩ := hch
      rw [PreDeriv.child_iff, hdest] at hc
      exact hc.2
  let D : Derivation :=
    { tree := node
      valid := by
        intro d hd
        rw [hreach d hd, PreDeriv.validRoot_iff, hdest]
        refine ⟨?_, ?_, ?_⟩
        · rw [PreDeriv.ctx_eq, hdest]
        · rw [PreDeriv.term_eq, hdest]; exact infSucc_eq.symm
        · rw [PreDeriv.ty_eq, hdest]
      noInfWk := by
        intro d hd
        rw [hreach d hd]
        refine Acc.intro _ (fun y hy => ?_)
        rcases hy with ⟨_, _, _, hd'⟩
        rw [hdest] at hd'
        exact nomatch hd' }
  refine ⟨Ctx.empty, .nat, D, ?_, ?_, ?_⟩
  · change node.ctx = Ctx.empty; rw [PreDeriv.ctx_eq, hdest]
  · change node.term = infSucc; rw [PreDeriv.term_eq, hdest]; exact infSucc_eq.symm
  · change node.ty = .nat; rw [PreDeriv.ty_eq, hdest]

/-- `infSucc` does not belong to `GTC` (`main.tex:1806`). -/
theorem infSucc_not_inGTC : ¬ InGTC infSucc := by
  classical
  rintro ⟨Γ, A, P, _, hterm, _⟩
  let S := { d : PreDeriv // P.tree.Reachable d ∧ d.term = infSucc }
  have hnext : ∀ s : S, ∃ s' : S, s.1.Child false s'.1 := by
    rintro ⟨d, hreach, hdt⟩
    have hvr := P.valid d hreach
    rw [PreDeriv.validRoot_iff] at hvr
    rw [PreDeriv.term_eq] at hdt
    cases hd : d.destView <;> rw [hd] at hvr hdt
    · rename_i Γ' t' A' sub
      have hch : d.Child false sub := by rw [PreDeriv.child_iff, hd]; exact ⟨rfl, rfl⟩
      exact ⟨⟨sub, PreDeriv.reachable_trans hreach (PreDeriv.reachable_child hch),
        hvr.2.1.trans hdt⟩, hch⟩
    · rw [infSucc_eq] at hdt; exact (Term.var_ne_succ hdt).elim
    · rw [infSucc_eq] at hdt; exact (Term.abs_ne_succ hdt).elim
    · rw [infSucc_eq] at hdt; exact (Term.app_ne_succ hdt).elim
    · rw [infSucc_eq] at hdt; exact (Term.app_ne_succ hdt).elim
    · rw [infSucc_eq] at hdt; exact (Term.zero_ne_succ hdt).elim
    · rename_i Γ' t' sub
      have hch : d.Child false sub := by rw [PreDeriv.child_iff, hd]; exact ⟨rfl, rfl⟩
      rw [infSucc_eq] at hdt
      exact ⟨⟨sub, PreDeriv.reachable_trans hreach (PreDeriv.reachable_child hch),
        hvr.2.1.trans (Term.succ_injective hdt)⟩, hch⟩
    · rw [infSucc_eq] at hdt; exact (Term.succ_ne_cond hdt.symm).elim
  let chain : ℕ → S :=
    Nat.rec ⟨P.tree, PreDeriv.reachable_refl P.tree, hterm⟩
      (fun _ prev => Classical.choose (hnext prev))
  let π : PreDeriv.InfBranch P.tree :=
    { node := fun k => (chain k).1
      dir := fun _ => false
      root := rfl
      step := fun k => Classical.choose_spec (hnext (chain k)) }
  obtain ⟨k₀, pos, col, htr⟩ := P.gtc π
  obtain ⟨m, _, hred⟩ := htr.2 0
  have hs := htr.1 m
  rw [hred, PreDeriv.traceStep_red_iff] at hs
  exact Bool.false_ne_true hs.2.1

end

end Papers.arxiv_2606_23573
