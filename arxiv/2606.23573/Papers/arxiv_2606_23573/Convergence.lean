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

public import Papers.arxiv_2606_23573.KripkeRed
public import Papers.arxiv_2606_23573.SubjectReduction
public import Papers.arxiv_2606_23573.Uniqueness
import Mathlib.Data.Finset.Union

/-!
# Strong `cond`-Convergence and Minimum-`cond`-Depth Normalization (Theorem 2)

This module proves Theorem 2 (`thr:main`, parts `thr:main-2` and `thr:main-3`) of
`arXiv:2606.23573`:

1. Every term `t ∈ GTC` satisfies strong `cond`-convergence (hence strong convergence) along all
   transfinite reductions of arbitrary ordinal length `α`.
2. Every minimum-`cond`-depth reduction from `t ∈ GTC` has length at most `ω` (`α ≤ ω + 1`) and
   converges to a normal form; if `t` is closed of type `N`, every minimum-`cond`-depth reduction
   is finite and ends in a numeral `succ^m(0)`.

## Main definitions

- `PreDeriv.TrunkStep`: premise step avoiding the right (`cond`-step) branch of `cond`.

## Main results

- `Proof.trunk_acc`, `Proof.finCondBranching`: GTC forces finite `cond`-branching.
- `closed_nat_no_depth0_redex_is_numeral`: closed `N`-typed `GTC` terms with no depth-0 redex
  are numerals.
- `fundamental_lemma`: Kripke reducibility holds for all `GTC` proofs at every depth `d`.
- `cond_convergent_of_inGTC`, `strong_convergence_of_inGTC`: Theorem 2.1 (`thr:main-2`).
- `min_cond_depth_le_omega`, `min_cond_depth_limit_isNormalForm`,
  `exists_min_cond_depth_normalForm`, `closed_nat_min_cond_depth_finite`,
  `closed_nat_min_cond_depth_numeral`: Theorem 2.2 (`thr:main-3`).
- `sumTerm_strong_convergence`, `sumTerm_two_three_min_cond_depth_finite`: intended-domain
  instantiations on Figure 2's `sumTerm`.
-/

namespace Papers.arxiv_2606_23573

public section

universe u

/-! ### Trunk Well-Foundedness and Finite `cond`-Branching of `GTC` Proofs -/

/-- A trunk step moves to any left (`false`) premise, or to the right premise of `apNotVar` — i.e.
every premise edge except the right (`dir = true`) premise of `cond`. -/
def PreDeriv.TrunkStep (d d' : PreDeriv) : Prop :=
  d.Child false d' ∨ ∃ Γ t s B C l r, d.destView = .apNotVar Γ t s B C l r ∧ d' = r

private lemma trunkStep_child_nonRed {d d' : PreDeriv} (h : d.TrunkStep d') :
    ∃ dir : Bool, d.Child dir d' ∧ ∀ p q, ¬ PreDeriv.TraceStep d dir .red p q := by
  rcases h with hL | ⟨Γ, t, s, B, C, l, r, hdv, rfl⟩
  · refine ⟨false, hL, fun p q hred => ?_⟩
    exact Bool.false_ne_true (PreDeriv.traceStep_red_iff.1 hred).2.1
  · refine ⟨true, ?_, fun p q hred => ?_⟩
    · rw [PreDeriv.child_iff, hdv]; exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _, _, _, _, _, hcond⟩, _⟩ := PreDeriv.traceStep_red_iff.1 hred
      rw [hdv] at hcond
      exact nomatch hcond

/-- Every `Proof` tree is well-founded along `TrunkStep` (no infinite branch can avoid the right
premise of `cond`, since red trace edges only occur there). -/
theorem Proof.trunk_acc (P : Proof) : Acc (fun d' d => d.TrunkStep d') P.tree := by
  classical
  refine Classical.byContradiction (fun hnot => ?_)
  let S := { d : PreDeriv // ¬ Acc (fun y x => x.TrunkStep y) d }
  have hnext : ∀ s : S, ∃ s' : S, s.1.TrunkStep s'.1 := by
    rintro ⟨d, hd⟩
    refine Classical.byContradiction (fun hno => ?_)
    push Not at hno
    exact hd (Acc.intro d (fun y hy => Classical.byContradiction (fun hny => hno ⟨y, hny⟩ hy)))
  let chain : ℕ → S := Nat.rec ⟨P.tree, hnot⟩ (fun _ prev => Classical.choose (hnext prev))
  have hstep : ∀ k, (chain k).1.TrunkStep (chain (k + 1)).1 :=
    fun k => Classical.choose_spec (hnext (chain k))
  let dirFn : ℕ → Bool := fun k => Classical.choose (trunkStep_child_nonRed (hstep k))
  have hdir_spec : ∀ k, (chain k).1.Child (dirFn k) (chain (k + 1)).1 ∧
      ∀ p q, ¬ PreDeriv.TraceStep (chain k).1 (dirFn k) .red p q :=
    fun k => Classical.choose_spec (trunkStep_child_nonRed (hstep k))
  let π : PreDeriv.InfBranch P.tree :=
    { node := fun k => (chain k).1
      dir := dirFn
      root := rfl
      step := fun k => (hdir_spec k).1 }
  obtain ⟨k₀, pos, col, htr⟩ := P.gtc π
  obtain ⟨m, _, hred⟩ := htr.2 0
  have hs := htr.1 m
  rw [hred] at hs
  exact (hdir_spec (k₀ + m)).2 (pos m) (pos (m + 1)) hs

/-- Every term provable in `GTC` has finite `cond`-branching. -/
theorem Proof.finCondBranching (P : Proof) : FinCondBranching P.term := by
  intro k
  induction k generalizing P with
  | zero =>
    have hacc := P.trunk_acc
    generalize hd : P.tree = d at hacc
    revert P hd
    induction hacc with
    | intro d _ ih =>
      intro P hd
      subst hd
      have hvr := P.valid.root
      rw [PreDeriv.validRoot_iff] at hvr
      have hterm_eq : P.term = P.tree.term := rfl
      rw [hterm_eq, PreDeriv.term_eq]
      cases hdv : P.tree.destView with
      | wk Γ t A sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet 0).Finite at hres
        rwa [hvr.2.1] at hres
      | var Γ x A => exact finCondBranching_var x 0
      | abs Γ x A B body sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet 0).Finite at hres
        rw [hvr.2.2.1] at hres
        rw [Term.depthLeSet_abs]
        exact (Set.finite_singleton _).union (hres.image _)
      | apVar Γ t x A B sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet 0).Finite at hres
        rw [hvr.2.2.1] at hres
        rw [Term.depthLeSet_app, Term.depthLeSet_var]
        exact ((Set.finite_singleton _).union (hres.image _)).union
          ((Set.finite_singleton _).image _)
      | apNotVar Γ t s B C l r =>
        rw [hdv] at hvr
        have hchL : P.tree.Child false l := by
          rw [PreDeriv.child_iff, hdv]; exact Or.inl ⟨rfl, rfl⟩
        have hchR : P.tree.Child true r := by
          rw [PreDeriv.child_iff, hdv]; exact Or.inr ⟨rfl, rfl⟩
        have hresL := ih l (Or.inl hchL) (P.child hchL) rfl
        have hresR := ih r (Or.inr ⟨Γ, t, s, B, C, l, r, hdv, rfl⟩) (P.child hchR) rfl
        change (l.term.depthLeSet 0).Finite at hresL
        change (r.term.depthLeSet 0).Finite at hresR
        rw [hvr.2.2.1] at hresL
        rw [hvr.2.2.2.2.2.1] at hresR
        rw [Term.depthLeSet_app]
        exact ((Set.finite_singleton _).union (hresL.image _)).union (hresR.image _)
      | zero Γ => exact finCondBranching_zero 0
      | succ Γ t sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet 0).Finite at hres
        rw [hvr.2.1] at hres
        rw [Term.depthLeSet_succ]
        exact (Set.finite_singleton _).union (hres.image _)
      | cond Γ t s B l r =>
        rw [hdv] at hvr
        have hchL : P.tree.Child false l := by
          rw [PreDeriv.child_iff, hdv]; exact Or.inl ⟨rfl, rfl⟩
        have hresL := ih l (Or.inl hchL) (P.child hchL) rfl
        change (l.term.depthLeSet 0).Finite at hresL
        rw [hvr.2.1] at hresL
        rw [Term.depthLeSet_cond_zero]
        exact (Set.finite_singleton _).union (hresL.image _)
  | succ k ihk =>
    have hacc := P.trunk_acc
    generalize hd : P.tree = d at hacc
    revert P hd
    induction hacc with
    | intro d _ ih =>
      intro P hd
      subst hd
      have hvr := P.valid.root
      rw [PreDeriv.validRoot_iff] at hvr
      have hterm_eq : P.term = P.tree.term := rfl
      rw [hterm_eq, PreDeriv.term_eq]
      cases hdv : P.tree.destView with
      | wk Γ t A sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet (k + 1)).Finite at hres
        rwa [hvr.2.1] at hres
      | var Γ x A => exact finCondBranching_var x (k + 1)
      | abs Γ x A B body sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet (k + 1)).Finite at hres
        rw [hvr.2.2.1] at hres
        rw [Term.depthLeSet_abs]
        exact (Set.finite_singleton _).union (hres.image _)
      | apVar Γ t x A B sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet (k + 1)).Finite at hres
        rw [hvr.2.2.1] at hres
        rw [Term.depthLeSet_app, Term.depthLeSet_var]
        exact ((Set.finite_singleton _).union (hres.image _)).union
          ((Set.finite_singleton _).image _)
      | apNotVar Γ t s B C l r =>
        rw [hdv] at hvr
        have hchL : P.tree.Child false l := by
          rw [PreDeriv.child_iff, hdv]; exact Or.inl ⟨rfl, rfl⟩
        have hchR : P.tree.Child true r := by
          rw [PreDeriv.child_iff, hdv]; exact Or.inr ⟨rfl, rfl⟩
        have hresL := ih l (Or.inl hchL) (P.child hchL) rfl
        have hresR := ih r (Or.inr ⟨Γ, t, s, B, C, l, r, hdv, rfl⟩) (P.child hchR) rfl
        change (l.term.depthLeSet (k + 1)).Finite at hresL
        change (r.term.depthLeSet (k + 1)).Finite at hresR
        rw [hvr.2.2.1] at hresL
        rw [hvr.2.2.2.2.2.1] at hresR
        rw [Term.depthLeSet_app]
        exact ((Set.finite_singleton _).union (hresL.image _)).union (hresR.image _)
      | zero Γ => exact finCondBranching_zero (k + 1)
      | succ Γ t sub =>
        rw [hdv] at hvr
        have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
        have hres := ih sub (Or.inl hch) (P.child hch) rfl
        change (sub.term.depthLeSet (k + 1)).Finite at hres
        rw [hvr.2.1] at hres
        rw [Term.depthLeSet_succ]
        exact (Set.finite_singleton _).union (hres.image _)
      | cond Γ t s B l r =>
        rw [hdv] at hvr
        have hchL : P.tree.Child false l := by
          rw [PreDeriv.child_iff, hdv]; exact Or.inl ⟨rfl, rfl⟩
        have hchR : P.tree.Child true r := by
          rw [PreDeriv.child_iff, hdv]; exact Or.inr ⟨rfl, rfl⟩
        have hresL := ih l (Or.inl hchL) (P.child hchL) rfl
        have hresR := ihk (P.child hchR)
        change (l.term.depthLeSet (k + 1)).Finite at hresL
        change (r.term.depthLeSet k).Finite at hresR
        rw [hvr.2.1] at hresL
        rw [hvr.2.2.2.2.1] at hresR
        rw [Term.depthLeSet_cond_succ]
        exact ((Set.finite_singleton _).union (hresL.image _)).union (hresR.image _)

/-! ### Closed Canonical Form Lemma for Depth-0-Redex-Free `N`-Typed Proofs -/

private lemma ctx_eq_empty_of_subset_empty {Γ : Ctx} (h : Γ.Subset Ctx.empty) : Γ = Ctx.empty := by
  apply Ctx.ext
  cases hb : Γ.bindings with
  | nil => exact Ctx.bindings_empty.symm
  | cons p ps =>
    have hmem : p ∈ Ctx.empty.bindings := h p (by rw [hb]; exact List.mem_cons_self)
    rw [Ctx.bindings_empty] at hmem
    cases hmem

/-- If `P` proves `[] ⊢ t : A` and `t` contains no `cond`-depth-0 redex, then `t` is not an
application, and if `A = N` then `t` is a numeral `succ^m(0)`. -/
theorem closed_nat_no_depth0_redex_is_numeral (P : Proof)
    (hctx : P.ctx = Ctx.empty)
    (hno : ∀ p t', ReducesAt P.term p t' → P.term.condDepth p ≠ 0) :
    (¬ ∃ f a, P.term = Term.app f a) ∧ (P.ty = .nat → ∃ m : ℕ, P.term = Term.numeral m) := by
  have hacc := P.trunk_acc
  generalize hd : P.tree = d at hacc
  revert P hctx hno hd
  induction hacc with
  | intro d _ ih =>
    intro P hctx hno hd
    subst hd
    have hvr := P.valid.root
    rw [PreDeriv.validRoot_iff] at hvr
    have hctx_eq : P.tree.ctx = Ctx.empty := hctx
    rw [PreDeriv.ctx_eq] at hctx_eq
    have hterm_eq : P.term = P.tree.term := rfl
    have hty_eq : P.ty = P.tree.ty := rfl
    cases hdv : P.tree.destView with
    | wk Γ t A sub =>
      rw [hdv] at hvr hctx_eq
      subst hctx_eq
      have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
      have hsub_ctx : sub.ctx = Ctx.empty := ctx_eq_empty_of_subset_empty hvr.1
      have hP_term : P.term = sub.term := by rw [hterm_eq, PreDeriv.term_eq, hdv, ← hvr.2.1]
      have hP_ty : P.ty = sub.ty := by rw [hty_eq, PreDeriv.ty_eq, hdv, ← hvr.2.2]
      have hres := ih sub (Or.inl hch) (P.child hch) hsub_ctx
        (fun p t' hr => by
          have hr' : ReducesAt P.term p t' := hP_term.symm ▸ hr
          change sub.term.condDepth p ≠ 0
          rw [← hP_term]; exact hno p t' hr') rfl
      rw [hP_term, hP_ty]
      exact hres
    | var Γ x A =>
      simp only [hdv] at hvr hctx_eq
      subst hctx_eq
      rw [Ctx.bindings_empty] at hvr
      cases hvr
    | abs Γ x A B body sub =>
      refine ⟨fun ⟨f, a, hEq⟩ => ?_, fun hty => ?_⟩
      · rw [hterm_eq, PreDeriv.term_eq, hdv] at hEq
        exact Term.abs_ne_app hEq
      · rw [hty_eq, PreDeriv.ty_eq, hdv] at hty
        exact nomatch hty
    | apVar Γ t x A B sub =>
      rw [hdv] at hvr hctx_eq
      subst hctx_eq
      have hmem := hvr.1
      rw [Ctx.bindings_empty] at hmem
      cases hmem
    | apNotVar Γ t s B C l r =>
      exfalso
      rw [hdv] at hvr hctx_eq
      subst hctx_eq
      have hP_term : P.term = Term.app t s := by rw [hterm_eq, PreDeriv.term_eq, hdv]
      have hchL : P.tree.Child false l := by rw [PreDeriv.child_iff, hdv]; exact Or.inl ⟨rfl, rfl⟩
      have hchR : P.tree.Child true r := by rw [PreDeriv.child_iff, hdv]; exact Or.inr ⟨rfl, rfl⟩
      have hnoL : ∀ q t', ReducesAt l.term q t' → l.term.condDepth q ≠ 0 := by
        intro q t' hr hcd
        rw [hvr.2.2.1] at hr hcd
        have hr' : ReducesAt P.term (false :: q) (Term.app t' s) := by
          rw [hP_term]; exact ReducesAt.appL hr
        have hcd' : P.term.condDepth (false :: q) = 0 := by
          rw [hP_term, Term.condDepth_app_false]; exact hcd
        exact hno _ _ hr' hcd'
      have hnoR : ∀ q s', ReducesAt r.term q s' → r.term.condDepth q ≠ 0 := by
        intro q s' hr hcd
        rw [hvr.2.2.2.2.2.1] at hr hcd
        have hr' : ReducesAt P.term (true :: q) (Term.app t s') := by
          rw [hP_term]; exact ReducesAt.appR hr
        have hcd' : P.term.condDepth (true :: q) = 0 := by
          rw [hP_term, Term.condDepth_app_true]; exact hcd
        exact hno _ _ hr' hcd'
      have hresL := ih l (Or.inl hchL) (P.child hchL) hvr.2.1 hnoL rfl
      have hresR := ih r (Or.inr ⟨Ctx.empty, t, s, B, C, l, r, hdv, rfl⟩)
        (P.child hchR) hvr.2.2.2.2.1 hnoR rfl
      have hfv_l : ∀ x ∈ t.fv, x ∈ Ctx.empty.dom := by
        intro x hx
        have hsub := (P.child hchL).toDerivation.fv_subset_dom x
        change x ∈ l.term.fv → x ∈ l.ctx.dom at hsub
        rw [hvr.2.1, hvr.2.2.1] at hsub
        exact hsub hx
      rcases Term.cases_term t with ⟨x, rfl⟩ | ⟨x, A₁, body, rfl⟩ | ⟨f, a, rfl⟩ | rfl |
          ⟨a, rfl⟩ | ⟨u, g, rfl⟩
      · have hx := hfv_l x (by simp)
        rw [Ctx.dom_empty] at hx; exact Finset.notMem_empty x hx
      · have hr0 : ReducesAt P.term [] (body.subst x s) := by
          rw [hP_term]; exact ReducesAt.root (Or.inl (BetaReduces.beta x A₁ body s))
        exact hno [] _ hr0 (Term.condDepth_nil _)
      · exact hresL.1 ⟨f, a, hvr.2.2.1⟩
      · obtain ⟨P', hsub', hterm', hty', hnonwk⟩ := (P.child hchL).stripWk
        have hty'' : P'.tree.ty = .arrow B C := hty'.trans hvr.2.2.2.1
        have hterm'' : P'.tree.term = Term.zero := hterm'.trans hvr.2.2.1
        rw [PreDeriv.ty_eq] at hty''
        rw [PreDeriv.term_eq] at hterm''
        cases hdv' : P'.tree.destView <;> rw [hdv'] at hty'' hterm''
        · exact hnonwk _ _ _ _ hdv'
        · exact Term.var_ne_zero hterm''
        · exact Term.abs_ne_zero hterm''
        · exact Term.app_ne_zero hterm''
        · exact Term.app_ne_zero hterm''
        · exact nomatch hty''
        · exact Term.zero_ne_succ hterm''.symm
        · exact Term.zero_ne_cond hterm''.symm
      · obtain ⟨P', _, hterm', hty', hnonwk⟩ := (P.child hchL).stripWk
        have hty'' : P'.tree.ty = .arrow B C := hty'.trans hvr.2.2.2.1
        have hterm'' : P'.tree.term = Term.succ a := hterm'.trans hvr.2.2.1
        rw [PreDeriv.ty_eq] at hty''
        rw [PreDeriv.term_eq] at hterm''
        cases hdv' : P'.tree.destView <;> rw [hdv'] at hty'' hterm''
        · exact hnonwk _ _ _ _ hdv'
        · exact Term.var_ne_succ hterm''
        · exact Term.abs_ne_succ hterm''
        · exact Term.app_ne_succ hterm''
        · exact Term.app_ne_succ hterm''
        · exact Term.zero_ne_succ hterm''
        · exact nomatch hty''
        · exact Term.succ_ne_cond hterm''.symm
      · have hB_nat : B = .nat := by
          obtain ⟨P', _, hterm', hty', hnonwk⟩ := (P.child hchL).stripWk
          have hty'' : P'.tree.ty = .arrow B C := hty'.trans hvr.2.2.2.1
          have hterm'' : P'.tree.term = Term.cond u g := hterm'.trans hvr.2.2.1
          rw [PreDeriv.ty_eq] at hty''
          rw [PreDeriv.term_eq] at hterm''
          cases hdv' : P'.tree.destView <;> rw [hdv'] at hty'' hterm''
          · exact (hnonwk _ _ _ _ hdv').elim
          · exact (Term.var_ne_cond hterm'').elim
          · exact (Term.abs_ne_cond hterm'').elim
          · exact (Term.app_ne_cond hterm'').elim
          · exact (Term.app_ne_cond hterm'').elim
          · exact (Term.zero_ne_cond hterm'').elim
          · exact (Term.succ_ne_cond hterm'').elim
          · exact (SimpleType.arrow.inj hty'').1.symm
        obtain ⟨m, hm⟩ := hresR.2 (hvr.2.2.2.2.2.2.trans hB_nat)
        change r.term = Term.numeral m at hm
        rw [hvr.2.2.2.2.2.1] at hm
        cases m with
        | zero =>
          rw [Term.numeral_zero] at hm
          subst hm
          have hr0 : ReducesAt P.term [] u := by
            rw [hP_term]; exact ReducesAt.root (Or.inr (CondReduces.zero u g))
          exact hno [] _ hr0 (Term.condDepth_nil _)
        | succ m =>
          rw [Term.numeral_succ] at hm
          subst hm
          have hr0 : ReducesAt P.term [] (Term.app g (Term.numeral m)) := by
            rw [hP_term]; exact ReducesAt.root (Or.inr (CondReduces.succ u g (Term.numeral m)))
          exact hno [] _ hr0 (Term.condDepth_nil _)
    | zero Γ =>
      refine ⟨fun ⟨f, a, hEq⟩ => ?_, fun _ => ⟨0, ?_⟩⟩
      · rw [hterm_eq, PreDeriv.term_eq, hdv] at hEq
        exact Term.app_ne_zero hEq.symm
      · rw [hterm_eq, PreDeriv.term_eq, hdv, Term.numeral_zero]
    | succ Γ t sub =>
      rw [hdv] at hvr hctx_eq
      subst hctx_eq
      have hP_term : P.term = Term.succ t := by rw [hterm_eq, PreDeriv.term_eq, hdv]
      refine ⟨fun ⟨f, a, hEq⟩ => Term.app_ne_succ (hEq.symm.trans hP_term), fun _ => ?_⟩
      have hch : P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
      have hno_sub : ∀ q t', ReducesAt sub.term q t' → sub.term.condDepth q ≠ 0 := by
        intro q t' hr hcd
        rw [hvr.2.1] at hr hcd
        have hr' : ReducesAt P.term (false :: q) (Term.succ t') := by
          rw [hP_term]; exact ReducesAt.succ hr
        have hcd' : P.term.condDepth (false :: q) = 0 := by
          rw [hP_term, Term.condDepth_succ]; exact hcd
        exact hno _ _ hr' hcd'
      have hres := ih sub (Or.inl hch) (P.child hch) hvr.1 hno_sub rfl
      obtain ⟨m, hm⟩ := hres.2 hvr.2.2
      change sub.term = Term.numeral m at hm
      rw [hvr.2.1] at hm
      exact ⟨m + 1, by rw [hP_term, hm, Term.numeral_succ]⟩
    | cond Γ t s B l r =>
      refine ⟨fun ⟨f, a, hEq⟩ => ?_, fun hty => ?_⟩
      · rw [hterm_eq, PreDeriv.term_eq, hdv] at hEq
        exact Term.app_ne_cond hEq.symm
      · rw [hty_eq, PreDeriv.ty_eq, hdv] at hty
        exact nomatch hty

/-! ### Fundamental Lemma of Kripke Reducibility -/

private structure FailState (d : ℕ) where
  P : Proof
  σ : Var → Term
  args : List Term
  hσ : ∀ v C, (v, C) ∈ P.ctx.bindings → KripkeRed d C (σ v)
  hargs : List.Forall₂ (KripkeRed d) P.ty.argTypes args
  hfail : ¬ KripkeRed d .nat (Term.applyList (P.term.simulSubst σ) args)

private def FailState.valAt {d : ℕ} (S : FailState d) : PreDeriv.TracePos → Term
  | .var x => S.σ x
  | .arg i => S.args.getD i Term.zero

private lemma forall₂_kripkeRed_var (k : ℕ) (ts : List SimpleType) :
    List.Forall₂ (KripkeRed k) ts (List.replicate ts.length (Term.var 0)) := by
  induction ts with
  | nil => exact .nil
  | cons A rest ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact .cons (KripkeRed.var k A 0) ih

private lemma transGen_stepOrSucc_of_deepRed0_succ {a a' : Term}
    (h : DeepRed 0 a (Term.succ a')) : Relation.TransGen StepOrSucc a a' := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hsos : StepOrSucc w a' := Or.inr ⟨Term.succ a', h1, rfl⟩
  have hrt_sos : Relation.ReflTransGen StepOrSucc a w := by
    clear h1 hsos
    induction hrt with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (Or.inl hstep)
  exact Relation.TransGen.tail' hrt_sos hsos

private lemma acc_transGen_flip {α : Type*} {r : α → α → Prop} {x : α}
    (hacc : Acc (fun y z => r z y) x) :
    Acc (fun y z => Relation.TransGen r z y) x := by
  induction hacc with
  | intro a _ ih =>
    refine Acc.intro a (fun y hy => ?_)
    have hsplit : ∃ b, r a b ∧ (b = y ∨ Relation.TransGen r b y) := by
      induction hy with
      | single h => exact ⟨_, h, Or.inl rfl⟩
      | tail _ hbc ih2 =>
        obtain ⟨b, hab, rfl | hbt⟩ := ih2
        · exact ⟨b, hab, Or.inr (.single hbc)⟩
        · exact ⟨b, hab, Or.inr (.tail hbt hbc)⟩
    obtain ⟨b, hab, rfl | hby⟩ := hsplit
    · exact ih b hab
    · exact (ih b hab).inv hby

private lemma acc_no_inf_chain_tg {α : Type*} {r : α → α → Prop} {x : α} (hacc : Acc r x) :
    ∀ f : ℕ → α, f 0 = x → (∀ n, r (f (n + 1)) (f n)) → False := by
  induction hacc with
  | intro y _ ih =>
    intro f hf0 hstep
    exact ih (f 1) (hf0 ▸ hstep 0) (fun n => f (n + 1)) rfl (fun n => hstep (n + 1))

private lemma failState_step {d : ℕ}
    (ih_lt : ∀ k < d, ∀ (P : Proof) (σ : Var → Term) (args : List Term),
      (∀ v C, (v, C) ∈ P.ctx.bindings → KripkeRed k C (σ v)) →
      List.Forall₂ (KripkeRed k) P.ty.argTypes args →
      KripkeRed k .nat (Term.applyList (P.term.simulSubst σ) args))
    (S : FailState d) :
    ∃ (dir : Bool) (S' : FailState d),
      S.P.tree.Child dir S'.P.tree ∧
      (∀ col p q, PreDeriv.TraceStep S.P.tree dir col p q →
        (col = .blue → S'.valAt q = S.valAt p) ∧
        (col = .red → Relation.TransGen StepOrSucc (S.valAt p) (S'.valAt q) ∧
          KripkeRed d .nat (S.valAt p))) := by
  classical
  have hvr := S.P.valid.root
  rw [PreDeriv.validRoot_iff] at hvr
  have hctx_S : S.P.ctx = S.P.tree.ctx := rfl
  have hterm_S : S.P.term = S.P.tree.term := rfl
  have hty_S : S.P.ty = S.P.tree.ty := rfl
  cases hdv : S.P.tree.destView with
  | wk Γ t A sub =>
    simp only [hdv] at hvr
    have hch : S.P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
    let S' : FailState d :=
      { P := S.P.child hch
        σ := S.σ
        args := S.args
        hσ := fun v C hv => S.hσ v C (by
          simp only [hctx_S, PreDeriv.ctx_eq, hdv]; exact hvr.1 (v, C) hv)
        hargs := by
          have hty' : (S.P.child hch).ty = S.P.ty := by
            change sub.ty = S.P.tree.ty
            rw [PreDeriv.ty_eq S.P.tree, hdv]; exact hvr.2.2
          rw [hty']; exact S.hargs
        hfail := by
          have htm' : (S.P.child hch).term = S.P.term := by
            change sub.term = S.P.tree.term
            rw [PreDeriv.term_eq S.P.tree, hdv]; exact hvr.2.1
          rw [htm']; exact S.hfail }
    refine ⟨false, S', hch, fun col p q htr => ?_⟩
    rw [PreDeriv.traceStep_iff] at htr
    simp only [hdv] at htr
    rcases htr with ⟨_, rfl, ⟨x, rfl, rfl, _⟩ | ⟨i, _, rfl, rfl⟩⟩
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | var Γ x A =>
    exfalso
    simp only [hdv] at hvr
    have hx_kr : KripkeRed d A (S.σ x) :=
      S.hσ x A (by simp only [hctx_S, PreDeriv.ctx_eq, hdv]; exact hvr)
    have hargs' : List.Forall₂ (KripkeRed d) A.argTypes S.args := by
      have hty' : S.P.ty = A := by simp only [hty_S, PreDeriv.ty_eq, hdv]
      rw [← hty']; exact S.hargs
    have hkr := KripkeRed.iff_applyList.1 hx_kr d le_rfl S.args hargs'
    have htm' : S.P.term = Term.var x := by simp only [hterm_S, PreDeriv.term_eq, hdv]
    have hfail := S.hfail
    rw [htm', Term.simulSubst_var] at hfail
    exact hfail hkr
  | abs Γ x A B body sub =>
    simp only [hdv] at hvr
    have hch : S.P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
    have hty_P : S.P.ty = .arrow A B := by simp only [hty_S, PreDeriv.ty_eq, hdv]
    have hargs_eq := S.hargs
    rw [hty_P, SimpleType.argTypes_arrow] at hargs_eq
    cases hargs_list : S.args with
    | nil => rw [hargs_list] at hargs_eq; cases hargs_eq
    | cons a rest =>
      rw [hargs_list] at hargs_eq
      rcases List.forall₂_cons.1 hargs_eq with ⟨ha, hrest⟩
      let σ' : Var → Term := Function.update S.σ x a
      have hσ' : ∀ v C, (v, C) ∈ (S.P.child hch).ctx.bindings → KripkeRed d C (σ' v) := by
        intro v C hv
        change (v, C) ∈ sub.ctx.bindings at hv
        rw [hvr.2.1, Ctx.bindings_cons] at hv
        rcases List.mem_cons.1 hv with hEq | hv'
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp only [σ', Function.update_self]; exact ha
        · have hvx : v ≠ x := fun h => hvr.1 (Ctx.mem_dom_iff.2 ⟨C, h ▸ hv'⟩)
          simp only [σ', Function.update_of_ne hvx]
          exact S.hσ v C (by simp only [hctx_S, PreDeriv.ctx_eq, hdv]; exact hv')
      have hfail' :
          ¬ KripkeRed d .nat (Term.applyList ((S.P.child hch).term.simulSubst σ') rest) := by
        intro hkr
        change KripkeRed d .nat (Term.applyList (sub.term.simulSubst σ') rest) at hkr
        rw [hvr.2.2.1] at hkr
        let avoid : Finset Var :=
          body.fvFinset ∪ body.fvFinset.biUnion (fun w => (S.σ w).fvFinset)
        let z := firstFresh avoid
        have hz : z ∉ avoid := firstFresh_not_mem avoid
        have hz_body : z ∉ body.fv \ {x} := fun h =>
          hz (Finset.mem_union_left _ (Term.mem_fvFinset.2 h.1))
        have hz_σ : ∀ w ∈ body.fv, w ≠ x → z ∉ (S.σ w).fv := fun w hw _ hzw =>
          hz (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨w, Term.mem_fvFinset.2 hw, Term.mem_fvFinset.2 hzw⟩))
        let body' := body.simulSubst (Function.update S.σ x (Term.var z))
        have habs_eq : (Term.abs x A body).simulSubst S.σ = Term.abs z A body' :=
          Term.simulSubst_abs S.σ x z A body hz_body hz_σ
        have hsub_eq : body'.subst z a = body.simulSubst σ' :=
          Term.simulSubst_update_subst S.σ x z body a hz_body hz_σ
        have hfin_body : FinCondBranching body := by
          have hfin_sub := (S.P.child hch).finCondBranching
          change FinCondBranching sub.term at hfin_sub
          rwa [hvr.2.2.1] at hfin_sub
        have hfin_body' : FinCondBranching body' := by
          refine hfin_body.simulSubst (fun w hw => ?_)
          by_cases hwx : w = x
          · subst hwx; simp [finCondBranching_var]
          · simp only [Function.update_of_ne hwx]
            have hw_dom : w ∈ sub.ctx.dom := by
              have hdom := (S.P.child hch).toDerivation.fv_subset_dom w
              change w ∈ sub.term.fv → w ∈ sub.ctx.dom at hdom
              exact hdom (by rw [hvr.2.2.1]; exact hw)
            rw [hvr.2.1, Ctx.dom_cons, Finset.mem_insert] at hw_dom
            rcases hw_dom with rfl | hwΓ
            · exact (hwx rfl).elim
            · obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hwΓ
              exact (S.hσ w C
                (by simp only [hctx_S, PreDeriv.ctx_eq, hdv]; exact hC)).finCondBranching
        rw [← hsub_eq] at hkr
        have hbeta := KripkeRed.headBeta (A := A) hfin_body' ha.finCondBranching ha.cc hkr
        have hfail := S.hfail
        have htm_P : S.P.term = Term.abs x A body := by simp only [hterm_S, PreDeriv.term_eq, hdv]
        rw [htm_P, habs_eq, hargs_list, Term.applyList_cons] at hfail
        exact hfail hbeta
      let S' : FailState d :=
        { P := S.P.child hch
          σ := σ'
          args := rest
          hσ := hσ'
          hargs := by
            have hty' : (S.P.child hch).ty = B := hvr.2.2.2
            rw [hty']; exact hrest
          hfail := hfail' }
      refine ⟨false, S', hch, fun col p q htr => ?_⟩
      rw [PreDeriv.traceStep_iff] at htr
      simp only [hdv] at htr
      rcases htr with ⟨_, rfl, ⟨y, rfl, rfl, hy⟩ | ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩⟩
      · refine ⟨fun _ => ?_, fun h => nomatch h⟩
        have hyx : y ≠ x := fun h => hvr.1 (h ▸ hy)
        change σ' y = S.σ y
        simp [σ', hyx]
      · refine ⟨fun _ => ?_, fun h => nomatch h⟩
        change σ' x = S.args.getD 0 Term.zero
        rw [hargs_list]; simp [σ']
      · refine ⟨fun _ => ?_, fun h => nomatch h⟩
        change rest.getD i Term.zero = S.args.getD (i + 1) Term.zero
        rw [hargs_list]; rfl
  | apVar Γ t x A B sub =>
    simp only [hdv] at hvr
    have hch : S.P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
    have hx_kr : KripkeRed d A (S.σ x) :=
      S.hσ x A (by simp only [hctx_S, PreDeriv.ctx_eq, hdv]; exact hvr.1)
    let S' : FailState d :=
      { P := S.P.child hch
        σ := S.σ
        args := S.σ x :: S.args
        hσ := fun v C hv => S.hσ v C (by
          simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.2.1])
        hargs := by
          have hty_sub : (S.P.child hch).ty = .arrow A B := hvr.2.2.2
          have hty_P : S.P.ty = B := by simp only [hty_S, PreDeriv.ty_eq, hdv]
          rw [hty_sub, SimpleType.argTypes_arrow]
          exact .cons hx_kr (hty_P ▸ S.hargs)
        hfail := by
          have htm_sub : (S.P.child hch).term = t := hvr.2.2.1
          have htm_P : S.P.term = Term.app t (Term.var x) := by
            simp only [hterm_S, PreDeriv.term_eq, hdv]
          rw [htm_sub, Term.applyList_cons]
          have hfail := S.hfail
          rw [htm_P, Term.simulSubst_app, Term.simulSubst_var] at hfail
          exact hfail }
    refine ⟨false, S', hch, fun col p q htr => ?_⟩
    rw [PreDeriv.traceStep_iff] at htr
    simp only [hdv] at htr
    rcases htr with ⟨_, rfl, ⟨y, rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩⟩
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | apNotVar Γ t s B C l r =>
    simp only [hdv] at hvr
    have hchL : S.P.tree.Child false l := by rw [PreDeriv.child_iff, hdv]; exact Or.inl ⟨rfl, rfl⟩
    have hchR : S.P.tree.Child true r := by rw [PreDeriv.child_iff, hdv]; exact Or.inr ⟨rfl, rfl⟩
    by_cases hs_kr : KripkeRed d B (s.simulSubst S.σ)
    · let S' : FailState d :=
        { P := S.P.child hchL
          σ := S.σ
          args := s.simulSubst S.σ :: S.args
          hσ := fun v C' hv => S.hσ v C' (by
            simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.2.1])
          hargs := by
            have hty_l : (S.P.child hchL).ty = .arrow B C := hvr.2.2.2.1
            have hty_P : S.P.ty = C := by simp only [hty_S, PreDeriv.ty_eq, hdv]
            rw [hty_l, SimpleType.argTypes_arrow]
            exact .cons hs_kr (hty_P ▸ S.hargs)
          hfail := by
            have htm_l : (S.P.child hchL).term = t := hvr.2.2.1
            have htm_P : S.P.term = Term.app t s := by simp only [hterm_S, PreDeriv.term_eq, hdv]
            rw [htm_l, Term.applyList_cons]
            have hfail := S.hfail
            rw [htm_P, Term.simulSubst_app] at hfail
            exact hfail }
      refine ⟨false, S', hchL, fun col p q htr => ?_⟩
      rw [PreDeriv.traceStep_iff] at htr
      simp only [hdv] at htr
      rcases htr with ⟨rfl, ⟨y, rfl, rfl, _⟩ | ⟨i, _, rfl, rfl⟩⟩
      · exact ⟨fun _ => rfl, fun h => nomatch h⟩
      · exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · rw [KripkeRed.iff_applyList] at hs_kr
      push Not at hs_kr
      obtain ⟨k, hk, args_s, hargs_s, hfail_s⟩ := hs_kr
      have hkd : k = d := by
        refine le_antisymm hk (Nat.le_of_not_lt (fun hlt => ?_))
        have hok := ih_lt k hlt (S.P.child hchR) S.σ args_s
          (fun v C' hv => (S.hσ v C' (by
            simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.2.2.2.2.1])).mono hk)
          (by have hty_r : (S.P.child hchR).ty = B := hvr.2.2.2.2.2.2; rw [hty_r]; exact hargs_s)
        have htm_r : (S.P.child hchR).term = s := hvr.2.2.2.2.2.1
        rw [htm_r] at hok
        exact hfail_s hok
      rw [hkd] at hargs_s hfail_s
      let S' : FailState d :=
        { P := S.P.child hchR
          σ := S.σ
          args := args_s
          hσ := fun v C' hv => S.hσ v C' (by
            simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.2.2.2.2.1])
          hargs := by
            have hty_r : (S.P.child hchR).ty = B := hvr.2.2.2.2.2.2
            rw [hty_r]; exact hargs_s
          hfail := by
            have htm_r : (S.P.child hchR).term = s := hvr.2.2.2.2.2.1
            rw [htm_r]; exact hfail_s }
      refine ⟨true, S', hchR, fun col p q htr => ?_⟩
      rw [PreDeriv.traceStep_iff] at htr
      simp only [hdv] at htr
      rcases htr with ⟨rfl, y, rfl, rfl, _⟩
      exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | zero Γ =>
    exfalso
    have hty_P : S.P.ty = .nat := by simp only [hty_S, PreDeriv.ty_eq, hdv]
    have htm_P : S.P.term = Term.zero := by simp only [hterm_S, PreDeriv.term_eq, hdv]
    have hargs_eq := S.hargs
    rw [hty_P, SimpleType.argTypes_nat] at hargs_eq
    generalize hargs_list : S.args = args_v at hargs_eq
    cases hargs_eq
    have hfail := S.hfail
    rw [htm_P, hargs_list, Term.simulSubst_zero, Term.applyList_nil] at hfail
    exact hfail (KripkeRed.zero d)
  | succ Γ t sub =>
    simp only [hdv] at hvr
    have hch : S.P.tree.Child false sub := by rw [PreDeriv.child_iff, hdv]; exact ⟨rfl, rfl⟩
    have hty_P : S.P.ty = .nat := by simp only [hty_S, PreDeriv.ty_eq, hdv]
    have htm_P : S.P.term = Term.succ t := by simp only [hterm_S, PreDeriv.term_eq, hdv]
    have hargs_eq := S.hargs
    rw [hty_P, SimpleType.argTypes_nat] at hargs_eq
    generalize hargs_list : S.args = args_v at hargs_eq
    cases hargs_eq
    let S' : FailState d :=
      { P := S.P.child hch
        σ := S.σ
        args := []
        hσ := fun v C hv => S.hσ v C (by
          simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.1])
        hargs := by
          have hty_sub : (S.P.child hch).ty = .nat := hvr.2.2
          rw [hty_sub, SimpleType.argTypes_nat]; exact .nil
        hfail := fun hkr => by
          have htm_sub : (S.P.child hch).term = t := hvr.2.1
          rw [htm_sub, Term.applyList_nil] at hkr
          have hfail := S.hfail
          rw [htm_P, hargs_list, Term.simulSubst_succ, Term.applyList_nil] at hfail
          exact hfail (KripkeRed.succ hkr) }
    refine ⟨false, S', hch, fun col p q htr => ?_⟩
    rw [PreDeriv.traceStep_iff] at htr
    simp only [hdv] at htr
    rcases htr with ⟨_, rfl, y, rfl, rfl, _⟩
    exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | cond Γ t s B l r =>
    simp only [hdv] at hvr
    have hchL : S.P.tree.Child false l := by rw [PreDeriv.child_iff, hdv]; exact Or.inl ⟨rfl, rfl⟩
    have hchR : S.P.tree.Child true r := by rw [PreDeriv.child_iff, hdv]; exact Or.inr ⟨rfl, rfl⟩
    have hty_P : S.P.ty = .arrow .nat B := by simp only [hty_S, PreDeriv.ty_eq, hdv]
    have htm_P : S.P.term = Term.cond t s := by simp only [hterm_S, PreDeriv.term_eq, hdv]
    have hargs_eq := S.hargs
    rw [hty_P, SimpleType.argTypes_arrow] at hargs_eq
    cases hargs_list : S.args with
    | nil => rw [hargs_list] at hargs_eq; cases hargs_eq
    | cons a rest =>
      rw [hargs_list] at hargs_eq
      rcases List.forall₂_cons.1 hargs_eq with ⟨ha, hrest⟩
      by_cases hu_kr : KripkeRed d .nat (Term.applyList (t.simulSubst S.σ) rest)
      · have hfin_f : FinCondBranching (s.simulSubst S.σ) := by
          have hfin_r := (S.P.child hchR).finCondBranching
          change FinCondBranching r.term at hfin_r
          rw [hvr.2.2.2.2.1] at hfin_r
          refine hfin_r.simulSubst (fun w hw => ?_)
          have hw_dom : w ∈ r.ctx.dom := by
            have hdom := (S.P.child hchR).toDerivation.fv_subset_dom w
            change w ∈ r.term.fv → w ∈ r.ctx.dom at hdom
            exact hdom (by rw [hvr.2.2.2.2.1]; exact hw)
          rw [hvr.2.2.2.1] at hw_dom
          obtain ⟨C, hC⟩ := Ctx.mem_dom_iff.1 hw_dom
          exact (S.hσ w C
            (by simp only [hctx_S, PreDeriv.ctx_eq, hdv]; exact hC)).finCondBranching
        have hcc_f : ∀ k < d, CC k (s.simulSubst S.σ) := by
          intro k hk
          have hkr_f := ih_lt k hk (S.P.child hchR) S.σ
            (List.replicate (S.P.child hchR).ty.argTypes.length (Term.var 0))
            (fun v C hv => (S.hσ v C (by
              simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.2.2.2.1])).mono hk.le)
            (forall₂_kripkeRed_var k _)
          have htm_r : (S.P.child hchR).term = s := hvr.2.2.2.2.1
          rw [htm_r] at hkr_f
          exact hkr_f.cc.of_applyList_left
        have hnot_all : ¬ ∀ a', DeepRed 0 a (Term.succ a') →
            KripkeRed d .nat (Term.applyList (Term.app (s.simulSubst S.σ) a') rest) := by
          intro hall
          have hhc := KripkeRed.headCond hfin_f ha hcc_f hu_kr hall
          have hfail := S.hfail
          rw [htm_P, Term.simulSubst_cond, hargs_list, Term.applyList_cons] at hfail
          exact hfail hhc
        push Not at hnot_all
        obtain ⟨a', ha_red, hfailR⟩ := hnot_all
        have ha'_kr : KripkeRed d .nat a' := (ha.red_closed ha_red).of_succ
        let S' : FailState d :=
          { P := S.P.child hchR
            σ := S.σ
            args := a' :: rest
            hσ := fun v C hv => S.hσ v C (by
              simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.2.2.2.1])
            hargs := by
              have hty_r : (S.P.child hchR).ty = .arrow .nat B := hvr.2.2.2.2.2
              rw [hty_r, SimpleType.argTypes_arrow]
              exact .cons ha'_kr hrest
            hfail := by
              have htm_r : (S.P.child hchR).term = s := hvr.2.2.2.2.1
              rw [htm_r, Term.applyList_cons]
              exact hfailR }
        refine ⟨true, S', hchR, fun col p q htr => ?_⟩
        rw [PreDeriv.traceStep_iff] at htr
        simp only [hdv] at htr
        rcases htr with ⟨rfl, y, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, i, _, rfl, rfl⟩
        · exact ⟨fun _ => rfl, fun h => nomatch h⟩
        · refine ⟨fun h => (nomatch h), fun _ => ?_⟩
          change Relation.TransGen StepOrSucc (S.args.getD 0 Term.zero) a' ∧
            KripkeRed d .nat (S.args.getD 0 Term.zero)
          rw [hargs_list]
          exact ⟨transGen_stepOrSucc_of_deepRed0_succ ha_red, ha⟩
        · refine ⟨fun _ => ?_, fun h => nomatch h⟩
          change (a' :: rest).getD (i + 1) Term.zero = S.args.getD (i + 1) Term.zero
          rw [hargs_list]; rfl
      · let S' : FailState d :=
          { P := S.P.child hchL
            σ := S.σ
            args := rest
            hσ := fun v C hv => S.hσ v C (by
              simp only [hctx_S, PreDeriv.ctx_eq, hdv]; rwa [← hvr.1])
            hargs := by
              have hty_l : (S.P.child hchL).ty = B := hvr.2.2.1
              rw [hty_l]; exact hrest
            hfail := by
              have htm_l : (S.P.child hchL).term = t := hvr.2.1
              rw [htm_l]; exact hu_kr }
        refine ⟨false, S', hchL, fun col p q htr => ?_⟩
        rw [PreDeriv.traceStep_iff] at htr
        simp only [hdv] at htr
        rcases htr with ⟨rfl, ⟨y, rfl, rfl, _⟩ | ⟨i, _, rfl, rfl⟩⟩
        · exact ⟨fun _ => rfl, fun h => nomatch h⟩
        · refine ⟨fun _ => ?_, fun h => nomatch h⟩
          change rest.getD i Term.zero = S.args.getD (i + 1) Term.zero
          rw [hargs_list]; rfl

/-- **Fundamental Lemma of Kripke Reducibility**: for every depth `d : ℕ`, every `GTC` proof `P`,
every `d`-reducible substitution `σ`, and every `d`-reducible argument list `args` matching
`P.ty.argTypes`, the instantiated spine `applyList (P.term[σ]) args` is `d`-reducible at `N`. -/
theorem fundamental_lemma (d : ℕ) :
    ∀ (P : Proof) (σ : Var → Term) (args : List Term),
      (∀ v C, (v, C) ∈ P.ctx.bindings → KripkeRed d C (σ v)) →
      List.Forall₂ (KripkeRed d) P.ty.argTypes args →
      KripkeRed d .nat (Term.applyList (P.term.simulSubst σ) args) := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih_lt =>
    intro P₀ σ₀ args₀ hσ₀ hargs₀
    refine Classical.byContradiction (fun hfail₀ => ?_)
    let S₀ : FailState d := ⟨P₀, σ₀, args₀, hσ₀, hargs₀, hfail₀⟩
    let nextPair : FailState d → Bool × FailState d := fun S =>
      let dir := Classical.choose (failState_step ih_lt S)
      let S' := Classical.choose (Classical.choose_spec (failState_step ih_lt S))
      (dir, S')
    have hnext_spec : ∀ S : FailState d,
        S.P.tree.Child (nextPair S).1 (nextPair S).2.P.tree ∧
        (∀ col p q, PreDeriv.TraceStep S.P.tree (nextPair S).1 col p q →
          (col = .blue → (nextPair S).2.valAt q = S.valAt p) ∧
          (col = .red → Relation.TransGen StepOrSucc (S.valAt p) ((nextPair S).2.valAt q) ∧
            KripkeRed d .nat (S.valAt p))) := fun S =>
      Classical.choose_spec (Classical.choose_spec (failState_step ih_lt S))
    let seq : ℕ → FailState d := Nat.rec S₀ (fun _ prev => (nextPair prev).2)
    let dirFn : ℕ → Bool := fun k => (nextPair (seq k)).1
    let π : PreDeriv.InfBranch P₀.tree :=
      { node := fun k => (seq k).P.tree
        dir := dirFn
        root := rfl
        step := fun k => (hnext_spec (seq k)).1 }
    obtain ⟨k₀, pos, col, htr⟩ := P₀.gtc π
    have hval_step : ∀ m,
        (col m = .blue →
          (seq (k₀ + (m + 1))).valAt (pos (m + 1)) = (seq (k₀ + m)).valAt (pos m)) ∧
        (col m = .red →
          Relation.TransGen StepOrSucc ((seq (k₀ + m)).valAt (pos m))
            ((seq (k₀ + (m + 1))).valAt (pos (m + 1))) ∧
          KripkeRed d .nat ((seq (k₀ + m)).valAt (pos m))) := by
      intro m
      have hspec := (hnext_spec (seq (k₀ + m))).2 (col m) (pos m) (pos (m + 1)) (htr.1 m)
      have hsucc : (nextPair (seq (k₀ + m))).2 = seq (k₀ + (m + 1)) := by
        have hEq : k₀ + (m + 1) = (k₀ + m) + 1 := by omega
        rw [hEq]
      rwa [hsucc] at hspec
    have hval_rtc : ∀ m₁ m₂, m₁ ≤ m₂ →
        Relation.ReflTransGen StepOrSucc ((seq (k₀ + m₁)).valAt (pos m₁))
          ((seq (k₀ + m₂)).valAt (pos m₂)) := by
      intro m₁ m₂ hle
      obtain ⟨delta, rfl⟩ : ∃ delta, m₂ = m₁ + delta := ⟨m₂ - m₁, (Nat.add_sub_cancel' hle).symm⟩
      clear hle
      induction delta with
      | zero => exact .refl
      | succ delta ihd =>
        have hstep := hval_step (m₁ + delta)
        have hidx1 : k₀ + (m₁ + delta + 1) = k₀ + (m₁ + (delta + 1)) := by omega
        have hidx2 : m₁ + delta + 1 = m₁ + (delta + 1) := by omega
        rw [hidx1, hidx2] at hstep
        cases hc : col (m₁ + delta) with
        | blue =>
          rw [hstep.1 hc]
          exact ihd
        | red =>
          exact ihd.trans (hstep.2 hc).1.to_reflTransGen
    let nextRed : ℕ → ℕ := fun N => Classical.choose (htr.2 N)
    have hnextRed_spec : ∀ N, nextRed N ≥ N ∧ col (nextRed N) = .red :=
      fun N => Classical.choose_spec (htr.2 N)
    let rIdx : ℕ → ℕ := Nat.rec (nextRed 0) (fun _ prev => nextRed (prev + 1))
    have hrIdx_red : ∀ n, col (rIdx n) = .red := by
      intro n
      cases n with
      | zero => exact (hnextRed_spec 0).2
      | succ n => exact (hnextRed_spec (rIdx n + 1)).2
    have hrIdx_le : ∀ n, rIdx n + 1 ≤ rIdx (n + 1) :=
      fun n => (hnextRed_spec (rIdx n + 1)).1
    let v : ℕ → Term := fun n => (seq (k₀ + rIdx n)).valAt (pos (rIdx n))
    have hv0_kr : KripkeRed d .nat (v 0) := ((hval_step (rIdx 0)).2 (hrIdx_red 0)).2
    have hacc_tg : Acc (fun y z => Relation.TransGen StepOrSucc z y) (v 0) :=
      acc_transGen_flip hv0_kr.acc_stepOrSucc
    have hchain : ∀ n, Relation.TransGen StepOrSucc (v n) (v (n + 1)) := by
      intro n
      have h1 := ((hval_step (rIdx n)).2 (hrIdx_red n)).1
      have h2 := hval_rtc (rIdx n + 1) (rIdx (n + 1)) (hrIdx_le n)
      change Relation.TransGen StepOrSucc
        ((seq (k₀ + rIdx n)).valAt (pos (rIdx n)))
        ((seq (k₀ + rIdx (n + 1))).valAt (pos (rIdx (n + 1))))
      generalize hw : (seq (k₀ + rIdx (n + 1))).valAt (pos (rIdx (n + 1))) = w at h2 ⊢
      clear hw
      induction h2 with
      | refl => exact h1
      | tail _ hst ih2 => exact .tail ih2 hst
    exact acc_no_inf_chain_tg hacc_tg v rfl hchain

/-! ### Theorem 2.1: `cond`-Convergence and Strong Convergence of `GTC` (`thr:main-2`) -/

/-- Every term in `GTC` satisfies `CC d t` for all `d : ℕ`. -/
theorem forall_cc_of_inGTC {t : Term} (ht : InGTC t) : ∀ d : ℕ, CC d t := by
  obtain ⟨Γ, A, P, _, hterm, _⟩ := ht
  intro d
  have hkr := fundamental_lemma d P Term.var
    (List.replicate P.ty.argTypes.length (Term.var 0))
    (fun v C _ => KripkeRed.var d C v)
    (forall₂_kripkeRed_var d P.ty.argTypes)
  rw [Term.simulSubst_var_id, hterm] at hkr
  exact hkr.cc.of_applyList_left

/-- **Theorem 2.1 (`thr:main` part 1 / `thr:main-2`)**: every transfinite reduction out of a term
`t ∈ GTC` (of arbitrary ordinal length `α : Ordinal.{u}`) is `cond`-convergent. -/
theorem cond_convergent_of_inGTC {t : Term} (ht : InGTC t) {α : Ordinal.{u}}
    (R : TransfReduction α) (h0 : 0 < α) (hstart : R.term 0 h0 = t) :
    IsCondConvergent R :=
  isCondConvergent_of_forall_cc R h0 (hstart ▸ forall_cc_of_inGTC ht)

/-- **Theorem 2.1 (`thr:main` part 1 / `thr:main-2`)**: every transfinite reduction out of a term
`t ∈ GTC` is `cond`-convergent and, consequently, strongly convergent. -/
theorem strong_convergence_of_inGTC {t : Term} (ht : InGTC t) {α : Ordinal.{u}}
    (R : TransfReduction α) (h0 : 0 < α) (hstart : R.term 0 h0 = t) :
    IsCondConvergent R ∧ IsStronglyConvergent R :=
  have hcc := cond_convergent_of_inGTC ht R h0 hstart
  ⟨hcc, isCondConvergent_imp_isStronglyConvergent hcc⟩

/-! ### Theorem 2.2: Minimum-`cond`-Depth Reductions (`thr:main-3`) -/

private lemma transfReduction_reducesStar_nat {α : Ordinal.{u}} (R : TransfReduction α)
    (h0 : 0 < α) :
    ∀ (n : ℕ) (hn : (n : Ordinal.{u}) < α),
      ReducesStar (R.term 0 h0) (R.term (n : Ordinal.{u}) hn) := by
  intro n
  induction n with
  | zero => intro _; exact .refl
  | succ n ih =>
    intro hn1
    have hn1' : (n : Ordinal.{u}) + 1 < α := by rwa [← Nat.cast_succ]
    have hn : (n : Ordinal.{u}) < α := lt_trans ord_lt_add_one hn1'
    have hstep : Reduces (R.term (n : Ordinal.{u}) hn)
        (R.term ((n + 1 : ℕ) : Ordinal.{u}) hn1) := by
      refine ⟨R.pos (n : Ordinal.{u}) hn1', ?_⟩
      simpa only [Nat.cast_succ] using R.step (n : Ordinal.{u}) hn1'
    exact .tail (ih hn) hstep

/-- **Theorem 2.2a (`thr:main` part 2 / `thr:main-3`)**: every minimum-`cond`-depth reduction out
of `t ∈ GTC` has ordinal length at most `ω + 1` (i.e., takes at most `ω` reduction steps). -/
theorem min_cond_depth_le_omega {t : Term} (ht : InGTC t) {α : Ordinal.{u}}
    (R : TransfReduction α) (h0 : 0 < α) (hstart : R.term 0 h0 = t)
    (hmin : R.IsMinCondDepth) :
    α ≤ Ordinal.omega0.{u} + 1 := by
  refine Classical.byContradiction (fun hnot => ?_)
  have hlt : Ordinal.omega0.{u} + 1 < α := lt_of_not_ge hnot
  have hω_lt : Ordinal.omega0.{u} < α := lt_trans ord_lt_add_one hlt
  have hcc := cond_convergent_of_inGTC ht R h0 hstart
  let p := R.pos Ordinal.omega0.{u} hlt
  let d := (R.term Ordinal.omega0.{u} hω_lt).condDepth p
  have hred_ω : ReducesAt (R.term Ordinal.omega0.{u} hω_lt) p
      (R.term (Ordinal.omega0.{u} + 1) hlt) :=
    R.step Ordinal.omega0.{u} hlt
  obtain ⟨β₁, hβ₁, hge₁⟩ := isCondConvergent_iff.1 hcc Ordinal.omega0.{u}
    Ordinal.isSuccLimit_omega0 hω_lt.le (d + 1)
  have htend := Term.tendsto_iff_eventually_trunc_eq.1
    (R.limit Ordinal.omega0.{u} Ordinal.isSuccLimit_omega0 hω_lt) (p.length + 2)
  have : Nonempty (Set.Iio (Ordinal.omega0.{u})) :=
    ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
  obtain ⟨⟨β₂, hβ₂⟩, hge₂⟩ := Filter.eventually_atTop.1 htend
  let γ := max β₁ β₂
  have hγ : γ < Ordinal.omega0.{u} := max_lt hβ₁ hβ₂
  have htr : (R.term γ (lt_trans hγ hω_lt)).trunc (p.length + 2) =
      (R.term Ordinal.omega0.{u} hω_lt).trunc (p.length + 2) :=
    hge₂ ⟨γ, hγ⟩ (Subtype.mk_le_mk.2 (le_max_right β₁ β₂))
  obtain ⟨u', hu', hcd_eq⟩ := hred_ω.exists_of_trunc_eq htr.symm
  have hcd_ge := hge₁ γ hγ (le_max_left β₁ β₂)
  have hcd_le := (hmin γ (lt_trans (ord_add_one_lt_of_isSuccLimit
    Ordinal.isSuccLimit_omega0 hγ) hω_lt)).2 p ⟨u', hu'⟩
  omega

/-- **Theorem 2.2b (`thr:main` part 2 / `thr:main-3`)**: any minimum-`cond`-depth reduction out
of `t ∈ GTC` of length `α ≥ ω` converges at `ω` to a normal form `lim`. -/
theorem min_cond_depth_limit_isNormalForm {t : Term} (ht : InGTC t) {α : Ordinal.{u}}
    (R : TransfReduction α) (h0 : 0 < α) (hstart : R.term 0 h0 = t)
    (hmin : R.IsMinCondDepth) (hω : Ordinal.omega0.{u} ≤ α) :
    ∃ lim : Term,
      Filter.Tendsto
        (fun γ : Set.Iio (Ordinal.omega0.{u}) => R.term γ.1 (lt_of_lt_of_le γ.2 hω))
        Filter.atTop (nhds lim) ∧
      IsNormalForm lim := by
  have ⟨hcc, hsc⟩ := strong_convergence_of_inGTC ht R h0 hstart
  obtain ⟨⟨lim, htend⟩, _⟩ := hsc Ordinal.omega0.{u} Ordinal.isSuccLimit_omega0 hω
  refine ⟨lim, htend, ?_⟩
  rintro ⟨w, p, hred_lim⟩
  let d := lim.condDepth p
  obtain ⟨β₁, hβ₁, hge₁⟩ := isCondConvergent_iff.1 hcc Ordinal.omega0.{u}
    Ordinal.isSuccLimit_omega0 hω (d + 1)
  have htend_tr := Term.tendsto_iff_eventually_trunc_eq.1 htend (p.length + 2)
  have : Nonempty (Set.Iio (Ordinal.omega0.{u})) :=
    ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
  obtain ⟨⟨β₂, hβ₂⟩, hge₂⟩ := Filter.eventually_atTop.1 htend_tr
  let γ := max β₁ β₂
  have hγ : γ < Ordinal.omega0.{u} := max_lt hβ₁ hβ₂
  have htr : (R.term γ (lt_of_lt_of_le hγ hω)).trunc (p.length + 2) = lim.trunc (p.length + 2) :=
    hge₂ ⟨γ, hγ⟩ (Subtype.mk_le_mk.2 (le_max_right β₁ β₂))
  obtain ⟨u', hu', hcd_eq⟩ := hred_lim.exists_of_trunc_eq htr.symm
  have hcd_ge := hge₁ γ hγ (le_max_left β₁ β₂)
  have hcd_le := (hmin γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit
    Ordinal.isSuccLimit_omega0 hγ) hω)).2 p ⟨u', hu'⟩
  omega

/-- If a minimum-`cond`-depth reduction out of `t ∈ GTC` reaches index `ω` (`ω < α`), then
`R.term ω` is in normal form. -/
theorem min_cond_depth_term_omega_isNormalForm {t : Term} (ht : InGTC t) {α : Ordinal.{u}}
    (R : TransfReduction α) (h0 : 0 < α) (hstart : R.term 0 h0 = t)
    (hmin : R.IsMinCondDepth) (hω : Ordinal.omega0.{u} < α) :
    IsNormalForm (R.term Ordinal.omega0.{u} hω) := by
  obtain ⟨lim, htend, hnf⟩ := min_cond_depth_limit_isNormalForm ht R h0 hstart hmin hω.le
  have : Nonempty (Set.Iio (Ordinal.omega0.{u})) := ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
  have hlim_eq : lim = R.term Ordinal.omega0.{u} hω := by
    apply Term.ext_trunc
    intro n
    have h1 := Term.tendsto_iff_eventually_trunc_eq.1 htend n
    have h2 := Term.tendsto_iff_eventually_trunc_eq.1
      (R.limit Ordinal.omega0.{u} Ordinal.isSuccLimit_omega0 hω) n
    obtain ⟨γ, hge⟩ := Filter.eventually_atTop.1 (h1.and h2)
    exact (hge γ le_rfl).1.symm.trans (hge γ le_rfl).2
  rwa [← hlim_eq]

/-- **Theorem 2.2c (`thr:main` part 2 / `thr:main-3`, existence)**: every term `t ∈ GTC` admits a
minimum-`cond`-depth reduction of length `α ≤ ω + 1` terminating in a normal form (either in
finitely many steps or at limit `ω`). -/
theorem exists_min_cond_depth_normalForm {t : Term} (ht : InGTC t) :
    ∃ (α : Ordinal.{0}) (R : TransfReduction α) (h0 : 0 < α),
      R.term 0 h0 = t ∧ R.IsMinCondDepth ∧ α ≤ Ordinal.omega0.{0} + 1 ∧
      ∃ β : Ordinal.{0}, ∃ hβ : β < α, α = β + 1 ∧ IsNormalForm (R.term β hβ) := by
  classical
  have hstep_min : ∀ u : Term, ¬ IsNormalForm u →
      ∃ p u', ReducesAt u p u' ∧ IsMinCondDepthRedex u p := by
    intro u hnot
    have hex_d : ∃ d : ℕ, ∃ p, IsRedexPos u p ∧ u.condDepth p = d := by
      have hex : ∃ w, Reduces u w := Classical.byContradiction (fun h => hnot h)
      obtain ⟨w, p, hp⟩ := hex
      exact ⟨u.condDepth p, p, ⟨w, hp⟩, rfl⟩
    let d := Nat.find hex_d
    obtain ⟨p, ⟨u', hu'⟩, hcd⟩ := Nat.find_spec hex_d
    refine ⟨p, u', hu', ⟨u', hu'⟩, fun q hq => ?_⟩
    rw [hcd]
    exact Nat.find_min' hex_d ⟨q, hq, rfl⟩
  let nextOpt : Term → Option (Pos × Term) := fun u =>
    if h : IsNormalForm u then none
    else
      let p := Classical.choose (hstep_min u h)
      let u' := Classical.choose (Classical.choose_spec (hstep_min u h))
      some (p, u')
  let seq : ℕ → Term :=
    Nat.rec t (fun _ prev =>
      match nextOpt prev with
      | none => prev
      | some (_, u') => u')
  by_cases hfin : ∃ n : ℕ, IsNormalForm (seq n)
  · let N := Nat.find hfin
    have hN_nf : IsNormalForm (seq N) := Nat.find_spec hfin
    have hlt_not_nf : ∀ k < N, ¬ IsNormalForm (seq k) := fun k hk => Nat.find_min hfin hk
    let toNat : ∀ β : Ordinal.{0}, β < (N + 1 : Ordinal.{0}) → ℕ := fun β hβ =>
      Classical.choose (Ordinal.lt_omega0.1 (lt_trans hβ (by
        rw [← Nat.cast_succ]; exact Ordinal.natCast_lt_omega0 (N + 1))))
    have htoNat : ∀ β (hβ : β < (N + 1 : Ordinal.{0})), β = (toNat β hβ : Ordinal.{0}) :=
      fun β hβ => Classical.choose_spec (Ordinal.lt_omega0.1 (lt_trans hβ (by
        rw [← Nat.cast_succ]; exact Ordinal.natCast_lt_omega0 (N + 1))))
    have htoNat_lt : ∀ β (hβ : β + 1 < (N + 1 : Ordinal.{0})),
        toNat β (lt_trans ord_lt_add_one hβ) < N := by
      intro β hβ
      have hEq := htoNat β (lt_trans ord_lt_add_one hβ)
      have h1 : ((toNat β (lt_trans ord_lt_add_one hβ) + 1 : ℕ) : Ordinal.{0}) <
          ((N + 1 : ℕ) : Ordinal.{0}) := by
        rw [Nat.cast_succ, Nat.cast_succ, ← hEq]; exact hβ
      exact Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 h1)
    have htoNat_succ : ∀ β (hβ : β + 1 < (N + 1 : Ordinal.{0})),
        toNat (β + 1) hβ = toNat β (lt_trans ord_lt_add_one hβ) + 1 := by
      intro β hβ
      have h1 := htoNat (β + 1) hβ
      have h2 := htoNat β (lt_trans ord_lt_add_one hβ)
      have h3 : ((toNat β (lt_trans ord_lt_add_one hβ) + 1 : ℕ) : Ordinal.{0}) =
          (toNat (β + 1) hβ : Ordinal.{0}) := by
        rw [Nat.cast_succ, ← h2]; exact h1
      exact Nat.cast_injective h3.symm
    let posOf : ∀ k, k < N → Pos := fun k hk =>
      Classical.choose (hstep_min (seq k) (hlt_not_nf k hk))
    have hstep_seq : ∀ k (hk : k < N),
        ReducesAt (seq k) (posOf k hk) (seq (k + 1)) ∧
          IsMinCondDepthRedex (seq k) (posOf k hk) := by
      intro k hk
      have hnot := hlt_not_nf k hk
      have hspec := Classical.choose_spec (Classical.choose_spec (hstep_min (seq k) hnot))
      have hnext_eq : seq (k + 1) =
          Classical.choose (Classical.choose_spec (hstep_min (seq k) hnot)) := by
        change (match nextOpt (seq k) with | none => seq k | some (_, u') => u') = _
        simp only [nextOpt, hnot, ↓reduceDIte]
      rw [hnext_eq]
      exact hspec
    let R : TransfReduction ((N : Ordinal.{0}) + 1) :=
      { term := fun β hβ => seq (toNat β hβ)
        pos := fun β hβ => posOf (toNat β (lt_trans ord_lt_add_one hβ)) (htoNat_lt β hβ)
        step := fun β hβ => by
          rw [htoNat_succ β hβ]
          exact (hstep_seq _ (htoNat_lt β hβ)).1
        limit := fun lam hlim hlam => by
          have h1 := Ordinal.omega0_le_of_isSuccLimit hlim
          have h2 : ((N : Ordinal.{0}) + 1) < Ordinal.omega0.{0} := by
            rw [← Nat.cast_succ]; exact Ordinal.natCast_lt_omega0 (N + 1)
          exact (not_lt_of_ge h1 (lt_trans hlam h2)).elim }
    have h0 : (0 : Ordinal.{0}) < (N : Ordinal.{0}) + 1 := by
      rw [← Nat.cast_succ, ← Nat.cast_zero]; exact Nat.cast_lt.2 (Nat.succ_pos N)
    have hstart : R.term 0 h0 = t := by
      have hz : toNat 0 h0 = 0 := by
        have hEq := htoNat 0 h0
        exact Nat.cast_eq_zero.1 hEq.symm
      change seq (toNat 0 h0) = t
      rw [hz]; rfl
    refine ⟨(N : Ordinal.{0}) + 1, R, h0, hstart,
      fun β hβ => (hstep_seq _ (htoNat_lt β hβ)).2,
      le_trans (by rw [← Nat.cast_succ]; exact (Ordinal.natCast_lt_omega0 (N + 1)).le)
        ord_lt_add_one.le,
      (N : Ordinal.{0}), ord_lt_add_one, rfl, ?_⟩
    have hN_eq : toNat (N : Ordinal.{0}) ord_lt_add_one = N :=
      Nat.cast_injective (htoNat (N : Ordinal.{0}) ord_lt_add_one).symm
    change IsNormalForm (seq (toNat (N : Ordinal.{0}) ord_lt_add_one))
    rwa [hN_eq]
  · have hfin' : ∀ n : ℕ, ¬ IsNormalForm (seq n) := fun n hn => hfin ⟨n, hn⟩
    let toNat : ∀ β : Ordinal.{0}, β < Ordinal.omega0.{0} → ℕ :=
      fun β hβ => Classical.choose (Ordinal.lt_omega0.1 hβ)
    have htoNat : ∀ β (hβ : β < Ordinal.omega0.{0}), β = (toNat β hβ : Ordinal.{0}) :=
      fun β hβ => Classical.choose_spec (Ordinal.lt_omega0.1 hβ)
    have htoNat_succ : ∀ β (hβ : β + 1 < Ordinal.omega0.{0}),
        toNat (β + 1) hβ = toNat β (lt_trans ord_lt_add_one hβ) + 1 := by
      intro β hβ
      have h1 := htoNat (β + 1) hβ
      have h2 := htoNat β (lt_trans ord_lt_add_one hβ)
      have h3 : ((toNat β (lt_trans ord_lt_add_one hβ) + 1 : ℕ) : Ordinal.{0}) =
          (toNat (β + 1) hβ : Ordinal.{0}) := by
        rw [Nat.cast_succ, ← h2]; exact h1
      exact Nat.cast_injective h3.symm
    let posOf : ℕ → Pos := fun k => Classical.choose (hstep_min (seq k) (hfin' k))
    have hstep_seq : ∀ k,
        ReducesAt (seq k) (posOf k) (seq (k + 1)) ∧ IsMinCondDepthRedex (seq k) (posOf k) := by
      intro k
      have hnot := hfin' k
      have hspec := Classical.choose_spec (Classical.choose_spec (hstep_min (seq k) hnot))
      have hnext_eq : seq (k + 1) =
          Classical.choose (Classical.choose_spec (hstep_min (seq k) hnot)) := by
        change (match nextOpt (seq k) with | none => seq k | some (_, u') => u') = _
        simp only [nextOpt, hnot, ↓reduceDIte]
      rw [hnext_eq]
      exact hspec
    let Rω : TransfReduction Ordinal.omega0.{0} :=
      { term := fun β hβ => seq (toNat β hβ)
        pos := fun β hβ => posOf (toNat β (lt_trans ord_lt_add_one hβ))
        step := fun β hβ => by rw [htoNat_succ β hβ]; exact (hstep_seq _).1
        limit := fun lam hlim hlam =>
          (not_lt_of_ge (Ordinal.omega0_le_of_isSuccLimit hlim) hlam).elim }
    have h0ω : (0 : Ordinal.{0}) < Ordinal.omega0.{0} := Ordinal.isSuccLimit_omega0.bot_lt
    have hstartω : Rω.term 0 h0ω = t := by
      have hz : toNat 0 h0ω = 0 :=
        Nat.cast_eq_zero.1 (htoNat 0 h0ω).symm
      change seq (toNat 0 h0ω) = t
      rw [hz]; rfl
    have hminω : Rω.IsMinCondDepth := fun β hβ => (hstep_seq _).2
    obtain ⟨lim, htend, hnf⟩ := min_cond_depth_limit_isNormalForm ht Rω h0ω hstartω hminω le_rfl
    let R : TransfReduction (Ordinal.omega0.{0} + 1) :=
      { term := fun β hβ =>
          if hlt : β < Ordinal.omega0.{0} then Rω.term β hlt else lim
        pos := fun β hβ =>
          have hlt : β + 1 < Ordinal.omega0.{0} := by
            have hle : β + 1 ≤ Ordinal.omega0.{0} := by
              have hlt' : β + 1 < Order.succ Ordinal.omega0.{0} := by
                rwa [Order.succ_eq_add_one]
              exact Order.le_of_lt_succ hlt'
            rcases lt_or_eq_of_le hle with h | hEq
            · exact h
            · exfalso
              have hlim := Ordinal.isSuccLimit_omega0.{0}
              rw [← hEq, ← Order.succ_eq_add_one] at hlim
              exact (hlim.isMax.not_lt (Order.lt_succ β))
          Rω.pos β hlt
        step := fun β hβ => by
          have hlt : β + 1 < Ordinal.omega0.{0} := by
            have hle : β + 1 ≤ Ordinal.omega0.{0} := by
              have hlt' : β + 1 < Order.succ Ordinal.omega0.{0} := by
                rwa [Order.succ_eq_add_one]
              exact Order.le_of_lt_succ hlt'
            rcases lt_or_eq_of_le hle with h | hEq
            · exact h
            · exfalso
              have hlim := Ordinal.isSuccLimit_omega0.{0}
              rw [← hEq, ← Order.succ_eq_add_one] at hlim
              exact (hlim.isMax.not_lt (Order.lt_succ β))
          have hlt' : β < Ordinal.omega0.{0} := lt_trans ord_lt_add_one hlt
          simp only [hlt', hlt, ↓reduceDIte]
          exact Rω.step β hlt
        limit := fun lam hlim hlam => by
          have hlam_eq : lam = Ordinal.omega0.{0} := by
            have hle : lam ≤ Ordinal.omega0.{0} := by
              have hlt' : lam < Order.succ Ordinal.omega0.{0} := by
                rwa [Order.succ_eq_add_one]
              exact Order.le_of_lt_succ hlt'
            exact le_antisymm hle (Ordinal.omega0_le_of_isSuccLimit hlim)
          subst hlam_eq
          have hfn : (fun γ : Set.Iio Ordinal.omega0.{0} =>
              if hlt : γ.1 < Ordinal.omega0.{0} then Rω.term γ.1 hlt else lim) =
              (fun γ : Set.Iio Ordinal.omega0.{0} => Rω.term γ.1 γ.2) := by
            funext γ
            have hγ : γ.1 < Ordinal.omega0.{0} := γ.2
            simp only [hγ, ↓reduceDIte]
          simp only [lt_irrefl, ↓reduceDIte, hfn]
          exact htend }
    have h0 : (0 : Ordinal.{0}) < Ordinal.omega0.{0} + 1 := lt_trans h0ω ord_lt_add_one
    refine ⟨Ordinal.omega0.{0} + 1, R, h0, ?_, ?_, le_rfl,
      Ordinal.omega0.{0}, ord_lt_add_one, rfl, ?_⟩
    · change (if hlt : (0 : Ordinal.{0}) < Ordinal.omega0.{0} then Rω.term 0 hlt else lim) = t
      simp [h0ω, hstartω]
    · intro β hβ
      have hlt : β + 1 < Ordinal.omega0.{0} := by
        have hle : β + 1 ≤ Ordinal.omega0.{0} := by
          have hlt' : β + 1 < Order.succ Ordinal.omega0.{0} := by
            rwa [Order.succ_eq_add_one]
          exact Order.le_of_lt_succ hlt'
        rcases lt_or_eq_of_le hle with h | hEq
        · exact h
        · exfalso
          have hlim := Ordinal.isSuccLimit_omega0.{0}
          rw [← hEq, ← Order.succ_eq_add_one] at hlim
          exact (hlim.isMax.not_lt (Order.lt_succ β))
      have hlt' : β < Ordinal.omega0.{0} := lt_trans ord_lt_add_one hlt
      change IsMinCondDepthRedex (if h : β < Ordinal.omega0.{0} then Rω.term β h else lim)
        (Rω.pos β hlt)
      simp only [hlt', ↓reduceDIte]
      exact hminω β hlt
    · change IsNormalForm (if hlt : Ordinal.omega0.{0} < Ordinal.omega0.{0} then _ else lim)
      simp only [lt_irrefl, ↓reduceDIte]
      exact hnf

/-- **Theorem 2.2d (`thr:main` part 2 / `thr:main-3`, closed `N`-terms)**: if `[] ⊢ t : N` is
provable in `GTC`, then every minimum-`cond`-depth reduction out of `t` is strictly finite
(`α < ω`). -/
theorem closed_nat_min_cond_depth_finite {t : Term} (hp : Provable Ctx.empty t .nat)
    {α : Ordinal.{u}} (R : TransfReduction α) (h0 : 0 < α) (hstart : R.term 0 h0 = t)
    (hmin : R.IsMinCondDepth) :
    α < Ordinal.omega0.{u} := by
  refine Classical.byContradiction (fun hnot => ?_)
  have hω : Ordinal.omega0.{u} ≤ α := le_of_not_gt hnot
  have ht : InGTC t := ⟨Ctx.empty, .nat, hp⟩
  have hcc := cond_convergent_of_inGTC ht R h0 hstart
  obtain ⟨β, hβ, hge⟩ := isCondConvergent_iff.1 hcc Ordinal.omega0.{u}
    Ordinal.isSuccLimit_omega0 hω 1
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hβ
  have hβ_lt : (n : Ordinal.{u}) < α := lt_of_lt_of_le hβ hω
  have hβ1_lt : (n : Ordinal.{u}) + 1 < α :=
    lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit Ordinal.isSuccLimit_omega0 hβ) hω
  have hstar : ReducesStar t (R.term (n : Ordinal.{u}) hβ_lt) := by
    rw [← hstart]
    exact transfReduction_reducesStar_nat R h0 n hβ_lt
  obtain ⟨Pn, hctxn, htermn, htyn⟩ := subject_reduction_star hp hstar
  have hcd_ge : 1 ≤ (R.term (n : Ordinal.{u}) hβ_lt).condDepth (R.pos (n : Ordinal.{u}) hβ1_lt) :=
    hge (n : Ordinal.{u}) hβ le_rfl
  have hno0 : ∀ p t', ReducesAt Pn.term p t' → Pn.term.condDepth p ≠ 0 := by
    intro p t' hr hcd
    rw [htermn] at hr hcd
    have hle := (hmin (n : Ordinal.{u}) hβ1_lt).2 p ⟨t', hr⟩
    omega
  obtain ⟨m, hm⟩ := (closed_nat_no_depth0_redex_is_numeral Pn hctxn hno0).2 htyn
  rw [htermn] at hm
  have hstep := R.step (n : Ordinal.{u}) hβ1_lt
  rw [hm] at hstep
  exact numeral_isNormalForm m ⟨_, _, hstep⟩

/-- **Theorem 2.2e (`thr:main` part 2 / `thr:main-3`, closed `N`-terms)**: if `[] ⊢ t : N` is
provable in `GTC`, then every minimum-`cond`-depth reduction out of `t` has finite length
`α = n + 1`, and if its final term is in normal form then it is a numeral `succ^m(0)`. -/
theorem closed_nat_min_cond_depth_numeral {t : Term} (hp : Provable Ctx.empty t .nat)
    {α : Ordinal.{u}} (R : TransfReduction α) (h0 : 0 < α) (hstart : R.term 0 h0 = t)
    (hmin : R.IsMinCondDepth) :
    ∃ n : ℕ, ∃ (hn : (n : Ordinal.{u}) < α),
      α = (n : Ordinal.{u}) + 1 ∧
      (IsNormalForm (R.term (n : Ordinal.{u}) hn) →
        ∃ m : ℕ, R.term (n : Ordinal.{u}) hn = Term.numeral m) := by
  have hlt := closed_nat_min_cond_depth_finite hp R h0 hstart hmin
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hlt
  cases k with
  | zero => simp at h0
  | succ n =>
    have hn : (n : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by
      rw [Nat.cast_succ]; exact ord_lt_add_one
    refine ⟨n, hn, Nat.cast_succ n, fun hnf => ?_⟩
    have hstar : ReducesStar t (R.term (n : Ordinal.{u}) hn) := by
      rw [← hstart]
      exact transfReduction_reducesStar_nat R h0 n hn
    obtain ⟨Pn, hctxn, htermn, htyn⟩ := subject_reduction_star hp hstar
    have hno0 : ∀ p t', ReducesAt Pn.term p t' → Pn.term.condDepth p ≠ 0 := by
      intro p t' hr _
      rw [htermn] at hr
      exact hnf ⟨t', p, hr⟩
    obtain ⟨m, hm⟩ := (closed_nat_no_depth0_redex_is_numeral Pn hctxn hno0).2 htyn
    exact ⟨m, htermn.symm.trans hm⟩

/-- Every closed `N`-typed `GTC` term terminates via a finite minimum-`cond`-depth reduction in a
numeral `succ^m(0)`. -/
theorem exists_closed_nat_min_cond_depth_numeral {t : Term} (hp : Provable Ctx.empty t .nat) :
    ∃ (n m : ℕ) (R : TransfReduction ((n : Ordinal.{0}) + 1))
      (h0 : (0 : Ordinal.{0}) < (n : Ordinal.{0}) + 1),
      R.term 0 h0 = t ∧ R.IsMinCondDepth ∧
      R.term (n : Ordinal.{0}) ord_lt_add_one = Term.numeral m := by
  obtain ⟨α, R, h0, hstart, hmin, _, β, hβ, hα, hnf⟩ :=
    exists_min_cond_depth_normalForm ⟨Ctx.empty, .nat, hp⟩
  obtain ⟨n, hn, hα_eq, hnum⟩ := closed_nat_min_cond_depth_numeral hp R h0 hstart hmin
  have hβ_eq : β = (n : Ordinal.{0}) := by
    have h1 : Order.succ β = Order.succ (n : Ordinal.{0}) := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one, ← hα, hα_eq]
    exact Order.succ_injective h1
  subst hβ_eq
  obtain ⟨m, hm⟩ := hnum hnf
  subst hα_eq
  exact ⟨n, m, R, h0, hstart, hmin, hm⟩

/-! ### Intended-Domain Instantiations on Figure 2 (`sumTerm`) -/

private theorem provable_numeral (n : ℕ) : Provable Ctx.empty (Term.numeral n) .nat := by
  induction n with
  | zero =>
    rw [Term.numeral_zero]
    exact ⟨Proof.mkZero Ctx.empty, Proof.ctx_mkZero _, Proof.term_mkZero _, Proof.ty_mkZero _⟩
  | succ n ih =>
    obtain ⟨P, hctx, hterm, hty⟩ := ih
    rw [Term.numeral_succ]
    exact ⟨Proof.mkSucc Ctx.empty (Term.numeral n) P hctx hterm hty,
      Proof.ctx_mkSucc .., Proof.term_mkSucc .., Proof.ty_mkSucc ..⟩

/-- Intended-domain instantiation of Theorem 2.1 on Figure 2's `sumTerm`: every transfinite
reduction sequence out of `sumTerm` is `cond`-convergent and strongly convergent. -/
theorem sumTerm_strong_convergence {α : Ordinal.{u}} (R : TransfReduction α)
    (h0 : 0 < α) (hstart : R.term 0 h0 = sumTerm) :
    IsCondConvergent R ∧ IsStronglyConvergent R :=
  strong_convergence_of_inGTC sumTerm_inGTC R h0 hstart

/-- `[] ⊢ sumTerm 2 3 : N` is provable in `GTC`. -/
theorem sumTerm_two_three_provable :
    Provable Ctx.empty (Term.app (Term.app sumTerm (Term.numeral 2)) (Term.numeral 3)) .nat := by
  have hsum : Provable Ctx.empty sumTerm (.arrow .nat (.arrow .nat .nat)) :=
    ⟨sumProof, sumProof_judgement.1, sumProof_judgement.2.1, sumProof_judgement.2.2⟩
  exact Provable.mkApp (Provable.mkApp hsum (provable_numeral 2)) (provable_numeral 3)

/-- Intended-domain instantiation of Theorem 2.2 on `sumTerm 2 3`: every minimum-`cond`-depth
reduction out of `sumTerm 2 3` is strictly finite and terminates in a numeral (and `sumTerm 2 3`
reduces to `5`). -/
theorem sumTerm_two_three_min_cond_depth_finite {α : Ordinal.{u}} (R : TransfReduction α)
    (h0 : 0 < α)
    (hstart : R.term 0 h0 = Term.app (Term.app sumTerm (Term.numeral 2)) (Term.numeral 3))
    (hmin : R.IsMinCondDepth) :
    α < Ordinal.omega0.{u} ∧
      ReducesStar (Term.app (Term.app sumTerm (Term.numeral 2)) (Term.numeral 3))
        (Term.numeral 5) :=
  ⟨closed_nat_min_cond_depth_finite sumTerm_two_three_provable R h0 hstart hmin,
   sumTerm_eval_numeral 2 3⟩

end

end Papers.arxiv_2606_23573
