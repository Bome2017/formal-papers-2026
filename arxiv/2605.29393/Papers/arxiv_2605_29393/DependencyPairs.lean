module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Unifying
   Semantic Path Order and Weighted Path Order", arXiv:2605.29393,
   https://arxiv.org/abs/2605.29393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29393.Defs

/-!
# Dependency Pairs and Reduction-Pair Termination Soundness (Section 3)

This module formalizes the dependency pair method (Arts and Giesl 2000; Dershowitz 2004) referenced
in Section 3 (`sec:rp`) and applied in Example `ex:spo` of Saito and Hirokawa, *Unifying Semantic
Path Order and Weighted Path Order* (`arXiv:2605.29393`).

## Main definitions

- `markedLanguage`: extends a signature `L` with marked (tuple) function symbols `f^#`.
- `unmarkTerm`, `markRoot`: embed `L`-terms into `markedLanguage L` as unmarked or root-marked
  terms.
- `Subterm`, `IsDefinedSymbol`, `IsStandardTRS`, `dependencyPairs`: subterms, defined symbols,
  standard TRS conditions, and the set `DP(R)` of dependency pairs.

## Main results

- `hasBoundedArity_markedLanguage`: bounded arity transfers to `markedLanguage L`.
- `terminating_of_dependencyPairs`: soundness of the dependency pair method — if `R` is a standard
  TRS and `(ge, gt)` is a reduction pair on `markedLanguage L` with `R ⊆ ge` and `DP(R) ⊆ gt`,
  then `R` is terminating.
-/

public section

namespace Papers.arxiv_2605_29393

open FirstOrder Language Relation

universe u v w

section DependencyPairs

variable {L : Language.{u, v}} {α : Type w}

/-- The marked signature `L^#` duplicating each `n`-ary function symbol `f` into an unmarked copy
`Sum.inl f` and a marked (tuple) copy `Sum.inr f`. -/
@[expose]
def markedLanguage (L : Language.{u, v}) : Language.{u, v} where
  Functions n := L.Functions n ⊕ L.Functions n
  Relations n := L.Relations n

/-- Function symbols of `markedLanguage L` are `L.Functions n ⊕ L.Functions n`. -/
@[simp]
theorem markedLanguage_functions (L : Language.{u, v}) (n : ℕ) :
    (markedLanguage L).Functions n = (L.Functions n ⊕ L.Functions n) := by rfl

/-- `markedLanguage L` inherits bounded arity from `L`. -/
theorem hasBoundedArity_markedLanguage (hL : HasBoundedArity L) :
    HasBoundedArity (markedLanguage L) := by
  obtain ⟨K, hK⟩ := hasBoundedArity_iff.mp hL
  refine hasBoundedArity_iff.mpr ⟨K, fun {n} f ↦ ?_⟩
  rw [markedLanguage_functions] at f
  rcases f with f | f
  · exact hK f
  · exact hK f

/-- Embeds an `L`-term into `(markedLanguage L).Term α` using unmarked function symbols. -/
def unmarkTerm : L.Term α → (markedLanguage L).Term α
  | .var x => .var x
  | .func f ts => .func (Sum.inl f) (fun i ↦ unmarkTerm (ts i))

/-- `unmarkTerm` on variables. -/
@[simp]
theorem unmarkTerm_var (x : α) :
    unmarkTerm (.var x : L.Term α) = (.var x : (markedLanguage L).Term α) := by rfl

/-- `unmarkTerm` on compound terms. -/
@[simp]
theorem unmarkTerm_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    unmarkTerm (.func f ts) = .func (L := markedLanguage L) (Sum.inl f)
      (fun i ↦ unmarkTerm (ts i)) := by rfl

/-- Marks the root symbol of a compound term `f(t_1, ..., t_n)` as `f^#(t_1, ..., t_n)`, leaving
variables unchanged. -/
def markRoot : L.Term α → (markedLanguage L).Term α
  | .var x => .var x
  | .func f ts => .func (Sum.inr f) (fun i ↦ unmarkTerm (ts i))

/-- `markRoot` on variables. -/
@[simp]
theorem markRoot_var (x : α) :
    markRoot (.var x : L.Term α) = (.var x : (markedLanguage L).Term α) := by rfl

/-- `markRoot` on compound terms. -/
@[simp]
theorem markRoot_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    markRoot (.func f ts) = .func (L := markedLanguage L) (Sum.inr f)
      (fun i ↦ unmarkTerm (ts i)) := by rfl

/-- `unmarkTerm` commutes with term substitution. -/
theorem unmarkTerm_subst (t : L.Term α) (σ : α → L.Term α) :
    unmarkTerm (t.subst σ) = (unmarkTerm t).subst (fun x ↦ unmarkTerm (σ x)) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.subst, unmarkTerm_func]
    congr 1
    funext i
    exact ih i

/-- `markRoot` commutes with substitution on compound terms. -/
theorem markRoot_subst_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (σ : α → L.Term α) :
    markRoot ((Term.func f ts).subst σ) =
      (markRoot (.func f ts)).subst (fun x ↦ unmarkTerm (σ x)) := by
  simp only [Term.subst, markRoot_func]
  congr 1
  funext i
  exact unmarkTerm_subst (ts i) σ

/-- Embeds a context over `L` into a context over `markedLanguage L`. -/
def unmarkContext : Context L α → Context (markedLanguage L) α
  | .hole => .hole
  | .func f ts i c => .func (Sum.inl f) (fun j ↦ unmarkTerm (ts j)) i (unmarkContext c)

/-- `unmarkTerm` commutes with context filling. -/
theorem unmarkTerm_fill (C : Context L α) (t : L.Term α) :
    unmarkTerm (C.fill t) = (unmarkContext C).fill (unmarkTerm t) := by
  induction C with
  | hole => simp only [Context.fill_hole, unmarkContext]
  | func f ts i c ih =>
    rw [Context.fill_func, unmarkTerm_func, unmarkContext]
    refine Eq.trans ?_ (Context.fill_func (L := markedLanguage L) (Sum.inl f)
      (fun j ↦ unmarkTerm (ts j)) i (unmarkContext c) (unmarkTerm t)).symm
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, ih]
    · simp only [Function.update_of_ne hji]

/-- Reflexive subterm relation: `Subterm t s` holds if `t = s` or `t` is a proper subterm of `s`. -/
def Subterm (t s : L.Term α) : Prop :=
  t = s ∨ ProperSubterm t s

/-- Characterization of `Subterm`. -/
theorem subterm_iff {t s : L.Term α} : Subterm t s ↔ t = s ∨ ProperSubterm t s := Iff.rfl

/-- `Subterm` is reflexive. -/
theorem Subterm.refl (t : L.Term α) : Subterm t t := Or.inl rfl

/-- `Subterm` is transitive. -/
theorem Subterm.trans {u t s : L.Term α} (h1 : Subterm u t) (h2 : Subterm t s) : Subterm u s := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (h1.trans h2)

/-- Every variable occurring in `s` yields a subterm `.var x` of `s`. -/
theorem subterm_var_of_hasVar {x : α} {s : L.Term α} (hx : HasVar x s) :
    Subterm (.var x) s := by
  cases s with
  | var y =>
    exact Or.inl (congrArg Term.var ((hasVar_var x y).mp hx))
  | func f ss =>
    exact Or.inr (properSubterm_var_of_hasVar_func f ss hx)

/-- Proper subterms are preserved by substitution. -/
theorem ProperSubterm.subst {t s : L.Term α} (h : ProperSubterm t s) (σ : α → L.Term α) :
    ProperSubterm (t.subst σ) (s.subst σ) := by
  induction h with
  | immediate f ts i =>
    exact .immediate f (fun j ↦ (ts j).subst σ) i
  | step f ts i _ ih =>
    exact .step f (fun j ↦ (ts j).subst σ) i ih

/-- Subterms are preserved by substitution. -/
theorem Subterm.subst {t s : L.Term α} (h : Subterm t s) (σ : α → L.Term α) :
    Subterm (t.subst σ) (s.subst σ) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (h.subst σ)

/-- Every proper subterm of a term is obtained by filling a non-empty context, so `SN` for
`RewriteStep R` passes down to proper subterms. -/
theorem sn_of_properSubterm {R : TRS L α} {s t : L.Term α}
    (hs : SN (RewriteStep R) s) (hsub : ProperSubterm t s) : SN (RewriteStep R) t := by
  have hctx : ∀ {a b : L.Term α}, ProperSubterm b a → ∃ C : Context L α, a = C.fill b := by
    intro a b hab
    induction hab with
    | immediate f ts i =>
      refine ⟨.func f ts i .hole, ?_⟩
      simp only [Context.fill_func, Context.fill_hole, Function.update_eq_self]
    | step f ts i _ ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨.func f ts i C, ?_⟩
      simp only [Context.fill_func, ← hC, Function.update_eq_self]
  obtain ⟨C, rfl⟩ := hctx hsub
  have hstep : ∀ u : L.Term α, SN (RewriteStep R) u →
      ∀ v : L.Term α, u = C.fill v → SN (RewriteStep R) v := by
    intro u hu
    induction hu with
    | intro u _ ihu =>
      rintro v rfl
      refine SN.intro fun v' hvv' ↦ ?_
      exact ihu (C.fill v') ((rewriteStep_closedUnderContext R).apply C hvv') v' rfl
  exact hstep (C.fill t) hs t rfl

/-- `SN` for `RewriteStep R` passes down to subterms. -/
theorem sn_of_subterm {R : TRS L α} {s t : L.Term α}
    (hs : SN (RewriteStep R) s) (hsub : Subterm t s) : SN (RewriteStep R) t := by
  rcases hsub with rfl | hsub
  · exact hs
  · exact sn_of_properSubterm hs hsub

/-- A function symbol `f` is *defined* in a TRS `R` if some rule `(l, r) ∈ R` has root symbol
`f`. -/
def IsDefinedSymbol (R : TRS L α) {n : ℕ} (f : L.Functions n) : Prop :=
  ∃ (ls : Fin n → L.Term α) (r : L.Term α), (.func f ls, r) ∈ R

/-- Characterization of `IsDefinedSymbol`. -/
theorem isDefinedSymbol_iff {R : TRS L α} {n : ℕ} {f : L.Functions n} :
    IsDefinedSymbol R f ↔ ∃ (ls : Fin n → L.Term α) (r : L.Term α), (.func f ls, r) ∈ R := Iff.rfl

/-- A TRS `R` is *standard* if every rule `(l, r) ∈ R` has a non-variable left-hand side and
every variable occurring in `r` also occurs in `l`. -/
structure IsStandardTRS (R : TRS L α) : Prop where
  /-- Every left-hand side is a compound term (not a variable). -/
  lhs_nonvar : ∀ ⦃l r : L.Term α⦄, (l, r) ∈ R →
    ∃ (n : ℕ) (f : L.Functions n) (ls : Fin n → L.Term α), l = .func f ls
  /-- Every variable on the right-hand side occurs on the left-hand side. -/
  var_subset : ∀ ⦃l r : L.Term α⦄, (l, r) ∈ R → ∀ x : α, HasVar x r → HasVar x l

/-- The set `DP(R)` of dependency pairs of a TRS `R` (Arts–Giesl 2000): pairs
`(l^#, u^#)` where `(l, r) ∈ R`, `u` is a subterm of `r` with a defined root symbol, and `u` is
not a proper subterm of `l`. -/
def dependencyPairs (R : TRS L α) : TRS (markedLanguage L) α :=
  { p | ∃ (l r u : L.Term α), (l, r) ∈ R ∧ Subterm u r ∧ ¬ ProperSubterm u l ∧
      (∃ (n : ℕ) (g : L.Functions n) (us : Fin n → L.Term α),
        u = .func g us ∧ IsDefinedSymbol R g) ∧
      p = (markRoot l, markRoot u) }

/-- Characterization of membership in `dependencyPairs R`. -/
theorem mem_dependencyPairs_iff {R : TRS L α} {p : (markedLanguage L).Term α ×
    (markedLanguage L).Term α} :
    p ∈ dependencyPairs R ↔
      ∃ (l r u : L.Term α), (l, r) ∈ R ∧ Subterm u r ∧ ¬ ProperSubterm u l ∧
        (∃ (n : ℕ) (g : L.Functions n) (us : Fin n → L.Term α),
          u = .func g us ∧ IsDefinedSymbol R g) ∧
        p = (markRoot l, markRoot u) := Iff.rfl

/-- Multi-step argument-wise rewriting accessibility on tuples of `SN` terms. -/
private theorem acc_argStep (R : TRS L α) (m : ℕ) :
    ∀ (ts : Fin m → L.Term α), (∀ i, SN (RewriteStep R) (ts i)) →
      Acc (fun ts' ts : Fin m → L.Term α ↦
        ∃ i : Fin m, RewriteStep R (ts i) (ts' i) ∧ ∀ j, j ≠ i → ts' j = ts j) ts := by
  induction m with
  | zero =>
    intro ts _
    refine Acc.intro ts fun ts' h ↦ ?_
    obtain ⟨i, _⟩ := h
    exact Fin.elim0 i
  | succ m ihm =>
    intro ts hsn
    have h0 : SN (RewriteStep R) (ts 0) := hsn 0
    have htail : ∀ (a : L.Term α), SN (RewriteStep R) a →
        ∀ (rest : Fin m → L.Term α), (∀ i : Fin m, SN (RewriteStep R) (rest i)) →
        Acc (fun rs' rs : Fin m → L.Term α ↦
          ∃ i : Fin m, RewriteStep R (rs i) (rs' i) ∧ ∀ j, j ≠ i → rs' j = rs j) rest →
        Acc (fun ts' ts : Fin (m + 1) → L.Term α ↦
          ∃ i : Fin (m + 1), RewriteStep R (ts i) (ts' i) ∧ ∀ j, j ≠ i → ts' j = ts j)
          (Fin.cons (α := fun _ ↦ L.Term α) a rest) := by
      intro a ha
      induction ha with
      | intro a _ iha =>
        intro rest hsn_rest hrest
        induction hrest with
        | intro rest _ ihrest =>
          refine Acc.intro (Fin.cons (α := fun _ ↦ L.Term α) a rest) fun ts' hstep ↦ ?_
          have hcons : ts' = Fin.cons (α := fun _ ↦ L.Term α) (ts' 0)
              (fun j : Fin m ↦ ts' j.succ) := by
            funext k
            refine Fin.cases rfl (fun _ ↦ rfl) k
          rw [hcons]
          rcases hstep with ⟨i, hi, hrestEq⟩
          refine Fin.cases ?_ ?_ i hi hrestEq
          · intro h0step hrestEq0
            have hrest' : (fun j : Fin m ↦ ts' j.succ) = rest := by
              funext j
              exact hrestEq0 j.succ (Fin.succ_ne_zero j)
            rw [hrest']
            exact iha (ts' 0) h0step rest hsn_rest (ihm rest hsn_rest)
          · intro i' hi' hrestEqi
            have h0eq : ts' 0 = a := hrestEqi 0 (Fin.succ_ne_zero i').symm
            rw [h0eq]
            refine ihrest (fun j : Fin m ↦ ts' j.succ)
              ⟨i', hi', fun j hj ↦ hrestEqi j.succ (fun h ↦ hj (Fin.succ_injective _ h))⟩
              (fun j ↦ ?_)
            by_cases hji : j = i'
            · subst hji
              exact (hsn_rest j).of_rel hi'
            · rw [hrestEqi j.succ (fun h ↦ hji (Fin.succ_injective _ h))]
              exact hsn_rest j
    have hcons_ts : ts = Fin.cons (α := fun _ ↦ L.Term α) (ts 0) (fun j : Fin m ↦ ts j.succ) := by
      funext k
      refine Fin.cases rfl (fun _ ↦ rfl) k
    rw [hcons_ts]
    exact htail (ts 0) h0 (fun j ↦ ts j.succ) (fun j ↦ hsn j.succ)
      (ihm (fun j ↦ ts j.succ) fun j ↦ hsn j.succ)

/-- A non-`SN` compound term whose immediate arguments are all `SN` reduces in zero or more
argument steps to a root redex `l.subst σ` whose reduct `r.subst σ` is still not `SN`. -/
private theorem exists_root_step_of_not_sn_args_sn {R : TRS L α} {m : ℕ}
    (f : L.Functions m) (ts : Fin m → L.Term α)
    (hnot : ¬ SN (RewriteStep R) (.func f ts))
    (hargs : ∀ i : Fin m, SN (RewriteStep R) (ts i)) :
    ∃ (ts' : Fin m → L.Term α) (l r : L.Term α) (σ : α → L.Term α),
      (∀ i : Fin m, ReflTransGen (RewriteStep R) (ts i) (ts' i)) ∧
      (l, r) ∈ R ∧ .func f ts' = l.subst σ ∧ ¬ SN (RewriteStep R) (r.subst σ) := by
  have hacc := acc_argStep R m ts hargs
  induction hacc with
  | intro ts _ ih =>
    have hex : ∃ v : L.Term α, RewriteStep R (.func f ts) v ∧ ¬ SN (RewriteStep R) v := by
      by_contra hall
      push Not at hall
      exact hnot (SN.intro hall)
    obtain ⟨v, hstep, hvnot⟩ := hex
    obtain ⟨C, σ, l, r, hmem, hEq1, rfl⟩ := rewriteStep_iff.mp hstep
    cases C with
    | hole =>
      simp only [Context.fill_hole] at hEq1 hvnot
      exact ⟨ts, l, r, σ, fun _ ↦ .refl, hmem, hEq1, hvnot⟩
    | func f' ts₀ i c =>
      simp only [Context.fill_func] at hEq1 hvnot
      cases hEq1
      let ts₁ : Fin m → L.Term α := Function.update ts₀ i (c.fill (l.subst σ))
      let u' : L.Term α := c.fill (r.subst σ)
      let ts₂ : Fin m → L.Term α := Function.update ts₀ i u'
      have harg_step : RewriteStep R (ts₁ i) (ts₂ i) := by
        refine rewriteStep_iff.mpr ⟨c, σ, l, r, hmem, ?_, ?_⟩
        · simp only [ts₁, Function.update_self]
        · simp only [ts₂, u', Function.update_self]
      have hstep' : ∃ k : Fin m, RewriteStep R (ts₁ k) (ts₂ k) ∧
          ∀ j, j ≠ k → ts₂ j = ts₁ j := by
        refine ⟨i, harg_step, fun j hj ↦ ?_⟩
        simp only [ts₁, ts₂, Function.update_of_ne hj]
      have hargs' : ∀ j : Fin m, SN (RewriteStep R) (ts₂ j) := by
        intro j
        by_cases hji : j = i
        · subst hji
          exact (hargs j).of_rel harg_step
        · have heq : ts₂ j = ts₁ j := by simp only [ts₁, ts₂, Function.update_of_ne hji]
          rw [heq]
          exact hargs j
      obtain ⟨ts', l', r', σ', hrt, hmem', hEq', hvnot'⟩ := ih ts₂ hstep' hvnot hargs'
      refine ⟨ts', l', r', σ', fun j ↦ ?_, hmem', hEq', hvnot'⟩
      by_cases hji : j = i
      · subst hji
        exact ReflTransGen.head harg_step (hrt j)
      · have heq : ts₂ j = ts₁ j := by simp only [ts₁, ts₂, Function.update_of_ne hji]
        simpa only [heq] using hrt j

/-- Every non-`SN` term contains a minimal non-`SN` subterm (all of whose proper subterms are
`SN`). -/
private theorem exists_minimal_not_sn_subterm {R : TRS L α} {w : L.Term α}
    (hw : ¬ SN (RewriteStep R) w) :
    ∃ t : L.Term α, Subterm t w ∧ ¬ SN (RewriteStep R) t ∧
      ∀ t' : L.Term α, ProperSubterm t' t → SN (RewriteStep R) t' := by
  induction w with
  | var x =>
    refine ⟨.var x, Subterm.refl _, hw, fun t' hsub ↦ ?_⟩
    cases hsub
  | func f ws ih =>
    by_cases hall : ∀ i, SN (RewriteStep R) (ws i)
    · refine ⟨.func f ws, Subterm.refl _, hw, fun t' hsub ↦ ?_⟩
      cases hsub with
      | immediate _ _ i => exact hall i
      | step _ _ i hsub' => exact sn_of_properSubterm (hall i) hsub'
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨t, hsub, htnot, htmin⟩ := ih i hi
      exact ⟨t, hsub.trans (Or.inr (.immediate f ws i)), htnot, htmin⟩

/-- If `t` is a non-`SN` subterm of `r.subst σ` and every variable of `r` is mapped by `σ` to an
`SN` term, then `t = u.subst σ` for some non-variable subterm `u` of `r`. -/
private theorem exists_nonvar_subterm_subst {R : TRS L α} {r t : L.Term α} {σ : α → L.Term α}
    (hsub : Subterm t (r.subst σ)) (htnot : ¬ SN (RewriteStep R) t)
    (hσ : ∀ x, HasVar x r → SN (RewriteStep R) (σ x)) :
    ∃ (u : L.Term α) (n : ℕ) (g : L.Functions n) (us : Fin n → L.Term α),
      Subterm u r ∧ u = .func g us ∧ t = u.subst σ := by
  induction r with
  | var x =>
    exact (htnot (sn_of_subterm (hσ x ((hasVar_var x x).mpr rfl)) hsub)).elim
  | func g rs ih =>
    rcases hsub with rfl | hpsub
    · exact ⟨.func g rs, _, g, rs, Subterm.refl _, rfl, rfl⟩
    · cases hpsub with
      | immediate _ _ j =>
        obtain ⟨u, n, h, us, husub, huEq, htEq⟩ :=
          ih j (Subterm.refl _) (fun x hx ↦ hσ x ((hasVar_func x g rs).mpr ⟨j, hx⟩))
        exact ⟨u, n, h, us, husub.trans (Or.inr (.immediate g rs j)), huEq, htEq⟩
      | step _ _ j hsub' =>
        obtain ⟨u, n, h, us, husub, huEq, htEq⟩ :=
          ih j (Or.inr hsub') (fun x hx ↦ hσ x ((hasVar_func x g rs).mpr ⟨j, hx⟩))
        exact ⟨u, n, h, us, husub.trans (Or.inr (.immediate g rs j)), huEq, htEq⟩

/-- A rewrite preorder `ge` on `markedLanguage L` containing `unmarkTerm R` preserves multi-step
`R`-rewrites. -/
private theorem ge_of_reflTransGen_rewriteStep {R : TRS L α}
    {ge : (markedLanguage L).Term α → (markedLanguage L).Term α → Prop}
    (hge : IsRewritePreorder ge)
    (hR : ∀ ⦃l r : L.Term α⦄, (l, r) ∈ R → ge (unmarkTerm l) (unmarkTerm r))
    {s t : L.Term α} (h : ReflTransGen (RewriteStep R) s t) :
    ge (unmarkTerm s) (unmarkTerm t) := by
  induction h with
  | refl => exact hge.refl _
  | tail _ hstep ih =>
    refine hge.trans ih ?_
    obtain ⟨C, σ, l, r, hmem, rfl, rfl⟩ := rewriteStep_iff.mp hstep
    rw [unmarkTerm_fill, unmarkTerm_fill, unmarkTerm_subst, unmarkTerm_subst]
    exact hge.closedUnderContext.apply (unmarkContext C) (hge.closedUnderSubst.apply _ (hR hmem))

/-- Replacing every argument of a compound term by a `ge`-smaller term yields a `ge`-smaller
compound term under any rewrite preorder `ge`. -/
private theorem ge_func_of_forall_arg {L' : Language.{u, v}}
    {ge : L'.Term α → L'.Term α → Prop} (hge : IsRewritePreorder ge)
    {n : ℕ} (f : L'.Functions n) (ts ts' : Fin n → L'.Term α)
    (h : ∀ i : Fin n, ge (ts i) (ts' i)) :
    ge (.func f ts) (.func f ts') := by
  have haux : ∀ k : ℕ, k ≤ n →
      ge (.func f ts) (.func f fun i : Fin n ↦ if i.val < k then ts' i else ts i) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact hge.refl _
    | succ k ihk =>
      have hklt : k < n := hk
      let idx : Fin n := ⟨k, hklt⟩
      have hprev := ihk (Nat.le_of_succ_le hk)
      let mid : Fin n → L'.Term α := fun i ↦ if i.val < k then ts' i else ts i
      have hupd : Function.update mid idx (ts' idx) =
          (fun i : Fin n ↦ if i.val < k + 1 then ts' i else ts i) := by
        funext i
        by_cases hi : i = idx
        · subst hi
          simp only [Function.update_self, idx, Nat.lt_succ_self, ↓reduceIte]
        · have hne : i.val ≠ k := fun heq ↦ hi (Fin.ext heq)
          simp only [Function.update_of_ne hi, mid, Nat.lt_succ_iff]
          by_cases hlt : i.val < k
          · have hle : i.val ≤ k := Nat.le_of_lt hlt
            simp only [hlt, hle, ↓reduceIte]
          · have hnle : ¬ i.val ≤ k := fun hle ↦ hlt (Nat.lt_of_le_of_ne hle hne)
            simp only [hlt, hnle, ↓reduceIte]
      refine hge.trans hprev ?_
      rw [← hupd]
      refine closedUnderContext_iff_arg.mp hge.closedUnderContext f mid idx ?_
      simp only [mid, idx, lt_irrefl, ↓reduceIte]
      exact h idx
  have heq : (fun i : Fin n ↦ if i.val < n then ts' i else ts i) = ts' := by
    funext i
    simp only [i.isLt, ↓reduceIte]
  simpa only [heq] using haux n (le_refl n)

/-- **Dependency Pair Soundness Theorem (Arts–Giesl 2000; Section 3)**:
If `R` is a standard TRS and `(ge, gt)` is a reduction pair on `markedLanguage L` orienting all
rules of `R` weakly (`R ⊆ ge`) and all dependency pairs of `R` strictly (`DP(R) ⊆ gt`), then `R`
is terminating. -/
theorem terminating_of_dependencyPairs {R : TRS L α} (hstd : IsStandardTRS R)
    {ge gt : (markedLanguage L).Term α → (markedLanguage L).Term α → Prop}
    (hrp : IsReductionPair ge gt)
    (hR : ∀ ⦃l r : L.Term α⦄, (l, r) ∈ R → ge (unmarkTerm l) (unmarkTerm r))
    (hDP : ∀ ⦃s t : (markedLanguage L).Term α⦄, (s, t) ∈ dependencyPairs R → gt s t) :
    Terminating (RewriteStep R) := by
  classical
  -- Step 1: Every variable is normal (hence `SN`) for a standard TRS.
  have hvar_sn : ∀ x : α, SN (RewriteStep R) (.var x) := by
    intro x
    refine SN.intro fun u hu ↦ ?_
    obtain ⟨C, σ, l, r, hmem, hEq, _⟩ := rewriteStep_iff.mp hu
    cases C with
    | hole =>
      obtain ⟨n, f, ls, rfl⟩ := hstd.lhs_nonvar hmem
      simp only [Context.fill_hole, Term.subst] at hEq
      cases hEq
    | func _ _ _ _ =>
      simp only [Context.fill_func] at hEq
      cases hEq
  -- Step 2: Every minimal non-`SN` term steps to another minimal non-`SN` term strictly smaller
  -- under `gt ∘ markRoot`.
  let MinNotSN : L.Term α → Prop :=
    fun t ↦ ¬ SN (RewriteStep R) t ∧ ∀ t', ProperSubterm t' t → SN (RewriteStep R) t'
  have hstep_min : ∀ t : L.Term α, MinNotSN t →
      ∃ t' : L.Term α, MinNotSN t' ∧ gt (markRoot t) (markRoot t') := by
    intro t ⟨htnot, htmin⟩
    cases t with
    | var x => exact (htnot (hvar_sn x)).elim
    | func f ts =>
      have hargs : ∀ i, SN (RewriteStep R) (ts i) := fun i ↦ htmin (ts i) (.immediate f ts i)
      obtain ⟨ts', l, r, σ, hrt, hmem, hEq, hrnot⟩ :=
        exists_root_step_of_not_sn_args_sn f ts htnot hargs
      have hargs' : ∀ i, SN (RewriteStep R) (ts' i) :=
        fun i ↦ (hargs i).of_rel_reflTransGen (hrt i)
      have hpsub_sn : ∀ w, ProperSubterm w (.func f ts') → SN (RewriteStep R) w := by
        intro w hw
        cases hw with
        | immediate _ _ i => exact hargs' i
        | step _ _ i hw' => exact sn_of_properSubterm (hargs' i) hw'
      have hσ_sn : ∀ x, HasVar x r → SN (RewriteStep R) (σ x) := by
        intro x hxr
        have hxl : HasVar x l := hstd.var_subset hmem x hxr
        obtain ⟨n, f₀, ls, rfl⟩ := hstd.lhs_nonvar hmem
        have hsubx : ProperSubterm (.var x) (.func f₀ ls) :=
          properSubterm_var_of_hasVar_func f₀ ls hxl
        have hsubσ : ProperSubterm (σ x) (.func f ts') := by
          rw [hEq]
          exact hsubx.subst σ
        exact hpsub_sn (σ x) hsubσ
      obtain ⟨t', ht'sub, ht'not, ht'min⟩ := exists_minimal_not_sn_subterm hrnot
      obtain ⟨u, k, g, us, husub, huEq, ht'Eq⟩ := exists_nonvar_subterm_subst ht'sub ht'not hσ_sn
      have hnot_psub_l : ¬ ProperSubterm u l := by
        intro hpsub
        have hsub_t' : ProperSubterm t' (.func f ts') := by
          rw [ht'Eq, hEq]
          exact hpsub.subst σ
        exact ht'not (hpsub_sn t' hsub_t')
      have hg_def : IsDefinedSymbol R g := by
        rw [ht'Eq, huEq] at ht'not ht'min
        have ht'args : ∀ j, SN (RewriteStep R) ((us j).subst σ) :=
          fun j ↦ ht'min _ (.immediate g (fun j ↦ (us j).subst σ) j)
        obtain ⟨_, l₂, r₂, σ₂, _, hmem₂, hEq₂, _⟩ :=
          exists_root_step_of_not_sn_args_sn g (fun j ↦ (us j).subst σ) ht'not ht'args
        obtain ⟨k₂, g₂, ls₂, rfl⟩ := hstd.lhs_nonvar hmem₂
        simp only [Term.subst] at hEq₂
        cases hEq₂
        exact ⟨ls₂, r₂, hmem₂⟩
      have hdp_mem : (markRoot l, markRoot u) ∈ dependencyPairs R :=
        mem_dependencyPairs_iff.mpr
          ⟨l, r, u, hmem, husub, hnot_psub_l, ⟨k, g, us, huEq, hg_def⟩, rfl⟩
      have hgt_dp : gt (markRoot l) (markRoot u) := hDP hdp_mem
      have hgt_inst : gt (markRoot (.func f ts')) (markRoot t') := by
        obtain ⟨m₀, f₀, ls₀, rfl⟩ := hstd.lhs_nonvar hmem
        have hsubst := hrp.gt_closedUnderSubst.apply (fun x ↦ unmarkTerm (σ x)) hgt_dp
        rw [← markRoot_subst_func f₀ ls₀ σ, ← hEq, huEq, ← markRoot_subst_func g us σ,
          ← huEq, ← ht'Eq] at hsubst
        exact hsubst
      have hge_args : ge (markRoot (.func f ts)) (markRoot (.func f ts')) := by
        simp only [markRoot_func]
        refine ge_func_of_forall_arg hrp.rewritePreorder (Sum.inr f) _ _ fun i ↦ ?_
        exact ge_of_reflTransGen_rewriteStep hrp.rewritePreorder hR (hrt i)
      exact ⟨t', ⟨ht'not, ht'min⟩, hrp.orderPair.ge_gt_trans hge_args hgt_inst⟩
  -- Step 3: If `R` were non-terminating, iterate `hstep_min` to build an infinite `gt`-chain.
  by_contra hnot_term
  have hex_not_sn : ∃ w : L.Term α, ¬ SN (RewriteStep R) w := by
    by_contra hall
    push Not at hall
    exact hnot_term (Terminating.iff_forall_sn.mpr hall)
  obtain ⟨w, hw⟩ := hex_not_sn
  obtain ⟨t₀, _, ht₀not, ht₀min⟩ := exists_minimal_not_sn_subterm hw
  let next : {t : L.Term α // MinNotSN t} → {t : L.Term α // MinNotSN t} :=
    fun p ↦ ⟨(hstep_min p.1 p.2).choose, (hstep_min p.1 p.2).choose_spec.1⟩
  let seq : ℕ → {t : L.Term α // MinNotSN t} :=
    fun n ↦ Nat.rec ⟨t₀, ⟨ht₀not, ht₀min⟩⟩ (fun _ acc ↦ next acc) n
  have hchain : ∀ n : ℕ, gt (markRoot (seq n).1) (markRoot (seq (n + 1)).1) := by
    intro n
    exact (hstep_min (seq n).1 (seq n).2).choose_spec.2
  exact (Terminating.iff_isEmpty_chain.mp hrp.terminating).false
    ⟨fun n ↦ markRoot (seq n).1, hchain⟩

end DependencyPairs

end Papers.arxiv_2605_29393

end
