module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Niederhauser, Aart Middeldorp,
   "Towards an HRS Category in TermCOMP", arXiv:2606.25448, https://arxiv.org/abs/2606.25448.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25448.NormalForms

/-! # HRSs, EPRSs, STMRSs, Meta-Substitutions, and Well-Behavedness

This module formalizes Definitions 1–8 and the rewrite relations $\to_{\mathcal{R}}$,
$\Rightarrow_{\mathcal{R}}$, and $\Rightarrow_\beta^!$ from Niederhauser and Middeldorp,
*Towards an HRS Category in TermCOMP* (`arXiv:2606.25448`):

* HRS rules, HRSs, and $\to_{\mathcal{R}}$ (`main.tex:432-446`).
* **Definition 1** (`def:epat`, `main.tex:462-468`): extended patterns (`IsEPAT`).
* **Definition 2** (`main.tex:482-486`): extended pattern rules and EPRSs (`IsEPRSRule`, `IsEPRS`).
* **Definition 3** (`main.tex:548-573`): consistent arities and STMRS rules
  (`IsConsistentArity`, `IsSTMRSRule`).
* **Definition 4** (`main.tex:579-611`): meta-substitutions and their application
  (`MetaSubst`, `substBvars`, `metaSubst`).
* **Definition 5** (`main.tex:647-662`): STMRSs, $\Rightarrow_{\mathcal{R}}$, and
  $\Rightarrow_\beta^!$ (`IsSTMRS`, `STMRSStep`, `BetaNormStep`).
* **Definition 6** (`main.tex:703-726`): well-behaved and quasi-well-behaved terms
  (`IsWellBehavedTerm`, `IsQuasiWellBehavedTerm`).
* **Definition 7** (`main.tex:765-775`): well-behaved STMRS rules and well-behaved STMRSs
  (`IsWellBehavedSTMRSRule`, `IsWellBehavedSTMRS`).
* **Definition 8** (`main.tex:783-802`): translations $\theta^\lambda$ (`MetaSubst.toSubst`) and
  $\gamma^{-\lambda}$ (`Subst.toMetaSubst`) between meta-substitutions and ordinary substitutions.

## Main results

* `IsConsistentArity.unique_on_fvVars`, `IsConsistentArity.ar_le_typeArity`: uniqueness and type
  bound of the induced arity function on $\mathrm{FV}(\ell)$.
* `absList_multiApp_beta_steps`, `substBvars_eq_openBvars_psubst`: exact correspondence between
  locally nameless meta-substitution instantiation and $\beta$-reduction / simultaneous
  substitution.
* `toSubst_apply_fullBeta_metaSubst`: $s\theta^\lambda \to_\beta^* s\theta$ for well-typed
  $\beta$-normal terms with consistent minimum arities.
* `IsWellBehavedSTMRS.toEPRS`: every well-behaved STMRS is an EPRS.
* `Subst.toMetaSubst_toSubst_fullEta`: $(\gamma^{-\lambda})^\lambda(x) \to_\eta^* \gamma(x)$ for
  all $x \in W$.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless.Stlc

universe u v w

/-! ### Avoidance-Aware Spine Subterms -/

section SubtermAvoiding

variable {S : Type u} {F : Type v} {V : Type w}

/-- Barendregt-convention spine subterm relation $s \trianglerighteq_W u$ avoiding a set `W` of
free variables: whenever stepping under a $\lambda$-binder, the opened variable is chosen outside
`W` (and fresh for the body), so bound variables never collide with free variables in `W`. -/
inductive SubtermAvoiding [DecidableEq V] (sig : Signature S F V) (W : Finset V) :
    TTerm S F V → TTerm S F V → Prop
  /-- Reflexivity: $s \trianglerighteq_W s$. -/
  | refl (s : TTerm S F V) : SubtermAvoiding sig W s s
  /-- Subterm under an abstraction opened with a fresh variable outside `W`. -/
  | abs {σ : Ty S} {M u : TTerm S F V} {x : V} :
      sig.tyV x = σ → x ∉ W → x ∉ M.fvVars →
      SubtermAvoiding sig W (M.open' (.fvar (.inr x))) u →
      SubtermAvoiding sig W (.abs σ M) u
  /-- Subterm inside an argument of a spine application $h\,t_1 \cdots t_n$ ($h \in H$). -/
  | arg {h : TTerm S F V} {args : List (TTerm S F V)} {a u : TTerm S F V} :
      h.IsHeadTerm → a ∈ args → SubtermAvoiding sig W a u →
      SubtermAvoiding sig W (h.multiApp args) u

/-- Transitivity of `SubtermAvoiding`. -/
theorem SubtermAvoiding.trans [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {s t u : TTerm S F V} (hst : SubtermAvoiding sig W s t) (htu : SubtermAvoiding sig W t u) :
    SubtermAvoiding sig W s u := by
  induction hst with
  | refl => exact htu
  | abs hxτ hxW hxM _ ih => exact SubtermAvoiding.abs hxτ hxW hxM (ih htu)
  | arg hh ha _ ih => exact SubtermAvoiding.arg hh ha (ih htu)

/-- Every `SubtermAvoiding` subterm of a well-typed term is well-typed. -/
theorem SubtermAvoiding.hasType [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {s u : TTerm S F V} {τ : Ty S} (hs : HasType sig s τ) (hsub : SubtermAvoiding sig W s u) :
    ∃ τ', HasType sig u τ' := by
  induction hsub generalizing τ with
  | refl => exact ⟨τ, hs⟩
  | abs hxτ _ hxM _ ih =>
    obtain ⟨τ', rfl, hbody⟩ := hs.abs_inv
    exact ih (hbody _ hxτ hxM)
  | arg _ ha _ ih =>
    obtain ⟨σs, _, hfa⟩ := HasType.multiApp_iff.mp hs
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hfa
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ih (hget i hi (hlen ▸ hi))

/-- Every free variable $x \in \mathrm{FV}(s)$ of a locally closed $\beta$-normal term $s$ occurs
as the head of some spine subterm $x\,t_1 \cdots t_n$ reachable via `SubtermAvoiding`. -/
theorem exists_subtermAvoiding_of_mem_fvVars [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {s : TTerm S F V} (hlc : s.LC) (hnf : IsBetaNF s) {x : V}
    (hx : x ∈ s.fvVars) :
    ∃ args : List (TTerm S F V),
      SubtermAvoiding sig W s ((TTerm.fvar (.inr x)).multiApp args) := by
  have : Infinite V := sig.infinite_var
  induction hn : s.size using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have hdecomp := s.multiApp_spineHead_spineArgs
    have hhd_is := s.isHeadTerm_spineHead
    generalize hsh : s.spineHead = sh at hdecomp hhd_is
    generalize hsa : s.spineArgs = sa at hdecomp
    rw [← hdecomp] at hlc hnf hx hn ⊢
    cases sh with
    | bvar i =>
      exact (TTerm.not_lc_bvar i ((TTerm.lc_multiApp_iff _ _).mp hlc).1).elim
    | app _ _ => exact hhd_is.elim
    | abs σ M =>
      cases sa with
      | nil =>
        rw [TTerm.multiApp_nil] at hlc hnf hx hn ⊢
        obtain ⟨y, hyτ, hynot⟩ := sig.exists_fresh_var σ (W ∪ M.fvVars)
        have hyW : y ∉ W := fun hm ↦ hynot (Finset.mem_union_left _ hm)
        have hyM : y ∉ M.fvVars := fun hm ↦ hynot (Finset.mem_union_right _ hm)
        have hx_open : x ∈ (M.open' (.fvar (.inr y))).fvVars := by
          rw [TTerm.fvVars_abs] at hx
          exact TTerm.fvVars_subset_openRec M (.fvar (.inr y)) 0 hx
        have hopen_lc : (M.open' (.fvar (.inr y))).LC :=
          (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr y))).mpr ((TTerm.lc_abs_iff σ M).mp hlc)
        have hopen_nf : IsBetaNF (M.open' (.fvar (.inr y))) := IsBetaNF.abs_iff.mp hnf y hyM
        have hsz : (M.open' (.fvar (.inr y))).size < n := by
          rw [TTerm.size_open_fvar, ← hn]; simp
        obtain ⟨args, hsub⟩ := ih _ hsz hopen_lc hopen_nf hx_open rfl
        exact ⟨args, SubtermAvoiding.abs hyτ hyW hyM hsub⟩
      | cons a as =>
        exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil a as) hlc hnf).elim
    | fvar h =>
      by_cases heq : h = .inr x
      · subst heq; exact ⟨sa, SubtermAvoiding.refl _⟩
      · have hx_args : ∃ a ∈ sa, x ∈ a.fvVars := by
          clear ih hn hnf hlc hdecomp hsh hsa hhd_is
          induction sa using List.reverseRecOn with
          | nil =>
            rw [TTerm.multiApp_nil] at hx
            cases h with
            | inl _ => simp [TTerm.fvVars_fun] at hx
            | inr z =>
              simp only [TTerm.fvVars_var, Finset.mem_singleton] at hx
              exact (heq (congrArg Sum.inr hx.symm)).elim
          | append_singleton ps p ihL =>
            rw [TTerm.multiApp_tail, TTerm.fvVars_app, Finset.mem_union] at hx
            rcases hx with hxp | hxlast
            · obtain ⟨a, ha, hxa⟩ := ihL hxp
              exact ⟨a, List.mem_append_left _ ha, hxa⟩
            · exact ⟨p, List.mem_append_right _ (List.mem_singleton_self p), hxlast⟩
        obtain ⟨a, ha, hxa⟩ := hx_args
        have ha_lc : a.LC := ((TTerm.lc_multiApp_iff _ _).mp hlc).2 a ha
        have ha_nf : IsBetaNF a := (IsBetaNF.fvar_multiApp_iff hlc).mp hnf a ha
        have ha_sz : a.size < n := by
          rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ ha
        obtain ⟨args, hsub⟩ := ih _ ha_sz ha_lc ha_nf hxa rfl
        exact ⟨args, SubtermAvoiding.arg trivial ha hsub⟩

end SubtermAvoiding

/-! ### Rewrite Rules, HRSs, Extended Patterns (Def. 1), and EPRSs (Def. 2) -/

section HRSEPRS

variable {S : Type u} {F : Type v} {V : Type w}

/-- A rewrite rule $\ell \to r$ (or $\ell \Rightarrow r$) consisting of a left-hand side and a
right-hand side. -/
@[ext]
structure Rule (S : Type u) (F : Type v) (V : Type w) where
  /-- Left-hand side $\ell$. -/
  lhs : TTerm S F V
  /-- Right-hand side $r$. -/
  rhs : TTerm S F V

/-- Predicate for an HRS rule $\ell \to r$ (Section 2, `main.tex:433-436`):
$\ell, r : \iota$ for some sort $\iota$, $\ell = f\,s_1 \cdots s_n$ with $f \in \mathcal{F}$,
$\ell, r \in \mathrm{NF}(\beta)$, and $\mathrm{FV}(r) \subseteq \mathrm{FV}(\ell)$. -/
@[expose] def IsHRSRule [DecidableEq V] (sig : Signature S F V) (rule : Rule S F V) : Prop :=
  ∃ (ι : S) (f : F) (args : List (TTerm S F V)),
    HasType sig rule.lhs (.base ι) ∧ HasType sig rule.rhs (.base ι) ∧
    rule.lhs = (TTerm.fvar (.inl f)).multiApp args ∧
    IsBetaNF rule.lhs ∧ IsBetaNF rule.rhs ∧
    rule.rhs.fvVars ⊆ rule.lhs.fvVars

/-- A higher-order rewrite system (HRS) is a set of HRS rules (`main.tex:436-437`). -/
@[expose] def IsHRS [DecidableEq V] (sig : Signature S F V) (R : Set (Rule S F V)) : Prop :=
  ∀ rule ∈ R, IsHRSRule sig rule

/-- Single-step HRS / EPRS rewrite relation $\to_{\mathcal{R}} \subseteq
\mathrm{NF}(\beta\eta^{-1}) \times \mathrm{NF}(\beta\eta^{-1})$ (Section 2,
`main.tex:437-441`): $s \to_{\mathcal{R}} t$ iff $s, t \in \mathrm{NF}(\beta\eta^{-1})$ and there
exist $\ell \to r \in \mathcal{R}$, a locally closed context $C$, and a substitution $\gamma$ with
$\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1})$ such that
$s = C[\ell\gamma{\updownarrow_\beta^\eta}]$ and
$t = C[r\gamma{\updownarrow_\beta^\eta}]$. -/
@[expose] def HRSStep [DecidableEq F] [DecidableEq V] (sig : Signature S F V)
    (R : Set (Rule S F V)) (s t : TTerm S F V) : Prop :=
  IsBetaEtaLongNF sig s ∧ IsBetaEtaLongNF sig t ∧
  ∃ rule ∈ R, ∃ (C : Ctx S F V) (γ : Subst sig),
    C.LC ∧ (∀ u ∈ γ.im, IsBetaEtaLongNF sig u) ∧
    s = C.fill sig (betaEtaLongNF sig (γ.apply rule.lhs)) ∧
    t = C.fill sig (betaEtaLongNF sig (γ.apply rule.rhs))

/-- Parameterized extended-pattern predicate with fixed free-variable set `W` (used for subterm
induction in Lemmas 2 and 3). -/
@[expose] def IsEPATWith [DecidableEq V] (sig : Signature S F V) (W : Finset V)
    (s : TTerm S F V) : Prop :=
  IsBetaNF s ∧
  ∀ (x : V) (us : List (TTerm S F V)),
    x ∈ W →
    SubtermAvoiding sig W s ((TTerm.fvar (.inr x)).multiApp us) →
    ∀ u ∈ us, (∃ v, Relation.EqvGen FullEtaStep u v ∧ ¬ v.IsAbs) ∧
      Disjoint u.fvVars W

/-- **Definition 1** (`def:epat`, `main.tex:462-468`): a term $s \in \mathrm{NF}(\beta)$ is an
*extended pattern* (EPAT) if every free occurrence of a variable $F \in \mathrm{FV}(s)$ is in a
subterm $F\,u_1 \cdots u_n$ such that each $u_i$ is $\eta$-equivalent to a non-abstraction and
contains no free variables of $s$. -/
@[expose] def IsEPAT [DecidableEq V] (sig : Signature S F V) (s : TTerm S F V) : Prop :=
  IsEPATWith sig s.fvVars s

/-- `IsEPATWith` is inherited by the body of an abstraction opened with a fresh variable
outside `W`. -/
theorem IsEPATWith.abs_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V} {σ : Ty S}
    {M : TTerm S F V} (h : IsEPATWith sig W (.abs σ M)) {x : V} (hxτ : sig.tyV x = σ)
    (hxW : x ∉ W) (hxM : x ∉ M.fvVars) :
    IsEPATWith sig W (M.open' (.fvar (.inr x))) := by
  have : Infinite V := sig.infinite_var
  refine ⟨IsBetaNF.abs_iff.mp h.1 x hxM, fun y us hyW hsub u hu ↦ ?_⟩
  exact h.2 y us hyW (SubtermAvoiding.abs hxτ hxW hxM hsub) u hu

/-- `IsEPATWith` is inherited by each argument of a head-variable or function spine application. -/
theorem IsEPATWith.arg_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V} {hd : F ⊕ V}
    {args : List (TTerm S F V)} (hlc : ((TTerm.fvar hd).multiApp args).LC)
    (h : IsEPATWith sig W ((TTerm.fvar hd).multiApp args)) {a : TTerm S F V} (ha : a ∈ args) :
    IsEPATWith sig W a := by
  refine ⟨(IsBetaNF.fvar_multiApp_iff hlc).mp h.1 a ha, fun y us hyW hsub u hu ↦ ?_⟩
  exact h.2 y us hyW (SubtermAvoiding.arg trivial ha hsub) u hu

/-- **Definition 2** (`main.tex:482-486`): an HRS rule $\ell \to r$ whose left-hand side $\ell$
is an extended pattern (EPAT). -/
@[expose] def IsEPRSRule [DecidableEq V] (sig : Signature S F V) (rule : Rule S F V) : Prop :=
  IsHRSRule sig rule ∧ IsEPAT sig rule.lhs

/-- **Definition 2** (`main.tex:484-486`): an extended pattern rewrite system (EPRS) is a set of
extended pattern rewrite rules. -/
@[expose] def IsEPRS [DecidableEq V] (sig : Signature S F V) (R : Set (Rule S F V)) : Prop :=
  ∀ rule ∈ R, IsEPRSRule sig rule

end HRSEPRS

/-! ### STMRS Rules (Def. 3) and Meta-Substitutions (Def. 4) -/

section STMRSMetaSubst

variable {S : Type u} {F : Type v} {V : Type w}

/-- Every occurrence of $x \in W$ as the head of a spine subterm $x\,s_1 \cdots s_n$ of $s$ has
exact argument count $n = \mathrm{ar}(x)$. -/
@[expose] def HasExactArity [DecidableEq V] (sig : Signature S F V) (W : Finset V) (ar : V → ℕ)
    (s : TTerm S F V) : Prop :=
  ∀ x ∈ W, ∀ args : List (TTerm S F V),
    SubtermAvoiding sig W s ((TTerm.fvar (.inr x)).multiApp args) → ar x = args.length

/-- Every occurrence of $x \in W$ as the head of a spine subterm $x\,s_1 \cdots s_n$ of $s$ has
at least $\mathrm{ar}(x)$ arguments ($\mathrm{ar}(x) \le n$). -/
@[expose] def HasMinArity [DecidableEq V] (sig : Signature S F V) (W : Finset V) (ar : V → ℕ)
    (s : TTerm S F V) : Prop :=
  ∀ x ∈ W, ∀ args : List (TTerm S F V),
    SubtermAvoiding sig W s ((TTerm.fvar (.inr x)).multiApp args) → ar x ≤ args.length

theorem HasExactArity.toMinArity [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {s : TTerm S F V} (h : HasExactArity sig W ar s) :
    HasMinArity sig W ar s :=
  fun x hx args hsub ↦ le_of_eq (h x hx args hsub)

theorem HasExactArity.abs_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    {σ : Ty S} {M : TTerm S F V} (h : HasExactArity sig W ar (.abs σ M)) {x : V}
    (hxτ : sig.tyV x = σ) (hxW : x ∉ W) (hxM : x ∉ M.fvVars) :
    HasExactArity sig W ar (M.open' (.fvar (.inr x))) :=
  fun y hy args hsub ↦ h y hy args (SubtermAvoiding.abs hxτ hxW hxM hsub)

theorem HasExactArity.arg_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    {hd : TTerm S F V} (hhd : hd.IsHeadTerm) {args : List (TTerm S F V)}
    (h : HasExactArity sig W ar (hd.multiApp args)) {a : TTerm S F V} (ha : a ∈ args) :
    HasExactArity sig W ar a :=
  fun y hy us hsub ↦ h y hy us (SubtermAvoiding.arg hhd ha hsub)

theorem HasMinArity.abs_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    {σ : Ty S} {M : TTerm S F V} (h : HasMinArity sig W ar (.abs σ M)) {x : V}
    (hxτ : sig.tyV x = σ) (hxW : x ∉ W) (hxM : x ∉ M.fvVars) :
    HasMinArity sig W ar (M.open' (.fvar (.inr x))) :=
  fun y hy args hsub ↦ h y hy args (SubtermAvoiding.abs hxτ hxW hxM hsub)

theorem HasMinArity.arg_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    {hd : TTerm S F V} (hhd : hd.IsHeadTerm) {args : List (TTerm S F V)}
    (h : HasMinArity sig W ar (hd.multiApp args)) {a : TTerm S F V} (ha : a ∈ args) :
    HasMinArity sig W ar a :=
  fun y hy us hsub ↦ h y hy us (SubtermAvoiding.arg hhd ha hsub)

/-- Consistent variable usage for an STMRS rule $\ell \Rightarrow r$ with arity function `ar`
(Definition 3, `main.tex:563-571`). -/
@[expose] def IsConsistentArity [DecidableEq V] (sig : Signature S F V) (rule : Rule S F V)
    (ar : V → ℕ) : Prop :=
  HasExactArity sig rule.lhs.fvVars ar rule.lhs ∧
  HasMinArity sig rule.lhs.fvVars ar rule.rhs

/-- **Definition 3** (`main.tex:548-573`): an STMRS rule $\ell \Rightarrow r$. -/
@[expose] def IsSTMRSRule [DecidableEq V] (sig : Signature S F V) (rule : Rule S F V) : Prop :=
  (∃ τ, HasType sig rule.lhs τ ∧ HasType sig rule.rhs τ) ∧
  IsBetaNF rule.lhs ∧ IsBetaNF rule.rhs ∧
  rule.rhs.fvVars ⊆ rule.lhs.fvVars ∧
  (∃ (f : F) (args : List (TTerm S F V)), rule.lhs = (TTerm.fvar (.inl f)).multiApp args) ∧
  IsEPAT sig rule.lhs ∧
  ∃ ar : V → ℕ, IsConsistentArity sig rule ar

/-- On any well-typed $\beta$-normal rule left-hand side, the consistent arity function is
uniquely determined on $\mathrm{FV}(\ell)$. -/
theorem IsConsistentArity.unique_on_fvVars [DecidableEq V] {sig : Signature S F V}
    {rule : Rule S F V} {τ : Ty S} (ht : HasType sig rule.lhs τ) (hnf : IsBetaNF rule.lhs)
    {ar₁ ar₂ : V → ℕ} (h₁ : IsConsistentArity sig rule ar₁) (h₂ : IsConsistentArity sig rule ar₂) :
    ∀ x ∈ rule.lhs.fvVars, ar₁ x = ar₂ x := by
  intro x hx
  obtain ⟨args, hsub⟩ := exists_subtermAvoiding_of_mem_fvVars (W := rule.lhs.fvVars) ht.lc hnf hx
  exact (h₁.1 x hx args hsub).trans (h₂.1 x hx args hsub).symm

/-- For every variable $x \in \mathrm{FV}(\ell)$ of a well-typed $\beta$-normal STMRS rule
left-hand side, $\mathrm{ar}(x)$ does not exceed the type arity of $\tau_V(x)$. -/
theorem IsConsistentArity.ar_le_typeArity [DecidableEq V] {sig : Signature S F V}
    {rule : Rule S F V} {τ : Ty S} (ht : HasType sig rule.lhs τ) (hnf : IsBetaNF rule.lhs)
    {ar : V → ℕ} (har : IsConsistentArity sig rule ar) :
    ∀ x ∈ rule.lhs.fvVars, ar x ≤ typeArity (sig.tyV x) := by
  intro x hx
  obtain ⟨args, hsub⟩ := exists_subtermAvoiding_of_mem_fvVars (W := rule.lhs.fvVars) ht.lc hnf hx
  obtain ⟨τ', hsub_ty⟩ := hsub.hasType ht
  obtain ⟨σs, hhd_ty, hfa⟩ := HasType.multiApp_iff.mp hsub_ty
  have heq : sig.tyV x = arrowList σs τ' := (HasType.fvar (sig := sig) (.inr x)).unique hhd_ty
  rw [har.1 x hx args hsub, hfa.length_eq, heq, typeArity_eq_length, argTypes_arrowList,
    List.length_append]
  exact Nat.le_add_right σs.length (argTypes τ').length

/-- Splitting a simple type at prefix length $k \le \mathrm{typeArity}(\tau)$. -/
theorem exists_arrowList_take_argTypes (τ : Ty S) {k : ℕ} (hk : k ≤ typeArity τ) :
    ∃ τ' : Ty S, τ = arrowList ((argTypes τ).take k) τ' := by
  induction k generalizing τ with
  | zero => exact ⟨τ, rfl⟩
  | succ k ih =>
    cases τ with
    | base _ => simp at hk
    | arrow α β =>
      simp only [typeArity_arrow] at hk
      obtain ⟨τ', hβ⟩ := ih β (by omega)
      refine ⟨τ', ?_⟩
      simp only [argTypes_arrow, List.take_succ_cons, arrowList_cons]
      rw [← hβ]

/-- Simultaneous capture-avoiding instantiation of bound indices `d, d+1, ..., d + args.length - 1`
in `t` by `args` (with `args[0]` replacing the outermost index `d + args.length - 1` and
`args[args.length - 1]` replacing `d`), shifting each substituted argument by `d` to avoid
capturing bound variables introduced inside `t`. -/
@[expose] def substBvars (args : List (TTerm S F V)) : ℕ → TTerm S F V → TTerm S F V
  | d, .bvar j =>
    if _h1 : d ≤ j then
      if h2 : j - d < args.length then
        (args[args.length - 1 - (j - d)]'(by omega)).shift 0 d
      else .bvar j
    else .bvar j
  | _, .fvar h => .fvar h
  | d, .abs σ M => .abs σ (substBvars args (d + 1) M)
  | d, .app M N => .app (substBvars args d M) (substBvars args d N)

@[simp] theorem substBvars_nil (d : ℕ) (t : TTerm S F V) : substBvars [] d t = t := by
  induction t generalizing d with
  | bvar j => simp [substBvars]
  | fvar _ => rfl
  | abs _ _ ih => simp [substBvars, ih]
  | app _ _ ih1 ih2 => simp [substBvars, ih1, ih2]

theorem substBvars_eq_self_of_lc (args : List (TTerm S F V)) (d : ℕ) {t : TTerm S F V}
    (ht : t.LcAt d = true) : substBvars args d t = t := by
  induction t generalizing d with
  | bvar j =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at ht
    have hnot : ¬ d ≤ j := by omega
    simp [substBvars, hnot]
  | fvar _ => rfl
  | abs _ _ ih => simp [substBvars, ih (d + 1) ht]
  | app _ _ ih1 ih2 =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at ht
    simp [substBvars, ih1 d ht.1, ih2 d ht.2]

theorem substBvars_cons_eq_openRec {a : TTerm S F V} (ha : a.LC) (as : List (TTerm S F V))
    (d : ℕ) {t : TTerm S F V} (ht : t.LcAt (d + as.length + 1) = true) :
    substBvars (a :: as) d t = substBvars as d (t.openRec (d + as.length) a) := by
  induction t generalizing d with
  | bvar j =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at ht
    by_cases hjd : j < d
    · have h1 : ¬ d ≤ j := by omega
      have hne : d + as.length ≠ j := by omega
      simp [substBvars, h1, hne]
    · have h1 : d ≤ j := by omega
      by_cases hjtop : d + as.length = j
      · subst hjtop
        have hlt : d + as.length - d < (a :: as).length := by simp
        have hidx : (a :: as).length - 1 - (d + as.length - d) = 0 := by simp
        simp only [substBvars, h1, ↓reduceDIte, hlt, TTerm.openRec_bvar, ↓reduceIte, hidx]
        rw [List.getElem_cons_zero, TTerm.shift_eq_of_lc ha,
            substBvars_eq_self_of_lc as d (TTerm.lcAt_le (Nat.zero_le d) ha)]
      · have hlt_as : j - d < as.length := by omega
        have hlt_cons : j - d < (a :: as).length := by simp; omega
        have hidx : (a :: as).length - 1 - (j - d) = (as.length - 1 - (j - d)) + 1 := by
          simp; omega
        simp only [substBvars, h1, ↓reduceDIte, hlt_cons, hlt_as, TTerm.openRec_bvar, hjtop,
          ↓reduceIte]
        congr 1
        simp only [hidx, List.getElem_cons_succ]
  | fvar _ => rfl
  | abs _ M ih =>
    simp only [TTerm.lcAt_abs] at ht
    simp only [substBvars, TTerm.openRec_abs]
    have h := ih (d + 1) (by rwa [show d + 1 + as.length + 1 = d + as.length + 1 + 1 by omega])
    have hadd : d + 1 + as.length = d + as.length + 1 := by omega
    rw [hadd] at h
    rw [h]
  | app M N ihM ihN =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at ht
    simp [substBvars, ihM d ht.1, ihN d ht.2]

private theorem shift_openRec_fvar_gen (t : TTerm S F V) (c d k : ℕ) (h : F ⊕ V) (hck : c ≤ k) :
    (t.shift c d).openRec (k + d) (.fvar h) = (t.openRec k (.fvar h)).shift c d := by
  induction t generalizing c k with
  | bvar i =>
    simp only [TTerm.shift_bvar, TTerm.openRec_bvar]
    by_cases hic : i < c
    · have hne1 : k + d ≠ i := by omega
      have hne2 : k ≠ i := by omega
      simp [hic, hne1, hne2]
    · by_cases hki : k = i
      · subst hki; simp [hic]
      · simp [hic, hki]
  | fvar _ => rfl
  | abs _ M ih =>
    simp only [TTerm.shift_abs, TTerm.openRec_abs]
    have h1 := ih (c + 1) (k + 1) (by omega)
    have hadd : k + 1 + d = k + d + 1 := by omega
    rw [hadd] at h1
    rw [h1]
  | app M N ihM ihN => simp [ihM c k hck, ihN c k hck]

theorem substBvars_openRec_fvar (args : List (TTerm S F V)) (d k : ℕ) (h : F ⊕ V)
    {u : TTerm S F V} (hu : u.LcAt (d + args.length) = true) :
    (substBvars args d u).openRec (k + d) (.fvar h) =
      substBvars (args.map (·.openRec k (.fvar h))) d u := by
  induction u generalizing d with
  | bvar j =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at hu
    by_cases hdj : d ≤ j
    · have hjlt : j - d < args.length := by omega
      simp only [substBvars, hdj, ↓reduceDIte, hjlt, List.length_map, List.getElem_map]
      exact shift_openRec_fvar_gen _ 0 d k h (Nat.zero_le k)
    · have hne : k + d ≠ j := by omega
      simp [substBvars, hdj, hne]
  | fvar _ => rfl
  | abs _ M ih =>
    simp only [TTerm.lcAt_abs] at hu
    simp only [substBvars, TTerm.openRec_abs]
    have h1 := ih (d + 1) (by rwa [show d + 1 + args.length = d + args.length + 1 by omega])
    have hadd : k + (d + 1) = k + d + 1 := by omega
    rw [hadd] at h1
    rw [h1]
  | app M N ihM ihN =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at hu
    simp [substBvars, ihM d hu.1, ihN d hu.2]

/-- Opening the `ys.length` outermost bound variables of `u` with variables `ys`. -/
@[expose] def openBvars (ys : List V) (u : TTerm S F V) : TTerm S F V :=
  substBvars (ys.map (fun y ↦ .fvar (.inr y))) 0 u

@[simp] theorem openBvars_nil (u : TTerm S F V) : openBvars [] u = u := substBvars_nil 0 u

theorem openBvars_cons (y : V) (ys : List V) (u : TTerm S F V) :
    openBvars (y :: ys) u = substBvars (.fvar (.inr y) :: ys.map (fun z ↦ .fvar (.inr z))) 0 u :=
  rfl

/-- `substBvars args 0 u` coincides with simultaneous substitution `γ` on `openBvars ys u`
whenever `ys` are fresh for `u`, `args` are locally closed, and `γ` maps `ys[i]` to `args[i]`
while acting as the identity on `u.fvVars`. -/
theorem substBvars_eq_openBvars_psubst [DecidableEq V] {args : List (TTerm S F V)}
    {ys : List V} {u : TTerm S F V} {γ : V → TTerm S F V}
    (hlen : args.length = ys.length) (hargs : ∀ a ∈ args, a.LC)
    (hγ_ys : ∀ i (hi : i < ys.length), γ ys[i] = args[i]'(hlen ▸ hi))
    (hγ_u : ∀ z ∈ u.fvVars, γ z = .fvar (.inr z)) :
    substBvars args 0 u = (openBvars ys u).psubst γ := by
  have hgen : ∀ (d : ℕ) (t : TTerm S F V),
      (∀ z ∈ t.fvVars, γ z = .fvar (.inr z)) →
      substBvars args d t = (substBvars (ys.map (fun y ↦ .fvar (.inr y))) d t).psubst γ := by
    intro d t ht
    induction t generalizing d with
    | bvar j =>
      by_cases hdj : d ≤ j
      · by_cases hlt : j - d < args.length
        · have hlt_y : j - d < ys.length := hlen ▸ hlt
          simp only [substBvars, hdj, ↓reduceDIte, hlt, List.length_map, hlt_y, List.getElem_map,
            TTerm.shift_fvar, TTerm.psubst_var]
          have hidx_y : ys.length - 1 - (j - d) < ys.length := by omega
          have hidx_a : args.length - 1 - (j - d) < args.length := by omega
          have ha_lc : (args[args.length - 1 - (j - d)]'hidx_a).LC :=
            hargs _ (List.getElem_mem hidx_a)
          rw [TTerm.shift_eq_of_lc ha_lc, hγ_ys (ys.length - 1 - (j - d)) hidx_y]
          congr 1; omega
        · have hlt_y : ¬ j - d < ys.length := fun h ↦ hlt (hlen ▸ h)
          simp [substBvars, hdj, hlt, hlt_y]
      · simp [substBvars, hdj]
    | fvar h =>
      cases h with
      | inl f => rfl
      | inr z =>
        simp only [substBvars, TTerm.psubst_var]
        exact (ht z (by simp [TTerm.fvVars_var])).symm
    | abs _ M ih =>
      simp only [substBvars, TTerm.psubst_abs]
      congr 1
      exact ih (d + 1) (by simpa [TTerm.fvVars_abs] using ht)
    | app M N ihM ihN =>
      simp only [substBvars, TTerm.psubst_app]
      rw [TTerm.fvVars_app] at ht
      rw [ihM d (fun z hz ↦ ht z (Finset.mem_union_left _ hz)),
          ihN d (fun z hz ↦ ht z (Finset.mem_union_right _ hz))]
  exact hgen 0 u hγ_u

theorem absList_openRec (σs : List (Ty S)) (u : TTerm S F V) (k : ℕ) (a : TTerm S F V) :
    (TTerm.absList σs u).openRec k a = TTerm.absList σs (u.openRec (k + σs.length) a) := by
  induction σs generalizing k with
  | nil => simp
  | cons σ σs' ih =>
    simp only [TTerm.absList_cons, TTerm.openRec_abs, ih (k + 1), List.length_cons]
    have hadd : k + 1 + σs'.length = k + (σs'.length + 1) := by omega
    rw [hadd]

theorem lcAt_absList_iff (σs : List (Ty S)) (u : TTerm S F V) (k : ℕ) :
    (TTerm.absList σs u).LcAt k = true ↔ u.LcAt (k + σs.length) = true := by
  induction σs generalizing k with
  | nil => simp
  | cons σ σs' ih =>
    simp only [TTerm.absList_cons, TTerm.lcAt_abs, ih (k + 1), List.length_cons]
    have hadd : k + 1 + σs'.length = k + (σs'.length + 1) := by omega
    rw [hadd]

/-- Multi-step `FullBetaStep` congruence in the head of a spine application. -/
theorem FullBetaStep.steps_multiApp_left {M M' : TTerm S F V} {args : List (TTerm S F V)}
    (h : Relation.ReflTransGen FullBetaStep M M') (hargs : ∀ a ∈ args, a.LC) :
    Relation.ReflTransGen FullBetaStep (M.multiApp args) (M'.multiApp args) := by
  induction args generalizing M M' with
  | nil => exact h
  | cons a as ih =>
    simp only [TTerm.multiApp_cons]
    exact ih (FullBetaStep.steps_appL h (hargs a List.mem_cons_self))
      (fun b hb ↦ hargs b (List.mem_cons_of_mem _ hb))

/-- Applying a `k`-fold abstraction `absList σs u` to `k` locally closed arguments reduces in `k`
`FullBetaStep` steps to `substBvars args 0 u`. -/
theorem absList_multiApp_beta_steps {σs : List (Ty S)} {u : TTerm S F V}
    {args : List (TTerm S F V)} (hlen : args.length = σs.length)
    (hu : (TTerm.absList σs u).LC) (hargs : ∀ a ∈ args, a.LC) :
    Relation.ReflTransGen FullBetaStep
      ((TTerm.absList σs u).multiApp args) (substBvars args 0 u) := by
  induction σs generalizing args u with
  | nil =>
    cases args with
    | nil => simp only [TTerm.absList_nil, TTerm.multiApp_nil, substBvars_nil]; exact .refl
    | cons _ _ => simp at hlen
  | cons σ σs' ih =>
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ha_lc : a.LC := hargs a List.mem_cons_self
      have has_lc : ∀ b ∈ as, b.LC := fun b hb ↦ hargs b (List.mem_cons_of_mem _ hb)
      have hu_lc : u.LcAt (as.length + 1) = true := by
        have h1 := (lcAt_absList_iff (σ :: σs') u 0).mp hu
        simpa [hlen, Nat.zero_add] using h1
      have hstep1 : FullBetaStep ((TTerm.abs σ (TTerm.absList σs' u)).app a)
          ((TTerm.absList σs' u).open' a) :=
        FullBetaStep.beta σ (TTerm.absList σs' u) a hu ha_lc
      have hmulti1 : Relation.ReflTransGen FullBetaStep
          ((TTerm.absList (σ :: σs') u).multiApp (a :: as))
          (((TTerm.absList σs' u).open' a).multiApp as) := by
        rw [TTerm.absList_cons, TTerm.multiApp_cons]
        exact FullBetaStep.steps_multiApp_left (.single hstep1) has_lc
      have hopen : (TTerm.absList σs' u).open' a = TTerm.absList σs' (u.openRec σs'.length a) := by
        simpa [TTerm.open'_eq_openRec] using absList_openRec σs' u 0 a
      have hu'_lc : (TTerm.absList σs' (u.openRec σs'.length a)).LC := by
        rw [← hopen]
        exact (TTerm.lcAt_open_iff ha_lc).mpr ((TTerm.lc_abs_iff σ _).mp hu)
      have hrest := ih hlen hu'_lc has_lc
      rw [hopen] at hmulti1
      have hsub := substBvars_cons_eq_openRec ha_lc as 0 (by simpa using hu_lc)
      rw [Nat.zero_add, hlen] at hsub
      rw [hsub]
      exact hmulti1.trans hrest

/-- Opening an `IsBetaEtaLongNF` `absList σs u` with fresh distinct variables of types `σs`
produces an `IsBetaEtaLongNF` term of the residual type. -/
theorem IsBetaEtaLongNF.openBvars_of_absList [DecidableEq V] {sig : Signature S F V}
    {σs : List (Ty S)} {τ : Ty S} {u : TTerm S F V} {ys : List V}
    (hbel : IsBetaEtaLongNF sig (TTerm.absList σs u))
    (hty : HasType sig (TTerm.absList σs u) (arrowList σs τ))
    (hlen : ys.length = σs.length)
    (hty_ys : ∀ i (hi : i < ys.length), sig.tyV ys[i] = σs[i]'(hlen ▸ hi))
    (hnodup : ys.Nodup) (hfresh : ∀ y ∈ ys, y ∉ u.fvVars) :
    IsBetaEtaLongNF sig (openBvars ys u) ∧ HasType sig (openBvars ys u) τ := by
  induction σs generalizing ys u with
  | nil =>
    cases ys with
    | nil => simpa [openBvars] using ⟨hbel, hty⟩
    | cons _ _ => simp at hlen
  | cons σ σs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [TTerm.absList_cons] at hbel hty
      rw [arrowList_cons] at hty
      have hyτ : sig.tyV y = σ := hty_ys 0 (by simp)
      have hy_not_abs : y ∉ (TTerm.absList σs' u).fvVars := by
        have hfv : (TTerm.absList σs' u).fvVars = u.fvVars := by
          clear hbel hty hlen hty_ys hnodup hfresh ih
          induction σs' with
          | nil => rfl
          | cons _ _ _ => simp [TTerm.absList_cons, TTerm.fvVars_abs]
        rw [hfv]
        exact hfresh y List.mem_cons_self
      have hbody_bel := hbel.abs_inv y hyτ hy_not_abs
      obtain ⟨τ', heq, hbody_ty⟩ := hty.abs_inv
      cases (Ty.arrow.inj heq).2
      have hbody_ty' := hbody_ty y hyτ hy_not_abs
      have hopen : (TTerm.absList σs' u).open' (.fvar (.inr y)) =
          TTerm.absList σs' (u.openRec σs'.length (.fvar (.inr y))) := by
        simpa [TTerm.open'_eq_openRec] using absList_openRec σs' u 0 (.fvar (.inr y))
      rw [hopen] at hbody_bel hbody_ty'
      have hnodup' : ys'.Nodup := (List.nodup_cons.mp hnodup).2
      have hynot_ys' : y ∉ ys' := (List.nodup_cons.mp hnodup).1
      have hfresh' : ∀ z ∈ ys', z ∉ (u.openRec σs'.length (.fvar (.inr y))).fvVars := by
        intro z hz hm
        have hsub := TTerm.fvVars_openRec_subset u (.fvar (.inr y)) σs'.length hm
        simp only [Finset.mem_union, TTerm.fvVars_var, Finset.mem_singleton] at hsub
        rcases hsub with hzu | rfl
        · exact hfresh z (List.mem_cons_of_mem _ hz) hzu
        · exact hynot_ys' hz
      have hty_ys' : ∀ i (hi : i < ys'.length), sig.tyV ys'[i] = σs'[i]'(hlen ▸ hi) :=
        fun i hi ↦ hty_ys (i + 1) (by simp [hi])
      have hres := ih hbody_bel hbody_ty' hlen hty_ys' hnodup' hfresh'
      have hu_lc : u.LcAt (0 + ys'.length + 1) = true := by
        have h1 := (lcAt_absList_iff (σ :: σs') u 0).mp hbel.lc
        simpa [hlen] using h1
      have heq_open : openBvars (y :: ys') u =
          openBvars ys' (u.openRec σs'.length (.fvar (.inr y))) := by
        simp only [openBvars, List.map_cons]
        have hsub := substBvars_cons_eq_openRec (TTerm.lc_fvar (.inr y))
          (ys'.map (fun z ↦ .fvar (.inr z))) 0 (by simpa using hu_lc)
        simpa [List.length_map, hlen] using hsub
      rwa [heq_open]

/-- **Definition 4** (`main.tex:579-593`): a meta-substitution $\theta$ on domain `W` with arity
function `ar`. For each $x \in W$, `body x` is the body $u$ of
$\theta(x) = \langle y_1, \dots, y_{\mathrm{ar}(x)} \rangle u$. -/
@[ext]
structure MetaSubst (sig : Signature S F V) (W : Finset V) (ar : V → ℕ) where
  /-- Body $u$ of $\theta(x) = \langle y_1, \dots, y_{\mathrm{ar}(x)} \rangle u$. -/
  body : V → TTerm S F V
  /-- Every variable $x \in W$ has type arity at least `ar x`. -/
  ar_le : ∀ x ∈ W, ar x ≤ typeArity (sig.tyV x)
  /-- Typing $\lambda y_1, \dots, y_{\mathrm{ar}(x)}.\,u : \tau_V(x)$ for every $x \in W$. -/
  hasType : ∀ x ∈ W,
    HasType sig (TTerm.absList ((argTypes (sig.tyV x)).take (ar x)) (body x)) (sig.tyV x)

namespace MetaSubst

variable {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}

/-- The $\lambda$-abstraction $\lambda y_1, \dots, y_{\mathrm{ar}(x)}.\,u$ corresponding to
$\theta(x) = \langle y_1, \dots, y_{\mathrm{ar}(x)} \rangle u$. -/
@[expose] def toAbs (θ : MetaSubst sig W ar) (x : V) : TTerm S F V :=
  TTerm.absList ((argTypes (sig.tyV x)).take (ar x)) (θ.body x)

theorem toAbs_eq_absList (θ : MetaSubst sig W ar) (x : V) :
    θ.toAbs x = TTerm.absList ((argTypes (sig.tyV x)).take (ar x)) (θ.body x) := rfl

/-- Image $\mathrm{Im}(\theta) = \{ \lambda y_1, \dots, y_{\mathrm{ar}(x)}.\,u \mid
x \in \mathrm{Dom}(\theta) \}$ (`main.tex:588-590`). -/
@[expose] def im (θ : MetaSubst sig W ar) : Set (TTerm S F V) :=
  { t | ∃ x ∈ W, θ.toAbs x = t }

/-- Free variables $\mathrm{FV}(\theta) = \bigcup \{ \mathrm{FV}(s) \mid s \in \mathrm{Im}(\theta)
\}$ (`main.tex:591`). -/
@[expose] def fv [DecidableEq V] (θ : MetaSubst sig W ar) : Finset V :=
  W.biUnion (fun x ↦ (θ.toAbs x).fvVars)

/-- Local closure at depth `ar x` of `θ.body x` for $x \in W$. -/
theorem body_lcAt (θ : MetaSubst sig W ar) {x : V} (hx : x ∈ W) :
    (θ.body x).LcAt (ar x) = true := by
  have hlc := (lcAt_absList_iff ((argTypes (sig.tyV x)).take (ar x)) (θ.body x) 0).mp
    (θ.hasType x hx).lc
  have hlen : ((argTypes (sig.tyV x)).take (ar x)).length = ar x := by
    rw [List.length_take]
    exact Nat.min_eq_left (θ.ar_le x hx)
  simpa [hlen] using hlc

/-- **Definition 8** (`main.tex:784-787`): ordinary substitution $\theta^\lambda$ on domain `W`
mapping each $x \in W$ to $\lambda y_1, \dots, y_{\mathrm{ar}(x)}.\,u$. -/
@[expose] def toSubst [DecidableEq V] (θ : MetaSubst sig W ar) : Subst sig where
  dom := W
  toFun x := if x ∈ W then θ.toAbs x else .fvar (.inr x)
  map_notMem x hx := by simp [hx]
  hasType x := by
    by_cases hx : x ∈ W
    · simp only [hx, ↓reduceIte]; exact θ.hasType x hx
    · simp only [hx, ↓reduceIte]; exact HasType.fvar (.inr x)

@[simp] theorem toSubst_dom [DecidableEq V] (θ : MetaSubst sig W ar) : θ.toSubst.dom = W := rfl

theorem toSubst_im [DecidableEq V] (θ : MetaSubst sig W ar) : θ.toSubst.im = θ.im := by
  ext t
  rw [Subst.mem_im_iff]
  simp only [MetaSubst.im, toSubst, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [hx]⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [hx]⟩

theorem toSubst_toFun_of_mem [DecidableEq V] (θ : MetaSubst sig W ar) {x : V} (hx : x ∈ W) :
    θ.toSubst.toFun x = θ.toAbs x := by
  simp [toSubst, hx]

end MetaSubst

/-- Structurally recursive spine helper for meta-substitution application $s\theta$
(Definition 4, `main.tex:594-610`). -/
@[expose] def metaSubstSpine [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    (θ : MetaSubst sig W ar) : TTerm S F V → List (TTerm S F V) → TTerm S F V
  | .app A B, acc => metaSubstSpine θ A (metaSubstSpine θ B [] :: acc)
  | .abs σ M, acc => (TTerm.abs σ (metaSubstSpine θ M [])).multiApp acc
  | .fvar (.inr x), acc =>
    if x ∈ W ∧ ar x ≤ acc.length then
      (substBvars (acc.take (ar x)) 0 (θ.body x)).multiApp (acc.drop (ar x))
    else
      (TTerm.fvar (.inr x)).multiApp acc
  | .fvar (.inl f), acc => (TTerm.fvar (.inl f)).multiApp acc
  | .bvar i, acc => (TTerm.bvar i).multiApp acc

/-- **Definition 4** (`main.tex:594-610`): application $s\theta$ of a meta-substitution $\theta$
to a term $s$. -/
@[expose] def metaSubst [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    (θ : MetaSubst sig W ar) (t : TTerm S F V) : TTerm S F V :=
  metaSubstSpine θ t []

theorem metaSubstSpine_multiApp [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} (θ : MetaSubst sig W ar) (M : TTerm S F V) (args acc : List (TTerm S F V)) :
    metaSubstSpine θ (M.multiApp args) acc =
      metaSubstSpine θ M (args.map (metaSubst θ) ++ acc) := by
  induction args generalizing M acc with
  | nil => rfl
  | cons a as ih =>
    simp only [TTerm.multiApp_cons, ih, metaSubstSpine, metaSubst, List.map_cons, List.cons_append]

theorem metaSubst_abs [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    (θ : MetaSubst sig W ar) (σ : Ty S) (M : TTerm S F V) :
    metaSubst θ (.abs σ M) = .abs σ (metaSubst θ M) := rfl

theorem metaSubst_fun_multiApp [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    (θ : MetaSubst sig W ar) (f : F) (args : List (TTerm S F V)) :
    metaSubst θ ((TTerm.fvar (.inl f)).multiApp args) =
      (TTerm.fvar (.inl f)).multiApp (args.map (metaSubst θ)) := by
  simp [metaSubst, metaSubstSpine_multiApp, metaSubstSpine]

theorem metaSubst_var_multiApp_notMem [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} (θ : MetaSubst sig W ar) {x : V} (hx : x ∉ W) (args : List (TTerm S F V)) :
    metaSubst θ ((TTerm.fvar (.inr x)).multiApp args) =
      (TTerm.fvar (.inr x)).multiApp (args.map (metaSubst θ)) := by
  simp [metaSubst, metaSubstSpine_multiApp, metaSubstSpine, hx]

theorem metaSubst_var_multiApp_mem [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} (θ : MetaSubst sig W ar) {x : V} (hx : x ∈ W) {args : List (TTerm S F V)}
    (hle : ar x ≤ args.length) :
    metaSubst θ ((TTerm.fvar (.inr x)).multiApp args) =
      (substBvars ((args.map (metaSubst θ)).take (ar x)) 0 (θ.body x)).multiApp
        ((args.map (metaSubst θ)).drop (ar x)) := by
  simp [metaSubst, metaSubstSpine_multiApp, metaSubstSpine, hx, hle]

theorem metaSubst_var_multiApp_eq [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} (θ : MetaSubst sig W ar) {x : V} (hx : x ∈ W) {args : List (TTerm S F V)}
    (heq : ar x = args.length) :
    metaSubst θ ((TTerm.fvar (.inr x)).multiApp args) =
      substBvars (args.map (metaSubst θ)) 0 (θ.body x) := by
  rw [metaSubst_var_multiApp_mem θ hx (le_of_eq heq), heq]
  have h1 : (args.map (metaSubst θ)).take args.length = args.map (metaSubst θ) :=
    List.take_of_length_le (by simp)
  have h2 : (args.map (metaSubst θ)).drop args.length = [] :=
    List.drop_of_length_le (by simp)
  rw [h1, h2, TTerm.multiApp_nil]

theorem metaSubstSpine_openRec_var [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} (θ : MetaSubst sig W ar) (t : TTerm S F V) (acc : List (TTerm S F V)) (k : ℕ)
    {z : V} (hz : z ∉ W) :
    (metaSubstSpine θ t acc).openRec k (.fvar (.inr z)) =
      metaSubstSpine θ (t.openRec k (.fvar (.inr z)))
        (acc.map (·.openRec k (.fvar (.inr z)))) := by
  induction t generalizing acc k with
  | app A B ihA ihB =>
    simp only [metaSubstSpine, TTerm.openRec_app]
    rw [ihA _ k, List.map_cons, ihB [] k]
    rfl
  | abs σ M ih =>
    simp only [metaSubstSpine, TTerm.openRec_multiApp, TTerm.openRec_abs]
    rw [ih [] (k + 1)]
    rfl
  | fvar h =>
    cases h with
    | inl f => simp [metaSubstSpine, TTerm.openRec_multiApp]
    | inr x =>
      simp only [metaSubstSpine, TTerm.openRec_fvar, List.length_map]
      split_ifs with hcond
      · rw [TTerm.openRec_multiApp, List.map_drop]
        congr 1
        have htake_len : (acc.take (ar x)).length = ar x := by
          rw [List.length_take, min_eq_left hcond.2]
        have hu_lc : (θ.body x).LcAt (0 + (acc.take (ar x)).length) = true := by
          simpa [htake_len] using θ.body_lcAt hcond.1
        simpa [List.map_take] using
          substBvars_openRec_fvar (acc.take (ar x)) 0 k (.inr z) hu_lc
      · rw [TTerm.openRec_multiApp]
        rfl
  | bvar i =>
    simp only [metaSubstSpine, TTerm.openRec_multiApp, TTerm.openRec_bvar]
    by_cases hki : k = i
    · subst hki; simp [metaSubstSpine, hz]
    · simp [metaSubstSpine, hki]

/-- Meta-substitution commutes with opening by a variable outside `W`. -/
theorem metaSubst_open_var [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    (θ : MetaSubst sig W ar) (M : TTerm S F V) {z : V} (hz : z ∉ W) :
    metaSubst θ (M.open' (.fvar (.inr z))) = (metaSubst θ M).open' (.fvar (.inr z)) := by
  simpa [metaSubst, TTerm.open'_eq_openRec] using (metaSubstSpine_openRec_var θ M [] 0 hz).symm

/-- Meta-substitution acts as the identity on terms whose free variables are disjoint from `W`. -/
theorem metaSubst_eq_self_of_disjoint [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} (θ : MetaSubst sig W ar) {t : TTerm S F V} (hdisj : Disjoint t.fvVars W) :
    metaSubst θ t = t := by
  have hgen : ∀ (s : TTerm S F V) (acc : List (TTerm S F V)),
      Disjoint s.fvVars W → metaSubstSpine θ s acc = s.multiApp acc := by
    intro s
    induction s with
    | bvar _ => intro _ _; rfl
    | fvar h =>
      intro acc hd
      cases h with
      | inl _ => rfl
      | inr x =>
        have hx : x ∉ W := Finset.disjoint_left.mp hd (by simp [TTerm.fvVars_var])
        simp [metaSubstSpine, hx]
    | abs σ M ih =>
      intro acc hd
      simp only [metaSubstSpine]
      rw [ih [] (by simpa [TTerm.fvVars_abs] using hd), TTerm.multiApp_nil]
    | app A B ihA ihB =>
      intro acc hd
      rw [TTerm.fvVars_app, Finset.disjoint_union_left] at hd
      simp only [metaSubstSpine]
      rw [ihB [] hd.2, TTerm.multiApp_nil, ihA _ hd.1]
      rfl
  simpa [metaSubst] using hgen t [] hdisj

/-- Applying $\theta^\lambda$ reduces via multi-step $\beta$-reduction to applying $\theta$ on any
well-typed $\beta$-normal term satisfying `HasMinArity sig W ar`. -/
theorem toSubst_apply_fullBeta_metaSubst [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} (θ : MetaSubst sig W ar) {s : TTerm S F V} {τ : Ty S} (ht : HasType sig s τ)
    (hnf : IsBetaNF s) (hmin : HasMinArity sig W ar s) :
    Relation.ReflTransGen FullBetaStep (θ.toSubst.apply s) (metaSubst θ s) := by
  have : Infinite V := sig.infinite_var
  induction hn : s.size using Nat.strong_induction_on generalizing s τ with
  | ind n ih =>
    have hdecomp := s.multiApp_spineHead_spineArgs
    have hhd_is := s.isHeadTerm_spineHead
    generalize hsh : s.spineHead = sh at hdecomp hhd_is
    generalize hsa : s.spineArgs = sa at hdecomp
    rw [← hdecomp] at ht hnf hmin hn ⊢
    cases sh with
    | bvar _ =>
      obtain ⟨_, hbad, _⟩ := HasType.multiApp_iff.mp ht
      cases hbad
    | app _ _ => exact hhd_is.elim
    | abs σ M =>
      cases sa with
      | nil =>
        rw [TTerm.multiApp_nil] at ht hnf hmin hn ⊢
        obtain ⟨τ', rfl, hbody⟩ := ht.abs_inv
        obtain ⟨z, hzτ, hznot⟩ := sig.exists_fresh_var σ
          (W ∪ M.fvVars ∪ (θ.toSubst.apply M).fvVars ∪ (metaSubst θ M).fvVars)
        have hzW : z ∉ W := fun hm ↦ hznot (by simp [hm])
        have hzM : z ∉ M.fvVars := fun hm ↦ hznot (by simp [hm])
        have hzL : z ∉ (θ.toSubst.apply M).fvVars := fun hm ↦ hznot (by simp [hm])
        have hzR : z ∉ (metaSubst θ M).fvVars := fun hm ↦ hznot (by simp [hm])
        have hsz : (M.open' (.fvar (.inr z))).size < n := by
          rw [TTerm.size_open_fvar, ← hn]; simp
        have hstep := ih _ hsz (hbody z hzτ hzM) (IsBetaNF.abs_iff.mp hnf z hzM)
          (hmin.abs_inv hzτ hzW hzM) rfl
        rw [θ.toSubst.apply_open_var (by simpa [MetaSubst.toSubst] using hzW) M,
            metaSubst_open_var θ M hzW] at hstep
        rw [Subst.apply_abs, metaSubst_abs]
        exact FullBetaStep.steps_abs_of_var σ hzL hzR hstep
      | cons a as =>
        exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil a as) ht.lc hnf).elim
    | fvar h =>
      obtain ⟨σs, hhd_ty, hfa⟩ := HasType.multiApp_iff.mp ht
      have hargs_nf := (IsBetaNF.fvar_multiApp_iff ht.lc).mp hnf
      have harg_steps : List.Forall₂ (Relation.ReflTransGen FullBetaStep)
          (sa.map θ.toSubst.apply) (sa.map (metaSubst θ)) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ ↦ ?_⟩
        have hti := (List.forall₂_iff_get.mp hfa).2 i hi (hfa.length_eq ▸ hi)
        have hsz : sa[i].size < n := by
          rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ (List.getElem_mem hi)
        exact ih _ hsz hti (hargs_nf _ (List.getElem_mem hi))
          (hmin.arg_inv (show (TTerm.fvar h).IsHeadTerm from trivial) (List.getElem_mem hi)) rfl
      have hargs_lc : ∀ b ∈ sa.map θ.toSubst.apply, b.LC := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        exact θ.toSubst.apply_lc (((TTerm.lc_multiApp_iff _ _).mp ht.lc).2 a ha)
      have hargs'_lc : ∀ b ∈ sa.map (metaSubst θ), b.LC := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hi' : i < sa.length := by simpa using hi
        have h1 := (List.forall₂_iff_get.mp harg_steps).2 i (by simpa using hi) hi
        simp only [List.get_eq_getElem, List.getElem_map] at h1
        have h0_lc : (θ.toSubst.apply (sa[i]'hi')).LC :=
          hargs_lc _ (List.mem_map_of_mem (List.getElem_mem hi'))
        have hlc_r : ∀ {A B : TTerm S F V}, A.LC → Relation.ReflTransGen FullBetaStep A B → B.LC :=
          fun hA hr ↦ by
            induction hr with
            | refl => exact hA
            | tail _ step _ => exact step.lc_r
        simpa only [List.getElem_map] using hlc_r h0_lc h1
      cases h with
      | inl f =>
        rw [Subst.apply_multiApp, Subst.apply_fun, metaSubst_fun_multiApp]
        exact FullBetaStep.steps_multiApp .refl (TTerm.lc_fvar (.inl f)) harg_steps hargs_lc
      | inr x =>
        by_cases hxW : x ∈ W
        · have hle : ar x ≤ sa.length := hmin x hxW sa (SubtermAvoiding.refl _)
          rw [Subst.apply_multiApp, Subst.apply_var, θ.toSubst_toFun_of_mem hxW,
              metaSubst_var_multiApp_mem θ hxW hle]
          have hstep1 : Relation.ReflTransGen FullBetaStep
              ((θ.toAbs x).multiApp (sa.map θ.toSubst.apply))
              ((θ.toAbs x).multiApp (sa.map (metaSubst θ))) :=
            FullBetaStep.steps_multiApp .refl (θ.hasType x hxW).lc harg_steps hargs_lc
          have hsplit : sa.map (metaSubst θ) =
              (sa.map (metaSubst θ)).take (ar x) ++ (sa.map (metaSubst θ)).drop (ar x) :=
            (List.take_append_drop (ar x) _).symm
          have htake_len : ((sa.map (metaSubst θ)).take (ar x)).length =
              ((argTypes (sig.tyV x)).take (ar x)).length := by
            rw [List.length_take, List.length_map, min_eq_left hle, List.length_take]
            exact (Nat.min_eq_left (θ.ar_le x hxW)).symm
          have hstep2 : Relation.ReflTransGen FullBetaStep
              ((θ.toAbs x).multiApp ((sa.map (metaSubst θ)).take (ar x)))
              (substBvars ((sa.map (metaSubst θ)).take (ar x)) 0 (θ.body x)) :=
            absList_multiApp_beta_steps htake_len (θ.hasType x hxW).lc
              (fun b hb ↦ hargs'_lc b (List.mem_of_mem_take hb))
          have hstep3 : Relation.ReflTransGen FullBetaStep
              ((θ.toAbs x).multiApp (sa.map (metaSubst θ)))
              ((substBvars ((sa.map (metaSubst θ)).take (ar x)) 0 (θ.body x)).multiApp
                ((sa.map (metaSubst θ)).drop (ar x))) := by
            conv_lhs => rw [hsplit, TTerm.multiApp_append]
            exact FullBetaStep.steps_multiApp_left hstep2
              (fun b hb ↦ hargs'_lc b (List.mem_of_mem_drop hb))
          exact hstep1.trans hstep3
        · rw [Subst.apply_multiApp, Subst.apply_var,
              θ.toSubst.map_notMem x (by simpa [MetaSubst.toSubst] using hxW),
              metaSubst_var_multiApp_notMem θ hxW]
          exact FullBetaStep.steps_multiApp .refl (TTerm.lc_fvar (.inr x)) harg_steps hargs_lc

/-- Typing preservation for meta-substitution application on well-typed $\beta$-normal terms
satisfying `HasMinArity`. -/
theorem hasType_metaSubst [DecidableEq V] {sig : Signature S F V} {W : Finset V} {ar : V → ℕ}
    (θ : MetaSubst sig W ar) {s : TTerm S F V} {τ : Ty S} (ht : HasType sig s τ)
    (hnf : IsBetaNF s) (hmin : HasMinArity sig W ar s) :
    HasType sig (metaSubst θ s) τ :=
  (θ.toSubst.apply_hasType ht).fullBeta_steps_preserves
    (toSubst_apply_fullBeta_metaSubst θ ht hnf hmin)

end STMRSMetaSubst

/-! ### STMRSs (Def. 5), Well-Behavedness (Defs. 6–7), and `γ^{-λ}` (Def. 8) -/

section WellBehaved

variable {S : Type u} {F : Type v} {V : Type w}

/-- **Definition 5** (`main.tex:647-649`): a simply-typed meta-substitution rewrite system (STMRS)
is a set of STMRS rules. -/
@[expose] def IsSTMRS [DecidableEq V] (sig : Signature S F V) (R : Set (Rule S F V)) : Prop :=
  ∀ rule ∈ R, IsSTMRSRule sig rule

/-- **Definition 5** (`main.tex:654-655`): single-step STMRS rewriting $s \Rightarrow_{\mathcal{R}}
t$. -/
@[expose] def STMRSStep [DecidableEq F] [DecidableEq V] (sig : Signature S F V)
    (R : Set (Rule S F V)) (s t : TTerm S F V) : Prop :=
  ∃ rule ∈ R, ∃ (ar : V → ℕ), IsConsistentArity sig rule ar ∧
    ∃ (C : Ctx S F V) (θ : MetaSubst sig rule.lhs.fvVars ar),
      C.LC ∧ s = C.fill sig (metaSubst θ rule.lhs) ∧ t = C.fill sig (metaSubst θ rule.rhs)

/-- **Definition 5** (`main.tex:660-661`): $\beta$-normalization step $s \Rightarrow_\beta^! t$
($s \to_\beta^* t$ with $t \in \mathrm{NF}(\beta)$). -/
@[expose] def BetaNormStep (s t : TTerm S F V) : Prop :=
  Relation.ReflTransGen FullBetaStep s t ∧ IsBetaNF t

/-- Relational composition $R_1 \cdot R_2$: there exists $u$ with $R_1\,s\,u$ and $R_2\,u\,t$. -/
@[expose] def RelComp {α : Type*} (R₁ R₂ : α → α → Prop) (s t : α) : Prop :=
  ∃ u, R₁ s u ∧ R₂ u t

/-- **Definition 6** (`main.tex:703-726`): *well-behaved* terms with respect to variable set `W`
and arity function `ar`. -/
inductive IsWellBehavedTerm [DecidableEq V] (sig : Signature S F V) (W : Finset V) (ar : V → ℕ) :
    TTerm S F V → Prop
  /-- $\lambda x. s$ is well-behaved if $s$ is well-behaved (cofinitely in fresh $x \notin L$). -/
  | abs (σ τ : Ty S) (M : TTerm S F V) (L : Finset V) :
      HasType sig (.abs σ M) (σ ⤳ τ) →
      (∀ x : V, sig.tyV x = σ → x ∉ L → IsWellBehavedTerm sig W ar (M.open' (.fvar (.inr x)))) →
      IsWellBehavedTerm sig W ar (.abs σ M)
  /-- $h\,s_1 \cdots s_n$ of sort type with $h \in \mathcal{F} \cup (\mathcal{V} \setminus W)$
  and all $s_i$ well-behaved. -/
  | headApp (h : F ⊕ V) (args : List (TTerm S F V)) (ι : S) :
      (∀ x, h = .inr x → x ∉ W) →
      HasType sig ((TTerm.fvar h).multiApp args) (.base ι) →
      (∀ a ∈ args, IsWellBehavedTerm sig W ar a) →
      IsWellBehavedTerm sig W ar ((TTerm.fvar h).multiApp args)
  /-- $x\,s_1 \cdots s_n$ with $x \in W$, where the first $\mathrm{ar}(x)$ arguments have head
  form $h_i\,t_1 \cdots t_{m_i}$ with all $t_j$ well-behaved, and the remaining arguments are
  well-behaved. -/
  | varApp (x : V) (args : List (TTerm S F V)) (τ : Ty S) :
      x ∈ W →
      HasType sig ((TTerm.fvar (.inr x)).multiApp args) τ →
      (∀ (i : ℕ) (hi : i < args.length), i < ar x → ∃ hd : F ⊕ V, args[i].spineHead = .fvar hd) →
      (∀ (i : ℕ) (hi : i < args.length), i < ar x →
        ∀ t ∈ args[i].spineArgs, IsWellBehavedTerm sig W ar t) →
      (∀ (i : ℕ) (hi : i < args.length), ar x ≤ i → IsWellBehavedTerm sig W ar args[i]) →
      IsWellBehavedTerm sig W ar ((TTerm.fvar (.inr x)).multiApp args)

/-- **Definition 6** (`main.tex:703-726`): *quasi-well-behaved* terms with respect to variable set
`W` and arity function `ar`. -/
inductive IsQuasiWellBehavedTerm [DecidableEq V] (sig : Signature S F V) (W : Finset V)
    (ar : V → ℕ) : TTerm S F V → Prop
  /-- $\lambda x. s$ is quasi-well-behaved if $s$ is quasi-well-behaved. -/
  | abs (σ τ : Ty S) (M : TTerm S F V) (L : Finset V) :
      HasType sig (.abs σ M) (σ ⤳ τ) →
      (∀ x : V, sig.tyV x = σ → x ∉ L →
        IsQuasiWellBehavedTerm sig W ar (M.open' (.fvar (.inr x)))) →
      IsQuasiWellBehavedTerm sig W ar (.abs σ M)
  /-- $h\,s_1 \cdots s_n$ of sort type with $h \in \mathcal{F} \cup (\mathcal{V} \setminus W)$
  and all $s_i$ quasi-well-behaved. -/
  | headApp (h : F ⊕ V) (args : List (TTerm S F V)) (ι : S) :
      (∀ x, h = .inr x → x ∉ W) →
      HasType sig ((TTerm.fvar h).multiApp args) (.base ι) →
      (∀ a ∈ args, IsQuasiWellBehavedTerm sig W ar a) →
      IsQuasiWellBehavedTerm sig W ar ((TTerm.fvar h).multiApp args)
  /-- $x\,s_1 \cdots s_n$ with $x \in W$ and all $s_i$ quasi-well-behaved (bullet 3). -/
  | varAppAll (x : V) (args : List (TTerm S F V)) (τ : Ty S) :
      x ∈ W →
      HasType sig ((TTerm.fvar (.inr x)).multiApp args) τ →
      (∀ a ∈ args, IsQuasiWellBehavedTerm sig W ar a) →
      IsQuasiWellBehavedTerm sig W ar ((TTerm.fvar (.inr x)).multiApp args)
  /-- $x\,s_1 \cdots s_n$ with $x \in W$, where the first $\mathrm{ar}(x)$ arguments have head
  form $h_i\,t_1 \cdots t_{m_i}$ with all $t_j$ quasi-well-behaved, and the remaining arguments are
  quasi-well-behaved (bullet 4). -/
  | varAppHead (x : V) (args : List (TTerm S F V)) (τ : Ty S) :
      x ∈ W →
      HasType sig ((TTerm.fvar (.inr x)).multiApp args) τ →
      (∀ (i : ℕ) (hi : i < args.length), i < ar x → ∃ hd : F ⊕ V, args[i].spineHead = .fvar hd) →
      (∀ (i : ℕ) (hi : i < args.length), i < ar x →
        ∀ t ∈ args[i].spineArgs, IsQuasiWellBehavedTerm sig W ar t) →
      (∀ (i : ℕ) (hi : i < args.length), ar x ≤ i → IsQuasiWellBehavedTerm sig W ar args[i]) →
      IsQuasiWellBehavedTerm sig W ar ((TTerm.fvar (.inr x)).multiApp args)

/-- Every well-behaved term is quasi-well-behaved. -/
theorem IsWellBehavedTerm.toQuasi [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {t : TTerm S F V} (h : IsWellBehavedTerm sig W ar t) :
    IsQuasiWellBehavedTerm sig W ar t := by
  induction h with
  | abs σ τ M L ht _ ih => exact .abs σ τ M L ht ih
  | headApp h args ι hnot ht _ ih => exact .headApp h args ι hnot ht ih
  | varApp x args τ hx ht h1 _ _ ih1 ih2 => exact .varAppHead x args τ hx ht h1 ih1 ih2

/-- Every well-behaved term is well-typed. -/
theorem IsWellBehavedTerm.hasType [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {t : TTerm S F V} (h : IsWellBehavedTerm sig W ar t) :
    ∃ τ, HasType sig t τ := by
  cases h with
  | abs σ τ _ _ ht _ => exact ⟨σ ⤳ τ, ht⟩
  | headApp _ _ ι _ ht _ => exact ⟨.base ι, ht⟩
  | varApp _ _ τ _ ht _ _ _ => exact ⟨τ, ht⟩

/-- Every quasi-well-behaved term is well-typed. -/
theorem IsQuasiWellBehavedTerm.hasType [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {t : TTerm S F V} (h : IsQuasiWellBehavedTerm sig W ar t) :
    ∃ τ, HasType sig t τ := by
  cases h with
  | abs σ τ _ _ ht _ => exact ⟨σ ⤳ τ, ht⟩
  | headApp _ _ ι _ ht _ => exact ⟨.base ι, ht⟩
  | varAppAll _ _ τ _ ht _ => exact ⟨τ, ht⟩
  | varAppHead _ _ τ _ ht _ _ _ => exact ⟨τ, ht⟩

private theorem spineHead_substVar_fvar [DecidableEq V] {t : TTerm S F V} {hd : F ⊕ V}
    (hsh : t.spineHead = .fvar hd) (y z : V) :
    (∃ hd' : F ⊕ V, (t.substVar y (.fvar (.inr z))).spineHead = .fvar hd') ∧
    (t.substVar y (.fvar (.inr z))).spineArgs =
      t.spineArgs.map (·.substVar y (.fvar (.inr z))) := by
  have hdecomp : t = (TTerm.fvar hd).multiApp t.spineArgs := by
    rw [← hsh]; exact t.multiApp_spineHead_spineArgs.symm
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [TTerm.substVar_multiApp]
  cases hd with
  | inl f =>
    exact ⟨⟨.inl f, by simp [TTerm.spineHead_multiApp]⟩, by simp [TTerm.spineArgs_multiApp]⟩
  | inr w =>
    by_cases hwy : w = y
    · subst hwy
      exact ⟨⟨.inr z, by simp [TTerm.spineHead_multiApp]⟩, by simp [TTerm.spineArgs_multiApp]⟩
    · exact ⟨⟨.inr w, by simp [hwy, TTerm.spineHead_multiApp]⟩,
        by simp [hwy, TTerm.spineArgs_multiApp]⟩

/-- Renaming a variable outside `W` to another variable of the same type outside `W` preserves
`IsWellBehavedTerm`. -/
theorem IsWellBehavedTerm.rename_outside [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {y z : V} (hyW : y ∉ W) (hzW : z ∉ W) (hty : sig.tyV y = sig.tyV z)
    {t : TTerm S F V} (h : IsWellBehavedTerm sig W ar t) :
    IsWellBehavedTerm sig W ar (t.substVar y (.fvar (.inr z))) := by
  have hσty : ∀ w : V, HasType sig (if w = y then .fvar (.inr z) else .fvar (.inr w))
      (sig.tyV w) := fun w ↦ by
    by_cases hwy : w = y
    · subst hwy; simp only [↓reduceIte]; rw [hty]; exact HasType.fvar (.inr z)
    · simp only [hwy, ↓reduceIte]; exact HasType.fvar (.inr w)
  induction h with
  | abs σ τ M L ht _ ih =>
    refine .abs σ τ (M.substVar y (.fvar (.inr z))) (L ∪ {y, z}) (ht.psubst hσty)
      fun w hwτ hwnot ↦ ?_
    have hwL : w ∉ L := fun hm ↦ hwnot (Finset.mem_union_left _ hm)
    have hwy : w ≠ y := fun heq ↦ hwnot (Finset.mem_union_right _ (by simp [heq]))
    have hstep := ih w hwτ hwL
    rwa [TTerm.substVar_open_var (Ne.symm hwy) (TTerm.lc_fvar _) M] at hstep
  | headApp hd args ι hnot ht _ ih =>
    rw [TTerm.substVar_multiApp]
    have ht' : HasType sig (((TTerm.fvar hd).substVar y (.fvar (.inr z))).multiApp
        (args.map (·.substVar y (.fvar (.inr z))))) (.base ι) := by
      rw [← TTerm.substVar_multiApp, TTerm.substVar_eq_psubst]
      exact ht.psubst hσty
    cases hd with
    | inl f =>
      refine .headApp (.inl f) _ ι (fun _ heq ↦ by cases heq) ht' fun b hb ↦ ?_
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact ih a ha
    | inr w =>
      by_cases hwy : w = y
      · subst hwy
        simp only [TTerm.substVar_var, ↓reduceIte] at ht' ⊢
        refine .headApp (.inr z) _ ι (fun _ heq ↦ by cases heq; exact hzW) ht' fun b hb ↦ ?_
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact ih a ha
      · simp only [TTerm.substVar_var, hwy, ↓reduceIte] at ht' ⊢
        refine .headApp (.inr w) _ ι (fun _ heq ↦ by cases heq; exact hnot w rfl) ht' fun b hb ↦ ?_
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact ih a ha
  | varApp x args τ hxW ht h1 _ _ ih1 ih2 =>
    have hxy : x ≠ y := fun heq ↦ hyW (heq ▸ hxW)
    have ht' : HasType sig ((TTerm.fvar (.inr x)).multiApp
        (args.map (·.substVar y (.fvar (.inr z))))) τ := by
      have hsub : HasType sig (((TTerm.fvar (.inr x)).multiApp args).substVar y (.fvar (.inr z)))
          τ := ht.psubst hσty
      simpa [TTerm.substVar_multiApp, hxy] using hsub
    rw [TTerm.substVar_multiApp]
    simp only [TTerm.substVar_var, hxy, ↓reduceIte]
    refine .varApp x _ τ hxW ht' (fun i hi hlt ↦ ?_) (fun i hi hlt b hb ↦ ?_) (fun i hi hge ↦ ?_)
    · simp only [List.length_map] at hi
      obtain ⟨hd, hsh⟩ := h1 i hi hlt
      simp only [List.getElem_map]
      exact (spineHead_substVar_fvar hsh y z).1
    · simp only [List.length_map] at hi
      obtain ⟨hd, hsh⟩ := h1 i hi hlt
      simp only [List.getElem_map] at hb
      change b ∈ (args[i].substVar y (.fvar (.inr z))).spineArgs at hb
      rw [(spineHead_substVar_fvar hsh y z).2] at hb
      rcases List.mem_map.mp hb with ⟨t, htm, rfl⟩
      exact ih1 i hi hlt t htm
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih2 i hi hge

/-- Renaming a variable outside `W` to another variable of the same type outside `W` preserves
`IsQuasiWellBehavedTerm`. -/
theorem IsQuasiWellBehavedTerm.rename_outside [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {ar : V → ℕ} {y z : V} (hyW : y ∉ W) (hzW : z ∉ W)
    (hty : sig.tyV y = sig.tyV z) {t : TTerm S F V} (h : IsQuasiWellBehavedTerm sig W ar t) :
    IsQuasiWellBehavedTerm sig W ar (t.substVar y (.fvar (.inr z))) := by
  have hσty : ∀ w : V, HasType sig (if w = y then .fvar (.inr z) else .fvar (.inr w))
      (sig.tyV w) := fun w ↦ by
    by_cases hwy : w = y
    · subst hwy; simp only [↓reduceIte]; rw [hty]; exact HasType.fvar (.inr z)
    · simp only [hwy, ↓reduceIte]; exact HasType.fvar (.inr w)
  induction h with
  | abs σ τ M L ht _ ih =>
    refine .abs σ τ (M.substVar y (.fvar (.inr z))) (L ∪ {y, z}) (ht.psubst hσty)
      fun w hwτ hwnot ↦ ?_
    have hwL : w ∉ L := fun hm ↦ hwnot (Finset.mem_union_left _ hm)
    have hwy : w ≠ y := fun heq ↦ hwnot (Finset.mem_union_right _ (by simp [heq]))
    have hstep := ih w hwτ hwL
    rwa [TTerm.substVar_open_var (Ne.symm hwy) (TTerm.lc_fvar _) M] at hstep
  | headApp hd args ι hnot ht _ ih =>
    rw [TTerm.substVar_multiApp]
    have ht' : HasType sig (((TTerm.fvar hd).substVar y (.fvar (.inr z))).multiApp
        (args.map (·.substVar y (.fvar (.inr z))))) (.base ι) := by
      rw [← TTerm.substVar_multiApp, TTerm.substVar_eq_psubst]
      exact ht.psubst hσty
    cases hd with
    | inl f =>
      refine .headApp (.inl f) _ ι (fun _ heq ↦ by cases heq) ht' fun b hb ↦ ?_
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact ih a ha
    | inr w =>
      by_cases hwy : w = y
      · subst hwy
        simp only [TTerm.substVar_var, ↓reduceIte] at ht' ⊢
        refine .headApp (.inr z) _ ι (fun _ heq ↦ by cases heq; exact hzW) ht' fun b hb ↦ ?_
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact ih a ha
      · simp only [TTerm.substVar_var, hwy, ↓reduceIte] at ht' ⊢
        refine .headApp (.inr w) _ ι (fun _ heq ↦ by cases heq; exact hnot w rfl) ht' fun b hb ↦ ?_
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact ih a ha
  | varAppAll x args τ hxW ht _ ih =>
    have hxy : x ≠ y := fun heq ↦ hyW (heq ▸ hxW)
    have ht' : HasType sig ((TTerm.fvar (.inr x)).multiApp
        (args.map (·.substVar y (.fvar (.inr z))))) τ := by
      have hsub : HasType sig (((TTerm.fvar (.inr x)).multiApp args).substVar y (.fvar (.inr z)))
          τ := ht.psubst hσty
      simpa [TTerm.substVar_multiApp, hxy] using hsub
    rw [TTerm.substVar_multiApp]
    simp only [TTerm.substVar_var, hxy, ↓reduceIte]
    refine .varAppAll x _ τ hxW ht' fun b hb ↦ ?_
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact ih a ha
  | varAppHead x args τ hxW ht h1 _ _ ih1 ih2 =>
    have hxy : x ≠ y := fun heq ↦ hyW (heq ▸ hxW)
    have ht' : HasType sig ((TTerm.fvar (.inr x)).multiApp
        (args.map (·.substVar y (.fvar (.inr z))))) τ := by
      have hsub : HasType sig (((TTerm.fvar (.inr x)).multiApp args).substVar y (.fvar (.inr z)))
          τ := ht.psubst hσty
      simpa [TTerm.substVar_multiApp, hxy] using hsub
    rw [TTerm.substVar_multiApp]
    simp only [TTerm.substVar_var, hxy, ↓reduceIte]
    refine .varAppHead x _ τ hxW ht' (fun i hi hlt ↦ ?_) (fun i hi hlt b hb ↦ ?_)
      (fun i hi hge ↦ ?_)
    · simp only [List.length_map] at hi
      obtain ⟨hd, hsh⟩ := h1 i hi hlt
      simp only [List.getElem_map]
      exact (spineHead_substVar_fvar hsh y z).1
    · simp only [List.length_map] at hi
      obtain ⟨hd, hsh⟩ := h1 i hi hlt
      simp only [List.getElem_map] at hb
      change b ∈ (args[i].substVar y (.fvar (.inr z))).spineArgs at hb
      rw [(spineHead_substVar_fvar hsh y z).2] at hb
      rcases List.mem_map.mp hb with ⟨t, htm, rfl⟩
      exact ih1 i hi hlt t htm
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih2 i hi hge

/-- Single-variable abstraction inversion for `IsWellBehavedTerm` (valid for any $x \notin W$ of
type $\sigma$). -/
theorem IsWellBehavedTerm.abs_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {σ : Ty S} {M : TTerm S F V} (h : IsWellBehavedTerm sig W ar (.abs σ M))
    {x : V} (hxτ : sig.tyV x = σ) (hxW : x ∉ W) :
    IsWellBehavedTerm sig W ar (M.open' (.fvar (.inr x))) := by
  generalize heq : TTerm.abs σ M = t at h
  cases h with
  | abs _ _ _ L _ hbody =>
    obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq
    obtain ⟨y, hyτ, hynot⟩ := sig.exists_fresh_var σ (L ∪ W ∪ M.fvVars)
    have hyL : y ∉ L := fun hm ↦ hynot (by simp [hm])
    have hyW : y ∉ W := fun hm ↦ hynot (by simp [hm])
    have hyM : y ∉ M.fvVars := fun hm ↦ hynot (by simp [hm])
    have hren := (hbody y hyτ hyL).rename_outside hyW hxW (hyτ.trans hxτ.symm)
    rwa [← TTerm.open_eq_substVar_open y hyM] at hren
  | headApp _ _ _ _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hhead; cases hhead
  | varApp _ _ _ _ _ _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hhead; cases hhead

/-- Single-variable abstraction inversion for `IsQuasiWellBehavedTerm` (valid for any
$x \notin W$ of type $\sigma$). -/
theorem IsQuasiWellBehavedTerm.abs_inv [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {σ : Ty S} {M : TTerm S F V} (h : IsQuasiWellBehavedTerm sig W ar (.abs σ M))
    {x : V} (hxτ : sig.tyV x = σ) (hxW : x ∉ W) :
    IsQuasiWellBehavedTerm sig W ar (M.open' (.fvar (.inr x))) := by
  generalize heq : TTerm.abs σ M = t at h
  cases h with
  | abs _ _ _ L _ hbody =>
    obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq
    obtain ⟨y, hyτ, hynot⟩ := sig.exists_fresh_var σ (L ∪ W ∪ M.fvVars)
    have hyL : y ∉ L := fun hm ↦ hynot (by simp [hm])
    have hyW : y ∉ W := fun hm ↦ hynot (by simp [hm])
    have hyM : y ∉ M.fvVars := fun hm ↦ hynot (by simp [hm])
    have hren := (hbody y hyτ hyL).rename_outside hyW hxW (hyτ.trans hxτ.symm)
    rwa [← TTerm.open_eq_substVar_open y hyM] at hren
  | headApp _ _ _ _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hhead; cases hhead
  | varAppAll _ _ _ _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hhead; cases hhead
  | varAppHead _ _ _ _ _ _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hhead; cases hhead

/-- Single-variable abstraction introduction for `IsWellBehavedTerm`. -/
theorem IsWellBehavedTerm.abs_of_var [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {σ τ : Ty S} {M : TTerm S F V} {x : V} (hxτ : sig.tyV x = σ) (hxW : x ∉ W)
    (hxM : x ∉ M.fvVars) (ht : HasType sig (M.open' (.fvar (.inr x))) τ)
    (h : IsWellBehavedTerm sig W ar (M.open' (.fvar (.inr x)))) :
    IsWellBehavedTerm sig W ar (.abs σ M) := by
  refine .abs σ τ M W (HasType.abs_of_var hxτ hxM ht) fun y hyτ hyW ↦ ?_
  have hren := h.rename_outside hxW hyW (hxτ.trans hyτ.symm)
  rwa [← TTerm.open_eq_substVar_open x hxM] at hren

/-- Single-variable abstraction introduction for `IsQuasiWellBehavedTerm`. -/
theorem IsQuasiWellBehavedTerm.abs_of_var [DecidableEq V] {sig : Signature S F V} {W : Finset V}
    {ar : V → ℕ} {σ τ : Ty S} {M : TTerm S F V} {x : V} (hxτ : sig.tyV x = σ) (hxW : x ∉ W)
    (hxM : x ∉ M.fvVars) (ht : HasType sig (M.open' (.fvar (.inr x))) τ)
    (h : IsQuasiWellBehavedTerm sig W ar (M.open' (.fvar (.inr x)))) :
    IsQuasiWellBehavedTerm sig W ar (.abs σ M) := by
  refine .abs σ τ M W (HasType.abs_of_var hxτ hxM ht) fun y hyτ hyW ↦ ?_
  have hren := h.rename_outside hxW hyW (hxτ.trans hyτ.symm)
  rwa [← TTerm.open_eq_substVar_open x hxM] at hren

/-- **Definition 7** (`main.tex:765-773`): a well-behaved STMRS rule $\ell \Rightarrow r$. -/
@[expose] def IsWellBehavedSTMRSRule [DecidableEq V] (sig : Signature S F V)
    (rule : Rule S F V) : Prop :=
  IsSTMRSRule sig rule ∧
  (∃ ι : S, HasType sig rule.lhs (.base ι) ∧ HasType sig rule.rhs (.base ι)) ∧
  ∃ ar : V → ℕ, IsConsistentArity sig rule ar ∧
    IsWellBehavedTerm sig rule.lhs.fvVars ar rule.lhs ∧
    IsQuasiWellBehavedTerm sig rule.lhs.fvVars ar rule.rhs

/-- **Definition 7** (`main.tex:774`): a well-behaved STMRS is a set of well-behaved STMRS
rules. -/
@[expose] def IsWellBehavedSTMRS [DecidableEq V] (sig : Signature S F V)
    (R : Set (Rule S F V)) : Prop :=
  ∀ rule ∈ R, IsWellBehavedSTMRSRule sig rule

/-- Every well-behaved STMRS rule is an EPRS rule (`main.tex:777-778`). -/
theorem IsWellBehavedSTMRSRule.toEPRSRule [DecidableEq V] {sig : Signature S F V}
    {rule : Rule S F V} (h : IsWellBehavedSTMRSRule sig rule) : IsEPRSRule sig rule := by
  rcases h with ⟨⟨_, hlnf, hrnf, hfv, ⟨f, args, hlhs⟩, hepat, _⟩, ⟨ι, hlty, hrty⟩, _⟩
  exact ⟨⟨ι, f, args, hlty, hrty, hlhs, hlnf, hrnf, hfv⟩, hepat⟩

/-- Every well-behaved STMRS can be viewed as an EPRS (`main.tex:777-778`). -/
theorem IsWellBehavedSTMRS.toEPRS [DecidableEq V] {sig : Signature S F V} {R : Set (Rule S F V)}
    (h : IsWellBehavedSTMRS sig R) : IsEPRS sig R :=
  fun rule hr ↦ (h rule hr).toEPRSRule

/-- Every well-behaved STMRS is an STMRS. -/
theorem IsWellBehavedSTMRS.toSTMRS [DecidableEq V] {sig : Signature S F V} {R : Set (Rule S F V)}
    (h : IsWellBehavedSTMRS sig R) : IsSTMRS sig R :=
  fun rule hr ↦ (h rule hr).1

/-- Strip `k` leading $\lambda$-abstractions from a term. -/
@[expose] def stripAbs : ℕ → TTerm S F V → TTerm S F V
  | 0, t => t
  | k + 1, .abs _ M => stripAbs k M
  | _ + 1, t => t

theorem stripAbs_absList (σs : List (Ty S)) (u : TTerm S F V) :
    stripAbs σs.length (TTerm.absList σs u) = u := by
  induction σs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- **Definition 8** (`main.tex:788-802`): the meta-substitution $\gamma^{-\lambda}$ associated
to a substitution $\gamma$ with $\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1})$, a
domain `W` (typically $\mathrm{FV}(\ell)$), and an arity function `ar`. -/
@[expose] def Subst.toMetaSubst [DecidableEq V] {sig : Signature S F V} (γ : Subst sig)
    (W : Finset V) (ar : V → ℕ) (har : ∀ x ∈ W, ar x ≤ typeArity (sig.tyV x))
    (hγ : ∀ t ∈ γ.im, IsBetaEtaLongNF sig t) : MetaSubst sig W ar where
  body x := stripAbs (ar x)
    (if x ∈ γ.dom then γ.toFun x else etaExpand (sig.tyV x) (.fvar (.inr x)))
  ar_le := har
  hasType x hx := by
    let tx := if x ∈ γ.dom then γ.toFun x else etaExpand (sig.tyV x) (.fvar (.inr x))
    have htx_ty : HasType sig tx (sig.tyV x) := by
      dsimp only [tx]
      split_ifs
      · exact γ.hasType x
      · exact HasType.etaExpand (HasType.fvar (.inr x))
    have htx_bel : IsBetaEtaLongNF sig tx := by
      dsimp only [tx]
      split_ifs with hxd
      · exact hγ _ ⟨x, hxd, rfl⟩
      · exact etaExpand_fvar_multiApp_isBetaEtaLongNF (args := [])
          (HasType.fvar (.inr x)) (by simp)
    obtain ⟨τ', hty_eq⟩ := exists_arrowList_take_argTypes (sig.tyV x) (har x hx)
    obtain ⟨u, hu⟩ := htx_bel.exists_absList (hty_eq ▸ htx_ty)
    have hlen : ((argTypes (sig.tyV x)).take (ar x)).length = ar x := by
      rw [List.length_take]
      exact Nat.min_eq_left (har x hx)
    have hstrip : stripAbs (ar x) tx = u := by
      rw [← hlen, hu, stripAbs_absList]
    change HasType sig (TTerm.absList ((argTypes (sig.tyV x)).take (ar x)) (stripAbs (ar x) tx))
      (sig.tyV x)
    rwa [hstrip, ← hu]

/-- For every $x \in W$, $(\gamma^{-\lambda})^\lambda(x) = \gamma(x)$ if
$x \in \mathrm{Dom}(\gamma)$, and $(\gamma^{-\lambda})^\lambda(x) = x{\uparrow^\eta}$
otherwise. -/
theorem Subst.toMetaSubst_toAbs [DecidableEq V] {sig : Signature S F V} (γ : Subst sig)
    (W : Finset V) (ar : V → ℕ) (har : ∀ x ∈ W, ar x ≤ typeArity (sig.tyV x))
    (hγ : ∀ t ∈ γ.im, IsBetaEtaLongNF sig t) {x : V} (hx : x ∈ W) :
    (γ.toMetaSubst W ar har hγ).toAbs x =
      if x ∈ γ.dom then γ.toFun x else etaExpand (sig.tyV x) (.fvar (.inr x)) := by
  let tx := if x ∈ γ.dom then γ.toFun x else etaExpand (sig.tyV x) (.fvar (.inr x))
  have htx_ty : HasType sig tx (sig.tyV x) := by
    dsimp only [tx]
    split_ifs
    · exact γ.hasType x
    · exact HasType.etaExpand (HasType.fvar (.inr x))
  have htx_bel : IsBetaEtaLongNF sig tx := by
    dsimp only [tx]
    split_ifs with hxd
    · exact hγ _ ⟨x, hxd, rfl⟩
    · exact etaExpand_fvar_multiApp_isBetaEtaLongNF (args := [])
        (HasType.fvar (.inr x)) (by simp)
  obtain ⟨τ', hty_eq⟩ := exists_arrowList_take_argTypes (sig.tyV x) (har x hx)
  obtain ⟨u, hu⟩ := htx_bel.exists_absList (hty_eq ▸ htx_ty)
  have hlen : ((argTypes (sig.tyV x)).take (ar x)).length = ar x := by
    rw [List.length_take]
    exact Nat.min_eq_left (har x hx)
  have hstrip : stripAbs (ar x) tx = u := by
    rw [← hlen, hu, stripAbs_absList]
  change TTerm.absList ((argTypes (sig.tyV x)).take (ar x)) (stripAbs (ar x) tx) = tx
  rw [hstrip, ← hu]

/-- The image of $\gamma^{-\lambda}$ lies in $\mathrm{NF}(\beta\eta^{-1})$. -/
theorem Subst.toMetaSubst_im_subset_betaEtaLongNF [DecidableEq V] {sig : Signature S F V}
    (γ : Subst sig) (W : Finset V) (ar : V → ℕ)
    (har : ∀ x ∈ W, ar x ≤ typeArity (sig.tyV x))
    (hγ : ∀ t ∈ γ.im, IsBetaEtaLongNF sig t) :
    ∀ t ∈ (γ.toMetaSubst W ar har hγ).im, IsBetaEtaLongNF sig t := by
  rintro t ⟨x, hx, rfl⟩
  rw [γ.toMetaSubst_toAbs W ar har hγ hx]
  split_ifs with hxd
  · exact hγ _ ⟨x, hxd, rfl⟩
  · exact etaExpand_fvar_multiApp_isBetaEtaLongNF (args := []) (HasType.fvar (.inr x)) (by simp)

/-- For every $x \in W$, $(\gamma^{-\lambda})^\lambda(x) \to_\eta^* \gamma(x)$. -/
theorem Subst.toMetaSubst_toSubst_fullEta [DecidableEq V] {sig : Signature S F V}
    (γ : Subst sig) (W : Finset V) (ar : V → ℕ)
    (har : ∀ x ∈ W, ar x ≤ typeArity (sig.tyV x))
    (hγ : ∀ t ∈ γ.im, IsBetaEtaLongNF sig t) {x : V} (hx : x ∈ W) :
    Relation.ReflTransGen FullEtaStep
      ((γ.toMetaSubst W ar har hγ).toSubst.toFun x) (γ.toFun x) := by
  rw [MetaSubst.toSubst_toFun_of_mem _ hx, γ.toMetaSubst_toAbs W ar har hγ hx]
  split_ifs with hxd
  · exact .refl
  · rw [γ.map_notMem x hxd]
    exact etaExpand_fullEtaSteps (HasType.fvar (.inr x))

end WellBehaved

end Papers.arxiv_2606_25448
