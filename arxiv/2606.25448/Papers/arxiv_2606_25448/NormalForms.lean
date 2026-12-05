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


public import Papers.arxiv_2606_25448.EtaLong

/-! # βη-Long Normal Forms, Lemma 1, Canonical η-Long Expansion, and Contexts

This module formalizes $\beta\eta$-long normal forms $\mathrm{NF}(\beta\eta^{-1})$
(`IsBetaEtaLongNF`), **Lemma 1** (`lem:nfbelsubst`, `main.tex:426-430`), the canonical
$\eta$-long expansion `etaLong` ($s{\uparrow^\eta}$) and $\beta\eta$-long normal form
`betaEtaLongNF` ($s{\updownarrow_\beta^\eta}$), $\eta$-invariance of `betaEtaLongNF`, and
context extraction/replacement for Niederhauser and Middeldorp, *Towards an HRS Category in
TermCOMP* (`arXiv:2606.25448`).

## Main definitions

* `IsBetaEtaLongNF`: $\beta\eta$-long normal form predicate $\mathrm{NF}(\beta\eta^{-1})$.
* `etaExpand`, `etaLong`: canonical $\eta$-long normal form $s{\uparrow^\eta}$.
* `betaEtaLongNF`: canonical $\beta\eta$-long normal form $s{\updownarrow_\beta^\eta}$.

## Main results

* `betaNF_subst_mem_betaEtaLongNF` (**Lemma 1**, `lem:nfbelsubst`): if
  $s \in \mathrm{NF}(\beta\eta^{-1})$ and
  $\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1})$,
  then $s\gamma{\downarrow_\beta} \in \mathrm{NF}(\beta\eta^{-1})$.
* `etaLong_isBetaEtaLongNF`, `betaEtaLongNF_eq_of_fullEta`: properties and $\eta$-invariance of
  $s{\updownarrow_\beta^\eta}$.
* `ctx_fill_betaEtaLongNF_extract`, `ctx_fill_betaEtaLongNF_replace`: extraction and replacement
  of sort-typed $\mathrm{NF}(\beta\eta^{-1})$ subterms inside contexts.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless.Stlc

universe u v w

/-! ### βη-Long Normal Forms `IsBetaEtaLongNF` and Lemma 1 (`lem:nfbelsubst`) -/

section BetaEtaLongNF

variable {S : Type u} {F : Type v} {V : Type w}

/-- Predicate $\mathrm{NF}(\beta\eta^{-1}) = \mathrm{NF}(\beta) \cap \mathrm{NF}(\eta^{-1})$
(Section 2, `main.tex:416-417`). -/
@[expose] def IsBetaEtaLongNF (sig : Signature S F V) (t : TTerm S F V) : Prop :=
  IsBetaNF t ∧ IsEtaLong sig t

theorem IsBetaEtaLongNF.hasType {sig : Signature S F V} {t : TTerm S F V}
    (h : IsBetaEtaLongNF sig t) : ∃ τ, HasType sig t τ :=
  h.2.hasType

theorem IsBetaEtaLongNF.lc {sig : Signature S F V} {t : TTerm S F V}
    (h : IsBetaEtaLongNF sig t) : t.LC :=
  h.2.lc

theorem IsBetaEtaLongNF.abs_inv [DecidableEq V] {sig : Signature S F V} {σ : Ty S}
    {M : TTerm S F V} (h : IsBetaEtaLongNF sig (.abs σ M)) :
    ∀ x : V, sig.tyV x = σ → x ∉ M.fvVars → IsBetaEtaLongNF sig (M.open' (.fvar (.inr x))) := by
  have : Infinite V := sig.infinite_var
  intro x hxτ hxM
  exact ⟨IsBetaNF.abs_iff.mp h.1 x hxM, h.2.abs_inv x hxτ hxM⟩

theorem IsBetaEtaLongNF.abs_of_var [DecidableEq V] {sig : Signature S F V} {σ τ : Ty S}
    {M : TTerm S F V} {x : V} (hxτ : sig.tyV x = σ) (hxM : x ∉ M.fvVars)
    (ht : HasType sig (M.open' (.fvar (.inr x))) τ)
    (h : IsBetaEtaLongNF sig (M.open' (.fvar (.inr x)))) :
    IsBetaEtaLongNF sig (.abs σ M) := by
  have : Infinite V := sig.infinite_var
  exact ⟨IsBetaNF.of_open_var h.1, IsEtaLong.abs_of_var hxτ hxM ht h.2⟩

theorem IsBetaEtaLongNF.fvar_multiApp_iff {sig : Signature S F V} {h : F ⊕ V}
    {args : List (TTerm S F V)} :
    IsBetaEtaLongNF sig ((TTerm.fvar h).multiApp args) ↔
      (∃ ι, HasType sig ((TTerm.fvar h).multiApp args) (.base ι)) ∧
        ∀ a ∈ args, IsBetaEtaLongNF sig a := by
  constructor
  · intro ⟨hnf, hel⟩
    obtain ⟨hsort, hargs_el⟩ := hel.headApp_inv
    have hargs_nf := (IsBetaNF.fvar_multiApp_iff hel.lc).mp hnf
    exact ⟨hsort, fun a ha ↦ ⟨hargs_nf a ha, hargs_el a ha⟩⟩
  · rintro ⟨⟨ι, ht⟩, hargs⟩
    refine ⟨(IsBetaNF.fvar_multiApp_iff ht.lc).mpr (fun a ha ↦ (hargs a ha).1),
      IsEtaLong.headApp h args ι ht (fun a ha ↦ (hargs a ha).2)⟩

/-- Every term in $\mathrm{NF}(\beta\eta^{-1})$ is either an abstraction or a sort-typed head
application $h\,t_1 \cdots t_n$. -/
theorem IsBetaEtaLongNF.cases_spine {sig : Signature S F V} {t : TTerm S F V}
    (h : IsBetaEtaLongNF sig t) :
    (∃ σ τ M, t = .abs σ M ∧ HasType sig (.abs σ M) (σ ⤳ τ)) ∨
    (∃ hd args ι, t = (TTerm.fvar hd).multiApp args ∧
      HasType sig ((TTerm.fvar hd).multiApp args) (.base ι) ∧
      ∀ a ∈ args, IsBetaEtaLongNF sig a) := by
  rcases h with ⟨hnf, hel⟩
  cases hel with
  | abs σ τ M _ ht _ => exact Or.inl ⟨σ, τ, M, rfl, ht⟩
  | headApp hd args ι ht hargs =>
    have hargs_nf := (IsBetaNF.fvar_multiApp_iff ht.lc).mp hnf
    exact Or.inr ⟨hd, args, ι, rfl, ht, fun a ha ↦ ⟨hargs_nf a ha, hargs a ha⟩⟩
  | betaApp _ _ _ _ _ _ hne ht _ _ _ =>
    exact (IsBetaNF.not_abs_multiApp hne ht.lc hnf).elim

/-- A term in $\mathrm{NF}(\beta\eta^{-1})$ of type $\sigma_1 \to \cdots \to \sigma_n \to \tau$
has at least $n$ leading $\lambda$-abstractions matching $\sigma_1, \dots, \sigma_n$. -/
theorem IsBetaEtaLongNF.exists_absList {sig : Signature S F V} {σs : List (Ty S)} {τ : Ty S}
    {t : TTerm S F V} (h : IsBetaEtaLongNF sig t) (ht : HasType sig t (arrowList σs τ)) :
    ∃ u : TTerm S F V, t = TTerm.absList σs u := by
  classical
  induction σs generalizing t with
  | nil => exact ⟨t, rfl⟩
  | cons σ σs ih =>
    obtain ⟨M, rfl⟩ := h.2.arrow_isAbs ht
    obtain ⟨τ', heq, hbody_ty⟩ := ht.abs_inv
    cases (Ty.arrow.inj heq).2
    obtain ⟨x, hxτ, hxM⟩ := sig.exists_fresh_var σ M.fvVars
    have hbody_bel : IsBetaEtaLongNF sig (M.open' (.fvar (.inr x))) := h.abs_inv x hxτ hxM
    obtain ⟨u, hu⟩ := ih hbody_bel (hbody_ty x hxτ hxM)
    refine ⟨u.closeRec σs.length (.inr x), ?_⟩
    rw [TTerm.absList_cons]
    congr 1
    have hclose : (TTerm.absList σs u).close (.inr x) =
        TTerm.absList σs (u.closeRec σs.length (.inr x)) := by
      clear heq hu hbody_bel hbody_ty hxM hxτ ih ht h
      suffices ∀ k, (TTerm.absList σs u).closeRec k (.inr x) =
          TTerm.absList σs (u.closeRec (k + σs.length) (.inr x)) by
        simpa [TTerm.close_eq_closeRec] using this 0
      intro k
      induction σs generalizing k with
      | nil => simp
      | cons _ σs' ih' =>
        simp only [TTerm.absList_cons, TTerm.closeRec_abs, ih' (k + 1), List.length_cons]
        have hadd : k + 1 + σs'.length = k + (σs'.length + 1) := by omega
        rw [hadd]
    rw [← hclose, ← hu, TTerm.open_close_of_notMem (.inr x) M (by rwa [← TTerm.mem_fvVars_iff])]

/-- **Lemma 1** (`lem:nfbelsubst`, `main.tex:426-430`):
If $s \in \mathrm{NF}(\beta\eta^{-1})$ and
$\mathrm{Im}(\gamma) \subseteq \mathrm{NF}(\beta\eta^{-1})$,
then $s\gamma{\downarrow_\beta} \in \mathrm{NF}(\beta\eta^{-1})$. -/
theorem betaNF_subst_mem_betaEtaLongNF {sig : Signature S F V} {s : TTerm S F V} {γ : Subst sig}
    (hs : IsBetaEtaLongNF sig s) (hγ : ∀ t ∈ γ.im, IsBetaEtaLongNF sig t) :
    IsBetaEtaLongNF sig (betaNF sig (γ.apply s)) := by
  obtain ⟨τ, hτ⟩ := hs.hasType
  have hsub_ty : HasType sig (γ.apply s) τ := γ.apply_hasType hτ
  have hsub_el : IsEtaLong sig (γ.apply s) := hs.2.subst fun t ht ↦ (hγ t ht).2
  exact ⟨isBetaNF_betaNF hsub_ty, hsub_el.fullBeta_steps (betaNF_steps hsub_ty)⟩

/-! ### Canonical η-Long Expansion `etaExpand`, `etaLong`, and `betaEtaLongNF` -/

/-- Drop `n` leading arrow domains from a simple type. -/
@[expose] def dropArrows : ℕ → Ty S → Option (Ty S)
  | 0, τ => some τ
  | n + 1, .arrow _ τ => dropArrows n τ
  | _ + 1, .base _ => none

theorem dropArrows_arrowList (σs : List (Ty S)) (τ : Ty S) :
    dropArrows σs.length (arrowList σs τ) = some τ := by
  induction σs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Type-directed $\eta$-expansion $t{\uparrow^\eta}$ of a non-abstraction term `t` of type `τ`,
matching
$x{\uparrow^\eta} = \lambda x_1, \dots, x_n. x\,x_1{\uparrow^\eta} \cdots x_n{\uparrow^\eta}$
in `main.tex:801`. -/
@[expose] def etaExpand : Ty S → TTerm S F V → TTerm S F V
  | .base _, t => t
  | .arrow σ τ, t => .abs σ (etaExpand τ (.app (t.shift 0 1) (etaExpand σ (.bvar 0))))

@[simp] theorem etaExpand_base (ι : S) (t : TTerm S F V) : etaExpand (.base ι) t = t := rfl

@[simp] theorem etaExpand_arrow (σ τ : Ty S) (t : TTerm S F V) :
    etaExpand (.arrow σ τ) t =
      .abs σ (etaExpand τ (.app (t.shift 0 1) (etaExpand σ (.bvar 0)))) := rfl

theorem lcAt_etaExpand (τ : Ty S) {k : ℕ} {t : TTerm S F V} (ht : t.LcAt k = true) :
    (etaExpand τ t).LcAt k = true := by
  induction τ generalizing k t with
  | base _ => exact ht
  | arrow α β ihα ihβ =>
    simp only [etaExpand, TTerm.lcAt_abs]
    refine ihβ ?_
    simp only [TTerm.lcAt_app, Bool.and_eq_true]
    exact ⟨TTerm.lcAt_shift ht, ihα (by simp)⟩

theorem etaExpand_openRec_fvar (τ : Ty S) (k : ℕ) (h : F ⊕ V) (t : TTerm S F V) :
    (etaExpand τ t).openRec k (.fvar h) = etaExpand τ (t.openRec k (.fvar h)) := by
  induction τ generalizing k t with
  | base _ => rfl
  | arrow α β ihα ihβ =>
    simp only [etaExpand, TTerm.openRec_abs, ihβ (k + 1), TTerm.openRec_app]
    rw [TTerm.shift_openRec_fvar t 0 k h (Nat.zero_le k),
      TTerm.lcAt_openRec_above (by omega)
        (lcAt_etaExpand α (k := 1) (t := .bvar 0) (by simp)) _]

theorem etaExpand_arrow_open (σ τ : Ty S) {t : TTerm S F V} (ht : t.LC) (h : F ⊕ V) :
    (etaExpand τ (.app (t.shift 0 1) (etaExpand σ (.bvar 0)))).open' (.fvar h) =
      etaExpand τ (.app t (etaExpand σ (.fvar h))) := by
  rw [TTerm.open'_eq_openRec, etaExpand_openRec_fvar, TTerm.openRec_app, TTerm.shift_eq_of_lc ht,
      TTerm.openRec_eq_of_lc ht, etaExpand_openRec_fvar]
  simp

theorem etaExpand_fvVars [DecidableEq V] (τ : Ty S) (t : TTerm S F V) :
    (etaExpand τ t).fvVars = t.fvVars := by
  induction τ generalizing t with
  | base _ => rfl
  | arrow α β ihα ihβ =>
    simp only [etaExpand, TTerm.fvVars_abs, ihβ, TTerm.fvVars_app, TTerm.fvVars_shift, ihα,
      TTerm.fvVars_bvar, Finset.union_empty]

theorem HasType.etaExpand {sig : Signature S F V} {τ : Ty S} {t : TTerm S F V}
    (ht : HasType sig t τ) : HasType sig (etaExpand τ t) τ := by
  classical
  induction τ generalizing t with
  | base _ => exact ht
  | arrow α β ihα ihβ =>
    obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var α t.fvVars
    refine HasType.abs_of_var (x := x) hxτ ?_ ?_
    · rw [etaExpand_fvVars, TTerm.fvVars_app, TTerm.fvVars_shift, etaExpand_fvVars]
      simpa using hxnot
    · rw [etaExpand_arrow_open α β ht.lc (.inr x)]
      have hx_ty : HasType sig (.fvar (.inr x)) α := by
        have h0 : HasType sig (.fvar (.inr x)) (sig.tyV x) := HasType.fvar (.inr x)
        rwa [hxτ] at h0
      exact ihβ (HasType.app ht (ihα hx_ty))

/-- `etaExpand τ t` reduces via multi-step `FullEtaStep` back to `t`. -/
theorem etaExpand_fullEtaSteps {sig : Signature S F V} {τ : Ty S} {t : TTerm S F V}
    (ht : HasType sig t τ) : Relation.ReflTransGen FullEtaStep (etaExpand τ t) t := by
  classical
  have : Infinite V := sig.infinite_var
  induction τ generalizing t with
  | base _ => exact .refl
  | arrow α β ihα ihβ =>
    obtain ⟨x, hxτ, hxt⟩ := sig.exists_fresh_var α t.fvVars
    have hx_ty : HasType sig (.fvar (.inr x)) α := by
      have h0 : HasType sig (.fvar (.inr x)) (sig.tyV x) := HasType.fvar (.inr x)
      rwa [hxτ] at h0
    have hbody_steps : Relation.ReflTransGen FullEtaStep
        ((etaExpand β (.app (t.shift 0 1) (etaExpand α (.bvar 0)))).open' (.fvar (.inr x)))
        ((TTerm.app t (.bvar 0)).open' (.fvar (.inr x))) := by
      rw [etaExpand_arrow_open α β ht.lc (.inr x)]
      have h1 := ihβ (HasType.app ht (HasType.etaExpand hx_ty))
      have h2 := FullEtaStep.steps_appR ht.lc (ihα hx_ty)
      have h3 : (TTerm.app t (.bvar 0)).open' (.fvar (.inr x)) = .app t (.fvar (.inr x)) :=
        TTerm.open_app_bvar_zero ht.lc _
      rw [h3]
      exact h1.trans h2
    have hxL : x ∉ (etaExpand β (.app (t.shift 0 1) (etaExpand α (.bvar 0)))).fvVars := by
      rw [etaExpand_fvVars, TTerm.fvVars_app, TTerm.fvVars_shift, etaExpand_fvVars]
      simpa using hxt
    have hxR : x ∉ (TTerm.app t (.bvar 0)).fvVars := by simpa using hxt
    exact (FullEtaStep.steps_abs_of_var α hxL hxR hbody_steps).tail (FullEtaStep.eta α t ht.lc)

/-- Expanding a head application whose arguments are in $\mathrm{NF}(\beta\eta^{-1})$ yields a
term in $\mathrm{NF}(\beta\eta^{-1})$. -/
theorem etaExpand_fvar_multiApp_isBetaEtaLongNF {sig : Signature S F V} {τ : Ty S}
    {h : F ⊕ V} {args : List (TTerm S F V)}
    (ht : HasType sig ((TTerm.fvar h).multiApp args) τ)
    (hargs : ∀ a ∈ args, IsBetaEtaLongNF sig a) :
    IsBetaEtaLongNF sig (etaExpand τ ((TTerm.fvar h).multiApp args)) := by
  classical
  induction τ generalizing h args with
  | base ι => exact IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι, ht⟩, hargs⟩
  | arrow α β ihα ihβ =>
    obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var α ((TTerm.fvar h).multiApp args).fvVars
    have hx_ty : HasType sig (.fvar (.inr x)) α := by
      have h0 : HasType sig (.fvar (.inr x)) (sig.tyV x) := HasType.fvar (.inr x)
      rwa [hxτ] at h0
    have hxbody : x ∉ (etaExpand β (.app (((TTerm.fvar h).multiApp args).shift 0 1)
        (etaExpand α (.bvar 0)))).fvVars := by
      rw [etaExpand_fvVars, TTerm.fvVars_app, TTerm.fvVars_shift, etaExpand_fvVars]
      simpa using hxnot
    have hx_bel : IsBetaEtaLongNF sig (etaExpand α (.fvar (.inr x))) :=
      ihα (h := .inr x) (args := []) hx_ty (by simp)
    have hbody_ty : HasType sig
        ((etaExpand β (.app (((TTerm.fvar h).multiApp args).shift 0 1)
          (etaExpand α (.bvar 0)))).open' (.fvar (.inr x))) β := by
      rw [etaExpand_arrow_open α β ht.lc (.inr x)]
      exact HasType.etaExpand (HasType.app ht (HasType.etaExpand hx_ty))
    have hbody_bel : IsBetaEtaLongNF sig
        ((etaExpand β (.app (((TTerm.fvar h).multiApp args).shift 0 1)
          (etaExpand α (.bvar 0)))).open' (.fvar (.inr x))) := by
      rw [etaExpand_arrow_open α β ht.lc (.inr x), ← TTerm.multiApp_tail]
      refine ihβ (h := h) (args := args ++ [etaExpand α (.fvar (.inr x))]) ?_ fun b hb ↦ ?_
      · rw [TTerm.multiApp_tail]
        exact HasType.app ht (HasType.etaExpand hx_ty)
      · rcases List.mem_append.mp hb with hba | hbx
        · exact hargs b hba
        · rw [List.mem_singleton] at hbx; exact hbx ▸ hx_bel
    exact IsBetaEtaLongNF.abs_of_var hxτ hxbody hbody_ty hbody_bel

/-- Simple type inference under a bound-variable type stack `env` (index `0` is innermost). -/
@[expose] def inferType (sig : Signature S F V) : List (Ty S) → TTerm S F V → Option (Ty S)
  | env, .bvar i => env[i]?
  | _, .fvar h => some (sig.tyHead h)
  | env, .abs σ M => (inferType sig (σ :: env) M).map (Ty.arrow σ)
  | env, .app M _ =>
    match inferType sig env M with
    | some (.arrow _ τ) => some τ
    | _ => none

private theorem inferType_openRec_fvar (sig : Signature S F V) (env : List (Ty S)) (σ : Ty S)
    {x : V} (hxτ : sig.tyV x = σ) {t : TTerm S F V} (ht : t.LcAt (env.length + 1) = true) :
    inferType sig (env ++ [σ]) t = inferType sig env (t.openRec env.length (.fvar (.inr x))) := by
  induction t generalizing env with
  | bvar i =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at ht
    simp only [inferType, TTerm.openRec_bvar]
    by_cases hie : env.length = i
    · subst hie; simp [inferType, hxτ]
    · have hlt : i < env.length := by omega
      simp [hie, List.getElem?_append_left hlt, inferType]
  | fvar _ => rfl
  | abs α M ih =>
    simp only [inferType, TTerm.openRec_abs]
    have h := ih (α :: env) ht
    simpa [List.cons_append, List.length_cons] using congrArg (Option.map (Ty.arrow α)) h
  | app M _ ihM _ =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at ht
    simp only [inferType, TTerm.openRec_app, ihM env ht.1]

private theorem inferType_eq_of_lcAt (sig : Signature S F V) (env₁ env₂ : List (Ty S))
    {t : TTerm S F V} (hlc : t.LcAt env₁.length = true) :
    inferType sig (env₁ ++ env₂) t = inferType sig env₁ t := by
  induction t generalizing env₁ with
  | bvar i =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at hlc
    simp [inferType, List.getElem?_append_left hlc]
  | fvar _ => rfl
  | abs α M ih =>
    simp only [inferType]
    have h := ih (α :: env₁) hlc
    simpa [List.cons_append] using congrArg (Option.map (Ty.arrow α)) h
  | app M _ ihM _ =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at hlc
    simp only [inferType, ihM env₁ hlc.1]

/-- Structurally recursive spine $\eta$-long normalization under binder stack `env`. -/
@[expose] def etaLongSpine (sig : Signature S F V) (env : List (Ty S)) :
    TTerm S F V → List (TTerm S F V) → TTerm S F V
  | .app A B, acc => etaLongSpine sig env A (etaLongSpine sig env B [] :: acc)
  | .abs σ M, [] => .abs σ (etaLongSpine sig (σ :: env) M [])
  | .abs σ M, a :: as =>
    let body := (TTerm.abs σ (etaLongSpine sig (σ :: env) M [])).multiApp (a :: as)
    match (inferType sig (σ :: env) M).map (Ty.arrow σ) >>= dropArrows (a :: as).length with
    | some τ => etaExpand τ body
    | none => body
  | .fvar h, acc =>
    match dropArrows acc.length (sig.tyHead h) with
    | some τ => etaExpand τ ((TTerm.fvar h).multiApp acc)
    | none => (TTerm.fvar h).multiApp acc
  | .bvar i, acc =>
    match env[i]? >>= dropArrows acc.length with
    | some τ => etaExpand τ ((TTerm.bvar i).multiApp acc)
    | none => (TTerm.bvar i).multiApp acc

/-- Canonical $\eta$-long normal form $s{\uparrow^\eta}$ of a well-typed term `s`. -/
@[expose] def etaLong (sig : Signature S F V) (t : TTerm S F V) : TTerm S F V :=
  etaLongSpine sig [] t []

/-- Canonical $\beta\eta$-long normal form
$s{\updownarrow_\beta^\eta} = s{\downarrow_\beta}{\uparrow^\eta}$ (Section 2, `main.tex:420`). -/
noncomputable def betaEtaLongNF (sig : Signature S F V) (t : TTerm S F V) : TTerm S F V :=
  etaLong sig (betaNF sig t)

theorem etaLongSpine_multiApp (sig : Signature S F V) (env : List (Ty S))
    (M : TTerm S F V) (args acc : List (TTerm S F V)) :
    etaLongSpine sig env (M.multiApp args) acc =
      etaLongSpine sig env M (args.map (fun a ↦ etaLongSpine sig env a []) ++ acc) := by
  induction args generalizing M acc with
  | nil => rfl
  | cons a as ih =>
    simp only [TTerm.multiApp_cons, ih, etaLongSpine, List.map_cons, List.cons_append]

theorem etaLongSpine_openRec_fvar (sig : Signature S F V) (env : List (Ty S)) (σ : Ty S)
    {x : V} (hxτ : sig.tyV x = σ) {t : TTerm S F V} (ht : t.LcAt (env.length + 1) = true)
    (acc : List (TTerm S F V)) :
    (etaLongSpine sig (env ++ [σ]) t acc).openRec env.length (.fvar (.inr x)) =
      etaLongSpine sig env (t.openRec env.length (.fvar (.inr x)))
        (acc.map (·.openRec env.length (.fvar (.inr x)))) := by
  induction t generalizing env acc with
  | app A B ihA ihB =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at ht
    simp only [etaLongSpine, TTerm.openRec_app]
    rw [ihA env ht.1, List.map_cons, ihB env ht.2 []]
    rfl
  | fvar h =>
    simp only [etaLongSpine, TTerm.openRec_fvar, List.length_map]
    cases dropArrows acc.length (sig.tyHead h) with
    | none => rw [TTerm.openRec_multiApp]; rfl
    | some τ => rw [etaExpand_openRec_fvar, TTerm.openRec_multiApp]; rfl
  | bvar i =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at ht
    simp only [etaLongSpine, TTerm.openRec_bvar]
    by_cases hie : env.length = i
    · subst hie
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Bind.bind, Option.bind, ↓reduceIte, etaLongSpine, Signature.tyHead_inr, hxτ,
        List.length_map]
      cases dropArrows acc.length σ with
      | none =>
        rw [TTerm.openRec_multiApp]; simp
      | some τ =>
        rw [etaExpand_openRec_fvar, TTerm.openRec_multiApp]; simp
    · have hlt : i < env.length := by omega
      simp only [List.getElem?_append_left hlt, hie, ↓reduceIte, etaLongSpine, List.length_map]
      cases env[i]? >>= dropArrows acc.length with
      | none => rw [TTerm.openRec_multiApp]; simp [hie]
      | some τ => rw [etaExpand_openRec_fvar, TTerm.openRec_multiApp]; simp [hie]
  | abs α M ih =>
    cases acc with
    | nil =>
      simp only [etaLongSpine, TTerm.openRec_abs, List.map_nil]
      have h := ih (α :: env) ht []
      simpa [List.cons_append, List.length_cons] using congrArg (TTerm.abs α) h
    | cons a as =>
      simp only [etaLongSpine, TTerm.openRec_abs, List.map_cons, List.length_cons, List.length_map]
      have hinf := inferType_openRec_fvar sig (α :: env) σ hxτ ht
      simp only [List.cons_append, List.length_cons] at hinf
      rw [hinf]
      have hM := ih (α :: env) ht []
      simp only [List.cons_append, List.length_cons, List.map_nil] at hM
      cases (inferType sig (α :: env) (M.openRec (env.length + 1) (.fvar (.inr x)))).map
          (Ty.arrow α) >>= dropArrows (as.length + 1) with
      | none =>
        rw [TTerm.openRec_multiApp]
        simp [hM]
      | some τ =>
        rw [etaExpand_openRec_fvar, TTerm.openRec_multiApp]
        simp [hM]

private theorem etaLongSpine_eq_of_lcAt (sig : Signature S F V) (env₁ env₂ : List (Ty S))
    {t : TTerm S F V} (hlc : t.LcAt env₁.length = true) (acc : List (TTerm S F V)) :
    etaLongSpine sig (env₁ ++ env₂) t acc = etaLongSpine sig env₁ t acc := by
  induction t generalizing env₁ acc with
  | app A B ihA ihB =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at hlc
    simp only [etaLongSpine, ihB env₁ hlc.2 [], ihA env₁ hlc.1]
  | fvar _ => rfl
  | bvar i =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at hlc
    simp only [etaLongSpine, List.getElem?_append_left hlc]
  | abs α M ih =>
    cases acc with
    | nil =>
      simp only [etaLongSpine]
      have h := ih (α :: env₁) hlc []
      simpa [List.cons_append] using congrArg (TTerm.abs α) h
    | cons a as =>
      simp only [etaLongSpine]
      have hinf := inferType_eq_of_lcAt sig (α :: env₁) env₂ hlc
      have hM := ih (α :: env₁) hlc []
      simp only [List.cons_append] at hinf hM
      rw [hinf, hM]

theorem etaLongSpine_eq_of_lc (sig : Signature S F V) (env : List (Ty S))
    {t : TTerm S F V} (hlc : t.LC) (acc : List (TTerm S F V)) :
    etaLongSpine sig env t acc = etaLongSpine sig [] t acc := by
  simpa using etaLongSpine_eq_of_lcAt sig [] env hlc acc

theorem etaLong_abs_open (sig : Signature S F V) (σ : Ty S) {M : TTerm S F V}
    (hM : M.LcAt 1 = true) {x : V} (hxτ : sig.tyV x = σ) :
    (etaLongSpine sig [σ] M []).open' (.fvar (.inr x)) =
      etaLong sig (M.open' (.fvar (.inr x))) := by
  simpa [TTerm.open'_eq_openRec, etaLong] using etaLongSpine_openRec_fvar sig [] σ hxτ hM []

/-- `etaLong` on a well-typed head application maps `etaLong` over the arguments and applies
`etaExpand` to the result type. -/
theorem etaLong_fvar_multiApp {sig : Signature S F V} {h : F ⊕ V}
    {args : List (TTerm S F V)} {τ : Ty S}
    (ht : HasType sig ((TTerm.fvar h).multiApp args) τ) :
    etaLong sig ((TTerm.fvar h).multiApp args) =
      etaExpand τ ((TTerm.fvar h).multiApp (args.map (etaLong sig))) := by
  obtain ⟨σs, hhd, hfa⟩ := HasType.multiApp_iff.mp ht
  have heq : sig.tyHead h = arrowList σs τ := (HasType.fvar (sig := sig) h).unique hhd
  rw [etaLong, etaLongSpine_multiApp, List.append_nil, etaLongSpine, List.length_map,
    hfa.length_eq, heq, dropArrows_arrowList]
  rfl

/-- `etaLong` on any $\beta$-normal well-typed term yields a term in $\mathrm{NF}(\beta\eta^{-1})$
of the same type, reducing to the original via `FullEtaStep`. -/
theorem etaLong_isBetaEtaLongNF {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) (hnf : IsBetaNF t) :
    IsBetaEtaLongNF sig (etaLong sig t) ∧ HasType sig (etaLong sig t) τ ∧
      Relation.ReflTransGen FullEtaStep (etaLong sig t) t := by
  classical
  have : Infinite V := sig.infinite_var
  induction hn : t.size using Nat.strong_induction_on generalizing t τ with
  | ind n ih =>
    have hdecomp := t.multiApp_spineHead_spineArgs
    have hhd_is := t.isHeadTerm_spineHead
    generalize hsh : t.spineHead = sh at hdecomp hhd_is
    generalize hsa : t.spineArgs = sa at hdecomp
    rw [← hdecomp] at ht hnf hn ⊢
    cases sh with
    | bvar _ =>
      obtain ⟨_, hbad, _⟩ := HasType.multiApp_iff.mp ht
      cases hbad
    | app _ _ => exact hhd_is.elim
    | fvar h =>
      rw [etaLong_fvar_multiApp ht]
      obtain ⟨σs, hhd_ty, hfa⟩ := HasType.multiApp_iff.mp ht
      have hargs_nf := (IsBetaNF.fvar_multiApp_iff ht.lc).mp hnf
      have harg_res : ∀ a ∈ sa, ∀ σ, HasType sig a σ →
          IsBetaEtaLongNF sig (etaLong sig a) ∧ HasType sig (etaLong sig a) σ ∧
            Relation.ReflTransGen FullEtaStep (etaLong sig a) a := by
        intro a ha σ hσ
        exact ih a.size (by rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ ha) hσ
          (hargs_nf a ha) rfl
      have hfa' : List.Forall₂ (HasType sig) (sa.map (etaLong sig)) σs := by
        rw [List.forall₂_map_left_iff]
        refine List.forall₂_iff_get.mpr ⟨hfa.length_eq, fun i hi hi' ↦ ?_⟩
        exact (harg_res sa[i] (List.getElem_mem hi) σs[i]
          ((List.forall₂_iff_get.mp hfa).2 i hi hi')).2.1
      have hbase_ty : HasType sig ((TTerm.fvar h).multiApp (sa.map (etaLong sig))) τ :=
        HasType.multiApp_iff.mpr ⟨σs, hhd_ty, hfa'⟩
      have hargs_bel : ∀ b ∈ sa.map (etaLong sig), IsBetaEtaLongNF sig b := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        exact (harg_res sa[i] (List.getElem_mem hi) _ ((List.forall₂_iff_get.mp hfa).2 i hi
          (hfa.length_eq ▸ hi))).1
      have hsteps_args : List.Forall₂ (Relation.ReflTransGen FullEtaStep)
          (sa.map (etaLong sig)) sa := by
        rw [List.forall₂_map_left_iff]
        refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ ↦ ?_⟩
        exact (harg_res sa[i] (List.getElem_mem hi) _ ((List.forall₂_iff_get.mp hfa).2 i hi
          (hfa.length_eq ▸ hi))).2.2
      refine ⟨etaExpand_fvar_multiApp_isBetaEtaLongNF hbase_ty hargs_bel,
        HasType.etaExpand hbase_ty,
        (etaExpand_fullEtaSteps hbase_ty).trans
          (FullEtaStep.steps_multiApp .refl (TTerm.lc_fvar h) hsteps_args
            (fun b hb ↦ (hargs_bel b hb).lc))⟩
    | abs σ M =>
      cases sa with
      | nil =>
        rw [TTerm.multiApp_nil] at ht hnf hn ⊢
        obtain ⟨τ', rfl, hbody_ty⟩ := ht.abs_inv
        obtain ⟨x, hxτ, hxnot⟩ :=
          sig.exists_fresh_var σ (M.fvVars ∪ (etaLongSpine sig [σ] M []).fvVars)
        have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
        have hxE : x ∉ (etaLongSpine sig [σ] M []).fvVars :=
          fun hm ↦ hxnot (Finset.mem_union_right _ hm)
        have hsz : (M.open' (.fvar (.inr x))).size < n := by
          rw [TTerm.size_open_fvar, ← hn]; simp
        have ⟨hbel, hty', hsteps⟩ := ih _ hsz (hbody_ty x hxτ hxM)
          (IsBetaNF.abs_iff.mp hnf x hxM) rfl
        have hopen := etaLong_abs_open sig σ ht.lc hxτ
        rw [← hopen] at hbel hty' hsteps
        change IsBetaEtaLongNF sig (.abs σ (etaLongSpine sig [σ] M [])) ∧
          HasType sig (.abs σ (etaLongSpine sig [σ] M [])) (σ ⤳ τ') ∧
          Relation.ReflTransGen FullEtaStep (.abs σ (etaLongSpine sig [σ] M [])) (.abs σ M)
        exact ⟨IsBetaEtaLongNF.abs_of_var hxτ hxE hty' hbel,
          HasType.abs_of_var hxτ hxE hty',
          FullEtaStep.steps_abs_of_var σ hxE hxM hsteps⟩
      | cons a as =>
        exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil a as) ht.lc hnf).elim

/-- `etaLong` is the identity on $\mathrm{NF}(\beta\eta^{-1})$. -/
theorem etaLong_eq_self_of_isBetaEtaLongNF {sig : Signature S F V} {t : TTerm S F V}
    (h : IsBetaEtaLongNF sig t) : etaLong sig t = t := by
  classical
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases h.cases_spine with ⟨σ, τ, M, rfl, ht⟩ | ⟨hd, args, ι, rfl, ht, hargs⟩
    · obtain ⟨x, hxτ, hxnot⟩ :=
        sig.exists_fresh_var σ (M.fvVars ∪ (etaLongSpine sig [σ] M []).fvVars)
      have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
      have hxE : x ∉ (etaLongSpine sig [σ] M []).fvVars :=
        fun hm ↦ hxnot (Finset.mem_union_right _ hm)
      have hbody := h.abs_inv x hxτ hxM
      have hsz : (M.open' (.fvar (.inr x))).size < n := by
        rw [TTerm.size_open_fvar, ← hn]; simp
      have heq := ih _ hsz hbody rfl
      rw [← etaLong_abs_open sig σ ht.lc hxτ] at heq
      have hMeq := TTerm.open_injective_var x hxE hxM heq
      change TTerm.abs σ (etaLongSpine sig [σ] M []) = .abs σ M
      rw [hMeq]
    · rw [etaLong_fvar_multiApp ht, etaExpand_base]
      congr 1
      conv_rhs => rw [← List.map_id args]
      refine List.map_congr_left fun a ha ↦ ?_
      exact ih a.size (by rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ ha) (hargs a ha) rfl

/-- `etaLong` is invariant under `FullEtaStep` on $\beta$-normal well-typed terms. -/
theorem etaLong_eq_of_fullEta_isBetaNF {sig : Signature S F V} {M N : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hnf : IsBetaNF M) (hη : FullEtaStep M N) :
    etaLong sig M = etaLong sig N := by
  classical
  have : Infinite V := sig.infinite_var
  have hfa_append : ∀ {R : TTerm S F V → TTerm S F V → Prop}
      {l₁ l₂ r₁ r₂ : List (TTerm S F V)},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
    intro R l₁ l₂ r₁ r₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hr _ ih => exact .cons hr ih
  induction hn : M.size using Nat.strong_induction_on generalizing M N τ with
  | ind n ih =>
    cases hη with
    | @eta σ _ hK =>
      obtain ⟨τ', rfl, _⟩ := ht.abs_inv
      have hKty : HasType sig N (σ ⤳ τ') := ht.fullEta_preserves (FullEtaStep.eta σ N hK)
      have hKnf : IsBetaNF N := (FullEtaStep.eta σ N hK).preserves_isBetaNF hnf
      have hK_notabs : ¬ N.IsAbs := by
        intro habs
        cases N with
        | abs σ' K₀ =>
          rw [IsBetaNF.abs_iff] at hnf
          obtain ⟨x, hx⟩ :=
            Infinite.exists_notMem_finset (TTerm.app (.abs σ' K₀) (.bvar 0)).fvVars
          have hnf' := hnf x hx
          rw [TTerm.open_app_bvar_zero hK] at hnf'
          exact (IsBetaNF.not_abs_multiApp (args := [.fvar (.inr x)])
            (by simp) ((TTerm.lc_app_iff _ _).mpr ⟨hK, TTerm.lc_fvar _⟩) hnf').elim
        | _ => exact habs.elim
      have hdecomp := N.multiApp_spineHead_spineArgs
      have hhd_is := N.isHeadTerm_spineHead
      generalize hsh : N.spineHead = sh at hdecomp hhd_is
      generalize hsa : N.spineArgs = sa at hdecomp
      rw [← hdecomp] at hK hKty hKnf hK_notabs ⊢
      cases sh with
      | bvar _ =>
        obtain ⟨_, hbad, _⟩ := HasType.multiApp_iff.mp hKty
        cases hbad
      | app _ _ => exact hhd_is.elim
      | abs σ' K₀ =>
        cases sa with
        | nil => exact (hK_notabs trivial).elim
        | cons a as => exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil a as) hK hKnf).elim
      | fvar hd =>
        obtain ⟨σs, hhd_ty, hfa⟩ := HasType.multiApp_iff.mp hKty
        have heq_hd : sig.tyHead hd = arrowList σs (σ ⤳ τ') :=
          (HasType.fvar (sig := sig) hd).unique hhd_ty
        have hK_lc_args : ∀ a ∈ sa, a.LC := (TTerm.lc_multiApp_iff _ _).mp hK |>.2
        have hmap_eq : sa.map (fun a ↦ etaLongSpine sig [σ] a []) = sa.map (etaLong sig) := by
          refine List.map_congr_left fun a ha ↦ ?_
          exact etaLongSpine_eq_of_lc sig [σ] (hK_lc_args a ha) []
        have hargs_el_lc : ((TTerm.fvar hd).multiApp (sa.map (etaLong sig))).LC := by
          rw [TTerm.lc_multiApp_iff]
          refine ⟨TTerm.lc_fvar hd, fun b hb ↦ ?_⟩
          rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          have ha_ty := (List.forall₂_iff_get.mp hfa).2 i hi (hfa.length_eq ▸ hi)
          have ha_nf := (IsBetaNF.fvar_multiApp_iff hK).mp hKnf _ (List.getElem_mem hi)
          exact (etaLong_isBetaEtaLongNF ha_ty ha_nf).1.lc
        have hdrop_len : dropArrows (sa.length + 1) (sig.tyHead hd) = some τ' := by
          rw [heq_hd, hfa.length_eq]
          have : arrowList σs (σ ⤳ τ') = arrowList (σs ++ [σ]) τ' := by
            rw [arrowList_append]; rfl
          rw [this]
          simpa using dropArrows_arrowList (σs ++ [σ]) τ'
        rw [etaLong_fvar_multiApp hKty, etaExpand_arrow]
        change TTerm.abs σ
            (etaLongSpine sig [σ] (((TTerm.fvar hd).multiApp sa).app (.bvar 0)) []) = _
        simp only [etaLongSpine, etaLongSpine_multiApp, List.getElem?_cons_zero,
          Bind.bind, Option.bind, TTerm.multiApp_nil, hmap_eq]
        rw [TTerm.shift_eq_of_lc hargs_el_lc, ← TTerm.multiApp_tail]
        congr 1
        simp only [List.length_append, List.length_map, List.length_singleton, hdrop_len,
          List.length_nil, dropArrows]
    | @appL A A' B hA hB =>
      have hA_nf : IsBetaNF A := by
        rw [isBetaNF_iff] at hnf ⊢; intro u hu; exact hnf _ (FullBetaStep.appL hu hB)
      have hA_sh : ∃ hd args, A = (TTerm.fvar hd).multiApp args := by
        have hdA := A.multiApp_spineHead_spineArgs
        have hhA := A.isHeadTerm_spineHead
        generalize hsh : A.spineHead = sh at hdA hhA
        generalize hsa : A.spineArgs = sa at hdA
        cases sh with
        | bvar _ =>
          cases ht with | app hAty _ =>
          rw [← hdA] at hAty
          obtain ⟨_, hbad, _⟩ := HasType.multiApp_iff.mp hAty
          cases hbad
        | app _ _ => exact hhA.elim
        | fvar hd => exact ⟨hd, sa, hdA.symm⟩
        | abs σ₀ M₀ =>
          cases sa with
          | nil =>
            rw [TTerm.multiApp_nil] at hdA
            rw [← hdA] at hnf
            exact ((isBetaNF_iff _).mp hnf _ (FullBetaStep.beta σ₀ M₀ B (hdA ▸ hA.lc_l) hB)).elim
          | cons c cs =>
            rw [← hdA] at hA_nf
            exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil c cs) (hdA ▸ hA.lc_l) hA_nf).elim
      rcases hA_sh with ⟨hd, args, rfl⟩
      have hA'_inv : ∀ {L : List (TTerm S F V)} {X : TTerm S F V},
          FullEtaStep ((TTerm.fvar hd).multiApp L) X →
          ∃ L' : List (TTerm S F V), X = (TTerm.fvar hd).multiApp L' ∧
            List.Forall₂ (fun a b ↦ a = b ∨ FullEtaStep a b) L L' := by
        intro L X hX
        induction L using List.reverseRecOn generalizing X with
        | nil => cases hX
        | append_singleton ps p ihL =>
          rw [TTerm.multiApp_tail] at hX
          generalize heq : ((TTerm.fvar hd).multiApp ps).app p = lhs at hX
          cases hX with
          | eta _ _ _ => cases heq
          | abs _ _ _ => cases heq
          | appL hstepL _ =>
            obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
            obtain ⟨ps', rfl, hfa⟩ := ihL hstepL
            exact ⟨ps' ++ [p], (TTerm.multiApp_tail _ _ _).symm,
              hfa_append hfa (List.Forall₂.cons (Or.inl rfl) .nil)⟩
          | @appR _ _ p' _ hstepR =>
            obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
            refine ⟨ps ++ [p'], (TTerm.multiApp_tail _ _ _).symm, ?_⟩
            refine hfa_append (R := fun a b ↦ a = b ∨ FullEtaStep a b) ?_
              (List.Forall₂.cons (Or.inr hstepR) .nil)
            exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ Or.inl rfl⟩
      obtain ⟨args', rfl, hfa_eq⟩ := hA'_inv hA
      have hty' : HasType sig (((TTerm.fvar hd).multiApp args').app B) τ :=
        ht.fullEta_preserves (FullEtaStep.appL hA hB)
      have hAty : ∃ σs, List.Forall₂ (HasType sig) args σs := by
        cases ht with
        | app h1 _ =>
          obtain ⟨σs, _, hfa⟩ := HasType.multiApp_iff.mp h1
          exact ⟨σs, hfa⟩
      obtain ⟨σs, hargs_ty⟩ := hAty
      have hargs_nf : ∀ a ∈ args, IsBetaNF a := (IsBetaNF.fvar_multiApp_iff hA.lc_l).mp hA_nf
      simp only [← TTerm.multiApp_tail] at ht hty' ⊢
      rw [etaLong_fvar_multiApp ht, etaLong_fvar_multiApp hty']
      congr 2
      rw [List.map_append, List.map_append]
      congr 1
      refine List.ext_getElem (by simp [hfa_eq.length_eq]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_map] at hi₁ hi₂
      simp only [List.getElem_map]
      rcases (List.forall₂_iff_get.mp hfa_eq).2 i hi₁ hi₂ with heq | hstep
      · simp only [List.get_eq_getElem] at heq
        rw [heq]
      · have hsz : args[i].size < n := by
          have h1 := TTerm.size_lt_multiApp_of_mem (.fvar hd) (List.getElem_mem hi₁)
          rw [← hn]; simp only [TTerm.size_app]; omega
        have hti := (List.forall₂_iff_get.mp hargs_ty).2 i hi₁ (hargs_ty.length_eq ▸ hi₁)
        simp only [List.get_eq_getElem] at hstep hti
        exact ih _ hsz hti (hargs_nf _ (List.getElem_mem hi₁)) hstep rfl
    | @appR A B B' hA hB =>
      have hA_nf : IsBetaNF A := by
        rw [isBetaNF_iff] at hnf ⊢; intro u hu; exact hnf _ (FullBetaStep.appL hu hB.lc_l)
      have hB_nf : IsBetaNF B := by
        rw [isBetaNF_iff] at hnf ⊢; intro u hu; exact hnf _ (FullBetaStep.appR hA hu)
      have hA_sh : ∃ hd args, A = (TTerm.fvar hd).multiApp args := by
        have hdA := A.multiApp_spineHead_spineArgs
        have hhA := A.isHeadTerm_spineHead
        generalize hsh : A.spineHead = sh at hdA hhA
        generalize hsa : A.spineArgs = sa at hdA
        cases sh with
        | bvar _ =>
          cases ht with | app hAty _ =>
          rw [← hdA] at hAty
          obtain ⟨_, hbad, _⟩ := HasType.multiApp_iff.mp hAty
          cases hbad
        | app _ _ => exact hhA.elim
        | fvar hd => exact ⟨hd, sa, hdA.symm⟩
        | abs σ₀ M₀ =>
          cases sa with
          | nil =>
            rw [TTerm.multiApp_nil] at hdA
            rw [← hdA] at hnf
            exact ((isBetaNF_iff _).mp hnf _ (FullBetaStep.beta σ₀ M₀ B (hdA ▸ hA) hB.lc_l)).elim
          | cons c cs =>
            rw [← hdA] at hA_nf
            exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil c cs) (hdA ▸ hA) hA_nf).elim
      rcases hA_sh with ⟨hd, args, rfl⟩
      cases ht with
      | app hAty hBty =>
        have hty1 : HasType sig ((TTerm.fvar hd).multiApp (args ++ [B])) τ := by
          rw [TTerm.multiApp_tail]; exact HasType.app hAty hBty
        have hty2 : HasType sig ((TTerm.fvar hd).multiApp (args ++ [B'])) τ := by
          rw [TTerm.multiApp_tail]; exact HasType.app hAty (hBty.fullEta_preserves hB)
        have hsz : B.size < n := by rw [← hn]; simp only [TTerm.size_app]; omega
        rw [← TTerm.multiApp_tail, ← TTerm.multiApp_tail]
        rw [etaLong_fvar_multiApp hty1, etaLong_fvar_multiApp hty2]
        rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
          ih B.size hsz hBty hB_nf hB rfl]
    | @abs σ A A' L hbody =>
      obtain ⟨τ', rfl, hbody_ty⟩ := ht.abs_inv
      have ht' : HasType sig (.abs σ A') (σ ⤳ τ') :=
        ht.fullEta_preserves (FullEtaStep.abs σ L hbody)
      obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var σ
        (L ∪ A.fvVars ∪ A'.fvVars ∪ (etaLongSpine sig [σ] A []).fvVars ∪
          (etaLongSpine sig [σ] A' []).fvVars)
      have hxL : x ∉ L := fun hm ↦ hxnot (by simp [hm])
      have hxA : x ∉ A.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxE₁ : x ∉ (etaLongSpine sig [σ] A []).fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxE₂ : x ∉ (etaLongSpine sig [σ] A' []).fvVars := fun hm ↦ hxnot (by simp [hm])
      have hsz : (A.open' (.fvar (.inr x))).size < n := by
        rw [TTerm.size_open_fvar, ← hn]; simp
      have heq := ih _ hsz (hbody_ty x hxτ hxA) (IsBetaNF.abs_iff.mp hnf x hxA) (hbody x hxL) rfl
      rw [← etaLong_abs_open sig σ ht.lc hxτ, ← etaLong_abs_open sig σ ht'.lc hxτ] at heq
      change TTerm.abs σ (etaLongSpine sig [σ] A []) = .abs σ (etaLongSpine sig [σ] A' [])
      rw [TTerm.open_injective_var x hxE₁ hxE₂ heq]

/-- Multi-step `FullEtaStep` preserves `etaLong` on $\beta$-normal well-typed terms. -/
theorem etaLong_eq_of_fullEtaSteps_isBetaNF {sig : Signature S F V} {M N : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hnf : IsBetaNF M) (hη : Relation.ReflTransGen FullEtaStep M N) :
    etaLong sig M = etaLong sig N := by
  have : Infinite V := sig.infinite_var
  induction hη with
  | refl => rfl
  | tail hMU hUW ih =>
    have hUty := ht.fullEta_steps_preserves hMU
    have hUnf := FullEtaStep.steps_preserves_isBetaNF hnf hMU
    exact ih.trans (etaLong_eq_of_fullEta_isBetaNF hUty hUnf hUW)

theorem isBetaEtaLongNF_betaEtaLongNF {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : IsBetaEtaLongNF sig (betaEtaLongNF sig t) :=
  (etaLong_isBetaEtaLongNF (hasType_betaNF ht) (isBetaNF_betaNF ht)).1

theorem hasType_betaEtaLongNF {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : HasType sig (betaEtaLongNF sig t) τ :=
  (etaLong_isBetaEtaLongNF (hasType_betaNF ht) (isBetaNF_betaNF ht)).2.1

theorem betaEtaLongNF_eq_self {sig : Signature S F V} {t : TTerm S F V}
    (h : IsBetaEtaLongNF sig t) : betaEtaLongNF sig t = t := by
  obtain ⟨τ, ht⟩ := h.hasType
  rw [betaEtaLongNF, betaNF_eq_self ht h.1, etaLong_eq_self_of_isBetaEtaLongNF h]

theorem betaEtaLongNF_eq_betaNF_of_isEtaLong {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) (hel : IsEtaLong sig (betaNF sig t)) :
    betaEtaLongNF sig t = betaNF sig t :=
  etaLong_eq_self_of_isBetaEtaLongNF ⟨isBetaNF_betaNF ht, hel⟩

theorem betaEtaLongNF_eq_of_fullBeta {sig : Signature S F V} {M N : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hβ : Relation.ReflTransGen FullBetaStep M N) :
    betaEtaLongNF sig M = betaEtaLongNF sig N := by
  rw [betaEtaLongNF, betaEtaLongNF, betaNF_eq_of_steps ht hβ]

/-- $\eta$-invariance of $\beta\eta$-long normal forms: if $M \to_\eta^* N$ on well-typed terms,
then $M{\updownarrow_\beta^\eta} = N{\updownarrow_\beta^\eta}$. -/
theorem betaEtaLongNF_eq_of_fullEta {sig : Signature S F V} {M N : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hη : Relation.ReflTransGen FullEtaStep M N) :
    betaEtaLongNF sig M = betaEtaLongNF sig N := by
  rw [betaEtaLongNF, betaEtaLongNF]
  exact etaLong_eq_of_fullEtaSteps_isBetaNF (hasType_betaNF ht) (isBetaNF_betaNF ht)
    (fullEtaSteps_betaNF_steps ht hη)

/-! ### Context Extraction and Replacement for Sort-Typed $\mathrm{NF}(\beta\eta^{-1})$ Terms -/

/-- If $(C[u])\,w_1 \cdots w_k \in \mathrm{NF}(\beta\eta^{-1})$ and $u : \iota$ has sort type,
then $u \in \mathrm{NF}(\beta\eta^{-1})$. -/
theorem ctx_fill_betaEtaLongNF_extract [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {C : Ctx S F V} (hC : C.LC) {u : TTerm S F V} {ι : S} (hu : HasType sig u (.base ι))
    {ws : List (TTerm S F V)} (h : IsBetaEtaLongNF sig ((C.fill sig u).multiApp ws)) :
    IsBetaEtaLongNF sig u := by
  induction C generalizing ws with
  | hole =>
    cases ws with
    | nil => simpa using h
    | cons w ws' =>
      obtain ⟨τ, hty⟩ := h.hasType
      obtain ⟨σs, hu_ty, hfa⟩ := HasType.multiApp_iff.mp hty
      cases hfa with
      | cons _ _ =>
        have := hu.unique hu_ty
        cases this
  | appL Z C ih =>
    rw [Ctx.fill_appL] at h
    have hZ_notabs : ¬ Z.IsAbs := by
      intro habs
      cases Z with
      | abs σ M =>
        have hstep : ((TTerm.abs σ M).multiApp (C.fill sig u :: ws)) =
            (TTerm.app (.abs σ M) (C.fill sig u)).multiApp ws := rfl
        rw [← hstep] at h
        exact IsBetaNF.not_abs_multiApp (List.cons_ne_nil _ _) h.lc h.1
      | _ => exact habs.elim
    rcases h.cases_spine with ⟨σ, _, M, heq, _⟩ | ⟨hd, args, _, heq, _, hargs⟩
    · have hargs := congrArg TTerm.spineArgs heq
      rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_app, TTerm.spineArgs_abs] at hargs
      simp at hargs
    · have hargs_eq := congrArg TTerm.spineArgs heq
      rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_app, TTerm.spineArgs_multiApp,
        TTerm.spineArgs_fvar, List.nil_append] at hargs_eq
      have hmem : C.fill sig u ∈ args := by
        rw [← hargs_eq]
        simp
      exact ih hC.2 (ws := []) (hargs (C.fill sig u) hmem)
  | appR C Z ih =>
    rw [Ctx.fill_appR] at h
    exact ih hC.1 (ws := Z :: ws) h
  | abs x C ih =>
    rw [Ctx.fill_abs] at h
    cases ws with
    | cons w ws' =>
      exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil w ws') h.lc h.1).elim
    | nil =>
      rw [TTerm.multiApp_nil] at h
      have hxnot : x ∉ ((C.fill sig u).close (.inr x)).fvVars := by
        rw [TTerm.fvVars_close_var]
        exact Finset.notMem_erase x _
      have hbody := h.abs_inv x rfl hxnot
      have hC' : C.LC := hC
      rw [TTerm.close_open_var x (Ctx.fill_lc hC' hu.lc)] at hbody
      exact ih hC' (ws := []) hbody

/-- If $(C[u])\,w_1 \cdots w_k \in \mathrm{NF}(\beta\eta^{-1})$ and $u, v : \iota$ have the same
sort type with $v \in \mathrm{NF}(\beta\eta^{-1})$, then
$(C[v])\,w_1 \cdots w_k \in \mathrm{NF}(\beta\eta^{-1})$. -/
theorem ctx_fill_betaEtaLongNF_replace [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {C : Ctx S F V} (hC : C.LC) {u v : TTerm S F V} {ι : S}
    (hu : HasType sig u (.base ι)) (hv : HasType sig v (.base ι))
    {ws : List (TTerm S F V)} (h : IsBetaEtaLongNF sig ((C.fill sig u).multiApp ws))
    (hv_bel : IsBetaEtaLongNF sig v) :
    IsBetaEtaLongNF sig ((C.fill sig v).multiApp ws) := by
  induction C generalizing ws with
  | hole =>
    cases ws with
    | nil => simpa using hv_bel
    | cons w ws' =>
      obtain ⟨τ, hty⟩ := h.hasType
      obtain ⟨σs, hu_ty, hfa⟩ := HasType.multiApp_iff.mp hty
      cases hfa with
      | cons _ _ => cases hu.unique hu_ty
  | appL Z C ih =>
    rw [Ctx.fill_appL] at h ⊢
    rcases h.cases_spine with ⟨σ, _, M, heq, _⟩ | ⟨hd, args, ι', heq, hty, hargs⟩
    · have hargs := congrArg TTerm.spineArgs heq
      rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_app, TTerm.spineArgs_abs] at hargs
      simp at hargs
    · have hsh : Z.spineHead = .fvar hd := by
        have h1 := congrArg TTerm.spineHead heq
        simpa [TTerm.spineHead_multiApp] using h1
      have hZ_eq : Z = (TTerm.fvar hd).multiApp Z.spineArgs := by
        rw [← hsh]; exact Z.multiApp_spineHead_spineArgs.symm
      have hargs_eq : Z.spineArgs ++ C.fill sig u :: ws = args := by
        have h1 := congrArg TTerm.spineArgs heq
        simpa [TTerm.spineArgs_multiApp, List.append_assoc] using h1
      have hCu_bel : IsBetaEtaLongNF sig (C.fill sig u) :=
        hargs (C.fill sig u) (hargs_eq ▸ by simp)
      have hCv_bel : IsBetaEtaLongNF sig (C.fill sig v) := ih hC.2 (ws := []) hCu_bel
      have hty_v : HasType sig ((Z.app (C.fill sig v)).multiApp ws) (.base ι') := by
        have h1 : HasType sig ((Z.app (C.fill sig u)).multiApp ws) (.base ι') := by rwa [heq]
        obtain ⟨σs, hZCu, hfa⟩ := HasType.multiApp_iff.mp h1
        cases hZCu with
        | app hZty hCuty =>
          exact HasType.multiApp_iff.mpr
            ⟨σs, HasType.app hZty (Ctx.hasType_replace hC.2 hu hv hCuty), hfa⟩
      have hrewrite : (Z.app (C.fill sig v)).multiApp ws =
          (TTerm.fvar hd).multiApp (Z.spineArgs ++ C.fill sig v :: ws) := by
        rw [TTerm.multiApp_append, ← hZ_eq]; rfl
      rw [hrewrite] at hty_v ⊢
      refine IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨ι', hty_v⟩, fun b hb ↦ ?_⟩
      rcases List.mem_append.mp hb with hbZ | hbR
      · exact hargs b (hargs_eq ▸ List.mem_append_left _ hbZ)
      · rcases List.mem_cons.mp hbR with rfl | hbw
        · exact hCv_bel
        · exact hargs b (hargs_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hbw))
  | appR C Z ih =>
    rw [Ctx.fill_appR] at h ⊢
    exact ih hC.1 (ws := Z :: ws) h
  | abs x C ih =>
    rw [Ctx.fill_abs] at h ⊢
    cases ws with
    | cons w ws' =>
      exact (IsBetaNF.not_abs_multiApp (List.cons_ne_nil w ws') h.lc h.1).elim
    | nil =>
      rw [TTerm.multiApp_nil] at h ⊢
      have hxnot_u : x ∉ ((C.fill sig u).close (.inr x)).fvVars := by
        rw [TTerm.fvVars_close_var]
        exact Finset.notMem_erase x _
      have hxnot_v : x ∉ ((C.fill sig v).close (.inr x)).fvVars := by
        rw [TTerm.fvVars_close_var]
        exact Finset.notMem_erase x _
      have hbody_u := h.abs_inv x rfl hxnot_u
      have hC' : C.LC := hC
      rw [TTerm.close_open_var x (Ctx.fill_lc hC' hu.lc)] at hbody_u
      have hbody_v : IsBetaEtaLongNF sig (C.fill sig v) := ih hC' (ws := []) hbody_u
      obtain ⟨τ', hty_v⟩ := hbody_v.hasType
      refine IsBetaEtaLongNF.abs_of_var (τ := τ') (x := x) rfl hxnot_v ?_ ?_
      · rwa [TTerm.close_open_var x (Ctx.fill_lc hC' hv.lc)]
      · rwa [TTerm.close_open_var x (Ctx.fill_lc hC' hv.lc)]

end BetaEtaLongNF

end Papers.arxiv_2606_25448
