module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateo Sanabria, Carlos Varela, Camilo
   Rocha, Nicolas Cardozo, "Equational and Inductive Reasoning for Maude in Athena",
   arXiv:2604.19475, https://arxiv.org/abs/2604.19475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19475.OrderSorted
public import Papers.arxiv_2604_19475.AthenaFOL

import Mathlib.Data.List.Forall2

/-!
# The Maude-to-Athena Translation `tr`, Conservativity, and Cast Erasure

This module formalizes Definition `def:translation` (the five-component translation
`tr = (tr_S, tr_F, tr_T, tr_E, tr_M)`) together with membership conservativity, substitution
commutation, and the unconditional backward direction of Theorem `theo:correquality`
(Equational Provability) of Sanabria, Varela, Rocha, and Cardozo, *Equational and Inductive
Reasoning for Maude in Athena* (`arXiv:2604.19475`, Section 3.2).

## Main definitions

- `AthenaSym`, `AthenaPred`, `trSort`, `trSig`: sort translation `tr_S` and function/cast/predicate
  signature translation `tr_F` and `tr_M`.
- `castApp`, `castChain`, `trTerm`, `trTermAt`, `trTermKind`: compositional term translation `tr_T`
  with explicit subsort casts.
- `coreEquations`, `structAttrEquations`, `trFuncEquations`, `trEqs`: the equational fragment
  `β_eq` produced by `tr_F` and `tr_E`.
- `trMemCond`, `trMemAxioms`, `trAxioms`: translated membership assertions `tr_M` and the full
  Athena assumption base `β`.
- `eraseTerm`: cast-erasure map from translated Athena terms back to order-sorted terms.

## Main results

- `trMemberships_conservative`: membership predicates `tr_M` are conservative over `β_eq` for
  equalities between translated terms (`β_eq ⊢_eq t = u ↔ β ⊢_FOL t = u ↔ β ⊨_FOL t = u`).
- `trTermAt_subst_provable`: `tr_T` commutes with sort-preserving substitution up to core cast
  equalities.
- `equationalProvability_backward`: unconditional soundness of the backward direction
  `tr_T^k(t) =_β tr_T^k(u) → t =_ℰ u` for all open terms under strict sensibility.
- `trTermAt_eraseTerm_provable`: every translated Athena term is provably equal under core
  equalities to the re-translation of its cast erasure.
-/

namespace Papers.arxiv_2604_19475

public section

universe u v w w'

/-! ### Translated Athena symbols, predicates, and signature `γ` (`tr_S`, `tr_F`, `tr_M`) -/

/-- Function symbols in the translated Athena signature `γ` (`main.tex`, Definition
`def:translation`(ii)): one maximal representative `f*` per argument-compatibility class and one
explicit cast symbol `Cast_{s → s'}` per strict subsort pair `s < s'`. -/
public inductive AthenaSym {S : Type u} {Op : Type v} [PartialOrder S]
    (sig : OSSignature S Op) : Type (max u v) where
  /-- Maximal representative `f*` of an argument-compatibility class in `sig`. -/
  | op (decl : OpDecl S Op) (hMax : sig.IsMaxRep decl) : AthenaSym sig
  /-- Explicit subsort cast symbol `Cast_{src → dst}` for `src < dst`. -/
  | cast (src dst : S) (hlt : src < dst) : AthenaSym sig

/-- Predicate symbols in the translated Athena signature `γ` (`main.tex`, Definition
`def:translation`(v)): one unary membership predicate `is_s : [tr_S(kind(s))] → Boolean` per
sort `s ∈ S`. -/
public inductive AthenaPred (S : Type u) : Type u where
  /-- Membership predicate `is_s` over the kind of `s`. -/
  | isSort (s : S) : AthenaPred S

/-- Sort translation `tr_S` (`main.tex`, Definition `def:translation`(i)): an isolated sort
admitting at least one constructor targeting it becomes an Athena `datatype`; all other sorts
become plain Athena `domain`s. -/
public noncomputable def trSort {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (s : S) :
    SortKind (AthenaSym T.sig) := by
  classical
  exact if IsIsolatedSort s ∧ ∃ c ∈ T.ctors.ops, c.cod = s then
    .datatype { sym | ∃ (c : OpDecl S Op) (hc : c ∈ T.ctors.ops),
      c.cod = s ∧ sym = .op (T.sig.maxRep hSS (T.ctors_sub hc))
        (T.sig.isMaxRep_maxRep hSS (T.ctors_sub hc)) }
  else
    .domain

/-- An isolated sort with at least one constructor targeting it translates to an Athena
`datatype`. -/
public theorem trSort_eq_datatype {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) {s : S}
    (hIso : IsIsolatedSort s) (hCtor : ∃ c ∈ T.ctors.ops, c.cod = s) :
    trSort T hSS s = .datatype { sym | ∃ (c : OpDecl S Op) (hc : c ∈ T.ctors.ops),
      c.cod = s ∧ sym = .op (T.sig.maxRep hSS (T.ctors_sub hc))
        (T.sig.isMaxRep_maxRep hSS (T.ctors_sub hc)) } := by
  classical
  simp only [trSort, hIso, hCtor, and_self, ↓reduceIte]

/-- A non-isolated sort, or a sort with no constructor targeting it, translates to a plain Athena
`domain`. -/
public theorem trSort_eq_domain {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) {s : S}
    (h : ¬ (IsIsolatedSort s ∧ ∃ c ∈ T.ctors.ops, c.cod = s)) :
    trSort T hSS s = .domain := by
  classical
  simp [trSort, h]

/-- Translated Athena many-sorted signature `γ` combining `tr_S`, `tr_F`, and `tr_M`
(`main.tex`, Definition `def:translation`(i), (ii), (v)). -/
public noncomputable abbrev trSig {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    MSSig S (AthenaSym T.sig) (AthenaPred S) where
  sortKind := trSort T hSS
  dom
    | .op d _ => d.dom
    | .cast src _ _ => [src]
  cod
    | .op d _ => d.cod
    | .cast _ dst _ => dst
  predDom
    | .isSort s => [kindTop hTop s]

/-- Variable space for universally quantified equations and axioms generated by `tr`:
`.inl v` indexes variables from the source Maude theory `T`, while `.inr i` (`i : Fin 3`)
indexes fresh variables for core equalities, ACU axioms, and cast injectivity. -/
public abbrev AthenaVar (V : Type w) : Type w := V ⊕ Fin 3

/-! ### Explicit subsort casts (`castApp`, `castChain`) -/

/-- Apply the explicit cast symbol `Cast_{src → dst}` (`src < dst`) to a term of sort `src`. -/
@[expose]
public noncomputable def castApp {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hlt : src < dst)
    (t : MSTerm (trSig T hSS hTop) varSort src) :
    MSTerm (trSig T hSS hTop) varSort dst :=
  MSTerm.app (AthenaSym.cast src dst hlt) fun i ↦ match i with
    | ⟨0, _⟩ => t

/-- Cast a translated term from `src` to `dst` (`src ≤ dst`): the identity when `src = dst`,
and `Cast_{src → dst}(t)` when `src < dst`. -/
public noncomputable def castChain {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hle : src ≤ dst)
    (t : MSTerm (trSig T hSS hTop) varSort src) :
    MSTerm (trSig T hSS hTop) varSort dst := by
  classical
  exact if h : src = dst then h ▸ t else castApp (lt_of_le_of_ne hle h) t

/-- Casting along reflexivity `s ≤ s` is the identity. -/
@[simp]
public theorem castChain_refl {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {s : S} (t : MSTerm (trSig T hSS hTop) varSort s) :
    castChain (le_refl s) t = t := by
  classical
  simp only [castChain, ↓reduceDIte]

/-- Casting along a strict subsort `src < dst` applies `castApp`. -/
public theorem castChain_of_lt {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hlt : src < dst)
    (t : MSTerm (trSig T hSS hTop) varSort src) :
    castChain (le_of_lt hlt) t = castApp hlt t := by
  classical
  have hne : src ≠ dst := ne_of_lt hlt
  simp only [castChain, hne, ↓reduceDIte]

/-- Substitution commutes with `castApp`. -/
public theorem castApp_subst {S : Type u} {Op : Type v} {V : Type w} {W₁ W₂ : Type*}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort₁ : W₁ → S} {varSort₂ : W₂ → S}
    (θ : ∀ x : W₁, MSTerm (trSig T hSS hTop) varSort₂ (varSort₁ x))
    {src dst : S} (hlt : src < dst) (t : MSTerm (trSig T hSS hTop) varSort₁ src) :
    (castApp hlt t).subst θ = castApp hlt (t.subst θ) := by
  simp only [castApp, MSTerm.subst_app_apply]
  congr 1
  funext i
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ i => simp at hi

/-- Substitution commutes with `castChain`. -/
public theorem castChain_subst {S : Type u} {Op : Type v} {V : Type w} {W₁ W₂ : Type*}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort₁ : W₁ → S} {varSort₂ : W₂ → S}
    (θ : ∀ x : W₁, MSTerm (trSig T hSS hTop) varSort₂ (varSort₁ x))
    {src dst : S} (hle : src ≤ dst) (t : MSTerm (trSig T hSS hTop) varSort₁ src) :
    (castChain hle t).subst θ = castChain hle (t.subst θ) := by
  classical
  by_cases h : src = dst
  · subst h
    simp only [castChain_refl]
  · simp only [castChain, h, ↓reduceDIte]
    exact castApp_subst θ (lt_of_le_of_ne hle h) t

/-- Evaluation of a single cast application `castApp hlt t` in a many-sorted algebra. -/
public theorem castApp_eval {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} (M : MSAlgebra (trSig T hSS hTop))
    (ρ : ∀ x : W, M.carrier (varSort x)) {src dst : S} (hlt : src < dst)
    (t : MSTerm (trSig T hSS hTop) varSort src) :
    (castApp hlt t).eval M ρ =
      M.evalFunc (.cast src dst hlt) (fun i ↦ match i with | ⟨0, _⟩ => t.eval M ρ) := by
  rw [castApp, MSTerm.eval_app]
  congr 1
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero j)

/-- Lifting to an empty bound context commutes with `castApp`. -/
public theorem castApp_toNilCtx {S : Type u} {Op : Type v} {V : Type w} {W : Type*}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hlt : src < dst)
    (t : MSTerm (trSig T hSS hTop) varSort src) :
    (castApp hlt t).toNilCtx = castApp hlt t.toNilCtx := by
  simp only [castApp, MSTerm.toNilCtx_app]
  congr 1
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero j)

/-- Lifting to an empty bound context commutes with `castChain`. -/
public theorem castChain_toNilCtx {S : Type u} {Op : Type v} {V : Type w} {W : Type*}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hle : src ≤ dst)
    (t : MSTerm (trSig T hSS hTop) varSort src) :
    (castChain hle t).toNilCtx = castChain hle t.toNilCtx := by
  classical
  by_cases h : src = dst
  · subst h
    simp only [castChain_refl]
  · rw [castChain_of_lt (lt_of_le_of_ne hle h), castChain_of_lt (lt_of_le_of_ne hle h)]
    exact castApp_toNilCtx (lt_of_le_of_ne hle h) t

/-- Congruence of `castApp` under `MSEqProvable`. -/
public theorem MSEqProvable.castApp_cong {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {eqs : Set (MSEquation (trSig T hSS hTop) (AthenaVar V))} {varSort : W → S}
    {src dst : S} (hlt : src < dst) {t u : MSTerm (trSig T hSS hTop) varSort src}
    (h : MSEqProvable eqs varSort t u) :
    MSEqProvable eqs varSort (castApp hlt t) (castApp hlt u) := by
  simp only [castApp]
  apply MSEqProvable.cong
  intro i
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => exact h
  | succ i => simp at hi

/-- Congruence of `castChain` under `MSEqProvable`. -/
public theorem MSEqProvable.castChain_cong {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {eqs : Set (MSEquation (trSig T hSS hTop) (AthenaVar V))} {varSort : W → S}
    {src dst : S} (hle : src ≤ dst) {t u : MSTerm (trSig T hSS hTop) varSort src}
    (h : MSEqProvable eqs varSort t u) :
    MSEqProvable eqs varSort (castChain hle t) (castChain hle u) := by
  classical
  by_cases heq : src = dst
  · subst heq
    simpa only [castChain_refl] using h
  · rw [castChain_of_lt (lt_of_le_of_ne hle heq), castChain_of_lt (lt_of_le_of_ne hle heq)]
    exact MSEqProvable.castApp_cong (lt_of_le_of_ne hle heq) h

/-- Congruence of `castChain` under `MSFOLProvable`. -/
public theorem MSFOLProvable.castChain_cong {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {Γ : Set (MSOpenAxiom (trSig T hSS hTop) (AthenaVar V))} {varSort : W → S}
    {src dst : S} (hle : src ≤ dst) {t u : MSTerm (trSig T hSS hTop) varSort src}
    (h : MSFOLProvable Γ varSort (.equal t.toNilCtx u.toNilCtx)) :
    MSFOLProvable Γ varSort (.equal (castChain hle t).toNilCtx (castChain hle u).toNilCtx) := by
  classical
  by_cases heq : src = dst
  · subst heq
    simpa only [castChain_refl] using h
  · rw [castChain_of_lt (lt_of_le_of_ne hle heq), castChain_of_lt (lt_of_le_of_ne hle heq)]
    simp only [castApp]
    apply MSFOLProvable.eqCongFunc
    intro i
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => exact h
    | succ i => simp at hi

/-! ### Term translation `tr_T` (`def:translation`(iii)) -/

/-- Length equality from `List.Forall₂`. -/
public theorem forall₂_length_eq {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ htl => congrArg Nat.succ (forall₂_length_eq htl)

/-- Elementwise indexing extraction from `List.Forall₂`. -/
public theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]
  | _ :: _, _ :: _, .cons hab _, 0, _, _ => hab
  | _ :: _, _ :: _, .cons _ htl, i + 1, h₁, h₂ =>
    forall₂_getElem htl i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

/-- Construct `List.Forall₂` from equal lengths and elementwise relation. -/
public theorem forall₂_of_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]) →
      List.Forall₂ R l₁ l₂
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, h =>
    .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (forall₂_of_getElem (Nat.succ.inj hlen) fun i h₁ h₂ ↦
        h (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))

private noncomputable def argAt {S : Type u} {Op : Type v} {W : Type w'} [PartialOrder S]
    {sig : OSSignature S Op} {varSort : W → S} {args : List (RawTerm Op W)} {ds : List S}
    (hargs : List.Forall₂ (RawTerm.HasSort sig varSort) args ds) (i : Fin ds.length) :
    { a : RawTerm Op W // a ∈ args ∧ a.HasSort sig varSort (ds[i]) } :=
  ⟨args[i.val]'(hargs.length_eq.symm ▸ i.isLt),
    List.getElem_mem _,
    forall₂_getElem hargs i.val (hargs.length_eq.symm ▸ i.isLt) i.isLt⟩

/-- Compositional term translation `tr_T(t)` (`main.tex`, Definition `def:translation`(iii)),
producing a many-sorted Athena term whose sort is the unique least sort of `t`. -/
public noncomputable def trTerm {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (varSort : W → S) (t : RawTerm Op W) (ht : ∃ s, t.HasSort T.sig varSort s) :
    MSTerm (trSig T hSS hTop) varSort (t.leastSort hSS.stronglySensible ht) :=
  match t with
  | .var x =>
    (RawTerm.leastSort_var hSS.stronglySensible x ht).symm ▸ MSTerm.var x
  | .app op args =>
    have hex : ∃ d ∈ T.sig.ops, d.name = op ∧
        List.Forall₂ (RawTerm.HasSort T.sig varSort) args d.dom := by
      obtain ⟨s, hs⟩ := ht
      generalize heq : RawTerm.app op args = u at hs
      cases hs with
      | var => cases heq
      | @app d hd _ hargs _ _ =>
        injection heq with hname hargsEq
        subst hargsEq
        exact ⟨d, hd, hname.symm, hargs⟩
    let d := hex.choose
    let hd : d ∈ T.sig.ops := hex.choose_spec.1
    let hname : d.name = op := hex.choose_spec.2.1
    let hargs : List.Forall₂ (RawTerm.HasSort T.sig varSort) args d.dom := hex.choose_spec.2.2
    let fStar := T.sig.maxRep hSS hd
    have hdomLe : List.Forall₂ (· ≤ ·) d.dom fStar.dom := T.sig.dom_le_maxRep hSS hd
    have hcodEq : fStar.cod = (RawTerm.app op args).leastSort hSS.stronglySensible ht := by
      rw [T.sig.maxRep_cod hSS hd]
      have ht' : ∃ s, (RawTerm.app d.name args).HasSort T.sig varSort s := hname.symm ▸ ht
      have hls := RawTerm.leastSort_app hSS.stronglySensible hd hargs ht'
      have haux : ∀ {op₁ op₂ : Op} (he : op₁ = op₂)
          (h₁ : ∃ s, (RawTerm.app op₁ args).HasSort T.sig varSort s)
          (h₂ : ∃ s, (RawTerm.app op₂ args).HasSort T.sig varSort s),
          (RawTerm.app op₁ args).leastSort hSS.stronglySensible h₁ =
            (RawTerm.app op₂ args).leastSort hSS.stronglySensible h₂ := by
        intro _ _ he _ _; subst he; rfl
      exact (hls.symm).trans (haux hname ht' ht)
    hcodEq ▸ MSTerm.app (AthenaSym.op fStar (T.sig.isMaxRep_maxRep hSS hd)) fun i ↦
      have hiD : i.val < d.dom.length := hdomLe.length_eq.symm ▸ i.isLt
      have harg := argAt hargs ⟨i.val, hiD⟩
      have hleDom : d.dom[i.val]'hiD ≤ fStar.dom[i.val]'i.isLt :=
        forall₂_getElem hdomLe i.val hiD i.isLt
      have hsort : harg.val.HasSort T.sig varSort (fStar.dom[i.val]'i.isLt) :=
        harg.property.2.mono hleDom
      castChain (harg.val.leastSort_le hSS.stronglySensible ⟨_, hsort⟩ hsort)
        (trTerm T hSS hTop varSort harg.val ⟨_, hsort⟩)
termination_by t.size
decreasing_by
  exact RawTerm.size_lt_app harg.property.1

/-- Translation `tr_T` of a well-sorted term lifted to a target sort `s` via `castChain`. -/
public noncomputable def trTermAt {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {t : RawTerm Op W} {s : S} (ht : t.HasSort T.sig varSort s) :
    MSTerm (trSig T hSS hTop) varSort s :=
  castChain (t.leastSort_le hSS.stronglySensible ⟨s, ht⟩ ht)
    (trTerm T hSS hTop varSort t ⟨s, ht⟩)

/-- Translation `tr_T` of a well-sorted term lifted to its kind representative `kindTop hTop s`. -/
public noncomputable abbrev trTermKind {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {t : RawTerm Op W} {s : S} (ht : t.HasSort T.sig varSort s) :
    MSTerm (trSig T hSS hTop) varSort (kindTop hTop s) :=
  trTermAt T hSS hTop (ht.mono (self_le_kindTop hTop s))

/-- Proof irrelevance for `trTermAt`: the translated term depends only on `t` and `s`, not on the
sort derivation `ht`. -/
public theorem trTermAt_proof_irrel {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {t : RawTerm Op W} {s : S} (h₁ h₂ : t.HasSort T.sig varSort s) :
    trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := rfl

private theorem castChain_eq_rec {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {s₁ s₂ s₃ : S} (heq : s₁ = s₂) (hle : s₂ ≤ s₃)
    (t : MSTerm (trSig T hSS hTop) varSort s₁) :
    castChain hle (heq ▸ t) = castChain (heq ▸ hle) t := by
  subst heq
  rfl

/-- Equation lemma for `trTermAt` on a variable. -/
public theorem trTermAt_var {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {x : W} {s : S} (h : varSort x ≤ s) :
    trTermAt T hSS hTop (RawTerm.HasSort.var (sig := T.sig) (varSort := varSort) h) =
      castChain h (MSTerm.var x) := by
  simp only [trTermAt, trTerm]
  exact castChain_eq_rec (RawTerm.leastSort_var hSS.stronglySensible x _).symm _ (MSTerm.var x)

/-- Equation lemma for `trTermAt` on an operator application: independent of which compatible
declaration `d ∈ T.sig.ops` types the application, it always selects `f* = T.sig.maxRep hSS hd`. -/
public theorem trTermAt_app {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {d : OpDecl S Op} (hd : d ∈ T.sig.ops)
    {args : List (RawTerm Op W)}
    (hargs : List.Forall₂ (RawTerm.HasSort T.sig varSort) args d.dom)
    {s : S} (hcod : d.cod ≤ s) :
    trTermAt T hSS hTop (RawTerm.HasSort.app hd hargs hcod) =
      castChain (le_of_eq_of_le (T.sig.maxRep_cod hSS hd) hcod)
        (MSTerm.app (AthenaSym.op (T.sig.maxRep hSS hd) (T.sig.isMaxRep_maxRep hSS hd))
          fun i ↦ trTermAt T hSS hTop
            ((forall₂_getElem hargs i.val
                ((forall₂_length_eq hargs).symm ▸
                  (forall₂_length_eq (T.sig.dom_le_maxRep hSS hd)).symm ▸ i.isLt)
                ((forall₂_length_eq (T.sig.dom_le_maxRep hSS hd)).symm ▸ i.isLt)).mono
              (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val
                ((forall₂_length_eq (T.sig.dom_le_maxRep hSS hd)).symm ▸ i.isLt) i.isLt))) := by
  unfold trTermAt
  conv_lhs => rw [trTerm]
  dsimp only
  set hex : ∃ d' ∈ T.sig.ops, d'.name = d.name ∧
      List.Forall₂ (RawTerm.HasSort T.sig varSort) args d'.dom :=
    ⟨d, hd, rfl, hargs⟩
  set d₀ := hex.choose
  have hd₀ : d₀ ∈ T.sig.ops := hex.choose_spec.1
  have hname₀ : d₀.name = d.name := hex.choose_spec.2.1
  have hargs₀ : List.Forall₂ (RawTerm.HasSort T.sig varSort) args d₀.dom := hex.choose_spec.2.2
  have hcompat : ArgCompatible d₀ d :=
    RawTerm.argCompatible_of_app_hasSort hSS.stronglySensible hname₀ hargs₀ hargs
  have hfEq : T.sig.maxRep hSS hd₀ = T.sig.maxRep hSS hd :=
    T.sig.maxRep_eq_of_argCompatible hSS hd₀ hd hcompat
  rw [castChain_eq_rec]
  have hgen : ∀ (f₁ f₂ : OpDecl S Op) (hm₁ : T.sig.IsMaxRep f₁) (hm₂ : T.sig.IsMaxRep f₂)
      (hfeq : f₁ = f₂) (hle₁ : f₁.cod ≤ s) (hle₂ : f₂.cod ≤ s)
      (a₁ : ∀ i : Fin f₁.dom.length, MSTerm (trSig T hSS hTop) varSort (f₁.dom[i]))
      (a₂ : ∀ i : Fin f₂.dom.length, MSTerm (trSig T hSS hTop) varSort (f₂.dom[i])),
      (∀ (i : ℕ) (h₁ : i < f₁.dom.length) (h₂ : i < f₂.dom.length),
        HEq (a₁ ⟨i, h₁⟩) (a₂ ⟨i, h₂⟩)) →
      castChain hle₁ (MSTerm.app (AthenaSym.op f₁ hm₁) a₁) =
        castChain hle₂ (MSTerm.app (AthenaSym.op f₂ hm₂) a₂) := by
    intro f₁ f₂ hm₁ hm₂ hfeq hle₁ hle₂ a₁ a₂ ha
    subst hfeq
    congr 2
    funext i
    exact eq_of_heq (ha i.val i.isLt i.isLt)
  apply hgen _ _ _ _ hfEq
  intro i h₁ h₂
  have hsortEq : (T.sig.maxRep hSS hd₀).dom[i]'h₁ = (T.sig.maxRep hSS hd).dom[i]'h₂ := by
    simp only [hfEq]
  have htr : ∀ {s₁ s₂ : S} (hsEq : s₁ = s₂) {a : RawTerm Op W}
      (ht₁ ht₂ : ∃ s, a.HasSort T.sig varSort s)
      (hle₁ : a.leastSort hSS.stronglySensible ht₁ ≤ s₁)
      (hle₂ : a.leastSort hSS.stronglySensible ht₂ ≤ s₂),
      HEq (castChain hle₁ (trTerm T hSS hTop varSort a ht₁))
        (castChain hle₂ (trTerm T hSS hTop varSort a ht₂)) := by
    intro s₁ s₂ hsEq a _ _ _ _
    subst hsEq
    exact HEq.rfl
  dsimp only [argAt]
  exact htr hsortEq _ _ _ _

/-- Lifting a ground term commutes with `trTermAt`. -/
public theorem trTermAt_liftGround {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {e : RawTerm Op Empty} {s : S} (he : e.HasSort T.sig Empty.elim s) :
    trTermAt T hSS hTop (he.liftGround (varSortW := varSort)) =
      (trTermAt T hSS hTop he).liftEmpty := by
  revert s he
  refine RawTerm.ind
    (P := fun e ↦ ∀ {s} (he : e.HasSort T.sig Empty.elim s),
      trTermAt T hSS hTop (he.liftGround (varSortW := varSort)) =
        (trTermAt T hSS hTop he).liftEmpty)
    (fun x ↦ x.elim) (fun op args ih s he ↦ ?_) e
  have hex : ∃ d ∈ T.sig.ops, d.name = op ∧
      List.Forall₂ (RawTerm.HasSort T.sig Empty.elim) args d.dom ∧ d.cod ≤ s := by
    generalize hEq : RawTerm.app op args = u at he
    cases he with
    | var => cases hEq
    | @app d hd _ hargs _ hcod =>
      injection hEq with hname hargsEq
      subst hargsEq
      exact ⟨d, hd, hname.symm, hargs, hcod⟩
  obtain ⟨d, hd, hname, hargs, hcod⟩ := hex
  subst hname
  have he' : (RawTerm.app d.name args).HasSort T.sig Empty.elim s := .app hd hargs hcod
  have hargsL : List.Forall₂ (RawTerm.HasSort T.sig varSort)
      (args.map RawTerm.liftGround) d.dom :=
    List.forall₂_map_left_iff.mpr (hargs.imp fun _ _ h ↦ h.liftGround)
  have hEqL : trTermAt T hSS hTop (he.liftGround (varSortW := varSort)) =
      trTermAt T hSS hTop (RawTerm.HasSort.app hd hargsL hcod) := by
    have haux : ∀ {u v : RawTerm Op W} (huv : u = v)
        (hu : u.HasSort T.sig varSort s) (hv : v.HasSort T.sig varSort s),
        trTermAt T hSS hTop hu = trTermAt T hSS hTop hv := by
      intro _ _ huv _ _; subst huv; rfl
    exact haux (RawTerm.liftGround_app d.name args) _ _
  rw [hEqL, trTermAt_app T hSS hTop hd hargsL hcod, trTermAt_proof_irrel T hSS hTop he he',
    trTermAt_app T hSS hTop hd hargs hcod, MSTerm.liftEmpty_eq_subst, castChain_subst]
  congr 1
  simp only [MSTerm.subst_app_apply]
  congr 1
  funext i
  have hiD : i.val < d.dom.length := (T.sig.dom_le_maxRep hSS hd).length_eq.symm ▸ i.isLt
  have hiA : i.val < args.length := hargs.length_eq.symm ▸ hiD
  have hmem : args[i.val]'hiA ∈ args := List.getElem_mem hiA
  have hih := ih _ hmem
    ((forall₂_getElem hargs i.val hiA hiD).mono
      (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt))
  rw [← MSTerm.liftEmpty_eq_subst, ← hih]
  have hget : (args.map (RawTerm.liftGround (W := W)))[i.val]'(by simpa using hiA) =
      (args[i.val]'hiA).liftGround := by
    simp only [List.getElem_map]
  have haux : ∀ {u v : RawTerm Op W} (huv : u = v)
      {s' : S} (hu : u.HasSort T.sig varSort s') (hv : v.HasSort T.sig varSort s'),
      trTermAt T hSS hTop hu = trTermAt T hSS hTop hv := by
    intro _ _ huv _ _ _; subst huv; rfl
  exact haux hget _ _

/-! ### Core equalities, structural axioms, translated equations, and memberships -/

/-- Core equalities `Cast_{s₂ → s₃}(Cast_{s₁ → s₂}(x)) = Cast_{s₁ → s₃}(x)` for every strict
composable chain `s₁ < s₂ < s₃` (`main.tex`, Definition `def:translation`(iv)). -/
@[expose]
public def coreEquations {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSEquation (trSig T hSS hTop) (AthenaVar V)) :=
  { eq | ∃ (s₁ s₂ s₃ : S) (h₁₂ : s₁ < s₂) (h₂₃ : s₂ < s₃),
      eq = ⟨fun _ ↦ s₁, s₃,
        castApp h₂₃ (castApp h₁₂ (MSTerm.var (.inr 0))),
        castApp (lt_trans h₁₂ h₂₃) (MSTerm.var (.inr 0))⟩ }

/-- Under `coreEquations`, composing any two `castChain`s is provably equal to a single
`castChain`. -/
public theorem castChain_comp_provable {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {eqs : Set (MSEquation (trSig T hSS hTop) (AthenaVar V))}
    (hCore : coreEquations T hSS hTop ⊆ eqs)
    {varSort : W → S} {s₁ s₂ s₃ : S} (h₁₂ : s₁ ≤ s₂) (h₂₃ : s₂ ≤ s₃)
    (t : MSTerm (trSig T hSS hTop) varSort s₁) :
    MSEqProvable eqs varSort
      (castChain h₂₃ (castChain h₁₂ t)) (castChain (le_trans h₁₂ h₂₃) t) := by
  classical
  by_cases h₁ : s₁ = s₂
  · subst h₁; simp only [castChain_refl]; exact .refl _
  · by_cases h₂ : s₂ = s₃
    · subst h₂; simp only [castChain_refl]; exact .refl _
    · have hlt₁₂ : s₁ < s₂ := lt_of_le_of_ne h₁₂ h₁
      have hlt₂₃ : s₂ < s₃ := lt_of_le_of_ne h₂₃ h₂
      have hlt₁₃ : s₁ < s₃ := lt_trans hlt₁₂ hlt₂₃
      rw [castChain_of_lt hlt₁₂, castChain_of_lt hlt₂₃, castChain_of_lt hlt₁₃]
      have hmem : (⟨fun _ ↦ s₁, s₃,
          castApp hlt₂₃ (castApp hlt₁₂ (MSTerm.var (.inr 0))),
          castApp hlt₁₃ (MSTerm.var (.inr 0))⟩ :
          MSEquation (trSig T hSS hTop) (AthenaVar V)) ∈ eqs :=
        hCore ⟨s₁, s₂, s₃, hlt₁₂, hlt₂₃, rfl⟩
      have hinst := MSEqProvable.inst (eqs := eqs) (varSort := varSort) hmem (fun _ ↦ t)
      simpa only [castApp_subst, MSTerm.subst_var_apply] using hinst

/-- Monotonicity of `trTermAt` under subsort casts:
`castChain hle (trTermAt ht) =_core trTermAt (ht.mono hle)`. -/
public theorem trTermAt_mono_provable {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {eqs : Set (MSEquation (trSig T hSS hTop) (AthenaVar V))}
    (hCore : coreEquations T hSS hTop ⊆ eqs)
    {varSort : W → S} {t : RawTerm Op W} {s₁ s₂ : S}
    (ht : t.HasSort T.sig varSort s₁) (hle : s₁ ≤ s₂) :
    MSEqProvable eqs varSort
      (castChain hle (trTermAt T hSS hTop ht)) (trTermAt T hSS hTop (ht.mono hle)) :=
  castChain_comp_provable hCore _ hle _

/-- Binary application helper for homogeneous binary maximal declarations `d : s × s → s`. -/
@[expose]
public noncomputable def binApp {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {d : OpDecl S Op} (hd : T.sig.IsMaxRep d) {s : S}
    (hdom : d.dom = [s, s]) (hcod : d.cod = s)
    (a b : MSTerm (trSig T hSS hTop) varSort s) :
    MSTerm (trSig T hSS hTop) varSort s :=
  hcod ▸ MSTerm.app (AthenaSym.op d hd) fun i ↦
    match i with
    | ⟨0, _⟩ => (by simp [hdom] : s = d.dom[0]'(by simp [hdom])) ▸ a
    | ⟨1, _⟩ => (by simp [hdom] : s = d.dom[1]'(by simp [hdom])) ▸ b
    | ⟨k + 2, hk⟩ => absurd (by simpa [hdom] using hk : k + 2 < 2) (by omega)

/-- Substitution commutes with `binApp`. -/
public theorem binApp_subst {S : Type u} {Op : Type v} {V : Type w} {W₁ W₂ : Type*}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort₁ : W₁ → S} {varSort₂ : W₂ → S}
    (θ : ∀ x : W₁, MSTerm (trSig T hSS hTop) varSort₂ (varSort₁ x))
    {d : OpDecl S Op} (hd : T.sig.IsMaxRep d) {s : S}
    (hdom : d.dom = [s, s]) (hcod : d.cod = s)
    (a b : MSTerm (trSig T hSS hTop) varSort₁ s) :
    (binApp hd hdom hcod a b).subst θ = binApp hd hdom hcod (a.subst θ) (b.subst θ) := by
  rcases d with ⟨name, dom, cod⟩
  dsimp only at hdom hcod
  subst hdom; subst hcod
  simp only [binApp, MSTerm.subst_app_apply]
  congr 1
  funext i
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => simp at hi; omega

/-- `trTermAt` on a binary maximal operator application reduces to `binApp`. -/
public theorem trTermAt_binApp {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {d : OpDecl S Op} (hd : T.sig.IsMaxRep d) {s : S}
    (hdom : d.dom = [s, s]) (hcod : d.cod = s)
    {a b : RawTerm Op W} (ha : a.HasSort T.sig varSort s) (hb : b.HasSort T.sig varSort s) :
    trTermAt T hSS hTop
      (RawTerm.HasSort.app hd.mem (hdom ▸ List.Forall₂.cons ha (.cons hb .nil)) (le_of_eq hcod)) =
      binApp hd hdom hcod (trTermAt T hSS hTop ha) (trTermAt T hSS hTop hb) := by
  have hmax : T.sig.maxRep hSS hd.mem = d := T.sig.maxRep_of_isMaxRep hSS hd
  have hargsAB : List.Forall₂ (RawTerm.HasSort T.sig varSort) [a, b] d.dom :=
    hdom ▸ List.Forall₂.cons ha (.cons hb .nil)
  rw [trTermAt_app T hSS hTop hd.mem hargsAB (le_of_eq hcod)]
  have haux : ∀ (f : OpDecl S Op) (hf : T.sig.IsMaxRep f) (hfeq : f = d)
      (hle : f.cod ≤ s)
      (args : ∀ i : Fin f.dom.length, MSTerm (trSig T hSS hTop) varSort (f.dom[i])),
      (∀ (i : ℕ) (hi : i < f.dom.length),
        (i = 0 → HEq (args ⟨i, hi⟩) (trTermAt T hSS hTop ha)) ∧
        (i = 1 → HEq (args ⟨i, hi⟩) (trTermAt T hSS hTop hb))) →
      castChain hle (MSTerm.app (AthenaSym.op f hf) args) =
        binApp hd hdom hcod (trTermAt T hSS hTop ha) (trTermAt T hSS hTop hb) := by
    intro f hf hfeq hle args hargs
    subst hfeq
    rcases f with ⟨name, dom, cod⟩
    dsimp only at hdom hcod hle
    subst hdom; subst hcod
    simp only [castChain_refl, binApp]
    congr 1
    funext i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => exact eq_of_heq ((hargs 0 hi).1 rfl)
    | 1 => exact eq_of_heq ((hargs 1 hi).2 rfl)
    | k + 2 => simp at hi; omega
  apply haux _ _ hmax
  intro i hi
  constructor
  · intro hi0; subst hi0
    have hsortEq : (T.sig.maxRep hSS hd.mem).dom[0]'hi = s := by simp [hmax, hdom]
    have htr : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (h₁ : a.HasSort T.sig varSort s₁)
        (h₂ : a.HasSort T.sig varSort s₂),
        HEq (trTermAt T hSS hTop h₁) (trTermAt T hSS hTop h₂) := by
      intro _ _ h _ _; subst h; exact HEq.rfl
    exact htr hsortEq _ _
  · intro hi1; subst hi1
    have hsortEq : (T.sig.maxRep hSS hd.mem).dom[1]'hi = s := by simp [hmax, hdom]
    have htr : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (h₁ : b.HasSort T.sig varSort s₁)
        (h₂ : b.HasSort T.sig varSort s₂),
        HEq (trTermAt T hSS hTop h₁) (trTermAt T hSS hTop h₂) := by
      intro _ _ h _ _; subst h; exact HEq.rfl
    exact htr hsortEq _ _

/-- Structural axiom equations generated by `tr_F` for `assoc`, `comm`, and `id: e` attributes in
`T.attrs` (`main.tex`, Definition `def:translation`(ii)). -/
@[expose]
public def structAttrEquations {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSEquation (trSig T hSS hTop) (AthenaVar V)) :=
  { eq |
    (∃ d hd s hdom hcod, StructAttr.assoc d hd s hdom hcod ∈ T.attrs ∧
      eq = ⟨fun _ ↦ s, s,
        binApp hd hdom hcod
          (binApp hd hdom hcod (.var (.inr 0)) (.var (.inr 1))) (.var (.inr 2)),
        binApp hd hdom hcod
          (.var (.inr 0)) (binApp hd hdom hcod (.var (.inr 1)) (.var (.inr 2)))⟩)
    ∨
    (∃ d hd s hdom hcod, StructAttr.comm d hd s hdom hcod ∈ T.attrs ∧
      eq = ⟨fun _ ↦ s, s,
        binApp hd hdom hcod (.var (.inr 0)) (.var (.inr 1)),
        binApp hd hdom hcod (.var (.inr 1)) (.var (.inr 0))⟩)
    ∨
    (∃ d hd s hdom hcod e he, StructAttr.id d hd s hdom hcod e he ∈ T.attrs ∧
      (eq = ⟨fun _ ↦ s, s,
          binApp hd hdom hcod (trTermAt T hSS hTop he).liftEmpty (.var (.inr 0)),
          .var (.inr 0)⟩
        ∨
       eq = ⟨fun _ ↦ s, s,
          binApp hd hdom hcod (.var (.inr 0)) (trTermAt T hSS hTop he).liftEmpty,
          .var (.inr 0)⟩)) }

/-- Canonical common sort at which `tr_E` translates an equation `l = r`:
the least sort `s_l` of `l` when `s_r ≤ s_l` (covering every sort-decreasing Maude equation),
`s_r` when `s_l ≤ s_r`, and the kind top `kindTop hTop s_l` otherwise. -/
public noncomputable def eqTargetSort {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    {sig : OSSignature S Op} (hStrong : sig.StronglySensible) (hTop : HasKindTop S)
    (eq : OSEquation S Op V sig) : S := by
  classical
  let sL := eq.lhs.leastSort hStrong ⟨eq.lhsSort, eq.lhs_hasSort⟩
  let sR := eq.rhs.leastSort hStrong ⟨eq.rhsSort, eq.rhs_hasSort⟩
  exact if sR ≤ sL then sL else if sL ≤ sR then sR else kindTop hTop sL

/-- `eq.lhs` has sort `eqTargetSort hStrong hTop eq`. -/
public theorem eqTargetSort_lhs_hasSort {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    {sig : OSSignature S Op} (hStrong : sig.StronglySensible) (hTop : HasKindTop S)
    (eq : OSEquation S Op V sig) :
    eq.lhs.HasSort sig eq.varSort (eqTargetSort hStrong hTop eq) := by
  classical
  simp only [eqTargetSort]
  split_ifs with h₁ h₂
  · exact eq.lhs.hasSort_leastSort hStrong ⟨eq.lhsSort, eq.lhs_hasSort⟩
  · exact (eq.lhs.hasSort_leastSort hStrong ⟨eq.lhsSort, eq.lhs_hasSort⟩).mono h₂
  · exact (eq.lhs.hasSort_leastSort hStrong ⟨eq.lhsSort, eq.lhs_hasSort⟩).mono
      (self_le_kindTop hTop _)

/-- `eq.rhs` has sort `eqTargetSort hStrong hTop eq`. -/
public theorem eqTargetSort_rhs_hasSort {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    {sig : OSSignature S Op} (hStrong : sig.StronglySensible) (hTop : HasKindTop S)
    (eq : OSEquation S Op V sig) :
    eq.rhs.HasSort sig eq.varSort (eqTargetSort hStrong hTop eq) := by
  classical
  simp only [eqTargetSort]
  split_ifs with h₁ h₂
  · exact (eq.rhs.hasSort_leastSort hStrong ⟨eq.rhsSort, eq.rhs_hasSort⟩).mono h₁
  · exact eq.rhs.hasSort_leastSort hStrong ⟨eq.rhsSort, eq.rhs_hasSort⟩
  · have hk : SameKind (eq.lhs.leastSort hStrong ⟨eq.lhsSort, eq.lhs_hasSort⟩)
        (eq.rhs.leastSort hStrong ⟨eq.rhsSort, eq.rhs_hasSort⟩) :=
      sameKind_trans (sameKind_of_le (eq.lhs.leastSort_le hStrong _ eq.lhs_hasSort))
        (sameKind_trans eq.sameKind
          (sameKind_of_ge (eq.rhs.leastSort_le hStrong _ eq.rhs_hasSort)))
    exact (eq.rhs.hasSort_leastSort hStrong ⟨eq.rhsSort, eq.rhs_hasSort⟩).mono
      (le_kindTop_of_sameKind hTop hk)

/-- For a sort-decreasing equation, `eqTargetSort` equals the least sort of `eq.lhs`. -/
public theorem eqTargetSort_of_sortDecreasing {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] {sig : OSSignature S Op} (hStrong : sig.StronglySensible)
    (hTop : HasKindTop S) (eq : OSEquation S Op V sig)
    (hSD : ∀ s, eq.lhs.HasSort sig eq.varSort s → eq.rhs.HasSort sig eq.varSort s) :
    eqTargetSort hStrong hTop eq = eq.lhs.leastSort hStrong ⟨eq.lhsSort, eq.lhs_hasSort⟩ := by
  classical
  have hle : eq.rhs.leastSort hStrong ⟨eq.rhsSort, eq.rhs_hasSort⟩ ≤
      eq.lhs.leastSort hStrong ⟨eq.lhsSort, eq.lhs_hasSort⟩ :=
    eq.rhs.leastSort_le hStrong _ (hSD _ (eq.lhs.hasSort_leastSort hStrong _))
  simp only [eqTargetSort, hle, ↓reduceIte]

/-- Extend a source variable sort assignment `varSort : V → S` to `AthenaVar V = V ⊕ Fin 3`. -/
public abbrev liftVarSort {S : Type u} {V : Type w} (varSort : V → S) (sDefault : S) :
    AthenaVar V → S
  | .inl v => varSort v
  | .inr _ => sDefault

/-- Embed an `MSTerm` over `V` into `AthenaVar V`. -/
public noncomputable def liftAthenaTerm {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : V → S} {sDefault s : S}
    (t : MSTerm (trSig T hSS hTop) varSort s) :
    MSTerm (trSig T hSS hTop) (liftVarSort varSort sDefault) s :=
  t.subst (fun v ↦ MSTerm.var (varSort := liftVarSort varSort sDefault) (.inl v))

/-- Substituting into `liftAthenaTerm` acts via the `.inl` branch of `σ`. -/
public theorem liftAthenaTerm_subst {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSortV : V → S} {varSortW : W → S} {sDefault s : S}
    (σ : ∀ x : AthenaVar V, MSTerm (trSig T hSS hTop) varSortW (liftVarSort varSortV sDefault x))
    (m : MSTerm (trSig T hSS hTop) varSortV s) :
    (liftAthenaTerm (sDefault := sDefault) m).subst σ = m.subst (fun v ↦ σ (.inl v)) := by
  rw [liftAthenaTerm, MSTerm.subst_comp]
  simp only [MSTerm.subst_var_apply]

/-- Evaluating `liftAthenaTerm m` acts via the `.inl` branch of `ρ`. -/
@[simp]
public theorem liftAthenaTerm_eval {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : V → S} {sDefault s : S}
    (M : MSAlgebra (trSig T hSS hTop))
    (ρ : ∀ x : AthenaVar V, M.carrier (liftVarSort varSort sDefault x))
    (m : MSTerm (trSig T hSS hTop) varSort s) :
    (liftAthenaTerm (sDefault := sDefault) m).eval M ρ = m.eval M (fun v ↦ ρ (.inl v)) := by
  rw [liftAthenaTerm, MSTerm.eval_subst]
  simp only [MSTerm.eval_var]

/-- Translated functional equations `tr_E(l = r)` (`main.tex`, Definition `def:translation`(iv)). -/
@[expose]
public def trFuncEquations {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSEquation (trSig T hSS hTop) (AthenaVar V)) :=
  { mseq | ∃ eq ∈ T.eqs,
      mseq = ⟨liftVarSort eq.varSort eq.lhsSort, eqTargetSort hSS.stronglySensible hTop eq,
        liftAthenaTerm
          (trTermAt T hSS hTop (eqTargetSort_lhs_hasSort hSS.stronglySensible hTop eq)),
        liftAthenaTerm
          (trTermAt T hSS hTop (eqTargetSort_rhs_hasSort hSS.stronglySensible hTop eq))⟩ }

/-- The complete equational fragment `β_eq` of `tr(ℰ)`: translated functional equations,
translated ACU structural axioms, and core cast equalities (`main.tex`, Definition
`def:translation`(ii), (iv) and proof of Theorem `theo:correquality`). -/
@[expose]
public def trEqs {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSEquation (trSig T hSS hTop) (AthenaVar V)) :=
  coreEquations T hSS hTop ∪ structAttrEquations T hSS hTop ∪ trFuncEquations T hSS hTop

/-- Translate an atomic membership condition (`u = v` or `u : s'`) into an Athena formula. -/
public noncomputable def trMemCond {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : V → S} (sDefault : S) :
    OSMemCond T.sig varSort →
      MSBoundedFormula (trSig T hSS hTop) (liftVarSort varSort sDefault) []
  | .eq _ _ _ _ hu hv hk =>
    let lhs := (liftAthenaTerm (sDefault := sDefault) (trTermKind T hSS hTop hu)).toNilCtx
    let rhs := (liftAthenaTerm (sDefault := sDefault)
      (trTermAt T hSS hTop (hv.mono (le_kindTop_of_sameKind hTop hk)))).toNilCtx
    .equal lhs rhs
  | .mem _ _ s' hu hk =>
    let arg := (liftAthenaTerm (sDefault := sDefault)
      (trTermAt T hSS hTop (hu.mono (le_kindTop_of_sameKind hTop (sameKind_symm hk))))).toNilCtx
    .pred (.isSort s') fun i ↦ match i with | ⟨0, _⟩ => arg

/-- Realization of a membership condition `trMemCond ... (.mem u su s' hu hk)` in a model `M`. -/
public theorem trMemCond_mem_realize {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : V → S} (sDefault : S) (u : RawTerm Op V) (su s' : S)
    (hu : u.HasSort T.sig varSort su) (hk : SameKind su s')
    (M : MSAlgebra (trSig T hSS hTop))
    (ρ : ∀ x : AthenaVar V, M.carrier (liftVarSort varSort sDefault x)) :
    (trMemCond T hSS hTop sDefault (.mem u su s' hu hk)).Realize M ρ envNil ↔
      M.evalPred (.isSort s') (fun i ↦ match i with
        | ⟨0, _⟩ =>
          (trTermAt T hSS hTop (hu.mono (le_kindTop_of_sameKind hTop (sameKind_symm hk)))).eval M
            (fun v ↦ ρ (.inl v))) := by
  simp only [trMemCond, MSBoundedFormula.realize_pred]
  apply Eq.to_iff; congr 1; funext ⟨i, hi⟩
  cases i with
  | zero => rw [MSTerm.eval_liftToCtx, liftAthenaTerm_eval]
  | succ j => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero j)

/-- Translated membership axioms `tr_M` (`main.tex`, Definition `def:translation`(v)):
`is_s(tr_T(t))` for unconditional memberships and `tr_T(P) ⇒ is_s(tr_T(t))` for conditional
memberships. -/
@[expose]
public def trMemAxioms {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSOpenAxiom (trSig T hSS hTop) (AthenaVar V)) :=
  { ax | ∃ m ∈ T.memberships,
      let subj := (liftAthenaTerm (sDefault := m.targetSort)
        (trTermAt T hSS hTop
          (m.term_hasSort.mono
            (le_kindTop_of_sameKind hTop (sameKind_symm m.sameKind))))).toNilCtx
      let concl : MSBoundedFormula (trSig T hSS hTop) (liftVarSort m.varSort m.targetSort) [] :=
        .pred (.isSort m.targetSort) fun i ↦ match i with | ⟨0, _⟩ => subj
      ax = ⟨liftVarSort m.varSort m.targetSort,
        match m.conds with
        | [] => concl
        | c :: cs =>
          .imp (MSBoundedFormula.andList ((c :: cs).map (trMemCond T hSS hTop m.targetSort)))
            concl⟩ }

/-- Full translated Athena assumption base `β = β_eq ∪ β_M` (`main.tex`, Definition
`def:translation`). -/
@[expose]
public noncomputable def trAxioms {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSOpenAxiom (trSig T hSS hTop) (AthenaVar V)) :=
  (MSEquation.toOpenAxiom '' trEqs T hSS hTop) ∪ trMemAxioms T hSS hTop

/-! ### Conservativity of membership predicates `tr_M` (`main.tex:1138-1148, 1220-1222`) -/

/-- Any many-sorted algebra with trivially true membership predicates satisfies every translated
membership axiom in `trMemAxioms`. -/
public theorem satisfies_trMemAxioms_of_truePreds {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (M : MSAlgebra (trSig T hSS hTop))
    (hPred : ∀ r args, M.evalPred r args) :
    M.SatisfiesTheory (trMemAxioms T hSS hTop) := by
  rintro ax ⟨m, _, rfl⟩ ρ
  cases m.conds with
  | nil =>
    simp only [MSBoundedFormula.realize_pred]
    exact hPred _ _
  | cons _ _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_pred]
    intro _
    exact hPred _ _

/-- Conservativity of `tr_M` (`main.tex`, proof of Theorem `theo:correquality`): membership
predicates introduce no new equalities between translated terms; equational provability under
`β_eq`, first-order provability under `β`, and first-order semantic consequence under `β` all
coincide on equalities. -/
public theorem trMemberships_conservative {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {s : S} (t u : MSTerm (trSig T hSS hTop) varSort s) :
    (MSEqProvable (trEqs T hSS hTop) varSort t u ↔
      MSFOLProvable (trAxioms T hSS hTop) varSort (.equal t.toNilCtx u.toNilCtx)) ∧
    (MSEqProvable (trEqs T hSS hTop) varSort t u ↔
      ∀ (M : MSAlgebra.{u, max u v, u, max u v w'} (trSig T hSS hTop)),
        M.SatisfiesTheory (trAxioms T hSS hTop) →
        ∀ ρ : ∀ y : W, M.carrier (varSort y), t.eval M ρ = u.eval M ρ) := by
  have h1 : MSEqProvable (trEqs T hSS hTop) varSort t u →
      MSFOLProvable (trAxioms T hSS hTop) varSort (.equal t.toNilCtx u.toNilCtx) :=
    MSFOLProvable.ofMSEqProvable fun eq heq ↦ Or.inl ⟨eq, heq, rfl⟩
  have h2 : MSFOLProvable (trAxioms T hSS hTop) varSort (.equal t.toNilCtx u.toNilCtx) →
      ∀ (M : MSAlgebra.{u, max u v, u, max u v w'} (trSig T hSS hTop)),
        M.SatisfiesTheory (trAxioms T hSS hTop) →
        ∀ ρ : ∀ y : W, M.carrier (varSort y), t.eval M ρ = u.eval M ρ := by
    intro hfol M hM ρ
    have hsat := MSFOLProvable.sound hfol M hM ρ
    simp only [MSBoundedFormula.realize_equal] at hsat
    rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx] at hsat
    exact hsat
  have h3 : (∀ (M : MSAlgebra.{u, max u v, u, max u v w'} (trSig T hSS hTop)),
        M.SatisfiesTheory (trAxioms T hSS hTop) →
        ∀ ρ : ∀ y : W, M.carrier (varSort y), t.eval M ρ = u.eval M ρ) →
      MSEqProvable (trEqs T hSS hTop) varSort t u := by
    intro hsem
    let M := quotientAlgebra (trEqs T hSS hTop) varSort (fun _ _ ↦ True)
    have hM : M.SatisfiesTheory (trAxioms T hSS hTop) := by
      intro ax hax
      rcases hax with ⟨eq, heq, rfl⟩ | hmem
      · exact MSEquation.realize_toOpenAxiom_of_eq M eq
          (quotientAlgebra_satisfiesEqs (trEqs T hSS hTop) varSort _ eq heq)
      · exact fun ρ ↦ satisfies_trMemAxioms_of_truePreds T hSS hTop M (fun _ _ ↦ trivial) ax hmem ρ
    have heq := hsem M hM (fun x ↦ Quotient.mk (termSetoid (trEqs T hSS hTop) varSort _) (.var x))
    rw [eval_quotientAlgebra, eval_quotientAlgebra] at heq
    exact Quotient.exact heq
  exact ⟨⟨h1, fun h ↦ h3 (h2 h)⟩, ⟨fun h ↦ h2 (h1 h), h3⟩⟩

/-! ### Substitution commutation up to core equalities (`main.tex:1163-1174`) -/

/-- `tr_T` commutes with substitution up to core cast equalities (`main.tex`, proof of Theorem
`theo:correquality`, axiom instantiation case). -/
public theorem trTermAt_subst_provable {S : Type u} {Op : Type v} {V : Type w}
    {W₁ W₂ : Type*} [PartialOrder S]
    {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {eqs : Set (MSEquation (trSig T hSS hTop) (AthenaVar V))}
    (hCore : coreEquations T hSS hTop ⊆ eqs)
    {varSort₁ : W₁ → S} {varSort₂ : W₂ → S}
    {θ : W₁ → RawTerm Op W₂} (hθ : ∀ x, (θ x).HasSort T.sig varSort₂ (varSort₁ x))
    {t : RawTerm Op W₁} {s : S} (ht : t.HasSort T.sig varSort₁ s) :
    MSEqProvable eqs varSort₂
      ((trTermAt T hSS hTop ht).subst fun x ↦ trTermAt T hSS hTop (hθ x))
      (trTermAt T hSS hTop (ht.subst hθ)) := by
  revert s ht
  refine RawTerm.ind
    (P := fun t ↦ ∀ {s} (ht : t.HasSort T.sig varSort₁ s),
      MSEqProvable eqs varSort₂
        ((trTermAt T hSS hTop ht).subst fun x ↦ trTermAt T hSS hTop (hθ x))
        (trTermAt T hSS hTop (ht.subst hθ)))
    (fun x s ht ↦ ?_) (fun op args ih s ht ↦ ?_) t
  · cases ht with
    | var h =>
      have hsub : (RawTerm.var x).subst θ = θ x := RawTerm.subst_var_apply θ x
      rw [trTermAt_var T hSS hTop h, castChain_subst, MSTerm.subst_var_apply]
      have haux : ∀ {u : RawTerm Op W₂} (huEq : u = θ x)
          (hu : u.HasSort T.sig varSort₂ s),
          MSEqProvable eqs varSort₂
            (castChain h (trTermAt T hSS hTop (hθ x))) (trTermAt T hSS hTop hu) := by
        intro u huEq hu; subst huEq
        exact trTermAt_mono_provable hCore (hθ x) h
      exact haux hsub _
  · have hex : ∃ d ∈ T.sig.ops, d.name = op ∧
        List.Forall₂ (RawTerm.HasSort T.sig varSort₁) args d.dom ∧ d.cod ≤ s := by
      generalize hEq : RawTerm.app op args = u at ht
      cases ht with
      | var => cases hEq
      | @app d hd _ hargs _ hcod =>
        injection hEq with hname hargsEq
        subst hargsEq
        exact ⟨d, hd, hname.symm, hargs, hcod⟩
    obtain ⟨d, hd, hname, hargs, hcod⟩ := hex
    subst hname
    have ht' : (RawTerm.app d.name args).HasSort T.sig varSort₁ s := .app hd hargs hcod
    have hargsS :
        List.Forall₂ (RawTerm.HasSort T.sig varSort₂) (args.map (RawTerm.subst θ)) d.dom :=
      List.forall₂_map_left_iff.mpr (hargs.imp fun _ _ h ↦ h.subst hθ)
    rw [trTermAt_proof_irrel T hSS hTop ht ht', trTermAt_app T hSS hTop hd hargs hcod,
      castChain_subst]
    have hEqR : trTermAt T hSS hTop (ht.subst hθ) =
        trTermAt T hSS hTop (RawTerm.HasSort.app hd hargsS hcod) := by
      have haux : ∀ {u v : RawTerm Op W₂} (huv : u = v)
          (hu : u.HasSort T.sig varSort₂ s) (hv : v.HasSort T.sig varSort₂ s),
          trTermAt T hSS hTop hu = trTermAt T hSS hTop hv := by
        intro _ _ huv _ _; subst huv; rfl
      exact haux (RawTerm.subst_app_apply θ d.name args) _ _
    rw [hEqR, trTermAt_app T hSS hTop hd hargsS hcod]
    apply MSEqProvable.castChain_cong
    simp only [MSTerm.subst_app_apply]
    apply MSEqProvable.cong
    intro i
    have hiD : i.val < d.dom.length := (T.sig.dom_le_maxRep hSS hd).length_eq.symm ▸ i.isLt
    have hiA : i.val < args.length := hargs.length_eq.symm ▸ hiD
    have hmem : args[i.val]'hiA ∈ args := List.getElem_mem hiA
    have hih := ih _ hmem
      ((forall₂_getElem hargs i.val hiA hiD).mono
        (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt))
    have hget : (args.map (RawTerm.subst θ))[i.val]'(by simpa using hiA) =
        (args[i.val]'hiA).subst θ := by
      simp only [List.getElem_map]
    have haux : ∀ {u v : RawTerm Op W₂} (huv : u = v) {s' : S}
        (hu : u.HasSort T.sig varSort₂ s') (hv : v.HasSort T.sig varSort₂ s'),
        trTermAt T hSS hTop hu = trTermAt T hSS hTop hv := by
      intro _ _ huv _ _ _; subst huv; rfl
    rwa [haux hget _ _]

/-! ### Backward direction (Cast erasure & unconditional soundness, `main.tex:1205-1263`) -/

/-- Erase all explicit casts from a translated Athena term, recovering an order-sorted term. -/
public noncomputable def eraseTerm {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} :
    {s : S} → MSTerm (trSig T hSS hTop) varSort s → RawTerm Op W
  | _, .var x => .var x
  | _, .app (.op d _) args =>
    .app d.name (List.ofFn fun i : Fin d.dom.length ↦ eraseTerm (args i))
  | _, .app (.cast _ _ _) args => eraseTerm (args ⟨0, Nat.zero_lt_succ 0⟩)

/-- `eraseTerm` on a variable. -/
@[simp]
public theorem eraseTerm_var {S : Type u} {Op : Type v} {V : Type w} {W : Type w'} [PartialOrder S]
    {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} (x : W) :
    eraseTerm (MSTerm.var (sig := trSig T hSS hTop) (varSort := varSort) x) = .var x := by rfl

/-- `eraseTerm` on an operator application. -/
@[simp]
public theorem eraseTerm_op {S : Type u} {Op : Type v} {V : Type w} {W : Type w'} [PartialOrder S]
    {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {d : OpDecl S Op} (hMax : T.sig.IsMaxRep d)
    (args : ∀ i : Fin d.dom.length, MSTerm (trSig T hSS hTop) varSort (d.dom[i])) :
    eraseTerm (MSTerm.app (AthenaSym.op d hMax) args) =
      .app d.name (List.ofFn fun i : Fin d.dom.length ↦ eraseTerm (args i)) := by rfl

/-- `eraseTerm` always produces a well-sorted order-sorted term of the matching sort. -/
public theorem eraseTerm_hasSort {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {s : S} (m : MSTerm (trSig T hSS hTop) varSort s) :
    (eraseTerm m).HasSort T.sig varSort s := by
  induction m with
  | var x => exact .var (le_refl _)
  | app sym args ih =>
    cases sym with
    | op d hMax =>
      simp only [eraseTerm_op]
      refine .app hMax.mem ?_ (le_refl _)
      exact forall₂_of_getElem (by simp) fun i _ hi₂ ↦ by simpa using ih ⟨i, hi₂⟩
    | cast src dst hlt =>
      exact (ih ⟨0, Nat.zero_lt_succ 0⟩).mono (le_of_lt hlt)

/-- `eraseTerm` commutes with substitution. -/
public theorem eraseTerm_subst {S : Type u} {Op : Type v} {V : Type w} {W₁ W₂ : Type*}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort₁ : W₁ → S} {varSort₂ : W₂ → S}
    (θ : ∀ x : W₁, MSTerm (trSig T hSS hTop) varSort₂ (varSort₁ x))
    {s : S} (m : MSTerm (trSig T hSS hTop) varSort₁ s) :
    eraseTerm (m.subst θ) = (eraseTerm m).subst (fun x ↦ eraseTerm (θ x)) := by
  induction m with
  | var x => simp only [MSTerm.subst_var_apply, eraseTerm_var, RawTerm.subst_var_apply]
  | app sym args ih =>
    cases sym with
    | op d hMax =>
      simp only [MSTerm.subst_app_apply, eraseTerm_op, RawTerm.subst_app_apply, List.map_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi₁ _
        simpa using ih ⟨i, by simpa using hi₁⟩
    | cast src dst hlt =>
      simp only [MSTerm.subst_app_apply]
      exact ih ⟨0, Nat.zero_lt_succ 0⟩

/-- `eraseTerm` on an explicit cast application. -/
@[simp]
public theorem eraseTerm_cast {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hlt : src < dst)
    (args : ∀ i : Fin ([src] : List S).length, MSTerm (trSig T hSS hTop) varSort ([src][i])) :
    eraseTerm (MSTerm.app (AthenaSym.cast src dst hlt) args) =
      eraseTerm (args ⟨0, Nat.zero_lt_succ 0⟩) := by rfl

/-- `eraseTerm` cancels `castApp`. -/
@[simp]
public theorem eraseTerm_castApp {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hlt : src < dst)
    (m : MSTerm (trSig T hSS hTop) varSort src) :
    eraseTerm (castApp hlt m) = eraseTerm m := by rfl

/-- `eraseTerm` cancels `castChain`. -/
@[simp]
public theorem eraseTerm_castChain {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {src dst : S} (hle : src ≤ dst)
    (m : MSTerm (trSig T hSS hTop) varSort src) :
    eraseTerm (castChain hle m) = eraseTerm m := by
  classical
  by_cases h : src = dst
  · subst h; simp only [castChain_refl]
  · simp only [castChain, h, ↓reduceDIte, eraseTerm_castApp]

/-- `eraseTerm` is a left inverse to `trTermAt`. -/
public theorem eraseTerm_trTermAt {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {t : RawTerm Op W} {s : S} (ht : t.HasSort T.sig varSort s) :
    eraseTerm (trTermAt T hSS hTop ht) = t := by
  revert s ht
  refine RawTerm.ind
    (P := fun t ↦ ∀ {s} (ht : t.HasSort T.sig varSort s),
      eraseTerm (trTermAt T hSS hTop ht) = t)
    (fun x s ht ↦ ?_) (fun op args ih s ht ↦ ?_) t
  · cases ht with
    | var h =>
      rw [trTermAt_var T hSS hTop h, eraseTerm_castChain, eraseTerm_var]
  · have hex : ∃ d ∈ T.sig.ops, d.name = op ∧
        List.Forall₂ (RawTerm.HasSort T.sig varSort) args d.dom ∧ d.cod ≤ s := by
      generalize hEq : RawTerm.app op args = u at ht
      cases ht with
      | var => cases hEq
      | @app d hd _ hargs _ hcod =>
        injection hEq with hname hargsEq
        subst hargsEq
        exact ⟨d, hd, hname.symm, hargs, hcod⟩
    obtain ⟨d, hd, hname, hargs, hcod⟩ := hex
    subst hname
    have ht' : (RawTerm.app d.name args).HasSort T.sig varSort s := .app hd hargs hcod
    rw [trTermAt_proof_irrel T hSS hTop ht ht', trTermAt_app T hSS hTop hd hargs hcod,
      eraseTerm_castChain, eraseTerm_op, T.sig.maxRep_name hSS hd]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, hargs.length_eq, (T.sig.dom_le_maxRep hSS hd).length_eq]
    · intro i _ hi₂
      simp only [List.getElem_ofFn]
      exact ih _ (List.getElem_mem hi₂) _

/-- `eraseTerm` on `binApp` gives the binary `RawTerm.app`. -/
public theorem eraseTerm_binApp {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {d : OpDecl S Op} (hd : T.sig.IsMaxRep d) {s : S}
    (hdom : d.dom = [s, s]) (hcod : d.cod = s)
    (a b : MSTerm (trSig T hSS hTop) varSort s) :
    eraseTerm (binApp hd hdom hcod a b) = .app d.name [eraseTerm a, eraseTerm b] := by
  rcases d with ⟨name, dom, cod⟩
  dsimp only at hdom hcod
  subst hdom; subst hcod
  simp only [binApp, eraseTerm_op, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- `eraseTerm` on a lifted empty term equals `RawTerm.liftGround` of its erasure. -/
public theorem eraseTerm_liftEmpty {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {s : S} (m : MSTerm (trSig T hSS hTop) Empty.elim s) :
    eraseTerm (m.liftEmpty (varSortW := varSort)) = (eraseTerm m).liftGround := by
  rw [MSTerm.liftEmpty_eq_subst, eraseTerm_subst, RawTerm.liftGround_eq_subst]
  congr 1
  funext x
  exact x.elim

/-- `eraseTerm` maps `MSEqProvable (trEqs T hSS hTop)` derivations to `OSEqProvable T`
derivations. -/
public theorem eraseTerm_of_msEqProvable {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {varSort : W → S} {s : S} {m₁ m₂ : MSTerm (trSig T hSS hTop) varSort s}
    (h : MSEqProvable (trEqs T hSS hTop) varSort m₁ m₂) :
    OSEqProvable T varSort (eraseTerm m₁) (eraseTerm m₂) := by
  induction h with
  | refl m => exact .refl (eraseTerm_hasSort m)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cong sym _ ih =>
    cases sym with
    | op d hMax =>
      simp only [eraseTerm_op]
      refine OSEqProvable.congList hMax.mem
        (forall₂_of_getElem (by simp) fun i _ hi₂ ↦ by simpa using eraseTerm_hasSort _)
        (forall₂_of_getElem (by simp) fun i _ hi₂ ↦ by simpa using eraseTerm_hasSort _)
        (forall₂_of_getElem (by simp) fun i hi₁ _ ↦ by simpa using ih ⟨i, by simpa using hi₁⟩)
    | cast src dst hlt =>
      exact ih ⟨0, Nat.zero_lt_succ 0⟩
  | @inst eq heq θ =>
    rw [eraseTerm_subst, eraseTerm_subst]
    rcases heq with (hCore | hAttr) | hFunc
    · rcases hCore with ⟨s₁, s₂, s₃, h₁₂, h₂₃, rfl⟩
      simp only [eraseTerm_castApp, eraseTerm_var, RawTerm.subst_var_apply]
      exact .refl (eraseTerm_hasSort (θ (.inr 0)))
    · rcases hAttr with ⟨d, hd, s, hdom, hcod, ha, rfl⟩ |
        ⟨d, hd, s, hdom, hcod, ha, rfl⟩ | ⟨d, hd, s, hdom, hcod, e, he, ha, hcases⟩
      · simp only [eraseTerm_binApp, eraseTerm_var, RawTerm.subst_app_apply, List.map_cons,
          List.map_nil, RawTerm.subst_var_apply]
        exact .assoc ha (eraseTerm_hasSort _) (eraseTerm_hasSort _) (eraseTerm_hasSort _)
      · simp only [eraseTerm_binApp, eraseTerm_var, RawTerm.subst_app_apply, List.map_cons,
          List.map_nil, RawTerm.subst_var_apply]
        exact .comm ha (eraseTerm_hasSort _) (eraseTerm_hasSort _)
      · rcases hcases with rfl | rfl
        · simp only [eraseTerm_binApp, eraseTerm_var, eraseTerm_liftEmpty,
            eraseTerm_trTermAt T hSS hTop he, RawTerm.subst_app_apply, List.map_cons,
            List.map_nil, RawTerm.subst_liftGround, RawTerm.subst_var_apply]
          exact .idLeft ha (eraseTerm_hasSort _)
        · simp only [eraseTerm_binApp, eraseTerm_var, eraseTerm_liftEmpty,
            eraseTerm_trTermAt T hSS hTop he, RawTerm.subst_app_apply, List.map_cons,
            List.map_nil, RawTerm.subst_liftGround, RawTerm.subst_var_apply]
          exact .idRight ha (eraseTerm_hasSort _)
    · rcases hFunc with ⟨oseq, hoseq, rfl⟩
      have hl : eraseTerm (liftAthenaTerm (sDefault := oseq.lhsSort)
          (trTermAt T hSS hTop (eqTargetSort_lhs_hasSort hSS.stronglySensible hTop oseq))) =
          oseq.lhs.subst (fun v ↦ .var (.inl v)) := by
        rw [liftAthenaTerm, eraseTerm_subst, eraseTerm_trTermAt]
        rfl
      have hr : eraseTerm (liftAthenaTerm (sDefault := oseq.lhsSort)
          (trTermAt T hSS hTop (eqTargetSort_rhs_hasSort hSS.stronglySensible hTop oseq))) =
          oseq.rhs.subst (fun v ↦ .var (.inl v)) := by
        rw [liftAthenaTerm, eraseTerm_subst, eraseTerm_trTermAt]
        rfl
      rw [hl, hr, RawTerm.subst_comp, RawTerm.subst_comp]
      simpa only [RawTerm.subst_var_apply] using
        OSEqProvable.instEq hoseq (fun x ↦ eraseTerm (θ (.inl x)))
          (fun x ↦ eraseTerm_hasSort (θ (.inl x)))

/-- **Backward direction of Theorem `theo:correquality` (`main.tex:1205-1263`)**: unconditionally
under strict sensibility, if `tr_T^k(t) =_β tr_T^k(u)` (equational or FOL provability), then
`t =_ℰ u` for all open terms `t, u` of the same kind. -/
public theorem equationalProvability_backward {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {t u : RawTerm Op W} {s₁ s₂ : S}
    (ht : t.HasSort T.sig varSort s₁) (hu : u.HasSort T.sig varSort s₂)
    (hkind : SameKind s₁ s₂)
    (hβ : MSEqProvable (trEqs T hSS hTop) varSort
      (trTermKind T hSS hTop ht)
      ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu)) :
    OSEqProvable T varSort t u := by
  have h := eraseTerm_of_msEqProvable hβ
  rw [trTermKind, eraseTerm_trTermAt T hSS hTop] at h
  have hr : eraseTerm ((kindTop_eq_of_sameKind hTop hkind).symm ▸
      trTermKind T hSS hTop hu) = u := by
    have haux : ∀ {k₁ k₂ : S} (hk : k₂ = k₁) (m : MSTerm (trSig T hSS hTop) varSort k₂),
        eraseTerm (hk ▸ m) = eraseTerm m := by
      intro _ _ hk _; subst hk; rfl
    rw [haux, trTermKind, eraseTerm_trTermAt T hSS hTop]
  rwa [hr] at h

/-- Every Athena term `m` of sort `s` is provably equal under core equalities to
`trTermAt (eraseTerm_hasSort m)`. -/
public theorem trTermAt_eraseTerm_provable {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {eqs : Set (MSEquation (trSig T hSS hTop) (AthenaVar V))}
    (hCore : coreEquations T hSS hTop ⊆ eqs)
    {varSort : W → S} {s : S} (m : MSTerm (trSig T hSS hTop) varSort s) :
    MSEqProvable eqs varSort m (trTermAt T hSS hTop (eraseTerm_hasSort m)) := by
  induction m with
  | var x =>
    have h := trTermAt_var T hSS hTop (varSort := varSort) (x := x) (le_refl (varSort x))
    rw [castChain_refl] at h
    change MSEqProvable eqs varSort (.var x)
      (trTermAt T hSS hTop (RawTerm.HasSort.var (sig := T.sig) (varSort := varSort) (le_refl _)))
    rw [h]
    exact .refl (.var x)
  | app sym args ih =>
    cases sym with
    | op d hMax =>
      have hargs : List.Forall₂ (RawTerm.HasSort T.sig varSort)
          (List.ofFn fun i : Fin d.dom.length ↦ eraseTerm (args i)) d.dom :=
        forall₂_of_getElem (by simp) fun i _ hi₂ ↦ by simpa using eraseTerm_hasSort (args ⟨i, hi₂⟩)
      have hmax : T.sig.maxRep hSS hMax.mem = d := T.sig.maxRep_of_isMaxRep hSS hMax
      have htr := trTermAt_app T hSS hTop hMax.mem hargs (le_refl d.cod)
      have hRHS : trTermAt T hSS hTop (eraseTerm_hasSort (.app (.op d hMax) args)) =
          MSTerm.app (.op d hMax) fun i ↦ trTermAt T hSS hTop (eraseTerm_hasSort (args i)) := by
        change trTermAt T hSS hTop (.app hMax.mem hargs (le_refl d.cod)) = _
        rw [htr]
        have haux : ∀ (f : OpDecl S Op) (hf : T.sig.IsMaxRep f) (hfeq : f = d)
            (hle : f.cod ≤ d.cod)
            (a₁ : ∀ i : Fin f.dom.length, MSTerm (trSig T hSS hTop) varSort (f.dom[i])),
            (∀ (i : ℕ) (h₁ : i < f.dom.length) (h₂ : i < d.dom.length),
              HEq (a₁ ⟨i, h₁⟩) (trTermAt T hSS hTop (eraseTerm_hasSort (args ⟨i, h₂⟩)))) →
            castChain hle (MSTerm.app (AthenaSym.op f hf) a₁) =
              MSTerm.app (AthenaSym.op d hMax)
                fun i ↦ trTermAt T hSS hTop (eraseTerm_hasSort (args i)) := by
          intro f hf hfeq hle a₁ ha₁
          subst hfeq
          simp only [castChain_refl]
          congr 1
          funext i
          exact eq_of_heq (ha₁ i.val i.isLt i.isLt)
        apply haux _ _ hmax
        intro i h₁ h₂
        have hsortEq : (T.sig.maxRep hSS hMax.mem).dom[i]'h₁ = d.dom[i]'h₂ := by simp [hmax]
        have htermEq :
            (List.ofFn fun j : Fin d.dom.length ↦ eraseTerm (args j))[i]'(by simpa using h₂) =
            eraseTerm (args ⟨i, h₂⟩) := by simp
        have htr' : ∀ {s₁ s₂ : S} (hs : s₁ = s₂) {u v : RawTerm Op W} (huv : u = v)
            (hu : u.HasSort T.sig varSort s₁) (hv : v.HasSort T.sig varSort s₂),
            HEq (trTermAt T hSS hTop hu) (trTermAt T hSS hTop hv) := by
          intro _ _ hs _ _ huv _ _; subst hs; subst huv; exact HEq.rfl
        exact htr' hsortEq htermEq _ _
      rw [hRHS]
      exact .cong (AthenaSym.op d hMax) ih
    | cast src dst hlt =>
      have harg := ih ⟨0, Nat.zero_lt_succ 0⟩
      have hstep₁ : MSEqProvable eqs varSort
          (MSTerm.app (AthenaSym.cast src dst hlt) args)
          (castChain (le_of_lt hlt)
            (trTermAt T hSS hTop (eraseTerm_hasSort (args ⟨0, Nat.zero_lt_succ 0⟩)))) := by
        rw [castChain_of_lt hlt, castApp]
        apply MSEqProvable.cong
        intro i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => exact harg
        | succ i => simp at hi
      exact .trans hstep₁ (trTermAt_mono_provable hCore _ (le_of_lt hlt))

end

end Papers.arxiv_2604_19475
