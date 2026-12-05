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

public import Papers.arxiv_2606_25448.Confluence

/-! # η-Long Normal Forms and Restricted η-Expansion

This module formalizes $\eta$-long normal forms $\mathrm{NF}(\eta^{-1})$ (`IsEtaLong`),
restricted $\eta$-expansion (`RestrictedEtaExpStep`, Akama 1993), and closure of
$\mathrm{NF}(\eta^{-1})$ under substitution and $\beta$-reduction (van Raamsdonk 1996,
Prop. 4.2.9) for Niederhauser and Middeldorp, *Towards an HRS Category in TermCOMP*
(`arXiv:2606.25448`).

## Main definitions

* `IsEtaLong`: inductive characterization of $\mathrm{NF}(\eta^{-1})$.
* `RestrictedEtaExpStep`: restricted $\eta$-expansion step (Akama 1993).

## Main results

* `isEtaLong_iff_normal_restrictedEtaExp`: equivalence between `IsEtaLong` and normal forms of
  restricted $\eta$-expansion on well-typed terms.
* `IsEtaLong.subst`, `IsEtaLong.fullBeta_steps`: closure of $\mathrm{NF}(\eta^{-1})$ under
  substitution and $\beta$-reduction.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless.Stlc

universe u v w

/-! ### η-Long Normal Forms `IsEtaLong` -/

section EtaLongPred

variable {S : Type u} {F : Type v} {V : Type w}

/-- Inductive characterization of $\eta$-long normal forms $\mathrm{NF}(\eta^{-1})$ for
well-typed Church-style $\lambda$-terms (Section 2, `main.tex:412-425`). -/
inductive IsEtaLong (sig : Signature S F V) : TTerm S F V → Prop
  /-- An abstraction $\lambda (x : \sigma). M$ whose opened body is $\eta$-long. -/
  | abs (σ τ : Ty S) (M : TTerm S F V) (L : Finset V) :
      HasType sig (.abs σ M) (σ ⤳ τ) →
      (∀ x : V, sig.tyV x = σ → x ∉ L → IsEtaLong sig (M.open' (.fvar (.inr x)))) →
      IsEtaLong sig (.abs σ M)
  /-- A head application $h\,t_1 \cdots t_n$ ($h \in \mathcal{F} \cup \mathcal{V}$) of sort type
  whose arguments are $\eta$-long. -/
  | headApp (h : F ⊕ V) (args : List (TTerm S F V)) (ι : S) :
      HasType sig ((TTerm.fvar h).multiApp args) (.base ι) →
      (∀ a ∈ args, IsEtaLong sig a) →
      IsEtaLong sig ((TTerm.fvar h).multiApp args)
  /-- A $\beta$-reducible spine $(\lambda (x : \sigma). M)\,t_1 \cdots t_n$ ($n \ge 1$) of sort
  type whose head body and arguments are $\eta$-long. -/
  | betaApp (σ τ : Ty S) (M : TTerm S F V) (args : List (TTerm S F V)) (ι : S) (L : Finset V) :
      args ≠ [] →
      HasType sig ((TTerm.abs σ M).multiApp args) (.base ι) →
      HasType sig (.abs σ M) (σ ⤳ τ) →
      (∀ x : V, sig.tyV x = σ → x ∉ L → IsEtaLong sig (M.open' (.fvar (.inr x)))) →
      (∀ a ∈ args, IsEtaLong sig a) →
      IsEtaLong sig ((TTerm.abs σ M).multiApp args)

theorem IsEtaLong.hasType {sig : Signature S F V} {t : TTerm S F V} (h : IsEtaLong sig t) :
    ∃ τ, HasType sig t τ := by
  cases h with
  | abs σ τ _ _ ht _ => exact ⟨σ ⤳ τ, ht⟩
  | headApp _ _ ι ht _ => exact ⟨.base ι, ht⟩
  | betaApp _ _ _ _ ι _ _ ht _ _ _ => exact ⟨.base ι, ht⟩

theorem IsEtaLong.lc {sig : Signature S F V} {t : TTerm S F V} (h : IsEtaLong sig t) : t.LC :=
  let ⟨_, ht⟩ := h.hasType; ht.lc

/-- An $\eta$-long term of arrow type must be a lambda abstraction. -/
theorem IsEtaLong.arrow_isAbs {sig : Signature S F V} {t : TTerm S F V} {σ τ : Ty S}
    (hel : IsEtaLong sig t) (ht : HasType sig t (σ ⤳ τ)) :
    ∃ M, t = .abs σ M := by
  cases hel with
  | abs σ' _ M _ ht' _ =>
    have heq := ht.unique ht'
    cases (Ty.arrow.inj heq).1
    exact ⟨M, rfl⟩
  | headApp _ _ _ ht' _ => cases ht.unique ht'
  | betaApp _ _ _ _ _ _ _ ht' _ _ _ => cases ht.unique ht'

/-- Generalized substitution preservation for `IsEtaLong`: every variable may be mapped to either
an $\eta$-long term or a head application $h\,t_1 \cdots t_m$ with $\eta$-long arguments. -/
theorem IsEtaLong.psubst_gen {sig : Signature S F V} {σ : V → TTerm S F V}
    (hσty : ∀ x, HasType sig (σ x) (sig.tyV x))
    (hσel : ∀ x, IsEtaLong sig (σ x) ∨
      ∃ h ts, σ x = (TTerm.fvar h).multiApp ts ∧ ∀ t ∈ ts, IsEtaLong sig t)
    {s : TTerm S F V} (hs : IsEtaLong sig s) :
    IsEtaLong sig (s.psubst σ) := by
  classical
  have hσlc : ∀ x, (σ x).LC := fun x ↦ (hσty x).lc
  induction hs generalizing σ with
  | abs α β M L ht _ ih =>
    refine IsEtaLong.abs α β (M.psubst σ) (L ∪ M.fvVars) (ht.psubst hσty) fun x hxτ hxnot ↦ ?_
    have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
    have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (Finset.mem_union_right _ hm)
    let σ' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ y
    have hσ'ty : ∀ y, HasType sig (σ' y) (sig.tyV y) := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; simpa [σ'] using HasType.fvar (sig := sig) (.inr y)
      · simpa [σ', hyx] using hσty y
    have hσ'el : ∀ y, IsEtaLong sig (σ' y) ∨
        ∃ h ts, σ' y = (TTerm.fvar h).multiApp ts ∧ ∀ t ∈ ts, IsEtaLong sig t := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; right; exact ⟨.inr y, [], by simp [σ'], by simp⟩
      · simpa [σ', hyx] using hσel y
    have hstep := ih x hxτ hxL hσ'ty hσ'el (fun y ↦ (hσ'ty y).lc)
    rw [TTerm.psubst_open_var σ' (fun y ↦ (hσ'ty y).lc) x (by simp [σ']) M] at hstep
    have hcongr : M.psubst σ' = M.psubst σ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
    rwa [hcongr] at hstep
  | headApp h args ι ht _ ih =>
    rw [TTerm.psubst_multiApp]
    have ht' : HasType sig (((TTerm.fvar h).psubst σ).multiApp (args.map (·.psubst σ)))
        (.base ι) := by
      rw [← TTerm.psubst_multiApp]
      exact ht.psubst hσty
    have hargs_el : ∀ b ∈ args.map (·.psubst σ), IsEtaLong sig b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact ih a ha hσty hσel hσlc
    cases h with
    | inl f =>
      exact IsEtaLong.headApp (.inl f) (args.map (·.psubst σ)) ι ht' hargs_el
    | inr x =>
      rcases hσel x with hxel | ⟨h', ts, hxeq, htsel⟩
      · cases args with
        | nil => simpa using hxel
        | cons a as =>
          obtain ⟨σs, hxty', hfa'⟩ := HasType.multiApp_iff.mp ht'
          cases σs with
          | nil => cases hfa'
          | cons α σs' =>
            simp only [TTerm.psubst_var] at ht' hxty' ⊢
            obtain ⟨M₀, hMeq⟩ := hxel.arrow_isAbs hxty'
            rw [hMeq] at ht' hxel hxty' ⊢
            generalize heq0 : TTerm.abs α M₀ = t0 at hxel
            cases hxel with
            | abs _ τ₀ _ L₀ hMty hMel =>
              obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq0
              exact IsEtaLong.betaApp α τ₀ M₀ _ ι L₀ (by simp) ht' hMty hMel hargs_el
            | headApp _ _ _ hbad _ =>
              rw [← heq0] at hbad; cases hxty'.unique hbad
            | betaApp _ _ _ _ _ _ _ hbad _ _ _ =>
              rw [← heq0] at hbad; cases hxty'.unique hbad
      · simp only [TTerm.psubst_var, hxeq, ← TTerm.multiApp_append] at ht' ⊢
        refine IsEtaLong.headApp h' (ts ++ args.map (·.psubst σ)) ι ht' fun b hb ↦ ?_
        rcases List.mem_append.mp hb with hbt | hba
        · exact htsel b hbt
        · exact hargs_el b hba
  | betaApp α β M args ι L hne ht hMty _ _ ihM ihA =>
    rw [TTerm.psubst_multiApp]
    have ht' : HasType sig ((TTerm.abs α (M.psubst σ)).multiApp (args.map (·.psubst σ)))
        (.base ι) := by
      rw [← TTerm.psubst_abs, ← TTerm.psubst_multiApp]
      exact ht.psubst hσty
    have hMty' : HasType sig (.abs α (M.psubst σ)) (α ⤳ β) := hMty.psubst hσty
    have hargs_el : ∀ b ∈ args.map (·.psubst σ), IsEtaLong sig b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact ihA a ha hσty hσel hσlc
    refine IsEtaLong.betaApp α β (M.psubst σ) (args.map (·.psubst σ)) ι (L ∪ M.fvVars)
      (by simpa using hne) ht' hMty' (fun x hxτ hxnot ↦ ?_) hargs_el
    have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
    have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (Finset.mem_union_right _ hm)
    let σ' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ y
    have hσ'ty : ∀ y, HasType sig (σ' y) (sig.tyV y) := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; simpa [σ'] using HasType.fvar (sig := sig) (.inr y)
      · simpa [σ', hyx] using hσty y
    have hσ'el : ∀ y, IsEtaLong sig (σ' y) ∨
        ∃ h ts, σ' y = (TTerm.fvar h).multiApp ts ∧ ∀ t ∈ ts, IsEtaLong sig t := fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; right; exact ⟨.inr y, [], by simp [σ'], by simp⟩
      · simpa [σ', hyx] using hσel y
    have hstep := ihM x hxτ hxL hσ'ty hσ'el (fun y ↦ (hσ'ty y).lc)
    rw [TTerm.psubst_open_var σ' (fun y ↦ (hσ'ty y).lc) x (by simp [σ']) M] at hstep
    have hcongr : M.psubst σ' = M.psubst σ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
    rwa [hcongr] at hstep

/-- Closure of $\mathrm{NF}(\eta^{-1})$ under finite substitution `Subst`. -/
theorem IsEtaLong.subst {sig : Signature S F V} {γ : Subst sig}
    (hγ : ∀ t ∈ γ.im, IsEtaLong sig t) {s : TTerm S F V} (hs : IsEtaLong sig s) :
    IsEtaLong sig (γ.apply s) := by
  classical
  refine hs.psubst_gen γ.hasType fun x ↦ ?_
  by_cases hx : x ∈ γ.dom
  · exact Or.inl (hγ (γ.toFun x) ⟨x, hx, rfl⟩)
  · exact Or.inr ⟨.inr x, [], γ.map_notMem x hx, by simp⟩

/-- Inversion for `IsEtaLong` on abstractions: holds for every fresh variable of type `σ`. -/
theorem IsEtaLong.abs_inv [DecidableEq V] {sig : Signature S F V} {σ : Ty S} {M : TTerm S F V}
    (hel : IsEtaLong sig (.abs σ M)) :
    ∀ x : V, sig.tyV x = σ → x ∉ M.fvVars → IsEtaLong sig (M.open' (.fvar (.inr x))) := by
  generalize heq : TTerm.abs σ M = t at hel
  cases hel with
  | abs σ' τ M' L _ hbody =>
    obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq
    intro x hxτ _
    obtain ⟨y, hyτ, hyL⟩ := sig.exists_fresh_var σ (L ∪ M.fvVars)
    have hyL' : y ∉ L := fun hm ↦ hyL (Finset.mem_union_left _ hm)
    have hyM : y ∉ M.fvVars := fun hm ↦ hyL (Finset.mem_union_right _ hm)
    have hsub := (hbody y hyτ hyL').psubst_gen
      (σ := fun z ↦ if z = y then .fvar (.inr x) else .fvar (.inr z))
      (fun z ↦ by
        by_cases hzy : z = y
        · subst hzy; simp only [↓reduceIte]; rw [hyτ, ← hxτ]; exact HasType.fvar (.inr x)
        · simp only [hzy, ↓reduceIte]; exact HasType.fvar (.inr z))
      (fun z ↦ by
        by_cases hzy : z = y
        · right; exact ⟨.inr x, [], by simp [hzy], by simp⟩
        · right; exact ⟨.inr z, [], by simp [hzy], by simp⟩)
    change IsEtaLong sig ((M.open' (.fvar (.inr y))).substVar y (.fvar (.inr x))) at hsub
    rwa [← TTerm.open_eq_substVar_open y hyM] at hsub
  | headApp h args _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hhead; cases hhead
  | betaApp _ _ _ args _ _ hne _ _ _ _ =>
    have hargs := congrArg TTerm.spineArgs heq
    rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_abs, TTerm.spineArgs_abs,
      List.nil_append] at hargs
    exact (hne hargs.symm).elim

/-- Abstraction introduction for `IsEtaLong` from a single fresh variable of type `σ`. -/
theorem IsEtaLong.abs_of_var [DecidableEq V] {sig : Signature S F V} {σ τ : Ty S}
    {M : TTerm S F V} {x : V} (hxτ : sig.tyV x = σ) (hxM : x ∉ M.fvVars)
    (ht : HasType sig (M.open' (.fvar (.inr x))) τ)
    (hel : IsEtaLong sig (M.open' (.fvar (.inr x)))) :
    IsEtaLong sig (.abs σ M) := by
  refine IsEtaLong.abs σ τ M M.fvVars (HasType.abs_of_var hxτ hxM ht) fun y hyτ _ ↦ ?_
  have hsub := hel.psubst_gen
    (σ := fun z ↦ if z = x then .fvar (.inr y) else .fvar (.inr z))
    (fun z ↦ by
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte]; rw [hxτ, ← hyτ]; exact HasType.fvar (.inr y)
      · simp only [hzx, ↓reduceIte]; exact HasType.fvar (.inr z))
    (fun z ↦ by
      by_cases hzx : z = x
      · right; exact ⟨.inr y, [], by simp [hzx], by simp⟩
      · right; exact ⟨.inr z, [], by simp [hzx], by simp⟩)
  change IsEtaLong sig ((M.open' (.fvar (.inr x))).substVar x (.fvar (.inr y))) at hsub
  rwa [← TTerm.open_eq_substVar_open x hxM] at hsub

/-- Inversion for `IsEtaLong` on head applications $h\,s_1 \cdots s_n$. -/
theorem IsEtaLong.headApp_inv {sig : Signature S F V} {h : F ⊕ V} {args : List (TTerm S F V)}
    (hel : IsEtaLong sig ((TTerm.fvar h).multiApp args)) :
    (∃ ι, HasType sig ((TTerm.fvar h).multiApp args) (.base ι)) ∧
      ∀ a ∈ args, IsEtaLong sig a := by
  generalize heq : (TTerm.fvar h).multiApp args = t at hel
  cases hel with
  | abs _ _ _ _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hhead; cases hhead
  | headApp h' args' ι ht hargs =>
    rw [TTerm.multiApp_eq_iff_of_isHeadTerm
      (show TTerm.IsHeadTerm (.fvar h) from trivial)
      (show TTerm.IsHeadTerm (.fvar h') from trivial)] at heq
    obtain ⟨h1, rfl⟩ := heq
    cases h1
    exact ⟨⟨ι, ht⟩, hargs⟩
  | betaApp _ _ _ _ _ _ _ _ _ _ _ =>
    have hhead := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp, TTerm.spineHead_multiApp] at hhead; cases hhead

private theorem fullBetaStep_fvar_multiApp_inv {h : F ⊕ V} {args : List (TTerm S F V)}
    {t' : TTerm S F V} (hstep : FullBetaStep ((TTerm.fvar h).multiApp args) t') :
    ∃ args' : List (TTerm S F V), t' = (TTerm.fvar h).multiApp args' ∧
      (∀ b ∈ args', b ∈ args ∨ ∃ a ∈ args, FullBetaStep a b) := by
  induction args using List.reverseRecOn generalizing t' with
  | nil => cases hstep
  | append_singleton as a ih =>
    rw [TTerm.multiApp_tail] at hstep
    generalize heq : ((TTerm.fvar h).multiApp as).app a = lhs at hstep
    cases hstep with
    | beta σ M _ _ _ =>
      have hL : (TTerm.fvar h).multiApp as = .abs σ M := (TTerm.app.inj heq).1
      have hhead := congrArg TTerm.spineHead hL
      rw [TTerm.spineHead_multiApp] at hhead; cases hhead
    | appL hstepL _ =>
      obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
      obtain ⟨as', rfl, hall⟩ := ih hstepL
      refine ⟨as' ++ [a], (TTerm.multiApp_tail _ _ _).symm, fun b hb ↦ ?_⟩
      rcases List.mem_append.mp hb with hbas' | hba
      · rcases hall b hbas' with hmem | ⟨x, hx, hxstep⟩
        · exact Or.inl (List.mem_append_left _ hmem)
        · exact Or.inr ⟨x, List.mem_append_left _ hx, hxstep⟩
      · exact Or.inl (List.mem_append_right _ hba)
    | appR _ hstepR =>
      obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
      refine ⟨as ++ [_], (TTerm.multiApp_tail _ _ _).symm, fun b hb ↦ ?_⟩
      rcases List.mem_append.mp hb with hbas | hba
      · exact Or.inl (List.mem_append_left _ hbas)
      · rw [List.mem_singleton] at hba; subst hba
        exact Or.inr ⟨a, List.mem_append_right _ (List.mem_singleton_self a), hstepR⟩
    | abs _ _ _ => cases heq

private theorem fullBetaStep_abs_multiApp_inv {σ : Ty S} {M a : TTerm S F V}
    {as : List (TTerm S F V)} {t' : TTerm S F V}
    (hstep : FullBetaStep ((TTerm.abs σ M).multiApp (a :: as)) t') :
    t' = (M.open' a).multiApp as ∨
    (∃ M', FullBetaStep (.abs σ M) (.abs σ M') ∧ t' = (TTerm.abs σ M').multiApp (a :: as)) ∨
    (∃ args', t' = (TTerm.abs σ M).multiApp args' ∧ args'.length = (a :: as).length ∧
      ∀ b ∈ args', b ∈ a :: as ∨ ∃ c ∈ a :: as, FullBetaStep c b) := by
  induction as using List.reverseRecOn generalizing t' with
  | nil =>
    rw [TTerm.multiApp_cons, TTerm.multiApp_nil] at hstep
    generalize heq : (TTerm.abs σ M).app a = lhs at hstep
    cases hstep with
    | beta σ' M' N' _ _ =>
      obtain ⟨habs, rfl⟩ := TTerm.app.inj heq
      obtain ⟨rfl, rfl⟩ := TTerm.abs.inj habs
      exact Or.inl rfl
    | appL hstepL _ =>
      obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
      cases hstepL with
      | abs _ L hbody =>
        exact Or.inr (Or.inl ⟨_, FullBetaStep.abs σ L hbody, rfl⟩)
    | @appR _ _ a' _ hstepR =>
      obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
      refine Or.inr (Or.inr ⟨[a'], rfl, rfl, fun b hb ↦ ?_⟩)
      rw [List.mem_singleton] at hb; subst hb
      exact Or.inr ⟨a, List.mem_cons_self, hstepR⟩
    | abs _ _ _ => cases heq
  | append_singleton bs b ih =>
    rw [← List.cons_append, TTerm.multiApp_tail] at hstep
    generalize heq : ((TTerm.abs σ M).multiApp (a :: bs)).app b = lhs at hstep
    cases hstep with
    | beta σ' M' _ _ _ =>
      have hL : (TTerm.abs σ M).multiApp (a :: bs) = .abs σ' M' := (TTerm.app.inj heq).1
      have hargs := congrArg TTerm.spineArgs hL
      rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_abs, TTerm.spineArgs_abs,
        List.nil_append] at hargs
      cases hargs
    | appL hstepL _ =>
      obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
      rcases ih hstepL with rfl | ⟨M', hM', rfl⟩ | ⟨args', rfl, hlen, hall⟩
      · exact Or.inl (by rw [TTerm.multiApp_tail])
      · exact Or.inr (Or.inl ⟨M', hM', by rw [← List.cons_append, TTerm.multiApp_tail]⟩)
      · refine Or.inr (Or.inr ⟨args' ++ [b], (TTerm.multiApp_tail _ _ _).symm,
          by simp [hlen], fun c hc ↦ ?_⟩)
        rcases List.mem_append.mp hc with hca | hcb
        · rcases hall c hca with hmem | ⟨d, hd, hdstep⟩
          · exact Or.inl (by rw [← List.cons_append]; exact List.mem_append_left _ hmem)
          · exact Or.inr ⟨d, by rw [← List.cons_append]; exact List.mem_append_left _ hd, hdstep⟩
        · exact Or.inl (by rw [← List.cons_append]; exact List.mem_append_right _ hcb)
    | @appR _ _ b' _ hstepR =>
      obtain ⟨rfl, rfl⟩ := TTerm.app.inj heq
      refine Or.inr (Or.inr ⟨(a :: bs) ++ [b'], (TTerm.multiApp_tail _ _ _).symm, by simp,
        fun c hc ↦ ?_⟩)
      rcases List.mem_append.mp hc with hca | hcb
      · exact Or.inl (by rw [← List.cons_append]; exact List.mem_append_left _ hca)
      · rw [List.mem_singleton] at hcb; subst hcb
        refine Or.inr ⟨b, ?_, hstepR⟩
        rw [← List.cons_append]
        exact List.mem_append_right _ (List.mem_singleton_self b)
    | abs _ _ _ => cases heq

/-- Closure of $\mathrm{NF}(\eta^{-1})$ under single-step `FullBetaStep`
(van Raamsdonk 1996, Prop. 4.2.9). -/
theorem IsEtaLong.fullBeta {sig : Signature S F V} {M M' : TTerm S F V}
    (hel : IsEtaLong sig M) (hstep : FullBetaStep M M') : IsEtaLong sig M' := by
  classical
  have : Infinite V := sig.infinite_var
  induction hel generalizing M' with
  | abs σ τ A L ht _ ih =>
    cases hstep with
    | abs _ L' hbody =>
      refine IsEtaLong.abs σ τ _ (L ∪ L') (ht.fullBeta_preserves (FullBetaStep.abs σ L' hbody))
        fun x hxτ hxnot ↦ ?_
      exact ih x hxτ (fun hm ↦ hxnot (Finset.mem_union_left _ hm))
        (hbody x (fun hm ↦ hxnot (Finset.mem_union_right _ hm)))
  | headApp h args ι ht hargs ih =>
    have ht' : HasType sig M' (.base ι) := ht.fullBeta_preserves hstep
    obtain ⟨args', rfl, hall⟩ := fullBetaStep_fvar_multiApp_inv hstep
    refine IsEtaLong.headApp h args' ι ht' fun b hb ↦ ?_
    rcases hall b hb with hmem | ⟨a, ha, hastep⟩
    · exact hargs b hmem
    · exact ih a ha hastep
  | betaApp σ τ A args ι L hne ht hAty hAel hargs ihA ihArgs =>
    have ht' : HasType sig M' (.base ι) := ht.fullBeta_preserves hstep
    cases args with
    | nil => exact (hne rfl).elim
    | cons a as =>
      rcases fullBetaStep_abs_multiApp_inv hstep with
        rfl | ⟨A', hAstep, rfl⟩ | ⟨args', rfl, hlen, hall⟩
      · have ha_el : IsEtaLong sig a := hargs a List.mem_cons_self
        have ha_ty : HasType sig a σ := by
          obtain ⟨σs, hAbsTy, hfa⟩ := HasType.multiApp_iff.mp ht
          cases hfa with
          | cons ha' _ =>
            have hty_eq := hAty.unique hAbsTy
            cases (Ty.arrow.inj hty_eq).1
            exact ha'
        obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var σ (L ∪ A.fvVars)
        have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
        have hxA : x ∉ A.fvVars := fun hm ↦ hxnot (Finset.mem_union_right _ hm)
        have hopen_el : IsEtaLong sig (A.open' a) := by
          rw [TTerm.open_eq_substVar_open x hxA]
          refine (hAel x hxτ hxL).psubst_gen (fun y ↦ ?_) (fun y ↦ ?_)
          · by_cases hyx : y = x
            · subst hyx; simp only [↓reduceIte]; rwa [hxτ]
            · simp only [hyx, ↓reduceIte]; exact HasType.fvar (.inr y)
          · by_cases hyx : y = x
            · subst hyx; simp only [↓reduceIte]; exact Or.inl ha_el
            · right; exact ⟨.inr y, [], by simp [hyx], by simp⟩
        cases as with
        | nil => simpa using hopen_el
        | cons b bs =>
          obtain ⟨σs, hopen_ty, hfa'⟩ := HasType.multiApp_iff.mp ht'
          cases σs with
          | nil => cases hfa'
          | cons α σs' =>
            obtain ⟨B, hBeq⟩ := hopen_el.arrow_isAbs hopen_ty
            rw [hBeq] at ht' hopen_el hopen_ty ⊢
            generalize heq0 : TTerm.abs α B = t0 at hopen_el
            cases hopen_el with
            | abs _ τ₀ _ L₀ hBty hBel =>
              obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq0
              exact IsEtaLong.betaApp α τ₀ B (b :: bs) ι L₀ (by simp) ht' hBty hBel
                (fun c hc ↦ hargs c (List.mem_cons_of_mem _ hc))
            | headApp _ _ _ hbad _ =>
              rw [← heq0] at hbad; cases hopen_ty.unique hbad
            | betaApp _ _ _ _ _ _ _ hbad _ _ _ =>
              rw [← heq0] at hbad; cases hopen_ty.unique hbad
      · cases hAstep with
        | abs _ L' hbody =>
          refine IsEtaLong.betaApp σ τ A' (a :: as) ι (L ∪ L') (by simp) ht'
            (hAty.fullBeta_preserves (FullBetaStep.abs σ L' hbody)) (fun x hxτ hxnot ↦ ?_) hargs
          exact ihA x hxτ (fun hm ↦ hxnot (Finset.mem_union_left _ hm))
            (hbody x (fun hm ↦ hxnot (Finset.mem_union_right _ hm)))
      · have hne' : args' ≠ [] := by intro hnil; simp [hnil] at hlen
        refine IsEtaLong.betaApp σ τ A args' ι L hne' ht' hAty hAel fun b hb ↦ ?_
        rcases hall b hb with hmem | ⟨c, hc, hcstep⟩
        · exact hargs b hmem
        · exact ihArgs c hc hcstep

/-- Closure of $\mathrm{NF}(\eta^{-1})$ under multi-step `FullBetaStep`. -/
theorem IsEtaLong.fullBeta_steps {sig : Signature S F V} {M M' : TTerm S F V}
    (hel : IsEtaLong sig M) (hsteps : Relation.ReflTransGen FullBetaStep M M') :
    IsEtaLong sig M' := by
  induction hsteps with
  | refl => exact hel
  | tail _ step ih => exact ih.fullBeta step

/-! ### Restricted η-Expansion (Akama 1993) Characterization -/

/-- Restricted $\eta$-expansion step (Akama 1993, cited in `main.tex:413-415`): expands a
non-abstraction subterm of arrow type not occurring in the left position of an application. -/
inductive RestrictedEtaExpStep (sig : Signature S F V) : TTerm S F V → TTerm S F V → Prop
  /-- Top-level restricted $\eta$-expansion $t \to_{\eta^{-1}} \lambda (x : \sigma). t\,x$ for
  non-abstraction $t : \sigma \to \tau$. -/
  | exp {t : TTerm S F V} {σ τ : Ty S} :
      HasType sig t (σ ⤳ τ) → ¬ t.IsAbs →
      RestrictedEtaExpStep sig t (.abs σ (.app t (.bvar 0)))
  /-- Expansion under an abstraction. -/
  | abs (σ : Ty S) {M M' : TTerm S F V} (L : Finset V) :
      (∀ x : V, sig.tyV x = σ → x ∉ L →
        RestrictedEtaExpStep sig (M.open' (.fvar (.inr x))) (M'.open' (.fvar (.inr x)))) →
      RestrictedEtaExpStep sig (.abs σ M) (.abs σ M')
  /-- Expansion inside a spine argument of $h\,t_1 \cdots t_n$ ($h \in H$). -/
  | spineArg (h : TTerm S F V) (pre post : List (TTerm S F V)) {a a' : TTerm S F V} :
      h.IsHeadTerm → RestrictedEtaExpStep sig a a' →
      RestrictedEtaExpStep sig (h.multiApp (pre ++ a :: post)) (h.multiApp (pre ++ a' :: post))
  /-- Expansion inside the abstraction head of a $\beta$-reducible spine
  $(\lambda x. M)\,t_1 \cdots t_n$ ($n \ge 1$). -/
  | betaHead (σ : Ty S) {M M' : TTerm S F V} (args : List (TTerm S F V)) (L : Finset V) :
      args ≠ [] →
      (∀ x : V, sig.tyV x = σ → x ∉ L →
        RestrictedEtaExpStep sig (M.open' (.fvar (.inr x))) (M'.open' (.fvar (.inr x)))) →
      RestrictedEtaExpStep sig ((TTerm.abs σ M).multiApp args) ((TTerm.abs σ M').multiApp args)

private theorem RestrictedEtaExpStep.rename [DecidableEq V] {sig : Signature S F V}
    {x y : V} (hxy : sig.tyV x = sig.tyV y) {A B : TTerm S F V}
    (hstep : RestrictedEtaExpStep sig A B) :
    RestrictedEtaExpStep sig (A.substVar x (.fvar (.inr y))) (B.substVar x (.fvar (.inr y))) := by
  let ρ : V → TTerm S F V := fun z ↦ if z = x then .fvar (.inr y) else .fvar (.inr z)
  have hρty : ∀ z, HasType sig (ρ z) (sig.tyV z) := fun z ↦ by
    by_cases hzx : z = x
    · subst hzx; simp only [ρ, ↓reduceIte]; rw [hxy]; exact HasType.fvar (.inr y)
    · simp only [ρ, hzx, ↓reduceIte]; exact HasType.fvar (.inr z)
  have hρlc : ∀ z, (ρ z).LC := fun z ↦ (hρty z).lc
  change RestrictedEtaExpStep sig (A.psubst ρ) (B.psubst ρ)
  induction hstep with
  | @exp t₀ _ _ ht hnot =>
    have hnot' : ¬ (t₀.psubst ρ).IsAbs := by
      cases t₀ with
      | abs _ _ => exact (hnot trivial).elim
      | bvar _ => simp
      | app _ _ => simp
      | fvar hd =>
        cases hd with
        | inl _ => simp
        | inr z => simp only [TTerm.psubst_var, ρ]; split <;> simp
    exact RestrictedEtaExpStep.exp (ht.psubst hρty) hnot'
  | @abs σ M M' L _ ih =>
    refine RestrictedEtaExpStep.abs σ (L ∪ {x, y} ∪ M.fvVars ∪ M'.fvVars) fun z hzτ hznot ↦ ?_
    have hzL : z ∉ L := fun hm ↦ hznot (by simp [hm])
    have hzx : z ≠ x := fun heq ↦ hznot (by simp [heq])
    have hstep' := ih z hzτ hzL
    rwa [TTerm.psubst_open_var ρ hρlc z (by simp [ρ, hzx]) M,
         TTerm.psubst_open_var ρ hρlc z (by simp [ρ, hzx]) M'] at hstep'
  | spineArg h pre post hh _ ih =>
    rw [TTerm.psubst_multiApp, TTerm.psubst_multiApp, List.map_append, List.map_cons,
      List.map_append, List.map_cons]
    have hh' : (h.psubst ρ).IsHeadTerm := by
      cases h with
      | app _ _ => exact hh.elim
      | bvar _ => trivial
      | abs _ _ => trivial
      | fvar hd =>
        cases hd with
        | inl _ => trivial
        | inr z => simp only [TTerm.psubst_var, ρ]; split <;> trivial
    exact RestrictedEtaExpStep.spineArg (h.psubst ρ) (pre.map (·.psubst ρ))
      (post.map (·.psubst ρ)) hh' ih
  | @betaHead σ M M' args L hne _ ih =>
    rw [TTerm.psubst_multiApp, TTerm.psubst_multiApp]
    refine RestrictedEtaExpStep.betaHead σ (args.map (·.psubst ρ))
      (L ∪ {x, y} ∪ M.fvVars ∪ M'.fvVars) (by simpa using hne) fun z hzτ hznot ↦ ?_
    have hzL : z ∉ L := fun hm ↦ hznot (by simp [hm])
    have hzx : z ≠ x := fun heq ↦ hznot (by simp [heq])
    have hstep' := ih z hzτ hzL
    rwa [TTerm.psubst_open_var ρ hρlc z (by simp [ρ, hzx]) M,
         TTerm.psubst_open_var ρ hρlc z (by simp [ρ, hzx]) M'] at hstep'

/-- `IsEtaLong` exactly characterizes the well-typed normal forms of restricted
$\eta$-expansion (Section 2, `main.tex:413-415`). -/
theorem isEtaLong_iff_normal_restrictedEtaExp {sig : Signature S F V} {t : TTerm S F V} :
    IsEtaLong sig t ↔ (∃ τ, HasType sig t τ) ∧ Relation.Normal (RestrictedEtaExpStep sig) t := by
  classical
  constructor
  · intro hel
    refine ⟨hel.hasType, ?_⟩
    rw [Relation.normal_iff]
    induction hel with
    | abs σ τ M L ht _ ih =>
      intro t' hstep
      generalize heq : TTerm.abs σ M = lhs at hstep
      cases hstep with
      | exp _ hnot => rw [← heq] at hnot; exact hnot trivial
      | abs _ L' hbody =>
        obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq
        obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var σ (L ∪ L')
        exact ih x hxτ (fun hm ↦ hxnot (Finset.mem_union_left _ hm)) _
          (hbody x hxτ (fun hm ↦ hxnot (Finset.mem_union_right _ hm)))
      | spineArg h pre post hh _ =>
        have hargs := congrArg TTerm.spineArgs heq
        have hha : h.spineArgs = [] := by cases h <;> first | rfl | exact hh.elim
        rw [TTerm.spineArgs_multiApp, hha, List.nil_append, TTerm.spineArgs_abs] at hargs
        exact (List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil _ _)) hargs.symm
      | betaHead _ args _ hne _ =>
        have hargs := congrArg TTerm.spineArgs heq
        rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_abs, TTerm.spineArgs_abs,
          List.nil_append] at hargs
        exact hne hargs.symm
    | headApp h args ι ht _ ih =>
      intro t' hstep
      generalize heq : (TTerm.fvar h).multiApp args = lhs at hstep
      cases hstep with
      | exp ht' _ =>
        rw [← heq] at ht'
        cases ht.unique ht'
      | abs _ _ _ =>
        have hhead := congrArg TTerm.spineHead heq
        rw [TTerm.spineHead_multiApp] at hhead; cases hhead
      | spineArg h' pre post hh harg =>
        rw [TTerm.multiApp_eq_iff_of_isHeadTerm
          (show TTerm.IsHeadTerm (.fvar h) from trivial) hh] at heq
        exact ih _ (heq.2 ▸ List.mem_append_right _ List.mem_cons_self) _ harg
      | betaHead _ _ _ _ _ =>
        have hhead := congrArg TTerm.spineHead heq
        rw [TTerm.spineHead_multiApp, TTerm.spineHead_multiApp] at hhead; cases hhead
    | betaApp σ τ M args ι L hne ht _ _ _ ihM ihA =>
      intro t' hstep
      generalize heq : (TTerm.abs σ M).multiApp args = lhs at hstep
      cases hstep with
      | exp ht' _ =>
        rw [← heq] at ht'
        cases ht.unique ht'
      | abs _ _ _ =>
        have hargs := congrArg TTerm.spineArgs heq
        rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_abs, TTerm.spineArgs_abs,
          List.nil_append] at hargs
        exact hne hargs
      | spineArg h' pre post hh harg =>
        rw [TTerm.multiApp_eq_iff_of_isHeadTerm
          (show TTerm.IsHeadTerm (.abs σ M) from trivial) hh] at heq
        exact ihA _ (heq.2 ▸ List.mem_append_right _ List.mem_cons_self) _ harg
      | betaHead σ' _ L' _ hbody =>
        rw [TTerm.multiApp_eq_iff_of_isHeadTerm
          (show TTerm.IsHeadTerm (.abs σ M) from trivial)
          (show TTerm.IsHeadTerm (.abs σ' _) from trivial)] at heq
        obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq.1
        obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var σ (L ∪ L')
        exact ihM x hxτ (fun hm ↦ hxnot (Finset.mem_union_left _ hm)) _
          (hbody x hxτ (fun hm ↦ hxnot (Finset.mem_union_right _ hm)))
  · rintro ⟨⟨τ, ht⟩, hnorm⟩
    rw [Relation.normal_iff] at hnorm
    have hlc_step : ∀ {A B : TTerm S F V}, A.LC → RestrictedEtaExpStep sig A B → B.LC := by
      intro A B hAlc hstep
      induction hstep with
      | exp ht' _ => exact TTerm.lc_abs_app_bvar_zero ht'.lc
      | abs σ L _ ih =>
        obtain ⟨x, hxτ, hxL⟩ := sig.exists_fresh_var σ L
        exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp
          (ih x hxτ hxL ((TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mpr hAlc))
      | spineArg _ pre post _ _ ih =>
        rw [TTerm.lc_multiApp_iff] at hAlc ⊢
        refine ⟨hAlc.1, fun c hc ↦ ?_⟩
        rcases List.mem_append.mp hc with hcp | hca
        · exact hAlc.2 c (List.mem_append_left _ hcp)
        · rcases List.mem_cons.mp hca with rfl | hcp'
          · exact ih (hAlc.2 _ (List.mem_append_right _ List.mem_cons_self))
          · exact hAlc.2 c (List.mem_append_right _ (List.mem_cons_of_mem _ hcp'))
      | betaHead σ _ L _ _ ih =>
        rw [TTerm.lc_multiApp_iff] at hAlc ⊢
        obtain ⟨x, hxτ, hxL⟩ := sig.exists_fresh_var σ L
        exact ⟨(TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp
          (ih x hxτ hxL ((TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mpr hAlc.1)), hAlc.2⟩
    induction hn : t.size using Nat.strong_induction_on generalizing t τ with
    | ind n ih =>
      have hdecomp := t.multiApp_spineHead_spineArgs
      have hhd_is := t.isHeadTerm_spineHead
      generalize hsh : t.spineHead = sh at hdecomp hhd_is
      generalize hsa : t.spineArgs = sa at hdecomp
      rw [← hdecomp] at ht hnorm hn ⊢
      cases sh with
      | bvar _ =>
        obtain ⟨_, hbad, _⟩ := HasType.multiApp_iff.mp ht
        cases hbad
      | app _ _ => exact hhd_is.elim
      | fvar h =>
        cases τ with
        | arrow _ _ =>
          have hnotabs : ¬ ((TTerm.fvar h).multiApp sa).IsAbs := by
            intro habs
            cases sa with
            | nil => cases habs
            | cons a as =>
              cases as using List.reverseRecOn with
              | nil => cases habs
              | append_singleton _ _ =>
                rw [← List.cons_append, TTerm.multiApp_tail] at habs; cases habs
          exact (hnorm _ (RestrictedEtaExpStep.exp ht hnotabs)).elim
        | base ι =>
          refine IsEtaLong.headApp h sa ι ht fun a ha ↦ ?_
          obtain ⟨σs, _, hfa⟩ := HasType.multiApp_iff.mp ht
          obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hfa
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          have ha_sz : sa[i].size < n := by
            rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ (List.getElem_mem hi)
          refine ih _ ha_sz (fun a' hstep ↦ ?_) _ (hget i hi (hlen ▸ hi)) rfl
          obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.getElem_mem hi)
          rw [hsplit] at hnorm
          exact hnorm _ (RestrictedEtaExpStep.spineArg (.fvar h) pre post trivial hstep)
      | abs σ M =>
        cases sa with
        | nil =>
          rw [TTerm.multiApp_nil] at ht hnorm hn ⊢
          obtain ⟨τ', rfl, hbody⟩ := ht.abs_inv
          refine IsEtaLong.abs σ τ' M M.fvVars ht fun x hxτ hxM ↦ ?_
          have hsz : (M.open' (.fvar (.inr x))).size < n := by
            rw [TTerm.size_open_fvar, ← hn]; simp
          refine ih _ hsz (fun b' hstep ↦ ?_) _ (hbody x hxτ hxM) rfl
          have hb'lc : b'.LC := hlc_step (hbody x hxτ hxM).lc hstep
          refine hnorm (.abs σ (b'.close (.inr x))) (RestrictedEtaExpStep.abs σ ∅ fun y hyτ _ ↦ ?_)
          rw [TTerm.open_eq_substVar_open x hxM, TTerm.close_open_eq_substVar x hb'lc]
          exact hstep.rename (hxτ.trans hyτ.symm)
        | cons a as =>
          cases τ with
          | arrow _ _ =>
            have hnotabs : ¬ ((TTerm.abs σ M).multiApp (a :: as)).IsAbs := by
              intro habs
              cases as using List.reverseRecOn with
              | nil => cases habs
              | append_singleton _ _ =>
                rw [← List.cons_append, TTerm.multiApp_tail] at habs; cases habs
            exact (hnorm _ (RestrictedEtaExpStep.exp ht hnotabs)).elim
          | base ι =>
            obtain ⟨σs, hAbsTy, hfa⟩ := HasType.multiApp_iff.mp ht
            obtain ⟨τ', hArrEq, hbody⟩ := hAbsTy.abs_inv
            have hAty' : HasType sig (.abs σ M) (σ ⤳ τ') := hArrEq ▸ hAbsTy
            refine IsEtaLong.betaApp σ τ' M (a :: as) ι M.fvVars (by simp) ht hAty'
              (fun x hxτ hxM ↦ ?_) (fun b hb ↦ ?_)
            · have hsz : (M.open' (.fvar (.inr x))).size < n := by
                rw [TTerm.size_open_fvar, ← hn, TTerm.size_multiApp]
                simp; omega
              refine ih _ hsz (fun b' hstep ↦ ?_) _ (hbody x hxτ hxM) rfl
              have hb'lc : b'.LC := hlc_step (hbody x hxτ hxM).lc hstep
              refine hnorm ((TTerm.abs σ (b'.close (.inr x))).multiApp (a :: as))
                (RestrictedEtaExpStep.betaHead σ (a :: as) ∅ (by simp) fun y hyτ _ ↦ ?_)
              rw [TTerm.open_eq_substVar_open x hxM, TTerm.close_open_eq_substVar x hb'lc]
              exact hstep.rename (hxτ.trans hyτ.symm)
            · obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hfa
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
              have hb_sz : (a :: as)[i].size < n := by
                rw [← hn]; exact TTerm.size_lt_multiApp_of_mem _ (List.getElem_mem hi)
              refine ih _ hb_sz (fun b' hstep ↦ ?_) _ (hget i hi (hlen ▸ hi)) rfl
              obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.getElem_mem hi)
              rw [hsplit] at hnorm
              exact hnorm _ (RestrictedEtaExpStep.spineArg (.abs σ M) pre post trivial hstep)

end EtaLongPred

end Papers.arxiv_2606_25448
