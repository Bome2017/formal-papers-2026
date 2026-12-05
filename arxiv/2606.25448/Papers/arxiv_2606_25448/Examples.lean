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

public import Papers.arxiv_2606_25448.Main

/-! # Examples 1, 3, and 5 and Non-Vacuity Witnesses

This module provides concrete indexed-variable signatures (`IndexedVar`, `mkIndexedSignature`),
the syntactic $\eta$-normalization invariant (`etaNorm`), and formalizations of:

* **Example 1** (`main.tex:470-480`): three positive and two negative extended patterns (`IsEPAT`).
* **Example 3** (`exa:subst`, `main.tex:619-633`): meta-substitution evaluation on
  $\mathsf{f}\,(\lambda y.\,Z\,(\mathsf{g}\,y))\,\mathsf{0} \Rightarrow Z\,(\lambda y.\,y)$.
* **Example 5** (`exa:stmrsVSeprs`, `main.tex:804-818`): concrete rewrite step correspondence
  between $\Rightarrow_{\mathcal{R}} \cdot \Rightarrow_\beta^!$ and $\to_{\mathcal{R}}$, serving as
  an unconditional non-degenerate joint-hypothesis witness for **Theorem 1**
  (`stmrs_betaNorm_iff_eprs`).
* `corollary1_nonvacuous_witness`: unconditional non-degenerate joint-hypothesis witness for
  **Corollary 1** (`terminating_betaNorm_stmrs_iff_eprs`).

Examples 2 and 4 live in `Papers.arxiv_2606_25448.ExamplesExtra`.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless.Stlc

/-! ### Indexed Variable Signatures and Generic Concrete Helpers -/

section ConcreteTools

/-- Decidable equality on simple types over a decidable sort type. -/
@[expose] def decEqTy {S : Type} [DecidableEq S] : DecidableEq (Ty S)
  | .base s₁, .base s₂ =>
    match decEq s₁ s₂ with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun heq ↦ h (Ty.base.inj heq)
  | .base _, .arrow _ _ => isFalse fun h ↦ by cases h
  | .arrow _ _, .base _ => isFalse fun h ↦ by cases h
  | .arrow a₁ b₁, .arrow a₂ b₂ =>
    match decEqTy a₁ a₂, decEqTy b₁ b₂ with
    | isTrue ha, isTrue hb => isTrue (ha ▸ hb ▸ rfl)
    | isFalse ha, _ => isFalse fun heq ↦ ha (Ty.arrow.inj heq).1
    | _, isFalse hb => isFalse fun heq ↦ hb (Ty.arrow.inj heq).2

/-- Countably indexed typed variable `(ty, idx)` supporting decidable equality without orphan
instances on upstream `Ty`. -/
@[ext]
structure IndexedVar (S : Type) where
  /-- Simple type of the variable. -/
  ty : Ty S
  /-- Natural-number index distinguishing variables of the same type. -/
  idx : ℕ

instance instDecidableEqIndexedVar {S : Type} [DecidableEq S] : DecidableEq (IndexedVar S) :=
  fun ⟨t₁, n₁⟩ ⟨t₂, n₂⟩ ↦
    match decEqTy t₁ t₂, decEq n₁ n₂ with
    | isTrue ht, isTrue hn => isTrue (ht ▸ hn ▸ rfl)
    | isFalse ht, _ => isFalse fun h ↦ ht (IndexedVar.mk.inj h).1
    | _, isFalse hn => isFalse fun h ↦ hn (IndexedVar.mk.inj h).2

/-- Canonical signature over sort type `S` (inhabited by `s₀`) and function symbol type `F`, taking
countably many typed variables `IndexedVar S` of every simple type. -/
@[expose] def mkIndexedSignature {S F : Type} (s₀ : S) (tyF : F → Ty S) :
    Signature S F (IndexedVar S) where
  tyF := tyF
  tyV v := v.ty
  inf_vars τ := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨⟨τ, n⟩, rfl⟩ : { v : IndexedVar S // v.ty = τ })) ?_
    intro n m h
    exact (IndexedVar.mk.inj (Subtype.mk.inj h)).2
  infinite_var := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨.base s₀, n⟩ : IndexedVar S)) ?_
    intro n m h
    exact (IndexedVar.mk.inj h).2

/-- Every single head symbol (`TTerm.fvar h`) is in $\beta$-normal form. -/
theorem nf_fvar {S F V : Type} (h : F ⊕ V) : IsBetaNF (TTerm.fvar h : TTerm S F V) :=
  (IsBetaNF.fvar_multiApp_iff (args := []) (TTerm.lc_fvar h)).mpr (by simp)

/-- Inversion of `SubtermAvoiding` on a head application `(fvar hd).multiApp args`. -/
theorem subtermAvoiding_fvar_inv {S F V : Type} [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {hd : F ⊕ V} {args : List (TTerm S F V)} {v : V} {us : List (TTerm S F V)}
    (hsub : SubtermAvoiding sig W ((TTerm.fvar hd).multiApp args)
      ((TTerm.fvar (.inr v)).multiApp us)) :
    (hd = .inr v ∧ args = us) ∨ ∃ a ∈ args,
      SubtermAvoiding sig W a ((TTerm.fvar (.inr v)).multiApp us) := by
  generalize heq : (TTerm.fvar hd).multiApp args = t at hsub
  cases hsub with
  | refl =>
    rw [TTerm.multiApp_eq_iff_of_isHeadTerm
      (show (TTerm.fvar hd).IsHeadTerm from trivial)
      (show (TTerm.fvar (.inr v)).IsHeadTerm from trivial)] at heq
    exact Or.inl ⟨TTerm.fvar.inj heq.1, heq.2⟩
  | abs _ _ _ _ =>
    have hh := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hh; cases hh
  | arg hh ha hsub' =>
    rw [TTerm.multiApp_eq_iff_of_isHeadTerm
      (show (TTerm.fvar hd).IsHeadTerm from trivial) hh] at heq
    exact Or.inr ⟨_, heq.2 ▸ ha, hsub'⟩

/-- Inversion of `SubtermAvoiding` on an abstraction `.abs σ M`. -/
theorem subtermAvoiding_abs_inv {S F V : Type} [DecidableEq V] {sig : Signature S F V}
    {W : Finset V} {σ : Ty S} {M : TTerm S F V} {v : V} {us : List (TTerm S F V)}
    (hsub : SubtermAvoiding sig W (.abs σ M) ((TTerm.fvar (.inr v)).multiApp us)) :
    ∃ x : V, sig.tyV x = σ ∧ x ∉ W ∧ x ∉ M.fvVars ∧
      SubtermAvoiding sig W (M.open' (.fvar (.inr x))) ((TTerm.fvar (.inr v)).multiApp us) := by
  generalize heq : TTerm.abs σ M = t at hsub
  cases hsub with
  | refl =>
    have hh := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hh; cases hh
  | abs hxτ hxW hxM hsub' =>
    obtain ⟨rfl, rfl⟩ := TTerm.abs.inj heq
    exact ⟨_, hxτ, hxW, hxM, hsub'⟩
  | @arg h args _ _ hh ha _ =>
    have hargs := congrArg TTerm.spineArgs heq
    rw [TTerm.spineArgs_multiApp, TTerm.spineArgs_abs] at hargs
    cases h with
    | app _ _ => exact hh.elim
    | bvar _ => simp only [TTerm.spineArgs_bvar, List.nil_append] at hargs; subst hargs; cases ha
    | fvar _ => simp only [TTerm.spineArgs_fvar, List.nil_append] at hargs; subst hargs; cases ha
    | abs _ _ => simp only [TTerm.spineArgs_abs, List.nil_append] at hargs; subst hargs; cases ha

/-- Check whether bound de Bruijn index `k` occurs in a `Unit`-annotated term. -/
private def hasBvar {F V : Type} : ℕ → TTerm Unit F V → Bool
  | k, .bvar i => decide (i = k)
  | _, .fvar _ => false
  | k, .abs _ M => hasBvar (k + 1) M
  | k, .app M N => hasBvar k M || hasBvar k N

/-- Decrement all bound indices strictly above `c` by 1. -/
private def unshift {F V : Type} : ℕ → TTerm Unit F V → TTerm Unit F V
  | c, .bvar j => if c < j then .bvar (j - 1) else .bvar j
  | _, .fvar h => .fvar h
  | c, .abs σ M => .abs σ (unshift (c + 1) M)
  | c, .app M N => .app (unshift c M) (unshift c N)

/-- Purely syntactic $\eta$-normal form (collapsing sort annotations to `Unit`) invariant under
`FullEtaStep` and `Relation.EqvGen FullEtaStep`. -/
private def etaNorm {S F V : Type} : TTerm S F V → TTerm Unit F V
  | .bvar i => .bvar i
  | .fvar h => .fvar h
  | .app M N => .app (etaNorm M) (etaNorm N)
  | .abs _ M =>
    match etaNorm M with
    | .app K (.bvar 0) =>
      if hasBvar 0 K = false then unshift 0 K else .abs (.base ()) (.app K (.bvar 0))
    | M' => .abs (.base ()) M'

private theorem hasBvar_openRec_above {F V : Type} (t : TTerm Unit F V) (c k : ℕ) (h : F ⊕ V)
    (hck : c ≤ k) : hasBvar c (t.openRec (k + 1) (.fvar h)) = hasBvar c t := by
  induction t generalizing c k with
  | bvar j =>
    simp only [TTerm.openRec_bvar]
    by_cases hkj : k + 1 = j
    · subst hkj
      have hne : k + 1 ≠ c := by omega
      simp [hasBvar, hne]
    · simp [hasBvar, hkj]
  | fvar _ => rfl
  | abs _ M ih => exact ih (c + 1) (k + 1) (by omega)
  | app M N ihM ihN => simp [hasBvar, ihM c k hck, ihN c k hck]

private theorem unshift_openRec {F V : Type} (t : TTerm Unit F V) (c k : ℕ) (h : F ⊕ V)
    (hck : c ≤ k) (hb : hasBvar c t = false) :
    (unshift c t).openRec k (.fvar h) = unshift c (t.openRec (k + 1) (.fvar h)) := by
  induction t generalizing c k with
  | bvar j =>
    simp only [hasBvar, decide_eq_false_iff_not] at hb
    simp only [unshift, TTerm.openRec_bvar]
    by_cases hcj : c < j
    · by_cases hkj : k + 1 = j
      · subst hkj; simp [hcj, unshift]
      · have hne : k ≠ j - 1 := by omega
        simp [hcj, hkj, hne, unshift]
    · have hne1 : k + 1 ≠ j := by omega
      have hne2 : k ≠ j := by omega
      simp [hcj, hne1, hne2, unshift]
  | fvar _ => rfl
  | abs σ M ih =>
    simp only [unshift, TTerm.openRec_abs]
    exact congrArg (TTerm.abs σ) (ih (c + 1) (k + 1) (by omega) hb)
  | app M N ihM ihN =>
    simp only [hasBvar, Bool.or_eq_false_iff] at hb
    simp only [unshift, TTerm.openRec_app]
    rw [ihM c k hck hb.1, ihN c k hck hb.2]

private theorem etaNorm_openRec {S F V : Type} (t : TTerm S F V) (k : ℕ) (h : F ⊕ V) :
    (etaNorm t).openRec k (.fvar h) = etaNorm (t.openRec k (.fvar h)) := by
  induction t generalizing k with
  | bvar j =>
    simp only [etaNorm, TTerm.openRec_bvar]
    split_ifs <;> rfl
  | fvar _ => rfl
  | app M N ihM ihN => simp [etaNorm, ihM k, ihN k]
  | abs _ M ih =>
    simp only [etaNorm, TTerm.openRec_abs]
    rw [← ih (k + 1)]
    cases hM : etaNorm M with
    | bvar j =>
      simp only [TTerm.openRec_abs, TTerm.openRec_bvar]
      split_ifs <;> rfl
    | fvar g => simp
    | abs _ B => simp
    | app K L =>
      cases L with
      | bvar j =>
        cases j with
        | zero =>
          simp only [TTerm.openRec_app, TTerm.openRec_bvar, show k + 1 ≠ 0 by omega, ↓reduceIte]
          rw [hasBvar_openRec_above K 0 k h (Nat.zero_le k)]
          split_ifs with hb
          · exact unshift_openRec K 0 k h (Nat.zero_le k) hb
          · simp
        | succ m =>
          simp only [TTerm.openRec_app, TTerm.openRec_bvar]
          by_cases hkm : k = m
          · simp [hkm]
          · simp [hkm]
      | fvar _ => simp
      | abs _ _ => simp
      | app _ _ => simp

private theorem lcAt_etaNorm {S F V : Type} {t : TTerm S F V} {k : ℕ}
    (ht : t.LcAt k = true) : (etaNorm t).LcAt k = true := by
  have hunshift_lc : ∀ (k c : ℕ) (u : TTerm Unit F V),
      u.LcAt (k + 1 + c) = true → hasBvar c u = false → (unshift c u).LcAt (k + c) = true := by
    intro k c u hu hbu
    induction u generalizing c with
    | bvar m =>
      simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at hu
      simp only [hasBvar, decide_eq_false_iff_not] at hbu
      simp only [unshift]
      split_ifs with hcm
      · simp; omega
      · simp; omega
    | fvar _ => rfl
    | abs _ B ihB =>
      simp only [TTerm.lcAt_abs] at hu
      simp only [unshift, TTerm.lcAt_abs]
      have h1 := ihB (c + 1) (by rwa [show k + 1 + (c + 1) = k + 1 + c + 1 by omega]) hbu
      rwa [show k + (c + 1) = k + c + 1 by omega] at h1
    | app A B ihA ihB =>
      simp only [TTerm.lcAt_app, Bool.and_eq_true] at hu
      simp only [hasBvar, Bool.or_eq_false_iff] at hbu
      simp only [unshift, TTerm.lcAt_app, Bool.and_eq_true]
      exact ⟨ihA c hu.1 hbu.1, ihB c hu.2 hbu.2⟩
  induction t generalizing k with
  | bvar j => exact ht
  | fvar _ => rfl
  | app M N ihM ihN =>
    simp only [etaNorm, TTerm.lcAt_app, Bool.and_eq_true] at ht ⊢
    exact ⟨ihM ht.1, ihN ht.2⟩
  | abs _ M ih =>
    simp only [TTerm.lcAt_abs] at ht
    have hM := ih ht
    simp only [etaNorm]
    cases hEq : etaNorm M with
    | bvar _ => rw [hEq] at hM; exact hM
    | fvar _ => rw [hEq] at hM; exact hM
    | abs _ _ => rw [hEq] at hM; exact hM
    | app K L =>
      rw [hEq] at hM
      cases L with
      | bvar j =>
        cases j with
        | zero =>
          simp only []
          split_ifs with hb
          · simp only [TTerm.lcAt_app, Bool.and_eq_true] at hM
            simpa using hunshift_lc k 0 K hM.1 hb
          · exact hM
        | succ _ => exact hM
      | fvar _ => exact hM
      | abs _ _ => exact hM
      | app _ _ => exact hM

private theorem hasBvar_eq_false_of_lc {F V : Type} {u : TTerm Unit F V} {c : ℕ}
    (hu : u.LcAt c = true) : hasBvar c u = false := by
  induction u generalizing c with
  | bvar j =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at hu
    simp [hasBvar, show j ≠ c by omega]
  | fvar _ => rfl
  | abs _ M ih => exact ih hu
  | app M N ihM ihN =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at hu
    simp [hasBvar, ihM hu.1, ihN hu.2]

private theorem unshift_eq_self_of_lc {F V : Type} {u : TTerm Unit F V} {c : ℕ}
    (hu : u.LcAt c = true) : unshift c u = u := by
  induction u generalizing c with
  | bvar j =>
    simp only [TTerm.lcAt_bvar, decide_eq_true_eq] at hu
    simp [unshift, show ¬ c < j by omega]
  | fvar _ => rfl
  | abs _ M ih => simp [unshift, ih hu]
  | app M N ihM ihN =>
    simp only [TTerm.lcAt_app, Bool.and_eq_true] at hu
    simp [unshift, ihM hu.1, ihN hu.2]

private theorem etaNorm_fvVars_subset {S F V : Type} [DecidableEq V] (t : TTerm S F V) :
    (etaNorm t).fvVars ⊆ t.fvVars := by
  have hunshift_fv : ∀ (c : ℕ) (u : TTerm Unit F V), (unshift c u).fvVars = u.fvVars := by
    intro c u
    induction u generalizing c with
    | bvar j => simp only [unshift]; split_ifs <;> rfl
    | fvar _ => rfl
    | abs _ M ih => simpa [unshift, TTerm.fvVars_abs] using ih (c + 1)
    | app M N ihM ihN => simp [unshift, TTerm.fvVars_app, ihM c, ihN c]
  induction t with
  | bvar _ => simp [etaNorm]
  | fvar h => cases h <;> simp [etaNorm]
  | app M N ihM ihN =>
    simp only [etaNorm, TTerm.fvVars_app]
    exact Finset.union_subset_union ihM ihN
  | abs _ M ih =>
    simp only [etaNorm, TTerm.fvVars_abs]
    cases hEq : etaNorm M with
    | bvar _ => rw [hEq] at ih; simp [TTerm.fvVars_abs]
    | fvar _ => rw [hEq] at ih; exact ih
    | abs _ _ => rw [hEq] at ih; exact ih
    | app K L =>
      rw [hEq] at ih
      cases L with
      | bvar j =>
        cases j with
        | zero =>
          simp only []
          split_ifs
          · rw [hunshift_fv]
            exact Finset.Subset.trans Finset.subset_union_left ih
          · exact ih
        | succ _ => exact ih
      | fvar _ => exact ih
      | abs _ _ => exact ih
      | app _ _ => exact ih

private theorem etaNorm_eq_of_fullEtaStep {S F V : Type} [Infinite V]
    {M N : TTerm S F V} (h : FullEtaStep M N) : etaNorm M = etaNorm N := by
  classical
  induction h with
  | eta σ K hK =>
    have hKlc : (etaNorm K).LC := lcAt_etaNorm hK
    simp only [etaNorm, hasBvar_eq_false_of_lc hKlc, ↓reduceIte, unshift_eq_self_of_lc hKlc]
  | appL _ _ ih => simp [etaNorm, ih]
  | appR _ _ ih => simp [etaNorm, ih]
  | @abs σ A B L _ ih =>
    obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ A.fvVars ∪ B.fvVars)
    have hxL : x ∉ L := fun hm ↦ hxnot (by simp [hm])
    have hxA : x ∉ A.fvVars := fun hm ↦ hxnot (by simp [hm])
    have hxB : x ∉ B.fvVars := fun hm ↦ hxnot (by simp [hm])
    have heq := ih x hxL
    rw [TTerm.open'_eq_openRec, TTerm.open'_eq_openRec, ← etaNorm_openRec A 0 (.inr x),
        ← etaNorm_openRec B 0 (.inr x)] at heq
    have hxEA : x ∉ (etaNorm A).fvVars := fun hm ↦ hxA (etaNorm_fvVars_subset A hm)
    have hxEB : x ∉ (etaNorm B).fvVars := fun hm ↦ hxB (etaNorm_fvVars_subset B hm)
    have hAB : etaNorm A = etaNorm B := TTerm.open_injective_var x hxEA hxEB heq
    simp [etaNorm, hAB]

private theorem etaNorm_eq_of_eqvGen_fullEta {S F V : Type} [Infinite V]
    {M N : TTerm S F V} (h : Relation.EqvGen FullEtaStep M N) : etaNorm M = etaNorm N := by
  induction h with
  | rel _ _ hstep => exact etaNorm_eq_of_fullEtaStep hstep
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end ConcreteTools

/-! ### Example 1 (`main.tex:470-480`): Extended Patterns (EPATs) -/

section Example1

/-- Signature for Example 1: sort `a = ()`, function `f = () : a → a`. -/
@[expose] def ex1Sig : Signature Unit Unit (IndexedVar Unit) :=
  mkIndexedSignature () (fun () ↦ Ty.base () ⤳ Ty.base ())

/-- Function symbol `f` of Example 1. -/
@[expose] def ex1F : TTerm Unit Unit (IndexedVar Unit) := .fvar (.inl ())

/-- Variable $y : \mathsf{a}$ of Example 1. -/
@[expose] def ex1Y : IndexedVar Unit := ⟨.base (), 1⟩

/-- Variable $Z : \mathsf{a} \to (\mathsf{a} \to \mathsf{a}) \to \mathsf{a}$ of Example 1. -/
@[expose] def ex1Z : IndexedVar Unit := ⟨.base () ⤳ (.base () ⤳ .base ()) ⤳ .base (), 0⟩

/-- Term $\lambda x.\,Z\,x\,\mathsf{f}$ (Example 1, EPAT). -/
@[expose] def ex1Term1 : TTerm Unit Unit (IndexedVar Unit) :=
  .abs (.base ()) ((TTerm.fvar (.inr ex1Z)).multiApp [.bvar 0, ex1F])

/-- Term $\lambda x.\,Z\,(\mathsf{f}\,x)\,\mathsf{f}$ (Example 1, EPAT). -/
@[expose] def ex1Term2 : TTerm Unit Unit (IndexedVar Unit) :=
  .abs (.base ()) ((TTerm.fvar (.inr ex1Z)).multiApp [ex1F.app (.bvar 0), ex1F])

/-- Term $\lambda x.\,Z\,(\mathsf{f}\,x)\,(\lambda w.\,\mathsf{f}\,w)$ (Example 1, EPAT). -/
@[expose] def ex1Term3 : TTerm Unit Unit (IndexedVar Unit) :=
  .abs (.base ()) ((TTerm.fvar (.inr ex1Z)).multiApp
    [ex1F.app (.bvar 0), .abs (.base ()) (ex1F.app (.bvar 0))])

/-- Term $\lambda x.\,Z\,y\,\mathsf{f}$ (Example 1, not an EPAT). -/
@[expose] def ex1NonTerm1 : TTerm Unit Unit (IndexedVar Unit) :=
  .abs (.base ()) ((TTerm.fvar (.inr ex1Z)).multiApp [.fvar (.inr ex1Y), ex1F])

/-- Term $\lambda x.\,Z\,x\,(\lambda w.\,\mathsf{f}\,(\mathsf{f}\,w))$ (Example 1, not an EPAT). -/
@[expose] def ex1NonTerm2 : TTerm Unit Unit (IndexedVar Unit) :=
  .abs (.base ()) ((TTerm.fvar (.inr ex1Z)).multiApp
    [.bvar 0, .abs (.base ()) (ex1F.app (ex1F.app (.bvar 0)))])

private theorem ex1_isBetaNF_of_open {M : TTerm Unit Unit (IndexedVar Unit)}
    (h : IsBetaNF (M.open' (.fvar (.inr ⟨.base (), 0⟩)))) :
    IsBetaNF (.abs (.base ()) M) := by
  have : Infinite (IndexedVar Unit) := ex1Sig.infinite_var
  exact IsBetaNF.of_open_var h

/-- **Example 1** (`main.tex:475`): $\lambda x.\,Z\,x\,\mathsf{f}$ is an EPAT. -/
theorem example1_epat1 : IsEPAT ex1Sig ex1Term1 := by
  refine ⟨?_, ?_⟩
  · refine ex1_isBetaNF_of_open ?_
    refine (IsBetaNF.fvar_multiApp_iff (h := .inr ex1Z)
      (args := [.fvar (.inr (⟨.base (), 0⟩ : IndexedVar Unit)), ex1F]) rfl).mpr fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact nf_fvar _
  · intro F us hFW hsub
    have hfv : ex1Term1.fvVars = {ex1Z} := by
      simp [ex1Term1, ex1F]
    rw [hfv] at hFW hsub ⊢
    obtain ⟨x, _, hxW, _, hsub1⟩ := subtermAvoiding_abs_inv hsub
    have hopen : ((TTerm.fvar (.inr ex1Z)).multiApp [.bvar 0, ex1F]).open' (.fvar (.inr x)) =
        (TTerm.fvar (.inr ex1Z)).multiApp [.fvar (.inr x), ex1F] := rfl
    rw [hopen] at hsub1
    rcases subtermAvoiding_fvar_inv hsub1 with ⟨_, rfl⟩ | ⟨a, ha, hsuba⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨⟨.fvar (.inr x), .refl _, by simp⟩,
          Finset.disjoint_singleton.mpr (by simpa using hxW)⟩
      · exact ⟨⟨ex1F, .refl _, by simp [ex1F]⟩, by simp [ex1F]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨heq, _⟩ | ⟨_, hbad, _⟩
        · cases Sum.inr.inj heq; exact (hxW hFW).elim
        · cases hbad
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨heq, _⟩ | ⟨_, hbad, _⟩
        · cases heq
        · cases hbad

/-- **Example 1** (`main.tex:476`): $\lambda x.\,Z\,(\mathsf{f}\,x)\,\mathsf{f}$ is an EPAT. -/
theorem example1_epat2 : IsEPAT ex1Sig ex1Term2 := by
  refine ⟨?_, ?_⟩
  · refine ex1_isBetaNF_of_open ?_
    let x₀ : IndexedVar Unit := ⟨.base (), 0⟩
    refine (IsBetaNF.fvar_multiApp_iff (h := .inr ex1Z)
      (args := [ex1F.app (.fvar (.inr x₀)), ex1F]) rfl).mpr fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (IsBetaNF.fvar_multiApp_iff (h := .inl ())
        (args := [.fvar (.inr x₀)]) rfl).mpr (by simp [nf_fvar])
    · exact nf_fvar _
  · intro F us hFW hsub
    have hfv : ex1Term2.fvVars = {ex1Z} := by
      simp [ex1Term2, ex1F]
    rw [hfv] at hFW hsub ⊢
    obtain ⟨x, _, hxW, _, hsub1⟩ := subtermAvoiding_abs_inv hsub
    have hopen : ((TTerm.fvar (.inr ex1Z)).multiApp [ex1F.app (.bvar 0), ex1F]).open'
        (.fvar (.inr x)) =
        (TTerm.fvar (.inr ex1Z)).multiApp [ex1F.app (.fvar (.inr x)), ex1F] := rfl
    rw [hopen] at hsub1
    rcases subtermAvoiding_fvar_inv hsub1 with ⟨_, rfl⟩ | ⟨a, ha, hsuba⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨⟨ex1F.app (.fvar (.inr x)), .refl _, by simp⟩, by
          simp [ex1F, show x ≠ ex1Z from by simpa using hxW]⟩
      · exact ⟨⟨ex1F, .refl _, by simp [ex1F]⟩, by simp [ex1F]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rcases subtermAvoiding_fvar_inv (hd := .inl ()) (args := [.fvar (.inr x)]) hsuba with
          ⟨heq, _⟩ | ⟨b, hb, hsubb⟩
        · cases heq
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (args := []) hsubb with ⟨heq, _⟩ | ⟨_, hbad, _⟩
          · cases Sum.inr.inj heq; exact (hxW hFW).elim
          · cases hbad
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨heq, _⟩ | ⟨_, hbad, _⟩
        · cases heq
        · cases hbad

/-- **Example 1** (`main.tex:477`):
$\lambda x.\,Z\,(\mathsf{f}\,x)\,(\lambda w.\,\mathsf{f}\,w)$ is an EPAT. -/
theorem example1_epat3 : IsEPAT ex1Sig ex1Term3 := by
  refine ⟨?_, ?_⟩
  · refine ex1_isBetaNF_of_open ?_
    let x₀ : IndexedVar Unit := ⟨.base (), 0⟩
    refine (IsBetaNF.fvar_multiApp_iff (h := .inr ex1Z)
      (args := [ex1F.app (.fvar (.inr x₀)), .abs (.base ()) (ex1F.app (.bvar 0))])
      rfl).mpr fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (IsBetaNF.fvar_multiApp_iff (h := .inl ())
        (args := [.fvar (.inr x₀)]) rfl).mpr (by simp [nf_fvar])
    · refine ex1_isBetaNF_of_open ?_
      exact (IsBetaNF.fvar_multiApp_iff (h := .inl ())
        (args := [.fvar (.inr x₀)]) rfl).mpr (by simp [nf_fvar])
  · intro F us hFW hsub
    have hfv : ex1Term3.fvVars = {ex1Z} := by
      simp [ex1Term3, ex1F]
    rw [hfv] at hFW hsub ⊢
    obtain ⟨x, _, hxW, _, hsub1⟩ := subtermAvoiding_abs_inv hsub
    have hopen : ((TTerm.fvar (.inr ex1Z)).multiApp
        [ex1F.app (.bvar 0), .abs (.base ()) (ex1F.app (.bvar 0))]).open' (.fvar (.inr x)) =
        (TTerm.fvar (.inr ex1Z)).multiApp
          [ex1F.app (.fvar (.inr x)), .abs (.base ()) (ex1F.app (.bvar 0))] := rfl
    rw [hopen] at hsub1
    rcases subtermAvoiding_fvar_inv hsub1 with ⟨_, rfl⟩ | ⟨a, ha, hsuba⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨⟨ex1F.app (.fvar (.inr x)), .refl _, by simp⟩, by
          simp [ex1F, show x ≠ ex1Z from by simpa using hxW]⟩
      · exact ⟨⟨ex1F, .rel _ _ (FullEtaStep.eta (.base ()) ex1F (TTerm.lc_fvar _)),
          by simp [ex1F]⟩, by simp [ex1F]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rcases subtermAvoiding_fvar_inv (hd := .inl ()) (args := [.fvar (.inr x)]) hsuba with
          ⟨heq, _⟩ | ⟨b, hb, hsubb⟩
        · cases heq
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (args := []) hsubb with ⟨heq, _⟩ | ⟨_, hbad, _⟩
          · cases Sum.inr.inj heq; exact (hxW hFW).elim
          · cases hbad
      · obtain ⟨w, _, hwW, _, hsubw⟩ := subtermAvoiding_abs_inv hsuba
        have hopenw : (ex1F.app (.bvar 0)).open' (.fvar (.inr w)) =
            (TTerm.fvar (.inl ())).multiApp [.fvar (.inr w)] := rfl
        rw [hopenw] at hsubw
        rcases subtermAvoiding_fvar_inv hsubw with ⟨heq, _⟩ | ⟨b, hb, hsubb⟩
        · cases heq
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (args := []) hsubb with ⟨heq, _⟩ | ⟨_, hbad, _⟩
          · cases Sum.inr.inj heq; exact (hwW hFW).elim
          · cases hbad

/-- **Example 1** (`main.tex:478`): $\lambda x.\,Z\,y\,\mathsf{f}$ is NOT an EPAT (because its
first argument $y$ is a free variable of the whole term). -/
theorem example1_not_epat1 : ¬ IsEPAT ex1Sig ex1NonTerm1 := by
  intro hepat
  let x₀ : IndexedVar Unit := ⟨.base (), 0⟩
  have hfv : ex1NonTerm1.fvVars = {ex1Z, ex1Y} := by
    simp [ex1NonTerm1, ex1F]
  have hsub : SubtermAvoiding ex1Sig ex1NonTerm1.fvVars ex1NonTerm1
      ((TTerm.fvar (.inr ex1Z)).multiApp [.fvar (.inr ex1Y), ex1F]) :=
    SubtermAvoiding.abs (x := x₀) rfl
      (by rw [hfv]; simp [x₀, ex1Z, ex1Y])
      (by simp [ex1F, x₀, ex1Z, ex1Y])
      (SubtermAvoiding.refl _)
  have hdisj := (hepat.2 ex1Z [.fvar (.inr ex1Y), ex1F]
    (by rw [hfv]; simp) hsub (.fvar (.inr ex1Y)) List.mem_cons_self).2
  exact Finset.disjoint_left.mp hdisj (show ex1Y ∈ (TTerm.fvar (.inr ex1Y) :
    TTerm Unit Unit (IndexedVar Unit)).fvVars by simp) (by rw [hfv]; simp)

/-- **Example 1** (`main.tex:479`):
$\lambda x.\,Z\,x\,(\lambda w.\,\mathsf{f}\,(\mathsf{f}\,w))$ is NOT an EPAT (because
$\lambda w.\,\mathsf{f}\,(\mathsf{f}\,w)$ is not $\eta$-equivalent to any non-abstraction). -/
theorem example1_not_epat2 : ¬ IsEPAT ex1Sig ex1NonTerm2 := by
  have : Infinite (IndexedVar Unit) := ex1Sig.infinite_var
  intro hepat
  let x₀ : IndexedVar Unit := ⟨.base (), 0⟩
  let u₂ : TTerm Unit Unit (IndexedVar Unit) := .abs (.base ()) (ex1F.app (ex1F.app (.bvar 0)))
  have hfv : ex1NonTerm2.fvVars = {ex1Z} := by
    simp [ex1NonTerm2, ex1F]
  have hsub : SubtermAvoiding ex1Sig ex1NonTerm2.fvVars ex1NonTerm2
      ((TTerm.fvar (.inr ex1Z)).multiApp [.fvar (.inr x₀), u₂]) :=
    SubtermAvoiding.abs (x := x₀) rfl
      (by rw [hfv]; simp [x₀, ex1Z])
      (by simp [ex1F, x₀, ex1Z])
      (SubtermAvoiding.refl _)
  obtain ⟨⟨v, heqv, hnotabs⟩, _⟩ := hepat.2 ex1Z [.fvar (.inr x₀), u₂]
    (by rw [hfv]; simp) hsub u₂ (by simp)
  have hnorm := etaNorm_eq_of_eqvGen_fullEta heqv
  cases v with
  | abs _ _ => exact hnotabs trivial
  | bvar _ => simp [u₂, ex1F, etaNorm] at hnorm
  | fvar _ => simp [u₂, ex1F, etaNorm] at hnorm
  | app _ _ => simp [u₂, ex1F, etaNorm] at hnorm

end Example1

/-! ### Examples 3 and 5 (`exa:subst`, `exa:stmrsVSeprs`) and Non-Vacuity Witnesses -/

section Examples35

/-- Function symbols $\mathsf{0}, \mathsf{1}, \mathsf{g}, \mathsf{f}$ of Examples 3 and 5. -/
inductive Ex3Fun
  /-- $\mathsf{0} : \mathsf{a}$. -/
  | zero
  /-- $\mathsf{1} : \mathsf{a}$. -/
  | one
  /-- $\mathsf{g} : \mathsf{a} \to \mathsf{a} \to \mathsf{a}$. -/
  | g
  /-- $\mathsf{f} : (\mathsf{a} \to \mathsf{a}) \to \mathsf{a} \to \mathsf{a}$. -/
  | f
  deriving DecidableEq

/-- Signature of Examples 3 and 5 (`main.tex:621-625`). -/
@[expose] def ex3Sig : Signature Unit Ex3Fun (IndexedVar Unit) :=
  mkIndexedSignature () fun
    | .zero => .base ()
    | .one => .base ()
    | .g => .base () ⤳ .base () ⤳ .base ()
    | .f => (.base () ⤳ .base ()) ⤳ .base () ⤳ .base ()

/-- Terms over the Examples 3 and 5 signature. -/
abbrev Ex3Term := TTerm Unit Ex3Fun (IndexedVar Unit)

/-- Variable $Z : (\mathsf{a} \to \mathsf{a}) \to \mathsf{a}$ of Examples 3 and 5. -/
@[expose] def ex3Z : IndexedVar Unit := ⟨(.base () ⤳ .base ()) ⤳ .base (), 0⟩

/-- Arity function of Examples 3 and 5: $\mathrm{ar}(Z) = 1$. -/
@[expose] def ex3Ar : IndexedVar Unit → ℕ := fun v ↦ if v = ex3Z then 1 else 0

/-- Rule $\mathsf{f}\,(\lambda y.\,Z\,(\mathsf{g}\,y))\,\mathsf{0} \Rightarrow
Z\,(\lambda y.\,y)$ of Examples 3 and 5 (`main.tex:627`). -/
@[expose] def ex3Rule : Rule Unit Ex3Fun (IndexedVar Unit) where
  lhs := (TTerm.fvar (.inl .f)).multiApp
    [.abs (.base ()) ((TTerm.fvar (.inr ex3Z)).app ((TTerm.fvar (.inl .g)).app (.bvar 0))),
     .fvar (.inl .zero)]
  rhs := (TTerm.fvar (.inr ex3Z)).app (.abs (.base ()) (.bvar 0))

private theorem ex3Rule_lhs_fv : ex3Rule.lhs.fvVars = {ex3Z} := by
  simp [ex3Rule]

/-- Meta-substitution $\theta = \{ Z \mapsto \langle x \rangle (x\,\mathsf{1}) \}$ of Examples 3
and 5 (`main.tex:629`). -/
@[expose] def ex3Theta : MetaSubst ex3Sig ex3Rule.lhs.fvVars ex3Ar where
  body _ := (TTerm.bvar 0).app (.fvar (.inl .one))
  ar_le v hv := by
    rw [ex3Rule_lhs_fv, Finset.mem_singleton] at hv
    subst hv
    simp [ex3Ar, ex3Sig, mkIndexedSignature, ex3Z]
  hasType v hv := by
    rw [ex3Rule_lhs_fv, Finset.mem_singleton] at hv
    subst hv
    let x₀ : IndexedVar Unit := ⟨.base () ⤳ .base (), 0⟩
    refine HasType.abs_of_var (x := x₀) rfl (by simp) ?_
    exact HasType.app (HasType.fvar (sig := ex3Sig) (.inr x₀))
      (HasType.fvar (sig := ex3Sig) (.inl .one))

/-- **Example 3** (`exa:subst`, `main.tex:630-631`):
$(\mathsf{f}\,(\lambda y.\,Z\,(\mathsf{g}\,y))\,\mathsf{0})\theta =
\mathsf{f}\,(\lambda y.\,\mathsf{g}\,y\,\mathsf{1})\,\mathsf{0}$. -/
theorem example3_lhs_metaSubst :
    metaSubst ex3Theta ex3Rule.lhs =
      (TTerm.fvar (.inl .f)).multiApp
        [.abs (.base ()) (((TTerm.fvar (.inl .g)).app (.bvar 0)).app (.fvar (.inl .one))),
         .fvar (.inl .zero)] := rfl

/-- **Example 3** (`exa:subst`, `main.tex:632`):
$(Z\,(\lambda y.\,y))\theta = (\lambda y.\,y)\,\mathsf{1}$. -/
theorem example3_rhs_metaSubst :
    metaSubst ex3Theta ex3Rule.rhs =
      (TTerm.abs (.base ()) (.bvar 0)).app (.fvar (.inl .one)) := rfl

/-- The rule of Examples 3 and 5 forms a well-behaved STMRS (`main.tex:807-808`). -/
theorem example3_isWellBehavedSTMRS : IsWellBehavedSTMRS ex3Sig {ex3Rule} := by
  have : Infinite (IndexedVar Unit) := ex3Sig.infinite_var
  rintro r rfl
  let y₀ : IndexedVar Unit := ⟨.base (), 0⟩
  have habs_l_ty : HasType ex3Sig
      (.abs (.base ()) ((TTerm.fvar (.inr ex3Z)).app ((TTerm.fvar (.inl .g)).app (.bvar 0))))
      (.base () ⤳ .base ()) := by
    refine HasType.abs_of_var (x := y₀) rfl (by simp [y₀, ex3Z]) ?_
    exact HasType.app (HasType.fvar (sig := ex3Sig) (.inr ex3Z))
      (HasType.app (HasType.fvar (sig := ex3Sig) (.inl .g))
        (HasType.fvar (sig := ex3Sig) (.inr y₀)))
  have hlty : HasType ex3Sig ex3Rule.lhs (.base ()) :=
    HasType.app (HasType.app (HasType.fvar (sig := ex3Sig) (.inl .f)) habs_l_ty)
      (HasType.fvar (sig := ex3Sig) (.inl .zero))
  have hid_ty : HasType ex3Sig (.abs (.base ()) (.bvar 0)) (.base () ⤳ .base ()) :=
    HasType.abs_of_var (x := y₀) rfl (by simp) (HasType.fvar (sig := ex3Sig) (.inr y₀))
  have hrty : HasType ex3Sig ex3Rule.rhs (.base ()) :=
    HasType.app (HasType.fvar (sig := ex3Sig) (.inr ex3Z)) hid_ty
  have hlnf : IsBetaNF ex3Rule.lhs := by
    dsimp only [ex3Rule]
    rw [IsBetaNF.fvar_multiApp_iff]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · refine IsBetaNF.of_open_var (x := y₀) ?_
        refine (IsBetaNF.fvar_multiApp_iff (h := .inr ex3Z)
          (args := [(TTerm.fvar (.inl Ex3Fun.g)).app (.fvar (.inr y₀))]) rfl).mpr fun b hb ↦ ?_
        rw [List.mem_singleton] at hb; subst hb
        exact (IsBetaNF.fvar_multiApp_iff (h := .inl Ex3Fun.g) (args := [.fvar (.inr y₀)])
          rfl).mpr (by simp [nf_fvar])
      · exact nf_fvar _
    · rfl
  have hrnf : IsBetaNF ex3Rule.rhs := by
    refine (IsBetaNF.fvar_multiApp_iff (h := .inr ex3Z)
      (args := [.abs (.base ()) (.bvar 0)]) rfl).mpr fun a ha ↦ ?_
    rw [List.mem_singleton] at ha; subst ha
    exact IsBetaNF.of_open_var (x := y₀) (nf_fvar _)
  have hfv : ex3Rule.rhs.fvVars ⊆ ex3Rule.lhs.fvVars := by
    simp [ex3Rule]
  have hlhs_sub : ∀ x ∈ ex3Rule.lhs.fvVars, ∀ us,
      SubtermAvoiding ex3Sig ex3Rule.lhs.fvVars ex3Rule.lhs
        ((TTerm.fvar (.inr x)).multiApp us) →
      x = ex3Z ∧ ∃ y : IndexedVar Unit, y ∉ ex3Rule.lhs.fvVars ∧
        us = [(TTerm.fvar (.inl Ex3Fun.g)).app (.fvar (.inr y))] := by
    intro x hxW us hsub
    rcases subtermAvoiding_fvar_inv hsub with ⟨hbad, _⟩ | ⟨a, ha, hsuba⟩
    · cases hbad
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · obtain ⟨y, _, hyW, _, hsuby⟩ := subtermAvoiding_abs_inv hsuba
        have hopeny : (((TTerm.fvar (.inr ex3Z) : Ex3Term).app
            ((TTerm.fvar (.inl Ex3Fun.g)).app (.bvar 0)))).open' (.fvar (.inr y)) =
            (TTerm.fvar (.inr ex3Z) : Ex3Term).multiApp
              [(TTerm.fvar (.inl Ex3Fun.g)).app (.fvar (.inr y))] := rfl
        rw [hopeny] at hsuby
        rcases subtermAvoiding_fvar_inv hsuby with ⟨heq, hus⟩ | ⟨b, hb, hsubb⟩
        · exact ⟨(Sum.inr.inj heq).symm, y, hyW, hus.symm⟩
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (hd := .inl Ex3Fun.g)
            (args := [.fvar (.inr y)]) hsubb with
            ⟨hbad, _⟩ | ⟨c, hc, hsubc⟩
          · cases hbad
          · rw [List.mem_singleton] at hc; subst hc
            rcases subtermAvoiding_fvar_inv (args := []) hsubc with ⟨heq, _⟩ | ⟨_, hbad, _⟩
            · cases Sum.inr.inj heq; exact (hyW hxW).elim
            · cases hbad
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨hbad, _⟩ | ⟨_, hbad, _⟩
        · cases hbad
        · cases hbad
  have har : IsConsistentArity ex3Sig ex3Rule ex3Ar := by
    refine ⟨fun x hxW us hsub ↦ ?_, fun x hxW us hsub ↦ ?_⟩
    · obtain ⟨rfl, _, _, rfl⟩ := hlhs_sub x hxW us hsub
      simp [ex3Ar]
    · rcases subtermAvoiding_fvar_inv (hd := .inr ex3Z)
        (args := [.abs (.base ()) (.bvar 0)]) hsub with ⟨heq, rfl⟩ | ⟨b, hb, hsubb⟩
      · cases Sum.inr.inj heq; simp [ex3Ar]
      · rw [List.mem_singleton] at hb; subst hb
        obtain ⟨y, _, hyW, _, hsuby⟩ := subtermAvoiding_abs_inv hsubb
        rcases subtermAvoiding_fvar_inv (hd := .inr y) (args := []) hsuby with
          ⟨heq, _⟩ | ⟨_, hbad, _⟩
        · cases Sum.inr.inj heq; exact (hyW hxW).elim
        · cases hbad
  have hepat : IsEPAT ex3Sig ex3Rule.lhs := by
    refine ⟨hlnf, fun x us hxW hsub u hu ↦ ?_⟩
    obtain ⟨_, y, hyW, rfl⟩ := hlhs_sub x hxW us hsub
    rw [List.mem_singleton] at hu; subst hu
    refine ⟨⟨(TTerm.fvar (.inl .g)).app (.fvar (.inr y)), .refl _, by simp⟩, ?_⟩
    simp [Finset.disjoint_singleton_left, hyW]
  refine ⟨⟨⟨.base (), hlty, hrty⟩, hlnf, hrnf, hfv, ⟨.f, _, rfl⟩, hepat, ⟨ex3Ar, har⟩⟩,
    ⟨(), hlty, hrty⟩, ⟨ex3Ar, har, ?_, ?_⟩⟩
  · refine IsWellBehavedTerm.headApp (.inl Ex3Fun.f) _ () (fun _ h ↦ by cases h) hlty fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine IsWellBehavedTerm.abs_of_var (x := y₀) rfl
        (by rw [ex3Rule_lhs_fv]; simp [y₀, ex3Z]) (by simp [y₀, ex3Z])
        (HasType.app (HasType.fvar (sig := ex3Sig) (.inr ex3Z))
          (HasType.app (HasType.fvar (sig := ex3Sig) (.inl .g))
            (HasType.fvar (sig := ex3Sig) (.inr y₀)))) ?_
      exact IsWellBehavedTerm.varApp (W := ex3Rule.lhs.fvVars) (ar := ex3Ar) ex3Z
        [(TTerm.fvar (.inl Ex3Fun.g)).app (.fvar (.inr y₀))] (.base ())
        (by rw [ex3Rule_lhs_fv]; simp)
        (HasType.app (HasType.fvar (sig := ex3Sig) (.inr ex3Z))
          (HasType.app (HasType.fvar (sig := ex3Sig) (.inl Ex3Fun.g))
            (HasType.fvar (sig := ex3Sig) (.inr y₀))))
        (fun i hi _ ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact ⟨.inl Ex3Fun.g, rfl⟩)
        (fun i hi _ t ht ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem_cons_zero, TTerm.spineArgs_app, TTerm.spineArgs_fvar,
            List.nil_append, List.mem_singleton] at ht
          subst ht
          exact IsWellBehavedTerm.headApp (.inr y₀) [] ()
            (fun w hw ↦ by cases Sum.inr.inj hw; rw [ex3Rule_lhs_fv]; simp [y₀, ex3Z])
            (HasType.fvar (sig := ex3Sig) (.inr y₀)) (by simp))
        (fun i hi hge ↦ by simp [ex3Ar] at hi hge; omega)
    · exact IsWellBehavedTerm.headApp (.inl Ex3Fun.zero) [] () (fun _ h ↦ by cases h)
        (HasType.fvar (sig := ex3Sig) (.inl Ex3Fun.zero)) (by simp)
  · refine IsQuasiWellBehavedTerm.varAppAll ex3Z [.abs (.base ()) (.bvar 0)] (.base ())
      (by rw [ex3Rule_lhs_fv]; simp) hrty fun a ha ↦ ?_
    rw [List.mem_singleton] at ha; subst ha
    refine IsQuasiWellBehavedTerm.abs_of_var (x := y₀) rfl
      (by rw [ex3Rule_lhs_fv]; simp [y₀, ex3Z]) (by simp)
      (HasType.fvar (sig := ex3Sig) (.inr y₀)) ?_
    exact IsQuasiWellBehavedTerm.headApp (.inr y₀) [] ()
      (fun w hw ↦ by cases Sum.inr.inj hw; rw [ex3Rule_lhs_fv]; simp [y₀, ex3Z])
      (HasType.fvar (sig := ex3Sig) (.inr y₀)) (by simp)

/-- **Example 5** (`exa:stmrsVSeprs`, `main.tex:813-816`) and **joint non-vacuity witness for
Theorem 1**: on $s = \mathsf{f}\,(\lambda y.\,\mathsf{g}\,y\,\mathsf{1})\,\mathsf{0} \in
\mathrm{NF}(\beta\eta^{-1})$, we have
$s \Rightarrow_{\mathcal{R}} (\lambda y.\,y)\,\mathsf{1} \Rightarrow_\beta^! \mathsf{1}$
and $s \to_{\mathcal{R}} \mathsf{1}$. -/
theorem example5_stmrs_and_hrs_step :
    let s : Ex3Term := (TTerm.fvar (.inl .f)).multiApp
      [.abs (.base ()) (((TTerm.fvar (.inl .g)).app (.bvar 0)).app (.fvar (.inl .one))),
       .fvar (.inl .zero)]
    let u : Ex3Term := (TTerm.abs (.base ()) (.bvar 0)).app (.fvar (.inl .one))
    let t : Ex3Term := .fvar (.inl .one)
    IsBetaEtaLongNF ex3Sig s ∧
    STMRSStep ex3Sig {ex3Rule} s u ∧
    BetaNormStep u t ∧
    HRSStep ex3Sig {ex3Rule} s t := by
  intro s u t
  have hwb := example3_isWellBehavedSTMRS ex3Rule rfl
  have har : IsConsistentArity ex3Sig ex3Rule ex3Ar := by
    rcases hwb with ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _⟩, ⟨ar₀, har₀, _, _⟩⟩
    have hθ_wb : ∀ v ∈ ex3Rule.lhs.fvVars, ar₀ v = ex3Ar v := by
      intro v hv
      rw [ex3Rule_lhs_fv, Finset.mem_singleton] at hv
      subst hv
      let y₀ : IndexedVar Unit := ⟨.base (), 0⟩
      have hsub : SubtermAvoiding ex3Sig ex3Rule.lhs.fvVars ex3Rule.lhs
          ((TTerm.fvar (.inr ex3Z)).multiApp
            [(TTerm.fvar (.inl Ex3Fun.g)).app (.fvar (.inr y₀))]) :=
        SubtermAvoiding.arg (show (TTerm.fvar (.inl Ex3Fun.f) : Ex3Term).IsHeadTerm from trivial)
          List.mem_cons_self
          (SubtermAvoiding.abs (x := y₀) rfl (by rw [ex3Rule_lhs_fv]; simp [y₀, ex3Z])
            (by simp [y₀, ex3Z]) (SubtermAvoiding.refl _))
      have h1 := har₀.1 ex3Z (by rw [ex3Rule_lhs_fv]; simp) _ hsub
      simpa [ex3Ar] using h1
    refine ⟨fun x hx args hsub ↦ (hθ_wb x hx).symm.trans (har₀.1 x hx args hsub),
      fun x hx args hsub ↦ (hθ_wb x hx) ▸ (har₀.2 x hx args hsub)⟩
  have hθ_bel : ∀ v ∈ ex3Theta.im, IsBetaEtaLongNF ex3Sig v := by
    rintro v ⟨x, hx, rfl⟩
    rw [ex3Rule_lhs_fv, Finset.mem_singleton] at hx
    subst hx
    let x₀ : IndexedVar Unit := ⟨.base () ⤳ .base (), 0⟩
    have hopen : ((TTerm.bvar 0).app (.fvar (.inl Ex3Fun.one)) : Ex3Term).open'
        (.fvar (.inr x₀)) = (TTerm.fvar (.inr x₀)).multiApp [.fvar (.inl Ex3Fun.one)] := rfl
    have hty_open : HasType ex3Sig
        (((TTerm.bvar 0).app (.fvar (.inl Ex3Fun.one)) : Ex3Term).open' (.fvar (.inr x₀)))
        (.base ()) :=
      HasType.app (HasType.fvar (sig := ex3Sig) (.inr x₀))
        (HasType.fvar (sig := ex3Sig) (.inl Ex3Fun.one))
    change IsBetaEtaLongNF ex3Sig
      (.abs (.base () ⤳ .base ()) ((TTerm.bvar 0).app (.fvar (.inl Ex3Fun.one))))
    refine IsBetaEtaLongNF.abs_of_var (τ := .base ()) (x := x₀) rfl (by simp) hty_open ?_
    rw [hopen]
    refine IsBetaEtaLongNF.fvar_multiApp_iff.mpr
      ⟨⟨(), HasType.app (HasType.fvar (sig := ex3Sig) (.inr x₀))
        (HasType.fvar (sig := ex3Sig) (.inl Ex3Fun.one))⟩, fun a ha ↦ ?_⟩
    rw [List.mem_singleton] at ha; subst ha
    exact IsBetaEtaLongNF.fvar_multiApp_iff (args := []).mpr
      ⟨⟨(), HasType.fvar (sig := ex3Sig) (.inl Ex3Fun.one)⟩, by simp⟩
  have hs_bel : IsBetaEtaLongNF ex3Sig s := by
    have hs_eq : s = metaSubst ex3Theta ex3Rule.lhs := example3_lhs_metaSubst.symm
    rw [hs_eq]
    exact lhs_metaSubst_mem_betaEtaLongNF hwb har ex3Theta hθ_bel
  have hstmrs : STMRSStep ex3Sig {ex3Rule} s u :=
    ⟨ex3Rule, rfl, ex3Ar, har, .hole, ex3Theta, trivial,
      example3_lhs_metaSubst.symm, example3_rhs_metaSubst.symm⟩
  have hbeta : BetaNormStep u t :=
    ⟨.single (FullBetaStep.beta (.base ()) (.bvar 0) (.fvar (.inl Ex3Fun.one))
      rfl (TTerm.lc_fvar _)), nf_fvar _⟩
  have hhrs : HRSStep ex3Sig {ex3Rule} s t :=
    (stmrs_betaNorm_iff_eprs example3_isWellBehavedSTMRS hs_bel).mp ⟨u, hstmrs, hbeta⟩
  exact ⟨hs_bel, hstmrs, hbeta, hhrs⟩

/-- Non-vacuity witness for **Corollary 1** (`terminating_betaNorm_stmrs_iff_eprs`):
the 1-rule well-behaved STMRS $\mathsf{g}\,\mathsf{0}\,\mathsf{0} \Rightarrow \mathsf{1}$
terminates as an EPRS and therefore its normalized STMRS relation
$\Rightarrow_\beta^! \cdot \Rightarrow_{\mathcal{R}}$ terminates on $\mathrm{NF}(\eta^{-1})$. -/
theorem corollary1_nonvacuous_witness :
    let rule : Rule Unit Ex3Fun (IndexedVar Unit) :=
      ⟨(TTerm.fvar (.inl .g)).multiApp [.fvar (.inl .zero), .fvar (.inl .zero)],
       .fvar (.inl .one)⟩
    IsWellBehavedSTMRS ex3Sig {rule} ∧
    (∀ s, IsEtaLong ex3Sig s →
      Relation.SN (RelComp BetaNormStep (STMRSStep ex3Sig {rule})) s) ∧
    Relation.Terminating (HRSStep ex3Sig {rule}) := by
  intro rule
  have hlty : HasType ex3Sig rule.lhs (.base ()) :=
    HasType.app (HasType.app (HasType.fvar (sig := ex3Sig) (.inl .g))
      (HasType.fvar (sig := ex3Sig) (.inl .zero))) (HasType.fvar (sig := ex3Sig) (.inl .zero))
  have hrty : HasType ex3Sig rule.rhs (.base ()) := HasType.fvar (sig := ex3Sig) (.inl .one)
  have hlnf : IsBetaNF rule.lhs := by
    dsimp only [rule]
    rw [IsBetaNF.fvar_multiApp_iff]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact nf_fvar _
    · rfl
  have hrnf : IsBetaNF rule.rhs := nf_fvar _
  have hfv_empty : rule.lhs.fvVars = ∅ := by simp [rule]
  have hwb : IsWellBehavedSTMRS ex3Sig {rule} := by
    rintro r rfl
    have har : IsConsistentArity ex3Sig rule (fun _ ↦ 0) :=
      ⟨fun x hx ↦ by simp [hfv_empty] at hx, fun x hx ↦ by simp [hfv_empty] at hx⟩
    have hepat : IsEPAT ex3Sig rule.lhs :=
      ⟨hlnf, fun x _ hx ↦ by simp [hfv_empty] at hx⟩
    refine ⟨⟨⟨.base (), hlty, hrty⟩, hlnf, hrnf, by simp [rule],
      ⟨Ex3Fun.g, _, rfl⟩, hepat, ⟨_, har⟩⟩, ⟨(), hlty, hrty⟩, ⟨fun _ ↦ 0, har, ?_, ?_⟩⟩
    · refine IsWellBehavedTerm.headApp (.inl Ex3Fun.g) _ () (fun _ h ↦ by cases h) hlty
        fun a ha ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
        exact IsWellBehavedTerm.headApp (.inl Ex3Fun.zero) [] () (fun _ h ↦ by cases h)
          (HasType.fvar (sig := ex3Sig) (.inl Ex3Fun.zero)) (by simp)
    · exact IsQuasiWellBehavedTerm.headApp (.inl Ex3Fun.one) [] () (fun _ h ↦ by cases h) hrty
        (by simp)
  have hterm : Relation.Terminating (HRSStep ex3Sig {rule}) := by
    have hsize_fill : ∀ (C : Ctx Unit Ex3Fun (IndexedVar Unit)) (u v : Ex3Term),
        v.size < u.size → (C.fill ex3Sig v).size < (C.fill ex3Sig u).size := by
      intro C u v huv
      induction C with
      | hole => exact huv
      | appL Z _ ih => simp only [Ctx.fill_appL, TTerm.size_app]; omega
      | appR _ Z ih => simp only [Ctx.fill_appR, TTerm.size_app]; omega
      | abs x _ ih =>
        simp only [Ctx.fill_abs, TTerm.size_abs, TTerm.size_close]
        omega
    have hsub : ∀ {s t : Ex3Term}, HRSStep ex3Sig {rule} s t → t.size < s.size := by
      rintro s t ⟨_, _, r, rfl, C, γ, _, _, rfl, rfl⟩
      have hl_bel : IsBetaEtaLongNF ex3Sig rule.lhs := by
        refine IsBetaEtaLongNF.fvar_multiApp_iff.mpr ⟨⟨(), hlty⟩, fun a ha ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          exact IsBetaEtaLongNF.fvar_multiApp_iff (args := []).mpr
            ⟨⟨(), HasType.fvar (sig := ex3Sig) (.inl Ex3Fun.zero)⟩, by simp⟩
      have hr_bel : IsBetaEtaLongNF ex3Sig rule.rhs :=
        IsBetaEtaLongNF.fvar_multiApp_iff (args := []).mpr ⟨⟨(), hrty⟩, by simp⟩
      have hl_app : γ.apply rule.lhs = rule.lhs := rfl
      have hr_app : γ.apply rule.rhs = rule.rhs := rfl
      rw [hl_app, hr_app, betaEtaLongNF_eq_self hl_bel, betaEtaLongNF_eq_self hr_bel]
      exact hsize_fill C rule.lhs rule.rhs (by decide)
    exact Subrelation.wf hsub (InvImage.wf TTerm.size wellFounded_lt)
  exact ⟨hwb, (terminating_betaNorm_stmrs_iff_eprs hwb).mpr hterm, hterm⟩

end Examples35

end Papers.arxiv_2606_25448
